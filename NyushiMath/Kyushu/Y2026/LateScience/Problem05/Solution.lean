module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem05

open Complex ComplexConjugate Real

/-- 図形 C：z z̄ - (1 - i)z - (1 + i)z̄ - 2 = 0 を満たす複素数 z 全体。 -/
def C : Set ℂ := {z | z * conj z - (1 - I) * z - (1 + I) * conj z - 2 = 0}

/-- C の方程式は {z - (1 + i)}{z̄ - (1 - i)} = 4 と変形できる。 -/
theorem mem_C_iff_mul_conj {z : ℂ} : z ∈ C ↔ (z - (1 + I)) * conj (z - (1 + I)) = 4 := by
  simp only [C, Set.mem_ofPred_eq, map_sub, map_add, map_one, conj_I]
  constructor <;> intro h
  · linear_combination h - I_sq
  · linear_combination h + I_sq

/-- (1) 図形 C は点 1 + i を中心とする半径 2 の円周である。 -/
theorem part1 : C = {z | ‖z - (1 + I)‖ = 2} := by
  ext z
  rw [mem_C_iff_mul_conj, Complex.mul_conj, Set.mem_ofPred_eq, Complex.normSq_eq_norm_sq,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.ofReal_inj]
  constructor <;> intro h
  · nlinarith [norm_nonneg (z - (1 + I))]
  · rw [h]; norm_num

/-- w = iz - 1 + i とおくと w - (-2 + 2i) = i{z - (1 + i)} なので，w は点 -2 + 2i を中心とする
半径 2 の円周上を動く。 -/
theorem mem_C_iff_norm {z : ℂ} : z ∈ C ↔ ‖I * z - 1 + I - (-2 + 2 * I)‖ = 2 := by
  have h : I * z - 1 + I - (-2 + 2 * I) = I * (z - (1 + I)) := by
    linear_combination I_sq
  rw [part1, Set.mem_ofPred_eq, h, norm_mul, Complex.norm_I, one_mul]

/-- 点 -2 + 2i を中心とする半径 2 の円周上の点 w は，実部が 0 以下，虚部が 0 以上で（円は第2象限に
収まり），0 ではない（中心と原点の距離 2√2 は半径 2 より大きい）。 -/
theorem re_nonpos_and_im_nonneg {w : ℂ} (hw : ‖w - (-2 + 2 * I)‖ = 2) :
    w.re ≤ 0 ∧ 0 ≤ w.im ∧ w ≠ 0 := by
  have h : (w.re + 2) ^ 2 + (w.im - 2) ^ 2 = 4 := by
    have := congrArg (· ^ 2) hw
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at this
    linear_combination this
  refine ⟨by nlinarith [sq_nonneg (w.im - 2)], by nlinarith [sq_nonneg (w.re + 2)], ?_⟩
  rintro rfl
  norm_num at h

/-- z が C 上にあるとき iz - 1 + i ≠ 0（偏角が定まる）。 -/
theorem I_mul_add_ne_zero {z : ℂ} (hz : z ∈ C) : I * z - 1 + I ≠ 0 := by
  exact (re_nonpos_and_im_nonneg (mem_C_iff_norm.1 hz)).2.2

/-- 実部が 0 以下，虚部が 0 以上の 0 でない複素数の偏角は π/2 以上 π 以下。 -/
theorem arg_mem_Icc {w : ℂ} (hre : w.re ≤ 0) (him : 0 ≤ w.im) (hw : w ≠ 0) :
    arg w ∈ Set.Icc (π / 2) π := by
  refine ⟨?_, arg_le_pi w⟩
  by_contra h
  push Not at h
  have h0 : 0 ≤ arg w := arg_nonneg_iff.2 him
  rcases abs_arg_lt_pi_div_two_iff.1 (by rwa [abs_of_nonneg h0]) with h1 | h1
  · linarith
  · exact hw h1

/-- π/2 ≤ θ ≤ π のとき，原点から偏角 θ の方向に引いた半直線は点 -2 + 2i を中心とする半径 2 の円周と
交わる：s = sin θ - cos θ (≥ 1) として t = 2{s + √(s² - 1)} とおくと，t(cos θ + i sin θ) が円周上にある。 -/
theorem exists_norm_eq_arg_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (π / 2) π) :
    ∃ w : ℂ, ‖w - (-2 + 2 * I)‖ = 2 ∧ arg w = θ := by
  have hπ := Real.pi_pos
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) hθ.2
  have hc : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
  have hsc := Real.sin_sq_add_cos_sq θ
  set s := Real.sin θ - Real.cos θ with hs_def
  have hr : 0 ≤ s ^ 2 - 1 := by nlinarith
  set r := √(s ^ 2 - 1)
  have hr2 : r ^ 2 = s ^ 2 - 1 := Real.sq_sqrt hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set t := 2 * (s + r)
  have ht : 0 < t := by
    have : 1 ≤ s := by nlinarith
    positivity
  refine ⟨t * (Complex.cos θ + Complex.sin θ * I), ?_,
    arg_mul_cos_add_sin_mul_I ht ⟨by linarith [hθ.1], hθ.2⟩⟩
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.norm_def, Real.sqrt_eq_iff_eq_sq
    (Complex.normSq_nonneg _) zero_le_two, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (t ^ 2) * hsc + 4 * hr2 - 4 * (hs_def)

/-- (2) z が C 上を動くとき，iz - 1 + i の偏角の範囲は π/2 ≤ arg ≤ π である
（Mathlib の arg は -π < arg ≤ π にとるが，この範囲は 0 ≤ arg < 2π にとっても同じ）。 -/
theorem part2 (θ : ℝ) : (∃ z ∈ C, arg (I * z - 1 + I) = θ) ↔ θ ∈ Set.Icc (π / 2) π := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hre, him, hw⟩ := re_nonpos_and_im_nonneg (mem_C_iff_norm.1 hz)
    exact arg_mem_Icc hre him hw
  · intro hθ
    obtain ⟨w, hw, rfl⟩ := exists_norm_eq_arg_eq hθ
    have h : I * (-I * (w + 1 - I)) - 1 + I = w := by
      linear_combination (-(w + 1 - I)) * I_sq
    exact ⟨-I * (w + 1 - I), mem_C_iff_norm.2 (by rwa [h]), by rw [h]⟩

/-- 点 P の表す複素数 α = -1 - i。 -/
def α : ℂ := -1 - I

/-- 3点 p，q，r を頂点とする正三角形：3辺の長さが等しく，三角形なので辺の長さは正
（このとき3点は相異なる）。 -/
def IsEquilateral (p q r : ℂ) : Prop :=
  0 < dist p q ∧ dist p q = dist q r ∧ dist q r = dist r p

/-- (3) の対象：β，γ が C 上にあるときの，P(α)，Q(β)，R(γ) を頂点とする正三角形の辺の長さ
全体。 -/
def sideLengths : Set ℝ :=
  {L | ∃ β γ, β ∈ C ∧ γ ∈ C ∧ IsEquilateral α β γ ∧ dist α β = L}

/-- 2点間の距離の2乗を実部・虚部で表す。 -/
theorem dist_sq_eq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- C の方程式を実部・虚部で表すと (x - 1)² + (y - 1)² = 4。 -/
theorem mem_C_iff_re_im {z : ℂ} : z ∈ C ↔ (z.re - 1) ^ 2 + (z.im - 1) ^ 2 = 4 := by
  rw [part1, Set.mem_ofPred_eq, ← Complex.dist_eq, ← sq_eq_sq₀ dist_nonneg zero_le_two, dist_sq_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im]
  norm_num

/-- PQ = PR，HQ = HR（H(1 + i) は円の中心）のとき，P と H はともに辺 QR の垂直二等分線上にあるので，
QR の中点 M は直線 PH 上にあり，QR は PH に垂直である：実数 a，b を用いて
β = α + a(1 + i) + b(1 - i)，γ = α + a(1 + i) - b(1 - i) と表せる。 -/
theorem exists_eq_add_mul {β γ : ℂ} (hβ : β ∈ C) (hγ : γ ∈ C) (hPQ : dist α β = dist γ α)
    (hQR : β ≠ γ) :
    ∃ a b : ℝ, β = α + a * (1 + I) + b * (1 - I) ∧ γ = α + a * (1 + I) - b * (1 - I) := by
  rw [mem_C_iff_re_im] at hβ hγ
  have hPQ2 := congrArg (· ^ 2) hPQ
  simp only [dist_sq_eq, α, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at hPQ2
  -- P，H から等距離なので Q，R は直線 x + y = k（PH に垂直）上にある
  have hsum : β.re + β.im = γ.re + γ.im := by nlinarith
  have hre : β.re ≠ γ.re := by
    intro h
    exact hQR (Complex.ext h (by linarith))
  -- M は直線 PH（y = x）上にある
  have hmid : β.re + γ.re = β.im + γ.im := by
    have : (β.re - γ.re) * (β.re + γ.re - β.im - γ.im) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hre
    · linarith
  refine ⟨(β.re + γ.re) / 2 + 1, (β.re - γ.re) / 2, ?_, ?_⟩ <;>
    apply Complex.ext <;>
    simp only [α, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;>
    linarith

/-- 辺の長さを L = PQ，M = α + a(1 + i) とすると，MQ = L/2 と三平方の定理から
PM² = 2a² = 3L²/4，HM² + MQ² = 2(a - 2)² + L²/4 = 4（HQ は円の半径 2）。 -/
theorem sq_eq_of_isEquilateral {β γ : ℂ} {a b : ℝ} (hβ : β ∈ C)
    (hβ' : β = α + a * (1 + I) + b * (1 - I)) (hγ' : γ = α + a * (1 + I) - b * (1 - I))
    (h : IsEquilateral α β γ) :
    2 * a ^ 2 = 3 * dist α β ^ 2 / 4 ∧ 2 * (a - 2) ^ 2 + dist α β ^ 2 / 4 = 4 := by
  rw [mem_C_iff_re_im] at hβ
  have hPQ : dist α β ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
    rw [dist_sq_eq, hβ']
    simp only [α, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  have hQR : dist β γ ^ 2 = 8 * b ^ 2 := by
    rw [dist_sq_eq, hβ', hγ']
    simp only [α, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    ring
  have hHQ : 2 * (a - 2) ^ 2 + 2 * b ^ 2 = 4 := by
    rw [hβ'] at hβ
    simp only [α, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at hβ
    linear_combination hβ
  rw [h.2.1] at hPQ ⊢
  constructor <;> nlinarith

/-- M が P から見て H と反対側（a ≤ 0）なら HM² = 2(a - 2)² ≥ 8 > 4 となり不適。よって a > 0。 -/
theorem pos_of_sq_eq {a L : ℝ} (hL : 0 < L) (h : 2 * (a - 2) ^ 2 + L ^ 2 / 4 = 4) : 0 < a := by
  by_contra ha
  push Not at ha
  nlinarith

/-- PM = √3 L/2，すなわち a = √6 L/4 を HM² + MQ² = 4 に代入すると L² - 2√6 L + 4 = 0。 -/
theorem quadratic_of_sq_eq {a L : ℝ} (hL : 0 < L) (ha : 0 < a) (h1 : 2 * a ^ 2 = 3 * L ^ 2 / 4)
    (h2 : 2 * (a - 2) ^ 2 + L ^ 2 / 4 = 4) : L ^ 2 - 2 * √6 * L + 4 = 0 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6' : 0 < √6 := by positivity
  have ha' : a = √6 * L / 4 := by
    have : (a - √6 * L / 4) * (a + √6 * L / 4) = 0 := by linear_combination h1 / 2 - L ^ 2 * h6 / 16
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith [mul_pos h6' hL]
  subst ha'
  linear_combination h2 - L ^ 2 * h6 / 8

/-- L² - 2√6 L + 4 = 0 の解は L = √6 ± √2。 -/
theorem eq_of_quadratic {L : ℝ} (h : L ^ 2 - 2 * √6 * L + 4 = 0) : L = √6 - √2 ∨ L = √6 + √2 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : (L - (√6 - √2)) * (L - (√6 + √2)) = 0 := by linear_combination h + h6 - h2
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- L = √6 + √2 の正三角形は実際にできる：β = 1 + √3，γ = (1 + √3)i。 -/
theorem add_mem_sideLengths : √6 + √2 ∈ sideLengths := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hpos : 0 < √6 + √2 := by positivity
  have hd : ∀ z w : ℂ, dist z w ^ 2 = 8 + 4 * √3 → dist z w = √6 + √2 := fun z w h ↦ by
    rw [← sq_eq_sq₀ dist_nonneg hpos.le, h, h6]
    linear_combination -((√3 ^ 2 + 2 * √3 + 1) * h2 + 2 * h3)
  have hPQ : dist α (1 + √3) = √6 + √2 := hd _ _ (by
    rw [dist_sq_eq]
    simp [α]
    linear_combination h3)
  have hQR : dist (1 + √3 : ℂ) ((1 + √3) * I) = √6 + √2 := hd _ _ (by
    rw [dist_sq_eq]
    simp
    linear_combination 2 * h3)
  have hRP : dist ((1 + √3) * I) α = √6 + √2 := hd _ _ (by
    rw [dist_sq_eq]
    simp [α]
    linear_combination h3)
  refine ⟨1 + √3, (1 + √3) * I, ?_, ?_, ⟨hPQ ▸ hpos, hPQ.trans hQR.symm, hQR.trans hRP.symm⟩, hPQ⟩
  · rw [mem_C_iff_re_im]; simp; ring
  · rw [mem_C_iff_re_im]; simp; ring

/-- L = √6 - √2 の正三角形は実際にできる：β = 1 - √3，γ = (1 - √3)i。 -/
theorem sub_mem_sideLengths : √6 - √2 ∈ sideLengths := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hpos : 0 < √6 - √2 := sub_pos.2 (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hd : ∀ z w : ℂ, dist z w ^ 2 = 8 - 4 * √3 → dist z w = √6 - √2 := fun z w h ↦ by
    rw [← sq_eq_sq₀ dist_nonneg hpos.le, h, h6]
    linear_combination -((√3 ^ 2 - 2 * √3 + 1) * h2 + 2 * h3)
  have hPQ : dist α (1 - √3) = √6 - √2 := hd _ _ (by
    rw [dist_sq_eq]
    simp [α]
    linear_combination h3)
  have hQR : dist (1 - √3 : ℂ) ((1 - √3) * I) = √6 - √2 := hd _ _ (by
    rw [dist_sq_eq]
    simp
    linear_combination 2 * h3)
  have hRP : dist ((1 - √3) * I) α = √6 - √2 := hd _ _ (by
    rw [dist_sq_eq]
    simp [α]
    linear_combination h3)
  refine ⟨1 - √3, (1 - √3) * I, ?_, ?_, ⟨hPQ ▸ hpos, hPQ.trans hQR.symm, hQR.trans hRP.symm⟩, hPQ⟩
  · rw [mem_C_iff_re_im]; simp; ring
  · rw [mem_C_iff_re_im]; simp; ring

/-- (3) 考えられる正三角形の辺の長さは √6 - √2，√6 + √2 である。 -/
theorem part3 : sideLengths = {√6 - √2, √6 + √2} := by
  ext L
  constructor
  · rintro ⟨β, γ, hβ, hγ, h, rfl⟩
    have hQR : β ≠ γ := fun hβγ ↦ by
      have := h.2.1 ▸ h.1
      rw [hβγ, dist_self] at this
      exact lt_irrefl _ this
    obtain ⟨a, b, hβ', hγ'⟩ := exists_eq_add_mul hβ hγ (h.2.1.trans h.2.2) hQR
    obtain ⟨h1, h2⟩ := sq_eq_of_isEquilateral hβ hβ' hγ' h
    exact eq_of_quadratic (quadratic_of_sq_eq h.1 (pos_of_sq_eq h.1 h2) h1 h2)
  · rintro (rfl | rfl)
    exacts [sub_mem_sideLengths, add_mem_sideLengths]

namespace Alt.Rotation

/-- 正三角形 PQR では，γ - α は β - α を ±π/3 回転したもの：s = ±1 として
γ - α = {1/2 + (s√3/2) i}(β - α)。 -/
theorem exists_rotation {β γ : ℂ} (h : IsEquilateral α β γ) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ γ - α = (1 / 2 + s * √3 / 2 * I) * (β - α) := by
  obtain ⟨hL, hPQ, hQR⟩ := h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  -- β - α = x + yi，γ - α = u + vi とおくと，x² + y² = u² + v² = (x - u)² + (y - v)² = L²
  have hxy : (β.re - α.re) ^ 2 + (β.im - α.im) ^ 2 = dist α β ^ 2 := by rw [dist_sq_eq]; ring
  have huv : (γ.re - α.re) ^ 2 + (γ.im - α.im) ^ 2 = dist α β ^ 2 := by
    rw [hPQ, hQR, dist_sq_eq]
  have hβγ : ((β.re - α.re) - (γ.re - α.re)) ^ 2 + ((β.im - α.im) - (γ.im - α.im)) ^ 2 =
      dist α β ^ 2 := by
    rw [hPQ, dist_sq_eq]; ring
  have hL0 : dist α β ≠ 0 := hL.ne'
  generalize dist α β = L at hxy huv hβγ hL0
  have hre : (γ - α).re = γ.re - α.re := Complex.sub_re _ _
  have him : (γ - α).im = γ.im - α.im := Complex.sub_im _ _
  have hβre : (β - α).re = β.re - α.re := Complex.sub_re _ _
  have hβim : (β - α).im = β.im - α.im := Complex.sub_im _ _
  generalize β.re - α.re = x at hxy hβγ hβre
  generalize β.im - α.im = y at hxy hβγ hβim
  generalize γ.re - α.re = u at huv hβγ hre
  generalize γ.im - α.im = v at huv hβγ him
  -- 内積は L²/2（なす角が π/3），外積 c = xv - yu の2乗は 3L⁴/4
  have hdot : x * u + y * v = L ^ 2 / 2 := by linear_combination (hxy + huv - hβγ) / 2
  have hcross : (x * v - y * u) ^ 2 = 3 * L ^ 4 / 4 := by
    linear_combination (u ^ 2 + v ^ 2) * hxy + L ^ 2 * huv - (x * u + y * v + L ^ 2 / 2) * hdot
  refine ⟨2 * (x * v - y * u) / (√3 * L ^ 2), ?_, ?_⟩
  · field_simp
    linear_combination 4 * hcross - L ^ 4 * h3
  · have hs : 2 * (x * v - y * u) / (√3 * L ^ 2) * √3 = 2 * (x * v - y * u) / L ^ 2 := by
      field_simp
    have hu : u = x / 2 - 2 * (x * v - y * u) / L ^ 2 / 2 * y := by
      field_simp
      linear_combination (-2 * u) * hxy + 2 * x * hdot
    have hv : v = 2 * (x * v - y * u) / L ^ 2 / 2 * x + y / 2 := by
      field_simp
      linear_combination (-2 * v) * hxy + 2 * y * hdot
    apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, him, hβre, hβim]
    · linear_combination hu + y / 2 * hs
    · linear_combination hv - x / 2 * hs

/-- Q(β) が C 上にあることから，β - α = x + yi，L = PQ として L² + 4 = 4(x + y)。 -/
theorem sq_add_four_of_mem_C {β : ℂ} (hβ : β ∈ C) :
    dist α β ^ 2 + 4 = 4 * ((β - α).re + (β - α).im) := by
  rw [mem_C_iff_re_im] at hβ
  rw [dist_sq_eq]
  simp only [α, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at hβ ⊢
  linear_combination hβ

/-- R(γ)，γ = α + {1/2 + (s√3/2) i}(β - α) が C 上にあることから，
L² + 4 = 2(x + y) + 2s√3(x - y)。 -/
theorem sq_add_four_of_rotation_mem_C {β : ℂ} {s : ℝ} (hs : s ^ 2 = 1)
    (hγ : α + (1 / 2 + s * √3 / 2 * I) * (β - α) ∈ C) :
    dist α β ^ 2 + 4 =
      2 * ((β - α).re + (β - α).im) + 2 * s * √3 * ((β - α).re - (β - α).im) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : dist α β ^ 2 = (β - α).re ^ 2 + (β - α).im ^ 2 := by
    rw [dist_sq_eq, Complex.sub_re, Complex.sub_im]; ring
  rw [mem_C_iff_re_im] at hγ
  simp only [α, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im] at hγ hL ⊢
  linear_combination hγ + hL -
    ((β.re + 1) ^ 2 + (β.im + 1) ^ 2) / 4 * (s ^ 2 * h3 + 3 * hs)

/-- 2式から x + y = s√3(x - y)，よって L² = x² + y² = (2/3)(x + y)² = (2/3){(L² + 4)/4}²，
すなわち (L² + 4)² = 24L²。 -/
theorem sq_add_four_sq_eq {β : ℂ} {s : ℝ} (hs : s ^ 2 = 1)
    (h1 : dist α β ^ 2 + 4 = 4 * ((β - α).re + (β - α).im))
    (h2 : dist α β ^ 2 + 4 =
      2 * ((β - α).re + (β - α).im) + 2 * s * √3 * ((β - α).re - (β - α).im)) :
    (dist α β ^ 2 + 4) ^ 2 = 24 * dist α β ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : dist α β ^ 2 = (β - α).re ^ 2 + (β - α).im ^ 2 := by
    rw [dist_sq_eq, Complex.sub_re, Complex.sub_im]; ring
  generalize dist α β ^ 2 = D at h1 h2 hL ⊢
  generalize (β - α).re = x at h1 h2 hL
  generalize (β - α).im = y at h1 h2 hL
  have e : x + y = s * √3 * (x - y) := by linarith
  have e2 : (x + y) ^ 2 = 3 * (x - y) ^ 2 := by
    rw [e]; linear_combination (x - y) ^ 2 * (s ^ 2 * h3 + 3 * hs)
  linear_combination (D + 4 + 4 * (x + y)) * h1 - 24 * hL + 4 * e2

/-- (L² + 4)² = 24L²，L > 0 より L² + 4 = 2√6 L，すなわち L² - 2√6 L + 4 = 0。 -/
theorem quadratic_of_sq_add_four_sq_eq {L : ℝ} (hL : 0 < L) (h : (L ^ 2 + 4) ^ 2 = 24 * L ^ 2) :
    L ^ 2 - 2 * √6 * L + 4 = 0 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have : (L ^ 2 - 2 * √6 * L + 4) * (L ^ 2 + 2 * √6 * L + 4) = 0 := by
    linear_combination h - 4 * L ^ 2 * h6
  rcases mul_eq_zero.1 this with h' | h'
  · exact h'
  · nlinarith [mul_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)) hL]

/-- (3) 別解（複素数の回転）：考えられる正三角形の辺の長さは √6 - √2，√6 + √2 である。 -/
theorem part3 : sideLengths = {√6 - √2, √6 + √2} := by
  ext L
  constructor
  · rintro ⟨β, γ, hβ, hγ, h, rfl⟩
    obtain ⟨s, hs, hγ'⟩ := exists_rotation h
    rw [show γ = α + (1 / 2 + s * √3 / 2 * I) * (β - α) by linear_combination hγ'] at hγ
    exact eq_of_quadratic (quadratic_of_sq_add_four_sq_eq h.1
      (sq_add_four_sq_eq hs (sq_add_four_of_mem_C hβ) (sq_add_four_of_rotation_mem_C hs hγ)))
  · rintro (rfl | rfl)
    exacts [sub_mem_sideLengths, add_mem_sideLengths]

end Alt.Rotation

end NyushiMath.Kyushu.Y2026.LateScience.Problem05
