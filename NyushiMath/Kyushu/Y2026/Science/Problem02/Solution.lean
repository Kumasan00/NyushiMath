module

public import Mathlib
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 九州大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem02

open Complex MeasureTheory Set

/-- 線分上の点 z = t + ti。 -/
noncomputable def z (t : ℝ) : ℂ := t + t * I

/-- 条件：複素数 w は z = t + ti に対して z² - wz + 1 = 0 をみたす。 -/
def IsW (t : ℝ) (w : ℂ) : Prop := z t ^ 2 - w * z t + 1 = 0

/-- 軌跡 C：点 z = t + ti が線分 (-1 + √3)/2 ≤ t ≤ (1 + √3)/2 の上を動くとき，
z² - wz + 1 = 0 をみたす複素数 w 全体。 -/
noncomputable def C : Set ℂ := {w | ∃ t ∈ Icc ((-1 + √3) / 2) ((1 + √3) / 2), IsW t w}

/-- 軌跡 C，線分 OP₁，線分 OP₂ で囲まれる領域：C，OP₁，OP₂ のいずれの上にもない点のうち，
これらを横切らずに行ける範囲（C，OP₁，OP₂ の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（体積は変わらない）。 -/
noncomputable def region (P₁ P₂ : ℂ) : Set ℂ :=
  {p | p ∉ C ∪ segment ℝ 0 P₁ ∪ segment ℝ 0 P₂ ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ segment ℝ 0 P₁ ∪ segment ℝ 0 P₂)ᶜ p)}

/-- 領域を虚軸の周りに1回転させてできる立体：複素数平面を，虚軸を第1座標軸として座標空間の
平面 w ↦ (Im w, Re w, 0) とみなし，領域の点 w を第1座標軸（虚軸）の周りに角 θ だけ回転した点
(Im w, Re w cos θ, Re w sin θ) 全体。 -/
noncomputable def solid (P₁ P₂ : ℂ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ w ∈ region P₁ P₂, ∃ θ : ℝ, q = (w.im, w.re * Real.cos θ, w.re * Real.sin θ)}

/-- t ≠ 0 のとき z = t + ti ≠ 0。 -/
theorem z_ne_zero {t : ℝ} (ht : t ≠ 0) : z t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, zero_re] at this
  exact ht this

/-- z ≠ 0 なので，z² - wz + 1 = 0 の両辺を z で割って w = z + 1/z。 -/
theorem isW_iff_eq_add_inv {t : ℝ} (ht : t ≠ 0) {w : ℂ} : IsW t w ↔ w = z t + (z t)⁻¹ := by
  have hz := z_ne_zero ht
  unfold IsW
  constructor
  · intro h
    field_simp
    linear_combination -h
  · rintro rfl
    field_simp
    ring

/-- 分母を実数にして 1/z = 1/(t(1 + i)) = (1 - i)/(2t)。 -/
theorem inv_z {t : ℝ} (ht : t ≠ 0) : (z t)⁻¹ = (1 - I) / (2 * t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero two_ne_zero ht')]
  unfold z
  linear_combination (-(t : ℂ)) * I_sq

/-- t ≠ 0 のとき，w = x + yi が z² - wz + 1 = 0 をみたすのは x = t + 1/(2t)，y = t - 1/(2t)
のとき。 -/
theorem isW_iff {t : ℝ} (ht : t ≠ 0) {w : ℂ} :
    IsW t w ↔ w.re = t + 1 / (2 * t) ∧ w.im = t - 1 / (2 * t) := by
  rw [isW_iff_eq_add_inv ht, inv_z ht, Complex.ext_iff]
  have : (1 - I) / (2 * (t : ℂ)) = ((1 / (2 * t) : ℝ) : ℂ) - ((1 / (2 * t) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [this]
  simp [z, sub_eq_add_neg]

/-- t ≠ 0 のとき，z² - wz + 1 = 0 をみたす w はただ1つ存在する（P₁，P₂ が定まる）。 -/
theorem existsUnique_isW {t : ℝ} (ht : t ≠ 0) : ∃! w, IsW t w :=
  ⟨z t + (z t)⁻¹, (isW_iff_eq_add_inv ht).2 rfl, fun _ hw ↦ (isW_iff_eq_add_inv ht).1 hw⟩

/-- 1 < √3。 -/
theorem one_lt_sqrt_three : 1 < √3 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- t の範囲の下端 (-1 + √3)/2 は正。 -/
theorem t₂_pos : 0 < (-1 + √3) / 2 := by linarith [one_lt_sqrt_three]

/-- x = t + 1/(2t)，y = t - 1/(2t) のとき，x + y = 2t，x - y = 1/t を掛け合わせて
x² - y² = 2。 -/
theorem re_sq_sub_im_sq {t x y : ℝ} (ht : t ≠ 0) (hx : x = t + 1 / (2 * t))
    (hy : y = t - 1 / (2 * t)) : x ^ 2 - y ^ 2 = 2 := by
  have h1 : x + y = 2 * t := by rw [hx, hy]; ring
  have h2 : x - y = 1 / t := by rw [hx, hy]; field_simp; ring
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, h1, h2]
  field_simp

/-- y = t - 1/(2t) は t > 0 で t の増加関数。 -/
theorem strictMonoOn_y : StrictMonoOn (fun t : ℝ ↦ t - 1 / (2 * t)) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have : 1 / (2 * b) < 1 / (2 * a) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  simp only
  linarith

/-- t = (1 + √3)/2 のとき y = t - 1/(2t) = 1。 -/
theorem y_t₁ : (1 + √3) / 2 - 1 / (2 * ((1 + √3) / 2)) = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : 1 + √3 ≠ 0 := by linarith [one_lt_sqrt_three]
  field_simp
  linear_combination h3

/-- t = (-1 + √3)/2 のとき y = t - 1/(2t) = -1。 -/
theorem y_t₂ : (-1 + √3) / 2 - 1 / (2 * ((-1 + √3) / 2)) = -1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : -1 + √3 ≠ 0 := by linarith [one_lt_sqrt_three]
  field_simp
  linear_combination h3

/-- t > 0 のとき，y = t - 1/(2t) は増加で両端で -1，1 なので，
(-1 + √3)/2 ≤ t ≤ (1 + √3)/2 と -1 ≤ y ≤ 1 は同値。 -/
theorem mem_Icc_iff {t : ℝ} (ht : 0 < t) :
    t ∈ Icc ((-1 + √3) / 2) ((1 + √3) / 2) ↔ t - 1 / (2 * t) ∈ Icc (-1) 1 := by
  have h₁ : (0 : ℝ) < (1 + √3) / 2 := by linarith [one_lt_sqrt_three]
  have e₁ := strictMonoOn_y.le_iff_le (a := t) (b := (1 + √3) / 2) ht h₁
  have e₂ := strictMonoOn_y.le_iff_le (a := (-1 + √3) / 2) (b := t) t₂_pos ht
  simp only [y_t₁, y_t₂] at e₁ e₂
  simp only [mem_Icc, e₁, e₂]

/-- (1) w = x + yi とすると，軌跡 C は双曲線 x² - y² = 2 の x > 0 の部分のうち
-1 ≤ y ≤ 1 の弧（(√3, -1) から (√2, 0) を経て (√3, 1) に至る両端を含む弧）。 -/
theorem part1 : C = {w | w.re ^ 2 - w.im ^ 2 = 2 ∧ 0 < w.re ∧ w.im ∈ Icc (-1) 1} := by
  ext w
  constructor
  · rintro ⟨t, ht, hw⟩
    have ht0 : 0 < t := t₂_pos.trans_le ht.1
    obtain ⟨hx, hy⟩ := (isW_iff ht0.ne').1 hw
    refine ⟨re_sq_sub_im_sq ht0.ne' hx hy, by rw [hx]; positivity, ?_⟩
    rw [hy]
    exact (mem_Icc_iff ht0).1 ht
  · rintro ⟨h, hx, hy⟩
    -- x + y = 2t となる t をとる
    have hxy : 0 < w.re + w.im := by nlinarith
    set t := (w.re + w.im) / 2 with ht
    have ht0 : 0 < t := by positivity
    have hinv : 1 / (2 * t) = (w.re - w.im) / 2 := by
      rw [ht]
      field_simp
      linear_combination -h
    have hre : w.re = t + 1 / (2 * t) := by rw [hinv, ht]; ring
    have him : w.im = t - 1 / (2 * t) := by rw [hinv, ht]; ring
    exact ⟨t, (mem_Icc_iff ht0).2 (him ▸ hy), (isW_iff ht0.ne').2 ⟨hre, him⟩⟩

/-- P₁ = √3 + i。 -/
theorem P₁_eq {P₁ : ℂ} (h : IsW ((1 + √3) / 2) P₁) : P₁ = ⟨√3, 1⟩ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 1 + √3 ≠ 0 := by linarith [one_lt_sqrt_three]
  obtain ⟨hx, hy⟩ := (isW_iff (by linarith [one_lt_sqrt_three])).1 h
  apply Complex.ext
  · rw [hx]
    field_simp
    linear_combination -h3
  · rw [hy, y_t₁]

/-- P₂ = √3 - i。 -/
theorem P₂_eq {P₂ : ℂ} (h : IsW ((-1 + √3) / 2) P₂) : P₂ = ⟨√3, -1⟩ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : -1 + √3 ≠ 0 := by linarith [one_lt_sqrt_three]
  obtain ⟨hx, hy⟩ := (isW_iff (by linarith [one_lt_sqrt_three])).1 h
  apply Complex.ext
  · rw [hx]
    field_simp
    linear_combination -h3
  · rw [hy, y_t₂]

/-- 弧 C は x = √(2 + y²)（-1 ≤ y ≤ 1）。 -/
theorem mem_C_iff (x y : ℝ) : (⟨x, y⟩ : ℂ) ∈ C ↔ y ∈ Icc (-1) 1 ∧ x = √(2 + y ^ 2) := by
  rw [part1]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h, hx, hy⟩
    refine ⟨hy, ?_⟩
    rw [← Real.sqrt_sq hx.le]
    congr 1
    linarith
  · rintro ⟨hy, rfl⟩
    refine ⟨?_, by positivity, hy⟩
    rw [Real.sq_sqrt (by positivity)]
    ring

/-- 線分 OP₁ は x = √3 y（0 ≤ y ≤ 1）。 -/
theorem mem_segment₁_iff (x y : ℝ) :
    (⟨x, y⟩ : ℂ) ∈ segment ℝ 0 (⟨√3, 1⟩ : ℂ) ↔ y ∈ Icc 0 1 ∧ x = √3 * y := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, he⟩
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp only [smul_zero, zero_add, real_smul, re_ofReal_mul] at h1
    simp only [smul_zero, zero_add, real_smul, im_ofReal_mul, mul_one] at h2
    refine ⟨h2 ▸ hθ, ?_⟩
    rw [← h1, ← h2]
    ring
  · rintro ⟨hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    apply Complex.ext <;> simp only [smul_zero, zero_add, real_smul, re_ofReal_mul,
      im_ofReal_mul, mul_one]
    ring

/-- 線分 OP₂ は x = -√3 y（-1 ≤ y ≤ 0）。 -/
theorem mem_segment₂_iff (x y : ℝ) :
    (⟨x, y⟩ : ℂ) ∈ segment ℝ 0 (⟨√3, -1⟩ : ℂ) ↔ y ∈ Icc (-1) 0 ∧ x = -(√3 * y) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, he⟩
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp only [smul_zero, zero_add, real_smul, re_ofReal_mul] at h1
    simp only [smul_zero, zero_add, real_smul, im_ofReal_mul] at h2
    refine ⟨⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    rw [← h1, ← h2]
    ring
  · rintro ⟨hy, rfl⟩
    refine ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    apply Complex.ext <;> simp only [smul_zero, zero_add, real_smul, re_ofReal_mul,
      im_ofReal_mul] <;> ring

/-- 境界（C，OP₁，OP₂）は，-1 ≤ y ≤ 1 で x = √(2 + y²) または x = √3|y| の部分。 -/
theorem mem_boundary_iff (x y : ℝ) :
    (⟨x, y⟩ : ℂ) ∈ C ∪ segment ℝ 0 (⟨√3, 1⟩ : ℂ) ∪ segment ℝ 0 (⟨√3, -1⟩ : ℂ) ↔
      y ∈ Icc (-1) 1 ∧ (x = √(2 + y ^ 2) ∨ x = √3 * |y|) := by
  simp only [mem_union, mem_C_iff, mem_segment₁_iff, mem_segment₂_iff, mem_Icc]
  constructor
  · rintro ((⟨hy, h⟩ | ⟨hy, h⟩) | ⟨hy, h⟩)
    · exact ⟨hy, Or.inl h⟩
    · exact ⟨⟨by linarith, hy.2⟩, Or.inr (by rw [abs_of_nonneg hy.1, h])⟩
    · exact ⟨⟨hy.1, by linarith⟩, Or.inr (by rw [abs_of_nonpos hy.2, h]; ring)⟩
  · rintro ⟨hy, h | h⟩
    · exact Or.inl (Or.inl ⟨hy, h⟩)
    · rcases le_total 0 y with h0 | h0
      · exact Or.inl (Or.inr ⟨⟨h0, hy.2⟩, by rw [h, abs_of_nonneg h0]⟩)
      · exact Or.inr ⟨⟨hy.1, h0⟩, by rw [h, abs_of_nonpos h0]; ring⟩

/-- (√3|y|)² = 3y²。 -/
theorem sq_u (y : ℝ) : (√3 * |y|) ^ 2 = 3 * y ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]

/-- -1 ≤ y ≤ 1 のとき (√(2 + y²))² - (√3|y|)² = 2(1 - y²) ≥ 0 より √3|y| ≤ √(2 + y²)
（線分のほうが虚軸側）。 -/
theorem u_le_v {y : ℝ} (hy : y ∈ Icc (-1) 1) : √3 * |y| ≤ √(2 + y ^ 2) := by
  rw [Real.le_sqrt (by positivity) (by positivity), sq_u]
  nlinarith [hy.1, hy.2]

/-- -1 < y < 1 のとき √3|y| < √(2 + y²)（等号は y = ±1 のときだけ）。 -/
theorem u_lt_v {y : ℝ} (hy : y ∈ Ioo (-1) 1) : √3 * |y| < √(2 + y ^ 2) := by
  rw [Real.lt_sqrt (by positivity), sq_u]
  nlinarith [hy.1, hy.2]

/-- 囲まれる領域の特定：点 x + yi を (y, x) と並べ替えて `ℝ × ℝ` で表すと，C，OP₁，OP₂ で
囲まれる領域は -1 < y < 1，√3|y| < x < √(2 + y²) の部分。 -/
theorem preimage_region :
    (fun p : ℝ × ℝ ↦ (⟨p.2, p.1⟩ : ℂ)) ⁻¹' region ⟨√3, 1⟩ ⟨√3, -1⟩ =
      regionBetween (fun y ↦ √3 * |y|) (fun y ↦ √(2 + y ^ 2)) (Ioo (-1) 1) := by
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm with he
  have hfe : (fun p : ℝ × ℝ ↦ (⟨p.2, p.1⟩ : ℂ)) = e := rfl
  set B := C ∪ segment ℝ 0 (⟨√3, 1⟩ : ℂ) ∪ segment ℝ 0 (⟨√3, -1⟩ : ℂ) with hB
  have hS : ∀ y x : ℝ, (y, x) ∈ e ⁻¹' B ↔
      y ∈ Icc (-1) 1 ∧ (x = √(2 + y ^ 2) ∨ x = √3 * |y|) := fun y x ↦ mem_boundary_iff x y
  rw [hfe]
  change e ⁻¹' {P | P ∉ B ∧ Bornology.IsBounded (connectedComponentIn Bᶜ P)} = _
  rw [NyushiMath.preimage_enclosed e B]
  have hRS : regionBetween (fun y ↦ √3 * |y|) (fun y ↦ √(2 + y ^ 2)) (Ioo (-1) 1) ⊆
      (e ⁻¹' B)ᶜ := by
    rintro ⟨y, x⟩ ⟨_, h₁, h₂⟩ hmem
    obtain ⟨_, h | h⟩ := (hS y x).1 hmem
    · exact (ne_of_lt h₂) h
    · exact (ne_of_gt h₁) h
  have hKS : ∀ q : ℝ × ℝ, q.1 ∈ Icc (-1) 1 →
      q.2 ∈ Icc ((fun y ↦ √3 * |y|) q.1) ((fun y ↦ √(2 + y ^ 2)) q.1) → q ∈ (e ⁻¹' B)ᶜ →
      q ∈ regionBetween (fun y ↦ √3 * |y|) (fun y ↦ √(2 + y ^ 2)) (Ioo (-1) 1) := by
    rintro ⟨y, x⟩ hy ⟨h₁, h₂⟩ hq
    have hv : x ≠ √(2 + y ^ 2) := fun h ↦ hq ((hS y x).2 ⟨hy, Or.inl h⟩)
    have hu : x ≠ √3 * |y| := fun h ↦ hq ((hS y x).2 ⟨hy, Or.inr h⟩)
    refine ⟨⟨lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_⟩, lt_of_le_of_ne h₁ hu.symm,
      lt_of_le_of_ne h₂ hv⟩
    · -- y = -1 なら √3|y| = √(2 + y²) = √3 で，x = √3|y| となる
      rintro rfl
      refine hu (le_antisymm (h₂.trans_eq ?_) h₁)
      norm_num
    · rintro rfl
      refine hu (le_antisymm (h₂.trans_eq ?_) h₁)
      norm_num
  refine NyushiMath.enclosed_eq_regionBetween (by fun_prop) (by fun_prop)
    (fun y hy ↦ u_lt_v hy) hRS hKS ?_
  rintro ⟨y, x⟩ hpS hR
  rcases lt_or_ge x (√3 * |y|) with hx | hx
  · -- 線分より虚軸側：x が減る向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
      (fun t ht hq ↦ ?_)
    obtain ⟨hy, h | h⟩ := (hS _ _).1 hq <;> simp only [mul_zero, add_zero] at h hy
    · linarith [u_le_v hy]
    · linarith
  rcases lt_or_ge (√(2 + y ^ 2)) x with hx' | hx'
  · -- C より外側：x が増える向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
      (fun t ht hq ↦ ?_)
    obtain ⟨hy, h | h⟩ := (hS _ _).1 hq <;> simp only [mul_zero, add_zero] at h hy
    · linarith
    · linarith [u_le_v hy]
  by_cases hy : y ∈ Icc (-1) 1
  · exact absurd (hKS (y, x) hy ⟨hx, hx'⟩ hpS) hR
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with hy | hy
  · -- y < -1：y が減る向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
      (fun t ht hq ↦ ?_)
    obtain ⟨hy', -⟩ := (hS _ _).1 hq
    linarith [hy'.1]
  · -- y > 1：y が増える向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
      (fun t ht hq ↦ ?_)
    obtain ⟨hy', -⟩ := (hS _ _).1 hq
    linarith [hy'.2]

/-- w = x + yi が C，OP₁，OP₂ で囲まれる領域にあるのは，-1 < y < 1，√3|y| < x < √(2 + y²) の
とき。 -/
theorem mem_region_iff (w : ℂ) : w ∈ region ⟨√3, 1⟩ ⟨√3, -1⟩ ↔
    w.im ∈ Ioo (-1) 1 ∧ √3 * |w.im| < w.re ∧ w.re < √(2 + w.im ^ 2) := by
  have h := Set.ext_iff.1 preimage_region (w.im, w.re)
  simp only [mem_preimage, Complex.eta] at h
  rw [h]
  rfl

/-- 立体は，-1 < y < 1 で虚軸からの距離 r = √(a² + b²) が √3|y| < r < √(2 + y²) である点
(y, a, b) 全体。 -/
theorem solid_eq : solid ⟨√3, 1⟩ ⟨√3, -1⟩ = {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧
    3 * q.1 ^ 2 < q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 2 + q.1 ^ 2} := by
  ext ⟨y, a, b⟩
  simp only [solid, mem_region_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hy, h₁, h₂⟩, θ, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hsq : (w.re * Real.cos θ) ^ 2 + (w.re * Real.sin θ) ^ 2 = w.re ^ 2 := by
      linear_combination w.re ^ 2 * Real.sin_sq_add_cos_sq θ
    have hx0 : 0 ≤ √3 * |w.im| := by positivity
    refine ⟨hy, ?_, ?_⟩
    · rw [hsq, ← sq_u]
      exact pow_lt_pow_left₀ h₁ hx0 two_ne_zero
    · rw [hsq, ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 + w.im ^ 2)]
      exact pow_lt_pow_left₀ h₂ (hx0.trans h₁.le) two_ne_zero
  · rintro ⟨hy, h₁, h₂⟩
    -- ρ = √(a² + b²) とおき，(a, b) = (ρ cos θ, ρ sin θ) と表す
    set ρ := √(a ^ 2 + b ^ 2) with hρ
    have hρ2 : a ^ 2 + b ^ 2 = ρ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    obtain ⟨θ, hθ₁, hθ₂⟩ := NyushiMath.exists_polar hρ2
    refine ⟨⟨ρ, y⟩, ⟨hy, ?_, ?_⟩, θ, by rw [hθ₁, hθ₂]⟩
    · rw [hρ2, ← sq_u] at h₁
      exact lt_of_pow_lt_pow_left₀ 2 hρ0 h₁
    · rw [Real.lt_sqrt hρ0, ← hρ2]
      exact h₂

/-- 0 ≤ r₁ < r₂ のとき，円環 r₁² < y² + z² < r₂²（ワッシャー）の面積は π(r₂² - r₁²)。 -/
theorem volume_open_annulus {r₁ r₂ : ℝ} (h₀ : 0 ≤ r₁) (h₁ : r₁ < r₂) :
    volume {w : ℝ × ℝ | r₁ ^ 2 < w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 < r₂ ^ 2} =
      ENNReal.ofReal (Real.pi * (r₂ ^ 2 - r₁ ^ 2)) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hr₂ : 0 ≤ r₂ := h₀.trans h₁.le
  have hset : Complex.measurableEquivRealProd ⁻¹'
      {w : ℝ × ℝ | r₁ ^ 2 < w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 < r₂ ^ 2} =
      Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by
    ext z
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq, mem_sdiff,
      Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, hz, not_le]
    rw [sq_lt_sq₀ (norm_nonneg z) hr₂, sq_lt_sq₀ h₀ (norm_nonneg z), and_comm]
  have hball : volume (Metric.ball (0 : ℂ) r₂) = ENNReal.ofReal (Real.pi * r₂ ^ 2) := by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr₂, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hcball : volume (Metric.closedBall (0 : ℂ) r₁) = ENNReal.ofReal (Real.pi * r₁ ^ 2) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow h₀, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [hset, measure_sdiff (Metric.closedBall_subset_ball h₁)
    measurableSet_closedBall.nullMeasurableSet (by rw [hcball]; exact ENNReal.ofReal_ne_top),
    hball, hcball, ← ENNReal.ofReal_sub _ (by positivity), mul_sub]

/-- 虚軸に垂直な断面（外側の半径 √(2 + y²)，内側の半径 √3|y| のワッシャー）の面積
π((2 + y²) - 3y²) を積分して，体積は ∫_{-1}^1 π((2 + y²) - 3y²) dy。 -/
theorem volume_solid : (volume (solid ⟨√3, 1⟩ ⟨√3, -1⟩)).toReal =
    ∫ y in (-1 : ℝ)..1, Real.pi * ((2 + y ^ 2) - 3 * y ^ 2) := by
  rw [solid_eq]
  set S := {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧
    3 * q.1 ^ 2 < q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 2 + q.1 ^ 2} with hS
  have hsq : Continuous fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hu : Continuous fun q : ℝ × ℝ × ℝ ↦ 3 * q.1 ^ 2 := by fun_prop
  have hv : Continuous fun q : ℝ × ℝ × ℝ ↦ 2 + q.1 ^ 2 := by fun_prop
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_lt hu.measurable hsq.measurable).inter
        (measurableSet_lt hsq.measurable hv.measurable))
  have hSb : Bornology.IsBounded S := by
    refine ((Metric.isBounded_Icc (-1 : ℝ) 1).prod
      ((Metric.isBounded_Icc (-2 : ℝ) 2).prod (Metric.isBounded_Icc (-2 : ℝ) 2))).subset ?_
    rintro ⟨y, a, b⟩ ⟨hy, h₀, h₁⟩
    have hy2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    refine ⟨Ioo_subset_Icc_self hy, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  rw [NyushiMath.volume_eq_integral_slice hSm hSb (by norm_num)
      fun q hq ↦ Ioo_subset_Icc_self hq.1,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have h2 : 0 ≤ 2 + y ^ 2 := by positivity
  have hslice : {w : ℝ × ℝ | (y, w) ∈ S} = {w : ℝ × ℝ | (√3 * |y|) ^ 2 < w.1 ^ 2 + w.2 ^ 2 ∧
      w.1 ^ 2 + w.2 ^ 2 < √(2 + y ^ 2) ^ 2} := by
    ext w
    simp only [hS, mem_ofPred_eq, hy, true_and, sq_u, Real.sq_sqrt h2]
  have hlt : 3 * y ^ 2 < 2 + y ^ 2 := by nlinarith [hy.1, hy.2]
  rw [hslice, volume_open_annulus (by positivity) (u_lt_v hy), sq_u, Real.sq_sqrt h2,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (by linarith))]

/-- ∫_{-1}^1 π((2 + y²) - 3y²) dy = ∫_{-1}^1 2π(1 - y²) dy = 8π/3。 -/
theorem integral_value : ∫ y in (-1 : ℝ)..1, Real.pi * ((2 + y ^ 2) - 3 * y ^ 2) =
    8 * Real.pi / 3 := by
  have : (fun y : ℝ ↦ Real.pi * ((2 + y ^ 2) - 3 * y ^ 2)) =
      fun y ↦ 2 * Real.pi * (1 - y ^ 2) := by
    funext y
    ring
  rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _), integral_pow,
    intervalIntegral.integral_const]
  norm_num
  ring

/-- (2) t = (1 + √3)/2 のときの w を P₁，t = (-1 + √3)/2 のときの w を P₂ とすると，
軌跡 C，線分 OP₁，線分 OP₂ で囲まれる領域を虚軸の周りに1回転させてできる立体の体積は 8π/3。 -/
theorem part2 (P₁ P₂ : ℂ) (h₁ : IsW ((1 + √3) / 2) P₁) (h₂ : IsW ((-1 + √3) / 2) P₂) :
    (volume (solid P₁ P₂)).toReal = 8 * Real.pi / 3 := by
  rw [P₁_eq h₁, P₂_eq h₂, volume_solid, integral_value]

namespace Alt.Cone

/-- 0 ≤ r のとき，円板 y² + z² < r² の面積は πr²。 -/
theorem volume_disk {r : ℝ} (hr : 0 ≤ r) :
    volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hset : Complex.measurableEquivRealProd ⁻¹' {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} =
      Metric.ball 0 r := by
    ext z
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq,
      Metric.mem_ball, dist_zero_right, hz]
    exact sq_lt_sq₀ (norm_nonneg z) hr
  rw [hset, Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- 0 ≤ r のとき，円板 y² + z² ≤ r²（境界を含む）の面積は πr²。 -/
theorem volume_closedDisk {r : ℝ} (hr : 0 ≤ r) :
    volume {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hset : Complex.measurableEquivRealProd ⁻¹' {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2} =
      Metric.closedBall 0 r := by
    ext z
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq,
      Metric.mem_closedBall, dist_zero_right, hz]
    exact sq_le_sq₀ (norm_nonneg z) hr
  rw [hset, Complex.volume_closedBall, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- 立体は，C，虚軸，2直線 y = ±1 で囲まれた部分を回転させた立体（-1 < y < 1，r² < 2 + y²）から，
2つの直角三角形 OHP₁，OH'P₂ を回転させた円錐（-1 < y < 1，r² ≤ 3y²）を除いたもの。 -/
theorem solid_eq_diff : solid ⟨√3, 1⟩ ⟨√3, -1⟩ =
    {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 2 + q.1 ^ 2} \
      {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 3 * q.1 ^ 2} := by
  rw [solid_eq]
  ext q
  simp only [mem_ofPred_eq, mem_sdiff, not_and, not_le]
  constructor
  · rintro ⟨hy, h₁, h₂⟩
    exact ⟨⟨hy, h₂⟩, fun _ ↦ h₁⟩
  · rintro ⟨⟨hy, h₂⟩, h₁⟩
    exact ⟨hy, h₁ hy, h₂⟩

/-- C，虚軸，2直線 y = ±1 で囲まれた部分を回転させた立体は有界。 -/
theorem isBounded_outer : Bornology.IsBounded
    {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 2 + q.1 ^ 2} := by
  refine ((Metric.isBounded_Icc (-1 : ℝ) 1).prod
    ((Metric.isBounded_Icc (-2 : ℝ) 2).prod (Metric.isBounded_Icc (-2 : ℝ) 2))).subset ?_
  rintro ⟨y, a, b⟩ ⟨hy, h₁⟩
  have hy2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
  refine ⟨Ioo_subset_Icc_self hy, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- C，虚軸，2直線 y = ±1 で囲まれた部分を回転させた立体の体積は
π∫_{-1}^1 (2 + y²) dy = 14π/3。 -/
theorem volume_outer :
    (volume {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 2 + q.1 ^ 2}).toReal =
      14 * Real.pi / 3 := by
  set S := {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 2 + q.1 ^ 2} with hS
  have hsq : Continuous fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hv : Continuous fun q : ℝ × ℝ × ℝ ↦ 2 + q.1 ^ 2 := by fun_prop
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_lt hsq.measurable hv.measurable)
  rw [NyushiMath.volume_eq_integral_slice hSm isBounded_outer (by norm_num)
      fun q hq ↦ Ioo_subset_Icc_self hq.1]
  have hint : ∫ y in (-1 : ℝ)..1, (volume {w : ℝ × ℝ | (y, w) ∈ S}).toReal =
      ∫ y in (-1 : ℝ)..1, Real.pi * (2 + y ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have h2 : 0 ≤ 2 + y ^ 2 := by positivity
    have hslice : {w : ℝ × ℝ | (y, w) ∈ S} =
        {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 < √(2 + y ^ 2) ^ 2} := by
      ext w
      simp only [hS, mem_ofPred_eq, hy, true_and, Real.sq_sqrt h2]
    rw [hslice, volume_disk (Real.sqrt_nonneg _), Real.sq_sqrt h2,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hint, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _), integral_pow,
    intervalIntegral.integral_const]
  norm_num
  ring

/-- 2つの直角三角形 OHP₁，OH'P₂（H = i，H' = -i）を回転させてできる2つの円錐（底面の半径 √3，
高さ 1）の体積の和は π∫_{-1}^1 3y² dy = 2π。 -/
theorem volume_cones :
    (volume {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 3 * q.1 ^ 2}).toReal =
      2 * Real.pi := by
  set S := {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 3 * q.1 ^ 2} with hS
  have hsq : Continuous fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hu : Continuous fun q : ℝ × ℝ × ℝ ↦ 3 * q.1 ^ 2 := by fun_prop
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_le hsq.measurable hu.measurable)
  have hSb : Bornology.IsBounded S := by
    refine ((Metric.isBounded_Icc (-1 : ℝ) 1).prod
      ((Metric.isBounded_Icc (-2 : ℝ) 2).prod (Metric.isBounded_Icc (-2 : ℝ) 2))).subset ?_
    rintro ⟨y, a, b⟩ ⟨hy, h₁⟩
    have hy2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    refine ⟨Ioo_subset_Icc_self hy, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  rw [NyushiMath.volume_eq_integral_slice hSm hSb (by norm_num)
      fun q hq ↦ Ioo_subset_Icc_self hq.1]
  have hint : ∫ y in (-1 : ℝ)..1, (volume {w : ℝ × ℝ | (y, w) ∈ S}).toReal =
      ∫ y in (-1 : ℝ)..1, Real.pi * (3 * y ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hslice : {w : ℝ × ℝ | (y, w) ∈ S} =
        {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ (√3 * |y|) ^ 2} := by
      ext w
      simp only [hS, mem_ofPred_eq, hy, true_and, sq_u]
    rw [hslice, volume_closedDisk (by positivity), sq_u, ENNReal.toReal_ofReal (by positivity)]
  rw [hint, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- (2) 別解（円錐の体積を引く）：C，虚軸，2直線 y = ±1 で囲まれた部分を回転させた立体の
体積 14π/3 から，2つの円錐の体積 2π を引いて，体積は 8π/3。 -/
theorem part2 (P₁ P₂ : ℂ) (h₁ : IsW ((1 + √3) / 2) P₁) (h₂ : IsW ((-1 + √3) / 2) P₂) :
    (volume (solid P₁ P₂)).toReal = 8 * Real.pi / 3 := by
  set A := {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 2 + q.1 ^ 2} with hA
  set B := {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-1) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 3 * q.1 ^ 2} with hB
  have hBA : B ⊆ A := by
    rintro ⟨y, a, b⟩ ⟨hy, h⟩
    exact ⟨hy, by nlinarith [hy.1, hy.2]⟩
  have hsq : Continuous fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hu : Continuous fun q : ℝ × ℝ × ℝ ↦ 3 * q.1 ^ 2 := by fun_prop
  have hBm : MeasurableSet B :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_le hsq.measurable hu.measurable)
  have hAfin : volume A ≠ ⊤ := isBounded_outer.measure_lt_top.ne
  rw [P₁_eq h₁, P₂_eq h₂, solid_eq_diff, ← hA, ← hB,
    measure_sdiff hBA hBm.nullMeasurableSet (ne_top_of_le_ne_top hAfin (measure_mono hBA)),
    ENNReal.toReal_sub_of_le (measure_mono hBA) hAfin, volume_outer, volume_cones]
  ring

end Alt.Cone

end NyushiMath.Kyushu.Y2026.Science.Problem02
