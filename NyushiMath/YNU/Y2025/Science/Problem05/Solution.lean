module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 横浜国立大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem05

open MeasureTheory Real
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の式：x = g(y)，g(y) = y²。 -/
def g (y : ℝ) : ℝ := y ^ 2

/-- 曲線 C: x = y²。 -/
def C : Set Plane := {P | P 0 = g (P 1)}

/-- 点 (t², t) における C の法線 ℓ：点 (t², t) を通り，その点における C の接線
（方向ベクトル (g'(t), 1)）に垂直な直線。すなわち，ベクトル P - (t², t) が (g'(t), 1) と
直交する点 P 全体。 -/
noncomputable def normal (t : ℝ) : Set Plane :=
  {P | ⟪P - !₂[t ^ 2, t], !₂[deriv g t, 1]⟫_ℝ = 0}

/-- 直線 x = 1。 -/
def lineX1 : Set Plane := {P | P 0 = 1}

/-- 曲線 C と直線 x = 1 で囲まれる領域 D：C 上にも直線 x = 1 上にもない点のうち，C と直線
x = 1 を横切らずに行ける範囲（C と直線 x = 1 の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def D : Set Plane :=
  closure {P | P ∉ C ∪ lineX1 ∧ Bornology.IsBounded (connectedComponentIn (C ∪ lineX1)ᶜ P)}

/-- 実数 t が t ≤ 0 をみたしながら動くとき，法線 ℓ が通過する領域 E。 -/
noncomputable def E : Set Plane := ⋃ (t : ℝ) (_ : t ≤ 0), normal t

/-- dx/dy = 2y：g'(t) = 2t。 -/
theorem deriv_g (t : ℝ) : deriv g t = 2 * t := by
  have : g = fun y ↦ y ^ 2 := rfl
  rw [this, deriv_pow_field, Nat.cast_ofNat, pow_one]

/-- (1) 法線 ℓ の方程式は y = -2tx + 2t³ + t。 -/
theorem part1 (t : ℝ) : normal t = {P | P 1 = -2 * t * P 0 + 2 * t ^ 3 + t} := by
  ext P
  -- 法線の条件は (x - t²)・2t + (y - t)・1 = 0
  have h : ⟪P - !₂[t ^ 2, t], !₂[deriv g t, 1]⟫_ℝ = (P 0 - t ^ 2) * (2 * t) + (P 1 - t) := by
    rw [deriv_g]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, Matrix.vecHead,
      Matrix.vecTail]
    ring
  simp only [normal, Set.mem_ofPred_eq, h]
  constructor <;> intro h' <;> linarith

/-- 平面の点 (x, y) を `ℝ × ℝ` の元 (x, y) とみなしたとき，C と直線 x = 1 の和集合は
x = y² または x = 1 の点全体。 -/
theorem preimage_C_union_lineX1 :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' (C ∪ lineX1) =
      {q | q.1 = q.2 ^ 2 ∨ q.1 = 1} := rfl

/-- 領域 D（平面の点 (x, y) を `ℝ × ℝ` の元とみなす）は，0 ≤ x ≤ 1 で -√x ≤ y ≤ √x の部分。 -/
theorem preimage_D :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' D =
      {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc (-√p.1) (√p.1)} := by
  rw [D, NyushiMath.preimage_toLp_fin_two_closure_enclosed, preimage_C_union_lineX1]
  refine NyushiMath.closure_enclosed_eq_between continuous_sqrt.neg continuous_sqrt
    zero_lt_one (fun x hx ↦ ?_) ?_ ?_ ?_
  · -- 0 < x < 1 で -√x < √x
    have := Real.sqrt_pos.2 hx.1
    change -√x < √x
    linarith
  · -- 0 < x < 1，-√x < y < √x の部分は C とも直線 x = 1 とも交わらない
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ hq
    have hy : y ^ 2 < x := Real.sq_lt.2 ⟨h₁, h₂⟩
    rcases hq with hq | hq
    · exact hy.ne' hq
    · exact hx.2.ne hq
  · -- 境界を含めた部分のうち C 上にも直線 x = 1 上にもない点は，0 < x < 1，-√x < y < √x
    rintro ⟨x, y⟩ hx hy hq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hq hx hy
    have hy' : y ^ 2 < x := lt_of_le_of_ne ((Real.sq_le hx.1).2 hy) (Ne.symm hq.1)
    exact ⟨⟨by nlinarith, lt_of_le_of_ne hx.2 hq.2⟩, (Real.sq_lt.1 hy').1, (Real.sq_lt.1 hy').2⟩
  · -- 囲まれた部分の外の点を含む連結成分は有界でない
    rintro ⟨x, y⟩ hq hR
    simp only [Set.mem_ofPred_eq, not_or] at hq
    rcases lt_or_gt_of_ne hq.1 with h | h
    · -- 放物線の左側：y > 0 なら上へ，y < 0 なら下へ，y = 0 なら左へ
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_
        dsimp only at hqx ⊢
        rcases hq' with hq' | hq'
        · nlinarith
        · exact absurd (hqx ▸ hq') hq.2
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_left fun q hq' hqy ↦ ?_
        dsimp only at h hqy hq'
        rcases hq' with hq' | hq' <;> nlinarith
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_
        dsimp only at hqx ⊢
        rcases hq' with hq' | hq'
        · nlinarith
        · exact absurd (hqx ▸ hq') hq.2
    · -- 放物線の内側で囲まれた部分の外にあれば x > 1 なので，右へ
      have hx : 1 < x := by
        by_contra hx
        push Not at hx
        refine hR ⟨⟨by nlinarith, lt_of_le_of_ne hx hq.2⟩, (Real.sq_lt.1 h).1, (Real.sq_lt.1 h).2⟩
      refine NyushiMath.not_isBounded_connectedComponentIn_of_right fun q hq' hqy ↦ ?_
      dsimp only at hqy hq' ⊢
      rcases hq' with hq' | hq'
      · rw [hqy] at hq'
        linarith
      · linarith

/-- 領域 D は，0 ≤ x ≤ 1 で -√x ≤ y ≤ √x の部分。 -/
theorem mem_D_iff (P : Plane) : P ∈ D ↔ P 0 ∈ Set.Icc 0 1 ∧ P 1 ∈ Set.Icc (-√(P 0)) (√(P 0)) := by
  have h : (!₂[P 0, P 1] : Plane) = P := by
    ext i
    fin_cases i <;> rfl
  have := congrArg (fun S ↦ (P 0, P 1) ∈ S) preimage_D
  simp only [Set.mem_preimage, h] at this
  exact Iff.of_eq this

/-- 点 (X, Y) が E に含まれるのは，t の3次方程式 2t³ + (1 - 2X)t - Y = 0 が t ≤ 0 の実数解を
もつとき。 -/
theorem mem_E_iff (P : Plane) :
    P ∈ E ↔ ∃ t ≤ 0, 2 * t ^ 3 + (1 - 2 * P 0) * t - P 1 = 0 := by
  simp only [E, Set.mem_iUnion, part1, Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- f(t) = 2t³ + (1 - 2X)t - Y は t → -∞ で -∞ に発散するから，t₀ ≤ 0 で f(t₀) ≥ 0 ならば，
f(t) = 0 は t ≤ t₀ に実数解をもつ。 -/
theorem exists_root_of_nonneg {X Y t₀ : ℝ} (ht₀ : t₀ ≤ 0)
    (h : 0 ≤ 2 * t₀ ^ 3 + (1 - 2 * X) * t₀ - Y) :
    ∃ t ≤ 0, 2 * t ^ 3 + (1 - 2 * X) * t - Y = 0 := by
  -- T = -R（R = 1 + |Y| + |1 - 2X| - t₀）で f(T) ≤ 0
  set R := 1 + |Y| + |1 - 2 * X| - t₀ with hR
  have hR1 : 1 ≤ R := by linarith [abs_nonneg Y, abs_nonneg (1 - 2 * X)]
  have hY := neg_abs_le Y
  have hX := neg_abs_le (1 - 2 * X)
  have hX' := le_abs_self (1 - 2 * X)
  have hRR : R ≤ R ^ 2 := by nlinarith
  have hRRR : R ^ 2 ≤ R ^ 3 := by nlinarith
  have hT : 2 * (-R) ^ 3 + (1 - 2 * X) * (-R) - Y ≤ 0 := by
    have h₁ : |1 - 2 * X| * R ≤ R ^ 3 := by
      have : |1 - 2 * X| ≤ R ^ 2 := by linarith [abs_nonneg Y]
      nlinarith
    have h₂ : (1 - 2 * X) * R ≥ -(|1 - 2 * X| * R) := by nlinarith
    nlinarith [abs_nonneg Y]
  have hTt : -R ≤ t₀ := by linarith [abs_nonneg Y, abs_nonneg (1 - 2 * X)]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hTt
    (f := fun t ↦ 2 * t ^ 3 + (1 - 2 * X) * t - Y) (by fun_prop) ⟨hT, h⟩
  exact ⟨t, ht.2.trans ht₀, hft⟩

/-- X ≤ 1/2 のとき，f(t) = 2t³ + (1 - 2X)t - Y は単調増加だから，f(t) = 0 が t ≤ 0 に実数解を
もつ条件は f(0) ≥ 0，すなわち Y ≤ 0。 -/
theorem exists_root_iff_of_le {X Y : ℝ} (hX : X ≤ 1 / 2) :
    (∃ t ≤ 0, 2 * t ^ 3 + (1 - 2 * X) * t - Y = 0) ↔ Y ≤ 0 := by
  constructor
  · rintro ⟨t, ht, h⟩
    -- f(0) ≥ f(t) = 0
    have h₁ : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
    have h₂ : (1 - 2 * X) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ht
    linarith
  · intro hY
    exact exists_root_of_nonneg le_rfl (by linarith)

/-- X > 1/2 のとき，s = √((2X - 1)/6) とおくと 1 - 2X = -6s² で，t ≤ 0 における
f(t) = 2t³ - 6s²t - Y の最大値は極大値 f(-s) = 4s³ - Y：f(-s) - f(t) = -2(t + s)²(t - 2s) ≥ 0。 -/
theorem le_max {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0) : 2 * t ^ 3 - 6 * s ^ 2 * t ≤ 4 * s ^ 3 := by
  have : 4 * s ^ 3 - (2 * t ^ 3 - 6 * s ^ 2 * t) = -2 * (t + s) ^ 2 * (t - 2 * s) := by ring
  nlinarith [sq_nonneg (t + s), mul_nonneg (sq_nonneg (t + s)) (by linarith : 0 ≤ 2 * s - t)]

/-- a ≥ 0 のとき a^(3/2) = a√a。 -/
theorem rpow_three_halves {a : ℝ} (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- X > 1/2 のとき，s = √((2X - 1)/6) とおくと，極大値 f(-s) + Y = 4s³ は (√6/9)(2X - 1)^(3/2)。 -/
theorem max_eq {X : ℝ} (hX : 1 / 2 < X) :
    4 * √((2 * X - 1) / 6) ^ 3 = √6 / 9 * (2 * X - 1) ^ ((3 : ℝ) / 2) := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6p : 0 < √6 := by positivity
  have ha := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * X - 1)
  rw [rpow_three_halves (by linarith), Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 6), div_pow]
  rw [show (2 * X - 1) * √(2 * X - 1) = √(2 * X - 1) ^ 3 by rw [pow_succ, ha],
    show √6 ^ 3 = 6 * √6 by rw [pow_succ, h6]]
  field_simp
  linear_combination (-6 * √(2 * X - 1) ^ 3) * h6

/-- X > 1/2 のとき，f(t) = 2t³ + (1 - 2X)t - Y = 0 が t ≤ 0 に実数解をもつ条件は，極大値
f(-√((2X - 1)/6)) ≥ 0，すなわち Y ≤ (√6/9)(2X - 1)^(3/2)。 -/
theorem exists_root_iff_of_gt {X Y : ℝ} (hX : 1 / 2 < X) :
    (∃ t ≤ 0, 2 * t ^ 3 + (1 - 2 * X) * t - Y = 0) ↔
      Y ≤ √6 / 9 * (2 * X - 1) ^ ((3 : ℝ) / 2) := by
  set s := √((2 * X - 1) / 6) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (2 * X - 1) / 6 := Real.sq_sqrt (by linarith)
  have h1 : 1 - 2 * X = -6 * s ^ 2 := by linarith
  rw [← max_eq hX]
  constructor
  · rintro ⟨t, ht, h⟩
    have := le_max hs0 ht
    rw [h1] at h
    linarith
  · intro hY
    refine exists_root_of_nonneg (t₀ := -s) (by linarith) ?_
    rw [h1]
    linarith [show 2 * (-s) ^ 3 + -6 * s ^ 2 * (-s) = 4 * s ^ 3 by ring]

/-- 1/2 < x ≤ 1 では (√x)² - ((√6/9)(2x - 1)^(3/2))² = (2 - x)(4x + 1)²/27 > 0 だから，
(√6/9)(2x - 1)^(3/2) < √x。 -/
theorem lt_sqrt {x : ℝ} (hx : 1 / 2 < x) (hx1 : x ≤ 1) :
    √6 / 9 * (2 * x - 1) ^ ((3 : ℝ) / 2) < √x := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have ha : √(2 * x - 1) ^ 2 = 2 * x - 1 := Real.sq_sqrt (by linarith)
  have hx' : √x ^ 2 = x := Real.sq_sqrt (by linarith)
  rw [rpow_three_halves (by linarith)]
  refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg x) ?_
  have h : (√6 / 9 * ((2 * x - 1) * √(2 * x - 1))) ^ 2 = 2 * (2 * x - 1) ^ 3 / 27 := by
    rw [mul_pow, div_pow, h6, mul_pow, ha]
    ring
  rw [h, hx']
  -- x - 2(2x - 1)³/27 = (2 - x)(4x + 1)²/27
  have : x - 2 * (2 * x - 1) ^ 3 / 27 = (2 - x) * (4 * x + 1) ^ 2 / 27 := by ring
  have : 0 < (2 - x) * (4 * x + 1) ^ 2 := by
    have : 0 < 4 * x + 1 := by linarith
    have : 0 < 2 - x := by linarith
    positivity
  linarith

/-- (2) D と E の共通部分は，0 ≤ x ≤ 1/2 では -√x ≤ y ≤ 0，1/2 ≤ x ≤ 1 では
-√x ≤ y ≤ (√6/9)(2x - 1)^(3/2) の部分。 -/
theorem part2 :
    D ∩ E = {P | (P 0 ∈ Set.Icc 0 (1 / 2) ∧ P 1 ∈ Set.Icc (-√(P 0)) 0) ∨
      (P 0 ∈ Set.Icc (1 / 2) 1 ∧
        P 1 ∈ Set.Icc (-√(P 0)) (√6 / 9 * (2 * P 0 - 1) ^ ((3 : ℝ) / 2)))} := by
  ext P
  simp only [Set.mem_inter_iff, mem_D_iff, mem_E_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx₀, hx₁⟩, hy₁, hy₂⟩, hE⟩
    rcases le_or_gt (P 0) (1 / 2) with hx | hx
    · -- [1] X ≤ 1/2 のとき，Y ≤ 0
      exact Or.inl ⟨⟨hx₀, hx⟩, hy₁, (exists_root_iff_of_le hx).1 hE⟩
    · -- [2] X > 1/2 のとき，Y ≤ (√6/9)(2X - 1)^(3/2)
      exact Or.inr ⟨⟨hx.le, hx₁⟩, hy₁, (exists_root_iff_of_gt hx).1 hE⟩
  · rintro (⟨⟨hx₀, hx⟩, hy₁, hy₂⟩ | ⟨⟨hx, hx₁⟩, hy₁, hy₂⟩)
    · -- 0 ≤ x ≤ 1/2，-√x ≤ y ≤ 0 は D に含まれ，E にも含まれる
      exact ⟨⟨⟨hx₀, by linarith⟩, hy₁, hy₂.trans (Real.sqrt_nonneg _)⟩,
        (exists_root_iff_of_le hx).2 hy₂⟩
    rcases eq_or_lt_of_le hx with hx' | hx'
    · -- x = 1/2 では (√6/9)(2x - 1)^(3/2) = 0 なので [1] の場合
      have hy : P 1 ≤ 0 := by
        rw [← hx', show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num,
          Real.zero_rpow (by norm_num), mul_zero] at hy₂
        exact hy₂
      exact ⟨⟨⟨by linarith, hx₁⟩, hy₁, hy.trans (Real.sqrt_nonneg _)⟩,
        (exists_root_iff_of_le hx'.symm.le).2 hy⟩
    · -- 1/2 < x ≤ 1 では (√6/9)(2x - 1)^(3/2) < √x
      exact ⟨⟨⟨by linarith, hx₁⟩, hy₁, hy₂.trans (lt_sqrt hx' hx₁).le⟩,
        (exists_root_iff_of_gt hx').2 hy₂⟩

/-- 上側の境界 y = (√6/9)(2x - 1)^(3/2) は連続。 -/
theorem continuous_curve : Continuous fun x : ℝ ↦ √6 / 9 * (2 * x - 1) ^ ((3 : ℝ) / 2) :=
  continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp (by fun_prop))

/-- 連続な2曲線 y = u(x)，y = v(x) で挟まれた a ≤ x ≤ b の部分はコンパクト。 -/
theorem isCompact_between {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (a b : ℝ) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hu.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hv.comp continuous_fst))))
    (NyushiMath.isBounded_between hu hv a b)

/-- ∫_0^1 √x dx = [(2/3)x^(3/2)]_0^1 = 2/3。 -/
theorem integral_sqrt : ∫ x in (0 : ℝ)..1, √x = 2 / 3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- ∫_{1/2}^1 (√6/9)(2x - 1)^(3/2) dx = (√6/9)・(1/2)・[(2/5)u^(5/2)]_0^1 = √6/45。 -/
theorem integral_curve :
    ∫ x in (1 / 2 : ℝ)..1, √6 / 9 * (2 * x - 1) ^ ((3 : ℝ) / 2) = √6 / 45 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun u ↦ u ^ ((3 : ℝ) / 2)) (by norm_num : (2 : ℝ) ≠ 0),
    integral_rpow (Or.inl (by norm_num))]
  norm_num
  ring

/-- (3) D と E の共通部分の面積は 2/3 + √6/45。 -/
theorem part3 : (volume (D ∩ E)).toReal = 2 / 3 + √6 / 45 := by
  rw [part2, ← NyushiMath.volume_preimage_toLp_fin_two]
  -- 直線 x = 1/2 で 0 ≤ x ≤ 1/2 の部分と 1/2 ≤ x ≤ 1 の部分に分ける
  have hsplit : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹'
      {P | (P 0 ∈ Set.Icc 0 (1 / 2) ∧ P 1 ∈ Set.Icc (-√(P 0)) 0) ∨
        (P 0 ∈ Set.Icc (1 / 2) 1 ∧
          P 1 ∈ Set.Icc (-√(P 0)) (√6 / 9 * (2 * P 0 - 1) ^ ((3 : ℝ) / 2)))} =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 / 2) ∧ p.2 ∈ Set.Icc (-√p.1) 0} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 / 2) 1 ∧
          p.2 ∈ Set.Icc (-√p.1) (√6 / 9 * (2 * p.1 - 1) ^ ((3 : ℝ) / 2))} := rfl
  have hinter : {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 / 2) ∧ p.2 ∈ Set.Icc (-√p.1) 0} ∩
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 / 2) 1 ∧
        p.2 ∈ Set.Icc (-√p.1) (√6 / 9 * (2 * p.1 - 1) ^ ((3 : ℝ) / 2))} ⊆
      {p | 1 * p.1 + 0 * p.2 = 1 / 2} := by
    rintro p ⟨⟨⟨-, h₁⟩, -⟩, ⟨h₂, -⟩, -⟩
    simp only [Set.mem_ofPred_eq, one_mul, zero_mul, add_zero]
    linarith
  rw [hsplit, NyushiMath.volume_union_of_inter_subset_line
      (isCompact_between (u := fun x ↦ -√x) continuous_sqrt.neg continuous_const 0 (1 / 2))
      (isCompact_between (u := fun x ↦ -√x) continuous_sqrt.neg continuous_curve (1 / 2) 1)
      (Or.inl one_ne_zero) (1 / 2) hinter]
  -- 面積は ∫_0^{1/2} {0 - (-√x)} dx + ∫_{1/2}^1 {(√6/9)(2x - 1)^(3/2) - (-√x)} dx
  rw [NyushiMath.area_between (f := fun x ↦ -√x) continuous_sqrt.neg.measurable measurable_const
      (by norm_num) continuous_sqrt.neg.integrableOn_Icc continuous_const.integrableOn_Icc
      fun x _ ↦ neg_nonpos.2 (Real.sqrt_nonneg x),
    NyushiMath.area_between (f := fun x ↦ -√x) continuous_sqrt.neg.measurable
      continuous_curve.measurable (by norm_num) continuous_sqrt.neg.integrableOn_Icc
      continuous_curve.integrableOn_Icc fun x hx ↦ ?_]
  · -- = ∫_0^1 √x dx + ∫_{1/2}^1 (√6/9)(2x - 1)^(3/2) dx
    have h := intervalIntegral.integral_add_adjacent_intervals
      (continuous_sqrt.intervalIntegrable (μ := volume) 0 (1 / 2))
      (continuous_sqrt.intervalIntegrable (μ := volume) (1 / 2) 1)
    rw [integral_sqrt] at h
    simp only [sub_neg_eq_add, zero_add]
    rw [intervalIntegral.integral_add (continuous_curve.intervalIntegrable _ _)
        (continuous_sqrt.intervalIntegrable _ _), integral_curve]
    linarith
  · -- 1/2 ≤ x ≤ 1 で -√x ≤ 0 ≤ (√6/9)(2x - 1)^(3/2)
    have : 0 ≤ 2 * x - 1 := by linarith [hx.1]
    have : 0 ≤ √6 / 9 * (2 * x - 1) ^ ((3 : ℝ) / 2) := by positivity
    linarith [Real.sqrt_nonneg x]

end NyushiMath.YNU.Y2025.Science.Problem05
