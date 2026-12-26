module

public import Mathlib
import NyushiMath.Lib.Apollonius
import NyushiMath.Lib.ComplexPlane

/-!
# 筑波大学 2025年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem04

open Complex Real

/-- 方程式 |z - a²i| = a|z - i| を満たす点 z が表す図形 C。 -/
def C (a : ℝ) : Set ℂ := {z | ‖z - a ^ 2 * I‖ = a * ‖z - I‖}

/-- θ は z の偏角（0 ≤ θ < 2π）：z = |z|e^{iθ}（= |z|(cos θ + i sin θ)）。 -/
def IsArg (z : ℂ) (θ : ℝ) : Prop :=
  θ ∈ Set.Ico 0 (2 * π) ∧ z = ‖z‖ * Complex.exp (θ * I)

/-- w = z - 1/z。 -/
noncomputable def w (z : ℂ) : ℂ := z - 1 / z

/-- (1) C は原点 O を中心とする半径 a の円である。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) : C a = Metric.sphere 0 a := by
  -- アポロニウスの円：中心 (a²i - a²·i)/(1 - a²) = 0，半径 a|a²i - i|/|1 - a²| = a
  have hr : a * ‖(a : ℂ) ^ 2 * I - I‖ / |1 - a ^ 2| = a := by
    rw [← sub_one_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, mul_div_assoc, div_self (abs_pos.2 fun h ↦ ha1 (by nlinarith)).ne', mul_one]
  rw [C, NyushiMath.setOf_norm_sub_eq_mul_norm_sub ha ha1]
  ext z
  simp only [Set.mem_ofPred_eq, sub_self, zero_div, sub_zero, hr, mem_sphere_zero_iff_norm]

/-- C 上の点 z は |z| = a を満たす。 -/
theorem norm_eq_of_mem_C {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} (hz : z ∈ C a) :
    ‖z‖ = a := by
  have := part1 ha ha1 ▸ hz
  rwa [mem_sphere_zero_iff_norm] at this

/-- C 上の点 z は，0 ≤ θ < 2π を満たす偏角 θ をもつ。 -/
theorem exists_isArg {a : ℝ} (_ha : 0 < a) (_ha1 : a ≠ 1) {z : ℂ} (_hz : z ∈ C a) :
    ∃ θ, IsArg z θ := by
  obtain ⟨θ, h0, h2π, hz⟩ := NyushiMath.exists_eq_polar_zero z
  exact ⟨θ, ⟨h0, h2π⟩, by rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]; exact hz⟩

/-- C 上の点 z の偏角を θ とすると，z = a(cos θ + i sin θ)。 -/
theorem eq_of_isArg {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} {θ : ℝ} (hz : z ∈ C a)
    (hθ : IsArg z θ) : z = a * (Real.cos θ + Real.sin θ * I) := by
  rw [hθ.2, norm_eq_of_mem_C ha ha1 hz, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- C 上の点 z の偏角を θ とすると，w = (a - 1/a) cos θ + i(a + 1/a) sin θ。 -/
theorem w_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} {θ : ℝ} (hz : z ∈ C a)
    (hθ : IsArg z θ) :
    w z = ((a - 1 / a) * Real.cos θ : ℝ) + ((a + 1 / a) * Real.sin θ : ℝ) * I := by
  have hz' := eq_of_isArg ha ha1 hz hθ
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  -- 1/z = (1/a)(cos θ - i sin θ)
  have hinv : 1 / z = 1 / a * (Real.cos θ - Real.sin θ * I) := by
    have hmul : z * (1 / a * (Real.cos θ - Real.sin θ * I)) = 1 := by
      rw [hz']
      field_simp
      linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * I_sq
    exact (eq_one_div_of_mul_eq_one_right hmul).symm
  rw [w, hinv, hz']
  push_cast
  ring

/-- (2) C 上の点 z の偏角を θ とすると，|w - 2i|² = (a + 1/a - 2 sin θ)²。 -/
theorem part2 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} {θ : ℝ} (hz : z ∈ C a)
    (hθ : IsArg z θ) :
    ‖w z - 2 * I‖ ^ 2 = (a + 1 / a - 2 * Real.sin θ) ^ 2 := by
  have hw : w z - 2 * I =
      ((a - 1 / a) * Real.cos θ : ℝ) + ((a + 1 / a) * Real.sin θ - 2 : ℝ) * I := by
    rw [w_eq ha ha1 hz hθ]
    push_cast
    ring
  rw [hw, Complex.sq_norm, normSq_add_mul_I]
  have hb : a * (1 / a) = 1 := mul_one_div_cancel ha.ne'
  linear_combination (a - 1 / a) ^ 2 * Real.sin_sq_add_cos_sq θ + (4 * Real.sin θ ^ 2 - 4) * hb

/-- (2) と同様に，C 上の点 z の偏角を θ とすると，|w + 2i|² = (a + 1/a + 2 sin θ)²。 -/
theorem sq_norm_w_add {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} {θ : ℝ} (hz : z ∈ C a)
    (hθ : IsArg z θ) :
    ‖w z + 2 * I‖ ^ 2 = (a + 1 / a + 2 * Real.sin θ) ^ 2 := by
  have hw : w z + 2 * I =
      ((a - 1 / a) * Real.cos θ : ℝ) + ((a + 1 / a) * Real.sin θ + 2 : ℝ) * I := by
    rw [w_eq ha ha1 hz hθ]
    push_cast
    ring
  rw [hw, Complex.sq_norm, normSq_add_mul_I]
  have hb : a * (1 / a) = 1 := mul_one_div_cancel ha.ne'
  linear_combination (a - 1 / a) ^ 2 * Real.sin_sq_add_cos_sq θ + (4 * Real.sin θ ^ 2 - 4) * hb

/-- 相加相乗平均の関係（等号は成り立たない）：a > 0，a ≠ 1 のとき a + 1/a > 2。 -/
theorem two_lt_add_one_div {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) : 2 < a + 1 / a := by
  have h : 0 < (a - 1) ^ 2 := by
    have : a - 1 ≠ 0 := sub_ne_zero.2 ha1
    positivity
  have hb : a * (1 / a) = 1 := mul_one_div_cancel ha.ne'
  have h1a : 0 < 1 / a := by positivity
  nlinarith

/-- (3) |w - 2i| + |w + 2i| は C 上の点 z の位置によらない定数である。 -/
theorem part3 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    ∃ k : ℝ, ∀ z ∈ C a, ‖w z - 2 * I‖ + ‖w z + 2 * I‖ = k := by
  refine ⟨2 * (a + 1 / a), fun z hz => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_isArg ha ha1 hz
  have h2 := two_lt_add_one_div ha ha1
  have hs1 := Real.sin_le_one θ
  have hs2 := Real.neg_one_le_sin θ
  have hm : ‖w z - 2 * I‖ = a + 1 / a - 2 * Real.sin θ :=
    (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 (part2 ha ha1 hz hθ)
  have hp : ‖w z + 2 * I‖ = a + 1 / a + 2 * Real.sin θ :=
    (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).1 (sq_norm_w_add ha ha1 hz hθ)
  rw [hm, hp]
  ring

namespace Alt.Factorization

/-- z ≠ 0 のとき，w - 2i = (z - i)²/z，w + 2i = (z + i)²/z。 -/
theorem w_sub_add_two_I {z : ℂ} (hz : z ≠ 0) :
    w z - 2 * I = (z - I) ^ 2 / z ∧ w z + 2 * I = (z + I) ^ 2 / z := by
  constructor <;>
  · rw [w, eq_div_iff hz]
    field_simp
    linear_combination (-1 : ℂ) * I_sq

/-- C 上の点 z について，|w - 2i| = |z - i|²/a，|w + 2i| = |z + i|²/a。 -/
theorem norm_w_sub_add_two_I {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} (hz : z ∈ C a) :
    ‖w z - 2 * I‖ = ‖z - I‖ ^ 2 / a ∧ ‖w z + 2 * I‖ = ‖z + I‖ ^ 2 / a := by
  have hn := norm_eq_of_mem_C ha ha1 hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hn ▸ ha)
  obtain ⟨h1, h2⟩ := w_sub_add_two_I hz0
  rw [h1, h2, norm_div, norm_div, norm_pow, norm_pow, hn]
  exact ⟨rfl, rfl⟩

/-- C 上の点 z の偏角を θ とすると，|z - i|² = a² + 1 - 2a sin θ。 -/
theorem sq_norm_sub_I {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} {θ : ℝ} (hz : z ∈ C a)
    (hθ : IsArg z θ) : ‖z - I‖ ^ 2 = a ^ 2 + 1 - 2 * a * Real.sin θ := by
  have hz' : z - I = ((a * Real.cos θ : ℝ) : ℂ) + ((a * Real.sin θ - 1 : ℝ) : ℂ) * I := by
    rw [eq_of_isArg ha ha1 hz hθ]
    push_cast
    ring
  rw [hz', Complex.sq_norm, normSq_add_mul_I]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ

/-- (2) 別解（因数分解）：C 上の点 z の偏角を θ とすると，|w - 2i|² = (a + 1/a - 2 sin θ)²。 -/
theorem part2 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} {θ : ℝ} (hz : z ∈ C a)
    (hθ : IsArg z θ) :
    ‖w z - 2 * I‖ ^ 2 = (a + 1 / a - 2 * Real.sin θ) ^ 2 := by
  rw [(norm_w_sub_add_two_I ha ha1 hz).1, sq_norm_sub_I ha ha1 hz hθ]
  have ha0 : a ≠ 0 := ha.ne'
  congr 1
  field_simp

/-- 中線定理：|z - i|² + |z + i|² = 2|z|² + 2。 -/
theorem sq_norm_sub_I_add_sq_norm_add_I (z : ℂ) :
    ‖z - I‖ ^ 2 + ‖z + I‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 := by
  have := parallelogram_law_with_norm ℝ z I
  rw [Complex.norm_I] at this
  linear_combination this

/-- (3) 別解（因数分解）：|w - 2i| + |w + 2i| は C 上の点 z の位置によらない定数である。 -/
theorem part3 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    ∃ k : ℝ, ∀ z ∈ C a, ‖w z - 2 * I‖ + ‖w z + 2 * I‖ = k := by
  refine ⟨2 * (a + 1 / a), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := norm_w_sub_add_two_I ha ha1 hz
  rw [h1, h2, ← add_div, sq_norm_sub_I_add_sq_norm_add_I, norm_eq_of_mem_C ha ha1 hz]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

end Alt.Factorization

namespace Alt.Conj

/-- 実数 r について |z - ri|² = (z - ri)(z̄ + ri)（z - ri の共役は z̄ + ri）。 -/
theorem sq_norm_sub_mul_I (z : ℂ) (r : ℝ) :
    ((‖z - r * I‖ ^ 2 : ℝ) : ℂ) = (z - r * I) * (starRingEnd ℂ z + r * I) := by
  rw [ofReal_pow, ← mul_conj', map_sub, map_mul, conj_ofReal, conj_I]
  ring

/-- |z - a²i|² - a²|z - i|² = (1 - a²)(|z|² - a²)：共役複素数を使って展開すると，z，z̄ の1次の項
a²i(z - z̄) が打ち消し合う。 -/
theorem sq_norm_sub_sq_norm (a : ℝ) (z : ℂ) :
    ‖z - a ^ 2 * I‖ ^ 2 - a ^ 2 * ‖z - I‖ ^ 2 = (1 - a ^ 2) * (‖z‖ ^ 2 - a ^ 2) := by
  have h₁ := sq_norm_sub_mul_I z (a ^ 2)
  have h₂ := sq_norm_sub_mul_I z 1
  have h₃ := mul_conj' z
  rw [← ofReal_inj]
  push_cast at h₁ h₂ ⊢
  rw [one_mul] at h₂
  linear_combination h₁ - a ^ 2 * h₂ + (1 - a ^ 2) * h₃ + (a ^ 2 - a ^ 4) * I_sq

/-- (1) 別解（共役複素数）：C は原点 O を中心とする半径 a の円である。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) : C a = Metric.sphere 0 a := by
  ext z
  -- a > 0，a ≠ 1 より 1 - a² ≠ 0
  have h1 : 1 - a ^ 2 ≠ 0 := by
    rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring]
    exact mul_ne_zero (sub_ne_zero.2 ha1.symm) (by positivity)
  -- 両辺は 0 以上なので2乗して同値
  rw [C, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm,
    ← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, ← sub_eq_zero,
    sq_norm_sub_sq_norm, mul_eq_zero, or_iff_right h1, sub_eq_zero,
    pow_left_inj₀ (norm_nonneg _) ha.le two_ne_zero]

end Alt.Conj

end NyushiMath.Tsukuba.Y2025.General.Problem04
