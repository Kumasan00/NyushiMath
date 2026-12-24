module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem01

open Real

/-- (1) の条件：a₁ + a₂ + a₃ + a₄ + a₅ ≧ 3，a₅ ≧ (3/2)a₁，a₄ + a₅ ≧ (1/2)a₁ + a₂。 -/
def Cond (a₁ a₂ a₃ a₄ a₅ : ℝ) : Prop :=
  a₁ + a₂ + a₃ + a₄ + a₅ ≥ 3 ∧ a₅ ≥ 3 / 2 * a₁ ∧ a₄ + a₅ ≥ 1 / 2 * a₁ + a₂

/-- (1) で最小値を求める式 a₁ + 3a₂ + 5a₃ + 7a₄ + 9a₅。 -/
def value (a₁ a₂ a₃ a₄ a₅ : ℝ) : ℝ := a₁ + 3 * a₂ + 5 * a₃ + 7 * a₄ + 9 * a₅

/-- 目的の式は，3つの条件の (左辺) - (右辺) をそれぞれ 5 倍，2 倍，2 倍して足し，15 を加えたもの。 -/
theorem value_eq (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    value a₁ a₂ a₃ a₄ a₅ = 5 * (a₁ + a₂ + a₃ + a₄ + a₅ - 3) + 2 * (a₅ - 3 / 2 * a₁) +
      2 * (a₄ + a₅ - (1 / 2 * a₁ + a₂)) + 15 := by
  unfold value
  ring

/-- 条件のもとで，目的の式は 15 以上。 -/
theorem le_value {a₁ a₂ a₃ a₄ a₅ : ℝ} (h : Cond a₁ a₂ a₃ a₄ a₅) :
    15 ≤ value a₁ a₂ a₃ a₄ a₅ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [value_eq]
  linarith

/-- 条件のもとで目的の式が 15 になるのは，3つの条件の等号がすべて成り立つとき。 -/
theorem eq_of_value_eq {a₁ a₂ a₃ a₄ a₅ : ℝ} (h : Cond a₁ a₂ a₃ a₄ a₅)
    (hv : value a₁ a₂ a₃ a₄ a₅ = 15) :
    a₁ + a₂ + a₃ + a₄ + a₅ = 3 ∧ a₅ = 3 / 2 * a₁ ∧ a₄ + a₅ = 1 / 2 * a₁ + a₂ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [value_eq] at hv
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- (1/2, 3/4, 3/4, 1/4, 3/4) は条件を満たす。 -/
theorem cond_min : Cond (1 / 2) (3 / 4) (3 / 4) (1 / 4) (3 / 4) := by
  unfold Cond
  norm_num

/-- (1/2, 3/4, 3/4, 1/4, 3/4) で目的の式は 15 になる。 -/
theorem value_min : value (1 / 2) (3 / 4) (3 / 4) (1 / 4) (3 / 4) = 15 := by
  unfold value
  norm_num

/-- (1) a₁ + 3a₂ + 5a₃ + 7a₄ + 9a₅ の最小値は 15 で，それを与える (a₁, a₂, a₃, a₄, a₅) のうち
a₂ = a₃ = a₅ であるものは (1/2, 3/4, 3/4, 1/4, 3/4) だけである。 -/
theorem part1 :
    IsLeast {v | ∃ a₁ a₂ a₃ a₄ a₅, Cond a₁ a₂ a₃ a₄ a₅ ∧ value a₁ a₂ a₃ a₄ a₅ = v} 15 ∧
      {(a₁, a₂, a₃, a₄, a₅) : ℝ × ℝ × ℝ × ℝ × ℝ |
        Cond a₁ a₂ a₃ a₄ a₅ ∧ value a₁ a₂ a₃ a₄ a₅ = 15 ∧ a₂ = a₃ ∧ a₃ = a₅} =
      {(1 / 2, 3 / 4, 3 / 4, 1 / 4, 3 / 4)} := by
  refine ⟨⟨⟨_, _, _, _, _, cond_min, value_min⟩, ?_⟩, ?_⟩
  · rintro v ⟨a₁, a₂, a₃, a₄, a₅, h, rfl⟩
    exact le_value h
  · ext ⟨a₁, a₂, a₃, a₄, a₅⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hv, h₂₃, h₃₅⟩
      -- 3つの等式と a₂ = a₃ = a₅ を連立して解く。
      obtain ⟨e₁, e₂, e₃⟩ := eq_of_value_eq h hv
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨cond_min, value_min, rfl, rfl⟩

/-- 部分積分により ∫_0^π x cos x dx = -2。 -/
theorem integral_mul_cos : ∫ x in (0 : ℝ)..π, x * cos x = -2 := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ ↦ 1) (v := sin)
    (fun x _ ↦ hasDerivAt_id' x) (fun x _ ↦ hasDerivAt_sin x) intervalIntegrable_const
    (continuous_cos.intervalIntegrable _ _)]
  simp only [one_mul, integral_sin, sin_pi, cos_zero, cos_pi]
  norm_num

/-- ∫_0^π cos² x dx = π/2。 -/
theorem integral_cos_sq_zero_pi : ∫ x in (0 : ℝ)..π, cos x ^ 2 = π / 2 := by
  rw [integral_cos_sq, sin_pi, sin_zero]
  ring

/-- 被積分関数は偶関数なので，積分は 0 から π までの積分の 2 倍（x ≧ 0 では |x| = x）。 -/
theorem integral_eq_two_mul (a : ℝ) :
    ∫ x in (-π)..π, (a * cos x - |x|) ^ 2 = 2 * ∫ x in (0 : ℝ)..π, (a * cos x - x) ^ 2 := by
  rw [NyushiMath.integral_of_even (fun x ↦ by rw [cos_neg, abs_neg])
    ((by fun_prop : Continuous fun x : ℝ ↦ (a * cos x - |x|) ^ 2).intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le pi_pos.le] at hx
  simp only [abs_of_nonneg hx.1]

/-- 積分は a の 2 次式 πa² + 8a + 2π³/3 になる。 -/
theorem integral_eq (a : ℝ) :
    ∫ x in (-π)..π, (a * cos x - |x|) ^ 2 = π * a ^ 2 + 8 * a + 2 * π ^ 3 / 3 := by
  have hexp (x : ℝ) : (a * cos x - x) ^ 2 =
      a ^ 2 * cos x ^ 2 - 2 * a * (x * cos x) + x ^ 2 := by ring
  rw [integral_eq_two_mul]
  simp only [hexp]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_zero_pi, integral_mul_cos, integral_pow]
  norm_num
  ring

/-- 平方完成：πa² + 8a + 2π³/3 = π(a + 4/π)² + 2π³/3 - 16/π。 -/
theorem quadratic_eq (a : ℝ) :
    π * a ^ 2 + 8 * a + 2 * π ^ 3 / 3 =
      π * (a + 4 / π) ^ 2 + (2 * π ^ 3 / 3 - 16 / π) := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- (2) a が実数全体を動くとき，-π から π までの (a cos x - |x|)² の積分の最小値は
2π³/3 - 16/π である。 -/
theorem part2 :
    IsLeast (Set.range fun a : ℝ ↦ ∫ x in (-π)..π, (a * cos x - |x|) ^ 2)
      (2 * π ^ 3 / 3 - 16 / π) := by
  constructor
  · -- a = -4/π のとき最小。
    refine ⟨-4 / π, ?_⟩
    simp only [integral_eq, quadratic_eq]
    ring
  · rintro _ ⟨a, rfl⟩
    simp only [integral_eq, quadratic_eq]
    have : 0 ≤ π * (a + 4 / π) ^ 2 := mul_nonneg pi_pos.le (sq_nonneg _)
    linarith

/-- (3) の α = √3 - √2。 -/
noncomputable def α : ℝ := √3 - √2

/-- (3) の条件：実数 a，b を係数とする 4 次方程式 x⁴ + ax² + b = 0 が α を解に持つ。 -/
def HasRootα (a b : ℝ) : Prop := α ^ 4 + a * α ^ 2 + b = 0

/-- α² = 5 - 2√6。 -/
theorem α_sq : α ^ 2 = 5 - 2 * √6 := by
  have h₆ : √6 = √3 * √2 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have h₃ : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h₂ : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [α, h₆]
  linear_combination h₃ + h₂

/-- α⁴ = 49 - 20√6。 -/
theorem α_pow_four : α ^ 4 = 49 - 20 * √6 := by
  have h₆ : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  calc α ^ 4 = (α ^ 2) ^ 2 := by ring
    _ = 49 - 20 * √6 := by rw [α_sq]; linear_combination 4 * h₆

/-- (3) x⁴ + ax² + b = 0 が α を解に持つのは b = -(5 - 2√6)a - (49 - 20√6) のときに限る。
とくに x⁴ - 10x² + 1 = 0（a = -10，b = 1）と x⁴ - (5 - 2√6)x² = 0（a = -(5 - 2√6)，b = 0）は，
α を解に持つ相異なる 2 つの方程式である（2 つの選び方は一意でなく，これは例）。 -/
theorem part3 :
    (∀ a b, HasRootα a b ↔ b = -(5 - 2 * √6) * a - (49 - 20 * √6)) ∧
      HasRootα (-10) 1 ∧ HasRootα (-(5 - 2 * √6)) 0 ∧
        ((-10, 1) : ℝ × ℝ) ≠ (-(5 - 2 * √6), 0) := by
  have h₆ : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have hiff (a b : ℝ) :
      HasRootα a b ↔ b = -(5 - 2 * √6) * a - (49 - 20 * √6) := by
    rw [HasRootα, α_sq, α_pow_four]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, (hiff _ _).2 (by ring), (hiff _ _).2 (by linear_combination -4 * h₆), ?_⟩
  intro h
  exact one_ne_zero (Prod.mk.inj h).2

namespace Alt.Projection

/-- |x| cos x の -π から π までの積分は -4。 -/
theorem integral_abs_mul_cos : ∫ x in (-π)..π, |x| * cos x = -4 := by
  rw [NyushiMath.integral_of_even (fun x ↦ by rw [cos_neg, abs_neg])
    ((by fun_prop : Continuous fun x : ℝ ↦ |x| * cos x).intervalIntegrable _ _)]
  have h : ∫ x in (0 : ℝ)..π, |x| * cos x = ∫ x in (0 : ℝ)..π, x * cos x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le pi_pos.le] at hx
    simp only [abs_of_nonneg hx.1]
  rw [h, integral_mul_cos]
  norm_num

/-- cos² x の -π から π までの積分は π。 -/
theorem integral_cos_sq_neg_pi_pi : ∫ x in (-π)..π, cos x ^ 2 = π := by
  rw [integral_cos_sq, sin_neg, sin_pi]
  ring

/-- 直交条件：内積 ⟨f, g⟩ = ∫_{-π}^π f(x)g(x) dx について，(-4/π)cos x - |x| は cos x と直交する
（(-4/π)cos x は |x| の cos x 方向への正射影）。 -/
theorem integral_residual_mul_cos :
    ∫ x in (-π)..π, (-4 / π * cos x - |x|) * cos x = 0 := by
  have hexp (x : ℝ) : (-4 / π * cos x - |x|) * cos x =
      -4 / π * cos x ^ 2 - |x| * cos x := by ring
  simp only [hexp]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_cos_sq_neg_pi_pi, integral_abs_mul_cos,
    div_mul_cancel₀ _ pi_ne_zero]
  norm_num

/-- 三平方の定理：直交条件により，a cos x - |x| の長さの 2 乗は，(a + 4/π)cos x と
(-4/π)cos x - |x| の長さの 2 乗の和。 -/
theorem integral_eq_add (a : ℝ) :
    ∫ x in (-π)..π, (a * cos x - |x|) ^ 2 =
      (a + 4 / π) ^ 2 * π + ∫ x in (-π)..π, (-4 / π * cos x - |x|) ^ 2 := by
  have hexp (x : ℝ) : (a * cos x - |x|) ^ 2 = (a + 4 / π) ^ 2 * cos x ^ 2 +
      2 * (a + 4 / π) * ((-4 / π * cos x - |x|) * cos x) + (-4 / π * cos x - |x|) ^ 2 := by ring
  simp only [hexp]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq_neg_pi_pi, integral_residual_mul_cos]
  ring

/-- 垂線の長さの 2 乗：直交条件により，(-4/π)cos x - |x| の長さの 2 乗は
|x|² の積分から (4/π)² cos² x の積分を引いたもので，2π³/3 - 16/π。 -/
theorem integral_residual_sq :
    ∫ x in (-π)..π, (-4 / π * cos x - |x|) ^ 2 = 2 * π ^ 3 / 3 - 16 / π := by
  -- a = 0 とした三平方の定理から求める。
  have h := integral_eq_add 0
  have h₀ : ∫ x in (-π)..π, (0 * cos x - |x|) ^ 2 = 2 * π ^ 3 / 3 := by
    simp only [zero_mul, zero_sub, neg_sq, sq_abs]
    rw [integral_pow]
    norm_num
    ring
  have h₁ : (0 + 4 / π) ^ 2 * π = 16 / π := by
    have hπ : π ≠ 0 := pi_ne_zero
    field_simp
    norm_num
  linarith

/-- (2) 別解（正射影）：a が実数全体を動くとき，-π から π までの (a cos x - |x|)² の積分の最小値は
2π³/3 - 16/π である。 -/
theorem part2 :
    IsLeast (Set.range fun a : ℝ ↦ ∫ x in (-π)..π, (a * cos x - |x|) ^ 2)
      (2 * π ^ 3 / 3 - 16 / π) := by
  refine ⟨⟨-4 / π, integral_residual_sq⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  simp only [integral_eq_add a, integral_residual_sq]
  have : 0 ≤ (a + 4 / π) ^ 2 * π := mul_nonneg (sq_nonneg _) pi_pos.le
  linarith

end Alt.Projection

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem01
