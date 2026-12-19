module

public import Mathlib

/-!
# 神戸大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem02

/-- aₙ = √(n² + 1) - n。 -/
noncomputable def a (n : ℕ) : ℝ := √((n : ℝ) ^ 2 + 1) - n

/-- bₙ は 3n - 1/aₙ の小数部分（`Int.fract x = x - ⌊x⌋`，⌊x⌋ は x を超えない最大の整数）。 -/
noncomputable def b (n : ℕ) : ℝ := Int.fract (3 * n - 1 / a n)

/-- 分子を有理化すると aₙ = 1/(√(n² + 1) + n)。 -/
theorem a_eq_one_div (n : ℕ) : a n = 1 / (√((n : ℝ) ^ 2 + 1) + n) := by
  have hs : 0 < √((n : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hd : √((n : ℝ) ^ 2 + 1) + n ≠ 0 := by positivity
  rw [a, eq_div_iff hd]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 by positivity)]

/-- n ≥ 1 のとき √(n² + 1) + n > 1。 -/
theorem one_lt_sqrt_add {n : ℕ} (hn : 0 < n) : 1 < √((n : ℝ) ^ 2 + 1) + n := by
  have hs : 0 < √((n : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- (1) 自然数 n について 0 < aₙ < 1。 -/
theorem part1 (n : ℕ) (hn : 0 < n) : 0 < a n ∧ a n < 1 := by
  have h := one_lt_sqrt_add hn
  rw [a_eq_one_div]
  exact ⟨by positivity, (div_lt_one (by linarith)).2 h⟩

/-- 3n - 1/aₙ = 2n - √(n² + 1)。 -/
theorem three_mul_sub_one_div_a (n : ℕ) :
    3 * (n : ℝ) - 1 / a n = 2 * n - √((n : ℝ) ^ 2 + 1) := by
  rw [a_eq_one_div, one_div_one_div]
  ring

/-- n² < n² + 1 < (n + 1)² より n < √(n² + 1) < n + 1。 -/
theorem lt_sqrt_and_sqrt_lt {n : ℕ} (hn : 0 < n) :
    (n : ℝ) < √((n : ℝ) ^ 2 + 1) ∧ √((n : ℝ) ^ 2 + 1) < n + 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by linarith)
  · rw [Real.sqrt_lt' (by linarith)]
    nlinarith

/-- n - 1 < 3n - 1/aₙ < n より，3n - 1/aₙ を超えない最大の整数は n - 1。 -/
theorem floor_eq {n : ℕ} (hn : 0 < n) : ⌊3 * (n : ℝ) - 1 / a n⌋ = (n : ℤ) - 1 := by
  obtain ⟨h1, h2⟩ := lt_sqrt_and_sqrt_lt hn
  rw [Int.floor_eq_iff, three_mul_sub_one_div_a]
  push_cast
  constructor <;> linarith

/-- (2) 自然数 n について bₙ = n + 1 - √(n² + 1)。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : b n = n + 1 - √((n : ℝ) ^ 2 + 1) := by
  rw [b, ← Int.self_sub_floor, floor_eq hn, three_mul_sub_one_div_a]
  push_cast
  ring

/-- 分子を有理化すると √(m² + 1) - √(n² + 1) = (m + n)(m - n)/(√(m² + 1) + √(n² + 1))。 -/
theorem sqrt_sub_sqrt (m n : ℕ) :
    √((m : ℝ) ^ 2 + 1) - √((n : ℝ) ^ 2 + 1) =
      ((m : ℝ) + n) * (m - n) / (√((m : ℝ) ^ 2 + 1) + √((n : ℝ) ^ 2 + 1)) := by
  have hm : 0 < √((m : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hn : 0 < √((n : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  rw [eq_div_iff (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) ^ 2 + 1 by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 by positivity)]

/-- aₘ + bₙ = 1 ならば √(m² + 1) - √(n² + 1) = m - n。 -/
theorem sqrt_sub_sqrt_eq_of_add_eq_one {m n : ℕ} (hn : 0 < n) (h : a m + b n = 1) :
    √((m : ℝ) ^ 2 + 1) - √((n : ℝ) ^ 2 + 1) = m - n := by
  rw [a, part2 n hn] at h
  linarith

/-- m ≠ n のとき，√(m² + 1) - √(n² + 1) = m - n ならば m + n = √(m² + 1) + √(n² + 1)。 -/
theorem add_eq_sqrt_add_sqrt {m n : ℕ} (hmn : m ≠ n)
    (h : √((m : ℝ) ^ 2 + 1) - √((n : ℝ) ^ 2 + 1) = m - n) :
    (m : ℝ) + n = √((m : ℝ) ^ 2 + 1) + √((n : ℝ) ^ 2 + 1) := by
  have hd : 0 < √((m : ℝ) ^ 2 + 1) + √((n : ℝ) ^ 2 + 1) := by positivity
  have hne : (m : ℝ) - n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn)
  rw [sqrt_sub_sqrt, div_eq_iff hd.ne'] at h
  exact mul_left_cancel₀ hne (by linarith : ((m : ℝ) - n) * (m + n) =
    ((m : ℝ) - n) * (√((m : ℝ) ^ 2 + 1) + √((n : ℝ) ^ 2 + 1)))

/-- (3) 異なる自然数 m，n について aₘ + bₙ ≠ 1。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : a m + b n ≠ 1 := by
  intro h
  have := add_eq_sqrt_add_sqrt hmn (sqrt_sub_sqrt_eq_of_add_eq_one hn h)
  -- m < √(m² + 1)，n < √(n² + 1) に矛盾
  linarith [(lt_sqrt_and_sqrt_lt hm).1, (lt_sqrt_and_sqrt_lt hn).1]

namespace Alt.Monotone

/-- bₙ = 1 - aₙ。 -/
theorem b_eq_one_sub_a {n : ℕ} (hn : 0 < n) : b n = 1 - a n := by
  rw [part2 n hn, a]
  ring

/-- f(x) = √(x² + 1) - x の導関数は x/√(x² + 1) - 1。 -/
theorem hasDerivAt_f (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + 1) - x) (x / √(x ^ 2 + 1) - 1) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  have h2 := (h1.sqrt (by positivity)).sub (hasDerivAt_id x)
  rwa [mul_div_mul_left _ _ two_ne_zero] at h2

/-- f(x) = √(x² + 1) - x は f'(x) < 0 より単調減少。 -/
theorem strictAnti_f : StrictAnti fun x : ℝ ↦ √(x ^ 2 + 1) - x := by
  refine strictAnti_of_deriv_neg fun x ↦ ?_
  rw [(hasDerivAt_f x).deriv, sub_neg, div_lt_one (Real.sqrt_pos.2 (by positivity))]
  calc x ≤ |x| := le_abs_self x
    _ = √(x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ < √(x ^ 2 + 1) := Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- (3) 別解（単調性）：異なる自然数 m，n について aₘ + bₙ ≠ 1。 -/
theorem part3 (m n : ℕ) (_hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : a m + b n ≠ 1 := by
  intro h
  -- bₙ = 1 - aₙ より aₘ = aₙ
  have he : a m = a n := by rw [b_eq_one_sub_a hn] at h; linarith
  exact hmn (by exact_mod_cast strictAnti_f.injective he)

end Alt.Monotone

end NyushiMath.Kobe.Y2025.Science.Problem02
