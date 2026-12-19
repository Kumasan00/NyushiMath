module

public import Mathlib

/-!
# 神戸大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Humanities.Problem02

/-- aₙ = √(n² + 1)。 -/
noncomputable def a (n : ℕ) : ℝ := √((n : ℝ) ^ 2 + 1)

/-- bₙ は aₙ の小数部分（`Int.fract x = x - ⌊x⌋`，⌊x⌋ は x を超えない最大の整数）。 -/
noncomputable def b (n : ℕ) : ℝ := Int.fract (a n)

/-- aₙ² = n² + 1。 -/
theorem a_sq (n : ℕ) : a n ^ 2 = (n : ℝ) ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

/-- (n + 1)² - aₙ² = 2n。 -/
theorem succ_sq_sub_a_sq (n : ℕ) : ((n : ℝ) + 1) ^ 2 - a n ^ 2 = 2 * n := by
  rw [a_sq]
  ring

/-- (1) 自然数 n について aₙ < n + 1。 -/
theorem part1 (n : ℕ) (hn : 0 < n) : a n < n + 1 := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  -- (n + 1)² - aₙ² = 2n > 0 で，aₙ > 0，n + 1 > 0
  have h : a n ^ 2 < ((n : ℝ) + 1) ^ 2 := by linarith [succ_sq_sub_a_sq n]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h

/-- n² < n² + 1 より n < aₙ。 -/
theorem lt_a (n : ℕ) : (n : ℝ) < a n :=
  Real.lt_sqrt_of_sq_lt (by linarith)

/-- n < aₙ < n + 1 より，aₙ を超えない最大の整数は n。 -/
theorem floor_a {n : ℕ} (hn : 0 < n) : ⌊a n⌋ = (n : ℤ) := by
  rw [Int.floor_eq_iff]
  push_cast
  exact ⟨(lt_a n).le, part1 n hn⟩

/-- (2) 自然数 n について bₙ = √(n² + 1) - n。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : b n = √((n : ℝ) ^ 2 + 1) - n := by
  rw [b, ← Int.self_sub_floor, floor_a hn, a]
  push_cast
  rfl

/-- 分子を有理化すると √(m² + 1) - √(n² + 1) = (m + n)(m - n)/(√(m² + 1) + √(n² + 1))。 -/
theorem sqrt_sub_sqrt (m n : ℕ) :
    √((m : ℝ) ^ 2 + 1) - √((n : ℝ) ^ 2 + 1) =
      ((m : ℝ) + n) * (m - n) / (√((m : ℝ) ^ 2 + 1) + √((n : ℝ) ^ 2 + 1)) := by
  have hm : 0 < √((m : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hn : 0 < √((n : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  rw [eq_div_iff (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) ^ 2 + 1 by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 by positivity)]

/-- bₘ = bₙ ならば √(m² + 1) - √(n² + 1) = m - n。 -/
theorem sqrt_sub_sqrt_eq_of_b_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : b m = b n) :
    √((m : ℝ) ^ 2 + 1) - √((n : ℝ) ^ 2 + 1) = m - n := by
  rw [part2 m hm, part2 n hn] at h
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

/-- (3) 異なる自然数 m，n について bₘ ≠ bₙ。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : b m ≠ b n := by
  intro h
  have := add_eq_sqrt_add_sqrt hmn (sqrt_sub_sqrt_eq_of_b_eq hm hn h)
  -- m < √(m² + 1)，n < √(n² + 1) に矛盾
  linarith [lt_a m, lt_a n, show a m = √((m : ℝ) ^ 2 + 1) from rfl,
    show a n = √((n : ℝ) ^ 2 + 1) from rfl]

namespace Alt.Rationalize

/-- 分子を有理化すると (n + 1) - aₙ = 2n/((n + 1) + aₙ)。 -/
theorem succ_sub_a (n : ℕ) : (n : ℝ) + 1 - a n = 2 * n / ((n + 1) + a n) := by
  have ha : 0 ≤ a n := Real.sqrt_nonneg _
  rw [eq_div_iff (by positivity)]
  linear_combination succ_sq_sub_a_sq n

/-- (1) 別解（有理化）：自然数 n について aₙ < n + 1。 -/
theorem part1 (n : ℕ) (hn : 0 < n) : a n < n + 1 := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 ≤ a n := Real.sqrt_nonneg _
  have : 0 < (n : ℝ) + 1 - a n := by rw [succ_sub_a]; positivity
  linarith

end Alt.Rationalize

namespace Alt.Monotone

/-- 分子を有理化すると bₙ = 1/(√(n² + 1) + n)。 -/
theorem b_eq_one_div {n : ℕ} (hn : 0 < n) : b n = 1 / (√((n : ℝ) ^ 2 + 1) + n) := by
  have hs : 0 < √((n : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  rw [part2 n hn, eq_div_iff (by positivity)]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 by positivity)]

/-- m < n ならば √(m² + 1) + m < √(n² + 1) + n より bₙ < bₘ。 -/
theorem b_lt_b {m n : ℕ} (hm : 0 < m) (hlt : m < n) : b n < b m := by
  have hn : 0 < n := hm.trans hlt
  have hlt' : (m : ℝ) < n := by exact_mod_cast hlt
  have hs : √((m : ℝ) ^ 2 + 1) < √((n : ℝ) ^ 2 + 1) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hpos : 0 < √((m : ℝ) ^ 2 + 1) + m := by positivity
  rw [b_eq_one_div hm, b_eq_one_div hn]
  exact one_div_lt_one_div_of_lt hpos (by linarith)

/-- (3) 別解（単調性）：異なる自然数 m，n について bₘ ≠ bₙ。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : b m ≠ b n := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (b_lt_b hm h).ne'
  · exact (b_lt_b hn h).ne

end Alt.Monotone

namespace Alt.Interval

/-- 1/(2n + 1) < bₙ < 1/(2n)。 -/
theorem b_mem_Ioo {n : ℕ} (hn : 0 < n) :
    b n ∈ Set.Ioo (1 / (2 * (n : ℝ) + 1)) (1 / (2 * n)) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  -- bₙ = 1/(aₙ + n) で，2n < aₙ + n < 2n + 1
  have hl := lt_a n
  have hu := part1 n hn
  have ha : a n = √((n : ℝ) ^ 2 + 1) := rfl
  rw [Alt.Monotone.b_eq_one_div hn, ← ha]
  constructor
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- m < n ならば bₙ < 1/(2n) ≤ 1/(2m + 1) < bₘ より bₙ < bₘ。 -/
theorem b_lt_b {m n : ℕ} (hm : 0 < m) (hlt : m < n) : b n < b m := by
  have hn : 0 < n := hm.trans hlt
  have hle : 2 * (m : ℝ) + 1 ≤ 2 * n := by
    have : m + 1 ≤ n := hlt
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast this
    linarith
  have h := one_div_le_one_div_of_le (by positivity) hle
  linarith [(b_mem_Ioo hm).1, (b_mem_Ioo hn).2]

/-- (3) 別解（区間の評価）：異なる自然数 m，n について bₘ ≠ bₙ。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : b m ≠ b n := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (b_lt_b hm h).ne'
  · exact (b_lt_b hn h).ne

end Alt.Interval

namespace Alt.Square

/-- √(m² + 1) - √(n² + 1) = m - n の両辺を2乗すると √(m² + 1)√(n² + 1) = mn + 1。 -/
theorem sqrt_mul_sqrt_eq {m n : ℕ}
    (h : √((m : ℝ) ^ 2 + 1) - √((n : ℝ) ^ 2 + 1) = m - n) :
    √((m : ℝ) ^ 2 + 1) * √((n : ℝ) ^ 2 + 1) = m * n + 1 := by
  have h2 := congrArg (· ^ 2) h
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) ^ 2 + 1 by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 by positivity)]

/-- √(m² + 1)√(n² + 1) = mn + 1 の両辺を2乗すると (m - n)² = 0。 -/
theorem sub_sq_eq_zero {m n : ℕ}
    (h : √((m : ℝ) ^ 2 + 1) * √((n : ℝ) ^ 2 + 1) = m * n + 1) :
    ((m : ℝ) - n) ^ 2 = 0 := by
  have h2 := congrArg (· ^ 2) h
  simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) ^ 2 + 1 by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) ^ 2 + 1 by positivity)] at h2
  linear_combination h2

/-- (3) 別解（2乗して根号を外す）：異なる自然数 m，n について bₘ ≠ bₙ。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : b m ≠ b n := by
  intro h
  have := sub_sq_eq_zero (sqrt_mul_sqrt_eq (sqrt_sub_sqrt_eq_of_b_eq hm hn h))
  exact hmn (by exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

end Alt.Square

end NyushiMath.Kobe.Y2025.Humanities.Problem02
