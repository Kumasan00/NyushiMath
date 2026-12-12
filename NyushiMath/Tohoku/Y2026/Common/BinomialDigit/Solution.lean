module

public import Mathlib

/-!
# $(1.001)^n$ の小数第 3000 位（東北大学 2026年度入試 後期 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/BinomialDigit/README.md)

正の実数 x を小数で表したときの小数第 k 位の数字は，x を 10ᵏ 倍した数の整数部分 ⌊x·10ᵏ⌋ の
一の位の数字，すなわち ⌊x·10ᵏ⌋ を 10 で割った余りである。
（(1.001)¹⁰⁰² = 1001¹⁰⁰²/10³⁰⁰⁶ は有限小数なので，小数での表し方は1通りに定まる。）
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.BinomialDigit

/-- x > 0，n ≥ 2 のとき，(1 + x)ⁿ を二項定理で展開すると第3項以降はすべて正なので，
(1 + x)ⁿ > 1 + nx。 -/
theorem one_add_mul_lt_one_add_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 2 ≤ n) :
    1 + n * x < (1 + x) ^ n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [add_comm 1 x, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, zero_add, pow_one,
    Nat.choose_one_right, Nat.cast_one]
  have : 0 < ∑ k ∈ Finset.range (n + 1),
      x ^ (k + 1 + 1) * (Nat.choose (n + 2) (k + 1 + 1) : ℝ) := by
    apply Finset.sum_pos (fun k hk ↦ ?_) ⟨0, by simp⟩
    have : 0 < Nat.choose (n + 2) (k + 1 + 1) :=
      Nat.choose_pos (by simp only [Finset.mem_range] at hk; omega)
    positivity
  push_cast
  linarith

/-- (1) (1.001)¹⁰⁰⁰ > 2。 -/
theorem part1 : 2 < (1.001 : ℝ) ^ 1000 := by
  -- 指数を文字に置き換えておく（1000 のまま補題を適用すると，Lean が累乗を展開しようとして
  -- 再帰の上限に達する）。
  generalize hn : 1000 = n
  have h := one_add_mul_lt_one_add_pow (x := 0.001) (by norm_num) (n := n) (by omega)
  have hn' : (n : ℝ) = 1000 := by rw [← hn]; norm_num
  rw [show (1 : ℝ) + 0.001 = 1.001 by norm_num, hn'] at h
  linarith

/-- 二項定理より，自然数 x，n に対し，ある自然数 M を用いて
(x + 1)ⁿ⁺³ = 1 + (n + 3)x + ₙ₊₃C₂ x² + x³M と書ける。 -/
theorem one_add_pow_eq (x n : ℕ) : ∃ M : ℕ,
    (x + 1) ^ (n + 3) = 1 + (n + 3) * x + Nat.choose (n + 3) 2 * x ^ 2 + x ^ 3 * M := by
  refine ⟨∑ k ∈ Finset.range (n + 1), x ^ k * Nat.choose (n + 3) (k + 3), ?_⟩
  rw [add_pow, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.mul_sum]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, zero_add, pow_one,
    Nat.choose_one_right, Nat.cast_id]
  rw [Finset.sum_congr rfl fun k _ ↦ show x ^ (k + 1 + 1 + 1) * Nat.choose (n + 3) (k + 1 + 1 + 1)
    = x ^ 3 * (x ^ k * Nat.choose (n + 3) (k + 3)) by ring]
  push_cast
  ring

/-- 1001¹⁰⁰² = (1 + 1000)¹⁰⁰² を展開すると，第4項以降は 1000³ = 10⁹ の倍数で，
₁₀₀₂C₂ = 501501 より，ある自然数 M を用いて 1001¹⁰⁰² = 501502002001 + 10⁹M と書ける。 -/
theorem one_thousand_one_pow_eq : ∃ M : ℕ, 1001 ^ 1002 = 501502002001 + 10 ^ 9 * M := by
  obtain ⟨M, hM⟩ := one_add_pow_eq 1000 999
  refine ⟨M, ?_⟩
  rw [show 1000 + 1 = 1001 from rfl, show 999 + 3 = 1002 from rfl] at hM
  rw [hM, Nat.choose_two_right]
  norm_num

/-- (1.001)¹⁰⁰²·10³⁰⁰⁰ = 1001¹⁰⁰²/10³⁰⁰⁶·10³⁰⁰⁰ = 1001¹⁰⁰²/10⁶。 -/
theorem mul_ten_pow_eq_div :
    (1.001 : ℝ) ^ 1002 * 10 ^ 3000 = ((1001 ^ 1002 : ℕ) : ℝ) / 10 ^ 6 := by
  rw [show (1.001 : ℝ) = 1001 / 1000 by norm_num, div_pow, show (1000 : ℝ) = 10 ^ 3 by norm_num,
    ← pow_mul, show 3 * 1002 = 3000 + 6 from rfl, pow_add, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm ((10 : ℝ) ^ 3000), ← div_div, div_mul_cancel₀ _ (by positivity)]

/-- (501502002001 + 10⁹M)/10⁶ = 501502 + 1000M + 0.002001 の整数部分は 501502 + 1000M。 -/
theorem floor_div_eq (M : ℕ) :
    ⌊((501502002001 + 10 ^ 9 * M : ℕ) : ℝ) / 10 ^ 6⌋ = 501502 + 1000 * M := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- (2) (1.001)¹⁰⁰² を小数で表したときの小数第 3000 位の数字（⌊(1.001)¹⁰⁰²·10³⁰⁰⁰⌋ を 10 で
割った余り）は 2。 -/
theorem part2 : ⌊(1.001 : ℝ) ^ 1002 * 10 ^ 3000⌋ % 10 = 2 := by
  obtain ⟨M, hM⟩ := one_thousand_one_pow_eq
  rw [mul_ten_pow_eq_div, hM, floor_div_eq]
  omega

namespace Alt.Bernoulli

/-- (1) 別解（ベルヌーイの不等式）：(1.001)⁹⁹⁹ ≥ 1 + 999·0.001 = 1.999 より，
(1.001)¹⁰⁰⁰ ≥ 1.999·1.001 > 2。 -/
theorem part1 : 2 < (1.001 : ℝ) ^ 1000 := by
  rw [show 1000 = 999 + 1 from rfl, pow_succ]
  -- 指数を文字に置き換えておく（999 のままだと Lean が累乗を展開しようとして再帰の上限に達する）。
  generalize hn : 999 = n
  have h := one_add_mul_le_pow (a := (0.001 : ℝ)) (by norm_num) n
  have hn' : (n : ℝ) = 999 := by rw [← hn]; norm_num
  rw [show (1 : ℝ) + 0.001 = 1.001 by norm_num, hn'] at h
  linarith

end Alt.Bernoulli

end NyushiMath.Tohoku.Y2026.Common.BinomialDigit
