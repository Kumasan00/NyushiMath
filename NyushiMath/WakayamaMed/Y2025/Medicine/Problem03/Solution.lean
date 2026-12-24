module

public import Mathlib

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem03

/-- 二次方程式 x² - x + 1 = 0 の（複素数の範囲での）解の全体が α，β である。 -/
def IsSolutions (α β : ℂ) : Prop := {x : ℂ | x ^ 2 - x + 1 = 0} = {α, β}

/-- 数列 {a_n}：a_n = αⁿ + βⁿ（n = 1, 2, 3, …）。 -/
def a (α β : ℂ) (n : ℕ) : ℂ := α ^ n + β ^ n

/-- (3) の対象：数列 {a_n}（n ≧ 1）がとる値の全体。 -/
def values (α β : ℂ) : Set ℂ := {z | ∃ n, 1 ≤ n ∧ a α β n = z}

/-- x² - x + 1 = 0 の解の全体となる α，β は存在する。 -/
theorem exists_isSolutions : ∃ α β, IsSolutions α β := by
  sorry

/-- (1) a₁ = 1，a₂ = -1。 -/
theorem part1 {α β : ℂ} (h : IsSolutions α β) : a α β 1 = 1 ∧ a α β 2 = -1 := by
  sorry

/-- (2) a_{n+2} = a_{n+1} - a_n。 -/
theorem part2 {α β : ℂ} (h : IsSolutions α β) (n : ℕ) (hn : 1 ≤ n) :
    a α β (n + 2) = a α β (n + 1) - a α β n := by
  sorry

/-- (3) 数列 {a_n} がとる値は -2，-1，1，2 である。 -/
theorem part3 {α β : ℂ} (h : IsSolutions α β) : values α β = {-2, -1, 1, 2} := by
  sorry

/-- (4) (3) で求めた値（すべて実数）の最大値は 2 で，n が 6 の倍数のときにとる。最小値は -2 で，
n を 6 で割った余りが 3 のときにとる。 -/
theorem part4 {α β : ℂ} (h : IsSolutions α β) :
    (IsGreatest {x : ℝ | (x : ℂ) ∈ values α β} 2 ∧ ∀ n, 1 ≤ n → (a α β n = 2 ↔ 6 ∣ n)) ∧
      IsLeast {x : ℝ | (x : ℂ) ∈ values α β} (-2) ∧
        ∀ n, 1 ≤ n → (a α β n = -2 ↔ n % 6 = 3) := by
  sorry

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem03
