module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem03/README.md)

ルーレット A を 1 回まわした結果は `x : Fin m` で表し，出た整数は `num x = x + 1`（1 から m まで）
とする。A を n 回まわした結果は `ω : Fin n → Fin m`（`ω i` は i + 1 回目の結果）で表し，
mⁿ 通りの列はどれも同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem03

open Finset

/-- ルーレット A の結果 `x : Fin m` で出た整数（1 から m まで）：x + 1。 -/
def num {m : ℕ} (x : Fin m) : ℕ := x + 1

/-- M(m, n)：A を n 回まわした結果が ω のとき，記録した n 個の整数の合計。 -/
def M {m n : ℕ} (ω : Fin n → Fin m) : ℕ := ∑ i, num (ω i)

/-- 事象 E の確率：A を n 回まわした結果の mⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (m n : ℕ) (E : (Fin n → Fin m) → Prop) [DecidablePred E] : ℚ :=
  #{ω | E ω} / m ^ n

/-- (1) M(2, 2) が 2 で割り切れる確率は 1/2。 -/
theorem part1 : prob 2 2 (fun ω ↦ 2 ∣ M ω) = 1 / 2 := by
  sorry

/-- (2) M(3, n) が 2 で割り切れる確率は (1/2){1 + (-1/3)ⁿ}。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob 3 n (fun ω ↦ 2 ∣ M ω) = 1 / 2 * (1 + (-1 / 3) ^ n) := by
  sorry

/-- (3) M(m, n) が m で割り切れる確率は 1/m。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    prob m n (fun ω ↦ m ∣ M ω) = 1 / m := by
  sorry

/-- (4) n を 3 で割った余りが 1 のとき，M(2026, n) が 3 で割り切れる確率は
(1/3)(1 - 1/2026ⁿ)。 -/
theorem part4 (n : ℕ) (hn : 0 < n) (hn3 : n % 3 = 1) :
    prob 2026 n (fun ω ↦ 3 ∣ M ω) = 1 / 3 * (1 - 1 / 2026 ^ n) := by
  sorry

end NyushiMath.YNU.Y2026.LateHumanities.Problem03
