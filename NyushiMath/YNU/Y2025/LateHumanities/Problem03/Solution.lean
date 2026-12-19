module

public import Mathlib
public import NyushiMath.YNU.Y2025.Common.BallTransfers.Solution

/-!
# 横浜国立大学 2025年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateHumanities/Problem03/README.md)

後期 理系 第2問と共通。設定と証明は `NyushiMath.YNU.Y2025.Common.BallTransfers` にある。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateHumanities.Problem03

open NyushiMath.YNU.Y2025.Common.BallTransfers

/-- (1) 操作 (*) を 3 回繰り返した時点で繰り返しが終了し，かつ，最後に赤い玉が取り出される確率は
1/4。 -/
theorem part1 (m : ℕ) (hm : 3 ≤ m) : probEnd m (LastIs .red) 3 = 1 / 4 :=
  Common.BallTransfers.part1 m hm

/-- (2) 操作 (*) を 6 回繰り返した時点で繰り返しが終了し，かつ，最後に赤い玉が取り出される確率は
1/32。 -/
theorem part2 (m : ℕ) (hm : 3 ≤ m) : probEnd m (LastIs .red) 6 = 1 / 32 :=
  Common.BallTransfers.part2 m hm

/-- (3) 「どの玉も 2 回連続で袋から取り出されない」という条件のもとで，最後に黒い玉が取り出されて
繰り返しが終了する条件付き確率は 1/2：繰り返しを終了したときに，その条件が成り立ち最後に黒い玉が
取り出されている確率 p と，その条件が成り立つ確率 q（≠ 0）について p/q = 1/2。 -/
theorem part3 (m : ℕ) (hm : 3 ≤ m) :
    ∃ p q, HasSum (probEnd m fun l ↦ NoRepeat l ∧ LastIs .black l) p ∧
      HasSum (probEnd m NoRepeat) q ∧ q ≠ 0 ∧ p / q = 1 / 2 :=
  Common.BallTransfers.part3 m hm

/-- (4) 最後に赤い玉が取り出されて繰り返しが終了する確率は (2/7)(1 - (1/8)^(m-1))。 -/
theorem part4 (m : ℕ) (hm : 3 ≤ m) :
    HasSum (probEnd m (LastIs .red)) (2 / 7 * (1 - (1 / 8) ^ (m - 1))) :=
  Common.BallTransfers.part4 m hm

/-- (5) 最後に黒い玉が取り出されて繰り返しが終了する確率と，最後に白い玉が取り出されて繰り返しが
終了する確率は，どちらも 5/14 + (1/7)(1/8)^(m-1)。 -/
theorem part5 (m : ℕ) (hm : 3 ≤ m) :
    HasSum (probEnd m (LastIs .black)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) ∧
      HasSum (probEnd m (LastIs .white)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) :=
  Common.BallTransfers.part5 m hm

end NyushiMath.YNU.Y2025.LateHumanities.Problem03
