module

public import Mathlib
public import NyushiMath.Kyushu.Y2026.Common.CoinAndBalls.Solution

/-!
# 九州大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Humanities/Problem04/README.md)

理系 第3問と共通。設定と証明は `NyushiMath.Kyushu.Y2026.Common.CoinAndBalls` にある。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Humanities.Problem04

open NyushiMath.Kyushu.Y2026.Common.CoinAndBalls

/-- (1) p₁ = (1 - r)³，p₂ = (1 - r)⁴。 -/
theorem part1 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    p r 1 = (1 - r) ^ 3 ∧ p r 2 = (1 - r) ^ 4 :=
  Common.CoinAndBalls.part1 r hr₀ hr₁

/-- (2) n ≥ 2 のとき，n + 2 回硬貨を投げて左から 1，n，n + 1，n + 2 番目の玉がすべて黒である
確率は (1 - r) p_{n-1}。 -/
theorem part2 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 2 ≤ n) :
    prob r (n + 2) (fun bs ↦ Black bs 1 ∧ Black bs n ∧ Black bs (n + 1) ∧ Black bs (n + 2)) =
      (1 - r) * p r (n - 1) :=
  Common.CoinAndBalls.part2 r hr₀ hr₁ n hn

/-- (3) n ≥ 3 のとき，p_n = (1 - r) p_{n-1} + r p_{n-2}。 -/
theorem part3 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 3 ≤ n) :
    p r n = (1 - r) * p r (n - 1) + r * p r (n - 2) :=
  Common.CoinAndBalls.part3 r hr₀ hr₁ n hn

/-- (4) p_n = (1 - r)³{1 - (-r)ⁿ}/(1 + r)。 -/
theorem part4 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r n = (1 - r) ^ 3 * (1 - (-r) ^ n) / (1 + r) :=
  Common.CoinAndBalls.part4 r hr₀ hr₁ n hn

end NyushiMath.Kyushu.Y2026.Humanities.Problem04
