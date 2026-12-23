module

public import Mathlib

/-!
# 京都府立医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2025/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem01

/-- 等式 (E)：14m²n + 10m² + 133n = 70k + 45。 -/
def E (m n k : ℕ) : Prop := 14 * m ^ 2 * n + 10 * m ^ 2 + 133 * n = 70 * k + 45

/-- (1) 自然数 m に対して，2m² + 19 は 5 の倍数でない。 -/
theorem part1 (m : ℕ) (hm : 0 < m) : ¬ 5 ∣ 2 * m ^ 2 + 19 := by
  sorry

/-- (2) 自然数 m，n，k が等式 (E) を満たすとき，(2m² + 19)(7n + 5) は 70 の倍数である。 -/
theorem part2 (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (h : E m n k) :
    70 ∣ (2 * m ^ 2 + 19) * (7 * n + 5) := by
  sorry

/-- (3) k ≦ 50 のとき，等式 (E) を満たす自然数の組 (m, n, k) は
(1, 5, 10)，(1, 15, 31)，(6, 5, 50) の3つである。 -/
theorem part3 :
    {(m, n, k) : ℕ × ℕ × ℕ | 0 < m ∧ 0 < n ∧ 0 < k ∧ k ≤ 50 ∧ E m n k} =
      {(1, 5, 10), (1, 15, 31), (6, 5, 50)} := by
  sorry

end NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem01
