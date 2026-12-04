module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem03

/-- 等式 6∫₀² |x² - a| dx = a² - 2a + k。 -/
def Holds (k a : ℝ) : Prop := 6 * ∫ x in (0 : ℝ)..2, |x ^ 2 - a| = a ^ 2 - 2 * a + k

/-- 等式が成り立つ実数 a がちょうど 4 つ存在するのは，13 < k < 33 のとき。 -/
theorem main (k : ℝ) : {a : ℝ | Holds k a}.encard = 4 ↔ k ∈ Set.Ioo 13 33 := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem03
