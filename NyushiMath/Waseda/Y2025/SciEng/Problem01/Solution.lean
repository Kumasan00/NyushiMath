module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem01

open Complex MeasureTheory

/-- 軌跡 C：複素数 z が円 |z| = 1 の上を動くとき，w = ((1 + √2)/2)z + ((1 - √2)/2)(1/z) を満たす
点 w 全体。 -/
noncomputable def C : Set ℂ :=
  {w | ∃ z : ℂ, ‖z‖ = 1 ∧ w = ((1 + √2) / 2) * z + ((1 - √2) / 2) * (1 / z)}

/-- (2) の円 |z - (2 + √2)/2| = √2。 -/
noncomputable def circle : Set ℂ := {z | ‖z - (2 + √2) / 2‖ = √2}

/-- (3) の C で囲まれる領域：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）が
有界であるもの全体の閉包（囲まれる領域は境界を含む）。 -/
noncomputable def region : Set ℂ :=
  closure {p | p ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ p)}

/-- (3) の |z - (2 + √2)/2| ≦ √2 の表す領域。 -/
noncomputable def disk : Set ℂ := {z | ‖z - (2 + √2) / 2‖ ≤ √2}

/-- (1) C は，w = x + yi とおくと方程式 x² + y²/2 = 1 で表される楕円（原点を中心とし，実軸と ±1 で，
虚軸と ±√2 i で交わる）。 -/
theorem part1 : C = {w | w.re ^ 2 + w.im ^ 2 / 2 = 1} := by
  sorry

/-- (2) C と円 |z - (2 + √2)/2| = √2 の共有点は √2/2 ± i。 -/
theorem part2 : C ∩ circle = {√2 / 2 + I, √2 / 2 - I} := by
  sorry

/-- (3) C で囲まれる領域と |z - (2 + √2)/2| ≦ √2 の表す領域の共通部分の面積は
((2 + √2)/4)π - (2 + √2)/2。 -/
theorem part3 :
    (volume (region ∩ disk)).toReal = (2 + √2) / 4 * Real.pi - (2 + √2) / 2 := by
  sorry

end NyushiMath.Waseda.Y2025.SciEng.Problem01
