module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem06

open MeasureTheory Real Set

/-- C_a（0 ≤ a ≤ 1 で用いる）：a = 0 のとき 2 点 (0, -1)，(0, 1) を結ぶ線分，a = 1 のとき
2 点 (-1, 0)，(1, 0) を結ぶ線分，0 < a < 1 のとき楕円 x²/a² + y²/(1 - a)² = 1。 -/
noncomputable def C (a : ℝ) : Set (ℝ × ℝ) :=
  if a = 0 then segment ℝ (0, -1) (0, 1)
  else if a = 1 then segment ℝ (-1, 0) (1, 0)
  else {p | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / (1 - a) ^ 2 = 1}

/-- D：a が 0 ≤ a ≤ 1 を満たしながら動くとき，C_a が通過する領域。 -/
noncomputable def D : Set (ℝ × ℝ) := ⋃ a ∈ Icc (0 : ℝ) 1, C a

/-- D を x 軸の周りに1回転させてできる立体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- (1) -1 ≤ x ≤ 1 のとき，点 (x, y) が D に含まれるような y の範囲は
-(1 - |x|^{2/3})^{3/2} ≤ y ≤ (1 - |x|^{2/3})^{3/2}。 -/
theorem part1 (x y : ℝ) (hx : x ∈ Icc (-1) 1) :
    (x, y) ∈ D ↔
      y ∈ Icc (-(1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
        ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
  sorry

/-- (2) D の面積は 3π/8。 -/
theorem part2 : (volume D).toReal = 3 * π / 8 := by
  sorry

/-- (3) D を x 軸の周りに1回転させてできる立体の体積は 32π/105。 -/
theorem part3 : (volume solid).toReal = 32 * π / 105 := by
  sorry

end NyushiMath.Tohoku.Y2026.LateScience.Problem06
