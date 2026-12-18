module

public import Mathlib

/-!
# 神戸大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Humanities/Problem03/README.md)

さいころ 1 個を 2 回投げた結果は，出た目の組 (a, b) で表す。目の組は 6² 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6² で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Humanities.Problem03

open MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- さいころ 1 個を 2 回続けて投げたときの目の組 (a, b) の全体：a, b はそれぞれ 1 以上 6 以下の
整数。 -/
def outcomes : Finset (ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b) が事象 E を満たす確率：6² 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ)) | E t}.ncard / 6 ^ 2

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 点 A(cos (a/6)π, sin (a/6)π)。 -/
noncomputable def A (a : ℕ) : Plane := !₂[cos ((a : ℝ) / 6 * π), sin ((a : ℝ) / 6 * π)]

/-- 点 B(cos ((b + 6)/6)π, sin ((b + 6)/6)π)。 -/
noncomputable def B (b : ℕ) : Plane :=
  !₂[cos (((b : ℝ) + 6) / 6 * π), sin (((b : ℝ) + 6) / 6 * π)]

/-- (1) 3 点 O，A，B が一直線上にある確率は 1/6。 -/
theorem part1 : prob (fun (a, b) ↦ Collinear ℝ {O, A a, B b}) = 1 / 6 := by
  sorry

/-- (2) 3 点 O，A，B が一直線上になく，かつ三角形 OAB の面積が 1/4 以下である確率は 1/3。 -/
theorem part2 :
    prob (fun (a, b) ↦ ¬ Collinear ℝ {O, A a, B b} ∧
      (volume (convexHull ℝ {O, A a, B b})).toReal ≤ 1 / 4) = 1 / 3 := by
  sorry

/-- (3) 2 点 A，B 間の距離が 1 より大きい確率は 5/6。 -/
theorem part3 : prob (fun (a, b) ↦ 1 < dist (A a) (B b)) = 5 / 6 := by
  sorry

end NyushiMath.Kobe.Y2025.Humanities.Problem03
