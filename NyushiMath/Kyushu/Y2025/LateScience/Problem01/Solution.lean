module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem01

/-- 座標空間。 -/
abbrev Space := ℝ × ℝ × ℝ

/-- 点 A(1/2, 0, 4)。 -/
noncomputable def A : Space := (1 / 2, 0, 4)

/-- 3 点 (0, 0, 2)，(1, 0, 3)，(0, 1, 3) を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space :=
  affineSpan ℝ ({(0, 0, 2), (1, 0, 3), (0, 1, 3)} : Set Space)

/-- Q は 2 点 A，P を通る直線と平面 z = 0 との交点：Q は直線 AP 上にあり，かつ平面 z = 0 上
（z 座標が 0）にある。 -/
def IsQ (P Q : Space) : Prop := Q ∈ line[ℝ, A, P] ∧ Q.2.2 = 0

/-- P(s, t, u) が α 上の点で s + t ≠ 2 のとき，直線 AP と平面 z = 0 との交点 Q が存在する。 -/
theorem exists_isQ {s t u : ℝ} (hP : (s, t, u) ∈ α) (hst : s + t ≠ 2) :
    ∃ Q, IsQ (s, t, u) Q := by
  sorry

/-- (1) P(s, t, u) が平面 α 上にあるとき，u = s + t + 2。 -/
theorem part1 {s t u : ℝ} (hP : (s, t, u) ∈ α) : u = s + t + 2 := by
  sorry

/-- (2) P(s, t, u) が α 上の点で s + t ≠ 2 のとき，Q の x 座標は (-7s + t + 2)/(2(s + t - 2))，
y 座標は -4t/(s + t - 2)。 -/
theorem part2 {s t u : ℝ} (hP : (s, t, u) ∈ α) (hst : s + t ≠ 2) {Q : Space}
    (hQ : IsQ (s, t, u) Q) :
    Q.1 = (-7 * s + t + 2) / (2 * (s + t - 2)) ∧ Q.2.1 = -4 * t / (s + t - 2) := by
  sorry

/-- (3) s，t が s² + t² = 1 を満たしながら動くときの Q の軌跡は，平面 z = 0 上の楕円
(x - 1/2)²/6 + (y - 2)²/12 = 1（全体）である。 -/
theorem part3 :
    {X : ℝ × ℝ | ∃ s t u, s ^ 2 + t ^ 2 = 1 ∧ (s, t, u) ∈ α ∧ s + t ≠ 2 ∧
      IsQ (s, t, u) (X.1, X.2, 0)} =
      {X | (X.1 - 1 / 2) ^ 2 / 6 + (X.2 - 2) ^ 2 / 12 = 1} := by
  sorry

end NyushiMath.Kyushu.Y2025.LateScience.Problem01
