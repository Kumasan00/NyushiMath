module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 経済学部 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem06

open MeasureTheory

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C: y = 3x²。 -/
def C : Set Plane := {p | p 1 = 3 * p 0 ^ 2}

/-- C 上の点 A(a, 3a²)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[a, 3 * a ^ 2]

/-- C 上の点 B(b, 3b²)。 -/
noncomputable def B (b : ℝ) : Plane := !₂[b, 3 * b ^ 2]

/-- 直線 AB。 -/
noncomputable def lineAB (a b : ℝ) : Set Plane := line[ℝ, A a, B b]

/-- C と直線 AB で囲まれた図形：C 上にも直線 AB 上にもない点のうち，C と直線 AB を横切らずに
行ける範囲（C と直線 AB の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた図形は境界を含む）。 -/
noncomputable def region (a b : ℝ) : Set Plane :=
  closure {p | p ∉ C ∪ lineAB a b ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ lineAB a b)ᶜ p)}

/-- 図形の面積 S。 -/
noncomputable def S (a b : ℝ) : ℝ := (volume (region a b)).toReal

/-- (1) 面積は S = (b - a)³/2。 -/
theorem part1 {a b : ℝ} (hab : a < b) : S a b = 1 / 2 * (b - a) ^ 3 := by
  sorry

/-- (2) 2 点 A，B 間の距離が 3 のとき，S の取りうる値の最大値は T = 27/2。 -/
theorem part2 : IsGreatest {s | ∃ a b, a < b ∧ dist (A a) (B b) = 3 ∧ S a b = s} (27 / 2) := by
  sorry

/-- (3) 2 点 A，B 間の距離が 3 のとき，直線 AB は点 (0, 7) を通らない。 -/
theorem part3 {a b : ℝ} (hab : a < b) (hAB : dist (A a) (B b) = 3) :
    !₂[0, 7] ∉ lineAB a b := by
  sorry

end NyushiMath.Keio.Y2025.Economics.Problem06
