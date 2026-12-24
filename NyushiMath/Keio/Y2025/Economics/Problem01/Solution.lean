module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 経済学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem01

open MeasureTheory Real

/-! ### (1) -/

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 点 A(5, 0)。 -/
noncomputable def A : Plane := !₂[5, 0]

/-- 点 B(5 cos α, 5 sin α)。 -/
noncomputable def B (α : ℝ) : Plane := !₂[5 * cos α, 5 * sin α]

/-- 点 C(5 cos 3α, 5 sin 3α)。 -/
noncomputable def C (α : ℝ) : Plane := !₂[5 * cos (3 * α), 5 * sin (3 * α)]

/-- 三角形 PQR の面積。 -/
noncomputable def area (P Q R : Plane) : ℝ := (volume (convexHull ℝ {P, Q, R})).toReal

/-- (1) (a) △OAB の面積は (1)(2)/(3) = 15/2，辺 AB の長さは √((4)(5)) = √10。 -/
theorem part1_1 {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    area O A (B α) = 15 / 2 ∧ dist A (B α) = √10 := by
  sorry

/-- (1) (b) △OBC の面積は (6)(7) = 12，辺 BC の長さは (8) = 6。 -/
theorem part1_2 {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    area O (B α) (C α) = 12 ∧ dist (B α) (C α) = 6 := by
  sorry

/-- (1) (c) 線分 AC の長さは ((9)(10)/(11))√((12)(13)) = (13/5)√10。 -/
theorem part1_3 {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    dist A (C α) = 13 / 5 * √10 := by
  sorry

/-! ### (2) -/

/-- 不等式 (1)：|m + n - 6| + |m - n - 2| ≤ 6。 -/
def Ineq (m n : ℤ) : Prop := |m + n - 6| + |m - n - 2| ≤ 6

/-- (2) (m + n - 6)(m - n - 2) ≥ 0 のとき，不等式 (1) を満たすための必要十分条件は
(14) = 1 ≤ m ≤ (15) = 7。(m + n - 6)(m - n - 2) ≤ 0 のとき，必要十分条件は (16)(17) = -1 ≤ n ≤ (18) = 5。
(m - n)(m + n - 6) = (m - (19))² - (n - (20))² で，(19) = 3，(20) = 3。m と n が (1) を満たすとき，
(m - n)(m + n - 6) の最大値は (21)(22) = 16。 -/
theorem part2 :
    (∀ m n : ℤ, 0 ≤ (m + n - 6) * (m - n - 2) → (Ineq m n ↔ 1 ≤ m ∧ m ≤ 7)) ∧
    (∀ m n : ℤ, (m + n - 6) * (m - n - 2) ≤ 0 → (Ineq m n ↔ -1 ≤ n ∧ n ≤ 5)) ∧
    (∀ m n : ℤ, (m - n) * (m + n - 6) = (m - 3) ^ 2 - (n - 3) ^ 2) ∧
    IsGreatest {k : ℤ | ∃ m n : ℤ, Ineq m n ∧ k = (m - n) * (m + n - 6)} 16 := by
  sorry

end NyushiMath.Keio.Y2025.Economics.Problem01
