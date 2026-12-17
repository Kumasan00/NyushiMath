module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem06

open Finset

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open scoped Classical in
/-- xy 平面の点で x 座標と y 座標がともに 1 以上 n 以下の整数であるもの全体の集合 A。 -/
noncomputable def A (n : ℕ) : Finset Plane :=
  (Icc (1 : ℤ) n ×ˢ Icc (1 : ℤ) n).image fun p ↦ !₂[(p.1 : ℝ), (p.2 : ℝ)]

open scoped Classical in
/-- 事象 E の確率：A から異なる 2 点 P，Q を選ぶ選び方（P，Q の順序を区別した組 (P, Q)。どれも
同様に確からしい）のうち E を満たすものの割合。 -/
noncomputable def prob (n : ℕ) (E : Plane → Plane → Prop) : ℚ :=
  #{ω ∈ (A n).offDiag | E ω.1 ω.2} / #(A n).offDiag

/-- PR = QR = 1 となる A の点 R が存在する。 -/
def HasR (n : ℕ) (P Q : Plane) : Prop :=
  ∃ R ∈ A n, dist P R = 1 ∧ dist Q R = 1

/-- (2) の対象：P = (3, 3) のとき，PR = QR = 1 となる A の点 R が存在する条件付き確率。 -/
noncomputable def condProb (n : ℕ) : ℚ :=
  prob n (fun P Q ↦ P = !₂[3, 3] ∧ HasR n P Q) / prob n (fun P _ ↦ P = !₂[3, 3])

/-- (1) PQ = 1 となる確率は 4/(n(n + 1))。 -/
theorem part1 (n : ℕ) (hn : 5 ≤ n) :
    prob n (fun P Q ↦ dist P Q = 1) = 4 / (n * (n + 1)) := by
  sorry

/-- (2) P = (3, 3) のとき，PR = QR = 1 となる A の点 R が存在する条件付き確率は 8/(n² - 1)。 -/
theorem part2 (n : ℕ) (hn : 5 ≤ n) : condProb n = 8 / (n ^ 2 - 1) := by
  sorry

/-- (3) PR = QR = 1 となる A の点 R が存在する確率は 4(2n² - 4n + 1)/(n²(n² - 1))。 -/
theorem part3 (n : ℕ) (hn : 5 ≤ n) :
    prob n (HasR n) = 4 * (2 * n ^ 2 - 4 * n + 1) / (n ^ 2 * (n ^ 2 - 1)) := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem06
