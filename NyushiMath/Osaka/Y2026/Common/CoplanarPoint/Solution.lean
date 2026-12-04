module

public import Mathlib

/-!
# 同一平面上の点 P と空間ベクトル（大阪大学 2026年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Common/CoplanarPoint/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Common.CoplanarPoint

open EuclideanGeometry Real

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 空間内の 4 点 O, A, B, C で，OA = OB = OC = 1，∠AOB = ∠AOC = 90°，∠BOC = 60°。 -/
def Base (O A B C : Space) : Prop :=
  dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧
    ∠ A O B = π / 2 ∧ ∠ A O C = π / 2 ∧ ∠ B O C = π / 3

/-- t は正の実数で，D, E は OD→ = t OB→，OE→ = (2t + 1) OC→ をみたす点。 -/
def IsDE (t : ℝ) (O B C D E : Space) : Prop :=
  0 < t ∧ D - O = t • (B - O) ∧ E - O = (2 * t + 1) • (C - O)

/-- P は OA→ · OP→ = -1，OB→ · OP→ = 1 をみたし，4 点 A, D, E, P は同一平面上にある。 -/
def IsP (O A B D E P : Space) : Prop :=
  inner ℝ (A - O) (P - O) = -1 ∧ inner ℝ (B - O) (P - O) = 1 ∧
    Coplanar ℝ ({A, D, E, P} : Set Space)

/-- 問題の設定：点 O, A, B, C, D, E, P。 -/
def Setting (t : ℝ) (O A B C D E P : Space) : Prop :=
  Base O A B C ∧ IsDE t O B C D E ∧ IsP O A B D E P

/-- (1) AP→ = -2a→ + 4t² b→ + (2 - 8t²) c→。 -/
theorem part1 {t : ℝ} {O A B C D E P : Space} (h : Setting t O A B C D E P) :
    P - A = (-2 : ℝ) • (A - O) + (4 * t ^ 2) • (B - O) + (2 - 8 * t ^ 2) • (C - O) := by
  sorry

/-- (2) の対象：O, A, B, C を固定して t > 0 の範囲を動かすときの |AP→| の値全体。 -/
def values2 (O A B C : Space) : Set ℝ :=
  {d | ∃ t D E P, Setting t O A B C D E P ∧ ‖P - A‖ = d}

/-- (2) の対象：O, A, B, C を固定したとき，t で |AP→| が最小となる。 -/
def IsMinimizer2 (O A B C : Space) (t : ℝ) : Prop :=
  ∃ D E P, Setting t O A B C D E P ∧ IsLeast (values2 O A B C) ‖P - A‖

/-- (2) |AP→| の最小値は √5 で，そのときの t の値は 1/2。 -/
theorem part2 {O A B C : Space} (h : Base O A B C) :
    IsLeast (values2 O A B C) √5 ∧ (∀ t, IsMinimizer2 O A B C t ↔ t = 1 / 2) := by
  sorry

end NyushiMath.Osaka.Y2026.Common.CoplanarPoint
