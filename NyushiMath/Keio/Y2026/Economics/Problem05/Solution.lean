module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 慶應義塾大学 2026年度入試 経済学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem05

open EuclideanGeometry MeasureTheory Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四角形 ABCD は 1 辺の長さが 1 の正方形：4 辺の長さがすべて 1 で，4 つの角がすべて直角。 -/
def IsUnitSquare (A B C D : Space) : Prop :=
  dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1 ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- 三角形 PQR は正三角形：3 辺の長さが等しい（長さは 0 でない）。 -/
def IsEquilateral (P Q R : Space) : Prop :=
  P ≠ Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R P

/-- 正四角錐 O-ABCD：底面 ABCD は 1 辺の長さが 1 の正方形で，4 つの側面 OAB，OBC，OCD，ODA は
正三角形。 -/
def IsPyramid (O A B C D : Space) : Prop :=
  IsUnitSquare A B C D ∧
    IsEquilateral O A B ∧ IsEquilateral O B C ∧ IsEquilateral O C D ∧ IsEquilateral O D A

/-- OB を t : (1 - t) に内分する点 E。 -/
noncomputable def E (O B : Space) (t : ℝ) : Space := AffineMap.lineMap O B t

/-- OD を (1 - t) : t に内分する点 F。 -/
noncomputable def F (O D : Space) (t : ℝ) : Space := AffineMap.lineMap O D (1 - t)

/-- ∠EAF = θ とするときの cos θ。 -/
noncomputable def cosθ (O A B D : Space) (t : ℝ) : ℝ := cos (∠ (E O B t) A (F O D t))

/-- (3)(4) の条件：0 < t < 1 の範囲で，cos θ の値は t のとき最大になる。 -/
def IsMaxAt (O A B D : Space) (t : ℝ) : Prop :=
  t ∈ Set.Ioo 0 1 ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1, cosθ O A B D s ≤ cosθ O A B D t

/-- G は，3 点 A，E，F の定める平面と直線 OC の交点（ただ1つの共有点）。 -/
def IsG (O A B C D : Space) (t : ℝ) (G : Space) : Prop :=
  (affineSpan ℝ {A, E O B t, F O D t} : Set Space) ∩ line[ℝ, O, C] = {G}

/-- 四角錐 O-AEGF の体積 V：5 頂点の凸包の体積。 -/
noncomputable def V (O A B D : Space) (t : ℝ) (G : Space) : ℝ :=
  (volume (convexHull ℝ {O, A, E O B t, G, F O D t})).toReal

/-- 正四角錐 O-ABCD が存在する：A(0, 0, 0)，B(1, 0, 0)，C(1, 1, 0)，D(0, 1, 0)，
O(1/2, 1/2, √2/2)。 -/
theorem exists_isPyramid : ∃ O A B C D, IsPyramid O A B C D := by
  sorry

/-- cos θ の値が最大になる t と，そのときの交点 G が存在する。 -/
theorem exists_isMaxAt_isG {O A B C D : Space} (h : IsPyramid O A B C D) :
    ∃ t G, IsMaxAt O A B D t ∧ IsG O A B C D t G := by
  sorry

/-- (1) |AE→| = √(t² - t + 1)，AE→ · AF→ = 1/2。 -/
theorem part1 {O A B C D : Space} (h : IsPyramid O A B C D) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ‖E O B t - A‖ = √(t ^ 2 - t + 1) ∧ inner ℝ (E O B t - A) (F O D t - A) = 1 / 2 := by
  sorry

/-- (2) cos θ の取りうる値の範囲は 1/2 < cos θ ≤ 2/3。 -/
theorem part2 {O A B C D : Space} (h : IsPyramid O A B C D) (c : ℝ) :
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, cosθ O A B D t = c) ↔ c ∈ Set.Ioc (1 / 2) (2 / 3) := by
  sorry

/-- (3) OG→ = α OA→ + β OB→ + γ OD→ と表すとき，α = -1/3，β = 1/3，γ = 1/3。 -/
theorem part3 {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) (α β γ : ℝ) :
    G - O = α • (A - O) + β • (B - O) + γ • (D - O) ↔ α = -1 / 3 ∧ β = 1 / 3 ∧ γ = 1 / 3 := by
  sorry

/-- (4) 四角錐 O-AEGF の体積は V = √2/36。 -/
theorem part4 {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) : V O A B D t G = √2 / 36 := by
  sorry

end NyushiMath.Keio.Y2026.Economics.Problem05
