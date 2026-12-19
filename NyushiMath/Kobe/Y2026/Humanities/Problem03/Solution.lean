module

public import Mathlib
import NyushiMath.Lib.RegularPolygon

/-!
# 神戸大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Humanities/Problem03/README.md)

正六角形の頂点 A，B，C，D，E，F を `H 0`，`H 1`，…，`H 5` で表す。三角形は頂点の集合で表す
（同一直線上にない 3 点からは三角形がただ 1 つ定まる）。四角形は辺の集合で表す（頂点の並べ方を
回転・裏返しで変えても辺の集合は変わらず，辺の集合が同じ四角形は同じ四角形である）。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Humanities.Problem03

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- ABCDEF（A = H₀，B = H₁，…，F = H₅）は一辺の長さが 1 の正六角形：へこみのない六角形（各辺を
通る直線に関して，残りの頂点がすべて同じ側にある）で，辺の長さがすべて 1，内角の大きさがすべて
等しい。添字は mod 6 で考える。 -/
def IsRegularHexagon (H : Fin 6 → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, H i, H (i + 1)].SSameSide (H j) (H k)) ∧
    (∀ i, dist (H i) (H (i + 1)) = 1) ∧
    ∀ i j, ∠ (H (i - 1)) (H i) (H (i + 1)) = ∠ (H (j - 1)) (H j) (H (j + 1))

/-- 一辺の長さが 1 の正六角形が存在する：円に内接する正 N 角形の存在で，N = 6，半径 1 とする
（1辺の長さは 2 sin(π/6) = 1）。 -/
theorem exists_isRegularHexagon : ∃ H : Fin 6 → Plane, IsRegularHexagon H := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨H, -, -, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon 6 (by norm_num)
    (0 : Plane) (EuclideanSpace.single 0 1) one_pos (by simp)
  refine ⟨H, hconv, fun i ↦ ?_, hangle⟩
  rw [hside]
  push_cast
  rw [sin_pi_div_six]
  norm_num

/-- 三角形全体の集合 T：三角形を頂点の集合 X で表す。X は A，…，F のいずれかである相異なる
3 点からなり，その 3 点は同一直線上にない。 -/
def T (H : Fin 6 → Plane) : Set (Set Plane) :=
  {X | X ⊆ Set.range H ∧ X.encard = 3 ∧ ¬ Collinear ℝ X}

/-- B₀B₁B₂B₃ は四角形：どの 3 頂点も同一直線上になく（頂点は相異なり，隣り合う 2 辺は一直線に
ならない），向かい合う辺（B₀B₁ と B₂B₃，B₁B₂ と B₃B₀）は共有点をもたない。 -/
def IsQuadrilateral (B : Fin 4 → Plane) : Prop :=
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ {B i, B j, B k}) ∧
    Disjoint (segment ℝ (B 0) (B 1)) (segment ℝ (B 2) (B 3)) ∧
    Disjoint (segment ℝ (B 1) (B 2)) (segment ℝ (B 3) (B 0))

/-- 四角形 B₀B₁B₂B₃ の辺 BᵢBᵢ₊₁ 全体（添字は mod 4）。辺は両端の点の非順序対で表す。 -/
def sides (B : Fin 4 → Plane) : Set (Sym2 Plane) := Set.range fun i ↦ s(B i, B (i + 1))

/-- 辺（両端の点の非順序対）の長さ。 -/
noncomputable def length (e : Sym2 Plane) : ℝ := Sym2.lift ⟨dist, dist_comm⟩ e

/-- 四角形全体の集合：すべての頂点が A，…，F のいずれかである四角形 B₀B₁B₂B₃ の辺の集合全体。 -/
def quadrilaterals (H : Fin 6 → Plane) : Set (Set (Sym2 Plane)) :=
  {Y | ∃ B, IsQuadrilateral B ∧ Set.range B ⊆ Set.range H ∧ Y = sides B}

/-- Q₁：長さの等しい辺がちょうど 3 本ある四角形全体の集合。 -/
def Q₁ (H : Fin 6 → Plane) : Set (Set (Sym2 Plane)) :=
  {Y ∈ quadrilaterals H | ∃ ℓ, {e ∈ Y | length e = ℓ}.encard = 3}

/-- Q₂：長さの等しい辺が 2 本ずつ 2 組ある四角形全体の集合。 -/
def Q₂ (H : Fin 6 → Plane) : Set (Set (Sym2 Plane)) :=
  {Y ∈ quadrilaterals H | ∃ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ ∧
    {e ∈ Y | length e = ℓ₁}.encard = 2 ∧ {e ∈ Y | length e = ℓ₂}.encard = 2}

/-- 四角形 Y は三角形 X を含む：Y = B₀B₁B₂B₃ と頂点を並べたとき，X ⊆ {B₀, B₁, B₂, B₃}。 -/
def Contains (Y : Set (Sym2 Plane)) (X : Set Plane) : Prop :=
  ∃ B, Y = sides B ∧ X ⊆ Set.range B

/-- S₁(X)：Q₁ の要素で X を含むもの全体。 -/
def S₁ (H : Fin 6 → Plane) (X : Set Plane) : Set (Set (Sym2 Plane)) :=
  {Y | Y ∈ Q₁ H ∧ Contains Y X}

/-- S₂(X)：Q₂ の要素で X を含むもの全体。 -/
def S₂ (H : Fin 6 → Plane) (X : Set Plane) : Set (Set (Sym2 Plane)) :=
  {Y | Y ∈ Q₂ H ∧ Contains Y X}

/-- 三角形 X（頂点の集合）は正三角形：3 辺の長さが等しい。 -/
def IsEquilateral (X : Set Plane) : Prop :=
  ∃ a b c, X = {a, b, c} ∧ dist a b = dist b c ∧ dist b c = dist c a

/-- 三角形 X（頂点の集合）は二等辺三角形：ある 2 辺の長さが等しい。 -/
def IsIsosceles (X : Set Plane) : Prop :=
  ∃ a b c, X = {a, b, c} ∧ dist a b = dist a c

/-- 三角形 X（頂点の集合）は直角三角形：ある内角が直角。 -/
def IsRight (X : Set Plane) : Prop :=
  ∃ a b c, X = {a, b, c} ∧ ∠ b a c = π / 2

/-- (1) n(T) = 20。 -/
theorem part1 (H : Fin 6 → Plane) (hH : IsRegularHexagon H) : (T H).encard = 20 := by
  sorry

/-- (2) n(Q₁) = 6，n(Q₂) = 9。 -/
theorem part2 (H : Fin 6 → Plane) (hH : IsRegularHexagon H) :
    (Q₁ H).encard = 6 ∧ (Q₂ H).encard = 9 := by
  sorry

/-- (3) 各三角形 X ∈ T は正三角形でない二等辺三角形，直角三角形，正三角形のいずれかであり，
(n(S₁(X)), n(S₂(X))) は，正三角形でない二等辺三角形なら (2, 1)，直角三角形なら (1, 2)，
正三角形なら (0, 3)。 -/
theorem part3 (H : Fin 6 → Plane) (hH : IsRegularHexagon H) (X : Set Plane) (hX : X ∈ T H) :
    ((IsIsosceles X ∧ ¬ IsEquilateral X) ∨ IsRight X ∨ IsEquilateral X) ∧
      (IsIsosceles X ∧ ¬ IsEquilateral X → (S₁ H X).encard = 2 ∧ (S₂ H X).encard = 1) ∧
      (IsRight X → (S₁ H X).encard = 1 ∧ (S₂ H X).encard = 2) ∧
      (IsEquilateral X → (S₁ H X).encard = 0 ∧ (S₂ H X).encard = 3) := by
  sorry

end NyushiMath.Kobe.Y2026.Humanities.Problem03
