module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 教育学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem01/README.md)

(3) の角柱の頂点は，一方の底面の頂点 `P 0`，…，`P 4` と，もう一方の底面の頂点 `Q 0`，…，`Q 4`
（`P i` と `Q i` を結ぶ線分が側面の辺）で表す。4点の選び方は，10個の頂点の番号（`P i` は `Sum.inl i`，`Q i` は
`Sum.inr i`）の4元部分集合で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem01

open EuclideanGeometry MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- (1) の数：-1² + 2² - 3² + 4² - … - (2k - 1)² + (2k)²。 -/
def altSum (k : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 (2 * k), (-1) ^ i * (i : ℤ) ^ 2

/-- 点 A(1, 0)。 -/
noncomputable def A : Plane := !₂[1, 0]

/-- 点 B(0, -1)。 -/
noncomputable def B : Plane := !₂[0, -1]

/-- 点 C(-1, 1)。 -/
noncomputable def C : Plane := !₂[-1, 1]

/-- O は △PQR の外心：P，Q，R から等距離な点。 -/
def IsCircumcenter (P Q R O : Plane) : Prop := dist O P = dist O Q ∧ dist O Q = dist O R

/-- 点 X を点 O を中心として反時計回りに θ だけ回転した点。 -/
noncomputable def rotate (O : Plane) (θ : ℝ) (X : Plane) : Plane :=
  !₂[O 0 + (cos θ * (X 0 - O 0) - sin θ * (X 1 - O 1)),
    O 1 + (sin θ * (X 0 - O 0) + cos θ * (X 1 - O 1))]

/-- 頂点 P から対辺 QR またはその延長に下ろした垂線（P を通り QR に垂直な直線）。 -/
def perpendicular (P Q R : Plane) : Set Plane := {X | inner ℝ (X - P) (R - Q) = 0}

/-- H は △PQR の垂心：3頂点から対辺またはその延長に下ろした3本の垂線の交点。 -/
def IsOrthocenter (P Q R H : Plane) : Prop :=
  H ∈ perpendicular P Q R ∧ H ∈ perpendicular Q R P ∧ H ∈ perpendicular R P Q

/-- (2) の対象：△ABC をその外心 O を中心として反時計回りに π/3 だけ回転して得られる三角形の垂心
全体。 -/
def rotatedOrthocenters : Set Plane :=
  {H | ∃ O, IsCircumcenter A B C O ∧
    IsOrthocenter (rotate O (π / 3) A) (rotate O (π / 3) B) (rotate O (π / 3) C) H}

/-- P₀P₁P₂P₃P₄ は空間内の正5角形：同一平面上にあるへこみのない5角形（各辺を通る直線に関して，残りの
頂点がすべて同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod 5 で
考える。 -/
def IsRegularPentagon (P : Fin 5 → Space) : Prop :=
  Coplanar ℝ (Set.range P) ∧
    (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, P i, P (i + 1)].SSameSide (P j) (P k)) ∧
    (∀ i j, dist (P i) (P (i + 1)) = dist (P j) (P (j + 1))) ∧
    ∀ i j, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P (j - 1)) (P j) (P (j + 1))

/-- P₀…P₄ と Q₀…Q₄ は，底面が正5角形である5角柱の2つの底面：P₀…P₄ は正5角形で，Q₀…Q₄ は
それを底面に平行でないベクトル v だけ平行移動したもの。 -/
def IsPentagonalPrism (P Q : Fin 5 → Space) : Prop :=
  IsRegularPentagon P ∧ ∃ v ∉ vectorSpan ℝ (Set.range P), ∀ i, Q i = P i + v

/-- 5角柱の10個の頂点。 -/
def vertex (P Q : Fin 5 → Space) : Fin 5 ⊕ Fin 5 → Space := Sum.elim P Q

/-- 5角柱の頂点から相異なる4点を選ぶ選び方：頂点の番号の4元部分集合（どれも同様に確からしい）。 -/
def choices : Finset (Finset (Fin 5 ⊕ Fin 5)) := Finset.univ.powersetCard 4

open scoped Classical in
/-- (3) の確率：選んだ4点が同一平面上にある選び方の，選び方全体に対する割合。 -/
noncomputable def coplanarProb (P Q : Fin 5 → Space) : ℚ :=
  (choices.filter fun s : Finset (Fin 5 ⊕ Fin 5) ↦
    Coplanar ℝ (vertex P Q '' s)).card / choices.card

/-- (4) の条件：ABCD は四面体（4点は同一平面上にない）で，辺 AB，BC，CD，DA の長さは 1。 -/
def IsTetrahedron (A B C D : Space) : Prop :=
  ¬ Coplanar ℝ ({A, B, C, D} : Set Space) ∧
    dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1

/-- 四面体 ABCD（4点 A，B，C，D の凸包）の体積。 -/
noncomputable def tetraVolume (A B C D : Space) : ℝ :=
  (volume (convexHull ℝ ({A, B, C, D} : Set Space))).toReal

/-- (4) の対象：条件を満たす四面体 ABCD の体積のとりうる値全体。 -/
def volumes : Set ℝ := {V | ∃ A B C D, IsTetrahedron A B C D ∧ tetraVolume A B C D = V}

/-- 底面が正5角形である5角柱は存在する。 -/
theorem exists_isPentagonalPrism : ∃ P Q, IsPentagonalPrism P Q := by
  sorry

/-- (1) -1² + 2² - 3² + 4² - … - (2k - 1)² + (2k)² = 2k² + k。 -/
theorem part1 (k : ℕ) (hk : 0 < k) : altSum k = 2 * (k : ℤ) ^ 2 + k := by
  sorry

/-- (2) 垂心の座標は (√3/4 + 1/12, √3/4 - 1/12)。 -/
theorem part2 : rotatedOrthocenters = {!₂[√3 / 4 + 1 / 12, √3 / 4 - 1 / 12]} := by
  sorry

/-- (3) 4点が同一平面上にある確率は 1/7。 -/
theorem part3 {P Q : Fin 5 → Space} (h : IsPentagonalPrism P Q) : coplanarProb P Q = 1 / 7 := by
  sorry

/-- (4) 四面体 ABCD の体積の最大値は 2√3/27。 -/
theorem part4 : IsGreatest volumes (2 * √3 / 27) := by
  sorry

end NyushiMath.Waseda.Y2025.Education.Problem01
