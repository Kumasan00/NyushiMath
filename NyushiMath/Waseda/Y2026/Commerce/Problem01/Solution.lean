module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 商学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Commerce/Problem01/README.md)

(2) の解 α₁，α₂，…，α₁₁ を `α : Fin 11 → ℂ` の `α 0`，`α 1`，…，`α 10` で表す。(3) の点 P₀，P₁，…，P₄ₙ を
`P : ℕ → Space` の `P 0`，`P 1`，…，`P (4 * n)` で表す（それより後の `P i` は使わない）。(4) の頂点
A₁，A₂，…，Aₙ を順に `A : Fin n → Space` の `A 0`，`A 1`，…，`A (n - 1)` で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Commerce.Problem01

open EuclideanGeometry MeasureTheory Polynomial Real RealInnerProductSpace

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-! ### (1) -/

/-- 設定：O を中心とする半径 1 の円に，∠A が鈍角である三角形 ABC が内接していて，∠C = α。 -/
def Setting (α : ℝ) (O A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ (dist A O = 1 ∧ dist B O = 1 ∧ dist C O = 1) ∧
    π / 2 < ∠ B A C ∧ ∠ A C B = α

/-- O を中心とする半径 1 の円の，点 Z を含まない弧 XY：円周上の点のうち，直線 XY に関して Z と反対側に
あるもの全体（両端 X，Y を含む）。 -/
def arc (O X Y Z : Plane) : Set Plane := {Q | dist Q O = 1 ∧ line[ℝ, X, Y].WOppSide Z Q}

/-- 点 P を含まない弧 AB と 2 つの弦 AP，BP の和集合。 -/
def boundary (O A B P : Plane) : Set Plane := arc O A B P ∪ segment ℝ A P ∪ segment ℝ B P

/-- 点 P を含まない弧 AB と 2 つの弦 AP，BP で囲まれる部分：これらの上にない点のうち，これらを横切らずに
行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれる部分は境界を含む）。 -/
def region (O A B P : Plane) : Set Plane :=
  closure {p | p ∉ boundary O A B P ∧
    Bornology.IsBounded (connectedComponentIn (boundary O A B P)ᶜ p)}

/-- (1) の対象：点 P が A を含まない弧 BC 上を動くとき（弦 BP があるので P ≠ B）の，面積 D の値全体。 -/
def areas (O A B C : Plane) : Set ℝ :=
  {D | ∃ P ∈ arc O B C A, P ≠ B ∧ D = (volume (region O A B P)).toReal}

/-- 0 < α < π/2 のとき，設定をみたす三角形が存在する。 -/
theorem exists_setting {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) :
    ∃ O A B C : Plane, Setting α O A B C := by
  sorry

/-- (1) (ア) D の最大値は α + sin α。 -/
theorem part1 {α : ℝ} {O A B C : Plane} (h : Setting α O A B C) :
    IsGreatest (areas O A B C) (α + sin α) := by
  sorry

/-! ### (2) -/

/-- 方程式 x¹¹ + 17x + 5 = 0 の（複素数の範囲の）解全体が α₁，α₂，…，α₁₁。 -/
def IsSolutions (α : Fin 11 → ℂ) : Prop := Set.range α = {x | x ^ 11 + 17 * x + 5 = 0}

/-- 条件：f(x) は 11 次の多項式で，(i) x¹¹ の係数は 1，(ii) 方程式 f(x) = 0 は α₁²，α₂²，…，α₁₁² を解に
もつ。 -/
def IsF (α : Fin 11 → ℂ) (f : ℂ[X]) : Prop :=
  f.natDegree = 11 ∧ f.coeff 11 = 1 ∧ ∀ i, f.eval (α i ^ 2) = 0

/-- 方程式 x¹¹ + 17x + 5 = 0 の解は α₁，α₂，…，α₁₁ と番号を付けられる。 -/
theorem exists_isSolutions : ∃ α, IsSolutions α := by
  sorry

/-- (2) (イ) f(x) = x¹¹ + 34x⁶ + 289x - 25。 -/
theorem part2 {α : Fin 11 → ℂ} (hα : IsSolutions α) (f : ℂ[X]) :
    IsF α f ↔ f = X ^ 11 + 34 * X ^ 6 + 289 * X - 25 := by
  sorry

/-! ### (3) -/

/-- ABCD は 1 辺の長さが 1 の正四面体（6 辺の長さがすべて 1）。 -/
def IsRegularTetrahedron (A B C D : Space) : Prop :=
  dist A B = 1 ∧ dist A C = 1 ∧ dist A D = 1 ∧ dist B C = 1 ∧ dist B D = 1 ∧ dist C D = 1

/-- 点 P₀，P₁，…，P₄ₙ の条件：(i) k = 0, 1, …, n - 1 に対し，P₄ₖ，P₄ₖ₊₁，P₄ₖ₊₂，P₄ₖ₊₃ はそれぞれ辺 AB，BC，
CD，DA 上にある。(ii) P₀ = A，P₄ₙ = B。 -/
def IsPath (n : ℕ) (A B C D : Space) (P : ℕ → Space) : Prop :=
  (∀ k < n, P (4 * k) ∈ segment ℝ A B ∧ P (4 * k + 1) ∈ segment ℝ B C ∧
      P (4 * k + 2) ∈ segment ℝ C D ∧ P (4 * k + 3) ∈ segment ℝ D A) ∧
    P 0 = A ∧ P (4 * n) = B

/-- 1 辺の長さが 1 の正四面体が存在する。 -/
theorem exists_isRegularTetrahedron : ∃ A B C D : Space, IsRegularTetrahedron A B C D := by
  sorry

/-- (3) (ウ) 和 P₀P₁ + P₁P₂ + … + P₄ₙ₋₁P₄ₙ のとりうる値の最小値は √(4n² + 2n + 1)。 -/
theorem part3 {n : ℕ} (hn : 0 < n) {A B C D : Space} (h : IsRegularTetrahedron A B C D) :
    IsLeast {L | ∃ P, IsPath n A B C D P ∧ L = ∑ i ∈ Finset.range (4 * n), dist (P i) (P (i + 1))}
      √(4 * n ^ 2 + 2 * n + 1) := by
  sorry

/-! ### (4) -/

/-- 空間の点 A₁，A₂，…，Aₙ がこの順に正 n 角形の頂点：同一平面上にあり，どの辺についても残りの頂点が辺を
含む直線の同じ側にあって（凸多角形），辺の長さがすべて等しく，内角がすべて等しい。 -/
def IsRegularPolygon {n : ℕ} [NeZero n] (A : Fin n → Space) : Prop :=
  Coplanar ℝ (Set.range A) ∧
    (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, A i, A (i + 1)].SSameSide (A j) (A k)) ∧
    (∀ i j, dist (A i) (A (i + 1)) = dist (A j) (A (j + 1))) ∧
    ∀ i j, ∠ (A (i - 1)) (A i) (A (i + 1)) = ∠ (A (j - 1)) (A j) (A (j + 1))

/-- 設定：正 n 角形 A₁A₂…Aₙ の頂点は点 O を中心とする半径 3 の球面上にあり，O から正 n 角形を含む平面に
下ろした垂線を OH とすると（H は平面上の点で，OH は平面に垂直），OH = 2。 -/
def PolygonSetting {n : ℕ} [NeZero n] (O H : Space) (A : Fin n → Space) : Prop :=
  IsRegularPolygon A ∧ (∀ i, dist (A i) O = 3) ∧
    H ∈ affineSpan ℝ (Set.range A) ∧
    (∀ X ∈ affineSpan ℝ (Set.range A), ⟪X - H, H - O⟫ = 0) ∧ dist O H = 2

/-- n ≧ 3 のとき，設定をみたす正 n 角形が存在する。 -/
theorem exists_polygonSetting {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ (O H : Space) (A : Fin n → Space), PolygonSetting O H A := by
  sorry

/-- (4) (エ) 1 ≦ i < j ≦ n である i，j に対する内積 OAᵢ→ · OAⱼ→ の総和は 2n² - (9/2)n。 -/
theorem part4 {n : ℕ} [NeZero n] (hn : 3 ≤ n) {O H : Space} {A : Fin n → Space}
    (h : PolygonSetting O H A) :
    ∑ i, ∑ j ∈ Finset.Ioi i, ⟪A i - O, A j - O⟫ = 2 * (n : ℝ) ^ 2 - 9 / 2 * n := by
  sorry

end NyushiMath.Waseda.Y2026.Commerce.Problem01
