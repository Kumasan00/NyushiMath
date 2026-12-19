module

public import Mathlib

/-!
# 神戸大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem01

open EuclideanGeometry MeasureTheory Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- V₀V₁…V_{N-1} が正 N 角形：へこみのない N 角形（各辺を通る直線に関して，残りの頂点がすべて
同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod N で考え，
Vᵢ の両隣の頂点は Vᵢ₋₁，Vᵢ₊₁。 -/
def IsRegularPolygon {N : ℕ} [NeZero N] (V : Fin N → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
    (∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) ∧
    ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))

/-- 設定：X は点 O を中心とする半径 1 の円に内接する（すべての頂点が円周上にある）
正 3·2ⁿ 角形で，P₂ は X の頂点，P₁，P₃ は P₂ の両隣の頂点。 -/
def Setting (n : ℕ) (O P₁ P₂ P₃ : Plane) : Prop :=
  ∃ V : Fin (3 * 2 ^ n) → Plane, IsRegularPolygon V ∧ (∀ i, dist (V i) O = 1) ∧
    ∃ i, P₂ = V i ∧ P₁ = V (i - 1) ∧ P₃ = V (i + 1)

/-- 設定をみたす正 3·2ⁿ 角形と頂点 P₁，P₂，P₃ が存在する：
O を原点，Vₖ = (cos(2πk/(3·2ⁿ)), sin(2πk/(3·2ⁿ))) とする。 -/
theorem exists_setting (n : ℕ) (hn : 0 < n) : ∃ O P₁ P₂ P₃ : Plane, Setting n O P₁ P₂ P₃ := by
  sorry

/-- △P₁P₂P₃ の面積：3頂点の凸包の面積。 -/
noncomputable def area (P₁ P₂ P₃ : Plane) : ℝ := (volume (convexHull ℝ {P₁, P₂, P₃})).toReal

/-- (1) θₙ = ∠P₁OP₂ として，Sₙ = (1 - cos θₙ) sin θₙ。 -/
theorem part1 {n : ℕ} (hn : 0 < n) {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    area P₁ P₂ P₃ = (1 - cos (∠ P₁ O P₂)) * sin (∠ P₁ O P₂) := by
  sorry

/-- (2) すべての正の整数 n に対して，Sₙ₊₁/Sₙ < 1/4：正 3·2ⁿ 角形での Sₙ と正 3·2ⁿ⁺¹ 角形での
Sₙ₊₁ を，それぞれ任意の配置でとる。 -/
theorem part2 {n : ℕ} (hn : 0 < n) {O P₁ P₂ P₃ O' Q₁ Q₂ Q₃ : Plane}
    (h : Setting n O P₁ P₂ P₃) (h' : Setting (n + 1) O' Q₁ Q₂ Q₃) :
    area Q₁ Q₂ Q₃ / area P₁ P₂ P₃ < 1 / 4 := by
  sorry

end NyushiMath.Kobe.Y2026.LateScience.Problem01
