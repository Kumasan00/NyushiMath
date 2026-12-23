module

public import Mathlib
import NyushiMath.Lib.RegularPolygon

/-!
# 京都府立医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2026/Medicine/Problem02/README.md)

正 n 角形の頂点を `V : Fin n → Plane` で表す。線分は平面の点集合で，異なる 2 つの線分の選び方は
A の 2 元部分集合で表し，どの選び方も同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem02

open EuclideanGeometry Filter Topology

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- V₀V₁…V_{n-1} が正 n 角形：へこみのない n 角形（各辺を通る直線に関して，残りの頂点がすべて
同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod n で考え，
Vᵢ の両隣の頂点は Vᵢ₋₁，Vᵢ₊₁。 -/
def IsRegularPolygon {n : ℕ} [NeZero n] (V : Fin n → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
    (∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) ∧
    ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))

/-- n ≧ 3 のとき，正 n 角形が存在する：円に内接する正 n 角形の存在で，中心 0，半径 1 とする。 -/
theorem exists_isRegularPolygon {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ V : Fin n → Plane, IsRegularPolygon V := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨V, -, -, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon (E := Plane) n hn
    0 (EuclideanSpace.single 0 1) one_pos (by simp)
  exact ⟨V, hconv, fun i j ↦ by rw [hside, hside], hangle⟩

/-- 正 n 角形 K：頂点の凸包（内部と周からなる）。 -/
def K {n : ℕ} (V : Fin n → Plane) : Set Plane := convexHull ℝ (Set.range V)

open scoped Classical in
/-- A：正 n 角形の辺と対角線からなる線分全体の集合。辺は隣り合う 2 頂点を，対角線は隣り合わない
2 頂点を結ぶ線分なので，合わせて，異なる 2 頂点を結ぶ線分全体になる。 -/
noncomputable def A {n : ℕ} (V : Fin n → Plane) : Finset (Set Plane) :=
  Finset.univ.offDiag.image fun e : Fin n × Fin n ↦ segment ℝ (V e.1) (V e.2)

/-- A から異なる 2 つの線分を選ぶ選び方：A の 2 元部分集合（どれも同様に確からしい）。 -/
noncomputable def choices {n : ℕ} (V : Fin n → Plane) : Finset (Finset (Set Plane)) :=
  (A V).powersetCard 2

/-- 断片の個数 k：選んだ線分の集合 s について，K（周を含む）から s の線分上の点をすべて除いた残りの
連結成分（線分を横切らずに行ける範囲）の個数。2 つの線分がともに辺のときは，K の周の一部が
除かれるだけで残りはつながっているので，問題文のただし書きの k = 1 はこの定義に含まれる。 -/
noncomputable def pieces {n : ℕ} (V : Fin n → Plane) (s : Finset (Set Plane)) : ℕ :=
  Nat.card (ConnectedComponents ↥(K V \ ⋃ ℓ ∈ s, ℓ))

/-- 断片の個数が k となる確率 p_k：同様に確からしい選び方のうち，断片の個数が k であるものの割合。 -/
noncomputable def p {n : ℕ} (V : Fin n → Plane) (k : ℕ) : ℝ :=
  ((choices V).filter fun s ↦ pieces V s = k).card / (choices V).card

/-- 断片の個数の期待値 E_n：同様に確からしい選び方すべてにわたる断片の個数の平均。 -/
noncomputable def expectation {n : ℕ} (V : Fin n → Plane) : ℝ :=
  (∑ s ∈ choices V, (pieces V s : ℝ)) / (choices V).card

/-- (1) p₁ = 4/((n + 1)(n - 2))。 -/
theorem part1 {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane} (hV : IsRegularPolygon V) :
    p V 1 = 4 / ((n + 1) * (n - 2)) := by
  sorry

/-- (2) p₄ = (n - 3)/(3(n + 1))。 -/
theorem part2 {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane} (hV : IsRegularPolygon V) :
    p V 4 = (n - 3) / (3 * (n + 1)) := by
  sorry

/-- (3) n → ∞ のとき E_n → 10/3：3 以上の各整数 n に対して正 n 角形 V n をとるとき，その期待値
E_n は 10/3 に収束する。 -/
theorem part3 {V : (n : ℕ) → Fin n → Plane}
    (hV : ∀ (n : ℕ) [NeZero n], 3 ≤ n → IsRegularPolygon (V n)) :
    Tendsto (fun n ↦ expectation (V n)) atTop (𝓝 (10 / 3)) := by
  sorry

end NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem02
