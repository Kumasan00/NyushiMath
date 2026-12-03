module

public import Mathlib

/-!
# 凸多面体

受験数学で証明なしに使われるが Mathlib にない，凸多面体についての事実。
いずれも証明は未完（`sorry`）。

- 正二十面体の一意性：正二十面体（20 個の合同な正三角形の面を持ち，各頂点に 5 つの面が集まる
  へこみのない多面体）はどれも互いに相似である。
- 凸多面体の表面上を，面の内部から面の内部へ頂点を通らずに移動するとき，横切る辺の本数の最小値は，
  辺を共有する面どうしを結んだグラフにおける距離に等しい。

多面体は座標空間の部分集合（立体）として扱い，面・辺・頂点は凸集合の言葉
（2 次元・1 次元の露出面，端点）で表す。
-/

@[expose] public section

namespace NyushiMath

open Module

/-- 正二十面体の一意性：有限個の点の凸包で内部が空でない立体のうち，2 次元の露出面（面）が 20 個で，
どの面も一辺の長さが共通の正三角形であり，各端点（頂点）を含む面が 5 個であるものは，
どの 2 つも相似（距離を一定の倍率で変える全単射なアフィン変換で移り合う）である。 -/
theorem regularIcosahedron_similar {I J : Set (EuclideanSpace ℝ (Fin 3))}
    (hI₁ : ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), I = convexHull ℝ ↑S)
    (hI₂ : (interior I).Nonempty)
    (hI₃ : {F | IsExposed ℝ I F ∧ finrank ℝ (affineSpan ℝ F).direction = 2}.ncard = 20)
    (hI₄ : ∃ s : ℝ, ∀ F ∈ {F | IsExposed ℝ I F ∧ finrank ℝ (affineSpan ℝ F).direction = 2},
      ∃ a b c, F = convexHull ℝ {a, b, c} ∧ dist a b = s ∧ dist b c = s ∧ dist c a = s)
    (hI₅ : ∀ v ∈ Set.extremePoints ℝ I,
      {F ∈ {F | IsExposed ℝ I F ∧ finrank ℝ (affineSpan ℝ F).direction = 2} | v ∈ F}.ncard = 5)
    (hJ₁ : ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), J = convexHull ℝ ↑S)
    (hJ₂ : (interior J).Nonempty)
    (hJ₃ : {F | IsExposed ℝ J F ∧ finrank ℝ (affineSpan ℝ F).direction = 2}.ncard = 20)
    (hJ₄ : ∃ s : ℝ, ∀ F ∈ {F | IsExposed ℝ J F ∧ finrank ℝ (affineSpan ℝ F).direction = 2},
      ∃ a b c, F = convexHull ℝ {a, b, c} ∧ dist a b = s ∧ dist b c = s ∧ dist c a = s)
    (hJ₅ : ∀ v ∈ Set.extremePoints ℝ J,
      {F ∈ {F | IsExposed ℝ J F ∧ finrank ℝ (affineSpan ℝ F).direction = 2} | v ∈ F}.ncard = 5) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), ∃ r > (0 : ℝ),
      (∀ x y, dist (h x) (h y) = r * dist x y) ∧ h '' I = J := by
  sorry

/-- 凸多面体の表面上の最短経路と面の隣接：有限個の点の凸包で内部が空でない立体 I の 2 つの面
（2 次元の露出面）A, B について，I の表面上を A の内部（相対内部）の点から B の内部の点へ，
I の頂点（端点）を通らずに移動するとき，通る I の辺（1 次元の露出面）の本数の最小値は，
I の面を頂点とし，共通部分が辺である 2 面を結んだグラフにおける A と B の距離に等しい。 -/
theorem sInf_ncard_edges_eq_dist {I : Set (EuclideanSpace ℝ (Fin 3))}
    (hI₁ : ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), I = convexHull ℝ ↑S)
    (hI₂ : (interior I).Nonempty) {A B : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsExposed ℝ I A ∧ finrank ℝ (affineSpan ℝ A).direction = 2)
    (hB : IsExposed ℝ I B ∧ finrank ℝ (affineSpan ℝ B).direction = 2) :
    sInf {k | ∃ a ∈ intrinsicInterior ℝ A, ∃ b ∈ intrinsicInterior ℝ B, ∃ γ : Path a b,
      (∀ t, γ t ∈ frontier I \ Set.extremePoints ℝ I) ∧
        {e | (IsExposed ℝ I e ∧ finrank ℝ (affineSpan ℝ e).direction = 1) ∧ ∃ t, γ t ∈ e}.ncard =
          k} =
      (SimpleGraph.fromRel fun F G :
          {F : Set (EuclideanSpace ℝ (Fin 3)) //
            IsExposed ℝ I F ∧ finrank ℝ (affineSpan ℝ F).direction = 2} ↦
        finrank ℝ (affineSpan ℝ (F.1 ∩ G.1)).direction = 1).dist ⟨A, hA⟩ ⟨B, hB⟩ := by
  sorry

end NyushiMath
