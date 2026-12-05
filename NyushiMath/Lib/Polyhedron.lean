module

public import Mathlib

/-!
# 凸多面体

受験数学で証明なしに使われるが Mathlib にない，凸多面体についての事実。
証明は未完（`sorry`）。

- 正二十面体の一意性：正二十面体（20 個の合同な正三角形の面を持ち，各頂点に 5 つの面が集まる
  へこみのない多面体）はどれも互いに相似である。

多面体は座標空間の部分集合（立体）として扱い，面・頂点は凸集合の言葉
（2 次元の露出面，端点）で表す。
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

end NyushiMath
