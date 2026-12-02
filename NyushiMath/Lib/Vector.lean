module

public import Mathlib

/-!
# 空間ベクトル

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 共面条件：OX = a OL + b OM + c ON，a + b + c = 1 ならば X は平面 LMN 上にある。
-/

@[expose] public section

namespace NyushiMath

/-- 共面条件：OX = a OL + b OM + c ON，a + b + c = 1 ならば，点 X は平面 LMN 上にある。 -/
theorem mem_affineSpan_of_vsub_eq {O L M N X : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (habc : a + b + c = 1) (hX : X -ᵥ O = a • (L -ᵥ O) + b • (M -ᵥ O) + c • (N -ᵥ O)) :
    X ∈ affineSpan ℝ {L, M, N} := by
  have ha : a = 1 - b - c := by linarith
  subst ha
  have hX' : X = (b • (M -ᵥ L) + c • (N -ᵥ L)) +ᵥ L := by
    simp only [vsub_eq_sub, vadd_eq_add] at hX ⊢
    linear_combination (norm := module) hX
  rw [hX']
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan]
  exact add_mem (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))

end NyushiMath
