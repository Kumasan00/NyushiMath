module

public import Mathlib
import NyushiMath.Lib.Vector

/-!
# 平面の法線ベクトル

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 空間の平面の法線ベクトルは定数倍を除いてただ1つ：一直線上にない3点 A, B, C を通る平面に
  垂直なベクトルは，AB→, AC→ の両方に垂直な 0 でないベクトル n の実数倍（平面の方向は2次元なので，
  その直交補空間は1次元）。

垂直であることの言い換え（v ⊥ 平面 ABC ⇔ v ⊥ AB→ かつ v ⊥ AC→）は `NyushiMath/Lib/Vector.lean` の
`mem_orthogonal_direction_affineSpan_iff` にある。
-/

@[expose] public section

namespace NyushiMath

open Module RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 平面の法線ベクトルは定数倍を除いてただ1つ：空間（3 次元の内積空間）の一直線上にない3点
A, B, C について，n が AB→, AC→ の両方に垂直な 0 でないベクトル（平面 ABC の法線ベクトル）なら，
ベクトル v が平面 ABC に垂直であることは，v が n の実数倍であることと同値（平面 ABC の方向は
2次元なので，それに垂直なベクトル全体は1次元で，n で張られる）。 -/
theorem mem_orthogonal_direction_affineSpan_iff_exists_smul (hE : finrank ℝ E = 3)
    {A B C n v : E} (hABC : AffineIndependent ℝ ![A, B, C]) (hn : n ≠ 0)
    (h₁ : ⟪B -ᵥ A, n⟫ = 0) (h₂ : ⟪C -ᵥ A, n⟫ = 0) :
    v ∈ (affineSpan ℝ {A, B, C}).directionᗮ ↔ ∃ s : ℝ, v = s • n := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  -- 平面 ABC の方向は2次元
  have hK : finrank ℝ (affineSpan ℝ {A, B, C}).direction = 2 := by
    rw [direction_affineSpan]
    have h1 := collinear_iff_finrank_le_one.not.mp
      (affineIndependent_iff_not_collinear_set.mp hABC)
    have h2 := finrank_vectorSpan_insert_le_set ℝ ({B, C} : Set E) A
    have h3 := collinear_iff_finrank_le_one.mp (collinear_pair ℝ B C)
    omega
  -- その直交補空間は1次元で，0 でない n を含むから，n で張られる
  have hKo := (affineSpan ℝ {A, B, C}).direction.finrank_add_finrank_orthogonal
  have heq : (affineSpan ℝ {A, B, C}).directionᗮ = ℝ ∙ n :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2
      (mem_orthogonal_direction_affineSpan_iff.2 ⟨h₁, h₂⟩))
      (by rw [finrank_span_singleton hn]; omega)).symm
  rw [heq, Submodule.mem_span_singleton]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩

end NyushiMath
