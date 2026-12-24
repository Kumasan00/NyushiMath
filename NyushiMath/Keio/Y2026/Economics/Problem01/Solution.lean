module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate

/-!
# 慶應義塾大学 2026年度入試 経済学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem01

open EuclideanGeometry Real

/-! ### (1) -/

/-- α，β の条件：α² + β² = 19，α⁴ + β⁴ = 343，0 < α < β。 -/
def Cond (α β : ℝ) : Prop := α ^ 2 + β ^ 2 = 19 ∧ α ^ 4 + β ^ 4 = 343 ∧ 0 < α ∧ α < β

/-- 条件を満たす α，β が存在する：α = (5 - √13)/2，β = (5 + √13)/2。 -/
theorem exists_cond : ∃ α β, Cond α β := by
  have h : √13 ^ 2 = 13 := sq_sqrt (by norm_num)
  have h₀ : 0 < √13 := sqrt_pos.2 (by norm_num)
  have h₅ : √13 < 5 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨(5 - √13) / 2, (5 + √13) / 2, ?_, ?_, by linarith, by linarith⟩
  · linear_combination h / 2
  · linear_combination (√13 ^ 2 + 163) / 8 * h

/-- (1) (1) αβ = 3，(2) α + β = 5，(3)(4) α³ + β³ = 80，(5)～(7) 定積分は 5√13。 -/
theorem part1 {α β : ℝ} (h : Cond α β) :
    α * β = 3 ∧ α + β = 5 ∧ α ^ 3 + β ^ 3 = 80 ∧
      ∫ x in (-α)..β, (4 / 19 * x ^ 3 + 3 / 10 * x ^ 2 - 8 / 5) = 5 * √13 := by
  sorry

/-! ### (2) -/

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(-√3, 0)，B(√3, 0)，C(1, 3)，D(-2, 3)，E(-2, 0)。 -/
noncomputable def A : Plane := !₂[-√3, 0]
@[inherit_doc A] noncomputable def B : Plane := !₂[√3, 0]
@[inherit_doc A] noncomputable def C : Plane := !₂[1, 3]
@[inherit_doc A] noncomputable def D : Plane := !₂[-2, 3]
@[inherit_doc A] noncomputable def E : Plane := !₂[-2, 0]

/-- 円の条件：2点 A，B を通り，直線 CD に接する（直線 CD との共有点がただ1つ）。 -/
def IsCircle (S : Sphere Plane) : Prop :=
  A ∈ S ∧ B ∈ S ∧ ((line[ℝ, C, D] : Set Plane) ∩ S).encard = 1

/-- 条件を満たす円が存在する：中心 (0, 1)，半径 2 の円。 -/
theorem exists_isCircle : ∃ S, IsCircle S := by
  have h : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hCD : C ≠ D := NyushiMath.vec_eq_iff_fin_two.not.2 (by norm_num)
  refine ⟨⟨!₂[0, 1], 2⟩, ?_, ?_, ?_⟩
  · rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    norm_num [A, h]
  · rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    norm_num [B, h]
  · rw [NyushiMath.encard_inter_affineSpan_pair_eq_one_iff _ hCD]
    norm_num [C, D]

/-- 点 P の条件を満たす点全体：△CDE の3辺 CD，DE，EC のいずれかの上にあり，∠APB = 60° を満たす。 -/
def points : Set Plane :=
  {P | P ∈ segment ℝ C D ∪ segment ℝ D E ∪ segment ℝ E C ∧ ∠ A P B = π / 3}

/-- (2) (8)～(10) 2点 A，B を通り，直線 CD に接する円の方程式は x² + (y - 1)² = 4
（(8) = 0，(9) = 1，(10) = 4）。 -/
theorem part2_1 {S : Sphere Plane} (hS : IsCircle S) :
    (S : Set Plane) = {X | X 0 ^ 2 + (X 1 - 1) ^ 2 = 4} := by
  sorry

/-- (2) (11) 点 P は全部で 4 個あり，(12)～(17) そのうち x 座標が最大であるものは
((-1 + √7)/2, (3 + √7)/2) だけである。 -/
theorem part2_2 :
    points.encard = 4 ∧
      {P ∈ points | ∀ Q ∈ points, Q 0 ≤ P 0} = {!₂[(-1 + √7) / 2, (3 + √7) / 2]} := by
  sorry

end NyushiMath.Keio.Y2026.Economics.Problem01
