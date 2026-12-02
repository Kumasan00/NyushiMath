module

public import Mathlib
public import NyushiMath.Tokyo.Y2026.Common.CubicTangents.Solution

/-!
# 東京大学 2026年度入試 文科 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Humanities/Problem04/README.md)

(2)(3) は理科 第4問 (1)(2) と共通。設定と証明は `NyushiMath.Tokyo.Y2026.Common.CubicTangents` にある。
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Humanities.Problem04

open NyushiMath.Tokyo.Y2026.Common.CubicTangents Real

/-- (1) -π/2 < θ < π/6 のとき tan(θ + π/3) = (tan θ + √3)/(1 - √3 tan θ)。 -/
theorem part1 (θ : ℝ) (h₀ : -(π / 2) < θ) (h₁ : θ < π / 6) :
    tan (θ + π / 3) = (tan θ + √3) / (1 - √3 * tan θ) := by
  -- θ と θ + π/3 はともに (-π/2, π/2) にあるので cos は正
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨h₀, by linarith [pi_pos]⟩
  have hc' : 0 < cos (θ + π / 3) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  rw [cos_add, cos_pi_div_three, sin_pi_div_three] at hc'
  have hd : 1 - √3 * (sin θ / cos θ) = 2 * (cos θ * (1 / 2) - sin θ * (√3 / 2)) / cos θ := by
    field_simp
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_add, cos_add, cos_pi_div_three,
    sin_pi_div_three, hd]
  field_simp

/-- (2) 条件 (∗) を満たす P, Q が存在する k の範囲は k > √3/3。 -/
theorem part2 (k : ℝ) : (∃ p q, Cond k p q) ↔ k ∈ Set.Ioi (√3 / 3) :=
  Common.CubicTangents.part1 k

/-- (3) S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。 -/
theorem part3 (k : ℝ) (hk : √3 / 3 < k) :
    (∃ M m, IsGreatest (areaValues k) M ∧ IsLeast (areaValues k) m ∧ M = 4 * m) ↔
      k = 5 * √3 / 12 :=
  Common.CubicTangents.part2 k hk

end NyushiMath.Tokyo.Y2026.Humanities.Problem04
