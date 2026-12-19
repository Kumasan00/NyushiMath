module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem04

open Complex

/-- 円 C：複素数平面の原点 O を中心とする半径 1 の円。 -/
def C : Set ℂ := {z | ‖z‖ = 1}

/-- (2) の式 |1/w + 1/w² + 1/w³|（w は C 上を動く）。 -/
noncomputable def f (w : ℂ) : ℝ := ‖1 / w + 1 / w ^ 2 + 1 / w ^ 3‖

/-- (2) の対象：w が C 上を動くとき |1/w + 1/w² + 1/w³| の最大値を与える w 全体。 -/
def fMaximizers : Set ℂ := {w | w ∈ C ∧ IsGreatest (f '' C) (f w)}

/-- (2) の対象：w が C 上を動くとき |1/w + 1/w² + 1/w³| の最小値を与える w 全体。 -/
def fMinimizers : Set ℂ := {w | w ∈ C ∧ IsLeast (f '' C) (f w)}

/-- (3) の式 |1 + 1/z⁵ + 1/z¹⁰|（z は C 上を動く）。 -/
noncomputable def g (z : ℂ) : ℝ := ‖1 + 1 / z ^ 5 + 1 / z ^ 10‖

/-- (3) の対象：z が C 上を動くとき |1 + 1/z⁵ + 1/z¹⁰| を最小にする z 全体。 -/
def gMinimizers : Set ℂ := {z | z ∈ C ∧ IsLeast (g '' C) (g z)}

/-- C 上の点 z は，実数 θ を用いて z = cos θ + i sin θ と表される。 -/
theorem exists_eq_cos_add_I_mul_sin {z : ℂ} (h : z ∈ C) :
    ∃ θ : ℝ, z = Real.cos θ + I * Real.sin θ := by
  sorry

/-- (1) C 上の点 z₁，z₂，z₃ を z_n = cos θ_n + i sin θ_n とおくと，
|1/z₁ + 1/z₂ + 1/z₃|² = 3 + 2{cos(θ₁ - θ₂) + cos(θ₂ - θ₃) + cos(θ₃ - θ₁)}。 -/
theorem part1 (z₁ z₂ z₃ : ℂ) (h₁ : z₁ ∈ C) (h₂ : z₂ ∈ C) (h₃ : z₃ ∈ C) (θ₁ θ₂ θ₃ : ℝ)
    (hz₁ : z₁ = Real.cos θ₁ + I * Real.sin θ₁) (hz₂ : z₂ = Real.cos θ₂ + I * Real.sin θ₂)
    (hz₃ : z₃ = Real.cos θ₃ + I * Real.sin θ₃) :
    ‖1 / z₁ + 1 / z₂ + 1 / z₃‖ ^ 2 =
      3 + 2 * (Real.cos (θ₁ - θ₂) + Real.cos (θ₂ - θ₃) + Real.cos (θ₃ - θ₁)) := by
  sorry

/-- (2) w が C 上を動くとき，|1/w + 1/w² + 1/w³| の最大値は 3 で，それを与える w は 1。
最小値は 0 で，それを与える w は (-1 ± √3 i)/2。 -/
theorem part2 :
    IsGreatest (f '' C) 3 ∧ fMaximizers = {1} ∧
      IsLeast (f '' C) 0 ∧ fMinimizers = {(-1 + √3 * I) / 2, (-1 - √3 * I) / 2} := by
  sorry

/-- z が C 上を動くとき，|1 + 1/z⁵ + 1/z¹⁰| は最小値をもつ。 -/
theorem exists_isLeast_g : ∃ m, IsLeast (g '' C) m := by
  sorry

/-- (3) z が C 上を動くとき，|1 + 1/z⁵ + 1/z¹⁰| を最小にする z の個数は 10。 -/
theorem part3 : gMinimizers.encard = 10 := by
  sorry

end NyushiMath.Tsukuba.Y2026.General.Problem04
