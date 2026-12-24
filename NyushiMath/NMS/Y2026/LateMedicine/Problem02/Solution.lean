module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem02

open Complex

/-- 円 C₁：複素数平面の原点 O を中心とする半径 √2 の円。 -/
def C₁ : Set ℂ := {z | ‖z‖ = √2}

/-- 点 P(z) に対して定まる点 Q(w)：w = ((-1 + 3i)z + 2i)/(2z + 2)。 -/
noncomputable def w (z : ℂ) : ℂ := ((-1 + 3 * I) * z + 2 * I) / (2 * z + 2)

/-- 図形 C₂：点 P(z) が C₁ 上を動くとき，点 Q(w) が動く図形。 -/
noncomputable def C₂ : Set ℂ := w '' C₁

/-- 複素数 v は実数である。 -/
def IsReal (v : ℂ) : Prop := ∃ x : ℝ, v = x

/-- 複素数 v は純虚数である（0 でない実数 y を用いて v = yi と表される。0 は純虚数でない）。 -/
def IsPurelyImaginary (v : ℂ) : Prop := ∃ y : ℝ, y ≠ 0 ∧ v = y * I

/-- 問2 の対象：w² が実数となる C₁ 上の点 P(z) 全体。 -/
def realPoints : Set ℂ := {z | z ∈ C₁ ∧ IsReal (w z ^ 2)}

/-- 問3 の対象：w² が純虚数となる C₁ 上の点 P(z) 全体。 -/
def imaginaryPoints : Set ℂ := {z | z ∈ C₁ ∧ IsPurelyImaginary (w z ^ 2)}

/-- C₁ 上の点 z では，w の分母 2z + 2 は 0 でない（z = -1 は C₁ 上にない）。 -/
theorem denom_ne_zero {z : ℂ} (hz : z ∈ C₁) : 2 * z + 2 ≠ 0 := by
  intro h
  have hz1 : z = -1 := by linear_combination h / 2
  have h1 : ‖z‖ = √2 := hz
  rw [hz1, norm_neg, norm_one, eq_comm, Real.sqrt_eq_one] at h1
  norm_num at h1

/-- 問1 C₂ は点 -1 + 2i を中心とする半径 1 の円であり，虚軸に点 2i で接する。 -/
theorem part1 : C₂ = {v | ‖v - (-1 + 2 * I)‖ = 1} ∧ {v : ℂ | v.re = 0} ∩ C₂ = {2 * I} := by
  sorry

/-- 問2 w² が実数となる C₁ 上の点 P(z) は，z = -1 - i のみである。 -/
theorem part2 : realPoints = {-1 - I} := by
  sorry

/-- 問3 w² が純虚数となる C₁ 上の点 P(z) は，z = -1 + i，(-7 + i)/5 の2つである。 -/
theorem part3 : imaginaryPoints = {-1 + I, (-7 + I) / 5} := by
  sorry

end NyushiMath.NMS.Y2026.LateMedicine.Problem02
