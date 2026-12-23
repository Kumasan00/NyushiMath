module

public import Mathlib

/-!
# 京都府立医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem01

open MeasureTheory Real

/-- 曲線 C₁: y = e^(ax)。 -/
def C₁ (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = exp (a * p.1)}

/-- 曲線 C₂: y = √x（x ≧ 0）。 -/
def C₂ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 = √p.1}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 直線 ℓ は曲線 y = g(x) の x = t における接線：g は x = t で微分可能で，ℓ は点 (t, g(t)) を通り，
傾きが微分係数 g'(t) の直線。 -/
def IsTangentAt (ℓ : Set (ℝ × ℝ)) (g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ m, HasDerivAt g m t ∧ ℓ = {X | X.2 = m * (X.1 - t) + g t}

/-- 設定：a は正の実数，P は C₁ と C₂ の共有点で，C₁ と C₂ は P において共通の接線 ℓ をもつ
（C₁ の接線は y 軸に平行でないので，ℓ は傾きをもつ接線だけを考えればよい）。 -/
def Setting (a : ℝ) (P : ℝ × ℝ) (ℓ : Set (ℝ × ℝ)) : Prop :=
  0 < a ∧ P ∈ C₁ a ∩ C₂ ∧ IsTangentAt ℓ (fun x ↦ exp (a * x)) P.1 ∧ IsTangentAt ℓ (fun x ↦ √x) P.1

/-- 曲線 C と直線 ℓ と y 軸で囲まれた部分：C，ℓ，y 軸のどの上にもない点のうち，これらを横切らずに
行ける範囲（C，ℓ，y 軸の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (C ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ ℓ ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ ℓ ∪ yAxis)ᶜ p)}

/-- C₁ と ℓ と y 軸で囲まれた部分の面積 S₁。 -/
noncomputable def S₁ (a : ℝ) (ℓ : Set (ℝ × ℝ)) : ℝ := (volume (region (C₁ a) ℓ)).toReal

/-- C₂ と ℓ と y 軸で囲まれた部分の面積 S₂。 -/
noncomputable def S₂ (ℓ : Set (ℝ × ℝ)) : ℝ := (volume (region C₂ ℓ)).toReal

/-- (1) a = 1/(2e)，P の座標は (e, √e)。 -/
theorem part1 (a : ℝ) (P : ℝ × ℝ) :
    (∃ ℓ, Setting a P ℓ) ↔ a = 1 / (2 * exp 1) ∧ P = (exp 1, √(exp 1)) := by
  sorry

/-- (2) S₁ = (5/4)e√e - 2e，S₂ = (1/12)e√e。 -/
theorem part2 {a : ℝ} {P : ℝ × ℝ} {ℓ : Set (ℝ × ℝ)} (h : Setting a P ℓ) :
    S₁ a ℓ = 5 / 4 * exp 1 * √(exp 1) - 2 * exp 1 ∧ S₂ ℓ = 1 / 12 * exp 1 * √(exp 1) := by
  sorry

/-- (3) S₁ < S₂。 -/
theorem part3 {a : ℝ} {P : ℝ × ℝ} {ℓ : Set (ℝ × ℝ)} (h : Setting a P ℓ) : S₁ a ℓ < S₂ ℓ := by
  sorry

end NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem01
