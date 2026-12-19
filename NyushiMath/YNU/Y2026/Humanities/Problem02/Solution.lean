module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Humanities.Problem02

open MeasureTheory Real

/-- 直線 ℓ: y = √3x + k。 -/
def ℓ (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = √3 * p.1 + k}

/-- 円 (x - 1)² + y² = 1（C₁ はこの円の一部）。 -/
def circle₁ : Set (ℝ × ℝ) := {p | (p.1 - 1) ^ 2 + p.2 ^ 2 = 1}

/-- 曲線 C₁：円 (x - 1)² + y² = 1 のうち y ≥ 0 をみたす部分。 -/
def C₁ : Set (ℝ × ℝ) := {p | p ∈ circle₁ ∧ 0 ≤ p.2}

/-- 曲線 C₂: y = x² の式。 -/
def g (x : ℝ) : ℝ := x ^ 2

/-- 曲線 C₂: y = x²。 -/
def C₂ : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- C₂ の x = t における接線：点 (t, g(t)) を通り，傾きが微分係数 g'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv g t * (X.1 - t) + g t}

/-- (1) の条件：ℓ が y > 0 の範囲で C₁ に接し，接点が A：A は C₁ 上の y > 0 の点で，ℓ と
（C₁ を含む）円 (x - 1)² + y² = 1 の共有点は A だけ。 -/
def IsTangentC₁ (k : ℝ) (A : ℝ × ℝ) : Prop := A ∈ C₁ ∧ 0 < A.2 ∧ ℓ k ∩ circle₁ = {A}

/-- (2) の条件：ℓ が C₂ に接し，接点が B：ℓ は C₂ の x = t における接線で，B = (t, g(t))。 -/
def IsTangentC₂ (k : ℝ) (B : ℝ × ℝ) : Prop := ∃ t, ℓ k = tangent t ∧ B = (t, g t)

/-- 原点 O。 -/
def O : ℝ × ℝ := (0, 0)

/-- 点 A(1 - √3/2, 1/2)（(1) の答えを代入）。 -/
noncomputable def A : ℝ × ℝ := (1 - √3 / 2, 1 / 2)

/-- 点 B(√3/2, 3/4)（(2) の答えを代入）。 -/
noncomputable def B : ℝ × ℝ := (√3 / 2, 3 / 4)

/-- O と A を結ぶ C₁ 上の部分：x 座標が O と A の x 座標の間にある C₁ の点全体。 -/
noncomputable def arcOA : Set (ℝ × ℝ) := {p | p ∈ C₁ ∧ p.1 ∈ Set.Icc O.1 A.1}

/-- B と O を結ぶ C₂ 上の部分：x 座標が O と B の x 座標の間にある C₂ の点全体。 -/
noncomputable def arcBO : Set (ℝ × ℝ) := {p | p ∈ C₂ ∧ p.1 ∈ Set.Icc O.1 B.1}

/-- 図形の境界：O と A を結ぶ C₁ 上の部分，線分 AB，B と O を結ぶ C₂ 上の部分の和集合。 -/
noncomputable def boundary : Set (ℝ × ℝ) := arcOA ∪ segment ℝ A B ∪ arcBO

/-- (3) の図形：O と A を結ぶ C₁ 上の部分，線分 AB，B と O を結ぶ C₂ 上の部分で囲まれた図形。
境界上にない点のうち，境界を横切らずに行ける範囲（境界の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
noncomputable def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

/-- (1) ℓ が y > 0 の範囲で C₁ に接するのは k = 2 - √3 のときで，接点は A(1 - √3/2, 1/2)。 -/
theorem part1 :
    {q : ℝ × (ℝ × ℝ) | IsTangentC₁ q.1 q.2} = {(2 - √3, (1 - √3 / 2, 1 / 2))} := by
  sorry

/-- (2) ℓ が C₂ に接するのは k = -3/4 のときで，接点は B(√3/2, 3/4)。 -/
theorem part2 :
    {q : ℝ × (ℝ × ℝ) | IsTangentC₂ q.1 q.2} = {(-3 / 4, (√3 / 2, 3 / 4))} := by
  sorry

/-- (3) 囲まれた図形の面積は π/12 + (3√3 - 5)/8。 -/
theorem part3 : (volume region).toReal = π / 12 + (3 * √3 - 5) / 8 := by
  sorry

end NyushiMath.YNU.Y2026.Humanities.Problem02
