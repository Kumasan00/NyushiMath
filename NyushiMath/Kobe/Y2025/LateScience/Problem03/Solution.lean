module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem03

open EuclideanGeometry MeasureTheory Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 三角形 ABC の条件：AB = AC = 1，∠CAB = 2θ。 -/
def IsTriangle (θ : ℝ) (A B C : Plane) : Prop :=
  dist A B = 1 ∧ dist A C = 1 ∧ ∠ C A B = 2 * θ

/-- 円 ω は三角形 ABC の内接円：3辺 AB，BC，CA のそれぞれに，その辺上の点で接する（辺を含む
直線との共有点がただ1つで，それが辺上にある）。 -/
def IsIncircle (A B C : Plane) (ω : Sphere Plane) : Prop :=
  (∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Plane) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Plane) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Plane) ∩ ω = {Q})

/-- 三角形 ABC の面積 S₁。 -/
noncomputable def S₁ (A B C : Plane) : ℝ := (volume (convexHull ℝ {A, B, C})).toReal

/-- 円 ω の面積 S₂（ω で囲まれた円板の面積）。 -/
noncomputable def S₂ (ω : Sphere Plane) : ℝ :=
  (volume (Metric.closedBall ω.center ω.radius)).toReal

/-- 0 < θ < π/2 の各 θ に対して，AB = AC = 1，∠CAB = 2θ である三角形 ABC が存在する。 -/
theorem exists_isTriangle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    ∃ A B C : Plane, IsTriangle θ A B C := by
  sorry

/-- 0 < θ < π/2 のとき，AB = AC = 1，∠CAB = 2θ である三角形 ABC には内接円が存在する。 -/
theorem exists_isIncircle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) : ∃ ω, IsIncircle A B C ω := by
  sorry

/-- (1) S₁ = sin θ cos θ，S₂ = π(sin θ cos θ/(1 + sin θ))²。 -/
theorem part1 {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane} (h : IsTriangle θ A B C) :
    S₁ A B C = sin θ * cos θ ∧
      ∀ ω, IsIncircle A B C ω → S₂ ω = π * (sin θ * cos θ / (1 + sin θ)) ^ 2 := by
  sorry

/-- (2) の対象：0 < θ < π/2 の範囲で θ を動かしたときの S₂/S₁ の値全体。 -/
def ratios : Set ℝ :=
  {x | ∃ θ ∈ Set.Ioo 0 (π / 2), ∃ A B C ω,
    IsTriangle θ A B C ∧ IsIncircle A B C ω ∧ x = S₂ ω / S₁ A B C}

/-- (2) の対象：S₂/S₁ が最大となる θ 全体（0 < θ < π/2 で，その θ に対する三角形 ABC と内接円 ω
での S₂/S₁ の値が (2) の値全体の最大値になる θ）。 -/
def maximizers : Set ℝ :=
  {θ | θ ∈ Set.Ioo 0 (π / 2) ∧ ∃ A B C ω,
    IsTriangle θ A B C ∧ IsIncircle A B C ω ∧ IsGreatest ratios (S₂ ω / S₁ A B C)}

/-- (2) S₂/S₁ の最大値は √3π/9 で，最大となる θ はただ1つで θ = π/6。 -/
theorem part2 : IsGreatest ratios (√3 * π / 9) ∧ maximizers = {π / 6} := by
  sorry

end NyushiMath.Kobe.Y2025.LateScience.Problem03
