module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/MedDent/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.MedDent.Problem03

open MeasureTheory Real Set

/-! ### (1)(2) 2円の共通部分の面積 -/

/-- 連立不等式 (∗)：x² + (y - c)² ≤ r² かつ x² + (y + c)² ≤ r² が表す領域。 -/
def region (r c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + (p.2 - c) ^ 2 ≤ r ^ 2 ∧ p.1 ^ 2 + (p.2 + c) ^ 2 ≤ r ^ 2}

/-- (1) 0 ≤ c < r のとき，cos θ = c/r (0 < θ ≤ π/2) とすると S = 2r²(θ - sin θ cos θ)。 -/
theorem part1 (r c θ : ℝ) (hr : 0 < r) (hc₀ : 0 ≤ c) (hc₁ : c < r)
    (hθ : θ ∈ Ioc 0 (π / 2)) (hcos : cos θ = c / r) :
    (volume (region r c)).toReal = 2 * r ^ 2 * (θ - sin θ * cos θ) := by
  sorry

/-- (2) -r < c ≤ 0 のとき，cos θ = c/r (π/2 ≤ θ < π) とすると
S = 2r²(π - θ + sin θ cos θ)。 -/
theorem part2 (r c θ : ℝ) (hr : 0 < r) (hc₀ : -r < c) (hc₁ : c ≤ 0)
    (hθ : θ ∈ Ico (π / 2) π) (hcos : cos θ = c / r) :
    (volume (region r c)).toReal = 2 * r ^ 2 * (π - θ + sin θ * cos θ) := by
  sorry

/-! ### (3)(4) 共通部分が通過する部分の体積 -/

/-- 平面 x = 0 上の放物線 C: z = ay²。 -/
def C (a : ℝ) : Set (ℝ × ℝ × ℝ) := {q | q.1 = 0 ∧ q.2.2 = a * q.2.1 ^ 2}

/-- 平面 z = t 上の領域 D₁: x² + (y - f(t))² ≤ r²。 -/
def D₁ (r : ℝ) (f : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 = t ∧ q.1 ^ 2 + (q.2.1 - f t) ^ 2 ≤ r ^ 2}

/-- 平面 z = t 上の領域 D₂: x² + (y - g(t))² ≤ r²。 -/
def D₂ (r : ℝ) (g : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 = t ∧ q.1 ^ 2 + (q.2.1 - g t) ^ 2 ≤ r ^ 2}

/-- f の条件：t ≥ 0 と，s ≥ 0 であるような C 上の点 (0, s, t) に対し，D₁ における y 座標の
最小値は -s である。 -/
def IsF (a r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → (0, s, t) ∈ C a →
    IsLeast ((fun q : ℝ × ℝ × ℝ ↦ q.2.1) '' D₁ r f t) (-s)

/-- g の条件：t ≥ 0 と，s ≥ 0 であるような C 上の点 (0, s, t) に対し，D₂ における y 座標の
最大値は s である。 -/
def IsG (a r : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → (0, s, t) ∈ C a →
    IsGreatest ((fun q : ℝ × ℝ × ℝ ↦ q.2.1) '' D₂ r g t) s

/-- t ≥ 0 の範囲で t を動かしたときに D₁ と D₂ の共通部分が通過する部分。 -/
def swept (r : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  ⋃ t ∈ Ici (0 : ℝ), D₁ r f t ∩ D₂ r g t

/-- 通過する部分の体積 V。 -/
noncomputable def V (r : ℝ) (f g : ℝ → ℝ) : ℝ := (volume (swept r f g)).toReal

/-- (3) V = (16/3)ar⁴。 -/
theorem part3 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (f g : ℝ → ℝ)
    (hf : IsF a r f) (hg : IsG a r g) :
    V r f g = 16 / 3 * a * r ^ 4 := by
  sorry

/-- (4) の対象：a + r = 1 を満たす正の a, r を動かしたときの V の値全体。 -/
def values4 : Set ℝ :=
  {v | ∃ a r f g, 0 < a ∧ 0 < r ∧ a + r = 1 ∧ IsF a r f ∧ IsG a r g ∧ V r f g = v}

/-- (4) の対象：(a, r) で V が最大となる。 -/
def IsMaximizer (a r : ℝ) : Prop :=
  ∃ f g, IsF a r f ∧ IsG a r g ∧ IsGreatest values4 (V r f g)

/-- (4) a + r = 1 のとき，V を最大とするのは a = 1/5，r = 4/5 である。 -/
theorem part4 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hsum : a + r = 1) :
    IsMaximizer a r ↔ a = 1 / 5 ∧ r = 4 / 5 := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem03
