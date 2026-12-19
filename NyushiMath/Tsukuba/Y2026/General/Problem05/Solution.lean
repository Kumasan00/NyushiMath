module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem05

open MeasureTheory Set Real

/-- 連立不等式 t ≤ x ≤ e，0 ≤ xy ≤ log x によって定まる領域。 -/
def regionA (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc t (exp 1) ∧ p.1 * p.2 ∈ Icc 0 (log p.1)}

/-- 連立不等式 x ≥ t/2，log t ≤ ty ≤ 1，log x ≤ xy ≤ 1 によって定まる領域。 -/
def regionB (t : ℝ) : Set (ℝ × ℝ) :=
  {p | t / 2 ≤ p.1 ∧ t * p.2 ∈ Icc (log t) 1 ∧ p.1 * p.2 ∈ Icc (log p.1) 1}

/-- 領域 regionA t の面積 A(t)。 -/
noncomputable def A (t : ℝ) : ℝ := (volume (regionA t)).toReal

/-- 領域 regionB t の面積 B(t)。 -/
noncomputable def B (t : ℝ) : ℝ := (volume (regionB t)).toReal

/-- (1) 1 < t < e のとき，A(t) = (1 - (log t)²)/2。 -/
theorem part1 {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < exp 1) : A t = (1 - log t ^ 2) / 2 := by
  sorry

/-- 1 < t < e のとき，B(t) の領域の面積は有限。 -/
theorem volume_regionB_ne_top {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < exp 1) :
    volume (regionB t) ≠ ⊤ := by
  sorry

/-- (2) t が 1 < t < e の範囲を動くとき，B(t)/A(t) のとりうる値の範囲は 1/2 < B(t)/A(t) < 2。 -/
theorem part2 (s : ℝ) :
    (∃ t, 1 < t ∧ t < exp 1 ∧ B t / A t = s) ↔ s ∈ Ioo (1 / 2) 2 := by
  sorry

end NyushiMath.Tsukuba.Y2026.General.Problem05
