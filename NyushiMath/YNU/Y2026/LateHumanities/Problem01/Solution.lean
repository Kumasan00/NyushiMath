module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem01

open Set

/-- f の条件：f は微分可能で，すべての実数 x に対して f(x) = -6x + (6x³ - 1)/3 ∫_{-1}^{1} f'(t) dt
をみたす。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x, f x = -6 * x + (6 * x ^ 3 - 1) / 3 * ∫ t in (-1)..1, deriv f t

/-- (2) における実数解を小さい順に α，β，γ とする：方程式 f(x) = 0 の -1 < x < 1 の範囲の
実数解全体が {α, β, γ} で，α < β < γ。 -/
def IsRoots (f : ℝ → ℝ) (α β γ : ℝ) : Prop :=
  α < β ∧ β < γ ∧ {x | x ∈ Ioo (-1) 1 ∧ f x = 0} = {α, β, γ}

/-- (1) 条件をみたす f は f(x) = 8x³ - 6x - 4/3 である。 -/
theorem part1 (f : ℝ → ℝ) : IsF f ↔ f = fun x ↦ 8 * x ^ 3 - 6 * x - 4 / 3 := by
  sorry

/-- (2) 方程式 f(x) = 0 は -1 < x < 1 の範囲に異なる3つの実数解をもつ。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) : {x | x ∈ Ioo (-1) 1 ∧ f x = 0}.encard = 3 := by
  sorry

/-- (2) の3つの実数解は，小さい順に α < β < γ と並べられる。 -/
theorem exists_isRoots {f : ℝ → ℝ} (hf : IsF f) : ∃ α β γ, IsRoots f α β γ := by
  sorry

/-- (3) α + β + γ = 0 である。 -/
theorem part3 {f : ℝ → ℝ} {α β γ : ℝ} (hf : IsF f) (h : IsRoots f α β γ) :
    α + β + γ = 0 := by
  sorry

/-- (4) |β| < |α| < |γ| である。 -/
theorem part4 {f : ℝ → ℝ} {α β γ : ℝ} (hf : IsF f) (h : IsRoots f α β γ) :
    |β| < |α| ∧ |α| < |γ| := by
  sorry

end NyushiMath.YNU.Y2026.LateHumanities.Problem01
