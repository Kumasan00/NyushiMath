module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 薬学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Pharmacy/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Pharmacy.Problem03

/-- 関数 f(x) = x/3 + √(x²/9 + 8)（定義域は x ≧ 0）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / 3 * x + √(1 / 9 * x ^ 2 + 8)

/-- g(x) の定義域：f の値域 {f(x) | x ≧ 0}。 -/
noncomputable def domain : Set ℝ := f '' Set.Ici 0

/-- y = g(x) は y = f(x) (x ≧ 0) の逆関数：g は f の値域を x ≧ 0 に写し，f と互いに逆。 -/
def IsInverse (g : ℝ → ℝ) : Prop :=
  Set.MapsTo g domain (Set.Ici 0) ∧ Set.InvOn g f (Set.Ici 0) domain

/-- y = f(x) (x ≧ 0) の逆関数 g が存在する。 -/
theorem exists_isInverse : ∃ g, IsInverse g := by
  sorry

/-- (1) (ナ) g(x) = 3(x² - 8)/(2x)，(ニ) g(x) の定義域は x ≧ 2√2。 -/
theorem part1 {g : ℝ → ℝ} (hg : IsInverse g) :
    (∀ x ∈ domain, g x = 3 * (x ^ 2 - 8) / (2 * x)) ∧ domain = Set.Ici (2 * √2) := by
  sorry

/-- (2) (ヌ) ∫_{2√2}^4 g(x) dx = 6 - 6 log 2。 -/
theorem part2 {g : ℝ → ℝ} (hg : IsInverse g) :
    ∫ x in (2 * √2)..4, g x = 6 - 6 * Real.log 2 := by
  sorry

/-- (3) (ネ) ∫_0^3 f(x) dx = 6 + 6 log 2。 -/
theorem part3 : ∫ x in 0..3, f x = 6 + 6 * Real.log 2 := by
  sorry

end NyushiMath.Keio.Y2025.Pharmacy.Problem03
