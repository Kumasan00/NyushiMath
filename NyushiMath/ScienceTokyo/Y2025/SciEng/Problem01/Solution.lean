module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem01

/-- 関数 f(x) = x log(1 + x)（問題では x ≥ 0 に対して定める）。 -/
noncomputable def f (x : ℝ) : ℝ := x * Real.log (1 + x)

/-- y = g(x) (x ≥ 0) は y = φ(x) (x ≥ 0) の逆関数：g は x ≥ 0 を y ≥ 0 に写し，
x ≥ 0 の範囲で φ と互いに逆。 -/
def IsInverse (g φ : ℝ → ℝ) : Prop :=
  Set.MapsTo g (Set.Ici 0) (Set.Ici 0) ∧ Set.InvOn g φ (Set.Ici 0) (Set.Ici 0)

/-- 関数 P(x) = ∫₀ˣ √(1 + f(t)) dt（問題では x ≥ 0 に対して定める）。 -/
noncomputable def P (x : ℝ) : ℝ := ∫ t in 0..x, √(1 + f t)

/-- 関数 R(x) = ∫₀^{P(x)} 1/Q'(v) dv（Q は P の逆関数で定義域は x ≥ 0。Q'(0) は右微分係数。
問題では x ≥ 0 に対して定める）。 -/
noncomputable def R (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in 0..P x, 1 / derivWithin Q (Set.Ici 0) v

/-- (1) ∫ x log(1 + x) dx = (x² - 1)/2 · log(1 + x) - (x² - 2x)/4 + C（C は積分定数）。 -/
theorem part1 (F : ℝ → ℝ) :
    (∀ x, -1 < x → HasDerivAt F (x * Real.log (1 + x)) x) ↔
      ∃ C, ∀ x, -1 < x →
        F x = (x ^ 2 - 1) / 2 * Real.log (1 + x) - (x ^ 2 - 2 * x) / 4 + C := by
  sorry

/-- (2) g(a) = 1，g(b) = 2 のとき I = ∫ₐᵇ g(x) dx = (5/2) log 3 - log 2 + 1/4。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsInverse g f) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hga : g a = 1) (hgb : g b = 2) :
    ∫ x in a..b, g x = 5 / 2 * Real.log 3 - Real.log 2 + 1 / 4 := by
  sorry

/-- (3) R(x) = (x² - 1)/2 · log(1 + x) - x²/4 + (3/2)x。 -/
theorem part3 (Q : ℝ → ℝ) (hQ : IsInverse Q P) (x : ℝ) (hx : 0 ≤ x) :
    R Q x = (x ^ 2 - 1) / 2 * Real.log (1 + x) - x ^ 2 / 4 + 3 / 2 * x := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem01
