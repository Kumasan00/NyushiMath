module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem06

open Real

/-- 曲線 C：(x² + y² + 2y)² - (x² + y²) = 0。 -/
def C : Set (ℝ × ℝ) := {p | (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2) ^ 2 - (p.1 ^ 2 + p.2 ^ 2) = 0}

/-- (1) の対象：点 (r cos θ, r sin θ) が C 上の点であるような正の実数 r の個数。 -/
noncomputable def N (θ : ℝ) : ℕ∞ := {r : ℝ | 0 < r ∧ (r * cos θ, r * sin θ) ∈ C}.encard

/-- (1) -π/2 < θ < π/2 のとき，r の個数は，θ < -π/6 なら 2，-π/6 ≤ θ < π/6 なら 1，
π/6 ≤ θ なら 0。 -/
theorem part1 (θ : ℝ) (hθ₁ : -(π / 2) < θ) (hθ₂ : θ < π / 2) :
    N θ = if θ < -(π / 6) then 2 else if θ < π / 6 then 1 else 0 := by
  sorry

/-- 点 P は C 上の点のうち x 座標が最大になる点。 -/
def IsP (P : ℝ × ℝ) : Prop := P ∈ C ∧ ∀ Q ∈ C, Q.1 ≤ P.1

/-- C 上の点のうち x 座標が最大になる点が存在する。 -/
theorem exists_isP : ∃ P, IsP P := by
  sorry

/-- (2) P の y 座標は -(15 + √33)/16。 -/
theorem part2 {P : ℝ × ℝ} (hP : IsP P) : P.2 = -(15 + √33) / 16 := by
  sorry

/-- y に関する方程式 y⁴ + 4y³ + (3 + 2a)y² + 4ay + a² - a = 0 の実数解全体。 -/
def solutions (a : ℝ) : Set ℝ :=
  {y | y ^ 4 + 4 * y ^ 3 + (3 + 2 * a) * y ^ 2 + 4 * a * y + a ^ 2 - a = 0}

/-- (3) a = (207 + 33√33)/128 は正の実数で，方程式はちょうど 1 つの実数解を持つ。 -/
theorem part3 :
    0 < (207 + 33 * √33) / 128 ∧ (solutions ((207 + 33 * √33) / 128)).encard = 1 := by
  sorry

end NyushiMath.Chiba.Y2026.LateScience.Problem06
