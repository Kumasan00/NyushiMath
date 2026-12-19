module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem04

open Complex Real

/-- f の条件：0 でない z を極形式 z = r(cos θ + i sin θ)（r > 0，0 ≤ θ < 2π）で表すとき，
f(z) = √r (cos(θ/2) + i sin(θ/2))。 -/
def IsF (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ r θ : ℝ, 0 < r → 0 ≤ θ → θ < 2 * π →
    z = r * (Real.cos θ + Real.sin θ * I) →
      f z = √r * (Real.cos (θ / 2) + Real.sin (θ / 2) * I)

/-- 条件 (a) かつ (b) をみたす w 全体：0 < |w| ≤ 1 で，w の偏角 α が 3π/4 ≤ α ≤ 5π/4 の範囲にある
（w = |w|(cos α + i sin α) をみたす α で 3π/4 ≤ α ≤ 5π/4 のものがある）。 -/
def W : Set ℂ :=
  {w | (0 < ‖w‖ ∧ ‖w‖ ≤ 1) ∧
    ∃ α ∈ Set.Icc (3 * π / 4) (5 * π / 4), w = ‖w‖ * (Real.cos α + Real.sin α * I)}

/-- 条件をみたす f が存在する（0 でない複素数の極形式 (*) がただ1通りに定まる）。 -/
theorem exists_isF : ∃ f, IsF f := by
  sorry

/-- (1) (*) で表される z について，f(z)/z の虚部は -(1/√r) sin(θ/2)。 -/
theorem part1 {f : ℂ → ℂ} (hf : IsF f) (z : ℂ) (r θ : ℝ) (hr : 0 < r) (hθ₀ : 0 ≤ θ)
    (hθ : θ < 2 * π) (hz : z = r * (Real.cos θ + Real.sin θ * I)) :
    (f z / z).im = -(1 / √r) * Real.sin (θ / 2) := by
  sorry

/-- (2) f(7 + 6√2 i) = 3 + √2 i，f(7 - 6√2 i) = -3 + √2 i。 -/
theorem part2 {f : ℂ → ℂ} (hf : IsF f) :
    f (7 + 6 * √2 * I) = 3 + √2 * I ∧ f (7 - 6 * √2 * I) = -3 + √2 * I := by
  sorry

/-- (3) w² の動く範囲は，単位円の周と内部のうち実部が 0 以上の部分から原点を除いたもの。 -/
theorem part3 : (fun w ↦ w ^ 2) '' W = {z | z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ 0 ≤ z.re} := by
  sorry

/-- (4) f(w²) の動く範囲は，0 < r ≤ 1 で偏角が 0 ≤ θ ≤ π/4（0 ≤ Im z ≤ Re z）または
3π/4 ≤ θ < π（0 < Im z ≤ -Re z）となる2つの扇形（原点と負の実軸上の辺を除き，それ以外の境界を
含む）。 -/
theorem part4 {f : ℂ → ℂ} (hf : IsF f) :
    (fun w ↦ f (w ^ 2)) '' W =
      {z | z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ((0 ≤ z.im ∧ z.im ≤ z.re) ∨ (0 < z.im ∧ z.im ≤ -z.re))} := by
  sorry

end NyushiMath.YNU.Y2026.Science.Problem04
