module

public import Mathlib

/-!
# 名古屋大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Humanities/Problem01/README.md)

Q 上の点（接点）はその x 座標で表す。∠ は Mathlib の（向きのない）角 `EuclideanGeometry.angle`
で，値は 0 以上 π 以下。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Humanities.Problem01

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 Q: y = x² + p。 -/
def parabola (p x : ℝ) : ℝ := x ^ 2 + p

/-- Q の x = t における接線。 -/
noncomputable def tangent (p t : ℝ) : Set Plane :=
  {X | X 1 = deriv (parabola p) t * (X 0 - t) + parabola p t}

/-- 条件：点 A(a, a²) から Q に引いた2本の接線の接点が B(b, b² + p), C(c, c² + p)（b < c）。 -/
def Cond (p a b c : ℝ) : Prop :=
  {t | !₂[a, a ^ 2] ∈ tangent p t} = {b, c} ∧ b < c

/-- θ = ∠CAB。 -/
noncomputable def θ (p a b c : ℝ) : ℝ := ∠ !₂[c, c ^ 2 + p] !₂[a, a ^ 2] !₂[b, b ^ 2 + p]

/-- (1) b = a - √p，c = a + √p。 -/
theorem part1 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c) : b = a - √p ∧ c = a + √p := by
  sorry

/-- (2) θ = π/2 のとき，p = a² + 1/4。 -/
theorem part2 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c = π / 2) : p = a ^ 2 + 1 / 4 := by
  sorry

/-- (3) θ ≠ π/2 のとき，tan θ = 4√p / (4p - 4a² - 1)。 -/
theorem part3 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c ≠ π / 2) : tan (θ p a b c) = 4 * √p / (4 * p - 4 * a ^ 2 - 1) := by
  sorry

/-- (4) すべての実数 a に対して θ ≥ π/3 となる正の実数 p の範囲は 0 < p ≤ 3/4。 -/
theorem part4 (p : ℝ) :
    (0 < p ∧ ∀ a b c, Cond p a b c → π / 3 ≤ θ p a b c) ↔ p ∈ Set.Ioc 0 (3 / 4) := by
  sorry

end NyushiMath.Nagoya.Y2026.Humanities.Problem01
