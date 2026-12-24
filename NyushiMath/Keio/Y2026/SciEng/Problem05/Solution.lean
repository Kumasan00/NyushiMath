module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem05

open Complex MeasureTheory Set

/-! ### (1) -/

/-- (1) の f(θ) = cos θ + i sin θ。 -/
noncomputable def f (θ : ℝ) : ℂ := Real.cos θ + I * Real.sin θ

/-- (1) (ナ) θ₁ = 3a は f(θ₁) = {f(a)}³ を満たし，(ニ) θ₂ = 2a は
(f(θ₂) + f(-θ₂))/2 = cos²a - sin²a を満たす。 -/
theorem part1 (a : ℝ) :
    f (3 * a) = f a ^ 3 ∧
      (f (2 * a) + f (-(2 * a))) / 2 = (Real.cos a ^ 2 - Real.sin a ^ 2 : ℝ) := by
  sorry

/-! ### (2) -/

/-- (2) (ヌ) θ の関数 cos⁴θ を有理数 b，c，d を用いて b + c cos 2θ + d cos 4θ の形で表すと，
cos⁴θ = 3/8 + (1/2) cos 2θ + (1/8) cos 4θ となる（表し方はこれだけ）。 -/
theorem part2 (b c d : ℚ) :
    (∀ θ : ℝ, Real.cos θ ^ 4 = b + c * Real.cos (2 * θ) + d * Real.cos (4 * θ)) ↔
      b = 3 / 8 ∧ c = 1 / 2 ∧ d = 1 / 8 := by
  sorry

/-! ### (3) -/

/-- (3) の曲線 C：不等式 0 ≤ y ≤ x の表す領域において方程式 (x² + y²)³ = (x² - y²)² が定める曲線。 -/
def C : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.2 ∧ p.2 ≤ p.1) ∧ (p.1 ^ 2 + p.2 ^ 2) ^ 3 = (p.1 ^ 2 - p.2 ^ 2) ^ 2}

/-- 原点を極，x 軸の正の部分を始線とする極座標が (r, θ) である点。 -/
noncomputable def polar (r θ : ℝ) : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)

/-- 曲線 C と x 軸の和集合。 -/
def boundary : Set (ℝ × ℝ) := C ∪ {p | p.2 = 0}

/-- (3) 曲線 C と x 軸で囲まれた部分：C 上にも x 軸上にもない点のうち，C と x 軸の和集合の補集合で
属する連結成分が有界なもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

/-- (3) C の極方程式は (ネ) r = cos 2θ で，θ の動く範囲は (ノ) 0 ≤ θ ≤ π/4。曲線 C と x 軸で
囲まれた部分の面積は (ハ) π/16。 -/
theorem part3 :
    C = {p | ∃ r θ : ℝ, p = polar r θ ∧ r = Real.cos (2 * θ) ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 4} ∧
      (volume region).toReal = Real.pi / 16 := by
  sorry

end NyushiMath.Keio.Y2026.SciEng.Problem05
