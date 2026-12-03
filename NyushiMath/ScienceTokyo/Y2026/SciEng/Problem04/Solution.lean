module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem04

open Complex ComplexConjugate Real

/-- 実数 θ に対して e(θ) = cos θ + i sin θ。 -/
noncomputable def e (θ : ℝ) : ℂ := Real.cos θ + I * Real.sin θ

/-- 直線 ℓ_n：点 e((n - 1)π/3) と点 e(nπ/3) を通る直線。 -/
noncomputable abbrev ℓ (n : ℕ) : AffineSubspace ℝ ℂ :=
  line[ℝ, e ((n - 1) / 3 * π), e (n / 3 * π)]

/-- R_n(z)：直線 ℓ_n に関して点 z と対称な位置にある点。 -/
noncomputable def R (n : ℕ) (z : ℂ) : ℂ := EuclideanGeometry.reflection (ℓ n) z

/-- (1) R_n(z) = e(θ₁) z̄ + √3 e(θ₂) がすべての z で成り立つのは，
θ₁ = (2n - 4)π/3 + 2k₁π，θ₂ = (2n - 1)π/6 + 2k₂π（k₁, k₂ は整数）のとき。 -/
theorem part1 (n : ℕ) (_hn : 0 < n) (θ₁ θ₂ : ℝ) :
    (∀ z, R n z = e θ₁ * conj z + √3 * e θ₂) ↔
      ∃ k₁ k₂ : ℤ, θ₁ = (2 * n - 4) / 3 * π + 2 * k₁ * π ∧
        θ₂ = (2 * n - 1) / 6 * π + 2 * k₂ * π := by
  sorry

/-- (2) z₁ = a + bi，z_{n+1} = R_n(z_n) で定まる列の一般項は，n が奇数のとき
z_n = {a + (b - (√3/2)(n - 1))i} e((n - 1)π/3)，n が偶数のとき
z_n = {a - 3/2 + ((√3/2)(n - 1) - b)i} e((n + 2)π/3)。 -/
theorem part2 (a b : ℝ) (z : ℕ → ℂ) (h₁ : z 1 = a + b * I)
    (hrec : ∀ n ≥ 1, z (n + 1) = R n (z n)) :
    ∀ n ≥ 1,
      (Odd n → z n = (a + (b - √3 / 2 * (n - 1)) * I) * e ((n - 1) / 3 * π)) ∧
      (Even n → z n = (a - 3 / 2 + (√3 / 2 * (n - 1) - b) * I) * e ((n + 2) / 3 * π)) := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem04
