module

public import Mathlib

/-!
# 三角関数の合成

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 三角関数の合成：(a, b) ≠ (0, 0) のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²) となる α で
  a sin θ + b cos θ = √(a² + b²) sin(θ + α)。
  Mathlib には加法定理 `Real.sin_add` はあるが，合成の形はない。
-/

@[expose] public section

namespace NyushiMath

open Real

/-- 三角関数の合成：a ≠ 0 または b ≠ 0 のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²)，
-π < α ≤ π となる α があり，すべての θ で a sin θ + b cos θ = √(a² + b²) sin(θ + α)。 -/
theorem exists_sin_add (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ α, -π < α ∧ α ≤ π ∧ cos α = a / √(a ^ 2 + b ^ 2) ∧ sin α = b / √(a ^ 2 + b ^ 2) ∧
      ∀ θ, a * sin θ + b * cos θ = √(a ^ 2 + b ^ 2) * sin (θ + α) := by
  -- α は複素数 a + bi の偏角。
  set z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := by
    intro h
    rcases hab with ha | hb
    · exact ha (congrArg Complex.re h)
    · exact hb (congrArg Complex.im h)
  have hnorm : ‖z‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [z]
    ring
  have hr : √(a ^ 2 + b ^ 2) ≠ 0 := hnorm ▸ norm_ne_zero_iff.mpr hz
  have hc : cos (Complex.arg z) = a / √(a ^ 2 + b ^ 2) := by
    rw [Complex.cos_arg hz, hnorm]
  have hs : sin (Complex.arg z) = b / √(a ^ 2 + b ^ 2) := by
    rw [Complex.sin_arg, hnorm]
  refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, hc, hs, fun θ ↦ ?_⟩
  rw [sin_add, hc, hs]
  field_simp

end NyushiMath
