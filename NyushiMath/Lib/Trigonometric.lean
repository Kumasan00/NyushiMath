module

public import Mathlib

/-!
# 三角関数の合成と極形式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 極形式：x² + y² = t² ならば (x, y) = (t cos θ, t sin θ) と書ける。
- 三角関数の合成：(a, b) ≠ (0, 0) のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²) となる α で
  a sin θ + b cos θ = √(a² + b²) sin(θ + α)。
  Mathlib には加法定理 `Real.sin_add` はあるが，合成の形はない。
- 2π/3 の三角関数の値：cos(2π/3) = -1/2，sin(2π/3) = √3/2。
  Mathlib には π/3 の値 `Real.cos_pi_div_three`・`Real.sin_pi_div_three` はあるが，2π/3 の値はない。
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

/-- 極形式：x² + y² = t² ならば，ある θ で (x, y) = (t cos θ, t sin θ) と書ける。 -/
theorem exists_polar {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) :
    ∃ θ : ℝ, x = t * cos θ ∧ y = t * sin θ := by
  set w : ℂ := ⟨x, y⟩
  have hw : ‖w‖ = |t| := by
    have h1 : ‖w‖ ^ 2 = |t| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk, sq_abs, ← h]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  have hc := Complex.norm_mul_cos_arg w
  have hs := Complex.norm_mul_sin_arg w
  rw [hw] at hc hs
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hc hs
    exact ⟨Complex.arg w, hc.symm, hs.symm⟩
  · rw [abs_of_neg ht] at hc hs
    refine ⟨Complex.arg w + π, ?_, ?_⟩
    · rw [cos_add_pi]
      simpa [w] using hc.symm
    · rw [sin_add_pi]
      simpa [w] using hs.symm

/-- 2π/3 の余弦：cos(2π/3) = -1/2（2π/3 = π - π/3 より cos(2π/3) = -cos(π/3)）。 -/
theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

/-- 2π/3 の正弦：sin(2π/3) = √3/2（2π/3 = π - π/3 より sin(2π/3) = sin(π/3)）。 -/
theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

end NyushiMath
