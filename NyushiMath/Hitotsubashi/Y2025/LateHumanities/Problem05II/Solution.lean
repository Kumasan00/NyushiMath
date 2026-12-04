module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第5問 [II]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem05II/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05II

open Real

/-- (1) の数列：0 以上の整数 n に対し a_n = ∫_0^1 t^(4n) / (t² + 1) dt。 -/
noncomputable def a (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ (4 * n) / (t ^ 2 + 1)

/-- 被積分関数 t^(4n) / (t² + 1) は [0, 1] で積分可能。 -/
theorem intervalIntegrable_integrand (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (4 * n) / (t ^ 2 + 1)) MeasureTheory.volume 0 1 :=
  ((continuous_pow _).div (by fun_prop) fun t ↦ by positivity).intervalIntegrable 0 1

/-- t^(4n+4) / (t² + 1) - t^(4n) / (t² + 1) = t^(4n) (t⁴ - 1) / (t² + 1) = t^(4n+2) - t^(4n)。 -/
theorem integrand_succ_sub (n : ℕ) (t : ℝ) :
    t ^ (4 * (n + 1)) / (t ^ 2 + 1) - t ^ (4 * n) / (t ^ 2 + 1) =
      t ^ (4 * n + 2) - t ^ (4 * n) := by
  have : t ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- (1) a_{n+1} - a_n = -2 / ((4n + 1)(4n + 3)) である。 -/
theorem part1 (n : ℕ) : a (n + 1) - a n = -2 / ((4 * (n : ℝ) + 1) * (4 * n + 3)) := by
  rw [a, a, ← intervalIntegral.integral_sub (intervalIntegrable_integrand _)
    (intervalIntegrable_integrand _)]
  rw [intervalIntegral.integral_congr (g := fun t ↦ t ^ (4 * n + 2) - t ^ (4 * n))
    (fun t _ ↦ integrand_succ_sub n t)]
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow _)
    (intervalIntegral.intervalIntegrable_pow _), integral_pow, integral_pow]
  push_cast
  field_simp
  ring

/-- a_0 = ∫_0^1 1 / (t² + 1) dt = π/4。 -/
theorem a_zero : a 0 = π / 4 := by
  simp only [a, mul_zero, pow_zero]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ 1 / (1 + t ^ 2))
    (fun t _ ↦ by simp only; rw [add_comm]), integral_one_div_one_add_sq]
  simp

/-- (1) を n について足し合わせると a_n = π/4 - Σ_{k=1}^n 2 / ((4k - 3)(4k - 1))。 -/
theorem a_eq (n : ℕ) :
    a n = π / 4 - ∑ k ∈ Finset.Icc 1 n, 2 / ((4 * (k : ℝ) - 3) * (4 * k - 1)) := by
  induction n with
  | zero => simp [a_zero]
  | succ n ih =>
    have h := part1 n
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have : -2 / ((4 * (n : ℝ) + 1) * (4 * n + 3)) =
        -(2 / ((4 * ((n : ℝ) + 1) - 3) * (4 * ((n : ℝ) + 1) - 1))) := by
      rw [neg_div]; ring_nf
    linarith

/-- π - Σ_{k=1}^n 8 / ((4k - 3)(4k - 1)) = 4 a_n。 -/
theorem pi_sub_sum_eq (n : ℕ) :
    π - ∑ k ∈ Finset.Icc 1 n, 8 / ((4 * (k : ℝ) - 3) * (4 * k - 1)) = 4 * a n := by
  rw [a_eq, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- 0 < t < 1 で被積分関数は正なので a_n > 0。 -/
theorem a_pos (n : ℕ) : 0 < a n :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_integrand n)
    (fun t ht ↦ by have := ht.1; positivity) one_pos

/-- t^(4n) / (t² + 1) ≤ t^(4n) より a_n ≤ ∫_0^1 t^(4n) dt = 1 / (4n + 1)。 -/
theorem a_le (n : ℕ) : a n ≤ 1 / (4 * n + 1) := by
  have h : ∫ t in (0 : ℝ)..1, t ^ (4 * n) = 1 / (4 * n + 1) := by
    rw [integral_pow]; push_cast; simp
  rw [← h, a]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_integrand n)
    (intervalIntegral.intervalIntegrable_pow _) fun t ht ↦ ?_
  have : 0 ≤ t ^ (4 * n) := pow_nonneg ht.1 _
  exact div_le_self this (by nlinarith)

/-- (2) 正の整数 n について 0 < π - Σ_{k=1}^n 8 / ((4k - 3)(4k - 1)) < 1/n が成り立つ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    0 < π - ∑ k ∈ Finset.Icc 1 n, 8 / ((4 * (k : ℝ) - 3) * (4 * k - 1)) ∧
      π - ∑ k ∈ Finset.Icc 1 n, 8 / ((4 * (k : ℝ) - 3) * (4 * k - 1)) < 1 / (n : ℝ) := by
  have hpos := a_pos n
  have hle := a_le n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pi_sub_sum_eq]
  refine ⟨by linarith, ?_⟩
  calc 4 * a n ≤ 4 * (1 / (4 * n + 1)) := by linarith
    _ < 1 / n := by
      rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) hn']
      linarith

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05II
