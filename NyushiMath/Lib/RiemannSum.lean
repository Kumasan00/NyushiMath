module

public import Mathlib

/-!
# 区分求積法

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 区分求積法：f が [0, 1] で連続なら lim_{n→∞} (1/n) Σ_{k=1}^n f(k/n) = ∫_0^1 f(x) dx。
  Σ_{k=0}^{n-1} の形，および各小区間 [k/n, (k + 1)/n] の任意の点での値を使う一般の形も置く。
  Mathlib の積分はリーマン和の極限として定義されておらず，この形の定理はない。
-/

@[expose] public section

namespace NyushiMath

open Filter Topology Finset

/-- 区分求積法（一般の形）：f が [0, 1] で連続で，t(n, k) ∈ [k/n, (k + 1)/n]（0 ≤ k < n）なら
lim_{n→∞} (1/n) Σ_{k=0}^{n-1} f(t(n, k)) = ∫_0^1 f(x) dx。 -/
theorem tendsto_riemannSum {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) {t : ℕ → ℕ → ℝ}
    (ht : ∀ n k : ℕ, k < n → t n k ∈ Set.Icc ((k : ℝ) / n) ((k + 1) / n)) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ range n, f (t n k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  -- f は [0, 1] で一様連続。
  have hu := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (lt_trans (by positivity) hN) hNn
  have hnδ : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  -- 小区間 [k/n, (k + 1)/n] に分けて，∫_0^1 f = Σ ∫_{k/n}^{(k+1)/n} f。
  set a : ℕ → ℝ := fun k ↦ k / n with ha
  have ha1 (k : ℕ) : a (k + 1) = (k + 1) / n := by simp [a]
  have hlen (k : ℕ) : a (k + 1) - a k = 1 / n := by
    rw [ha1]
    simp only [a]
    ring
  have hsub (k : ℕ) (hk : k < n) : Set.uIcc (a k) (a (k + 1)) ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le (by linarith [hlen k, one_div_pos.mpr hn0])]
    apply Set.Icc_subset_Icc
    · simp only [a]
      positivity
    · rw [ha1, div_le_one hn0]
      exact_mod_cast hk
  have hint (k : ℕ) (hk : k < n) : IntervalIntegrable f MeasureTheory.volume (a k) (a (k + 1)) :=
    (hf.mono (hsub k hk)).intervalIntegrable
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [show a 0 = 0 by simp [a], show a n = 1 by simp [a, hn0.ne']] at hsplit
  rw [dist_eq_norm, ← hsplit, mul_sum, ← sum_sub_distrib]
  -- 各小区間で |f(t(n, k))/n - ∫ f| ≤ (ε/2)(1/n)。
  have hterm : ∀ k ∈ range n,
      ‖1 / (n : ℝ) * f (t n k) - ∫ x in a k..a (k + 1), f x‖ ≤ ε / 2 * (1 / n) := by
    intro k hk
    have hk' := mem_range.mp hk
    have hle : a k ≤ a (k + 1) := by linarith [hlen k, one_div_pos.mpr hn0]
    have hIcc : Set.Icc (a k) (a (k + 1)) ⊆ Set.Icc 0 1 := Set.uIcc_of_le hle ▸ hsub k hk'
    have htk : t n k ∈ Set.Icc (a k) (a (k + 1)) := by
      rw [ha1]
      exact ht n k hk'
    have hconst : ∫ _ in a k..a (k + 1), f (t n k) = 1 / (n : ℝ) * f (t n k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk'),
      ← abs_of_pos (one_div_pos.mpr hn0), ← hlen]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le hle] at hx
    have hx' : x ∈ Set.Icc 0 1 := hIcc (Set.Ioc_subset_Icc_self hx)
    have ht' : t n k ∈ Set.Icc 0 1 := hIcc htk
    have hd : dist (t n k) x < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, htk.1, htk.2, hlen k]
    exact (h _ ht' _ hx' hd).le
  calc ‖∑ k ∈ range n, (1 / (n : ℝ) * f (t n k) - ∫ x in a k..a (k + 1), f x)‖
      ≤ ∑ k ∈ range n, ε / 2 * (1 / (n : ℝ)) := norm_sum_le_of_le _ hterm
    _ = ε / 2 := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
    _ < ε := half_lt_self hε

/-- 区分求積法：f が [0, 1] で連続なら lim_{n→∞} (1/n) Σ_{k=0}^{n-1} f(k/n) = ∫_0^1 f(x) dx。
一般の形で t(n, k) = k/n の場合。 -/
theorem tendsto_sum_range_div {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ range n, f (k / n)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) :=
  tendsto_riemannSum hf fun n k _ ↦
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)⟩

/-- 区分求積法：f が [0, 1] で連続なら lim_{n→∞} (1/n) Σ_{k=1}^n f(k/n) = ∫_0^1 f(x) dx。
添字をずらして，一般の形で t(n, k) = (k + 1)/n の場合。 -/
theorem tendsto_sum_Icc_div {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Icc 1 n, f (k / n)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  -- Σ_{k=1}^n f(k/n) = Σ_{k=0}^{n-1} f((k + 1)/n)。
  have hshift (n : ℕ) : ∑ k ∈ Icc 1 n, f (k / n) = ∑ k ∈ range n, f ((k + 1) / n) := by
    rw [range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc, show 1 = 0 + 1 from rfl,
      ← sum_Ico_add' (fun k : ℕ ↦ f (k / n)) 0 n 1]
    simp only [Nat.cast_add, Nat.cast_one]
  simp_rw [hshift]
  exact tendsto_riemannSum hf fun n k _ ↦
    ⟨div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n), le_rfl⟩

end NyushiMath
