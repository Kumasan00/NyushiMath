module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 後期 情報理工学域 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateInfoEng/Problem04/README.md)

数列は `ℕ → ℝ` で表し，n = 0 の項は使わない（極限は n → ∞ でとるので n = 0 の値によらない）。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateInfoEng.Problem04

open Filter Topology

/-- p(n) = -n + (-1)ⁿ。 -/
def p (n : ℕ) : ℤ := -(n : ℤ) + (-1) ^ n

/-- aₙ = n (3/2)^p(n)。 -/
noncomputable def a (n : ℕ) : ℝ := n * (3 / 2 : ℝ) ^ p n

/-- bₙ = aₙ₊₁ / aₙ。 -/
noncomputable def b (n : ℕ) : ℝ := a (n + 1) / a n

/-- (1) の関数 f(x) = x² r^(-x)（x ≥ 0 で定義）。 -/
noncomputable def f (r x : ℝ) : ℝ := x ^ 2 * r ^ (-x)

/-- (4) Tₙ = Σ_{k=1}^{n} k t^(k-1)。 -/
noncomputable def T (t : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * t ^ (k - 1)

/-- (5) Aₙ = Σ_{k=1}^{n} aₖ。 -/
noncomputable def A (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, a k

/-- f の導関数は f'(x) = x(2 - x log r) r^(-x)。 -/
theorem hasDerivAt_f {r : ℝ} (hr : 1 < r) (x : ℝ) :
    HasDerivAt (f r) (x * (2 - x * Real.log r) * r ^ (-x)) x := by
  have h : HasDerivAt (fun y : ℝ ↦ r ^ (-y)) (Real.log r * -1 * r ^ (-x)) x :=
    ((hasDerivAt_id' x).neg).const_rpow (by linarith)
  have h2 := (hasDerivAt_pow 2 x).fun_mul h
  unfold f
  convert h2 using 1
  push_cast
  ring

/-- f は 0 ≤ x ≤ 2/log r で増加する。 -/
theorem monotoneOn_f {r : ℝ} (hr : 1 < r) :
    MonotoneOn (f r) (Set.Icc 0 (2 / Real.log r)) := by
  have hl : 0 < Real.log r := Real.log_pos hr
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_f hr x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f hr x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f hr x).deriv]
  have h1 : x * Real.log r < 2 := by
    have := hx.2
    rwa [lt_div_iff₀ hl] at this
  have h3 : 0 < r ^ (-x) := Real.rpow_pos_of_pos (by linarith) _
  have : 0 ≤ x * (2 - x * Real.log r) := mul_nonneg hx.1.le (by linarith)
  positivity

/-- f は x ≥ 2/log r で減少する。 -/
theorem antitoneOn_f {r : ℝ} (hr : 1 < r) :
    AntitoneOn (f r) (Set.Ici (2 / Real.log r)) := by
  have hl : 0 < Real.log r := Real.log_pos hr
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ ↦ (hasDerivAt_f hr x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f hr x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_f hr x).deriv]
  have h1 : 2 < x * Real.log r := by
    have : 2 / Real.log r < x := hx
    rwa [div_lt_iff₀ hl] at this
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have h3 : 0 < r ^ (-x) := Real.rpow_pos_of_pos (by linarith) _
  have : x * (2 - x * Real.log r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0.le (by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg this h3.le

/-- M(r) = f(2/log r) = 4/(e² (log r)²)。 -/
theorem f_two_div_log {r : ℝ} (hr : 1 < r) :
    f r (2 / Real.log r) = 4 / (Real.exp 2 * Real.log r ^ 2) := by
  have hl : 0 < Real.log r := Real.log_pos hr
  unfold f
  rw [Real.rpow_def_of_pos (by linarith),
    show Real.log r * -(2 / Real.log r) = -2 by field_simp, Real.exp_neg]
  field_simp
  norm_num

/-- (1) r > 1 のとき，x ≥ 0 での f(x) = x² r^(-x) の最大値は M(r) = 4 / (e² (log r)²)。 -/
theorem part1 {r : ℝ} (hr : 1 < r) :
    IsGreatest (f r '' Set.Ici 0) (4 / (Real.exp 2 * Real.log r ^ 2)) := by
  have hl : 0 < Real.log r := Real.log_pos hr
  have h0 : (0 : ℝ) ≤ 2 / Real.log r := by positivity
  refine ⟨⟨2 / Real.log r, h0, f_two_div_log hr⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← f_two_div_log hr]
  rcases le_total x (2 / Real.log r) with h | h
  · exact monotoneOn_f hr ⟨hx, h⟩ ⟨h0, le_rfl⟩ h
  · exact antitoneOn_f hr (Set.mem_Ici.2 le_rfl) h h

/-- r > 1 のとき，lim_{x→∞} x / r^x = 0（(1) より 0 ≤ x / r^x ≤ M(r)/x）。 -/
theorem tendsto_div_rpow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun x : ℝ ↦ x / r ^ x) atTop (𝓝 0) := by
  set M := 4 / (Real.exp 2 * Real.log r ^ 2)
  have hM : Tendsto (fun x : ℝ ↦ M / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have : 0 < r ^ x := Real.rpow_pos_of_pos (by linarith) _
    positivity
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := (part1 hr).2 ⟨x, hx.le, rfl⟩
    have hrx : 0 < r ^ x := Real.rpow_pos_of_pos (by linarith) _
    unfold f at h
    rw [Real.rpow_neg (by linarith)] at h
    rw [le_div_iff₀ hx, div_mul_eq_mul_div, div_le_iff₀ hrx]
    rw [mul_inv_le_iff₀ hrx] at h
    nlinarith [h]

/-- r > 1 のとき，lim n / rⁿ = 0（自然数 n についての形）。 -/
theorem tendsto_nat_div_pow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / r ^ n) atTop (𝓝 0) := by
  have := (tendsto_div_rpow hr).comp tendsto_natCast_atTop_atTop
  refine this.congr fun n ↦ ?_
  simp [Real.rpow_natCast]

/-- n が奇数のとき aₙ = n (2/3)^(n+1)（n = 2k + 1 の形）。 -/
theorem a_odd (k : ℕ) : a (2 * k + 1) = (2 * k + 1 : ℝ) * (2 / 3) ^ (2 * k + 2) := by
  unfold a p
  have : -((2 * k + 1 : ℕ) : ℤ) + (-1) ^ (2 * k + 1) = -((2 * k + 2 : ℕ) : ℤ) := by
    rw [pow_succ, pow_mul]; push_cast; ring
  rw [this, zpow_neg, zpow_natCast, ← inv_pow, inv_div]
  push_cast; ring

/-- n が偶数のとき aₙ = n (2/3)^(n-1)（n = 2k の形で 2k (2/3)^(2k) · 3/2）。 -/
theorem a_even (k : ℕ) : a (2 * k) = (2 * k : ℝ) * (2 / 3) ^ (2 * k) * (3 / 2) := by
  unfold a p
  have : -((2 * k : ℕ) : ℤ) + (-1) ^ (2 * k) = -((2 * k : ℕ) : ℤ) + 1 := by
    rw [pow_mul]; norm_num
  rw [this, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, ← inv_pow, inv_div, zpow_one]
  push_cast; ring

/-- lim n (2/3)ⁿ = 0。 -/
theorem tendsto_mul_two_thirds_pow :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 / 3) ^ n) atTop (𝓝 0) := by
  refine (tendsto_nat_div_pow (r := 3 / 2) (by norm_num)).congr fun n ↦ ?_
  rw [div_eq_mul_inv, ← inv_pow, inv_div]

/-- (2) lim aₙ = 0。 -/
theorem part2 : Tendsto a atTop (𝓝 0) := by
  have h := tendsto_mul_two_thirds_pow
  have hu : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * ((n : ℝ) * (2 / 3) ^ n)) atTop (𝓝 0) := by
    simpa using h.const_mul (3 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n ↦ ?_) fun n ↦ ?_
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [a_even]; positivity
    · rw [a_odd]; positivity
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [a_even]; push_cast
      nlinarith [show (0 : ℝ) ≤ (2 * k : ℝ) * (2 / 3) ^ (2 * k) by positivity]
    · rw [a_odd, pow_succ (2 / 3 : ℝ) (2 * k + 1)]; push_cast
      nlinarith [show (0 : ℝ) ≤ (2 * k + 1 : ℝ) * (2 / 3) ^ (2 * k + 1) by positivity]

/-- n ≥ 1 のとき b₂ₙ = (8/27)(1 + 1/(2n))。 -/
theorem b_two_mul {n : ℕ} (hn : 1 ≤ n) : b (2 * n) = 8 / 27 * (1 + 1 / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold b
  rw [a_odd, a_even]
  have : (0 : ℝ) < (2 / 3) ^ (2 * n) := by positivity
  rw [pow_add]
  field_simp
  ring

/-- n ≥ 1 のとき b₂ₙ₋₁ = (3/2)(1 + 1/(2n - 1))。 -/
theorem b_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    b (2 * n - 1) = 3 / 2 * (1 + 1 / (2 * n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  unfold b
  rw [h, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, a_odd, a_even]
  have : (0 : ℝ) < (2 / 3) ^ (2 * m) := by positivity
  have hm : (0 : ℝ) < 2 * m + 1 := by positivity
  push_cast
  rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * m + 1 by ring, show 2 * (m + 1) = 2 * m + 2 by ring,
    pow_add]
  field_simp
  ring

/-- (3) lim b₂ₙ = 8/27，lim b₂ₙ₋₁ = 3/2。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ b (2 * n)) atTop (𝓝 (8 / 27)) ∧
      Tendsto (fun n : ℕ ↦ b (2 * n - 1)) atTop (𝓝 (3 / 2)) := by
  have h2 : Tendsto (fun n : ℕ ↦ (2 * n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  constructor
  · have : Tendsto (fun n : ℕ ↦ 8 / 27 * (1 + 1 / (2 * n : ℝ))) atTop (𝓝 (8 / 27 * (1 + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2)).const_mul _
    rw [add_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [b_two_mul hn]
  · have h3 : Tendsto (fun n : ℕ ↦ (2 * n - 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ h2
    have : Tendsto (fun n : ℕ ↦ 3 / 2 * (1 + 1 / (2 * n - 1 : ℝ))) atTop
        (𝓝 (3 / 2 * (1 + 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h3)).const_mul _
    rw [add_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [b_two_mul_sub_one hn]

/-- (1 - t) Tₙ = (1 - tⁿ)/(1 - t) - n tⁿ（Tₙ - t Tₙ を計算する）。 -/
theorem one_sub_mul_T {t : ℝ} (ht₁ : t < 1) (n : ℕ) :
    (1 - t) * T t n = (1 - t ^ n) / (1 - t) - n * t ^ n := by
  have h : 1 - t ≠ 0 := by linarith
  induction n with
  | zero => simp [T]
  | succ n ih =>
    unfold T at *
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    field_simp
    push_cast
    ring

/-- 0 < t < 1 のとき lim n tⁿ = 0（t = 1/r とおくと r > 1）。 -/
theorem tendsto_mul_pow {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * t ^ n) atTop (𝓝 0) := by
  refine (tendsto_nat_div_pow (r := 1 / t) (by rw [lt_div_iff₀ ht₀]; linarith)).congr fun n ↦ ?_
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one]

/-- (4) 0 < t < 1 のとき，lim Tₙ = 1 / (1 - t)²。 -/
theorem part4 {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Tendsto (T t) atTop (𝓝 (1 / (1 - t) ^ 2)) := by
  have h : 1 - t ≠ 0 := by linarith
  have hT : ∀ n, T t n = (1 - t ^ n) / (1 - t) ^ 2 - n * t ^ n / (1 - t) := by
    intro n
    have := one_sub_mul_T ht₁ n
    calc T t n = (1 - t) * T t n / (1 - t) := by field_simp
      _ = _ := by rw [this]; field_simp
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one ht₀.le ht₁
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div_const ((1 - t) ^ 2)).sub
    ((tendsto_mul_pow ht₀ ht₁).div_const (1 - t))
  rw [sub_zero, zero_div, sub_zero] at this
  exact this.congr fun n ↦ (hT n).symm

/-- A₂ₙ = (20/9) Σ_{k=1}^{n} k (4/9)^(k-1) - Σ_{k=1}^{n} (4/9)^k。 -/
theorem A_two_mul (n : ℕ) :
    A (2 * n) = 20 / 9 * T (4 / 9) n - ∑ k ∈ Finset.Icc 1 n, (4 / 9 : ℝ) ^ k := by
  induction n with
  | zero => simp [A, T]
  | succ n ih =>
    unfold A T at *
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), a_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by ring,
      a_even]
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [show (2 / 3 : ℝ) ^ (2 * (n + 1)) = (4 / 9) ^ n * (4 / 9) by
      rw [pow_mul, pow_succ]; norm_num, pow_succ]
    ring

/-- lim Σ_{k=1}^{n} (4/9)^k = 4/5（無限等比級数）。 -/
theorem tendsto_sum_four_ninths_pow :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (4 / 9 : ℝ) ^ k) atTop (𝓝 (4 / 5)) := by
  have h := (hasSum_geometric_of_lt_one (r := (4 / 9 : ℝ)) (by norm_num) (by norm_num))
  have h2 := (h.mul_left (4 / 9)).tendsto_sum_nat
  rw [show (4 / 9 : ℝ) * (1 - 4 / 9)⁻¹ = 4 / 5 by norm_num] at h2
  refine h2.congr fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), pow_succ]; ring

/-- (5) lim A₂ₙ = lim A₂ₙ₋₁ = 32/5。 -/
theorem part5 :
    Tendsto (fun n : ℕ ↦ A (2 * n)) atTop (𝓝 (32 / 5)) ∧
      Tendsto (fun n : ℕ ↦ A (2 * n - 1)) atTop (𝓝 (32 / 5)) := by
  have hT := (part4 (t := 4 / 9) (by norm_num) (by norm_num)).const_mul (20 / 9)
  have hA := hT.sub tendsto_sum_four_ninths_pow
  rw [show (20 / 9 : ℝ) * (1 / (1 - 4 / 9) ^ 2) - 4 / 5 = 32 / 5 by norm_num] at hA
  have hA' : Tendsto (fun n : ℕ ↦ A (2 * n)) atTop (𝓝 (32 / 5)) :=
    hA.congr fun n ↦ (A_two_mul n).symm
  refine ⟨hA', ?_⟩
  have ha : Tendsto (fun n : ℕ ↦ a (2 * n)) atTop (𝓝 0) :=
    part2.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have := hA'.sub ha
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold A
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
  simp

namespace Alt.ExpIneq

/-- u ≥ 0 のとき e^(2u) ≥ e² u²（e^(u-1) ≥ u を2乗する）。 -/
theorem exp_two_mul_ge {u : ℝ} (hu : 0 ≤ u) : Real.exp 2 * u ^ 2 ≤ Real.exp (2 * u) := by
  have h : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 : u ^ 2 ≤ Real.exp (u - 1) ^ 2 := pow_le_pow_left₀ hu h 2
  rw [← Real.exp_natCast_mul] at h2
  have : Real.exp 2 * Real.exp ((2 : ℕ) * (u - 1)) = Real.exp (2 * u) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  nlinarith [Real.exp_pos 2]

/-- (1) 別解（不等式 e^x ≥ 1 + x）：r > 1 のとき，x ≥ 0 での f(x) = x² r^(-x) の最大値は
M(r) = 4 / (e² (log r)²)。 -/
theorem part1 {r : ℝ} (hr : 1 < r) :
    IsGreatest (f r '' Set.Ici 0) (4 / (Real.exp 2 * Real.log r ^ 2)) := by
  have hl : 0 < Real.log r := Real.log_pos hr
  have h0 : (0 : ℝ) ≤ 2 / Real.log r := by positivity
  refine ⟨⟨2 / Real.log r, h0, f_two_div_log hr⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx : (0 : ℝ) ≤ x := hx
  have h := exp_two_mul_ge (u := x * Real.log r / 2) (by positivity)
  unfold f
  rw [Real.rpow_def_of_pos (by linarith), show Real.log r * -x = -(2 * (x * Real.log r / 2)) by
    ring, Real.exp_neg, le_div_iff₀ (by positivity)]
  have he : 0 < Real.exp (2 * (x * Real.log r / 2)) := Real.exp_pos _
  calc x ^ 2 * (Real.exp (2 * (x * Real.log r / 2)))⁻¹ * (Real.exp 2 * Real.log r ^ 2)
      = 4 * (Real.exp 2 * (x * Real.log r / 2) ^ 2) / Real.exp (2 * (x * Real.log r / 2)) := by
        field_simp
        ring
    _ ≤ 4 * Real.exp (2 * (x * Real.log r / 2)) / Real.exp (2 * (x * Real.log r / 2)) := by
        gcongr
    _ = 4 := by field_simp

end Alt.ExpIneq

namespace Alt.PowerSeries

/-- Tₙ = Σ_{k=0}^{n-1} (k + 1) tᵏ（添字をずらす）。 -/
theorem T_eq_sum_range (t : ℝ) (n : ℕ) :
    T t n = ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * t ^ k := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    unfold T at *
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    push_cast
    simp

/-- (4) 別解（べき級数の和 Σ n tⁿ = t/(1 - t)²）：0 < t < 1 のとき，lim Tₙ = 1 / (1 - t)²。 -/
theorem part4 {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Tendsto (T t) atTop (𝓝 (1 / (1 - t) ^ 2)) := by
  have hn : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht₀]; exact ht₁
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one ht₀.le ht₁)
  have h1 : 1 - t ≠ 0 := by linarith
  rw [show t / (1 - t) ^ 2 + (1 - t)⁻¹ = 1 / (1 - t) ^ 2 by field_simp; ring] at h
  refine h.tendsto_sum_nat.congr fun n ↦ ?_
  rw [T_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end Alt.PowerSeries

end NyushiMath.UEC.Y2025.LateInfoEng.Problem04
