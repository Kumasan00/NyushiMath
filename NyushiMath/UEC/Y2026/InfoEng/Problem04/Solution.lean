module

public import Mathlib
import NyushiMath.Lib.Recurrence
import NyushiMath.Lib.RiemannSum

/-!
# 電気通信大学 2026年度入試 情報理工学域 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/InfoEng/Problem04/README.md)

数列は `ℕ → ℝ` で表し，n = 0 の項は使わない。bₙ，cₙ，Sₙ，Tₙ は {aₙ} から定まるので，`a` を引数にとる
関数で表す。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.InfoEng.Problem04

open Filter Topology

/-- 数列 {aₙ} の条件：a₂ = 4，a₄ = 32，a_{n+2} = 4(a_{n+1} - aₙ) (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 2 = 4 ∧ a 4 = 32 ∧ ∀ n ≥ 1, a (n + 2) = 4 * (a (n + 1) - a n)

/-- (ii) bₙ = a_{n+1} - 2aₙ。 -/
def b (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n + 1) - 2 * a n

/-- (iii) cₙ = aₙ / 2ⁿ。 -/
noncomputable def c (a : ℕ → ℝ) (n : ℕ) : ℝ := a n / 2 ^ n

/-- (iv) Sₙ = Σ_{k=1}^{n} aₖ。 -/
def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, a k

/-- (iv) Tₙ = Σ_{k=1}^{n} bₖ。 -/
def T (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, b a k

/-- 条件を満たす数列 {aₙ} が存在する（a₁ が与えられていないので，問題の前提として示す）。 -/
theorem exists_seq : ∃ a, Seq a := by
  refine ⟨fun n ↦ n * 2 ^ n / 2, by norm_num, by norm_num, fun n _ ↦ ?_⟩
  push_cast
  ring

/-- (i) a₁ = 1，a₃ = 12。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : a 1 = 1 ∧ a 3 = 12 := by
  obtain ⟨h2, h4, h⟩ := ha
  have h₁ : a 3 = 4 * (a 2 - a 1) := h 1 le_rfl
  have h₂ : a 4 = 4 * (a 3 - a 2) := h 2 (by norm_num)
  have h3 : a 3 = 12 := by linarith
  exact ⟨by linarith, h3⟩

/-- (ii) b_{n+1} = 2bₙ であり，bₙ = 2ⁿ。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, b a (n + 1) = 2 * b a n) ∧ ∀ n ≥ 1, b a n = 2 ^ n := by
  have hb : ∀ n ≥ 1, b a (n + 1) = 2 * b a n := fun n hn ↦ by
    simp only [b, ha.2.2 n hn]
    ring
  -- b₁ = a₂ - 2a₁ = 2 だから，{bₙ} は初項 2，公比 2 の等比数列。
  have hb1 : b a 1 = 2 := by
    simp only [b, ha.1, (part1 ha).1]
    norm_num
  refine ⟨hb, fun n hn ↦ ?_⟩
  rw [NyushiMath.eq_mul_pow_of_succ_of_one_le hb hn, hb1, mul_pow_sub_one (by omega)]

/-- (iii) c_{n+1} = cₙ + 1/2 であり，cₙ = n/2，aₙ = n 2ⁿ⁻¹。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, c a (n + 1) = c a n + 1 / 2) ∧ (∀ n ≥ 1, c a n = n / 2) ∧
      ∀ n ≥ 1, a n = n * 2 ^ (n - 1) := by
  -- a_{n+1} - 2aₙ = 2ⁿ の両辺を 2ⁿ⁺¹ で割る。
  have hc : ∀ n ≥ 1, c a (n + 1) = c a n + 1 / 2 := fun n hn ↦ by
    have hb : a (n + 1) - 2 * a n = 2 ^ n := (part2 ha).2 n hn
    rw [c, c, eq_add_of_sub_eq hb]
    field_simp
    ring
  -- {cₙ} は初項 1/2，公差 1/2 の等差数列。
  have hc' : ∀ n ≥ 1, c a n = n / 2 := fun n hn ↦ by
    rw [NyushiMath.eq_add_mul_of_succ_of_one_le hc hn, c, (part1 ha).1]
    ring
  refine ⟨hc, hc', fun n hn ↦ ?_⟩
  have h : a n = n / 2 * 2 ^ n := (div_eq_iff (by positivity)).1 (hc' n hn)
  rw [h, ← mul_pow_sub_one (by omega : n ≠ 0) (2 : ℝ)]
  ring

/-- (iv) 等比数列の和：Tₙ = 2ⁿ⁺¹ - 2。 -/
theorem T_eq {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) : T a n = 2 ^ (n + 1) - 2 := by
  rw [T, Finset.sum_congr rfl fun k hk ↦ (part2 ha).2 k (Finset.mem_Icc.1 hk).1,
    ← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico (by norm_num) (by omega)]
  norm_num

/-- (iv) 2Sₙ の項を1つずらして並べる：2Sₙ = Σ_{k=1}^{n} (k - 1)2ᵏ⁻¹ + n2ⁿ。 -/
theorem two_mul_S_eq {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) :
    2 * S a n = ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) - 1) * 2 ^ (k - 1) + n * 2 ^ n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), mul_add, ih,
      (part3 ha).2.2 (n + 1) (by omega), Nat.add_sub_cancel]
    push_cast
    ring

/-- (iv) 辺々引いて，Sₙ - 2Sₙ = Σ_{k=1}^{n} 2ᵏ⁻¹ - n2ⁿ = Tₙ/2 - n2ⁿ。 -/
theorem S_sub_two_mul_S {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) :
    S a n - 2 * S a n = T a n / 2 - n * 2 ^ n := by
  rw [two_mul_S_eq ha, S, T, ← sub_sub, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.1 hk).1
  rw [(part3 ha).2.2 k hk1, (part2 ha).2 k hk1, ← mul_pow_sub_one (by omega : k ≠ 0) (2 : ℝ)]
  ring

/-- (iv) Tₙ = 2ⁿ⁺¹ - 2，Sₙ = (n - 1)2ⁿ + 1。 -/
theorem part4 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, T a n = 2 ^ (n + 1) - 2) ∧ ∀ n ≥ 1, S a n = ((n : ℝ) - 1) * 2 ^ n + 1 := by
  refine ⟨fun n _ ↦ T_eq ha n, fun n _ ↦ ?_⟩
  have h := S_sub_two_mul_S ha n
  rw [T_eq ha, pow_succ] at h
  linarith

/-- (v) (iii) の一般項を代入すると，(2ⁿ/n) Σ_{k=1}^{n} aₖ / a_{n+k} = (1/n) Σ_{k=1}^{n} k/(n + k)。 -/
theorem sum_div_eq {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) :
    2 ^ n / n * ∑ k ∈ Finset.Icc 1 n, a k / a (n + k) =
      1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (n + k) := by
  rw [div_eq_mul_one_div, mul_right_comm, mul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 := (Finset.mem_Icc.1 hk).1
  have hnk : (n : ℝ) + k ≠ 0 := by positivity
  rw [(part3 ha).2.2 k hk1, (part3 ha).2.2 (n + k) (by omega), Nat.add_sub_assoc hk1, pow_add]
  push_cast
  field_simp

/-- (v) ∫₀¹ x/(1 + x) dx = ∫₀¹ (1 - 1/(1 + x)) dx = 1 - log 2。 -/
theorem integral_div_one_add : ∫ x in (0 : ℝ)..1, x / (1 + x) = 1 - Real.log 2 := by
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 1 + x ≠ 0 := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / (1 + x)) MeasureTheory.volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hpos).intervalIntegrable
  calc ∫ x in (0 : ℝ)..1, x / (1 + x)
      = ∫ x in (0 : ℝ)..1, (1 - 1 / (1 + x)) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          have := hpos x hx
          field_simp
          ring
    _ = 1 - Real.log 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
          intervalIntegral.integral_comp_add_left (fun x ↦ 1 / x),
          integral_one_div_of_pos (by norm_num) (by norm_num)]
        norm_num

/-- (v) lim_{n→∞} (2ⁿ/n) Σ_{k=1}^{n} aₖ / a_{n+k} = 1 - log 2。 -/
theorem part5 {a : ℕ → ℝ} (ha : Seq a) :
    Tendsto (fun n : ℕ ↦ 2 ^ n / n * ∑ k ∈ Finset.Icc 1 n, a k / a (n + k)) atTop
      (𝓝 (1 - Real.log 2)) := by
  -- (1/n) Σ (k/n)/(1 + k/n) の形にして，区分求積法を使う。
  have hf : ContinuousOn (fun x : ℝ ↦ x / (1 + x)) (Set.Icc 0 1) := by
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 + x ≠ 0 := fun x hx ↦ by linarith [hx.1]
    fun_prop (disch := assumption)
  rw [← integral_div_one_add]
  refine (NyushiMath.tendsto_sum_Icc_div hf).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [sum_div_eq ha]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnk : (n : ℝ) + k ≠ 0 := by positivity
  field_simp

namespace Alt.Telescoping

/-- f(n) = (n - 1)2ⁿ とおくと，aₙ = n2ⁿ⁻¹ = f(n) - f(n - 1)（n ≧ 1）。添字を1つずらして書く。 -/
theorem a_succ_eq_sub {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) :
    a (n + 1) = (((n + 1 : ℕ) : ℝ) - 1) * 2 ^ (n + 1) - ((n : ℝ) - 1) * 2 ^ n := by
  rw [(part3 ha).2.2 (n + 1) (by omega), Nat.add_sub_cancel]
  push_cast
  ring

/-- (iv) 別解（階差の形に直す）：Tₙ = 2ⁿ⁺¹ - 2，Sₙ = (n - 1)2ⁿ + 1。 -/
theorem part4 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, T a n = 2 ^ (n + 1) - 2) ∧ ∀ n ≥ 1, S a n = ((n : ℝ) - 1) * 2 ^ n + 1 := by
  refine ⟨fun n _ ↦ T_eq ha n, fun n _ ↦ ?_⟩
  rw [S, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Finset.sum_congr rfl fun k _ ↦ (congrArg a (add_comm 1 k)).trans (a_succ_eq_sub ha k),
    Finset.sum_range_sub fun k : ℕ ↦ ((k : ℝ) - 1) * 2 ^ k]
  norm_num

end Alt.Telescoping

namespace Alt.SumRelation

/-- bₖ = a_{k+1} - 2aₖ を k = 1，…，n について加えると，Tₙ = (Sₙ + a_{n+1} - a₁) - 2Sₙ。 -/
theorem T_eq_S (a : ℕ → ℝ) (n : ℕ) : T a n = S a n + a (n + 1) - a 1 - 2 * S a n := by
  have h : ∑ k ∈ Finset.Icc 1 n, (a (k + 1) - a k) = a (n + 1) - a 1 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_sub a (by omega)]
  rw [Finset.sum_sub_distrib] at h
  simp only [T, b, S, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- (iv) 別解（bₖ の和と aₖ の和の関係）：Tₙ = 2ⁿ⁺¹ - 2，Sₙ = (n - 1)2ⁿ + 1。 -/
theorem part4 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, T a n = 2 ^ (n + 1) - 2) ∧ ∀ n ≥ 1, S a n = ((n : ℝ) - 1) * 2 ^ n + 1 := by
  refine ⟨fun n _ ↦ T_eq ha n, fun n _ ↦ ?_⟩
  have h := T_eq_S a n
  rw [T_eq ha, (part1 ha).1, (part3 ha).2.2 (n + 1) (by omega), Nat.add_sub_cancel] at h
  push_cast at h
  linear_combination h

end Alt.SumRelation

namespace Alt.EulerMascheroni

/-- k/(n + k) = 1 - n/(n + k) より，(1/n) Σ_{k=1}^{n} k/(n + k) = 1 - (H₂ₙ - Hₙ)
（Hₙ = 1 + 1/2 + … + 1/n）。 -/
theorem sum_eq_harmonic {n : ℕ} (hn : n ≠ 0) :
    1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / (n + k) =
      1 - ((harmonic (2 * n) : ℝ) - harmonic n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hH : (harmonic (2 * n) : ℝ) - harmonic n = ∑ k ∈ Finset.Icc 1 n, 1 / ((n : ℝ) + k) := by
    rw [harmonic, harmonic, two_mul, Finset.sum_range_add, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    push_cast
    rw [add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_div, add_assoc, add_comm (k : ℝ)]
  have hterm : ∀ k ∈ Finset.Icc 1 n, (k : ℝ) / (n + k) = 1 - n * (1 / ((n : ℝ) + k)) := by
    intro k _
    have hnk : (n : ℝ) + k ≠ 0 := by positivity
    field_simp
    ring
  rw [hH, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  field_simp

/-- (v) 別解（調和数とオイラーの定数）：lim_{n→∞} (2ⁿ/n) Σ_{k=1}^{n} aₖ / a_{n+k} = 1 - log 2。 -/
theorem part5 {a : ℕ → ℝ} (ha : Seq a) :
    Tendsto (fun n : ℕ ↦ 2 ^ n / n * ∑ k ∈ Finset.Icc 1 n, a k / a (n + k)) atTop
      (𝓝 (1 - Real.log 2)) := by
  -- Hₙ - log n → γ を n と 2n に使うと，H₂ₙ - Hₙ - log 2 → 0。
  have h := Real.tendsto_harmonic_sub_log
  have h2 := (h.comp (tendsto_id.const_mul_atTop' two_pos)).sub h
  have h3 := (h2.add_const (Real.log 2)).const_sub 1
  rw [sub_self, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [sum_div_eq ha, sum_eq_harmonic hn]
  simp only [Function.comp_apply, id_eq, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 hn)]
  ring

end Alt.EulerMascheroni

end NyushiMath.UEC.Y2026.InfoEng.Problem04
