module

public import Mathlib
import NyushiMath.Lib.Sqrt

/-!
# 千葉大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem04

open Filter Topology

/-- n → ∞ のとき 2^(1/n) → 2⁰ = 1。 -/
theorem tendsto_two_rpow_one_div :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  have h := (Real.continuousAt_const_rpow (a := 2) (b := 0) (by norm_num)).tendsto.comp
    tendsto_one_div_atTop_nhds_zero_nat
  rwa [Real.rpow_zero] at h

/-- b ≥ 0，n ≥ 1 で bⁿ ≤ s ≤ 2bⁿ ならば，n 乗根をとって b ≤ s^(1/n) ≤ 2^(1/n)·b。 -/
theorem le_rpow_one_div_and_le {b s : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : 1 ≤ n) (h₁ : b ^ n ≤ s)
    (h₂ : s ≤ 2 * b ^ n) :
    b ≤ s ^ ((1 : ℝ) / n) ∧ s ^ ((1 : ℝ) / n) ≤ 2 ^ ((1 : ℝ) / n) * b := by
  have hn0 : n ≠ 0 := by lia
  have hroot : (b ^ n) ^ ((1 : ℝ) / n) = b := by
    rw [one_div, Real.pow_rpow_inv_natCast hb hn0]
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
  have hbn : 0 ≤ b ^ n := pow_nonneg hb n
  constructor
  · calc b = (b ^ n) ^ ((1 : ℝ) / n) := hroot.symm
      _ ≤ s ^ ((1 : ℝ) / n) := Real.rpow_le_rpow hbn h₁ hexp
  · calc s ^ ((1 : ℝ) / n) ≤ (2 * b ^ n) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (hbn.trans h₁) h₂ hexp
      _ = 2 ^ ((1 : ℝ) / n) * b := by rw [Real.mul_rpow (by norm_num) hbn, hroot]

/-- b ≥ 0 で，n ≥ 1 のとき bⁿ ≤ sₙ ≤ 2bⁿ ならば，はさみうちの原理より sₙ^(1/n) → b。 -/
theorem tendsto_rpow_one_div {b : ℝ} {s : ℕ → ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, 1 ≤ n → b ^ n ≤ s n ∧ s n ≤ 2 * b ^ n) :
    Tendsto (fun n : ℕ ↦ s n ^ ((1 : ℝ) / n)) atTop (𝓝 b) := by
  have hupper : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / n) * b) atTop (𝓝 b) := by
    simpa using tendsto_two_rpow_one_div.mul_const b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_rpow_one_div_and_le hb hn (h n hn).1 (h n hn).2).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_rpow_one_div_and_le hb hn (h n hn).1 (h n hn).2).2

/-- (1) a > 0 のとき，n → ∞ で (aⁿ + a²ⁿ)^(1/n) は，0 < a ≤ 1 なら a に，a > 1 なら a² に
収束する。 -/
theorem part1 (a : ℝ) (ha : 0 < a) :
    (a ≤ 1 → Tendsto (fun n : ℕ ↦ (a ^ n + a ^ (2 * n)) ^ ((1 : ℝ) / n)) atTop (𝓝 a)) ∧
      (1 < a → Tendsto (fun n : ℕ ↦ (a ^ n + a ^ (2 * n)) ^ ((1 : ℝ) / n)) atTop (𝓝 (a ^ 2))) := by
  constructor
  · -- 0 < a ≤ 1 のとき a²ⁿ ≤ aⁿ だから aⁿ ≤ aⁿ + a²ⁿ ≤ 2aⁿ
    intro ha1
    refine tendsto_rpow_one_div ha.le fun n _ ↦ ?_
    have h₁ : 0 ≤ a ^ (2 * n) := by positivity
    have h₂ : a ^ (2 * n) ≤ a ^ n := pow_le_pow_of_le_one ha.le ha1 (by lia)
    constructor <;> linarith
  · -- a > 1 のとき aⁿ ≤ a²ⁿ だから (a²)ⁿ ≤ aⁿ + a²ⁿ ≤ 2(a²)ⁿ
    intro ha1
    refine tendsto_rpow_one_div (by positivity) fun n _ ↦ ?_
    have h₁ : 0 ≤ a ^ n := by positivity
    have h₂ : a ^ n ≤ a ^ (2 * n) := pow_le_pow_right₀ ha1.le (by lia)
    rw [← pow_mul]
    constructor <;> linarith

/-- aₙ は正の整数 n に対する √(n² + [(n - 1)/6]) の小数部分（[c] は c の整数部分）。 -/
def IsA (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n = Int.fract (√((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋))

/-- 条件を満たす数列 aₙ が存在する。 -/
theorem exists_isA : ∃ a, IsA a :=
  ⟨fun n ↦ Int.fract (√((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋)), fun _ _ ↦ rfl⟩

/-- n ≥ 1 のとき，k = [(n - 1)/6] は 0 ≤ k，(n - 7)/6 < k ≤ (n - 1)/6 を満たす。 -/
theorem floor_bounds {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) ≤ ⌊((n : ℝ) - 1) / 6⌋ ∧ ((n : ℝ) - 7) / 6 < ⌊((n : ℝ) - 1) / 6⌋ ∧
      (⌊((n : ℝ) - 1) / 6⌋ : ℝ) ≤ ((n : ℝ) - 1) / 6 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, Int.floor_le _⟩
  · exact_mod_cast Int.floor_nonneg.2 (div_nonneg (by linarith) (by norm_num))
  · linarith [Int.lt_floor_add_one (((n : ℝ) - 1) / 6)]

/-- n ≥ 1 のとき，n ≤ √(n² + [(n - 1)/6]) < n + 1 だから，その整数部分は n で，
aₙ = √(n² + [(n - 1)/6]) - n。 -/
theorem a_eq_sqrt_sub {a : ℕ → ℝ} (ha : IsA a) {n : ℕ} (hn : 1 ≤ n) :
    a n = √((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋) - n := by
  obtain ⟨hk₀, -, hk₂⟩ := floor_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : ⌊√((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋)⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact Real.le_sqrt_of_sq_le (by push_cast; linarith)
    · rw [Real.sqrt_lt' (by push_cast; linarith)]
      push_cast
      nlinarith
  rw [ha n hn, Int.fract, hfloor]
  norm_cast

/-- 分子の有理化：n ≥ 1 のとき aₙ·(√(n² + [(n - 1)/6]) + n) = [(n - 1)/6]。 -/
theorem a_mul_eq {a : ℕ → ℝ} (ha : IsA a) {n : ℕ} (hn : 1 ≤ n) :
    a n * (√((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋) + n) = ⌊((n : ℝ) - 1) / 6⌋ := by
  obtain ⟨hk₀, -, -⟩ := floor_bounds hn
  have hd : 0 < √((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋) + n :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by exact_mod_cast hn)
  rw [a_eq_sqrt_sub ha hn,
    NyushiMath.sqrt_sub_eq_div (add_nonneg (sq_nonneg _) hk₀) (Nat.cast_nonneg n) hd,
    div_mul_cancel₀ _ hd.ne', add_sub_cancel_left]

/-- n ≥ 1 のとき (n - 7)/(6(2n + 1)) ≤ aₙ ≤ (n - 1)/(12n)。 -/
theorem a_bounds {a : ℕ → ℝ} (ha : IsA a) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - 7) / (6 * (2 * n + 1)) ≤ a n ∧ a n ≤ ((n : ℝ) - 1) / (12 * n) := by
  obtain ⟨hk₀, hk₁, hk₂⟩ := floor_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmul := a_mul_eq ha hn
  have hsub := a_eq_sqrt_sub ha hn
  -- n ≤ √(n² + k) < n + 1
  have hs₁ : (n : ℝ) ≤ √((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs₂ : √((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋) < n + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have ha₀ : 0 ≤ a n := by linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- n → ∞ のとき (n - 7)/(6(2n + 1)) → 1/12。 -/
theorem tendsto_lower :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 7) / (6 * (2 * n + 1))) atTop (𝓝 (1 / 12)) := by
  have h : Tendsto (fun n : ℕ ↦ (1 - 7 / (n : ℝ)) / (6 * (2 + 1 / (n : ℝ)))) atTop
      (𝓝 ((1 - 0) / (6 * (2 + 0)))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 7).const_sub 1).div
      ((tendsto_one_div_atTop_nhds_zero_nat.const_add 2).const_mul 6) (by norm_num)
  have h12 : ((1 : ℝ) - 0) / (6 * (2 + 0)) = 1 / 12 := by norm_num
  rw [h12] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp

/-- n → ∞ のとき (n - 1)/(12n) → 1/12。 -/
theorem tendsto_upper :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (12 * n)) atTop (𝓝 (1 / 12)) := by
  have h : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / 12) atTop (𝓝 ((1 - 0) / 12)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.const_sub 1).div_const 12
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp

/-- (2) n → ∞ のとき aₙ → 1/12。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsA a) : Tendsto a atTop (𝓝 (1 / 12)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_lower tendsto_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (a_bounds ha hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (a_bounds ha hn).2

namespace Alt.Cesaro

/-- 正の数列 sₙ の比 sₙ₊₁/sₙ が L > 0 に収束すれば，sₙ^(1/n) も L に収束する
（log(sₖ₊₁/sₖ) のチェザロ平均 (log sₙ - log s₀)/n が log L に収束するから）。 -/
theorem tendsto_rpow_one_div_of_tendsto_ratio {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {L : ℝ}
    (hL : 0 < L) (h : Tendsto (fun n ↦ s (n + 1) / s n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ s n ^ ((1 : ℝ) / n)) atTop (𝓝 L) := by
  -- log(sₙ₊₁/sₙ) → log L
  have hlog : Tendsto (fun n ↦ Real.log (s (n + 1) / s n)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp h
  -- チェザロ平均：(1/n) Σ_{k<n} log(sₖ₊₁/sₖ) = (log sₙ - log s₀)/n → log L
  have hces := hlog.cesaro
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, Real.log (s (i + 1) / s i) =
      Real.log (s n) - Real.log (s 0) := by
    rw [← Finset.sum_range_sub (fun i ↦ Real.log (s i))]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_div (hs _).ne' (hs _).ne'
  simp only [hsum] at hces
  -- (log s₀)/n → 0 だから (log sₙ)/n → log L
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (s n) * ((1 : ℝ) / n)) atTop (𝓝 (Real.log L)) := by
    have h0 := hces.add (tendsto_const_div_atTop_nhds_zero_nat (Real.log (s 0)))
    rw [add_zero] at h0
    refine h0.congr fun n ↦ ?_
    ring
  -- sₙ^(1/n) = exp((log sₙ)/n) → exp(log L) = L
  have hexp := (Real.continuous_exp.tendsto _).comp hlim
  rw [Real.exp_log hL] at hexp
  refine hexp.congr fun n ↦ ?_
  rw [Function.comp_apply, Real.rpow_def_of_pos (hs n)]

/-- b > 0，0 ≤ r ≤ 1 のとき，sₙ = bⁿ(1 + rⁿ) の比 sₙ₊₁/sₙ = b(1 + rⁿ⁺¹)/(1 + rⁿ) は b に
収束する。 -/
theorem tendsto_ratio {b r : ℝ} (hb : 0 < b) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Tendsto (fun n : ℕ ↦ b ^ (n + 1) * (1 + r ^ (n + 1)) / (b ^ n * (1 + r ^ n))) atTop
      (𝓝 b) := by
  have heq (n : ℕ) : b ^ (n + 1) * (1 + r ^ (n + 1)) / (b ^ n * (1 + r ^ n)) =
      b * ((1 + r ^ (n + 1)) / (1 + r ^ n)) := by
    have h₁ : 0 < 1 + r ^ n := by positivity
    have h₂ : 0 < b ^ n := by positivity
    field_simp
    ring
  simp only [heq]
  rcases hr₁.eq_or_lt with rfl | hr₁
  · -- r = 1 のとき比は一定
    simp
  · -- r < 1 のとき rⁿ → 0
    have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
    have hpow' : Tendsto (fun n : ℕ ↦ r ^ (n + 1)) atTop (𝓝 0) :=
      hpow.comp (tendsto_add_atTop_nat 1)
    have h := ((hpow'.const_add 1).div (hpow.const_add 1) (by norm_num)).const_mul b
    simpa using h

/-- (1) 別解（チェザロ平均：比 sₙ₊₁/sₙ の極限から sₙ^(1/n) の極限を求める）：a > 0 のとき，
n → ∞ で (aⁿ + a²ⁿ)^(1/n) は，0 < a ≤ 1 なら a に，a > 1 なら a² に収束する。 -/
theorem part1 (a : ℝ) (ha : 0 < a) :
    (a ≤ 1 → Tendsto (fun n : ℕ ↦ (a ^ n + a ^ (2 * n)) ^ ((1 : ℝ) / n)) atTop (𝓝 a)) ∧
      (1 < a → Tendsto (fun n : ℕ ↦ (a ^ n + a ^ (2 * n)) ^ ((1 : ℝ) / n)) atTop (𝓝 (a ^ 2))) := by
  constructor
  · -- 0 < a ≤ 1 のとき aⁿ + a²ⁿ = aⁿ(1 + aⁿ)
    intro ha1
    refine tendsto_rpow_one_div_of_tendsto_ratio (fun n ↦ by positivity) ha ?_
    refine (tendsto_ratio ha ha.le ha1).congr fun n ↦ ?_
    congr 1 <;> ring
  · -- a > 1 のとき aⁿ + a²ⁿ = (a²)ⁿ(1 + (1/a)ⁿ)
    intro ha1
    refine tendsto_rpow_one_div_of_tendsto_ratio (fun n ↦ by positivity) (by positivity) ?_
    have hform (n : ℕ) : (a ^ 2) ^ n * (1 + a⁻¹ ^ n) = a ^ n + a ^ (2 * n) := by
      rw [inv_pow, ← pow_mul]
      field_simp
      ring
    refine (tendsto_ratio (b := a ^ 2) (r := a⁻¹) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ ha1.le)).congr fun n ↦ ?_
    rw [hform, hform]

end Alt.Cesaro

namespace Alt.LittleO

/-- √x の x = 1 での微分係数は 1/2 だから，h → 0 で √(1 + h) = 1 + h/2 + o(h)。 -/
theorem sqrt_one_add_isLittleO :
    (fun h : ℝ ↦ √(1 + h) - 1 - h / 2) =o[𝓝 0] fun h ↦ h := by
  have h := hasDerivAt_iff_isLittleO_nhds_zero.1 (Real.hasDerivAt_sqrt (x := 1) one_ne_zero)
  simpa [div_eq_mul_inv] using h

/-- n → ∞ のとき [(n - 1)/6]/n² → 0。 -/
theorem tendsto_floor_div_sq :
    Tendsto (fun n : ℕ ↦ (⌊((n : ℝ) - 1) / 6⌋ : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 6)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hk₀, -, -⟩ := floor_bounds hn
    exact div_nonneg hk₀ (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨-, -, hk₂⟩ := floor_bounds hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- n → ∞ のとき [(n - 1)/6]/(2n) → 1/12。 -/
theorem tendsto_floor_div :
    Tendsto (fun n : ℕ ↦ (⌊((n : ℝ) - 1) / 6⌋ : ℝ) / (2 * n)) atTop (𝓝 (1 / 12)) := by
  -- (n - 7)/(12n) ≤ [(n - 1)/6]/(2n) ≤ (n - 1)/(12n) ではさみうち
  have hlow : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 7) / (12 * n)) atTop (𝓝 (1 / 12)) := by
    have h : Tendsto (fun n : ℕ ↦ (1 - 7 / (n : ℝ)) / 12) atTop (𝓝 ((1 - 0) / 12)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat 7).const_sub 1).div_const 12
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨-, hk₁, -⟩ := floor_bounds hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨-, -, hk₂⟩ := floor_bounds hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- n ≥ 1 のとき aₙ = n(√(1 + [(n - 1)/6]/n²) - 1)。 -/
theorem a_eq_mul {a : ℕ → ℝ} (ha : IsA a) {n : ℕ} (hn : 1 ≤ n) :
    a n = n * (√(1 + ⌊((n : ℝ) - 1) / 6⌋ / (n : ℝ) ^ 2) - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋ =
      (n : ℝ) ^ 2 * (1 + ⌊((n : ℝ) - 1) / 6⌋ / (n : ℝ) ^ 2) := by
    field_simp
  rw [a_eq_sqrt_sub ha hn, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  ring

/-- (2) 別解（√(1 + h) = 1 + h/2 + o(h) による漸近評価）：n → ∞ のとき aₙ → 1/12。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsA a) : Tendsto a atTop (𝓝 (1 / 12)) := by
  -- k = [(n - 1)/6] とおくと，aₙ - k/(2n) = n(√(1 + k/n²) - 1 - (k/n²)/2) = n·o(k/n²)
  have h₁ := sqrt_one_add_isLittleO.comp_tendsto tendsto_floor_div_sq
  have h₂ := (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO h₁
  -- n·(k/n²) = k/n は有界
  have h₃ : (fun n : ℕ ↦ (n : ℝ) * (⌊((n : ℝ) - 1) / 6⌋ / (n : ℝ) ^ 2)) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hk₀, -, hk₂⟩ := floor_bounds hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one, ← mul_div_assoc,
      div_le_one (by positivity)]
    nlinarith
  -- よって aₙ - k/(2n) → 0 で，k/(2n) → 1/12
  have h₄ := (Asymptotics.isLittleO_one_iff ℝ).1 (h₂.trans_isBigO h₃)
  have h₅ := h₄.add tendsto_floor_div
  rw [zero_add] at h₅
  refine h₅.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [a_eq_mul ha hn]
  simp only [Function.comp_apply]
  field_simp
  ring

end Alt.LittleO

end NyushiMath.Chiba.Y2026.LateScience.Problem04
