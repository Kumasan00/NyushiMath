module

public import Mathlib
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RiemannSum
import NyushiMath.Lib.Sum

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem01

open Filter Real Topology

/-- (1) の定積分：∫_0^1 x cos(πx²/2) dx = [sin(πx²/2)/π]_0^1 = 1/π。 -/
theorem integral_mul_cos_sq : ∫ x in (0 : ℝ)..1, x * cos (π / 2 * x ^ 2) = 1 / π := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ sin (π / 2 * x ^ 2) / π)
    (fun x _ ↦ ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  · simp
  · convert (((hasDerivAt_pow 2 x).const_mul (π / 2)).sin).div_const π using 1
    have := pi_ne_zero
    push_cast
    field_simp

/-- (1) 極限値は 1/π。 -/
theorem part1 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / n ^ 2 * cos (k ^ 2 * π / (2 * n ^ 2)))
      atTop (𝓝 (1 / π)) := by
  rw [← integral_mul_cos_sq]
  refine (NyushiMath.tendsto_sum_Icc_div (f := fun x ↦ x * cos (π / 2 * x ^ 2))
    (by fun_prop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show π / 2 * ((k : ℝ) / n) ^ 2 = k ^ 2 * π / (2 * n ^ 2) by field_simp]
  field_simp

/-- (2) の数列 a_n = Σ_{k=1}^n 2k sin((2k/n)π)（n = 1, 2, 3, …）。 -/
noncomputable def a (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 2 * k * sin (2 * k / n * π)

/-- (2) の定積分：∫_0^1 2x sin 2πx dx = -1/π（部分積分）。 -/
theorem integral_two_mul_sin : ∫ x in (0 : ℝ)..1, 2 * (x * sin (2 * π * x)) = -1 / π := by
  have hπ := pi_ne_zero
  rw [intervalIntegral.integral_const_mul,
    NyushiMath.integral_mul_sin_mul (mul_ne_zero two_ne_zero hπ)]
  simp only [mul_one, mul_zero, zero_mul, sin_two_pi, cos_two_pi, sin_zero, zero_div, sub_zero,
    zero_sub]
  field_simp

/-- (2) p = 2 の場合：a_n/n² = (1/n) Σ_{k=1}^n 2(k/n) sin(2π(k/n)) → ∫_0^1 2x sin 2πx dx = -1/π
（区分求積法）。 -/
theorem tendsto_a_div_sq : Tendsto (fun n : ℕ ↦ a n / n ^ 2) atTop (𝓝 (-1 / π)) := by
  rw [← integral_two_mul_sin]
  refine (NyushiMath.tendsto_sum_Icc_div (f := fun x ↦ 2 * (x * sin (2 * π * x)))
    (by fun_prop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [a, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * π * ((k : ℝ) / n) = 2 * k / n * π by ring]
  field_simp

/-- (2) p > 2 の場合：a_n/n² が収束すれば，a_n/n^p = (a_n/n²)·(1/n^(p-2)) → 0。 -/
theorem tendsto_a_div_pow {L : ℝ} (h : Tendsto (fun n : ℕ ↦ a n / n ^ 2) atTop (𝓝 L)) {p : ℕ}
    (hp : 2 < p) : Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ (p - 2)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : p - 2 ≠ 0))).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [← mul_zero L]
  refine (h.mul h₀).congr fun n ↦ ?_
  rw [div_mul_div_comm, mul_one, ← pow_add, Nat.add_sub_cancel' hp.le]

/-- (2) p を 2 以上の整数とするとき，a_n/n^p の極限は，p = 2 のとき -1/π，p > 2 のとき 0。 -/
theorem part2 (p : ℕ) (hp : 2 ≤ p) :
    (p = 2 → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 (-1 / π))) ∧
      (2 < p → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 0)) := by
  refine ⟨?_, tendsto_a_div_pow tendsto_a_div_sq⟩
  rintro rfl
  exact tendsto_a_div_sq

/-! ### 別解 -/

namespace Alt

/-- n ≧ 2 のとき 0 < π/n < π なので sin(π/n) > 0。 -/
theorem sin_pi_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sin (π / n) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  exact sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hn')

/-- a_n の閉じた式から a_n/n² の極限を求める：n ≧ 2 で a_n = -n cos(π/n)/sin(π/n) なら，
a_n/n² = -cos(π/n)/(π · sin(π/n)/(π/n)) → -1/π。 -/
theorem tendsto_a_div_sq_of_closed_form
    (h : ∀ n : ℕ, 2 ≤ n → a n = -(n * cos (π / n) / sin (π / n))) :
    Tendsto (fun n : ℕ ↦ a n / n ^ 2) atTop (𝓝 (-1 / π)) := by
  have hx : Tendsto (fun n : ℕ ↦ π / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat π
  have hx' : Tendsto (fun n : ℕ ↦ π / (n : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hx, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_pos pi_pos (by exact_mod_cast hn)).ne'
  -- sin x/x → 1（x → 0）。
  have hsin : Tendsto (fun x : ℝ ↦ sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (hasDerivAt_sin 0).tendsto_slope_zero
  have hcos : Tendsto (fun n : ℕ ↦ cos (π / n)) atTop (𝓝 1) := by
    simpa only [cos_zero, Function.comp_def] using (continuous_cos.tendsto 0).comp hx
  have hlim := hcos.neg.div ((hsin.comp hx').const_mul π) (by simp)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs := (sin_pi_div_pos hn).ne'
  have hπ := pi_ne_zero
  simp only [Pi.div_apply, Function.comp_apply]
  rw [h n hn]
  field_simp

end Alt

namespace Alt.Telescope

/-- 2 sin φ をかけて和を階差にする：
2 sin φ Σ_{k=1}^n k sin 2kφ = Σ_{k=1}^n k{cos (2k-1)φ - cos (2k+1)φ}
= Σ_{k=0}^{n-1} cos (2k+1)φ - n cos (2n+1)φ。 -/
theorem two_sin_mul_sum_mul_sin (φ : ℝ) (n : ℕ) :
    2 * sin φ * ∑ k ∈ Finset.Icc 1 n, k * sin (2 * k * φ) =
      ∑ k ∈ Finset.range n, cos ((2 * k + 1) * φ) - n * cos ((2 * n + 1) * φ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, Finset.sum_range_succ]
    push_cast
    have h₁ : cos ((2 * n + 1) * φ) = cos (2 * (n + 1) * φ) * cos φ
        + sin (2 * (n + 1) * φ) * sin φ := by rw [← cos_sub]; ring_nf
    have h₂ : cos ((2 * (n + 1) + 1) * φ) = cos (2 * (n + 1) * φ) * cos φ
        - sin (2 * (n + 1) * φ) * sin φ := by rw [← cos_add]; ring_nf
    rw [h₁, h₂]
    ring

/-- 同じく 2 sin φ をかけて階差にすると，2 sin φ Σ_{k=0}^{n-1} cos (2k+1)φ = sin 2nφ。 -/
theorem two_sin_mul_sum_cos (φ : ℝ) (n : ℕ) :
    2 * sin φ * ∑ k ∈ Finset.range n, cos ((2 * k + 1) * φ) = sin (2 * n * φ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have h₁ : sin (2 * n * φ) = sin ((2 * n + 1) * φ) * cos φ
        - cos ((2 * n + 1) * φ) * sin φ := by rw [← sin_sub]; ring_nf
    have h₂ : sin (2 * (n + 1) * φ) = sin ((2 * n + 1) * φ) * cos φ
        + cos ((2 * n + 1) * φ) * sin φ := by rw [← sin_add]; ring_nf
    rw [h₁, h₂]
    ring

/-- φ = π/n とすると sin 2nφ = 0，cos (2n+1)φ = cos φ なので，n ≧ 2 のとき
a_n = -n cos(π/n)/sin(π/n)。 -/
theorem a_eq {n : ℕ} (hn : 2 ≤ n) : a n = -(n * cos (π / n) / sin (π / n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs := (sin_pi_div_pos hn).ne'
  have ha : a n = 2 * ∑ k ∈ Finset.Icc 1 n, k * sin (2 * k * (π / n)) := by
    rw [a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (k : ℝ) * (π / n) = 2 * k / n * π by ring, mul_assoc]
  have hφ : 2 * (n : ℝ) * (π / n) = 2 * π := by field_simp
  have h₀ : ∑ k ∈ Finset.range n, cos ((2 * k + 1) * (π / n)) = 0 := by
    have h := two_sin_mul_sum_cos (π / n) n
    rw [hφ, sin_two_pi] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero hs)
  have h₁ := two_sin_mul_sum_mul_sin (π / n) n
  rw [h₀, add_mul, one_mul, hφ, add_comm (2 * π), cos_add_two_pi, zero_sub] at h₁
  rw [ha, ← neg_div, eq_div_iff hs, ← h₁]
  ring

/-- (2) 別解（和を階差にして a_n を求める）：p を 2 以上の整数とするとき，a_n/n^p の極限は，
p = 2 のとき -1/π，p > 2 のとき 0。 -/
theorem part2 (p : ℕ) (hp : 2 ≤ p) :
    (p = 2 → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 (-1 / π))) ∧
      (2 < p → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 0)) := by
  have h := tendsto_a_div_sq_of_closed_form fun _ ↦ a_eq
  refine ⟨?_, tendsto_a_div_pow h⟩
  rintro rfl
  exact h

end Alt.Telescope

namespace Alt.Complex

/-- z = cos 2φ + i sin 2φ とおくと，ド・モアブルの定理より 2k sin 2kφ は 2k zᵏ の虚部。 -/
theorem im_two_mul_pow (φ : ℝ) (k : ℕ) :
    (2 * k * (Complex.cos (2 * φ) + Complex.sin (2 * φ) * Complex.I) ^ k).im =
      2 * k * sin (2 * k * φ) := by
  rw [Complex.cos_add_sin_mul_I_pow, show (k : ℂ) * (2 * φ) = ((2 * k * φ : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (2 * k : ℂ) = ((2 * k : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-- z ≠ 1，zⁿ = 1 のとき Σ_{k=0}^{n-1} 2k zᵏ = 2n/(z - 1)（等差数列と等比数列の積の和）。 -/
theorem sum_two_mul_pow {z : ℂ} {n : ℕ} (hz : z ≠ 1) (hzn : z ^ n = 1) :
    ∑ k ∈ Finset.range n, 2 * k * z ^ k = 2 * n / (z - 1) := by
  have h := NyushiMath.sum_range_arith_mul_pow hz 0 2 n
  simp only [zero_add] at h
  rw [h, hzn]
  have h₁ : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h₂ : z - 1 ≠ 0 := sub_ne_zero.2 hz
  field_simp
  ring

/-- z = cos 2φ + i sin 2φ のとき z - 1 = 2i sin φ (cos φ + i sin φ)。 -/
theorem sub_one_eq (φ : ℝ) :
    Complex.cos (2 * φ) + Complex.sin (2 * φ) * Complex.I - 1 =
      2 * Complex.I * sin φ * (cos φ + sin φ * Complex.I) := by
  rw [Complex.cos_two_mul, Complex.sin_two_mul, Complex.cos_sq']
  push_cast
  linear_combination (-2 * Complex.sin φ ^ 2) * Complex.I_sq

/-- z = cos(2π/n) + i sin(2π/n) は z ≠ 1，zⁿ = 1 を満たし，a_n は Σ_{k=0}^{n-1} 2k zᵏ = 2n/(z - 1)
の虚部なので，n ≧ 2 のとき a_n = -n cos(π/n)/sin(π/n)。 -/
theorem a_eq {n : ℕ} (hn : 2 ≤ n) : a n = -(n * cos (π / n) / sin (π / n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs := (sin_pi_div_pos hn).ne'
  set φ : ℝ := π / n with hφ
  have hnφ : 2 * n * φ = 2 * π := by rw [hφ]; field_simp
  set z : ℂ := Complex.cos (2 * φ) + Complex.sin (2 * φ) * Complex.I with hzdef
  have hsC : (sin φ : ℂ) ≠ 0 := by exact_mod_cast hs
  -- |cos φ + i sin φ|² = 1。
  have hu : ((cos φ : ℂ) + sin φ * Complex.I) * (cos φ - sin φ * Complex.I) = 1 := by
    have : (sin φ : ℂ) ^ 2 + (cos φ : ℂ) ^ 2 = 1 := by exact_mod_cast sin_sq_add_cos_sq φ
    linear_combination this - (sin φ : ℂ) ^ 2 * Complex.I_sq
  have hz : z ≠ 1 := by
    rw [← sub_ne_zero, hzdef, sub_one_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsC)
      (left_ne_zero_of_mul_eq_one hu)
  have hzn : z ^ n = 1 := by
    rw [hzdef, Complex.cos_add_sin_mul_I_pow,
      show (n : ℂ) * (2 * φ) = ((2 * n * φ : ℝ) : ℂ) by push_cast; ring, hnφ]
    simp
  -- k = n の項は 2n sin 2π = 0，k = 0 の項も 0。
  have ha : a n = (∑ k ∈ Finset.range n, 2 * k * z ^ k).im := by
    have h₁ : a n = ∑ k ∈ Finset.range (n + 1), 2 * (k : ℝ) * sin (2 * k * φ) := by
      rw [a, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
        ← Finset.Ico_add_one_right_eq_Icc]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * (k : ℝ) * φ = 2 * k / n * π by rw [hφ]; ring]
    rw [h₁, Finset.sum_range_succ, hnφ, sin_two_pi, mul_zero, add_zero, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (im_two_mul_pow φ k).symm
  -- 2n/(z - 1) = -n - i n cos φ/sin φ。
  have hdiv : 2 * n / (z - 1) = ((-n : ℝ) : ℂ) + (-(n * cos φ / sin φ) : ℝ) * Complex.I := by
    rw [div_eq_iff (sub_ne_zero.2 hz), hzdef, sub_one_eq]
    push_cast at hsC hu ⊢
    field_simp
    linear_combination -hu +
      (Complex.cos φ * (Complex.cos φ + Complex.sin φ * Complex.I)) * Complex.I_sq
  rw [ha, sum_two_mul_pow hz hzn, hdiv, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.I_im, mul_one, zero_add]

/-- (2) 別解（複素数平面）：p を 2 以上の整数とするとき，a_n/n^p の極限は，p = 2 のとき -1/π，
p > 2 のとき 0。 -/
theorem part2 (p : ℕ) (hp : 2 ≤ p) :
    (p = 2 → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 (-1 / π))) ∧
      (2 < p → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 0)) := by
  have h := tendsto_a_div_sq_of_closed_form fun _ ↦ a_eq
  refine ⟨?_, tendsto_a_div_pow h⟩
  rintro rfl
  exact h

end Alt.Complex

end NyushiMath.OMPU.Y2025.Medicine.Problem01
