module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem03

open Real Filter Topology

/-- 数列 {Cₙ(x)}（x は実数）の定義：C₀(x) = cos x，Cₙ(x) = Cₙ₋₁(x) cos(x/2ⁿ) (n = 1, 2, 3, …)。 -/
def IsC (C : ℕ → ℝ → ℝ) : Prop :=
  (∀ x, C 0 x = cos x) ∧ ∀ n ≥ 1, ∀ x, C n x = C (n - 1) x * cos (x / 2 ^ n)

/-- 2ⁿ⁺¹ sin(x/2ⁿ) Cₙ(x) = sin 2x（n についての帰納法。
2 sin(x/2ⁿ⁺¹) cos(x/2ⁿ⁺¹) = sin(x/2ⁿ) を用いる。分母を払った形なので，どの x でも成り立つ）。 -/
theorem two_pow_mul_sin_mul_eq {C : ℕ → ℝ → ℝ} (hC : IsC C) (n : ℕ) (x : ℝ) :
    2 ^ (n + 1) * sin (x / 2 ^ n) * C n x = sin (2 * x) := by
  induction n with
  | zero =>
    rw [hC.1, sin_two_mul]
    simp
  | succ n ih =>
    have hdouble : sin (x / 2 ^ n) = 2 * sin (x / 2 ^ (n + 1)) * cos (x / 2 ^ (n + 1)) := by
      rw [← sin_two_mul]
      congr 1
      field_simp
      ring
    rw [← ih, hdouble, hC.2 (n + 1) (by lia), Nat.add_sub_cancel]
    ring

/-- 問1 0 以上の整数 n と，どの整数 l についても x ≠ 2ⁿlπ である実数 x に対して，
Cₙ(x) = sin 2x / (2ⁿ⁺¹ sin(x/2ⁿ))。 -/
theorem part1 {C : ℕ → ℝ → ℝ} (hC : IsC C) (n : ℕ) {x : ℝ} (hx : ∀ l : ℤ, x ≠ 2 ^ n * l * π) :
    C n x = sin (2 * x) / (2 ^ (n + 1) * sin (x / 2 ^ n)) := by
  have hsin : sin (x / 2 ^ n) ≠ 0 := by
    refine sin_ne_zero_iff.2 fun l h ↦ hx l ?_
    rw [eq_div_iff (by positivity)] at h
    linarith
  rw [eq_div_iff (mul_ne_zero (by positivity) hsin), mul_comm]
  exact two_pow_mul_sin_mul_eq hC n x

/-- 漸化式をくり返し用いると，Cₙ(x) = cos x cos(x/2) ⋯ cos(x/2ⁿ) となる
（この積は {Cₙ(x)} の定義を満たす）。 -/
theorem isC_prod : IsC fun n x ↦ ∏ k ∈ Finset.range (n + 1), cos (x / 2 ^ k) := by
  refine ⟨fun x ↦ by simp, fun n hn x ↦ ?_⟩
  simp only [Finset.prod_range_succ _ n, Nat.sub_add_cancel hn]

/-- 0 < x < π/2 ならば 0 < x/2ᵏ < π/2。 -/
theorem div_two_pow_mem {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) (k : ℕ) :
    x / 2 ^ k ∈ Set.Ioo 0 (π / 2) :=
  ⟨div_pos hx.1 (by positivity),
    (div_le_self hx.1.le (one_le_pow₀ one_le_two)).trans_lt hx.2⟩

/-- 0 < x < π/2 ならば cos(x/2ᵏ) > 0。 -/
theorem cos_div_two_pow_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) (k : ℕ) :
    0 < cos (x / 2 ^ k) := by
  have h := div_two_pow_mem hx k
  exact cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩

/-- 0 < x < π/2 ならば sin(x/2ᵏ) > 0。 -/
theorem sin_div_two_pow_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) (k : ℕ) :
    0 < sin (x / 2 ^ k) := by
  have h := div_two_pow_mem hx k
  exact sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])

/-- 0 < x < π/2 ならば sin 2x > 0。 -/
theorem sin_two_mul_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < sin (2 * x) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])

/-- 問1 の式の対数：0 < x < π/2 のとき
∑_{k=0}^n log cos(x/2ᵏ) = log sin 2x - log 2ⁿ⁺¹ - log sin(x/2ⁿ)。 -/
theorem sum_log_cos_eq (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ∑ k ∈ Finset.range (n + 1), log (cos (x / 2 ^ k)) =
      log (sin (2 * x)) - log (2 ^ (n + 1)) - log (sin (x / 2 ^ n)) := by
  have hne (l : ℤ) : x ≠ 2 ^ n * l * π := fun h ↦ by
    refine (sin_div_two_pow_pos hx n).ne' (sin_eq_zero_iff.2 ⟨l, ?_⟩)
    rw [eq_div_iff (by positivity), h]
    ring
  have h := part1 isC_prod n hne
  have hs := (sin_div_two_pow_pos hx n).ne'
  rw [← log_prod fun k _ ↦ (cos_div_two_pow_pos hx k).ne', h,
    log_div (sin_two_mul_pos hx).ne' (mul_ne_zero (by positivity) hs),
    log_mul (by positivity) hs]
  ring

/-- sum_log_cos_eq の両辺を x で微分すると，0 < x < π/2 のとき
∑_{k=0}^n (1/2ᵏ) tan(x/2ᵏ) = cos(x/2ⁿ)/(2ⁿ sin(x/2ⁿ)) - 2 cos 2x/sin 2x。 -/
theorem sum_tan_eq (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ∑ k ∈ Finset.range (n + 1), 1 / 2 ^ k * tan (x / 2 ^ k) =
      cos (x / 2 ^ n) / (2 ^ n * sin (x / 2 ^ n)) - 2 * cos (2 * x) / sin (2 * x) := by
  have hdiv (k : ℕ) : HasDerivAt (fun y : ℝ ↦ y / 2 ^ k) (1 / 2 ^ k) x :=
    (hasDerivAt_id x).div_const _
  have hleft : HasDerivAt (fun y ↦ ∑ k ∈ Finset.range (n + 1), log (cos (y / 2 ^ k)))
      (∑ k ∈ Finset.range (n + 1),
        -sin (x / 2 ^ k) * (1 / 2 ^ k) / cos (x / 2 ^ k)) x :=
    HasDerivAt.fun_sum fun k _ ↦ (hdiv k).cos.log (cos_div_two_pow_pos hx k).ne'
  have hright : HasDerivAt
      (fun y ↦ log (sin (2 * y)) - log (2 ^ (n + 1)) - log (sin (y / 2 ^ n)))
      (cos (2 * x) * (2 * 1) / sin (2 * x) -
        cos (x / 2 ^ n) * (1 / 2 ^ n) / sin (x / 2 ^ n)) x :=
    ((((hasDerivAt_id x).const_mul 2).sin.log (sin_two_mul_pos hx).ne').sub_const _).sub
      ((hdiv n).sin.log (sin_div_two_pow_pos hx n).ne')
  have h := hleft.unique <| hright.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using sum_log_cos_eq n hy
  have hsum : ∑ k ∈ Finset.range (n + 1), 1 / 2 ^ k * tan (x / 2 ^ k) =
      -∑ k ∈ Finset.range (n + 1), -sin (x / 2 ^ k) * (1 / 2 ^ k) / cos (x / 2 ^ k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tan_eq_sin_div_cos]
    ring
  have := (sin_div_two_pow_pos hx n).ne'
  have := (sin_two_mul_pos hx).ne'
  rw [hsum, h]
  field_simp
  ring

/-- π/8 は 0 < x < π/2 の範囲にある。 -/
theorem pi_div_eight_mem : π / 8 ∈ Set.Ioo 0 (π / 2) :=
  ⟨by positivity, by linarith [pi_pos]⟩

/-- π/2ᵏ⁺³ = (π/8)/2ᵏ。 -/
theorem pi_div_two_pow_eq (k : ℕ) : π / 2 ^ (k + 3) = π / 8 / 2 ^ k := by
  rw [div_div, pow_add]
  norm_num [mul_comm]

/-- n → ∞ のとき (π/8)/2ⁿ → 0。 -/
theorem tendsto_angle : Tendsto (fun n : ℕ ↦ π / 8 / 2 ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- sin θ/θ → 1 (θ → 0) より，n → ∞ のとき 1/(2ⁿ sin((π/8)/2ⁿ)) → 8/π。 -/
theorem tendsto_one_div_two_pow_mul_sin :
    Tendsto (fun n : ℕ ↦ 1 / (2 ^ n * sin (π / 8 / 2 ^ n))) atTop (𝓝 (8 / π)) := by
  have hsinc : Tendsto (fun n : ℕ ↦ sinc (π / 8 / 2 ^ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp tendsto_angle
  have h := (tendsto_const_nhds (x := 8 / π)).div hsinc one_ne_zero
  rw [div_one] at h
  refine h.congr fun n ↦ ?_
  have := (sin_div_two_pow_pos pi_div_eight_mem n).ne'
  have := pi_pos.ne'
  rw [Pi.div_apply, sinc_of_ne_zero (div_two_pow_mem pi_div_eight_mem n).1.ne']
  field_simp

/-- sum_tan_eq の右辺で x = π/8 とした式の極限：n → ∞ のとき
cos((π/8)/2ⁿ)/(2ⁿ sin((π/8)/2ⁿ)) - 2 cos(π/4)/sin(π/4) → 8/π - 2。 -/
theorem tendsto_sum_tan_formula :
    Tendsto (fun n : ℕ ↦ cos (π / 8 / 2 ^ n) / (2 ^ n * sin (π / 8 / 2 ^ n)) -
      2 * cos (2 * (π / 8)) / sin (2 * (π / 8))) atTop (𝓝 (8 / π - 2)) := by
  have hcos : Tendsto (fun n : ℕ ↦ cos (π / 8 / 2 ^ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp tendsto_angle
  have hquarter : 2 * cos (2 * (π / 8)) / sin (2 * (π / 8)) = 2 := by
    rw [show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four, sin_pi_div_four]
    exact mul_div_cancel_right₀ _ (by positivity)
  have h := (hcos.mul tendsto_one_div_two_pow_mul_sin).sub_const 2
  rw [one_mul] at h
  rw [hquarter]
  exact h.congr fun n ↦ by rw [mul_one_div]

/-- 問2 n → ∞ のとき ∑_{k=0}^n (1/2ᵏ) tan(π/2ᵏ⁺³) → 8/π - 2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), 1 / 2 ^ k * tan (π / 2 ^ (k + 3)))
      atTop (𝓝 (8 / π - 2)) := by
  refine tendsto_sum_tan_formula.congr fun n ↦ ?_
  rw [← sum_tan_eq n pi_div_eight_mem]
  simp only [pi_div_two_pow_eq]

/-- (tan x - x)' = 1/cos² x - 1 = tan² x より，0 < x < π/2 のとき
{(1/2ᵏ) tan(x/2ᵏ) - x/4ᵏ}' = (1/4ᵏ) tan²(x/2ᵏ)。 -/
theorem hasDerivAt_tan_sub (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    HasDerivAt (fun y ↦ 1 / 2 ^ k * tan (y / 2 ^ k) - y * (1 / 4 ^ k))
      (1 / 4 ^ k * tan (x / 2 ^ k) ^ 2) x := by
  have hc := (cos_div_two_pow_pos hx k).ne'
  have h := (((hasDerivAt_tan hc).comp x ((hasDerivAt_id x).div_const (2 ^ k))).const_mul
    (1 / 2 ^ k)).sub ((hasDerivAt_id x).mul_const (1 / 4 ^ k))
  refine h.congr_deriv ?_
  rw [tan_eq_sin_div_cos, div_pow, sin_sq, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by
    rw [← mul_pow]; norm_num]
  field_simp

/-- 0 < x < π/2 のとき {cos(x/2ⁿ)/(2ⁿ sin(x/2ⁿ))}' = -1/(4ⁿ sin²(x/2ⁿ))。 -/
theorem hasDerivAt_cos_div_sin (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    HasDerivAt (fun y ↦ cos (y / 2 ^ n) / (2 ^ n * sin (y / 2 ^ n)))
      (-(1 / (4 ^ n * sin (x / 2 ^ n) ^ 2))) x := by
  have hs := (sin_div_two_pow_pos hx n).ne'
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / 2 ^ n) (1 / 2 ^ n) x := (hasDerivAt_id x).div_const _
  refine (hdiv.cos.div (hdiv.sin.const_mul (2 ^ n))
    (mul_ne_zero (by positivity) hs)).congr_deriv ?_
  rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  field_simp
  linear_combination -sin_sq_add_cos_sq (x / 2 ^ n)

/-- 0 < x < π/2 のとき (2 cos 2x/sin 2x)' = -4/sin² 2x。 -/
theorem hasDerivAt_two_mul_cos_div_sin {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    HasDerivAt (fun y ↦ 2 * cos (2 * y) / sin (2 * y)) (-(4 / sin (2 * x) ^ 2)) x := by
  have hs := (sin_two_mul_pos hx).ne'
  have hmul : HasDerivAt (fun y : ℝ ↦ 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
  refine ((hmul.cos.const_mul 2).div hmul.sin hs).congr_deriv ?_
  field_simp
  linear_combination -4 * sin_sq_add_cos_sq (2 * x)

/-- sum_tan_eq の両辺から ∑ x/4ᵏ を引いて x で微分すると，0 < x < π/2 のとき
∑_{k=0}^n (1/4ᵏ) tan²(x/2ᵏ) = 4/sin² 2x - 1/(4ⁿ sin²(x/2ⁿ)) - ∑_{k=0}^n 1/4ᵏ。 -/
theorem sum_tan_sq_eq (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k * tan (x / 2 ^ k) ^ 2 =
      4 / sin (2 * x) ^ 2 - 1 / (4 ^ n * sin (x / 2 ^ n) ^ 2) -
        ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k := by
  have hleft := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ ↦ hasDerivAt_tan_sub k hx
  have hright := ((hasDerivAt_cos_div_sin n hx).sub (hasDerivAt_two_mul_cos_div_sin hx)).sub
    ((hasDerivAt_id x).mul_const (∑ k ∈ Finset.range (n + 1), 1 / (4 : ℝ) ^ k))
  have h := hleft.unique <| hright.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [Finset.sum_sub_distrib, sum_tan_eq n hy, ← Finset.mul_sum]
    rfl
  rw [h]
  ring

/-- 等比数列の和：n → ∞ のとき ∑_{k=0}^n 1/4ᵏ → 4/3。 -/
theorem tendsto_sum_one_div_four_pow :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), 1 / (4 : ℝ) ^ k) atTop (𝓝 (4 / 3)) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rw [show (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] at h
  exact h.congr fun n ↦ by simp only [Function.comp_apply, one_div_pow]

/-- sum_tan_sq_eq の右辺で x = π/8 とした式の極限：n → ∞ のとき
4/sin²(π/4) - 1/(4ⁿ sin²((π/8)/2ⁿ)) - ∑_{k=0}^n 1/4ᵏ → 8 - 64/π² - 4/3 = 20/3 - 64/π²。 -/
theorem tendsto_sum_tan_sq_formula :
    Tendsto (fun n : ℕ ↦ 4 / sin (2 * (π / 8)) ^ 2 - 1 / (4 ^ n * sin (π / 8 / 2 ^ n) ^ 2) -
      ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k) atTop (𝓝 (20 / 3 - 64 / π ^ 2)) := by
  have hquarter : 4 / sin (2 * (π / 8)) ^ 2 = 8 := by
    rw [show 2 * (π / 8) = π / 4 by ring, sin_pi_div_four, div_pow, sq_sqrt zero_le_two]
    norm_num
  have h := ((tendsto_one_div_two_pow_mul_sin.pow 2).const_sub 8).sub
    tendsto_sum_one_div_four_pow
  rw [show 8 - (8 / π) ^ 2 - 4 / 3 = 20 / 3 - 64 / π ^ 2 by ring] at h
  rw [hquarter]
  refine h.congr fun n ↦ ?_
  rw [div_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- 問3 n → ∞ のとき ∑_{k=0}^n (1/4ᵏ) tan²(π/2ᵏ⁺³) → 20/3 - 64/π²。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k * tan (π / 2 ^ (k + 3)) ^ 2)
      atTop (𝓝 (20 / 3 - 64 / π ^ 2)) := by
  refine tendsto_sum_tan_sq_formula.congr fun n ↦ ?_
  rw [← sum_tan_sq_eq n pi_div_eight_mem]
  simp only [pi_div_two_pow_eq]

namespace Alt.Telescoping

/-- sin 2φ ≠ 0 のとき tan φ = cos φ/sin φ - 2 cos 2φ/sin 2φ
（cos 2φ = cos² φ - sin² φ，sin 2φ = 2 sin φ cos φ）。 -/
theorem tan_eq_sub {φ : ℝ} (hs : sin φ ≠ 0) (hc : cos φ ≠ 0) :
    tan φ = cos φ / sin φ - 2 * cos (2 * φ) / sin (2 * φ) := by
  rw [tan_eq_sin_div_cos, sin_two_mul, cos_two_mul']
  field_simp
  ring

/-- sin 2φ ≠ 0 のとき tan² φ = 4/sin² 2φ - 1/sin² φ - 1
（4/sin² 2φ = 1/(sin² φ cos² φ) = 1/sin² φ + 1/cos² φ）。 -/
theorem tan_sq_eq_sub {φ : ℝ} (hs : sin φ ≠ 0) (hc : cos φ ≠ 0) :
    tan φ ^ 2 = 4 / sin (2 * φ) ^ 2 - 1 / sin φ ^ 2 - 1 := by
  rw [tan_eq_sin_div_cos, sin_two_mul]
  field_simp
  linear_combination 4 * (sin φ ^ 2 + 1) * sin_sq_add_cos_sq φ

/-- 2 · x/2ᵏ⁺¹ = x/2ᵏ。 -/
theorem two_mul_div_two_pow_succ (x : ℝ) (k : ℕ) : 2 * (x / 2 ^ (k + 1)) = x / 2 ^ k := by
  rw [pow_succ]
  field_simp

/-- tan_eq_sub を φ = x/2ᵏ として足し合わせると，途中の項が打ち消し合い，0 < x < π/2 のとき
∑_{k=0}^n (1/2ᵏ) tan(x/2ᵏ) = cos(x/2ⁿ)/(2ⁿ sin(x/2ⁿ)) - 2 cos 2x/sin 2x。 -/
theorem sum_tan_eq (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ∑ k ∈ Finset.range (n + 1), 1 / 2 ^ k * tan (x / 2 ^ k) =
      cos (x / 2 ^ n) / (2 ^ n * sin (x / 2 ^ n)) - 2 * cos (2 * x) / sin (2 * x) := by
  have key (k : ℕ) := tan_eq_sub (sin_div_two_pow_pos hx k).ne' (cos_div_two_pow_pos hx k).ne'
  induction n with
  | zero => simpa using key 0
  | succ n ih =>
    have := (sin_div_two_pow_pos hx n).ne'
    have := (sin_div_two_pow_pos hx (n + 1)).ne'
    rw [Finset.sum_range_succ, ih, key (n + 1), two_mul_div_two_pow_succ, pow_succ]
    field_simp
    ring

/-- tan_sq_eq_sub を φ = x/2ᵏ として足し合わせると，途中の項が打ち消し合い，0 < x < π/2 のとき
∑_{k=0}^n (1/4ᵏ) tan²(x/2ᵏ) = 4/sin² 2x - 1/(4ⁿ sin²(x/2ⁿ)) - ∑_{k=0}^n 1/4ᵏ。 -/
theorem sum_tan_sq_eq (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k * tan (x / 2 ^ k) ^ 2 =
      4 / sin (2 * x) ^ 2 - 1 / (4 ^ n * sin (x / 2 ^ n) ^ 2) -
        ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k := by
  have key (k : ℕ) := tan_sq_eq_sub (sin_div_two_pow_pos hx k).ne' (cos_div_two_pow_pos hx k).ne'
  induction n with
  | zero => simpa using key 0
  | succ n ih =>
    have := (sin_div_two_pow_pos hx n).ne'
    have := (sin_div_two_pow_pos hx (n + 1)).ne'
    rw [Finset.sum_range_succ, ih, key (n + 1), two_mul_div_two_pow_succ,
      Finset.sum_range_succ _ (n + 1), pow_succ (4 : ℝ) n]
    field_simp
    ring

/-- 問2 別解（望遠鏡和）：n → ∞ のとき ∑_{k=0}^n (1/2ᵏ) tan(π/2ᵏ⁺³) → 8/π - 2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), 1 / 2 ^ k * tan (π / 2 ^ (k + 3)))
      atTop (𝓝 (8 / π - 2)) := by
  refine tendsto_sum_tan_formula.congr fun n ↦ ?_
  rw [← sum_tan_eq n pi_div_eight_mem]
  simp only [pi_div_two_pow_eq]

/-- 問3 別解（望遠鏡和）：n → ∞ のとき ∑_{k=0}^n (1/4ᵏ) tan²(π/2ᵏ⁺³) → 20/3 - 64/π²。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k * tan (π / 2 ^ (k + 3)) ^ 2)
      atTop (𝓝 (20 / 3 - 64 / π ^ 2)) := by
  refine tendsto_sum_tan_sq_formula.congr fun n ↦ ?_
  rw [← sum_tan_sq_eq n pi_div_eight_mem]
  simp only [pi_div_two_pow_eq]

end Alt.Telescoping

end NyushiMath.NMS.Y2026.LateMedicine.Problem03
