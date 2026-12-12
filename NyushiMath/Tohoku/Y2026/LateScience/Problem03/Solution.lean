module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem03

open Filter Topology Real

/-- 加法定理より，分子は sin(a + x) + cos(b + x) = (sin a + cos b) cos x + (cos a - sin b) sin x。 -/
theorem numerator_eq (a b x : ℝ) :
    sin (a + x) + cos (b + x) = (sin a + cos b) * cos x + (cos a - sin b) * sin x := by
  rw [sin_add, cos_add]; ring

/-- 商が収束するならば，分子 = 商 × x は 0 に収束するので，sin a + cos b = 0。 -/
theorem sum_eq_zero_of_tendsto {a b L : ℝ}
    (h : Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 L)) :
    sin a + cos b = 0 := by
  have h₁ : Tendsto (fun x ↦ sin (a + x) + cos (b + x)) (𝓝[≠] 0) (𝓝 (sin a + cos b)) := by
    have : Continuous (fun x ↦ sin (a + x) + cos (b + x)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x * x) (𝓝[≠] 0) (𝓝 (L * 0)) :=
    h.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have h₃ : Tendsto (fun x ↦ sin (a + x) + cos (b + x)) (𝓝[≠] 0) (𝓝 (L * 0)) := by
    refine h₂.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_mul_cancel₀ _ hx
  rw [mul_zero] at h₃
  exact tendsto_nhds_unique h₁ h₃

/-- sin a + cos b = 0 ならば，sin x / x → 1 より，商は cos a - sin b に収束する。 -/
theorem tendsto_of_sum_eq_zero {a b : ℝ} (h : sin a + cos b = 0) :
    Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 (cos a - sin b)) := by
  have : (fun x ↦ (sin (a + x) + cos (b + x)) / x) = fun x ↦ (cos a - sin b) * (sin x / x) := by
    funext x
    rw [numerator_eq, h]
    ring
  rw [this]
  simpa using tendsto_sin_div_nhdsNE_zero.const_mul (cos a - sin b)

/-- sin a + cos b = 0 のとき sin² b = cos² a なので sin b = ±cos a。極限 cos a - sin b が正ならば
sin b = -cos a。 -/
theorem sin_eq_neg_cos {a b : ℝ} (h : sin a + cos b = 0) (hL : 0 < cos a - sin b) :
    sin b = -cos a := by
  have h₁ : sin b ^ 2 = cos a ^ 2 := by
    linear_combination sin_sq_add_cos_sq b - sin_sq_add_cos_sq a - (cos b - sin a) * h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h₁ with h₂ | h₂
  · linarith
  · exact h₂

/-- 0 ≤ a < 2π，0 ≤ c < 2π で cos，sin の値がともに等しければ a = c。 -/
theorem eq_of_cos_eq_of_sin_eq {a c : ℝ} (ha : a ∈ Set.Ico 0 (2 * π))
    (hc : c ∈ Set.Ico 0 (2 * π)) (hcos : cos a = cos c) (hsin : sin a = sin c) : a = c := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hc₀, hc₁⟩ := hc
  have h₁ : (k : ℝ) < 1 := by
    by_contra h
    push Not at h
    nlinarith [pi_pos]
  have h₂ : (-1 : ℝ) < k := by
    by_contra h
    push Not at h
    nlinarith [pi_pos]
  have : k = 0 := by
    have : k < 1 := by exact_mod_cast h₁
    have : -1 < k := by exact_mod_cast h₂
    omega
  subst this
  simp at hk
  linarith

/-- cos(3π/2) = 0，sin(3π/2) = -1。 -/
theorem cos_sin_three_pi_div_two : cos (3 * π / 2) = 0 ∧ sin (3 * π / 2) = -1 := by
  have : 3 * π / 2 = π / 2 + π := by ring
  rw [this, cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two]
  simp

/-- cos(7π/6) = -√3/2，sin(7π/6) = -1/2。 -/
theorem cos_sin_seven_pi_div_six : cos (7 * π / 6) = -(√3 / 2) ∧ sin (7 * π / 6) = -(1 / 2) := by
  have : 7 * π / 6 = π / 6 + π := by ring
  rw [this, cos_add_pi, sin_add_pi, cos_pi_div_six, sin_pi_div_six]
  simp

/-- cos(5π/3) = 1/2，sin(5π/3) = -√3/2。 -/
theorem cos_sin_five_pi_div_three : cos (5 * π / 3) = 1 / 2 ∧ sin (5 * π / 3) = -(√3 / 2) := by
  have : 5 * π / 3 = -(π / 3) + 2 * π := by ring
  rw [this, cos_add_two_pi, sin_add_two_pi, cos_neg, sin_neg, cos_pi_div_three, sin_pi_div_three]
  simp

/-- cos(11π/6) = √3/2，sin(11π/6) = -1/2。 -/
theorem cos_sin_eleven_pi_div_six : cos (11 * π / 6) = √3 / 2 ∧ sin (11 * π / 6) = -(1 / 2) := by
  have : 11 * π / 6 = -(π / 6) + 2 * π := by ring
  rw [this, cos_add_two_pi, sin_add_two_pi, cos_neg, sin_neg, cos_pi_div_six, sin_pi_div_six]
  simp

/-- 0 ≤ a < 2π で cos a = 1 ならば a = 0。 -/
theorem eq_zero_of_cos_eq_one {a : ℝ} (ha : a ∈ Set.Ico 0 (2 * π)) (h : cos a = 1) :
    a = 0 := by
  have hs : sin a = 0 := by
    have : sin a ^ 2 = 0 := by linear_combination sin_sq_add_cos_sq a - (cos a + 1) * h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact eq_of_cos_eq_of_sin_eq ha ⟨le_rfl, by positivity⟩ (by rw [h, cos_zero])
    (by rw [hs, sin_zero])

/-- 0 ≤ a < 2π で cos a = 1/2 ならば，a = π/3（sin a = √3/2）または a = 5π/3（sin a = -√3/2）。 -/
theorem eq_of_cos_eq_half {a : ℝ} (ha : a ∈ Set.Ico 0 (2 * π)) (h : cos a = 1 / 2) :
    (a = π / 3 ∧ sin a = √3 / 2) ∨ (a = 5 * π / 3 ∧ sin a = -(√3 / 2)) := by
  have hs : sin a ^ 2 = (√3 / 2) ^ 2 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linear_combination sin_sq_add_cos_sq a - (cos a + 1 / 2) * h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with hs | hs
  · exact Or.inl ⟨eq_of_cos_eq_of_sin_eq ha ⟨by positivity, by linarith [pi_pos]⟩
      (by rw [h, cos_pi_div_three]) (by rw [hs, sin_pi_div_three]), hs⟩
  · exact Or.inr ⟨eq_of_cos_eq_of_sin_eq ha ⟨by positivity, by linarith [pi_pos]⟩
      (by rw [h, cos_sin_five_pi_div_three.1]) (by rw [hs, cos_sin_five_pi_div_three.2]), hs⟩

/-- 条件：0 ≤ a < 2π，0 ≤ b < 2π で，x → 0 のとき (sin(a + x) + cos(b + x))/x が正の整数に
収束する。 -/
def Cond (a b : ℝ) : Prop :=
  a ∈ Set.Ico 0 (2 * π) ∧ b ∈ Set.Ico 0 (2 * π) ∧
    ∃ n : ℕ, 0 < n ∧
      Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 (n : ℝ))

/-- 条件は，sin a + cos b = 0 かつ極限 cos a - sin b が正の整数であることと同値。 -/
theorem cond_iff {a b : ℝ} :
    Cond a b ↔ a ∈ Set.Ico 0 (2 * π) ∧ b ∈ Set.Ico 0 (2 * π) ∧ sin a + cos b = 0 ∧
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) = cos a - sin b := by
  constructor
  · rintro ⟨ha, hb, n, hn, hlim⟩
    have hs := sum_eq_zero_of_tendsto hlim
    exact ⟨ha, hb, hs, n, hn, tendsto_nhds_unique hlim (tendsto_of_sum_eq_zero hs)⟩
  · rintro ⟨ha, hb, hs, n, hn, hL⟩
    exact ⟨ha, hb, n, hn, hL ▸ tendsto_of_sum_eq_zero hs⟩

/-- sin a + cos b = 0 かつ cos a - sin b が正の整数となる (a, b) は (0, 3π/2)，(π/3, 7π/6)，
(5π/3, 11π/6)。極限は 2cos a ≤ 2 なので 1 か 2。 -/
theorem solve {a b : ℝ} :
    (a ∈ Set.Ico 0 (2 * π) ∧ b ∈ Set.Ico 0 (2 * π) ∧ sin a + cos b = 0 ∧
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) = cos a - sin b) ↔
      (a, b) = (0, 3 * π / 2) ∨ (a, b) = (π / 3, 7 * π / 6) ∨
        (a, b) = (5 * π / 3, 11 * π / 6) := by
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hs, n, hn, hL⟩
    have hsb := sin_eq_neg_cos hs (by rw [← hL]; exact_mod_cast hn)
    have hcb : cos b = -sin a := by linarith
    have hn2 : n ≤ 2 := by
      have : (n : ℝ) ≤ 2 := by rw [hL, hsb]; linarith [cos_le_one a]
      exact_mod_cast this
    interval_cases n
    · have hca : cos a = 1 / 2 := by push_cast at hL; linarith
      rcases eq_of_cos_eq_half ha hca with ⟨rfl, hsa⟩ | ⟨rfl, hsa⟩
      · refine Or.inr (Or.inl ⟨rfl, eq_of_cos_eq_of_sin_eq hb
          ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_⟩)
        · rw [hcb, hsa, cos_sin_seven_pi_div_six.1]
        · rw [hsb, hca, cos_sin_seven_pi_div_six.2]
      · refine Or.inr (Or.inr ⟨rfl, eq_of_cos_eq_of_sin_eq hb
          ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_⟩)
        · rw [hcb, hsa, cos_sin_eleven_pi_div_six.1, neg_neg]
        · rw [hsb, hca, cos_sin_eleven_pi_div_six.2]
    · have hca : cos a = 1 := by push_cast at hL; linarith
      obtain rfl := eq_zero_of_cos_eq_one ha hca
      refine Or.inl ⟨rfl, eq_of_cos_eq_of_sin_eq hb ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_⟩
      · rw [hcb, sin_zero, cos_sin_three_pi_div_two.1, neg_zero]
      · rw [hsb, hca, cos_sin_three_pi_div_two.2]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨le_rfl, by positivity⟩, ⟨by positivity, by linarith [pi_pos]⟩,
        by rw [sin_zero, cos_sin_three_pi_div_two.1, add_zero], 2, two_pos, ?_⟩
      rw [cos_zero, cos_sin_three_pi_div_two.2]
      norm_num
    · refine ⟨⟨by positivity, by linarith [pi_pos]⟩, ⟨by positivity, by linarith [pi_pos]⟩,
        by rw [sin_pi_div_three, cos_sin_seven_pi_div_six.1, add_neg_cancel], 1, one_pos, ?_⟩
      rw [cos_pi_div_three, cos_sin_seven_pi_div_six.2]
      norm_num
    · refine ⟨⟨by positivity, by linarith [pi_pos]⟩, ⟨by positivity, by linarith [pi_pos]⟩,
        by rw [cos_sin_five_pi_div_three.2, cos_sin_eleven_pi_div_six.1, neg_add_cancel], 1,
        one_pos, ?_⟩
      rw [cos_sin_five_pi_div_three.1, cos_sin_eleven_pi_div_six.2]
      norm_num

/-- 条件を満たす (a, b) は (0, 3π/2)，(π/3, 7π/6)，(5π/3, 11π/6) の3組。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} =
      {(0, 3 * π / 2), (π / 3, 7 * π / 6), (5 * π / 3, 11 * π / 6)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact cond_iff.trans solve

namespace Alt.Deriv

/-- 別解（微分係数の定義）：sin a + cos b = 0 ならば，分子 f(x) = sin(a + x) + cos(b + x) は
f(0) = 0 を満たすので，商は f'(0) = cos a - sin b に収束する。 -/
theorem tendsto_of_sum_eq_zero {a b : ℝ} (h : sin a + cos b = 0) :
    Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 (cos a - sin b)) := by
  have hd : HasDerivAt (fun x ↦ sin (a + x) + cos (b + x)) (cos a - sin b) 0 := by
    have h₁ := ((hasDerivAt_id (0 : ℝ)).const_add a).sin
    have h₂ := ((hasDerivAt_id (0 : ℝ)).const_add b).cos
    have h₃ := h₁.add h₂
    simp only [id, add_zero, mul_one] at h₃
    rw [sub_eq_add_neg]
    exact h₃
  have := hasDerivAt_iff_tendsto_slope_zero.1 hd
  refine this.congr fun x ↦ ?_
  simp only [zero_add, add_zero, h, sub_zero, smul_eq_mul]
  rw [inv_mul_eq_div]

/-- 条件は，sin a + cos b = 0 かつ極限 cos a - sin b が正の整数であることと同値（極限は微分係数の
定義で求める）。 -/
theorem cond_iff {a b : ℝ} :
    Cond a b ↔ a ∈ Set.Ico 0 (2 * π) ∧ b ∈ Set.Ico 0 (2 * π) ∧ sin a + cos b = 0 ∧
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) = cos a - sin b := by
  constructor
  · rintro ⟨ha, hb, n, hn, hlim⟩
    have hs := sum_eq_zero_of_tendsto hlim
    exact ⟨ha, hb, hs, n, hn, tendsto_nhds_unique hlim (tendsto_of_sum_eq_zero hs)⟩
  · rintro ⟨ha, hb, hs, n, hn, hL⟩
    exact ⟨ha, hb, n, hn, hL ▸ tendsto_of_sum_eq_zero hs⟩

/-- 別解（微分係数の定義）：条件を満たす (a, b) は (0, 3π/2)，(π/3, 7π/6)，(5π/3, 11π/6) の3組。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} =
      {(0, 3 * π / 2), (π / 3, 7 * π / 6), (5 * π / 3, 11 * π / 6)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact cond_iff.trans solve

end Alt.Deriv

end NyushiMath.Tohoku.Y2026.LateScience.Problem03
