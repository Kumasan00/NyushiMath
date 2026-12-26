module

public import Mathlib
import NyushiMath.Lib.Limit
import NyushiMath.Lib.Trigonometric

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
  exact tendsto_nhds_unique h₁ (NyushiMath.tendsto_zero_of_tendsto_div (g := id)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin h)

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

/-- 0 ≤ a < 2π で cos a = 1 = cos 0 ならば a = 0（a = 2π - 0 は範囲外）。 -/
theorem eq_zero_of_cos_eq_one {a : ℝ} (ha : a ∈ Set.Ico 0 (2 * π)) (h : cos a = 1) :
    a = 0 := by
  rw [← cos_zero, NyushiMath.cos_eq_cos_iff_Icc (Set.Ico_subset_Icc_self ha)
    ⟨le_rfl, pi_pos.le⟩] at h
  exact h.resolve_right (by rw [sub_zero]; exact ha.2.ne)

/-- 0 ≤ a < 2π で cos a = 1/2 = cos(π/3) ならば，a = π/3（sin a = √3/2）または
a = 2π - π/3 = 5π/3（sin a = -√3/2）。 -/
theorem eq_of_cos_eq_half {a : ℝ} (ha : a ∈ Set.Ico 0 (2 * π)) (h : cos a = 1 / 2) :
    (a = π / 3 ∧ sin a = √3 / 2) ∨ (a = 5 * π / 3 ∧ sin a = -(√3 / 2)) := by
  rw [← cos_pi_div_three, NyushiMath.cos_eq_cos_iff_Icc (Set.Ico_subset_Icc_self ha)
    ⟨by positivity, by linarith [pi_pos]⟩, show 2 * π - π / 3 = 5 * π / 3 by ring] at h
  rcases h with rfl | rfl
  · exact Or.inl ⟨rfl, sin_pi_div_three⟩
  · exact Or.inr ⟨rfl, NyushiMath.sin_five_pi_div_three⟩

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
      · refine Or.inr (Or.inl ⟨rfl, NyushiMath.eq_of_cos_eq_of_sin_eq_Ico_zero hb
          ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_⟩)
        · rw [hcb, hsa, NyushiMath.cos_seven_pi_div_six]
        · rw [hsb, hca, NyushiMath.sin_seven_pi_div_six]
      · refine Or.inr (Or.inr ⟨rfl, NyushiMath.eq_of_cos_eq_of_sin_eq_Ico_zero hb
          ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_⟩)
        · rw [hcb, hsa, NyushiMath.cos_eleven_pi_div_six, neg_neg]
        · rw [hsb, hca, NyushiMath.sin_eleven_pi_div_six]
    · have hca : cos a = 1 := by push_cast at hL; linarith
      obtain rfl := eq_zero_of_cos_eq_one ha hca
      refine Or.inl ⟨rfl, NyushiMath.eq_of_cos_eq_of_sin_eq_Ico_zero hb
        ⟨by positivity, by linarith [pi_pos]⟩ ?_ ?_⟩
      · rw [hcb, sin_zero, NyushiMath.cos_three_pi_div_two, neg_zero]
      · rw [hsb, hca, NyushiMath.sin_three_pi_div_two]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨le_rfl, by positivity⟩, ⟨by positivity, by linarith [pi_pos]⟩,
        by rw [sin_zero, NyushiMath.cos_three_pi_div_two, add_zero], 2, two_pos, ?_⟩
      rw [cos_zero, NyushiMath.sin_three_pi_div_two]
      norm_num
    · refine ⟨⟨by positivity, by linarith [pi_pos]⟩, ⟨by positivity, by linarith [pi_pos]⟩,
        by rw [sin_pi_div_three, NyushiMath.cos_seven_pi_div_six, add_neg_cancel], 1, one_pos, ?_⟩
      rw [cos_pi_div_three, NyushiMath.sin_seven_pi_div_six]
      norm_num
    · refine ⟨⟨by positivity, by linarith [pi_pos]⟩, ⟨by positivity, by linarith [pi_pos]⟩,
        by rw [NyushiMath.sin_five_pi_div_three, NyushiMath.cos_eleven_pi_div_six,
          neg_add_cancel], 1, one_pos, ?_⟩
      rw [NyushiMath.cos_five_pi_div_three, NyushiMath.sin_eleven_pi_div_six]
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

namespace Alt.SumToProduct

/-- 和積の公式より，分子は sin(a + x) + sin(b + x + π/2)
= 2 sin(x + (a + b)/2 + π/4) cos((a - b)/2 - π/4)。 -/
theorem numerator_eq_mul (a b x : ℝ) :
    sin (a + x) + cos (b + x) =
      2 * sin (x + ((a + b) / 2 + π / 4)) * cos ((a - b) / 2 - π / 4) := by
  rw [← sin_add_pi_div_two, sin_add_sin]
  congr 3 <;> ring

/-- 商が 0 でない値に収束するならば cos((a - b)/2 - π/4) ≠ 0（0 なら分子は恒等的に 0 で，
極限は 0 になる）。 -/
theorem cos_ne_zero_of_tendsto {a b L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 L)) :
    cos ((a - b) / 2 - π / 4) ≠ 0 := by
  intro hc
  simp only [numerator_eq_mul, hc, mul_zero, zero_div] at h
  exact hL (tendsto_nhds_unique h tendsto_const_nhds)

/-- 商が 0 でない値に収束するならば，分子が 0 に収束することから sin((a + b)/2 + π/4) = 0。 -/
theorem sin_eq_zero_of_tendsto {a b L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 L)) :
    sin ((a + b) / 2 + π / 4) = 0 := by
  have h₀ := numerator_eq_mul a b 0
  rw [add_zero, add_zero, zero_add, sum_eq_zero_of_tendsto h] at h₀
  simpa using (mul_eq_zero.1 h₀.symm).resolve_right (cos_ne_zero_of_tendsto hL h)

/-- 0 ≤ a < 2π，0 ≤ b < 2π で sin((a + b)/2 + π/4) = 0 ならば，(a + b)/2 + π/4 = π，2π，
すなわち a + b = 3π/2，7π/2。 -/
theorem add_eq_of_sin_eq_zero {a b : ℝ} (ha : a ∈ Set.Ico 0 (2 * π)) (hb : b ∈ Set.Ico 0 (2 * π))
    (h : sin ((a + b) / 2 + π / 4) = 0) : a + b = 3 * π / 2 ∨ a + b = 7 * π / 2 := by
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
  have h₀ : 0 < n := by
    have : (0 : ℝ) < n := pos_of_mul_pos_left (by rw [hn]; linarith [ha.1, hb.1, pi_pos]) pi_pos.le
    exact_mod_cast this
  have h₃ : n < 3 := by
    have : (n : ℝ) < 3 :=
      lt_of_mul_lt_mul_right (by rw [hn]; linarith [ha.2, hb.2, pi_pos]) pi_pos.le
    exact_mod_cast this
  interval_cases n
  · left
    push_cast at hn
    linarith
  · right
    push_cast at hn
    linarith

/-- a + b = 3π/2，7π/2 のとき，cos(b + x) = -sin(a - x) なので，
分子は sin(a + x) - sin(a - x) = 2 cos a sin x。 -/
theorem numerator_eq_of_add_eq {a b : ℝ} (h : a + b = 3 * π / 2 ∨ a + b = 7 * π / 2) (x : ℝ) :
    sin (a + x) + cos (b + x) = 2 * cos a * sin x := by
  have hcos : cos (b + x) = -sin (a - x) := by
    rcases h with h | h
    · rw [show b + x = π / 2 - (a - x) + π by linarith, cos_add_pi, cos_pi_div_two_sub]
    · rw [show b + x = π / 2 - (a - x) + π + 2 * π by linarith, cos_add_two_pi, cos_add_pi,
        cos_pi_div_two_sub]
  rw [hcos, sin_add, sin_sub]
  ring

/-- a + b = 3π/2，7π/2 のとき，sin x / x → 1 より，商は 2 cos a に収束する。 -/
theorem tendsto_of_add_eq {a b : ℝ} (h : a + b = 3 * π / 2 ∨ a + b = 7 * π / 2) :
    Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 (2 * cos a)) := by
  simp only [numerator_eq_of_add_eq h, mul_div_assoc]
  simpa using tendsto_sin_div_nhdsNE_zero.const_mul (2 * cos a)

/-- 条件は，a + b = 3π/2，7π/2 かつ極限 2 cos a が正の整数であることと同値。 -/
theorem cond_iff {a b : ℝ} :
    Cond a b ↔ a ∈ Set.Ico 0 (2 * π) ∧ b ∈ Set.Ico 0 (2 * π) ∧
      (a + b = 3 * π / 2 ∨ a + b = 7 * π / 2) ∧ ∃ n : ℕ, 0 < n ∧ (n : ℝ) = 2 * cos a := by
  constructor
  · rintro ⟨ha, hb, n, hn, hlim⟩
    have hs := add_eq_of_sin_eq_zero ha hb
      (sin_eq_zero_of_tendsto (Nat.cast_ne_zero.2 hn.ne') hlim)
    exact ⟨ha, hb, hs, n, hn, tendsto_nhds_unique hlim (tendsto_of_add_eq hs)⟩
  · rintro ⟨ha, hb, hs, n, hn, hL⟩
    exact ⟨ha, hb, n, hn, hL ▸ tendsto_of_add_eq hs⟩

/-- 0 ≤ a < 2π で 2 cos a が正の整数になるのは，2 cos a = 1，2，すなわち a = 0，π/3，5π/3 のとき。 -/
theorem eq_of_two_mul_cos_eq {a : ℝ} (ha : a ∈ Set.Ico 0 (2 * π)) {n : ℕ} (hn : 0 < n)
    (h : (n : ℝ) = 2 * cos a) : a = 0 ∨ a = π / 3 ∨ a = 5 * π / 3 := by
  have hn2 : n ≤ 2 := by
    have : (n : ℝ) ≤ 2 := by linarith [cos_le_one a]
    exact_mod_cast this
  interval_cases n
  · push_cast at h
    exact Or.inr ((eq_of_cos_eq_half ha (by linarith)).imp And.left And.left)
  · push_cast at h
    exact Or.inl (eq_zero_of_cos_eq_one ha (by linarith))

/-- 別解（和積の公式）：条件を満たす (a, b) は (0, 3π/2)，(π/3, 7π/6)，(5π/3, 11π/6) の3組。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} =
      {(0, 3 * π / 2), (π / 3, 7 * π / 6), (5 * π / 3, 11 * π / 6)} := by
  have hπ := pi_pos
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, cond_iff]
  constructor
  · rintro ⟨ha, hb, hs, n, hn, hL⟩
    -- a を代入して，a + b = 3π/2，7π/2 のうち 0 ≤ b < 2π となるほうを選ぶ
    rcases eq_of_two_mul_cos_eq ha hn hL with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, by rcases hs with h | h <;> linarith [hb.2]⟩
    · exact Or.inr (Or.inl ⟨rfl, by rcases hs with h | h <;> linarith [hb.2]⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rcases hs with h | h <;> linarith [hb.1]⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl (by ring), 2, two_pos,
        by rw [cos_zero]; norm_num⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inl (by ring), 1, one_pos,
        by rw [cos_pi_div_three]; norm_num⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, Or.inr (by ring), 1, one_pos,
        by rw [NyushiMath.cos_five_pi_div_three]; norm_num⟩

end Alt.SumToProduct

end NyushiMath.Tohoku.Y2026.LateScience.Problem03
