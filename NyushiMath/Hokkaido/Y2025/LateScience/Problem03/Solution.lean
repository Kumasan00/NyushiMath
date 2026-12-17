module

public import Mathlib

/-!
# 北海道大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem03

open Real

/-- 0 < θ < π/2 なら tan θ > 0。 -/
theorem tan_pos_of_mem {θ : ℝ} (h : θ ∈ Set.Ioo 0 (π / 2)) : 0 < tan θ :=
  tan_pos_of_pos_of_lt_pi_div_two h.1 h.2

/-- 0 < θ < π/2 なら -π/2 < θ < π/2（tan が単射な範囲）。 -/
theorem mem_Ioo_neg_of_mem {θ : ℝ} (h : θ ∈ Set.Ioo 0 (π / 2)) :
    θ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
  ⟨by linarith [h.1, pi_pos], h.2⟩

/-- 相加平均・相乗平均の関係：u > 0 のとき u³ + 27/u³ ≥ 6√3，等号は u = √3 のときに限る。 -/
theorem six_sqrt_three_le {u : ℝ} (hu : 0 < u) :
    6 * √3 ≤ u ^ 3 + 27 / u ^ 3 ∧ (u ^ 3 + 27 / u ^ 3 = 6 * √3 → u = √3) := by
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  -- u³ + 27/u³ - 6√3 = (u³ - 3√3)²/u³
  have key : u ^ 3 + 27 / u ^ 3 - 6 * √3 = (u ^ 3 - 3 * √3) ^ 2 / u ^ 3 := by
    field_simp
    linear_combination (-9) * h3
  refine ⟨?_, fun h ↦ ?_⟩
  · have := div_nonneg (sq_nonneg (u ^ 3 - 3 * √3)) hu3.le
    linarith
  · have h0 : (u ^ 3 - 3 * √3) ^ 2 / u ^ 3 = 0 := by rw [← key]; linarith
    have hsq : u ^ 3 - 3 * √3 = 0 := by
      rcases div_eq_zero_iff.1 h0 with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      · exact absurd h hu3.ne'
    have hs : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
    exact (pow_left_inj₀ hu.le (sqrt_nonneg 3) (by norm_num : 3 ≠ 0)).1 (by linarith)

/-- u > 0 が x⁶ + mx³ + 27 = 0 の解なら m = -(u³ + 27/u³)。 -/
theorem eq_neg_add_of_root {m u : ℝ} (hu : 0 < u) (h : u ^ 6 + m * u ^ 3 + 27 = 0) :
    m = -(u ^ 3 + 27 / u ^ 3) := by
  have hu3 : u ^ 3 ≠ 0 := (pow_pos hu 3).ne'
  field_simp
  linear_combination h

/-- 設定：0 < α < π/2，0 < β < π/2 で，tan α と 3 tan β が方程式 x⁶ + mx³ + 27 = 0 の解。 -/
def Setting (m α β : ℝ) : Prop :=
  α ∈ Set.Ioo 0 (π / 2) ∧ β ∈ Set.Ioo 0 (π / 2) ∧
    tan α ^ 6 + m * tan α ^ 3 + 27 = 0 ∧ (3 * tan β) ^ 6 + m * (3 * tan β) ^ 3 + 27 = 0

/-- 0 < θ < π/2，tan θ = √3 なら θ = π/3。 -/
theorem eq_pi_div_three {θ : ℝ} (h : θ ∈ Set.Ioo 0 (π / 2)) (ht : tan θ = √3) : θ = π / 3 :=
  injOn_tan (mem_Ioo_neg_of_mem h) (mem_Ioo_neg_of_mem ⟨by positivity, by linarith [pi_pos]⟩)
    (ht.trans tan_pi_div_three.symm)

/-- 0 < θ < π/2，tan θ = 1/√3 なら θ = π/6。 -/
theorem eq_pi_div_six {θ : ℝ} (h : θ ∈ Set.Ioo 0 (π / 2)) (ht : tan θ = 1 / √3) : θ = π / 6 :=
  injOn_tan (mem_Ioo_neg_of_mem h) (mem_Ioo_neg_of_mem ⟨by positivity, by linarith [pi_pos]⟩)
    (ht.trans tan_pi_div_six.symm)

/-- 解と係数の関係：a ≠ b がともに X² + mX + 27 = 0 の解なら ab = 27。 -/
theorem mul_eq_of_ne {m a b : ℝ} (hne : a ≠ b) (ha : a ^ 2 + m * a + 27 = 0)
    (hb : b ^ 2 + m * b + 27 = 0) : a * b = 27 := by
  -- 2式の差は (a - b)(a + b + m) = 0
  have hm : a + b + m = 0 := by
    have : (a - b) * (a + b + m) = 0 := by linear_combination ha - hb
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  linear_combination a * hm - ha

/-- tan α ≠ 3 tan β のとき，tan³α と (3 tan β)³ は X² + mX + 27 = 0 の異なる2解なので，
tan α tan β = 1。 -/
theorem tan_mul_tan_eq_one {m α β : ℝ} (h : Setting m α β) (hne : tan α ≠ 3 * tan β) :
    tan α * tan β = 1 := by
  obtain ⟨hα, hβ, hu, hv⟩ := h
  have hu0 := tan_pos_of_mem hα
  have hv0 : 0 < 3 * tan β := mul_pos three_pos (tan_pos_of_mem hβ)
  have hne3 : tan α ^ 3 ≠ (3 * tan β) ^ 3 := fun h ↦
    hne ((pow_left_inj₀ hu0.le hv0.le (by norm_num)).1 h)
  have h27 := mul_eq_of_ne hne3 (m := m) (by linear_combination hu) (by linear_combination hv)
  -- (tan α・3 tan β)³ = 27 = 3³ より tan α・3 tan β = 3
  have h3 : tan α * (3 * tan β) = 3 :=
    (pow_left_inj₀ (mul_pos hu0 hv0).le (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : 3 ≠ 0)).1
      (by rw [mul_pow, h27]; norm_num)
  linarith

/-- 0 < α < π/2，0 < β < π/2，tan α tan β = 1 なら α + β = π/2。 -/
theorem add_eq_of_tan_mul_tan {α β : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2))
    (hβ : β ∈ Set.Ioo 0 (π / 2)) (h : tan α * tan β = 1) : α + β = π / 2 := by
  -- tan β = 1/tan α = tan(π/2 - α)
  have ht : tan β = tan (π / 2 - α) := by
    rw [tan_pi_div_two_sub, eq_inv_of_mul_eq_one_right h]
  have := injOn_tan (mem_Ioo_neg_of_mem hβ)
    (mem_Ioo_neg_of_mem ⟨by linarith [hα.2], by linarith [hα.1]⟩) ht
  linarith

/-- 0 < α < π/2 のとき，tan α = 3 tan(π/2 - α) となるのは α = π/3 のときに限る。 -/
theorem tan_eq_three_mul_tan_iff {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) :
    tan α = 3 * tan (π / 2 - α) ↔ α = π / 3 := by
  have hu := tan_pos_of_mem hα
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [tan_pi_div_two_sub]
  constructor
  · intro h
    -- tan²α = 3 より tan α = √3
    have hsq : tan α ^ 2 = √3 ^ 2 := by
      rw [h3]; field_simp at h; linear_combination h
    exact eq_pi_div_three hα ((pow_left_inj₀ hu.le (sqrt_nonneg 3) (by norm_num)).1 hsq)
  · rintro rfl
    rw [tan_pi_div_three]
    field_simp
    linear_combination h3

/-- 0 < α < π/2 のとき 0 < 2 sin²α < 2。 -/
theorem two_mul_sin_sq_mem {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) :
    2 * sin α ^ 2 ∈ Set.Ioo 0 2 := by
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  have hc : 0 < cos α := cos_pos_of_mem_Ioo (mem_Ioo_neg_of_mem hα)
  constructor <;> nlinarith [sin_sq_add_cos_sq α]

/-- 0 < α < π/2，α ≠ π/3 なら 2 sin²α ≠ 3/2（2 sin²α は単調増加で，α = π/3 のとき 3/2）。 -/
theorem two_mul_sin_sq_ne {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) (hne : α ≠ π / 3) :
    2 * sin α ^ 2 ≠ 3 / 2 := by
  intro h
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  -- sin α = √3/2 = sin(π/3)
  have hsin : sin α = sin (π / 3) := by
    rw [sin_pi_div_three]
    refine (pow_left_inj₀ hs.le (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
    linear_combination h / 2 - h3 / 4
  exact hne (injOn_sin ⟨by linarith [hα.1, pi_pos], by linarith [hα.2]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hsin)

/-- 0 < α < π/2 なら，m = -(tan³α + 27/tan³α)，β = π/2 - α は設定を満たす。 -/
theorem setting_of_mem {α : ℝ} (hα : α ∈ Set.Ioo 0 (π / 2)) :
    Setting (-(tan α ^ 3 + 27 / tan α ^ 3)) α (π / 2 - α) := by
  have hu := tan_pos_of_mem hα
  have hu3 : tan α ^ 3 ≠ 0 := (pow_pos hu 3).ne'
  refine ⟨hα, ⟨by linarith [hα.2], by linarith [hα.1]⟩, ?_, ?_⟩
  · field_simp
    ring
  · -- 3 tan(π/2 - α) = 3/tan α
    rw [tan_pi_div_two_sub]
    field_simp
    ring

/-- 0 < S < 2 なら，0 < α < π/2 で 2 sin²α = S となる α が存在する。 -/
theorem exists_two_mul_sin_sq_eq {S : ℝ} (hS : S ∈ Set.Ioo 0 2) :
    ∃ α ∈ Set.Ioo 0 (π / 2), 2 * sin α ^ 2 = S := by
  -- α = arcsin √(S/2)
  have h0 : 0 < √(S / 2) := sqrt_pos.2 (by linarith [hS.1])
  have h1 : √(S / 2) < 1 := (sqrt_lt' one_pos).2 (by linarith [hS.2])
  refine ⟨arcsin √(S / 2), ⟨arcsin_pos.2 h0, ?_⟩, ?_⟩
  · exact (arcsin_lt_pi_div_two).2 h1
  · rw [sin_arcsin (by linarith) h1.le, sq_sqrt (by linarith [hS.1])]
    ring

/-- 設定を満たし，tan α ≠ 3 tan β となる m，α，β が存在する。 -/
theorem exists_setting : ∃ m α β, Setting m α β ∧ tan α ≠ 3 * tan β := by
  -- α = β = π/4，m = -28：tan α = 1，3 tan β = 3
  refine ⟨-28, π / 4, π / 4, ⟨⟨by positivity, by linarith [pi_pos]⟩,
    ⟨by positivity, by linarith [pi_pos]⟩, ?_, ?_⟩, ?_⟩ <;> rw [tan_pi_div_four] <;> norm_num

/-- (1) m ≤ -6√3 であり，等号が成立するのは α = π/3，β = π/6 のときに限る。 -/
theorem part1 (m α β : ℝ) (h : Setting m α β) :
    m ≤ -6 * √3 ∧ (m = -6 * √3 ↔ α = π / 3 ∧ β = π / 6) := by
  obtain ⟨hα, hβ, hu, hv⟩ := h
  have hu0 := tan_pos_of_mem hα
  have hv0 : 0 < 3 * tan β := mul_pos three_pos (tan_pos_of_mem hβ)
  have hmu := eq_neg_add_of_root hu0 hu
  have hmv := eq_neg_add_of_root hv0 hv
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  obtain ⟨hle, heq⟩ := six_sqrt_three_le hu0
  refine ⟨by linarith, fun hm ↦ ⟨?_, ?_⟩, fun ⟨hα', _⟩ ↦ ?_⟩
  · exact eq_pi_div_three hα (heq (by linarith))
  · -- 3 tan β も正の解なので 3 tan β = √3
    have e := (six_sqrt_three_le hv0).2 (by linarith)
    refine eq_pi_div_six hβ ?_
    rw [eq_div_iff (by positivity)]
    linear_combination (√3 / 3) * e + (1 / 3) * h3
  · -- α = π/3 なら tan α = √3 で m = -(3√3 + 27/(3√3)) = -6√3
    have hs : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
    have hs0 : (0 : ℝ) < √3 := by positivity
    rw [hmu, hα', tan_pi_div_three, hs]
    field_simp
    linear_combination 9 * h3

/-- (2) tan α ≠ 3 tan β のとき，α + β = π/2。 -/
theorem part2 (m α β : ℝ) (h : Setting m α β) (hne : tan α ≠ 3 * tan β) :
    α + β = π / 2 := by
  exact add_eq_of_tan_mul_tan h.1 h.2.1 (tan_mul_tan_eq_one h hne)

/-- (3) tan α ≠ 3 tan β のとき，S = 2 sin α cos β のとりうる値の範囲は 0 < S < 3/2 または
3/2 < S < 2。 -/
theorem part3 (S : ℝ) :
    (∃ m α β, Setting m α β ∧ tan α ≠ 3 * tan β ∧ 2 * sin α * cos β = S) ↔
      S ∈ Set.Ioo 0 (3 / 2) ∪ Set.Ioo (3 / 2) 2 := by
  constructor
  · rintro ⟨m, α, β, h, hne, rfl⟩
    have hα := h.1
    -- (2) より β = π/2 - α なので S = 2 sin²α
    have hβ : β = π / 2 - α := by linarith [part2 m α β h hne]
    subst hβ
    rw [cos_pi_div_two_sub]
    have hα' : α ≠ π / 3 := fun h' ↦ hne ((tan_eq_three_mul_tan_iff hα).2 h')
    have hmem := two_mul_sin_sq_mem hα
    have hne' := two_mul_sin_sq_ne hα hα'
    rw [show 2 * sin α * sin α = 2 * sin α ^ 2 by ring]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact Or.inl ⟨hmem.1, hlt⟩
    · exact Or.inr ⟨hgt, hmem.2⟩
  · intro hS
    have hS' : S ∈ Set.Ioo 0 2 := by
      rcases hS with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
    obtain ⟨α, hα, hαS⟩ := exists_two_mul_sin_sq_eq hS'
    -- S ≠ 3/2 なので α ≠ π/3
    have hα' : α ≠ π / 3 := by
      rintro rfl
      have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
      rw [sin_pi_div_three] at hαS
      rcases hS with h | h
      · linarith [h.2]
      · linarith [h.1]
    refine ⟨_, α, π / 2 - α, setting_of_mem hα,
      fun h ↦ hα' ((tan_eq_three_mul_tan_iff hα).1 h), ?_⟩
    rw [cos_pi_div_two_sub, ← hαS]
    ring

namespace Alt.Discriminant

/-- X = u³ が X² + mX + 27 = 0 の実数解なので，判別式 m² - 108 ≥ 0。 -/
theorem discrim_nonneg {m X : ℝ} (h : X ^ 2 + m * X + 27 = 0) : 0 ≤ m ^ 2 - 108 := by
  -- m² - 108 = (2X + m)²
  have : m ^ 2 - 108 = (2 * X + m) ^ 2 := by linear_combination (-4) * h
  rw [this]
  positivity

/-- u > 0 が x⁶ + mx³ + 27 = 0 の解なら m < 0（mu³ = -(u⁶ + 27) < 0）。 -/
theorem neg_of_root {m u : ℝ} (hu : 0 < u) (h : u ^ 6 + m * u ^ 3 + 27 = 0) : m < 0 := by
  have hu3 : 0 < u ^ 3 := pow_pos hu 3
  have : m * u ^ 3 < 0 := by nlinarith [pow_pos hu 6]
  exact neg_of_mul_neg_left this hu3.le

/-- m² ≥ 108，m < 0 なら m ≤ -6√3。 -/
theorem le_of_sq_le {m : ℝ} (hd : 0 ≤ m ^ 2 - 108) (hm : m < 0) : m ≤ -6 * √3 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := sqrt_nonneg 3
  nlinarith

/-- m = -6√3 のとき，x⁶ - 6√3x³ + 27 = (x³ - 3√3)² = 0 の正の解は x = √3 だけ。 -/
theorem eq_sqrt_three_of_root {u : ℝ} (hu : 0 < u)
    (h : u ^ 6 + (-6 * √3) * u ^ 3 + 27 = 0) : u = √3 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hsq : (u ^ 3 - 3 * √3) ^ 2 = 0 := by linear_combination h + 9 * h3
  have hs : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
  exact (pow_left_inj₀ hu.le (sqrt_nonneg 3) (by norm_num : 3 ≠ 0)).1
    (by linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq])

/-- (1) 別解（判別式）：m ≤ -6√3 であり，等号が成立するのは α = π/3，β = π/6 のときに限る。 -/
theorem part1 (m α β : ℝ) (h : Setting m α β) :
    m ≤ -6 * √3 ∧ (m = -6 * √3 ↔ α = π / 3 ∧ β = π / 6) := by
  obtain ⟨hα, hβ, hu, hv⟩ := h
  have hu0 := tan_pos_of_mem hα
  have hv0 : 0 < 3 * tan β := mul_pos three_pos (tan_pos_of_mem hβ)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hd := discrim_nonneg (X := tan α ^ 3) (m := m) (by linear_combination hu)
  refine ⟨le_of_sq_le hd (neg_of_root hu0 hu), fun hm ↦ ⟨?_, ?_⟩, fun ⟨hα', _⟩ ↦ ?_⟩
  · subst hm
    exact eq_pi_div_three hα (eq_sqrt_three_of_root hu0 hu)
  · subst hm
    -- 3 tan β も正の解なので 3 tan β = √3
    have e := eq_sqrt_three_of_root hv0 hv
    refine eq_pi_div_six hβ ?_
    rw [eq_div_iff (by positivity)]
    linear_combination (√3 / 3) * e + (1 / 3) * h3
  · -- tan α = √3 を代入すると 54 + 3√3m = 0
    have hs : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
    have hs6 : √3 ^ 6 = 27 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, h3]; norm_num
    rw [hα', tan_pi_div_three, hs, hs6] at hu
    linear_combination (√3 / 9) * hu - (m / 3) * h3

end Alt.Discriminant

namespace Alt.CaseSplit

/-- 解と係数の関係：a ≠ b がともに X² + mX + 27 = 0 の解なら a + b = -m。 -/
theorem add_eq_of_ne {m a b : ℝ} (hne : a ≠ b) (ha : a ^ 2 + m * a + 27 = 0)
    (hb : b ^ 2 + m * b + 27 = 0) : a + b = -m := by
  have : (a - b) * (a + b + m) = 0 := by linear_combination ha - hb
  linarith [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)]

/-- 相加平均・相乗平均の関係：a，b > 0，ab = 27，a ≠ b なら a + b > 2√27 = 6√3。 -/
theorem six_sqrt_three_lt_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b = 27)
    (hne : a ≠ b) : 6 * √3 < a + b := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := sqrt_nonneg 3
  -- (a + b)² = (a - b)² + 4ab > 108 = (6√3)²
  have hsq : 0 < (a - b) ^ 2 := by positivity [sub_ne_zero.2 hne]
  nlinarith

/-- (1) 別解（場合分け）：m ≤ -6√3 であり，等号が成立するのは α = π/3，β = π/6 のときに限る。 -/
theorem part1 (m α β : ℝ) (h : Setting m α β) :
    m ≤ -6 * √3 ∧ (m = -6 * √3 ↔ α = π / 3 ∧ β = π / 6) := by
  obtain ⟨hα, hβ, hu, hv⟩ := h
  have hu0 := tan_pos_of_mem hα
  have hv0 : 0 < 3 * tan β := mul_pos three_pos (tan_pos_of_mem hβ)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  by_cases heq : tan α = 3 * tan β
  · -- (i) tan α = 3 tan β = t のとき，-m = t³ + 27/t³ ≥ 6√3
    have hmu := eq_neg_add_of_root hu0 hu
    obtain ⟨hle, hsqrt⟩ := six_sqrt_three_le hu0
    refine ⟨by linarith, fun hm ↦ ⟨?_, ?_⟩, fun ⟨hα', _⟩ ↦ ?_⟩
    · exact eq_pi_div_three hα (hsqrt (by linarith))
    · -- tan α = 3 tan β = √3 より tan β = 1/√3
      have e : 3 * tan β = √3 := heq ▸ hsqrt (by linarith)
      refine eq_pi_div_six hβ ?_
      rw [eq_div_iff (by positivity)]
      linear_combination (√3 / 3) * e + (1 / 3) * h3
    · have hs : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
      have hs0 : (0 : ℝ) < √3 := by positivity
      rw [hmu, hα', tan_pi_div_three, hs]
      field_simp
      linear_combination 9 * h3
  · -- (ii) tan α ≠ 3 tan β のとき，tan³α と 27 tan³β は X² + mX + 27 = 0 の異なる2解
    have hne3 : tan α ^ 3 ≠ (3 * tan β) ^ 3 := fun h ↦
      heq ((pow_left_inj₀ hu0.le hv0.le (by norm_num)).1 h)
    have ha : (tan α ^ 3) ^ 2 + m * tan α ^ 3 + 27 = 0 := by linear_combination hu
    have hb : ((3 * tan β) ^ 3) ^ 2 + m * (3 * tan β) ^ 3 + 27 = 0 := by linear_combination hv
    have hsum := add_eq_of_ne hne3 ha hb
    have hprod := mul_eq_of_ne hne3 ha hb
    -- 相加平均・相乗平均の関係の等号は成り立たないので m < -6√3
    have hlt := six_sqrt_three_lt_add (pow_pos hu0 3) (pow_pos hv0 3) hprod hne3
    refine ⟨by linarith, fun hm ↦ absurd hm (by linarith), fun ⟨hα', hβ'⟩ ↦ absurd ?_ heq⟩
    -- α = π/3，β = π/6 なら tan α = √3 = 3 tan β
    have hs0 : (0 : ℝ) < √3 := by positivity
    rw [hα', hβ', tan_pi_div_three, tan_pi_div_six]
    field_simp
    linear_combination h3

end Alt.CaseSplit

namespace Alt.Cosine

/-- (2) 別解（余弦の加法定理）：tan α ≠ 3 tan β のとき，α + β = π/2。 -/
theorem part2 (m α β : ℝ) (h : Setting m α β) (hne : tan α ≠ 3 * tan β) :
    α + β = π / 2 := by
  have hα := h.1
  have hβ := h.2.1
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo (mem_Ioo_neg_of_mem hα)
  have hcβ : 0 < cos β := cos_pos_of_mem_Ioo (mem_Ioo_neg_of_mem hβ)
  have ht := tan_mul_tan_eq_one h hne
  -- tan α tan β = 1 と cos α cos β > 0 より sin α sin β = cos α cos β
  have hs : sin α * sin β = cos α * cos β := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos] at ht
    field_simp at ht
    linear_combination ht
  -- cos(α + β) = 0 = cos(π/2)，0 < α + β < π
  have hc : cos (α + β) = cos (π / 2) := by
    rw [cos_add, cos_pi_div_two]
    linear_combination -hs
  exact injOn_cos ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hc

end Alt.Cosine

end NyushiMath.Hokkaido.Y2025.LateScience.Problem03
