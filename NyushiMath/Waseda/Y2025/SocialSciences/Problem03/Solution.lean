module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 社会科学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SocialSciences/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SocialSciences.Problem03

open Real

/-- 関数 f(θ) = cos 2θ - √3 sin 2θ + 4 cos(θ/2)(sin(θ/2) - √3 cos(θ/2)) + 2√3。 -/
noncomputable def f (θ : ℝ) : ℝ :=
  cos (2 * θ) - √3 * sin (2 * θ) + 4 * cos (θ / 2) * (sin (θ / 2) - √3 * cos (θ / 2)) + 2 * √3

/-- (1) の k = sin θ - √3 cos θ。 -/
noncomputable def k (θ : ℝ) : ℝ := sin θ - √3 * cos θ

/-- (3) の対象：θ の方程式 f(θ) = ak の 0 ≦ θ ≦ π における解全体。 -/
def solutions (a : ℝ) : Set ℝ := {θ ∈ Set.Icc 0 π | f θ = a * k θ}

/-- 2倍角・半角の公式により f(θ) = k² + 2k - 2。 -/
theorem f_eq (θ : ℝ) : f θ = k θ ^ 2 + 2 * k θ - 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have h1 := sin_sq_add_cos_sq θ
  rw [f, k, cos_two_mul, sin_two_mul]
  linear_combination (-2) * hs + 2 * √3 * hc - h1 - cos θ ^ 2 * h3

/-- 三角関数の合成により k = 2 sin(θ - π/3)。 -/
theorem k_eq (θ : ℝ) : k θ = 2 * sin (θ - π / 3) := by
  rw [k, sin_sub, cos_pi_div_three, sin_pi_div_three]
  ring

/-- 0 ≦ θ ≦ π のとき -π/3 ≦ θ - π/3 ≦ 2π/3 だから -√3 ≦ k ≦ 2。 -/
theorem k_mem {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) : k θ ∈ Set.Icc (-√3) 2 := by
  obtain ⟨h0, h1⟩ := hθ
  have hπ := pi_pos
  rw [k_eq]
  refine ⟨?_, by linarith [sin_le_one (θ - π / 3)]⟩
  rcases le_total (θ - π / 3) (π / 2) with h | h
  · have := sin_le_sin_of_le_of_le_pi_div_two (x := -(π / 3)) (by linarith) h (by linarith)
    rw [sin_neg, sin_pi_div_three] at this
    linarith
  · have := sin_nonneg_of_nonneg_of_le_pi (x := θ - π / 3) (by linarith) (by linarith)
    linarith [sqrt_nonneg 3]

/-- -√3 ≦ c ≦ 2 のとき，c = 2 sin t となる t が -π/3 ≦ t ≦ π/2 にある。 -/
theorem exists_two_mul_sin_eq {c : ℝ} (hc : c ∈ Set.Icc (-√3) 2) :
    ∃ t ∈ Set.Icc (-(π / 3)) (π / 2), 2 * sin t = c := by
  have hπ := pi_pos
  have hcont : ContinuousOn (fun t ↦ 2 * sin t) (Set.Icc (-(π / 3)) (π / 2)) := by fun_prop
  refine intermediate_value_Icc (by linarith) hcont ⟨?_, ?_⟩
  · simp only [sin_neg, sin_pi_div_three]
    linarith [hc.1]
  · simp only [sin_pi_div_two]
    linarith [hc.2]

/-- -π/3 ≦ t ≦ π/2 のとき，0 ≦ θ ≦ π で k = 2 sin t となるのは θ - π/3 = t または
θ - π/3 = π - t のとき。 -/
theorem k_eq_two_mul_sin_iff {t θ : ℝ} (ht : t ∈ Set.Icc (-(π / 3)) (π / 2))
    (hθ : θ ∈ Set.Icc 0 π) : k θ = 2 * sin t ↔ θ = π / 3 + t ∨ θ = 4 * π / 3 - t := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨h0, h1⟩ := hθ
  have hπ := pi_pos
  rw [k_eq]
  constructor
  · intro h
    have h' : sin (θ - π / 3) = sin t := by linarith
    rcases le_total (θ - π / 3) (π / 2) with hu | hu
    · left
      linarith [injOn_sin ⟨by linarith, hu⟩ ⟨by linarith, ht1⟩ h']
    · right
      rw [← sin_pi_sub] at h'
      linarith [injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, ht1⟩ h']
  · rintro (rfl | rfl)
    · rw [add_sub_cancel_left]
    · rw [show 4 * π / 3 - t - π / 3 = π - t by ring, sin_pi_sub]

/-- -√3 ≦ c < √3 または c = 2 のとき，k = c となる θ は1個。 -/
theorem encard_k_eq_one {c : ℝ} (hc : c ∈ Set.Ico (-√3) √3 ∨ c = 2) :
    {θ ∈ Set.Icc 0 π | k θ = c}.encard = 1 := by
  have hπ := pi_pos
  have hs : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  have hc' : c ∈ Set.Icc (-√3) 2 := by
    rcases hc with hc | rfl
    · exact ⟨hc.1, by linarith [hc.2]⟩
    · exact ⟨by linarith [sqrt_nonneg 3], le_rfl⟩
  obtain ⟨t, ht, rfl⟩ := exists_two_mul_sin_eq hc'
  -- t < π/3 なら 4π/3 - t > π で不適，t = π/2 なら2つの θ は一致する。
  have ht' : t < π / 3 ∨ t = π / 2 := by
    rcases hc with hc | hc
    · left
      by_contra! h
      have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht.2 h
      rw [sin_pi_div_three] at this
      linarith [hc.2]
    · right
      refine injOn_sin ⟨by linarith [ht.1], ht.2⟩ ⟨by linarith, le_rfl⟩ ?_
      rw [sin_pi_div_two]
      linarith
  rw [Set.encard_eq_one]
  refine ⟨π / 3 + t, Set.ext fun θ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hθ, h⟩
    rcases (k_eq_two_mul_sin_iff ht hθ).1 h with h | h
    · exact h
    · rcases ht' with ht' | ht'
      · linarith [hθ.2]
      · rw [Set.mem_singleton_iff]
        linarith
  · rintro rfl
    have hθ : π / 3 + t ∈ Set.Icc 0 π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hθ, (k_eq_two_mul_sin_iff ht hθ).2 (Or.inl rfl)⟩

/-- √3 ≦ c < 2 のとき，k = c となる θ は2個。 -/
theorem encard_k_eq_two {c : ℝ} (hc : c ∈ Set.Ico √3 2) :
    {θ ∈ Set.Icc 0 π | k θ = c}.encard = 2 := by
  have hπ := pi_pos
  obtain ⟨t, ht, rfl⟩ := exists_two_mul_sin_eq ⟨by linarith [hc.1, sqrt_nonneg 3], hc.2.le⟩
  -- π/3 ≦ t < π/2 だから，2つの θ はともに範囲内で異なる。
  have ht1 : π / 3 ≤ t := by
    by_contra! h
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1]) (by linarith) h
    rw [sin_pi_div_three] at this
    linarith [hc.1]
  have ht2 : t ≠ π / 2 := by
    rintro rfl
    rw [sin_pi_div_two] at hc
    linarith [hc.2]
  rw [Set.encard_eq_two]
  refine ⟨π / 3 + t, 4 * π / 3 - t, fun h ↦ ht2 (by linarith), Set.ext fun θ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hθ, h⟩
    exact (k_eq_two_mul_sin_iff ht hθ).1 h
  · intro h
    have hθ : θ ∈ Set.Icc 0 π := by
      rcases h with rfl | rfl
      · exact ⟨by linarith, by linarith [ht.2]⟩
      · exact ⟨by linarith [ht.2], by linarith⟩
    exact ⟨hθ, (k_eq_two_mul_sin_iff ht hθ).2 h⟩

/-- (1) 0 ≦ θ ≦ π のとき f(θ) = k² + 2k - 2 で，k のとりうる値の範囲は -√3 ≦ k ≦ 2。 -/
theorem part1 :
    (∀ θ ∈ Set.Icc 0 π, f θ = k θ ^ 2 + 2 * k θ - 2) ∧
      k '' Set.Icc 0 π = Set.Icc (-√3) 2 := by
  refine ⟨fun θ _ ↦ f_eq θ, Set.Subset.antisymm ?_ fun c hc ↦ ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact k_mem hθ
  · obtain ⟨t, ht, rfl⟩ := exists_two_mul_sin_eq hc
    have hθ : π / 3 + t ∈ Set.Icc 0 π :=
      ⟨by linarith [ht.1], by linarith [ht.2, pi_pos]⟩
    exact ⟨π / 3 + t, hθ, (k_eq_two_mul_sin_iff ht hθ).2 (Or.inl rfl)⟩

/-- f(θ) = (k + 1)² - 3 が 6 になるのは k = 2，すなわち θ - π/3 = π/2 のとき。 -/
theorem f_eq_six_iff {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) : f θ = 6 ↔ θ = 5 * π / 6 := by
  have hs : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  have hk : f θ = 6 ↔ k θ = 2 * sin (π / 2) := by
    rw [f_eq, sin_pi_div_two]
    constructor
    · intro h
      have h' : (k θ - 2) * (k θ + 4) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h' | h'
      · linarith
      · linarith [(k_mem hθ).1]
    · intro h
      rw [h]
      norm_num
  rw [hk, k_eq_two_mul_sin_iff ⟨by linarith [pi_pos], le_rfl⟩ hθ]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    left
    linarith

/-- f(θ) = (k + 1)² - 3 が -3 になるのは k = -1，すなわち θ - π/3 = -π/6 のとき。 -/
theorem f_eq_neg_three_iff {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) : f θ = -3 ↔ θ = π / 6 := by
  have hπ := pi_pos
  have hk : f θ = -3 ↔ k θ = 2 * sin (-(π / 6)) := by
    rw [f_eq, sin_neg, sin_pi_div_six]
    constructor
    · intro h
      have h' : (k θ + 1) ^ 2 = 0 := by linear_combination h
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h']
    · intro h
      rw [h]
      norm_num
  rw [hk, k_eq_two_mul_sin_iff ⟨by linarith, by linarith⟩ hθ]
  constructor
  · rintro (h | h)
    · linarith
    · linarith [hθ.2]
  · intro h
    left
    linarith

/-- (2) 0 ≦ θ ≦ π における f(θ) の最大値は 6 で，そのときの θ は 5π/6，最小値は -3 で，
そのときの θ は π/6。 -/
theorem part2 :
    IsGreatest (f '' Set.Icc 0 π) 6 ∧ {θ ∈ Set.Icc 0 π | f θ = 6} = {5 * π / 6} ∧
      IsLeast (f '' Set.Icc 0 π) (-3) ∧ {θ ∈ Set.Icc 0 π | f θ = -3} = {π / 6} := by
  have hπ := pi_pos
  have hmax : 5 * π / 6 ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  have hmin : π / 6 ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  have hs : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  refine ⟨⟨⟨_, hmax, (f_eq_six_iff hmax).2 rfl⟩, ?_⟩, Set.ext fun θ ↦ ⟨?_, ?_⟩,
    ⟨⟨_, hmin, (f_eq_neg_three_iff hmin).2 rfl⟩, ?_⟩, Set.ext fun θ ↦ ⟨?_, ?_⟩⟩
  · -- -√3 ≦ k ≦ 2 だから (k + 1)² - 3 ≦ 6。
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨h1, h2⟩ := k_mem hθ
    rw [f_eq]
    nlinarith
  · rintro ⟨hθ, h⟩
    exact (f_eq_six_iff hθ).1 h
  · rintro rfl
    exact ⟨hmax, (f_eq_six_iff hmax).2 rfl⟩
  · -- (k + 1)² - 3 ≧ -3。
    rintro _ ⟨θ, _, rfl⟩
    rw [f_eq]
    linarith [sq_nonneg (k θ + 1)]
  · rintro ⟨hθ, h⟩
    exact (f_eq_neg_three_iff hθ).1 h
  · rintro rfl
    exact ⟨hmin, (f_eq_neg_three_iff hmin).2 rfl⟩

/-- 放物線 y = x² + 2x - 2 と直線 y = ax は x < 0 と x > 0 で1回ずつ交わる。 -/
theorem exists_intersections (a : ℝ) :
    ∃ p q : ℝ, p < 0 ∧ 0 < q ∧
      ∀ x, x ^ 2 + 2 * x - 2 - a * x = (x - p) * (x - q) := by
  have hD : 0 ≤ (a - 2) ^ 2 + 8 := by positivity
  have hs := sq_sqrt hD
  have h1 : |a - 2| < √((a - 2) ^ 2 + 8) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  refine ⟨(a - 2 - √((a - 2) ^ 2 + 8)) / 2, (a - 2 + √((a - 2) ^ 2 + 8)) / 2,
    by linarith, by linarith, fun x ↦ ?_⟩
  linear_combination hs / 4

/-- 交点の x 座標が p，q（p ≠ q）なら，解の個数は k = p となる θ と k = q となる θ の
個数の和。 -/
theorem encard_solutions_eq_add {a p q : ℝ} (hpq : p ≠ q)
    (h : ∀ x ∈ Set.Icc (-√3) 2, x ^ 2 + 2 * x - 2 = a * x ↔ x = p ∨ x = q) :
    (solutions a).encard =
      {θ ∈ Set.Icc 0 π | k θ = p}.encard + {θ ∈ Set.Icc 0 π | k θ = q}.encard := by
  have hd : Disjoint {θ ∈ Set.Icc 0 π | k θ = p} {θ ∈ Set.Icc 0 π | k θ = q} := by
    rw [Set.disjoint_left]
    rintro θ ⟨_, h1⟩ ⟨_, h2⟩
    exact hpq (h1.symm.trans h2)
  rw [← Set.encard_union_eq hd]
  congr 1
  ext θ
  constructor
  · rintro ⟨hθ, hf⟩
    rw [f_eq] at hf
    exact ((h _ (k_mem hθ)).1 hf).imp (⟨hθ, ·⟩) (⟨hθ, ·⟩)
  · rintro (⟨hθ, hk⟩ | ⟨hθ, hk⟩)
    · exact ⟨hθ, by rw [f_eq]; exact (h _ (k_mem hθ)).2 (Or.inl hk)⟩
    · exact ⟨hθ, by rw [f_eq]; exact (h _ (k_mem hθ)).2 (Or.inr hk)⟩

/-- c < -√3 のとき，k = c となる θ はない。 -/
theorem encard_k_eq_zero {c : ℝ} (hc : c < -√3) :
    {θ ∈ Set.Icc 0 π | k θ = c}.encard = 0 := by
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro θ ⟨hθ, rfl⟩
  linarith [(k_mem hθ).1]

/-- 交点の x 座標 p < 0 < q ≦ 2 の位置（-√3 ≦ p，√3 ≦ q，q = 2 か）が a の範囲で決まるとき，
解の個数は表のとおり。 -/
theorem encard_solutions_of_position {a p q : ℝ} (hp : p < 0) (hq : 0 < q) (hq2 : q ≤ 2)
    (h : ∀ x ∈ Set.Icc (-√3) 2, x ^ 2 + 2 * x - 2 = a * x ↔ x = p ∨ x = q)
    (h1 : -√3 ≤ p ↔ (6 - √3) / 3 ≤ a) (h2 : √3 ≤ q ↔ (6 + √3) / 3 ≤ a) (h3 : q = 2 ↔ 3 ≤ a) :
    (solutions a).encard =
      if a < (6 - √3) / 3 then 1 else if a < (6 + √3) / 3 then 2 else if a < 3 then 3 else 2 := by
  have hs : 0 < √3 := sqrt_pos.2 (by norm_num)
  rw [encard_solutions_eq_add (hp.trans hq).ne h]
  split_ifs with ha1 ha2 ha3
  · rw [encard_k_eq_zero (lt_of_not_ge fun h' ↦ ha1.not_ge (h1.1 h')),
      encard_k_eq_one (Or.inl ⟨by linarith, lt_of_not_ge fun h' ↦ ?_⟩), zero_add]
    linarith [h2.1 h']
  · rw [encard_k_eq_one (Or.inl ⟨h1.2 (not_lt.1 ha1), by linarith⟩),
      encard_k_eq_one (Or.inl ⟨by linarith, lt_of_not_ge fun h' ↦ ha2.not_ge (h2.1 h')⟩)]
    norm_num
  · rw [encard_k_eq_one (Or.inl ⟨h1.2 (not_lt.1 ha1), by linarith⟩),
      encard_k_eq_two ⟨h2.2 (not_lt.1 ha2),
        lt_of_le_of_ne hq2 fun h' ↦ ha3.not_ge (h3.1 h')⟩]
    norm_num
  · rw [encard_k_eq_one (Or.inl ⟨h1.2 (not_lt.1 ha1), by linarith⟩),
      encard_k_eq_one (Or.inr (h3.2 (not_lt.1 ha3)))]
    norm_num

/-- (3) 0 < a ≦ 3 のとき，方程式 f(θ) = ak の解の個数は，0 < a < (6 - √3)/3 なら 1，
(6 - √3)/3 ≦ a < (6 + √3)/3 なら 2，(6 + √3)/3 ≦ a < 3 なら 3，a = 3 なら 2。 -/
theorem part3 (a : ℝ) (_ha₀ : 0 < a) (ha₃ : a ≤ 3) :
    (solutions a).encard =
      if a < (6 - √3) / 3 then 1 else if a < (6 + √3) / 3 then 2 else if a < 3 then 3 else 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : 0 < √3 := sqrt_pos.2 (by norm_num)
  obtain ⟨p, q, hp, hq, h⟩ := exists_intersections a
  -- x = 2，√3，-√3 での放物線と直線の上下から，交点の位置が決まる。
  have e2 : 6 - 2 * a = (2 - p) * (2 - q) := by linear_combination h 2
  have e3 : √3 * ((6 + √3) / 3 - a) = (√3 - p) * (√3 - q) := by
    linear_combination h √3 - 2 / 3 * h3
  have e4 : √3 * (a - (6 - √3) / 3) = (√3 + p) * (√3 + q) := by
    linear_combination h (-√3) - 2 / 3 * h3
  have hq2 : q ≤ 2 := by
    have : 0 ≤ (2 - p) * (2 - q) := by linarith
    linarith [nonneg_of_mul_nonneg_right this (by linarith)]
  refine encard_solutions_of_position hp hq hq2 (fun x _ ↦ ?_) ?_ ?_ ?_
  · rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [← sub_nonneg (b := (6 - √3) / 3), ← mul_nonneg_iff_of_pos_left hs, e4,
      mul_nonneg_iff_of_pos_right (by linarith), neg_le_iff_add_nonneg']
  · rw [← not_lt, ← not_lt, not_iff_not, ← sub_pos, ← mul_pos_iff_of_pos_left
      (show 0 < √3 - p by linarith), ← e3, mul_pos_iff_of_pos_left hs, sub_pos]
  · constructor
    · rintro rfl
      linarith
    · intro ha
      have : (2 - p) * (2 - q) = 0 := by rw [← e2]; linarith
      linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]

namespace Alt.ParameterSeparation

/-- x ≠ 0 のとき，x² + 2x - 2 = ax は a = x + 2 - 2/x と定数 a を分離できる（x = 0 は解でない）。 -/
theorem eq_mul_iff {a x : ℝ} : x ^ 2 + 2 * x - 2 = a * x ↔ x ≠ 0 ∧ x + 2 - 2 / x = a := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      norm_num at h
    refine ⟨hx, ?_⟩
    field_simp
    linarith
  · rintro ⟨hx, rfl⟩
    field_simp

/-- y = x + 2 - 2/x は同符号の x の範囲で増加する。 -/
theorem lt_of_lt {x y : ℝ} (hxy : 0 < x * y) (h : x < y) : x + 2 - 2 / x < y + 2 - 2 / y := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hxy.ne'
  have hy : y ≠ 0 := right_ne_zero_of_mul hxy.ne'
  have e : y + 2 - 2 / y - (x + 2 - 2 / x) = (y - x) * (1 + 2 / (x * y)) := by
    field_simp
    ring
  have : 0 < (y - x) * (1 + 2 / (x * y)) := mul_pos (sub_pos.2 h) (by positivity)
  linarith

/-- y = x + 2 - 2/x の増加（≦ の形）。 -/
theorem le_iff_le {x y : ℝ} (hxy : 0 < x * y) : x + 2 - 2 / x ≤ y + 2 - 2 / y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra! h'
    linarith [lt_of_lt (by linarith [mul_comm x y]) h']
  · intro h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (lt_of_lt hxy h).le

/-- 0 < a ≦ 3 のとき，直線 y = a と曲線 y = x + 2 - 2/x は 0 < x ≦ 2 で交わる
（x = √3 - 1 で y = 0，x = 2 で y = 3）。 -/
theorem exists_pos {a : ℝ} (ha₀ : 0 < a) (ha₃ : a ≤ 3) :
    ∃ q, 0 < q ∧ q ≤ 2 ∧ q + 2 - 2 / q = a := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h1 : 1 < √3 := (lt_sqrt zero_le_one).2 (by norm_num)
  have h2 : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  have hcont : ContinuousOn (fun x : ℝ ↦ x + 2 - 2 / x) (Set.Icc (√3 - 1) 2) := by
    have h0 : ∀ x ∈ Set.Icc (√3 - 1) 2, x ≠ 0 := fun x hx ↦
      (show 0 < x by linarith [hx.1]).ne'
    fun_prop (disch := assumption)
  have e0 : √3 - 1 + 2 - 2 / (√3 - 1) = 0 := by
    have : √3 - 1 ≠ 0 := by linarith
    field_simp
    linear_combination h3
  have e2 : (2 : ℝ) + 2 - 2 / 2 = 3 := by norm_num
  have hivt := intermediate_value_Icc (by linarith) hcont
  simp only [e0, e2] at hivt
  obtain ⟨q, hq, h⟩ := hivt ⟨ha₀.le, ha₃⟩
  exact ⟨q, by linarith [hq.1], hq.2, h⟩

/-- 0 < a ≦ 3 のとき，直線 y = a と曲線 y = x + 2 - 2/x は x < 0 で交わる
（x = -4 で y = -3/2，x = -1 で y = 3）。 -/
theorem exists_neg {a : ℝ} (ha₀ : 0 < a) (ha₃ : a ≤ 3) : ∃ p < 0, p + 2 - 2 / p = a := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x + 2 - 2 / x) (Set.Icc (-4) (-1)) := by
    have h0 : ∀ x ∈ Set.Icc (-4 : ℝ) (-1), x ≠ 0 := fun x hx ↦
      (show x < 0 by linarith [hx.2]).ne
    fun_prop (disch := assumption)
  have e1 : (-4 : ℝ) + 2 - 2 / -4 = -3 / 2 := by norm_num
  have e2 : (-1 : ℝ) + 2 - 2 / -1 = 3 := by norm_num
  have hivt := intermediate_value_Icc (by norm_num) hcont
  simp only [e1, e2] at hivt
  obtain ⟨p, hp, h⟩ := hivt ⟨by linarith, ha₃⟩
  exact ⟨p, by linarith [hp.2], h⟩

/-- (3) 別解（定数分離）：0 < a ≦ 3 のとき，方程式 f(θ) = ak の解の個数は，0 < a < (6 - √3)/3 なら 1，
(6 - √3)/3 ≦ a < (6 + √3)/3 なら 2，(6 + √3)/3 ≦ a < 3 なら 3，a = 3 なら 2。 -/
theorem part3 (a : ℝ) (ha₀ : 0 < a) (ha₃ : a ≤ 3) :
    (solutions a).encard =
      if a < (6 - √3) / 3 then 1 else if a < (6 + √3) / 3 then 2 else if a < 3 then 3 else 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs : 0 < √3 := sqrt_pos.2 (by norm_num)
  obtain ⟨p, hp, hpa⟩ := exists_neg ha₀ ha₃
  obtain ⟨q, hq, hq2, hqa⟩ := exists_pos ha₀ ha₃
  -- 曲線の x = -√3，√3，2 での値。
  have e1 : -√3 + 2 - 2 / -√3 = (6 - √3) / 3 := by
    field_simp
    linear_combination (-2) * h3
  have e2 : √3 + 2 - 2 / √3 = (6 + √3) / 3 := by
    field_simp
    linear_combination 2 * h3
  have e3 : (2 : ℝ) + 2 - 2 / 2 = 3 := by norm_num
  refine encard_solutions_of_position hp hq hq2 (fun x _ ↦ ?_) ?_ ?_ ?_
  · rw [eq_mul_iff]
    constructor
    · rintro ⟨hx, h⟩
      rcases hx.lt_or_gt with hx | hx
      · exact Or.inl (le_antisymm
          ((le_iff_le (mul_pos_of_neg_of_neg hx hp)).1 (h.trans hpa.symm).le)
          ((le_iff_le (mul_pos_of_neg_of_neg hp hx)).1 (hpa.trans h.symm).le))
      · exact Or.inr (le_antisymm ((le_iff_le (mul_pos hx hq)).1 (h.trans hqa.symm).le)
          ((le_iff_le (mul_pos hq hx)).1 (hqa.trans h.symm).le))
    · rintro (rfl | rfl)
      · exact ⟨hp.ne, hpa⟩
      · exact ⟨hq.ne', hqa⟩
  · rw [← e1, ← hpa, le_iff_le (mul_pos_of_neg_of_neg (by linarith) hp)]
  · rw [← e2, ← hqa, le_iff_le (mul_pos hs hq)]
  · rw [← e3, ← hqa, le_iff_le (mul_pos two_pos hq)]
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hq2 h⟩

end Alt.ParameterSeparation

end NyushiMath.Waseda.Y2025.SocialSciences.Problem03
