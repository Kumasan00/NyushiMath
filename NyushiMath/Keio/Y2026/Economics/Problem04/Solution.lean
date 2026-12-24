module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Vieta

/-!
# 慶應義塾大学 2026年度入試 経済学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem04

open Real

/-- x が方程式 (*) (log₂ x)² + (2/3)√t log₄(1/x⁶) + 4 = 0 の実数解である（真数条件から x > 0）。 -/
def IsSol (t x : ℝ) : Prop :=
  0 < x ∧ logb 2 x ^ 2 + 2 / 3 * √t * logb 4 (1 / x ^ 6) + 4 = 0

/-- (2)～(4) の条件：t は正の実数で，方程式 (*) は2つの実数解 α，β をもち（解全体が {α, β}），
√2 < α < β を満たす。 -/
def Setting (t α β : ℝ) : Prop :=
  0 < t ∧ {x | IsSol t x} = {α, β} ∧ √2 < α ∧ α < β

/-- (3) の実数 y = (1/4){(log_α β + log_β α) - 14}² {log₂(β/α)}²。 -/
noncomputable def y (α β : ℝ) : ℝ :=
  1 / 4 * ((logb α β + logb β α) - 14) ^ 2 * logb 2 (β / α) ^ 2

/-- 底を 2 にそろえる：x > 0 のとき log₄(1/x⁶) = -3 log₂ x。 -/
theorem logb_four_one_div_pow {x : ℝ} (_hx : 0 < x) : logb 4 (1 / x ^ 6) = -3 * logb 2 x := by
  have h4 : logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num
  have h : logb 2 4 * logb 4 (1 / x ^ 6) = logb 2 (1 / x ^ 6) :=
    mul_logb (by norm_num) (by norm_num) (by norm_num)
  have h6 : logb 2 (1 / x ^ 6) = -(6 * logb 2 x) := by
    rw [one_div, logb_inv, logb_pow]
    norm_num
  rw [h4, h6] at h
  linarith

/-- X = log₂ x とおくと，方程式 (*) は x > 0 のもとで X² - 2√t X + 4 = 0 と同値。 -/
theorem isSol_iff (t x : ℝ) :
    IsSol t x ↔ 0 < x ∧ logb 2 x ^ 2 - 2 * √t * logb 2 x + 4 = 0 := by
  refine and_congr_right fun hx ↦ ?_
  rw [logb_four_one_div_pow hx, show logb 2 x ^ 2 + 2 / 3 * √t * (-3 * logb 2 x) + 4 =
    logb 2 x ^ 2 - 2 * √t * logb 2 x + 4 by ring]

/-- 解と係数の関係：X² - 2√t X + 4 = 0 の相異なる2解 u，v について u + v = 2√t，uv = 4。 -/
theorem add_eq_and_mul_eq {t u v : ℝ} (huv : u < v) (hu : u ^ 2 - 2 * √t * u + 4 = 0)
    (hv : v ^ 2 - 2 * √t * v + 4 = 0) : u + v = 2 * √t ∧ u * v = 4 := by
  have h := NyushiMath.vieta_quadratic (a := 1) (b := -(2 * √t)) (c := 4) one_ne_zero huv.ne
    (by linear_combination hu) (by linear_combination hv)
  simpa using h

/-- √2 < α < β は，α，β > 0 のもとで 1/2 < log₂ α < log₂ β と同値だから，条件は log₂ α，log₂ β が
X² - 2√t X + 4 = 0 の2解で 1/2 < log₂ α < log₂ β を満たすこと。 -/
theorem setting_iff (t α β : ℝ) :
    Setting t α β ↔ 0 < t ∧ 0 < α ∧ 0 < β ∧ 1 / 2 < logb 2 α ∧ logb 2 α < logb 2 β ∧
      logb 2 α ^ 2 - 2 * √t * logb 2 α + 4 = 0 ∧ logb 2 β ^ 2 - 2 * √t * logb 2 β + 4 = 0 := by
  have hsqrt (hα : 0 < α) : √2 < α ↔ 1 / 2 < logb 2 α := by
    rw [lt_logb_iff_rpow_lt (by norm_num) hα, sqrt_eq_rpow]
  constructor
  · rintro ⟨ht, hs, h2α, hαβ⟩
    have hα : IsSol t α := by
      change α ∈ {x | IsSol t x}
      simp [hs]
    have hβ : IsSol t β := by
      change β ∈ {x | IsSol t x}
      simp [hs]
    rw [isSol_iff] at hα hβ
    exact ⟨ht, hα.1, hβ.1, (hsqrt hα.1).1 h2α, logb_lt_logb (by norm_num) hα.1 hαβ, hα.2, hβ.2⟩
  · rintro ⟨ht, hα, hβ, h2α, hαβ, hfα, hfβ⟩
    refine ⟨ht, ?_, (hsqrt hα).2 h2α, (logb_lt_logb_iff (by norm_num) hα hβ).1 hαβ⟩
    obtain ⟨hadd, hmul⟩ := add_eq_and_mul_eq hαβ hfα hfβ
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, isSol_iff]
    constructor
    · rintro ⟨hx, hfx⟩
      -- (X - log₂ α)(X - log₂ β) = 0
      have h : (logb 2 x - logb 2 α) * (logb 2 x - logb 2 β) = 0 := by
        linear_combination hfx - logb 2 x * hadd + hmul
      have hinj := logb_injOn_pos (b := 2) (by norm_num)
      exact (mul_eq_zero.1 h).imp (fun h ↦ hinj hx hα (sub_eq_zero.1 h))
        fun h ↦ hinj hx hβ (sub_eq_zero.1 h)
    · rintro (rfl | rfl)
      exacts [⟨hα, hfα⟩, ⟨hβ, hfβ⟩]

/-- 条件を満たす α，β があることは，X² - 2√t X + 4 = 0 が 1/2 より大きい相異なる2つの実数解をもつ
ことと同値。 -/
theorem exists_setting_iff (t : ℝ) :
    (∃ α β, Setting t α β) ↔ 0 < t ∧ ∃ u v, 1 / 2 < u ∧ u < v ∧
      u ^ 2 - 2 * √t * u + 4 = 0 ∧ v ^ 2 - 2 * √t * v + 4 = 0 := by
  constructor
  · rintro ⟨α, β, h⟩
    obtain ⟨ht, -, -, h⟩ := (setting_iff t α β).1 h
    exact ⟨ht, _, _, h⟩
  · rintro ⟨ht, u, v, h⟩
    have hlog (w : ℝ) : logb 2 (2 ^ w) = w := logb_rpow (by norm_num) (by norm_num)
    refine ⟨2 ^ u, 2 ^ v, (setting_iff _ _ _).2 ⟨ht, by positivity, by positivity, ?_⟩⟩
    rwa [hlog, hlog]

/-- √(25/4) = 5/2。 -/
theorem sqrt_twentyFive_div_four : √(25 / 4) = 5 / 2 := by
  rw [show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- 条件を満たす t，α，β が存在する（t = 25/4，α = 2，β = 16）。 -/
theorem exists_setting : ∃ t α β, Setting t α β := by
  refine ⟨25 / 4, (exists_setting_iff _).2 ⟨by norm_num, 1, 4, ?_⟩⟩
  rw [sqrt_twentyFive_div_four]
  norm_num

/-- (1) t = 25/4 のとき，方程式 (*) の解は x = 2，16。 -/
theorem part1 : {x | IsSol (25 / 4) x} = {2, 16} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, isSol_iff,
    sqrt_twentyFive_div_four]
  have h1 (hx : 0 < x) : logb 2 x = 1 ↔ x = 2 := by
    rw [logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hx, rpow_one, eq_comm]
  have h4 (hx : 0 < x) : logb 2 x = 4 ↔ x = 16 := by
    rw [logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hx, eq_comm]
    norm_num
  -- X² - 5X + 4 = (X - 1)(X - 4)
  have hf (hx : 0 < x) :
      logb 2 x ^ 2 - 2 * (5 / 2) * logb 2 x + 4 = 0 ↔ x = 2 ∨ x = 16 := by
    rw [← h1 hx, ← h4 hx, ← sub_eq_zero (b := (1 : ℝ)), ← sub_eq_zero (b := (4 : ℝ)),
      ← mul_eq_zero]
    ring_nf
  constructor
  · rintro ⟨hx, h⟩
    exact (hf hx).1 h
  · intro h
    have hx : 0 < x := by rcases h with rfl | rfl <;> norm_num
    exact ⟨hx, (hf hx).2 h⟩

/-- (2) t の取りうる値の範囲は 4 < t < 289/16。 -/
theorem part2 (t : ℝ) : (∃ α β, Setting t α β) ↔ t ∈ Set.Ioo 4 (289 / 16) := by
  -- 判別式 > 0，軸 > 1/2，f(1/2) > 0
  have h := NyushiMath.exists_lt_quadratic_eq_zero_gt_iff (a := 1) (b := -(2 * √t)) (c := 4)
    (k := 1 / 2) one_pos
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h
  rw [exists_setting_iff, h, Set.mem_Ioo]
  constructor
  · rintro ⟨ht, hD, -, hf⟩
    have hs := sq_sqrt ht.le
    have hs₀ := sqrt_nonneg t
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    have hs := sq_sqrt (by linarith : 0 ≤ t)
    have hs₁ : 2 < √t := lt_sqrt_of_sq_lt (by linarith)
    have hs₂ : √t < 17 / 4 := (sqrt_lt' (by norm_num)).2 (by linarith)
    refine ⟨by linarith, ?_, ?_, ?_⟩ <;> nlinarith

/-- 底の変換：a > 0，log₂ a ≠ 0 のとき log_a b = log₂ b / log₂ a。 -/
theorem logb_eq_div {a : ℝ} (ha : 0 < a) (ha' : logb 2 a ≠ 0) (b : ℝ) :
    logb a b = logb 2 b / logb 2 a := by
  have ha₁ : a ≠ 1 := by
    rintro rfl
    exact ha' logb_one
  rw [eq_div_iff ha', mul_comm, mul_logb ha.ne' ha₁ (by linarith)]

/-- (3) y を t を用いて表すと y = (t - 16)²(t - 4)。 -/
theorem part3 {t α β : ℝ} (h : Setting t α β) : y α β = (t - 16) ^ 2 * (t - 4) := by
  obtain ⟨ht, hα, hβ, h2α, hαβ, hfα, hfβ⟩ := (setting_iff _ _ _).1 h
  obtain ⟨hadd, hmul⟩ := add_eq_and_mul_eq hαβ hfα hfβ
  rw [y, logb_eq_div hα (by linarith), logb_eq_div hβ (by linarith), logb_div hβ.ne' hα.ne']
  generalize logb 2 α = u at *
  generalize logb 2 β = v at *
  have hu : u ≠ 0 := by linarith
  have hv : v ≠ 0 := by linarith
  have hsq : (u + v) ^ 2 = 4 * t := by rw [hadd, mul_pow, sq_sqrt ht.le]; norm_num
  have h₁ : v / u + u / v = t - 2 := by
    rw [show v / u + u / v = ((u + v) ^ 2 - 2 * (u * v)) / (u * v) by field_simp; ring, hsq, hmul]
    ring
  have h₂ : (v - u) ^ 2 = 4 * (t - 4) := by linear_combination hsq - 4 * hmul
  rw [h₁, h₂]
  ring

/-- (3) の y を t の関数とみた g(t) = (t - 16)²(t - 4)。 -/
def g (t : ℝ) : ℝ := (t - 16) ^ 2 * (t - 4)

/-- g は連続。 -/
theorem continuous_g : Continuous g := by
  unfold g
  fun_prop

/-- g'(t) = 3(t - 8)(t - 16)。 -/
theorem deriv_g (t : ℝ) : deriv g t = 3 * (t - 8) * (t - 16) := by
  have h : HasDerivAt g (((2 : ℕ) * (t - 16) ^ (2 - 1) * 1) * (t - 4) + (t - 16) ^ 2 * 1) t :=
    (((hasDerivAt_id' t).sub_const 16).fun_pow 2).fun_mul ((hasDerivAt_id' t).sub_const 4)
  rw [h.deriv]
  push_cast
  ring

/-- g は [4, 8] で増加。 -/
theorem strictMonoOn_g_left : StrictMonoOn g (Set.Icc 4 8) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_g]
  nlinarith [hx.1, hx.2]

/-- g は [8, 16] で減少。 -/
theorem strictAntiOn_g : StrictAntiOn g (Set.Icc 8 16) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_g]
  nlinarith [hx.1, hx.2]

/-- g は t ≧ 16 で増加。 -/
theorem strictMonoOn_g_right : StrictMonoOn g (Set.Ici 16) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_g]
  nlinarith

/-- 増減表と g(8) = g(20) = 256 から，4 < t < 289/16 で g(t) ≦ 256。 -/
theorem g_le {t : ℝ} (ht : t ∈ Set.Ioo 4 (289 / 16)) : g t ≤ 256 := by
  have h8 : g 8 = 256 := by norm_num [g]
  have h20 : g 20 = 256 := by norm_num [g]
  rcases le_total t 16 with h | h
  · rcases eq_or_ne t 8 with rfl | h'
    · exact h8.le
    · exact h8 ▸ (NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc strictMonoOn_g_left
        strictAntiOn_g (by norm_num) ⟨ht.1.le, h⟩ h').le
  · refine h20 ▸ (strictMonoOn_g_right h (by norm_num : (16 : ℝ) ≤ 20) ?_).le
    linarith [ht.2]

/-- 8 ≦ t ≦ 16 で g は連続で g(8) = 256，g(16) = 0 だから，0 以上 256 以下の値をすべてとる。 -/
theorem exists_g_eq {s : ℝ} (hs : s ∈ Set.Icc 0 256) : ∃ t ∈ Set.Ioo 4 (289 / 16), g t = s := by
  have h8 : g 8 = 256 := by norm_num [g]
  have h16 : g 16 = 0 := by norm_num [g]
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' (by norm_num : (8 : ℝ) ≤ 16)
    continuous_g.continuousOn (by rwa [h8, h16])
  exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- (2)(3) より，y の取りうる値は 4 < t < 289/16 における g(t) の値。 -/
theorem exists_y_eq_iff (s : ℝ) :
    (∃ t α β, Setting t α β ∧ y α β = s) ↔ ∃ t ∈ Set.Ioo 4 (289 / 16), g t = s := by
  constructor
  · rintro ⟨t, α, β, h, rfl⟩
    exact ⟨t, (part2 t).1 ⟨α, β, h⟩, (part3 h).symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨α, β, h⟩ := (part2 t).2 ht
    exact ⟨t, α, β, h, part3 h⟩

/-- (4) y の取りうる値の範囲は 0 ≤ y ≤ 256。 -/
theorem part4 (s : ℝ) : (∃ t α β, Setting t α β ∧ y α β = s) ↔ s ∈ Set.Icc 0 256 := by
  rw [exists_y_eq_iff]
  refine ⟨?_, exists_g_eq⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨mul_nonneg (sq_nonneg _) (by linarith [ht.1]), g_le ht⟩

namespace Alt.QuadraticFormula

/-- 解の公式：t ≧ 4 のとき，X² - 2√t X + 4 = 0 の解は X = √t ± √(t - 4)。 -/
theorem eq_zero_iff {t : ℝ} (ht : 4 ≤ t) (X : ℝ) :
    X ^ 2 - 2 * √t * X + 4 = 0 ↔ X = √t - √(t - 4) ∨ X = √t + √(t - 4) := by
  have h₁ := sq_sqrt (by linarith : 0 ≤ t)
  have h₂ := sq_sqrt (by linarith : 0 ≤ t - 4)
  rw [← sub_eq_zero (b := √t - √(t - 4)), ← sub_eq_zero (b := √t + √(t - 4)), ← mul_eq_zero,
    show (X - (√t - √(t - 4))) * (X - (√t + √(t - 4))) = X ^ 2 - 2 * √t * X + 4 by
      linear_combination h₁ - h₂]

/-- t > 4 のとき，小さい方の解 √t - √(t - 4) が 1/2 より大きいのは t < 289/16 のとき
（√(t - 4) < √t - 1/2 の両辺は正だから，2乗して √t < 17/4）。 -/
theorem half_lt_iff {t : ℝ} (ht : 4 < t) : 1 / 2 < √t - √(t - 4) ↔ t < 289 / 16 := by
  have h₁ := sq_sqrt (by linarith : 0 ≤ t)
  have hs : 2 < √t := lt_sqrt_of_sq_lt (by linarith)
  calc 1 / 2 < √t - √(t - 4) ↔ √(t - 4) < √t - 1 / 2 := by constructor <;> intro h <;> linarith
    _ ↔ t - 4 < (√t - 1 / 2) ^ 2 := sqrt_lt' (by linarith)
    _ ↔ √t < 17 / 4 := by constructor <;> intro h <;> nlinarith
    _ ↔ t < 289 / 16 := by rw [sqrt_lt' (by norm_num)]; norm_num

/-- (2) 別解（解の公式）：t の取りうる値の範囲は 4 < t < 289/16。 -/
theorem part2 (t : ℝ) : (∃ α β, Setting t α β) ↔ t ∈ Set.Ioo 4 (289 / 16) := by
  rw [exists_setting_iff]
  constructor
  · rintro ⟨ht, u, v, hu, huv, hfu, hfv⟩
    -- 平方完成した (X - √t)² = t - 4 が相異なる2解をもつから t > 4
    have h₁ := sq_sqrt ht.le
    have hu' : (u - √t) ^ 2 = t - 4 := by linear_combination hfu + h₁
    have hv' : (v - √t) ^ 2 = t - 4 := by linear_combination hfv + h₁
    have h4 : 4 < t := by
      by_contra! h
      have hu₀ : u - √t = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (u - √t)])
      have hv₀ : v - √t = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (v - √t)])
      linarith
    refine ⟨h4, (half_lt_iff h4).1 ?_⟩
    have hs : 0 < √(t - 4) := sqrt_pos.2 (by linarith)
    rcases (eq_zero_iff h4.le u).1 hfu with h | h <;>
      rcases (eq_zero_iff h4.le v).1 hfv with h' | h' <;> linarith
  · rintro ⟨h4, ht⟩
    have hs : 0 < √(t - 4) := sqrt_pos.2 (by linarith)
    exact ⟨by linarith, √t - √(t - 4), √t + √(t - 4), (half_lt_iff h4).2 ht, by linarith,
      (eq_zero_iff h4.le _).2 (.inl rfl), (eq_zero_iff h4.le _).2 (.inr rfl)⟩

end Alt.QuadraticFormula

namespace Alt.SeparateParameter

/-- 定数分離：X > 0 のとき，X² - 2√t X + 4 = 0 は X + 4/X = 2√t と同値。 -/
theorem eq_zero_iff {t X : ℝ} (hX : 0 < X) :
    X ^ 2 - 2 * √t * X + 4 = 0 ↔ X + 4 / X = 2 * √t := by
  rw [← sub_eq_zero (b := 2 * √t),
    show X + 4 / X - 2 * √t = (X ^ 2 - 2 * √t * X + 4) / X by field_simp; ring, div_eq_zero_iff,
    or_iff_left hX.ne']

/-- X + 4/X の X > 0 での増減を見るための導関数：1 - 4/X²。 -/
theorem hasDerivAt_add_div {X : ℝ} (hX : 0 < X) :
    HasDerivAt (fun X : ℝ ↦ X + 4 / X) (1 - 4 / X ^ 2) X := by
  have h := (hasDerivAt_id' X).fun_add ((hasDerivAt_inv hX.ne').const_mul 4)
  simp only [← div_eq_mul_inv] at h
  convert h using 1
  field_simp
  ring

/-- X + 4/X は X > 0 で連続。 -/
theorem continuousOn_add_div : ContinuousOn (fun X : ℝ ↦ X + 4 / X) (Set.Ioi 0) :=
  fun _ hX ↦ (hasDerivAt_add_div hX).continuousAt.continuousWithinAt

/-- X + 4/X は 0 < X ≦ 2 で減少。 -/
theorem strictAntiOn_add_div : StrictAntiOn (fun X : ℝ ↦ X + 4 / X) (Set.Ioc 0 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (continuousOn_add_div.mono fun _ h ↦ h.1) fun X hX ↦ ?_
  rw [interior_Ioc] at hX
  have := hX.1
  rw [(hasDerivAt_add_div hX.1).deriv, sub_neg, one_lt_div (by positivity)]
  nlinarith [hX.2]

/-- X + 4/X は X ≧ 2 で増加。 -/
theorem strictMonoOn_add_div : StrictMonoOn (fun X : ℝ ↦ X + 4 / X) (Set.Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuousOn_add_div.mono fun X (h : 2 ≤ X) ↦ (by linarith : (0 : ℝ) < X)) fun X hX ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hX
  rw [(hasDerivAt_add_div (by linarith)).deriv, sub_pos, div_lt_one (by positivity)]
  nlinarith

/-- 曲線 Y = X + 4/X と直線 Y = c が X > 1/2 の範囲で相異なる2点を共有するのは 4 < c < 17/2 のとき
（X = 1/2，8 で値 17/2，X = 2 で最小値 4）。 -/
theorem exists_add_div_eq_iff (c : ℝ) :
    (∃ u v, 1 / 2 < u ∧ u < v ∧ u + 4 / u = c ∧ v + 4 / v = c) ↔ 4 < c ∧ c < 17 / 2 := by
  constructor
  · rintro ⟨u, v, hu, huv, hcu, hcv⟩
    -- u ≧ 2 なら増加の範囲に2点があって矛盾する
    have hu2 : u < 2 := by
      by_contra! h
      have : u + 4 / u < v + 4 / v := strictMonoOn_add_div h (h.trans huv.le) huv
      linarith
    have h₁ : (2 : ℝ) + 4 / 2 < u + 4 / u :=
      strictAntiOn_add_div ⟨by linarith, hu2.le⟩ (by norm_num) hu2
    have h₂ : u + 4 / u < 1 / 2 + 4 / (1 / 2) :=
      strictAntiOn_add_div (by norm_num) ⟨by linarith, hu2.le⟩ hu
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    obtain ⟨u, hu, hcu⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 2)
      (continuousOn_add_div.mono fun X hX ↦ (by linarith [hX.1] : (0 : ℝ) < X))
      (show c ∈ Set.Ioo _ _ by norm_num; exact ⟨h₁, h₂⟩)
    obtain ⟨v, hv, hcv⟩ := intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 8)
      (continuousOn_add_div.mono fun X hX ↦ (by linarith [hX.1] : (0 : ℝ) < X))
      (show c ∈ Set.Ioo _ _ by norm_num; exact ⟨h₁, h₂⟩)
    exact ⟨u, v, hu.1, hu.2.trans hv.1, hcu, hcv⟩

/-- (2) 別解（定数分離）：t の取りうる値の範囲は 4 < t < 289/16。 -/
theorem part2 (t : ℝ) : (∃ α β, Setting t α β) ↔ t ∈ Set.Ioo 4 (289 / 16) := by
  have h : (∃ u v, 1 / 2 < u ∧ u < v ∧ u ^ 2 - 2 * √t * u + 4 = 0 ∧
      v ^ 2 - 2 * √t * v + 4 = 0) ↔ 4 < 2 * √t ∧ 2 * √t < 17 / 2 := by
    rw [← exists_add_div_eq_iff]
    refine exists₂_congr fun u v ↦ and_congr_right fun hu ↦ and_congr_right fun huv ↦ ?_
    rw [eq_zero_iff (by linarith), eq_zero_iff (by linarith)]
  have h₁ : 4 < 2 * √t ↔ 4 < t := by
    rw [show 4 < 2 * √t ↔ 2 < √t by constructor <;> intro h <;> linarith,
      lt_sqrt (by norm_num)]
    norm_num
  have h₂ : 2 * √t < 17 / 2 ↔ t < 289 / 16 := by
    rw [show 2 * √t < 17 / 2 ↔ √t < 17 / 4 by constructor <;> intro h <;> linarith,
      sqrt_lt' (by norm_num)]
    norm_num
  rw [exists_setting_iff, h, h₁, h₂, Set.mem_Ioo]
  exact and_iff_right_of_imp fun h ↦ by linarith [h.1]

end Alt.SeparateParameter

namespace Alt.Factorization

/-- g(t) - 256 は t = 8 を重解にもち，g(t) - 256 = (t - 8)²(t - 20)。 -/
theorem g_sub_eq (t : ℝ) : g t - 256 = (t - 8) ^ 2 * (t - 20) := by
  unfold g
  ring

/-- (4) 別解（因数分解による評価）：y の取りうる値の範囲は 0 ≤ y ≤ 256。 -/
theorem part4 (s : ℝ) : (∃ t α β, Setting t α β ∧ y α β = s) ↔ s ∈ Set.Icc 0 256 := by
  rw [exists_y_eq_iff]
  refine ⟨?_, exists_g_eq⟩
  rintro ⟨t, ht, rfl⟩
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith [ht.1]), sub_nonpos.1 ?_⟩
  rw [g_sub_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [ht.2])

end Alt.Factorization

end NyushiMath.Keio.Y2026.Economics.Problem04
