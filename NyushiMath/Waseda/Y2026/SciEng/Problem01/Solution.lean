module

public import Mathlib
import NyushiMath.Lib.LocalExtremum

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem01

open Real Set

/-- 関数 f(x) = 8^x - (15/2)・4^x + (63/4)・2^x - 57/8。 -/
noncomputable def f (x : ℝ) : ℝ :=
  (8 : ℝ) ^ x - 15 / 2 * (4 : ℝ) ^ x + 63 / 4 * (2 : ℝ) ^ x - 57 / 8

/-- (2) の条件：a ≤ x ≤ b における f(x) の最大値が M = 3，最小値が m = -1 となる実数の組 (a, b) 全体
（(1) の答えを代入）。 -/
def pairs : Set (ℝ × ℝ) :=
  {p | IsGreatest (f '' Icc p.1 p.2) 3 ∧ IsLeast (f '' Icc p.1 p.2) (-1)}

/-- (2) の対象：(2) の条件を満たす組 (a, b) のうち，b - a が最小となる組全体。 -/
def minPairs : Set (ℝ × ℝ) :=
  {p ∈ pairs | ∀ q ∈ pairs, p.2 - p.1 ≤ q.2 - q.1}

/-- 2^x = t とおいた関数 g(t) = t³ - (15/2)t² + (63/4)t - 57/8。 -/
noncomputable def g (t : ℝ) : ℝ := t ^ 3 - 15 / 2 * t ^ 2 + 63 / 4 * t - 57 / 8

/-- 8^x = (2^x)³，4^x = (2^x)² だから，f(x) = g(2^x)。 -/
theorem f_eq_g (x : ℝ) : f x = g ((2 : ℝ) ^ x) := by
  have h4 : (4 : ℝ) ^ x = ((2 : ℝ) ^ x) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, rpow_pow_comm (by norm_num)]
  have h8 : (8 : ℝ) ^ x = ((2 : ℝ) ^ x) ^ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, rpow_pow_comm (by norm_num)]
  rw [f, g, h4, h8]

/-- g'(t) = 3t² - 15t + 63/4 = (3/4)(2t - 3)(2t - 7)。 -/
theorem hasDerivAt_g (t : ℝ) : HasDerivAt g (3 / 4 * (2 * t - 3) * (2 * t - 7)) t := by
  have h := ((((hasDerivAt_id t).pow 3).sub (((hasDerivAt_id t).pow 2).const_mul (15 / 2))).add
    ((hasDerivAt_id t).const_mul (63 / 4))).sub_const (57 / 8)
  refine h.congr_deriv ?_
  simp only [id_eq]
  norm_num
  ring

/-- g は連続。 -/
theorem continuous_g : Continuous g := by
  unfold g
  fun_prop

/-- t < 3/2 で g'(t) > 0 だから，g は t ≤ 3/2 で増加する。 -/
theorem strictMonoOn_g_Iic : StrictMonoOn g (Iic (3 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_g.continuousOn
  intro t ht
  rw [interior_Iic, mem_Iio] at ht
  rw [(hasDerivAt_g t).deriv]
  nlinarith

/-- 3/2 < t < 7/2 で g'(t) < 0 だから，g は 3/2 ≤ t ≤ 7/2 で減少する。 -/
theorem strictAntiOn_g_Icc : StrictAntiOn g (Icc (3 / 2) (7 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_g.continuousOn
  intro t ht
  rw [interior_Icc, mem_Ioo] at ht
  rw [(hasDerivAt_g t).deriv]
  nlinarith

/-- t > 7/2 で g'(t) > 0 だから，g は t ≥ 7/2 で増加する。 -/
theorem strictMonoOn_g_Ici : StrictMonoOn g (Ici (7 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_g.continuousOn
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_g t).deriv]
  nlinarith

/-- t = 2^x は増加する。 -/
theorem strictMono_two_rpow : StrictMono fun x : ℝ ↦ (2 : ℝ) ^ x :=
  strictMono_rpow_of_base_gt_one (by norm_num)

/-- t > 0 のとき，2^x = t となる x は log₂ t。 -/
theorem two_rpow_logb {t : ℝ} (ht : 0 < t) : (2 : ℝ) ^ logb 2 t = t :=
  rpow_logb (by norm_num) (by norm_num) ht

/-- f は 2^x ≤ 3/2，すなわち x ≤ log₂(3/2) で増加する。 -/
theorem strictMonoOn_f_Iic : StrictMonoOn f (Iic (logb 2 (3 / 2))) := by
  have hmaps (x : ℝ) (hx : x ≤ logb 2 (3 / 2)) : (2 : ℝ) ^ x ≤ 3 / 2 :=
    (strictMono_two_rpow.monotone hx).trans_eq (two_rpow_logb (by norm_num))
  intro x hx y hy hxy
  rw [f_eq_g, f_eq_g]
  exact strictMonoOn_g_Iic (hmaps x hx) (hmaps y hy) (strictMono_two_rpow hxy)

/-- f は 3/2 ≤ 2^x ≤ 7/2，すなわち log₂(3/2) ≤ x ≤ log₂(7/2) で減少する。 -/
theorem strictAntiOn_f_Icc : StrictAntiOn f (Icc (logb 2 (3 / 2)) (logb 2 (7 / 2))) := by
  have hmaps (x : ℝ) (hx : x ∈ Icc (logb 2 (3 / 2)) (logb 2 (7 / 2))) :
      (2 : ℝ) ^ x ∈ Icc (3 / 2 : ℝ) (7 / 2) :=
    ⟨(two_rpow_logb (by norm_num)).symm.trans_le (strictMono_two_rpow.monotone hx.1),
      (strictMono_two_rpow.monotone hx.2).trans_eq (two_rpow_logb (by norm_num))⟩
  intro x hx y hy hxy
  rw [f_eq_g, f_eq_g]
  exact strictAntiOn_g_Icc (hmaps x hx) (hmaps y hy) (strictMono_two_rpow hxy)

/-- f は 2^x ≥ 7/2，すなわち x ≥ log₂(7/2) で増加する。 -/
theorem strictMonoOn_f_Ici : StrictMonoOn f (Ici (logb 2 (7 / 2))) := by
  have hmaps (x : ℝ) (hx : logb 2 (7 / 2) ≤ x) : 7 / 2 ≤ (2 : ℝ) ^ x :=
    (two_rpow_logb (by norm_num)).symm.trans_le (strictMono_two_rpow.monotone hx)
  intro x hx y hy hxy
  rw [f_eq_g, f_eq_g]
  exact strictMonoOn_g_Ici (hmaps x hx) (hmaps y hy) (strictMono_two_rpow hxy)

/-- log₂(3/2) < log₂(7/2)。 -/
theorem logb_lt_logb : logb 2 (3 / 2) < logb 2 (7 / 2) :=
  Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- 増減表から，f が極大となるのは x = log₂(3/2) のときだけ。 -/
theorem isLocalMax_f_iff (x : ℝ) : IsLocalMax f x ↔ x = logb 2 (3 / 2) := by
  constructor
  · intro h
    rcases lt_trichotomy x (logb 2 (3 / 2)) with hx | hx | hx
    · exact absurd h (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨le_rfl, hx⟩
        (strictMonoOn_f_Iic.mono Icc_subset_Iic_self))
    · exact hx
    · rcases le_or_gt x (logb 2 (7 / 2)) with hx' | hx'
      · exact absurd h (NyushiMath.not_isLocalMax_of_strictAntiOn ⟨hx, hx'⟩ strictAntiOn_f_Icc)
      · exact absurd h (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨hx'.le, lt_add_one x⟩
          (strictMonoOn_f_Ici.mono Icc_subset_Ici_self))
  · rintro rfl
    exact isLocalMax_of_mono_anti (sub_one_lt _) logb_lt_logb
      (strictMonoOn_f_Iic.monotoneOn.mono Ioc_subset_Iic_self)
      (strictAntiOn_f_Icc.antitoneOn.mono Ico_subset_Icc_self)

/-- 増減表から，f が極小となるのは x = log₂(7/2) のときだけ。 -/
theorem isLocalMin_f_iff (x : ℝ) : IsLocalMin f x ↔ x = logb 2 (7 / 2) := by
  constructor
  · intro h
    rcases lt_trichotomy x (logb 2 (7 / 2)) with hx | hx | hx
    · rcases le_or_gt x (logb 2 (3 / 2)) with hx' | hx'
      · exact absurd h (NyushiMath.not_isLocalMin_of_strictMonoOn ⟨sub_one_lt x, hx'⟩
          (strictMonoOn_f_Iic.mono Icc_subset_Iic_self))
      · exact absurd h (NyushiMath.not_isLocalMin_of_strictAntiOn ⟨hx'.le, hx⟩
          strictAntiOn_f_Icc)
    · exact hx
    · exact absurd h (NyushiMath.not_isLocalMin_of_strictMonoOn ⟨hx, le_rfl⟩
        (strictMonoOn_f_Ici.mono Icc_subset_Ici_self))
  · rintro rfl
    exact isLocalMin_of_anti_mono logb_lt_logb (lt_add_one _)
      (strictAntiOn_f_Icc.antitoneOn.mono Ioc_subset_Icc_self)
      (strictMonoOn_f_Ici.monotoneOn.mono Ico_subset_Ici_self)

/-- f(log₂(3/2)) = g(3/2) = 3。 -/
theorem f_logb_three_div_two : f (logb 2 (3 / 2)) = 3 := by
  rw [f_eq_g, two_rpow_logb (by norm_num), g]
  norm_num

/-- f(log₂(7/2)) = g(7/2) = -1。 -/
theorem f_logb_seven_div_two : f (logb 2 (7 / 2)) = -1 := by
  rw [f_eq_g, two_rpow_logb (by norm_num), g]
  norm_num

/-- (1) f(x) の極大値は M = 3 だけ，極小値は m = -1 だけである。 -/
theorem part1 : f '' {x | IsLocalMax f x} = {3} ∧ f '' {x | IsLocalMin f x} = {-1} := by
  simp only [isLocalMax_f_iff, isLocalMin_f_iff, ofPred_eq_eq_singleton, image_singleton,
    f_logb_three_div_two, f_logb_seven_div_two, and_self]

/-- g(t) - 3 = (t - 3/2)²(t - 9/2)。 -/
theorem g_sub_three (t : ℝ) : g t - 3 = (t - 3 / 2) ^ 2 * (t - 9 / 2) := by
  rw [g]
  ring

/-- g(t) + 1 = (t - 7/2)²(t - 1/2)。 -/
theorem g_add_one (t : ℝ) : g t + 1 = (t - 7 / 2) ^ 2 * (t - 1 / 2) := by
  rw [g]
  ring

/-- g(t) = 3 となるのは t = 3/2, 9/2 のとき。 -/
theorem g_eq_three_iff (t : ℝ) : g t = 3 ↔ t = 3 / 2 ∨ t = 9 / 2 := by
  rw [← sub_eq_zero, g_sub_three, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- g(t) = -1 となるのは t = 1/2, 7/2 のとき。 -/
theorem g_eq_neg_one_iff (t : ℝ) : g t = -1 ↔ t = 1 / 2 ∨ t = 7 / 2 := by
  rw [← add_eq_zero_iff_eq_neg, g_add_one, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero,
    or_comm]

/-- (a, b) が (2) の条件を満たすなら，2^a ≤ t ≤ 2^b は g(t) = 3 となる t と g(t) = -1 となる t を含むから，
区間 [1/2, 3/2]，[3/2, 7/2]，[7/2, 9/2] のどれかを含む。 -/
theorem cases_of_mem_pairs {a b : ℝ} (h : (a, b) ∈ pairs) :
    ((2 : ℝ) ^ a ≤ 1 / 2 ∧ 3 / 2 ≤ (2 : ℝ) ^ b) ∨ ((2 : ℝ) ^ a ≤ 3 / 2 ∧ 7 / 2 ≤ (2 : ℝ) ^ b) ∨
      ((2 : ℝ) ^ a ≤ 7 / 2 ∧ 9 / 2 ≤ (2 : ℝ) ^ b) := by
  obtain ⟨⟨⟨x, hx, hfx⟩, -⟩, ⟨⟨y, hy, hfy⟩, -⟩⟩ := h
  have hax := strictMono_two_rpow.monotone hx.1
  have hxb := strictMono_two_rpow.monotone hx.2
  have hay := strictMono_two_rpow.monotone hy.1
  have hyb := strictMono_two_rpow.monotone hy.2
  dsimp only at hax hxb hay hyb
  rw [f_eq_g, g_eq_three_iff] at hfx
  rw [f_eq_g, g_eq_neg_one_iff] at hfy
  rcases hfx with hfx | hfx <;> rcases hfy with hfy | hfy <;> rw [hfx] at hax hxb <;>
    rw [hfy] at hay hyb
  · exact Or.inl ⟨hay, hxb⟩
  · exact Or.inr (Or.inl ⟨hax, hyb⟩)
  · exact Or.inl ⟨hay, by linarith⟩
  · exact Or.inr (Or.inr ⟨hay, hxb⟩)

/-- 3 > 7/3 > 9/7 だから，(2) の条件を満たす (a, b) では 2^b / 2^a ≧ 9/7。 -/
theorem ratio_le_of_mem_pairs {a b : ℝ} (h : (a, b) ∈ pairs) :
    9 / 7 ≤ (2 : ℝ) ^ b / (2 : ℝ) ^ a := by
  rw [le_div_iff₀ (by positivity)]
  rcases cases_of_mem_pairs h with h | h | h <;> linarith

/-- (2) の条件を満たす (a, b) で 2^b / 2^a = 9/7 となるのは，(2^a, 2^b) = (7/2, 9/2) のときだけ。 -/
theorem eq_of_mem_pairs_of_ratio_eq {a b : ℝ} (h : (a, b) ∈ pairs)
    (hab : (2 : ℝ) ^ b / (2 : ℝ) ^ a = 9 / 7) : (2 : ℝ) ^ a = 7 / 2 ∧ (2 : ℝ) ^ b = 9 / 2 := by
  have ha : 0 < (2 : ℝ) ^ a := by positivity
  rw [div_eq_iff ha.ne'] at hab
  rcases cases_of_mem_pairs h with h | h | h <;> constructor <;> linarith

/-- b - a の大小は 2^(b - a) = 2^b / 2^a の大小と一致する。 -/
theorem sub_le_sub_iff_ratio (a b c d : ℝ) :
    b - a ≤ d - c ↔ (2 : ℝ) ^ b / (2 : ℝ) ^ a ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ c := by
  rw [← rpow_sub (by norm_num), ← rpow_sub (by norm_num), strictMono_two_rpow.le_iff_le]

/-- 2^a = 7/2 となるのは a = log₂ 7 - 1 のとき。 -/
theorem two_rpow_eq_seven_div_two_iff (a : ℝ) : (2 : ℝ) ^ a = 7 / 2 ↔ a = logb 2 7 - 1 := by
  rw [← logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num),
    logb_div (by norm_num) (by norm_num), logb_self_eq_one (by norm_num), eq_comm]

/-- 2^b = 9/2 となるのは b = 2 log₂ 3 - 1 のとき。 -/
theorem two_rpow_eq_nine_div_two_iff (b : ℝ) : (2 : ℝ) ^ b = 9 / 2 ↔ b = 2 * logb 2 3 - 1 := by
  rw [← logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by norm_num),
    logb_div (by norm_num) (by norm_num), logb_self_eq_one (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, logb_pow, eq_comm]
  norm_num

/-- 2^a = 7/2，2^b = 9/2 のとき，7/2 ≤ t ≤ 9/2 で -1 ≤ g(t) ≤ 3 だから，(a, b) は (2) の条件を満たす。 -/
theorem mem_pairs {a b : ℝ} (ha : (2 : ℝ) ^ a = 7 / 2) (hb : (2 : ℝ) ^ b = 9 / 2) :
    (a, b) ∈ pairs := by
  have hab : a ≤ b := by
    rw [← strictMono_two_rpow.le_iff_le, ha, hb]
    norm_num
  refine ⟨⟨⟨b, right_mem_Icc.2 hab, ?_⟩, ?_⟩, ⟨⟨a, left_mem_Icc.2 hab, ?_⟩, ?_⟩⟩
  · rw [f_eq_g, g_eq_three_iff]
    exact Or.inr hb
  · rintro _ ⟨x, hx, rfl⟩
    have hxb : (2 : ℝ) ^ x ≤ 9 / 2 := (strictMono_two_rpow.monotone hx.2).trans_eq hb
    rw [f_eq_g, ← sub_nonpos, g_sub_three]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  · rw [f_eq_g, g_eq_neg_one_iff]
    exact Or.inr ha
  · rintro _ ⟨x, hx, rfl⟩
    have hax : 7 / 2 ≤ (2 : ℝ) ^ x := ha.symm.trans_le (strictMono_two_rpow.monotone hx.1)
    rw [f_eq_g, neg_le_iff_add_nonneg, g_add_one]
    exact mul_nonneg (sq_nonneg _) (by linarith)

/-- (2) a ≤ x ≤ b における f(x) の最大値が M，最小値が m となる組 (a, b) のうち，b - a が最小となる組は
(a, b) = (log₂ 7 - 1, 2 log₂ 3 - 1) だけである。 -/
theorem part2 : minPairs = {(logb 2 7 - 1, 2 * logb 2 3 - 1)} := by
  have ha := (two_rpow_eq_seven_div_two_iff _).2 rfl
  have hb := (two_rpow_eq_nine_div_two_iff _).2 rfl
  have hmem := mem_pairs ha hb
  have hratio : (2 : ℝ) ^ (2 * logb 2 3 - 1) / (2 : ℝ) ^ (logb 2 7 - 1) = 9 / 7 := by
    rw [ha, hb]
    norm_num
  ext ⟨a, b⟩
  rw [mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hab, hmin⟩
    have hle := hmin _ hmem
    rw [sub_le_sub_iff_ratio, hratio] at hle
    obtain ⟨h1, h2⟩ := eq_of_mem_pairs_of_ratio_eq hab (hle.antisymm (ratio_le_of_mem_pairs hab))
    exact ⟨(two_rpow_eq_seven_div_two_iff a).1 h1, (two_rpow_eq_nine_div_two_iff b).1 h2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hmem, fun q hq ↦ ?_⟩
    rw [sub_le_sub_iff_ratio, hratio]
    exact ratio_le_of_mem_pairs hq

namespace Alt.Factorization

/-- f'(x) = g'(2^x)・2^x log 2 だから，f が x で極値をとるなら 2^x = 3/2 または 2^x = 7/2。 -/
theorem two_rpow_eq_of_isLocalExtr {x : ℝ} (h : IsLocalExtr f x) :
    (2 : ℝ) ^ x = 3 / 2 ∨ (2 : ℝ) ^ x = 7 / 2 := by
  have hd : HasDerivAt f _ x := ((hasDerivAt_g ((2 : ℝ) ^ x)).comp x
    (hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) x).hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall f_eq_g)
  have h0 := h.hasDerivAt_eq_zero hd
  have hpos : 0 < (2 : ℝ) ^ x * log 2 := mul_pos (by positivity) (log_pos (by norm_num))
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hpos.ne') with h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- 2^x < 9/2 の範囲では f(x) - 3 = (2^x - 3/2)²(2^x - 9/2) ≤ 0 で，等号は 2^x = 3/2 のときだけ。 -/
theorem f_lt_three {x : ℝ} (hx : (2 : ℝ) ^ x < 9 / 2) (hx' : (2 : ℝ) ^ x ≠ 3 / 2) : f x < 3 := by
  rw [f_eq_g, ← sub_neg, g_sub_three]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.2 hx')) (by linarith)

/-- 2^x > 1/2 の範囲では f(x) + 1 = (2^x - 7/2)²(2^x - 1/2) ≥ 0 で，等号は 2^x = 7/2 のときだけ。 -/
theorem neg_one_lt_f {x : ℝ} (hx : 1 / 2 < (2 : ℝ) ^ x) (hx' : (2 : ℝ) ^ x ≠ 7 / 2) :
    -1 < f x := by
  rw [f_eq_g, neg_lt_iff_pos_add, g_add_one]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hx')) (by linarith)

/-- f が極大となるのは x = log₂(3/2) のときだけ（x = log₂(7/2) では，その右側で f(x) > -1 だから
極大でない）。 -/
theorem isLocalMax_f_iff (x : ℝ) : IsLocalMax f x ↔ x = logb 2 (3 / 2) := by
  have h32 : (2 : ℝ) ^ logb 2 (3 / 2) = 3 / 2 := two_rpow_logb (by norm_num)
  have h72 : (2 : ℝ) ^ logb 2 (7 / 2) = 7 / 2 := two_rpow_logb (by norm_num)
  constructor
  · intro h
    rcases two_rpow_eq_of_isLocalExtr h.isExtrFilter with hx | hx
    · exact strictMono_two_rpow.injective (hx.trans h32.symm)
    · obtain rfl : x = logb 2 (7 / 2) := strictMono_two_rpow.injective (hx.trans h72.symm)
      refine absurd h (NyushiMath.not_isLocalMax_of_right ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 7 / 2 < (2 : ℝ) ^ y := h72.symm.trans_lt (strictMono_two_rpow hy)
      rw [f_logb_seven_div_two]
      exact neg_one_lt_f (by linarith) hy'.ne'
  · rintro rfl
    have hlt : logb 2 (3 / 2) < logb 2 (9 / 2) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    filter_upwards [Iio_mem_nhds hlt] with y hy
    have hy' : (2 : ℝ) ^ y < 9 / 2 :=
      (strictMono_two_rpow hy).trans_eq (two_rpow_logb (by norm_num))
    rw [f_logb_three_div_two]
    by_cases hy32 : (2 : ℝ) ^ y = 3 / 2
    · exact (by rw [f_eq_g, g_eq_three_iff]; exact Or.inl hy32 : f y = 3).le
    · exact (f_lt_three hy' hy32).le

/-- f が極小となるのは x = log₂(7/2) のときだけ（x = log₂(3/2) では，その左側で f(x) < 3 だから
極小でない）。 -/
theorem isLocalMin_f_iff (x : ℝ) : IsLocalMin f x ↔ x = logb 2 (7 / 2) := by
  have h32 : (2 : ℝ) ^ logb 2 (3 / 2) = 3 / 2 := two_rpow_logb (by norm_num)
  have h72 : (2 : ℝ) ^ logb 2 (7 / 2) = 7 / 2 := two_rpow_logb (by norm_num)
  constructor
  · intro h
    rcases two_rpow_eq_of_isLocalExtr h.isExtrFilter with hx | hx
    · obtain rfl : x = logb 2 (3 / 2) := strictMono_two_rpow.injective (hx.trans h32.symm)
      refine absurd h (NyushiMath.not_isLocalMin_of_left ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : (2 : ℝ) ^ y < 3 / 2 := (strictMono_two_rpow hy).trans_eq h32
      rw [f_logb_three_div_two]
      exact f_lt_three (by linarith) hy'.ne
    · exact strictMono_two_rpow.injective (hx.trans h72.symm)
  · rintro rfl
    have hlt : logb 2 (1 / 2) < logb 2 (7 / 2) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    filter_upwards [Ioi_mem_nhds hlt] with y hy
    have hy' : 1 / 2 < (2 : ℝ) ^ y :=
      (two_rpow_logb (by norm_num)).symm.trans_lt (strictMono_two_rpow hy)
    rw [f_logb_seven_div_two]
    by_cases hy72 : (2 : ℝ) ^ y = 7 / 2
    · exact (by rw [f_eq_g, g_eq_neg_one_iff]; exact Or.inr hy72 : f y = -1).ge
    · exact (neg_one_lt_f hy' hy72).le

/-- (1) 別解（因数分解）：f(x) の極大値は M = 3 だけ，極小値は m = -1 だけである。
極値の候補を f'(x) = 0 で絞り，f(x) - 3 と f(x) + 1 の因数分解から極大・極小を判定する。 -/
theorem part1 : f '' {x | IsLocalMax f x} = {3} ∧ f '' {x | IsLocalMin f x} = {-1} := by
  simp only [isLocalMax_f_iff, isLocalMin_f_iff, ofPred_eq_eq_singleton, image_singleton,
    f_logb_three_div_two, f_logb_seven_div_two, and_self]

end Alt.Factorization

end NyushiMath.Waseda.Y2026.SciEng.Problem01
