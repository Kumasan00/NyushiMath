module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem03

/-- 等式 6∫₀² |x² - a| dx = a² - 2a + k。 -/
def Holds (k a : ℝ) : Prop := 6 * ∫ x in (0 : ℝ)..2, |x ^ 2 - a| = a ^ 2 - 2 * a + k

/-- a ≤ 0 のとき，∫₀² |x² - a| dx = 8/3 - 2a。 -/
theorem integral_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    ∫ x in (0 : ℝ)..2, |x ^ 2 - a| = 8 / 3 - 2 * a := by
  rw [intervalIntegral.integral_congr (g := fun x ↦ x ^ 2 - a)]
  · simp
    norm_num
  · intro x _
    simp only
    rw [abs_of_nonneg (by nlinarith)]

/-- 0 ≤ t ≤ 2 のとき，x = t で分けて ∫₀² |x² - t²| dx = (4/3)t³ - 2t² + 8/3。 -/
theorem integral_of_sq {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    ∫ x in (0 : ℝ)..2, |x ^ 2 - t ^ 2| = 4 / 3 * t ^ 3 - 2 * t ^ 2 + 8 / 3 := by
  have hc : Continuous fun x : ℝ ↦ |x ^ 2 - t ^ 2| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),
    intervalIntegral.integral_congr (a := 0) (b := t) (g := fun x ↦ t ^ 2 - x ^ 2),
    intervalIntegral.integral_congr (a := t) (b := 2) (g := fun x ↦ x ^ 2 - t ^ 2)]
  · simp
    ring
  · intro x hx
    rw [Set.uIcc_of_le h2] at hx
    simp only
    rw [abs_of_nonneg (by nlinarith [hx.1, hx.2])]
  · intro x hx
    rw [Set.uIcc_of_le h0] at hx
    simp only
    rw [abs_of_nonpos (by nlinarith [hx.1, hx.2])]
    ring

/-- a ≥ 4 のとき，∫₀² |x² - a| dx = 2a - 8/3。 -/
theorem integral_of_four_le {a : ℝ} (ha : 4 ≤ a) :
    ∫ x in (0 : ℝ)..2, |x ^ 2 - a| = 2 * a - 8 / 3 := by
  rw [intervalIntegral.integral_congr (g := fun x ↦ a - x ^ 2)]
  · simp
    norm_num
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only
    rw [abs_of_nonpos (by nlinarith [hx.1, hx.2])]
    ring

/-- 等式は k = g(a)（g(a) = 6∫₀² |x² - a| dx - a² + 2a）と同値。 -/
theorem holds_iff (k a : ℝ) :
    Holds k a ↔ 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a = k := by
  unfold Holds
  constructor <;> intro h <;> linarith

/-- a ≤ 0 のとき，g(a) = -(a + 5)² + 41。 -/
theorem g_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a = -(a + 5) ^ 2 + 41 := by
  rw [integral_of_nonpos ha]
  ring

/-- 0 ≤ t ≤ 2 のとき，g(t²) = -t⁴ + 8t³ - 10t² + 16。 -/
theorem g_of_sq {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - t ^ 2|) - (t ^ 2) ^ 2 + 2 * t ^ 2 =
      -t ^ 4 + 8 * t ^ 3 - 10 * t ^ 2 + 16 := by
  rw [integral_of_sq h0 h2]
  ring

/-- 0 ≤ a ≤ 4 のとき，t = √a として g(a) = -t⁴ + 8t³ - 10t² + 16。 -/
theorem g_of_mem_Icc {a : ℝ} (h0 : 0 ≤ a) (h4 : a ≤ 4) :
    6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a =
      -√a ^ 4 + 8 * √a ^ 3 - 10 * √a ^ 2 + 16 := by
  have h := g_of_sq (Real.sqrt_nonneg a) ((Real.sqrt_le_left (by norm_num)).2 (by linarith))
  rw [Real.sq_sqrt h0] at h ⊢
  exact h

/-- a ≥ 4 のとき，g(a) = -(a - 7)² + 33。 -/
theorem g_of_four_le {a : ℝ} (ha : 4 ≤ a) :
    6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a = -(a - 7) ^ 2 + 33 := by
  rw [integral_of_four_le ha]
  ring

/-- -t⁴ + 8t³ - 10t² + 16 は 0 ≤ t ≤ 1 で減少する。 -/
theorem poly_strictAntiOn :
    StrictAntiOn (fun t : ℝ ↦ -t ^ 4 + 8 * t ^ 3 - 10 * t ^ 2 + 16) (Set.Icc 0 1) := by
  intro s ⟨hs, _⟩ t ⟨_, ht⟩ hst
  have hu : 0 ≤ 1 - s := by linarith
  have hv : 0 ≤ 1 - t := by linarith
  have hQ : 0 < s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3 - 8 * (s ^ 2 + s * t + t ^ 2)
      + 10 * (s + t) := by
    nlinarith [mul_nonneg (mul_nonneg hu hs) (by linarith : (0 : ℝ) ≤ 2 - s - t),
      mul_nonneg (mul_nonneg hv (by linarith : 0 ≤ t)) (by linarith : (0 : ℝ) ≤ 2 - s - t),
      mul_nonneg hu (by linarith : 0 ≤ t), mul_nonneg hv hs,
      mul_pos (by linarith : (0 : ℝ) < 2 - s - t) (by linarith : (0 : ℝ) < s + t)]
  simp only
  nlinarith [mul_pos (sub_pos.2 hst) hQ]

/-- -t⁴ + 8t³ - 10t² + 16 は 1 ≤ t ≤ 2 で増加する。 -/
theorem poly_strictMonoOn :
    StrictMonoOn (fun t : ℝ ↦ -t ^ 4 + 8 * t ^ 3 - 10 * t ^ 2 + 16) (Set.Icc 1 2) := by
  intro s ⟨hs, _⟩ t ⟨_, ht⟩ hst
  simp only
  nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hst),
    mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 ht), sub_pos.2 hst,
    mul_nonneg (sub_nonneg.2 ht) (sub_pos.2 hst).le,
    mul_nonneg (sub_nonneg.2 hs) (sub_pos.2 hst).le]

/-- g は a ≤ -5 で増加する。 -/
theorem g_strictMonoOn_Iic :
    StrictMonoOn (fun a : ℝ ↦ 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a)
      (Set.Iic (-5)) := by
  intro a ha b hb hab
  simp only [Set.mem_Iic] at ha hb
  simp only
  rw [g_of_nonpos (by linarith), g_of_nonpos (by linarith)]
  nlinarith

/-- g は -5 ≤ a ≤ 1 で減少する。 -/
theorem g_strictAntiOn_Icc_neg_five_one :
    StrictAntiOn (fun a : ℝ ↦ 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a)
      (Set.Icc (-5) 1) := by
  rw [← Set.Icc_union_Icc_eq_Icc (b := 0) (by norm_num) (by norm_num)]
  refine StrictAntiOn.union ?_ ?_ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ hab
    simp only
    rw [g_of_nonpos ha', g_of_nonpos hb']
    nlinarith
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ hab
    simp only
    rw [g_of_mem_Icc ha (by linarith), g_of_mem_Icc hb (by linarith)]
    exact poly_strictAntiOn ⟨Real.sqrt_nonneg a, Real.sqrt_le_one.2 ha'⟩
      ⟨Real.sqrt_nonneg b, Real.sqrt_le_one.2 hb'⟩ (Real.sqrt_lt_sqrt ha hab)

/-- g は 1 ≤ a ≤ 7 で増加する。 -/
theorem g_strictMonoOn_Icc_one_seven :
    StrictMonoOn (fun a : ℝ ↦ 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a)
      (Set.Icc 1 7) := by
  rw [← Set.Icc_union_Icc_eq_Icc (b := 4) (by norm_num) (by norm_num)]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ hab
    simp only
    rw [g_of_mem_Icc (by linarith) ha', g_of_mem_Icc (by linarith) hb']
    have h2 : ∀ c : ℝ, c ≤ 4 → √c ≤ 2 := fun c hc ↦
      (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    exact poly_strictMonoOn ⟨Real.one_le_sqrt.2 ha, h2 a ha'⟩ ⟨Real.one_le_sqrt.2 hb, h2 b hb'⟩
      (Real.sqrt_lt_sqrt (by linarith) hab)
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ hab
    simp only
    rw [g_of_four_le ha, g_of_four_le hb]
    nlinarith

/-- g は a ≥ 7 で減少する。 -/
theorem g_strictAntiOn_Ici :
    StrictAntiOn (fun a : ℝ ↦ 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - a|) - a ^ 2 + 2 * a)
      (Set.Ici 7) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only
  rw [g_of_four_le (by linarith), g_of_four_le (by linarith)]
  nlinarith

/-- 集合 T の元が高々1つで，T が空でないことが条件 p と同値なら，T の元の個数は p のとき 1，
そうでないとき 0。 -/
theorem encard_eq_ite {T : Set ℝ} {p : Prop} [Decidable p] (hs : T.Subsingleton)
    (hn : T.Nonempty ↔ p) : T.encard = if p then 1 else 0 := by
  split_ifs with h
  · obtain ⟨x, hx⟩ := hn.2 h
    rw [hs.eq_singleton_of_mem hx, Set.encard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.1 (mt hn.1 h), Set.encard_empty]

/-- a < -5 の範囲の解は，k < 41 のとき1つ，そうでないとき0個。 -/
theorem encard_Iio (k : ℝ) :
    ({a | Holds k a} ∩ Set.Iio (-5)).encard = if k < 41 then 1 else 0 := by
  refine encard_eq_ite ?_ ?_
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rw [Set.mem_ofPred_eq, holds_iff] at ha hb
    exact g_strictMonoOn_Iic.injOn (Set.mem_Iic.2 (le_of_lt ha')) (Set.mem_Iic.2 (le_of_lt hb'))
      (ha.trans hb.symm)
  · constructor
    · rintro ⟨a, ha, ha'⟩
      rw [Set.mem_ofPred_eq, holds_iff, g_of_nonpos (by simp at ha'; linarith)] at ha
      simp only [Set.mem_Iio] at ha'
      nlinarith
    · intro hk
      have hs := Real.sqrt_pos.2 (sub_pos.2 hk)
      refine ⟨-5 - √(41 - k), ?_, by simp only [Set.mem_Iio]; linarith⟩
      rw [Set.mem_ofPred_eq, holds_iff, g_of_nonpos (by linarith)]
      nlinarith [Real.sq_sqrt (sub_pos.2 hk).le]

/-- -5 ≤ a < 1 の範囲の解は，13 < k ≤ 41 のとき1つ，そうでないとき0個。 -/
theorem encard_Ico_neg_five_one (k : ℝ) :
    ({a | Holds k a} ∩ Set.Ico (-5) 1).encard = if 13 < k ∧ k ≤ 41 then 1 else 0 := by
  have hg := g_strictAntiOn_Icc_neg_five_one
  have h₁ : 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - 1|) - 1 ^ 2 + 2 * 1 = 13 := by
    have := g_of_sq (t := 1) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  have h₅ : 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - (-5)|) - (-5) ^ 2 + 2 * (-5) = 41 := by
    rw [g_of_nonpos (by norm_num)]
    norm_num
  refine encard_eq_ite ?_ ?_
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rw [Set.mem_ofPred_eq, holds_iff] at ha hb
    exact hg.injOn (Set.Ico_subset_Icc_self ha') (Set.Ico_subset_Icc_self hb') (ha.trans hb.symm)
  · constructor
    · rintro ⟨a, ha, ha'⟩
      rw [Set.mem_ofPred_eq, holds_iff] at ha
      constructor
      · rw [← ha, ← h₁]
        exact hg (Set.Ico_subset_Icc_self ha') (Set.right_mem_Icc.2 (by norm_num)) ha'.2
      · rw [← ha, ← h₅]
        exact hg.antitoneOn (Set.left_mem_Icc.2 (by norm_num)) (Set.Ico_subset_Icc_self ha') ha'.1
    · rintro ⟨hk, hk'⟩
      rcases le_or_gt 16 k with h16 | h16
      · have hs := Real.sqrt_nonneg (41 - k)
        have hs' : √(41 - k) ≤ 5 := by
          rw [Real.sqrt_le_left (by norm_num)]
          linarith
        refine ⟨-5 + √(41 - k), ?_, ⟨by linarith, by linarith⟩⟩
        rw [Set.mem_ofPred_eq, holds_iff, g_of_nonpos (by linarith)]
        nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 41 - k)]
      · obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
          (f := fun t : ℝ ↦ -t ^ 4 + 8 * t ^ 3 - 10 * t ^ 2 + 16) (by fun_prop)
          ⟨by norm_num; linarith, by norm_num; linarith⟩
        have ht1' : t < 1 := lt_of_le_of_ne ht1 (by rintro rfl; norm_num at ht; linarith)
        refine ⟨t ^ 2, ?_, ⟨by nlinarith, by nlinarith⟩⟩
        rw [Set.mem_ofPred_eq, holds_iff, g_of_sq ht0 (by linarith)]
        exact ht

/-- 1 ≤ a < 7 の範囲の解は，13 ≤ k < 33 のとき1つ，そうでないとき0個。 -/
theorem encard_Ico_one_seven (k : ℝ) :
    ({a | Holds k a} ∩ Set.Ico 1 7).encard = if 13 ≤ k ∧ k < 33 then 1 else 0 := by
  have hg := g_strictMonoOn_Icc_one_seven
  have h₁ : 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - 1|) - 1 ^ 2 + 2 * 1 = 13 := by
    have := g_of_sq (t := 1) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  have h₇ : 6 * (∫ x in (0 : ℝ)..2, |x ^ 2 - 7|) - 7 ^ 2 + 2 * 7 = 33 := by
    rw [g_of_four_le (by norm_num)]
    norm_num
  refine encard_eq_ite ?_ ?_
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rw [Set.mem_ofPred_eq, holds_iff] at ha hb
    exact hg.injOn (Set.Ico_subset_Icc_self ha') (Set.Ico_subset_Icc_self hb') (ha.trans hb.symm)
  · constructor
    · rintro ⟨a, ha, ha'⟩
      rw [Set.mem_ofPred_eq, holds_iff] at ha
      constructor
      · rw [← ha, ← h₁]
        exact hg.monotoneOn (Set.left_mem_Icc.2 (by norm_num)) (Set.Ico_subset_Icc_self ha') ha'.1
      · rw [← ha, ← h₇]
        exact hg (Set.Ico_subset_Icc_self ha') (Set.right_mem_Icc.2 (by norm_num)) ha'.2
    · rintro ⟨hk, hk'⟩
      rcases le_or_gt 24 k with h24 | h24
      · have hs := Real.sqrt_pos.2 (sub_pos.2 hk')
        have hs' : √(33 - k) ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]
          linarith
        refine ⟨7 - √(33 - k), ?_, ⟨by linarith, by linarith⟩⟩
        rw [Set.mem_ofPred_eq, holds_iff, g_of_four_le (by linarith)]
        nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 33 - k)]
      · obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
          (f := fun t : ℝ ↦ -t ^ 4 + 8 * t ^ 3 - 10 * t ^ 2 + 16) (by fun_prop)
          ⟨by norm_num; linarith, by norm_num; linarith⟩
        refine ⟨t ^ 2, ?_, ⟨by nlinarith, by nlinarith⟩⟩
        rw [Set.mem_ofPred_eq, holds_iff, g_of_sq (by linarith) ht2]
        exact ht

/-- a ≥ 7 の範囲の解は，k ≤ 33 のとき1つ，そうでないとき0個。 -/
theorem encard_Ici (k : ℝ) :
    ({a | Holds k a} ∩ Set.Ici 7).encard = if k ≤ 33 then 1 else 0 := by
  refine encard_eq_ite ?_ ?_
  · intro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rw [Set.mem_ofPred_eq, holds_iff] at ha hb
    exact g_strictAntiOn_Ici.injOn ha' hb' (ha.trans hb.symm)
  · constructor
    · rintro ⟨a, ha, ha'⟩
      simp only [Set.mem_Ici] at ha'
      rw [Set.mem_ofPred_eq, holds_iff, g_of_four_le (by linarith)] at ha
      nlinarith
    · intro hk
      have hs := Real.sqrt_nonneg (33 - k)
      refine ⟨7 + √(33 - k), ?_, by simp only [Set.mem_Ici]; linarith⟩
      rw [Set.mem_ofPred_eq, holds_iff, g_of_four_le (by linarith)]
      nlinarith [Real.sq_sqrt (sub_nonneg.2 hk)]

/-- 等式が成り立つ実数 a がちょうど 4 つ存在するのは，13 < k < 33 のとき。 -/
theorem main (k : ℝ) : {a : ℝ | Holds k a}.encard = 4 ↔ k ∈ Set.Ioo 13 33 := by
  set S := {a : ℝ | Holds k a}
  have hS : S = (((S ∩ Set.Iio (-5)) ∪ (S ∩ Set.Ico (-5) 1)) ∪ (S ∩ Set.Ico 1 7)) ∪
      (S ∩ Set.Ici 7) := by
    ext a
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, Set.mem_Ici]
    constructor
    · intro h
      rcases lt_or_ge a (-5) with h1 | h1 <;> rcases lt_or_ge a 1 with h2 | h2 <;>
        rcases lt_or_ge a 7 with h3 | h3 <;> simp_all
    · rintro (((h | h) | h) | h) <;> exact h.1
  rw [hS, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq, encard_Iio,
    encard_Ico_neg_five_one, encard_Ico_one_seven, encard_Ici]
  · split_ifs <;> simp only [Set.mem_Ioo] <;> norm_num <;> grind
  all_goals
    rw [Set.disjoint_left]
    intro a ha ha'
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico, Set.mem_Ici] at ha ha'
    grind

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem03
