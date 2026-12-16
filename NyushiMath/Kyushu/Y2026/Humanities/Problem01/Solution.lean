module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween

/-!
# 九州大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Humanities.Problem01

open MeasureTheory

/-- (1) の関数 f(x) = 2x³ + 3x² - 36x + 1。 -/
def f (x : ℝ) : ℝ := 2 * x ^ 3 + 3 * x ^ 2 - 36 * x + 1

/-- f'(x) = 6x² + 6x - 36。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (6 * x ^ 2 + 6 * x - 36) x := by
  have h := ((((hasDerivAt_pow 3 x).const_mul 2).add ((hasDerivAt_pow 2 x).const_mul 3)).sub
    ((hasDerivAt_id x).const_mul 36)).add_const 1
  convert h using 1
  · ext y
    simp [f]
  · simp
    ring

/-- f'(x) = 6(x + 3)(x - 2)。 -/
theorem deriv_f (x : ℝ) : deriv f x = 6 * (x + 3) * (x - 2) := by
  rw [(hasDerivAt_f x).deriv]
  ring

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- f'(x) = 0 となるのは x = -3, 2。 -/
theorem deriv_f_eq_zero_iff (x : ℝ) : deriv f x = 0 ↔ x = -3 ∨ x = 2 := by
  rw [deriv_f]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- x < -3 で f'(x) > 0 だから，f は x ≤ -3 で増加する。 -/
theorem strictMonoOn_Iic : StrictMonoOn f (Set.Iic (-3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_f.continuousOn
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv_f]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- -3 < x < 2 で f'(x) < 0 だから，f は -3 ≤ x ≤ 2 で減少する。 -/
theorem strictAntiOn_Icc : StrictAntiOn f (Set.Icc (-3) 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- x > 2 で f'(x) > 0 だから，f は x ≥ 2 で増加する。 -/
theorem strictMonoOn_Ici : StrictMonoOn f (Set.Ici 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f.continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f]
  exact mul_pos (by linarith) (by linarith)

/-- f は x = -3 で極大（x ≤ -3 で増加，-3 ≤ x ≤ 2 で減少）。 -/
theorem isLocalMax_neg_three : IsLocalMax f (-3) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-4 : ℝ) < -3) (by norm_num : (-3 : ℝ) < 2)]
    with y hy
  rcases le_total y (-3) with h | h
  · exact strictMonoOn_Iic.monotoneOn h (Set.mem_Iic.2 le_rfl) h
  · exact strictAntiOn_Icc.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨h, hy.2.le⟩ h

/-- f は x = 2 で極小（-3 ≤ x ≤ 2 で減少，x ≥ 2 で増加）。 -/
theorem isLocalMin_two : IsLocalMin f 2 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-3 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
    with y hy
  rcases le_total y 2 with h | h
  · exact strictAntiOn_Icc.antitoneOn ⟨hy.1.le, h⟩ ⟨by norm_num, le_rfl⟩ h
  · exact strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 le_rfl) h h

/-- f は x = 2 で極大でない（x > 2 で f(x) > f(2)）。 -/
theorem not_isLocalMax_two : ¬IsLocalMax f 2 :=
  NyushiMath.not_isLocalMax_of_right (eventually_nhdsWithin_of_forall fun y (hy : 2 < y) ↦
    strictMonoOn_Ici (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy)

/-- f は x = -3 で極小でない（-3 < x < 2 で f(x) < f(-3)）。 -/
theorem not_isLocalMin_neg_three : ¬IsLocalMin f (-3) :=
  NyushiMath.not_isLocalMin_of_right (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-3 : ℝ) < 2)] with y hy
    exact strictAntiOn_Icc ⟨le_rfl, by norm_num⟩ ⟨hy.1.le, hy.2.le⟩ hy.1)

/-- (1) f が極大値をとるのは x = -3 のときだけで極大値は 82，極小値をとるのは x = 2 のときだけで
極小値は -43。 -/
theorem part1 :
    {x | IsLocalMax f x} = {-3} ∧ {x | IsLocalMin f x} = {2} ∧ f (-3) = 82 ∧ f 2 = -43 := by
  refine ⟨?_, ?_, by norm_num [f], by norm_num [f]⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases (deriv_f_eq_zero_iff x).1 h.deriv_eq_zero with rfl | rfl
      · rfl
      · exact absurd h not_isLocalMax_two
    · rintro rfl
      exact isLocalMax_neg_three
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases (deriv_f_eq_zero_iff x).1 h.deriv_eq_zero with rfl | rfl
      · exact absurd h not_isLocalMin_neg_three
      · rfl
    · rintro rfl
      exact isLocalMin_two

/-- 曲線 C: y = |x² - 1|。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = |p.1 ^ 2 - 1|}

/-- 直線 l：点 (-1, 0) を通り，傾きが 1 の直線。 -/
def l : Set (ℝ × ℝ) := {p | p.2 = 1 * (p.1 - (-1)) + 0}

/-- C と l で囲まれる領域：C 上にも l 上にもない点のうち，C と l を横切らずに行ける範囲
（C と l の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を
含む）。 -/
def enclosed : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ l ∧ Bornology.IsBounded (connectedComponentIn (C ∪ l)ᶜ p)}

/-- 直線 l の方程式は y = x + 1。 -/
theorem mem_l (p : ℝ × ℝ) : p ∈ l ↔ p.2 = p.1 + 1 := by
  change p.2 = 1 * (p.1 - (-1)) + 0 ↔ _
  constructor <;> intro h <;> linarith

/-- -1 ≤ x ≤ 1 では |x² - 1| = 1 - x²。 -/
theorem abs_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : |x ^ 2 - 1| = 1 - x ^ 2 := by
  rw [abs_of_nonpos (by nlinarith [hx.1, hx.2])]
  ring

/-- x ≤ -1 または x ≥ 1 では |x² - 1| = x² - 1。 -/
theorem abs_eq_of_one_le_sq {x : ℝ} (hx : 1 ≤ x ^ 2) : |x ^ 2 - 1| = x ^ 2 - 1 :=
  abs_of_nonneg (by linarith)

/-- -1 < x < 0 では C が l より上にある：(1 - x²) - (x + 1) = -x(x + 1) > 0。 -/
theorem lt_abs_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1) 0) : x + 1 < |x ^ 2 - 1| := by
  rw [abs_eq_of_mem_Icc ⟨hx.1.le, by linarith [hx.2]⟩]
  nlinarith [mul_pos (neg_pos.2 hx.2) (by linarith [hx.1] : (0 : ℝ) < x + 1)]

/-- -1 ≤ x ≤ 0 では C が l より上（l 上を含む）にある：(1 - x²) - (x + 1) = -x(x + 1) ≥ 0。 -/
theorem le_abs_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1) 0) : x + 1 ≤ |x ^ 2 - 1| := by
  rw [abs_eq_of_mem_Icc ⟨hx.1, by linarith [hx.2]⟩]
  nlinarith [mul_nonneg (neg_nonneg.2 hx.2) (by linarith [hx.1] : (0 : ℝ) ≤ x + 1)]

/-- 0 ≤ x ≤ 2 では l が C より上にある：0 ≤ x ≤ 1 で (x + 1) - (1 - x²) = x(x + 1) ≥ 0，
1 ≤ x ≤ 2 で (x + 1) - (x² - 1) = (2 - x)(x + 1) ≥ 0。 -/
theorem abs_le_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 2) : |x ^ 2 - 1| ≤ x + 1 := by
  rcases le_total x 1 with h | h
  · rw [abs_eq_of_mem_Icc ⟨by linarith [hx.1], h⟩]
    nlinarith [hx.1]
  · rw [abs_eq_of_one_le_sq (by nlinarith)]
    nlinarith [hx.2]

/-- 0 < x < 2 では l が C より真に上にある。 -/
theorem abs_lt_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 2) : |x ^ 2 - 1| < x + 1 := by
  rcases le_total x 1 with h | h
  · rw [abs_eq_of_mem_Icc ⟨by linarith [hx.1], h⟩]
    nlinarith [hx.1]
  · rw [abs_eq_of_one_le_sq (by nlinarith)]
    nlinarith [hx.2]

/-- x ↦ |x² - 1| は連続。 -/
theorem continuous_abs_sq_sub_one : Continuous fun x : ℝ ↦ |x ^ 2 - 1| := by
  fun_prop

/-- C と l で囲まれる領域は，-1 ≤ x ≤ 0 で x + 1 ≤ y ≤ |x² - 1| の部分と，0 ≤ x ≤ 2 で
|x² - 1| ≤ y ≤ x + 1 の部分の和（C と l の交点は (-1, 0)，(0, 1)，(2, 3)）。 -/
theorem enclosed_eq :
    enclosed = {p | p.1 ∈ Set.Icc (-1) 0 ∧ p.2 ∈ Set.Icc (p.1 + 1) |p.1 ^ 2 - 1|} ∪
      {p | p.1 ∈ Set.Icc 0 2 ∧ p.2 ∈ Set.Icc |p.1 ^ 2 - 1| (p.1 + 1)} := by
  have hc₁ : Continuous fun x : ℝ ↦ x + 1 := by fun_prop
  have hc₂ := continuous_abs_sq_sub_one
  -- 左の部分 R₁ は C ∪ l の補集合の連結成分
  have hR₁S : regionBetween (fun x ↦ x + 1) (fun x ↦ |x ^ 2 - 1|) (Set.Ioo (-1) 0) ⊆
      (C ∪ l)ᶜ := by
    rintro ⟨a, b⟩ ⟨_, h₁, h₂⟩ (h | h)
    · change b = |a ^ 2 - 1| at h
      exact absurd h h₂.ne
    · rw [mem_l] at h
      exact absurd h h₁.ne'
  have hK₁ : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc (-1) 0 →
      q.2 ∈ Set.Icc ((fun x ↦ x + 1) q.1) ((fun x ↦ |x ^ 2 - 1|) q.1) → q ∈ (C ∪ l)ᶜ →
      q ∈ regionBetween (fun x ↦ x + 1) (fun x ↦ |x ^ 2 - 1|) (Set.Ioo (-1) 0) := by
    rintro ⟨a, b⟩ ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ hq
    have hc : b ≠ |a ^ 2 - 1| := fun h ↦ hq (Or.inl h)
    have hl : b ≠ a + 1 := fun h ↦ hq (Or.inr ((mem_l _).2 h))
    have hb₁' : a + 1 < b := lt_of_le_of_ne hb₁ (Ne.symm hl)
    have hb₂' : b < |a ^ 2 - 1| := lt_of_le_of_ne hb₂ hc
    refine ⟨⟨lt_of_le_of_ne ha₁ ?_, lt_of_le_of_ne ha₂ ?_⟩, hb₁', hb₂'⟩
    · rintro h
      change -1 = a at h
      subst h
      norm_num at hb₁' hb₂'
      linarith
    · rintro rfl
      norm_num at hb₁' hb₂'
      linarith
  -- 右の部分 R₂ は C ∪ l の補集合の連結成分
  have hR₂S : regionBetween (fun x ↦ |x ^ 2 - 1|) (fun x ↦ x + 1) (Set.Ioo 0 2) ⊆
      (C ∪ l)ᶜ := by
    rintro ⟨a, b⟩ ⟨_, h₁, h₂⟩ (h | h)
    · change b = |a ^ 2 - 1| at h
      exact absurd h h₁.ne'
    · rw [mem_l] at h
      exact absurd h h₂.ne
  have hK₂ : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc 0 2 →
      q.2 ∈ Set.Icc ((fun x ↦ |x ^ 2 - 1|) q.1) ((fun x ↦ x + 1) q.1) → q ∈ (C ∪ l)ᶜ →
      q ∈ regionBetween (fun x ↦ |x ^ 2 - 1|) (fun x ↦ x + 1) (Set.Ioo 0 2) := by
    rintro ⟨a, b⟩ ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ hq
    have hc : b ≠ |a ^ 2 - 1| := fun h ↦ hq (Or.inl h)
    have hl : b ≠ a + 1 := fun h ↦ hq (Or.inr ((mem_l _).2 h))
    have hb₁' : |a ^ 2 - 1| < b := lt_of_le_of_ne hb₁ (Ne.symm hc)
    have hb₂' : b < a + 1 := lt_of_le_of_ne hb₂ hl
    refine ⟨⟨lt_of_le_of_ne ha₁ ?_, lt_of_le_of_ne ha₂ ?_⟩, hb₁', hb₂'⟩
    · rintro h
      change 0 = a at h
      subst h
      norm_num at hb₁' hb₂'
      linarith
    · rintro rfl
      norm_num at hb₁' hb₂'
      linarith
  rw [enclosed, ← NyushiMath.closure_regionBetween hc₁ hc₂ (by norm_num)
      fun x hx ↦ lt_abs_of_mem_Ioo hx,
    ← NyushiMath.closure_regionBetween hc₂ hc₁ (by norm_num) fun x hx ↦ abs_lt_of_mem_Ioo hx,
    ← closure_union]
  congr 1
  ext p
  constructor
  · rintro ⟨hpS, hb⟩
    by_contra hR
    obtain ⟨x, y⟩ := p
    have hR₁ : (x, y) ∉ regionBetween (fun x ↦ x + 1) (fun x ↦ |x ^ 2 - 1|) (Set.Ioo (-1) 0) :=
      fun h ↦ hR (Or.inl h)
    have hR₂ : (x, y) ∉ regionBetween (fun x ↦ |x ^ 2 - 1|) (fun x ↦ x + 1) (Set.Ioo 0 2) :=
      fun h ↦ hR (Or.inr h)
    simp only [regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo] at hR₁ hR₂
    have hc : y ≠ |x ^ 2 - 1| := fun h ↦ hpS (Or.inl h)
    have hl : y ≠ x + 1 := fun h ↦ hpS (Or.inr ((mem_l _).2 h))
    refine absurd hb ?_
    rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hl with hl | hl
    · -- C と l より下：下向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun t ht hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y + -t = |x ^ 2 - 1| at hq
        linarith
      · rw [mem_l] at hq
        linarith
    · -- x + 1 < y < |x² - 1|：-1 < x < 0 でないから x < -1 または x > 2
      have hx : x ≤ -1 ∨ 0 ≤ x := by
        by_contra hx
        push Not at hx
        exact hR₁ ⟨hx, hl, hc⟩
      rcases hx with hx | hx
      · -- x < -1：左向きの水平な半直線
        refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
          (fun t ht hq ↦ ?_)
        simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with hq | hq
        · change y = |(x + -t) ^ 2 - 1| at hq
          rw [abs_eq_of_one_le_sq (by nlinarith)] at hq
          rw [abs_eq_of_one_le_sq (by nlinarith)] at hc
          nlinarith
        · rw [mem_l] at hq
          change y = x + -t + 1 at hq
          linarith
      · -- x > 2：傾き 1 の向きの半直線
        have hx2 : 2 < x := by
          by_contra hx2
          push Not at hx2
          linarith [abs_le_of_mem_Icc ⟨hx, hx2⟩]
        refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 1)) (by simp)
          (fun t ht hq ↦ ?_)
        simp only [mul_one] at hq
        rcases hq with hq | hq
        · change y + t = |(x + t) ^ 2 - 1| at hq
          rw [abs_eq_of_one_le_sq (by nlinarith)] at hq
          rw [abs_eq_of_one_le_sq (by nlinarith)] at hc
          nlinarith
        · rw [mem_l] at hq
          change y + t = x + t + 1 at hq
          linarith
    · -- |x² - 1| < y < x + 1：0 < x < 2 になり R₂ に入る
      refine absurd ⟨?_, hc, hl⟩ hR₂
      have hx1 : -1 < x := by
        by_contra hx1
        push Not at hx1
        linarith [abs_nonneg (x ^ 2 - 1)]
      constructor
      · by_contra hx0
        push Not at hx0
        rcases eq_or_lt_of_le hx0 with rfl | hx0
        · norm_num at hc hl
          linarith
        · linarith [lt_abs_of_mem_Ioo ⟨hx1, hx0⟩]
      · by_contra hx2
        push Not at hx2
        rw [abs_eq_of_one_le_sq (by nlinarith)] at hc
        nlinarith
    · -- C と l より上：上向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun t ht hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + t = |x ^ 2 - 1| at hq
        linarith
      · rw [mem_l] at hq
        linarith
  · rintro (hp | hp)
    · refine ⟨hR₁S hp, ?_⟩
      rw [NyushiMath.connectedComponentIn_eq_regionBetween hc₁ hc₂
        (fun x hx ↦ lt_abs_of_mem_Ioo hx) hR₁S hK₁ hp]
      exact NyushiMath.isBounded_regionBetween hc₁ hc₂ _ _
    · refine ⟨hR₂S hp, ?_⟩
      rw [NyushiMath.connectedComponentIn_eq_regionBetween hc₂ hc₁
        (fun x hx ↦ abs_lt_of_mem_Ioo hx) hR₂S hK₂ hp]
      exact NyushiMath.isBounded_regionBetween hc₂ hc₁ _ _

/-- 面積 S₁ = ∫_{-1}^{0} {(1 - x²) - (x + 1)} dx = 1/6。 -/
theorem integral_S₁ : ∫ x in (-1 : ℝ)..0, (|x ^ 2 - 1| - (x + 1)) = 1 / 6 := by
  rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦ -x ^ 2 - x) fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only
    rw [abs_eq_of_mem_Icc ⟨hx.1, by linarith [hx.2]⟩]
    ring]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_neg,
    integral_pow, integral_id]
  norm_num

/-- ∫_{0}^{1} {(x + 1) - (1 - x²)} dx = 5/6。 -/
theorem integral_S₂_left : ∫ x in (0 : ℝ)..1, (x + 1 - |x ^ 2 - 1|) = 5 / 6 := by
  rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦ x ^ 2 + x) fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only
    rw [abs_eq_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩]
    ring]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_id]
  norm_num

/-- ∫_{1}^{2} {(x + 1) - (x² - 1)} dx = 7/6。 -/
theorem integral_S₂_right : ∫ x in (1 : ℝ)..2, (x + 1 - |x ^ 2 - 1|) = 7 / 6 := by
  rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦ -x ^ 2 + x + 2) fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only
    rw [abs_eq_of_one_le_sq (by nlinarith [hx.1])]
    ring]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_neg,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- 面積 S₂ = ∫_{0}^{2} {(x + 1) - |x² - 1|} dx = 5/6 + 7/6 = 2（x = 1 で区間を分ける）。 -/
theorem integral_S₂ : ∫ x in (0 : ℝ)..2, (x + 1 - |x ^ 2 - 1|) = 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_S₂_left, integral_S₂_right]
  norm_num

/-- 面積は2つの部分の面積の和 ∫_{-1}^{0} {|x² - 1| - (x + 1)} dx + ∫_{0}^{2} {(x + 1) - |x² - 1|} dx。 -/
theorem area_eq_add : (volume enclosed).toReal =
    (∫ x in (-1 : ℝ)..0, (|x ^ 2 - 1| - (x + 1))) + ∫ x in (0 : ℝ)..2, (x + 1 - |x ^ 2 - 1|) := by
  have hc₁ : Continuous fun x : ℝ ↦ x + 1 := by fun_prop
  have hc₂ := continuous_abs_sq_sub_one
  -- 2つの部分は点 (0, 1) だけを共有する
  have hdisj : AEDisjoint volume
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 0 ∧ p.2 ∈ Set.Icc (p.1 + 1) |p.1 ^ 2 - 1|}
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 2 ∧ p.2 ∈ Set.Icc |p.1 ^ 2 - 1| (p.1 + 1)} := by
    refine measure_mono_null (t := {((0 : ℝ), (1 : ℝ))}) ?_ (measure_singleton _)
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, ⟨hx', -⟩⟩
    obtain rfl : x = 0 := le_antisymm hx.2 hx'.1
    have hy₁ : y = 1 := by norm_num at hy; exact hy
    exact Prod.ext rfl hy₁
  rw [enclosed_eq, measure_union₀ (measurableSet_region_between_cc hc₂.measurable
      hc₁.measurable measurableSet_Icc).nullMeasurableSet hdisj,
    ENNReal.toReal_add (NyushiMath.isBounded_between hc₁ hc₂ _ _).measure_lt_top.ne
      (NyushiMath.isBounded_between hc₂ hc₁ _ _).measure_lt_top.ne,
    NyushiMath.area_between hc₁.measurable hc₂.measurable (by norm_num) hc₁.integrableOn_Icc
      hc₂.integrableOn_Icc (fun x hx ↦ le_abs_of_mem_Icc hx),
    NyushiMath.area_between hc₂.measurable hc₁.measurable (by norm_num) hc₂.integrableOn_Icc
      hc₁.integrableOn_Icc (fun x hx ↦ abs_le_of_mem_Icc hx)]

/-- (2) C と l で囲まれる領域の面積は 13/6。 -/
theorem part2 : (volume enclosed).toReal = 13 / 6 := by
  rw [area_eq_add, integral_S₁, integral_S₂]
  norm_num

namespace Alt.SixthFormula

/-- l と放物線 y = 1 - x² で囲まれる部分の面積 T₁ = ∫_{-1}^{0} {(1 - x²) - (x + 1)} dx = 1/6
（1/6公式）。 -/
theorem integral_T₁ : ∫ x in (-1 : ℝ)..0, ((1 - x ^ 2) - (x + 1)) = 1 / 6 := by
  rw [show (fun x : ℝ ↦ (1 - x ^ 2) - (x + 1)) = fun x ↦ -((x - -1) * (x - 0)) by ext; ring,
    intervalIntegral.integral_neg, NyushiMath.integral_sub_mul_sub]
  norm_num

/-- l と放物線 y = x² - 1 で囲まれる部分の面積 T₂ = ∫_{-1}^{2} {(x + 1) - (x² - 1)} dx = 9/2
（1/6公式）。 -/
theorem integral_T₂ : ∫ x in (-1 : ℝ)..2, ((x + 1) - (x ^ 2 - 1)) = 9 / 2 := by
  rw [show (fun x : ℝ ↦ (x + 1) - (x ^ 2 - 1)) = fun x ↦ -((x - -1) * (x - 2)) by ext; ring,
    intervalIntegral.integral_neg, NyushiMath.integral_sub_mul_sub]
  norm_num

/-- 2つの放物線 y = 1 - x²，y = x² - 1 で囲まれる部分の面積
T₃ = ∫_{-1}^{1} {(1 - x²) - (x² - 1)} dx = 8/3（1/6公式）。 -/
theorem integral_T₃ : ∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) - (x ^ 2 - 1)) = 8 / 3 := by
  rw [show (fun x : ℝ ↦ (1 - x ^ 2) - (x ^ 2 - 1)) = fun x ↦ -2 * ((x - -1) * (x - 1)) by
      ext; ring,
    intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub]
  norm_num

/-- 求める面積 S₁ + S₂ は T₂ - T₃ + 2T₁：-1 ≤ x ≤ 0 では T₂ - T₃ の被積分関数が -(T₁ の被積分関数)，
0 ≤ x ≤ 1 では T₂ - T₃ の被積分関数が S₂ の被積分関数，1 ≤ x ≤ 2 では T₂ の被積分関数が S₂ の
被積分関数に一致する。 -/
theorem area_eq :
    (∫ x in (-1 : ℝ)..0, (|x ^ 2 - 1| - (x + 1))) + ∫ x in (0 : ℝ)..2, (x + 1 - |x ^ 2 - 1|) =
      (∫ x in (-1 : ℝ)..2, ((x + 1) - (x ^ 2 - 1))) -
        (∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) - (x ^ 2 - 1))) +
        2 * ∫ x in (-1 : ℝ)..0, ((1 - x ^ 2) - (x + 1)) := by
  -- S₁ は T₁ に等しい
  have h₁ : ∫ x in (-1 : ℝ)..0, (|x ^ 2 - 1| - (x + 1)) =
      ∫ x in (-1 : ℝ)..0, ((1 - x ^ 2) - (x + 1)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [abs_eq_of_mem_Icc ⟨hx.1, by linarith [hx.2]⟩]
  -- 積分区間を x = 0, 1 で分ける
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := 0) (c := 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -1) (b := 0) (c := 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1) (c := 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), h₁]
  -- -1 ≤ x ≤ 0：(T₂ の被積分関数) - (T₃ の被積分関数) + (T₁ の被積分関数) = 0
  have h₂ : (∫ x in (-1 : ℝ)..0, ((x + 1) - (x ^ 2 - 1))) -
      (∫ x in (-1 : ℝ)..0, ((1 - x ^ 2) - (x ^ 2 - 1))) +
      ∫ x in (-1 : ℝ)..0, ((1 - x ^ 2) - (x + 1)) = 0 := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show (fun x : ℝ ↦ (x + 1) - (x ^ 2 - 1) - ((1 - x ^ 2) - (x ^ 2 - 1)) +
        ((1 - x ^ 2) - (x + 1))) = fun _ ↦ 0 by ext; ring]
    exact intervalIntegral.integral_zero
  -- 0 ≤ x ≤ 1：(T₂ の被積分関数) - (T₃ の被積分関数) = (x + 1) - (1 - x²)
  have h₃ : ∫ x in (0 : ℝ)..1, (x + 1 - |x ^ 2 - 1|) =
      (∫ x in (0 : ℝ)..1, ((x + 1) - (x ^ 2 - 1))) -
        ∫ x in (0 : ℝ)..1, ((1 - x ^ 2) - (x ^ 2 - 1)) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [abs_eq_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩]
    ring
  -- 1 ≤ x ≤ 2：S₂ の被積分関数は T₂ の被積分関数
  have h₄ : ∫ x in (1 : ℝ)..2, (x + 1 - |x ^ 2 - 1|) =
      ∫ x in (1 : ℝ)..2, ((x + 1) - (x ^ 2 - 1)) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rw [abs_eq_of_one_le_sq (by nlinarith [hx.1])]
  rw [h₃, h₄]
  linear_combination -h₂

/-- (2) 別解（1/6公式）：C と l で囲まれる領域の面積は 13/6。 -/
theorem part2 : (volume enclosed).toReal = 13 / 6 := by
  rw [area_eq_add, area_eq, integral_T₁, integral_T₂, integral_T₃]
  norm_num

end Alt.SixthFormula

end NyushiMath.Kyushu.Y2026.Humanities.Problem01
