module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 千葉大学 2026年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem03

open MeasureTheory

/-- 放物線 C の条件：点 (a, 0) を頂点とし y 軸と平行な軸をもつ放物線（y = k(x - a)²，k ≠ 0 の形）
で，点 (1, 1) を通る。 -/
def IsC (a : ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  (∃ k ≠ 0, C = {p | p.2 = k * (p.1 - a) ^ 2}) ∧ (1, 1) ∈ C

/-- 直線 y = x。 -/
def line : Set (ℝ × ℝ) := {p | p.2 = p.1}

/-- 放物線 C と直線 y = x で囲まれた図形：C 上にも直線上にもない点のうち，C と直線を横切らずに
行ける範囲（C と直線の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def region (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ line ∧ Bornology.IsBounded (connectedComponentIn (C ∪ line)ᶜ p)}

/-- 放物線 C と直線 y = x で囲まれた図形の面積 S。 -/
noncomputable def area (C : Set (ℝ × ℝ)) : ℝ := (volume (region C)).toReal

/-- (4) の対象：0 ≤ a < 1 の範囲で，面積 S = (1 - a)(1 + a)³/6 が最大となる a 全体（(3) の答えを
代入）。 -/
def maximizers : Set ℝ :=
  {a | a ∈ Set.Ico 0 1 ∧
    ∀ b ∈ Set.Ico (0 : ℝ) 1, (1 - b) * (1 + b) ^ 3 / 6 ≤ (1 - a) * (1 + a) ^ 3 / 6}

/-- y = k(x - a)² が点 (1, 1) を通るならば，1 = k(1 - a)² と a < 1 より k = 1/(1 - a)²。 -/
theorem coeff_eq {a k : ℝ} (ha₁ : a < 1) (h : 1 = k * (1 - a) ^ 2) : k = 1 / (1 - a) ^ 2 :=
  eq_div_of_mul_eq (pow_ne_zero 2 (by linarith)) h.symm

/-- (1) 放物線 C の方程式は y = (x - a)²/(1 - a)²。 -/
theorem part1 {a : ℝ} (_ha₀ : 0 ≤ a) (ha₁ : a < 1) (C : Set (ℝ × ℝ)) :
    IsC a C ↔ C = {p | p.2 = (p.1 - a) ^ 2 / (1 - a) ^ 2} := by
  have hne : (1 - a) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  constructor
  · rintro ⟨⟨k, -, rfl⟩, h⟩
    change 1 = k * (1 - a) ^ 2 at h
    rw [coeff_eq ha₁ h]
    ext p
    simp only [Set.mem_ofPred_eq, one_div_mul_eq_div]
  · rintro rfl
    refine ⟨⟨1 / (1 - a) ^ 2, one_div_ne_zero hne, ?_⟩, ?_⟩
    · ext p
      simp only [Set.mem_ofPred_eq, one_div_mul_eq_div]
    · change (1 : ℝ) = (1 - a) ^ 2 / (1 - a) ^ 2
      rw [div_self hne]

/-- 直線 y = x と放物線 C の差は x - (x - a)²/(1 - a)² = -(x - a²)(x - 1)/(1 - a)²。 -/
theorem sub_parabola_eq {a : ℝ} (ha₁ : a < 1) (x : ℝ) :
    x - (x - a) ^ 2 / (1 - a) ^ 2 = -((x - a ^ 2) * (x - 1)) / (1 - a) ^ 2 := by
  have hne : 1 - a ≠ 0 := by linarith
  field_simp
  ring

/-- 放物線 C と直線 y = x の交点の x 座標：x = (x - a)²/(1 - a)² の解は x = a²，1。 -/
theorem eq_parabola_iff {a : ℝ} (ha₁ : a < 1) (x : ℝ) :
    x = (x - a) ^ 2 / (1 - a) ^ 2 ↔ x = a ^ 2 ∨ x = 1 := by
  have hne : (1 - a) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  rw [← sub_eq_zero, sub_parabola_eq ha₁, div_eq_zero_iff, or_iff_left hne, neg_eq_zero,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- (2) 放物線 C と直線 y = x の交点は (a², a²)，(1, 1)。 -/
theorem part2 {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {C : Set (ℝ × ℝ)} (hC : IsC a C) :
    C ∩ line = {(a ^ 2, a ^ 2), (1, 1)} := by
  rw [(part1 ha₀ ha₁ C).1 hC]
  ext ⟨x, y⟩
  simp only [line, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, rfl⟩
    rcases (eq_parabola_iff ha₁ y).1 h₁ with h | h
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨h, h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(eq_parabola_iff ha₁ _).2 (Or.inl rfl), rfl⟩
    · exact ⟨(eq_parabola_iff ha₁ _).2 (Or.inr rfl), rfl⟩

/-- 放物線 C が直線 y = x より下にあるのは a² < x < 1 の範囲に限る。 -/
theorem parabola_lt_iff {a x : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    (x - a) ^ 2 / (1 - a) ^ 2 < x ↔ x ∈ Set.Ioo (a ^ 2) 1 := by
  have hk : 0 < (1 - a) ^ 2 := pow_pos (by linarith) 2
  have ha : a ^ 2 < 1 := by nlinarith
  rw [← sub_pos, sub_parabola_eq ha₁, div_pos_iff_of_pos_right hk, Set.mem_Ioo]
  constructor
  · intro h
    constructor <;> by_contra hx <;> push Not at hx
    · nlinarith [mul_nonneg (by linarith : 0 ≤ a ^ 2 - x) (by linarith : 0 ≤ 1 - x)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ x - a ^ 2) (by linarith : 0 ≤ x - 1)]
  · rintro ⟨h₁, h₂⟩
    nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)]

/-- a² ≤ x ≤ 1 では，放物線 C は直線 y = x より下（直線上を含む）にある。 -/
theorem parabola_le {a x : ℝ} (ha₁ : a < 1) (hx : x ∈ Set.Icc (a ^ 2) 1) :
    (x - a) ^ 2 / (1 - a) ^ 2 ≤ x := by
  have hk : 0 < (1 - a) ^ 2 := pow_pos (by linarith) 2
  rw [← sub_nonneg, sub_parabola_eq ha₁]
  refine div_nonneg ?_ hk.le
  nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]

/-- 図形は a² ≤ x ≤ 1 で (x - a)²/(1 - a)² ≤ y ≤ x の部分。 -/
theorem region_eq {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    region {p | p.2 = (p.1 - a) ^ 2 / (1 - a) ^ 2} =
      {p | p.1 ∈ Set.Icc (a ^ 2) 1 ∧ p.2 ∈ Set.Icc ((p.1 - a) ^ 2 / (1 - a) ^ 2) p.1} := by
  have hk : 0 < (1 - a) ^ 2 := pow_pos (by linarith) 2
  have ha : a ^ 2 < 1 := by nlinarith
  have hc : Continuous fun x : ℝ ↦ (x - a) ^ 2 / (1 - a) ^ 2 := by fun_prop
  have hRS : regionBetween (fun x ↦ (x - a) ^ 2 / (1 - a) ^ 2) (fun x ↦ x) (Set.Ioo (a ^ 2) 1) ⊆
      ({p : ℝ × ℝ | p.2 = (p.1 - a) ^ 2 / (1 - a) ^ 2} ∪ line)ᶜ := by
    rintro ⟨x, y⟩ ⟨_, h₁, h₂⟩ (h | h)
    · change y = (x - a) ^ 2 / (1 - a) ^ 2 at h
      exact absurd h h₁.ne'
    · change y = x at h
      exact absurd h h₂.ne
  refine NyushiMath.closure_enclosed_eq_between hc continuous_id' ha ?_ hRS ?_ ?_
  · -- a² < x < 1 で C は直線より下
    exact fun x hx ↦ (parabola_lt_iff ha₀ ha₁).2 hx
  · -- 境界のうち C 上にも直線上にもない点は図形に入る（x = a²，1 では C は直線上）
    rintro ⟨x, y⟩ _ ⟨hy₁, hy₂⟩ hq
    have hC : y ≠ (x - a) ^ 2 / (1 - a) ^ 2 := fun h ↦ hq (Or.inl h)
    have hl : y ≠ x := fun h ↦ hq (Or.inr h)
    have hy₁' : (x - a) ^ 2 / (1 - a) ^ 2 < y := lt_of_le_of_ne hy₁ hC.symm
    have hy₂' : y < x := lt_of_le_of_ne hy₂ hl
    exact ⟨(parabola_lt_iff ha₀ ha₁).1 (hy₁'.trans hy₂'), hy₁', hy₂'⟩
  rintro ⟨x, y⟩ hpS hR
  have hC : y ≠ (x - a) ^ 2 / (1 - a) ^ 2 := fun h ↦ hpS (Or.inl h)
  have hl : y ≠ x := fun h ↦ hpS (Or.inr h)
  rcases lt_or_gt_of_ne hC with hC | hC
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- C より下かつ直線より下：下向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun t ht hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y + -t = (x - a) ^ 2 / (1 - a) ^ 2 at hq
        linarith
      · change y + -t = x at hq
        linarith
    · -- C より下で直線より上：x < a² または x > 1
      have hx : x < a ^ 2 ∨ 1 < x := by
        by_contra hx
        push Not at hx
        have := parabola_le ha₁ hx
        linarith
      rcases hx with hx | hx
      · -- x < a² のとき，左向きの半直線（x < a で C は減少）
        refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
          (fun t ht hq ↦ ?_)
        simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with hq | hq
        · change y = (x + -t - a) ^ 2 / (1 - a) ^ 2 at hq
          have ha' : a ^ 2 ≤ a := by nlinarith
          have : (x - a) ^ 2 / (1 - a) ^ 2 ≤ (x + -t - a) ^ 2 / (1 - a) ^ 2 := by
            rw [div_le_div_iff_of_pos_right hk]
            nlinarith [mul_nonneg ht (by linarith : 0 ≤ t + 2 * (a - x))]
          linarith
        · change y = x + -t at hq
          linarith
      · -- x > 1 のとき，傾き 1 の右上向きの半直線（x > 1 で C の傾きは 1 より大きい）
        refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 1)) (by simp)
          (fun t ht hq ↦ ?_)
        simp only [mul_one] at hq
        rcases hq with hq | hq
        · change y + t = (x + t - a) ^ 2 / (1 - a) ^ 2 at hq
          have : (x - a) ^ 2 / (1 - a) ^ 2 + t ≤ (x + t - a) ^ 2 / (1 - a) ^ 2 := by
            rw [div_add' _ _ _ hk.ne', div_le_div_iff_of_pos_right hk]
            nlinarith [mul_nonneg ht (by nlinarith : 0 ≤ t + 2 * (x - a) - (1 - a) ^ 2)]
          linarith
        · change y + t = x + t at hq
          linarith
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- (x - a)²/(1 - a)² < y < x ならば a² < x < 1 で，図形に入る
      exact absurd ⟨(parabola_lt_iff ha₀ ha₁).1 (hC.trans hl), hC, hl⟩ hR
    · -- C より上かつ直線より上：上向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun t ht hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + t = (x - a) ^ 2 / (1 - a) ^ 2 at hq
        linarith
      · change y + t = x at hq
        linarith

/-- 1/6公式より ∫_{a²}^1 {x - (x - a)²/(1 - a)²} dx = (1 - a²)³/(6(1 - a)²) = (1 - a)(1 + a)³/6。 -/
theorem integral_sub_parabola {a : ℝ} (ha₁ : a < 1) :
    ∫ x in a ^ 2..1, (x - (x - a) ^ 2 / (1 - a) ^ 2) = (1 - a) * (1 + a) ^ 3 / 6 := by
  have hne : 1 - a ≠ 0 := by linarith
  have : (fun x ↦ x - (x - a) ^ 2 / (1 - a) ^ 2) =
      fun x ↦ -1 / (1 - a) ^ 2 * ((x - a ^ 2) * (x - 1)) := by
    funext x
    rw [sub_parabola_eq ha₁]
    ring
  rw [this, intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub]
  field_simp
  ring

/-- (3) 放物線 C と直線 y = x で囲まれた図形の面積は S = (1 - a)(1 + a)³/6。 -/
theorem part3 {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {C : Set (ℝ × ℝ)} (hC : IsC a C) :
    area C = (1 - a) * (1 + a) ^ 3 / 6 := by
  have hc : Continuous fun x : ℝ ↦ (x - a) ^ 2 / (1 - a) ^ 2 := by fun_prop
  rw [(part1 ha₀ ha₁ C).1 hC, area, region_eq ha₀ ha₁,
    NyushiMath.area_between (f := fun x ↦ (x - a) ^ 2 / (1 - a) ^ 2) (g := fun x ↦ x)
      hc.measurable measurable_id' (by nlinarith) hc.integrableOn_Icc
      continuous_id'.integrableOn_Icc (fun x hx ↦ parabola_le ha₁ hx)]
  exact integral_sub_parabola ha₁

/-- S(a) = (1 - a)(1 + a)³/6 の導関数は S'(a) = (1 + a)²(1 - 2a)/3。 -/
theorem hasDerivAt_S (a : ℝ) :
    HasDerivAt (fun a : ℝ ↦ (1 - a) * (1 + a) ^ 3 / 6) ((1 + a) ^ 2 * (1 - 2 * a) / 3) a := by
  have h₁ : HasDerivAt (fun a : ℝ ↦ 1 - a) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have h₂ : HasDerivAt (fun a : ℝ ↦ (1 + a) ^ 3) (3 * (1 + a) ^ 2) a := by
    simpa using ((hasDerivAt_id a).const_add 1).fun_pow 3
  convert (h₁.mul h₂).div_const 6 using 1
  ring

/-- S(a) は a の連続関数。 -/
theorem continuous_S : Continuous fun a : ℝ ↦ (1 - a) * (1 + a) ^ 3 / 6 := by
  fun_prop

/-- 0 ≤ a ≤ 1/2 で S(a) は増加する（0 < a < 1/2 で S'(a) > 0）。 -/
theorem strictMonoOn_S :
    StrictMonoOn (fun a : ℝ ↦ (1 - a) * (1 + a) ^ 3 / 6) (Set.Icc 0 (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_S.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(hasDerivAt_S x).deriv]
    exact div_pos (mul_pos (pow_pos (by linarith [hx.1]) 2) (by linarith [hx.2])) (by norm_num)

/-- 1/2 ≤ a ≤ 1 で S(a) は減少する（1/2 < a < 1 で S'(a) < 0）。 -/
theorem strictAntiOn_S :
    StrictAntiOn (fun a : ℝ ↦ (1 - a) * (1 + a) ^ 3 / 6) (Set.Icc (1 / 2) 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_S.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(hasDerivAt_S x).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos (by linarith [hx.1]) 2) (by linarith [hx.1])) (by norm_num)

/-- (4) S が最大となる a はただ1つで，a = 1/2。 -/
theorem part4 : maximizers = {1 / 2} := by
  ext a
  simp only [maximizers, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · -- 増減表より，a ≠ 1/2 では S(a) < S(1/2)
    rintro ⟨ha, h⟩
    by_contra hne
    have h' := h (1 / 2) ⟨by norm_num, by norm_num⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h' (not_le.2 (strictMonoOn_S ⟨ha.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt))
    · exact absurd h' (not_le.2 (strictAntiOn_S ⟨le_rfl, by norm_num⟩ ⟨hgt.le, ha.2.le⟩ hgt))
  · -- 増減表より，S(a) は a = 1/2 で最大
    rintro rfl
    refine ⟨⟨by norm_num, by norm_num⟩, fun b hb ↦ ?_⟩
    rcases le_total b (1 / 2) with h | h
    · exact strictMonoOn_S.monotoneOn ⟨hb.1, h⟩ ⟨by norm_num, le_rfl⟩ h
    · exact strictAntiOn_S.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨h, hb.2.le⟩ h

namespace Alt.AMGM

/-- 4数 3 - 3b，1 + b，1 + b，1 + b（和は 6）についての相加平均・相乗平均の不等式より，0 ≤ b < 1 で
(3 - 3b)(1 + b)³ ≤ (3/2)⁴。等号が成り立つのは 3 - 3b = 1 + b，つまり b = 1/2 のときに限る。 -/
theorem mul_le_and_eq_iff {b : ℝ} (hb : b ∈ Set.Ico (0 : ℝ) 1) :
    (3 - 3 * b) * (1 + b) ^ 3 ≤ (3 / 2) ^ 4 ∧
      ((3 - 3 * b) * (1 + b) ^ 3 = (3 / 2) ^ 4 ↔ b = 1 / 2) := by
  have h₁ : 0 ≤ 3 - 3 * b := by linarith [hb.2]
  have h₂ : 0 ≤ 1 + b := by linarith [hb.1]
  let z : Fin 4 → ℝ := ![3 - 3 * b, 1 + b, 1 + b, 1 + b]
  let w : Fin 4 → ℝ := fun _ ↦ 1 / 4
  have hw : ∀ i ∈ Finset.univ, 0 < w i := fun _ _ ↦ by norm_num [w]
  have hw' : ∑ i, w i = 1 := by norm_num [w]
  have hz : ∀ i ∈ Finset.univ, 0 ≤ z i := fun i _ ↦ by
    fin_cases i <;> simp [z] <;> linarith [hb.1, hb.2]
  -- 相加平均は 3/2
  have hA : ∑ i, w i * z i = 3 / 2 := by
    simp only [Fin.sum_univ_four, w, z, Matrix.cons_val]
    ring
  -- 相乗平均の4乗は (3 - 3b)(1 + b)³
  have key (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hG : (∏ i, z i ^ w i) ^ 4 = (3 - 3 * b) * (1 + b) ^ 3 := by
    simp only [Fin.prod_univ_four, w, z, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, key _ h₁, key _ h₂]
    ring
  have hG₀ : 0 ≤ ∏ i, z i ^ w i :=
    Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hz i hi) _
  have hle := Real.geom_mean_le_arith_mean_weighted Finset.univ w z (fun i hi ↦ (hw i hi).le)
    hw' hz
  have heq := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w z hw hw' hz
  rw [hA] at hle heq
  rw [← hG]
  refine ⟨pow_le_pow_left₀ hG₀ hle 4, ?_⟩
  rw [pow_left_inj₀ hG₀ (by norm_num) (by norm_num), heq]
  constructor
  · intro h
    have := h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    simp only [z, Matrix.cons_val] at this
    linarith
  · rintro rfl i _ j _
    have hc : ∀ k, z k = 3 / 2 := fun k ↦ by fin_cases k <;> norm_num [z]
    rw [hc i, hc j]

/-- (4) 別解（相加平均・相乗平均の不等式）：S が最大となる a はただ1つで，a = 1/2。 -/
theorem part4 : maximizers = {1 / 2} := by
  ext a
  simp only [maximizers, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · -- S(1/2) ≤ S(a) ならば等号が成り立ち，a = 1/2
    rintro ⟨ha, h⟩
    have h' := h (1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨hle, heq⟩ := mul_le_and_eq_iff ha
    exact heq.1 (le_antisymm hle (by linarith))
  · -- S(b) = (3 - 3b)(1 + b)³/18 ≤ (3/2)⁴/18 = S(1/2)
    rintro rfl
    refine ⟨⟨by norm_num, by norm_num⟩, fun b hb ↦ ?_⟩
    have := (mul_le_and_eq_iff hb).1
    linarith

end Alt.AMGM

namespace Alt.Factorization

/-- S(1/2) - S(b) = (b - 1/2)²(b² + 3b + 11/4)/6。 -/
theorem sub_eq (b : ℝ) :
    (1 - 1 / 2) * (1 + 1 / 2) ^ 3 / 6 - (1 - b) * (1 + b) ^ 3 / 6 =
      (b - 1 / 2) ^ 2 * (b ^ 2 + 3 * b + 11 / 4) / 6 := by
  ring

/-- (4) 別解（差の因数分解）：S が最大となる a はただ1つで，a = 1/2。 -/
theorem part4 : maximizers = {1 / 2} := by
  ext a
  simp only [maximizers, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · -- S(1/2) ≤ S(a) ならば (a - 1/2)²(a² + 3a + 11/4) ≤ 0 で，a² + 3a + 11/4 > 0 より a = 1/2
    rintro ⟨ha, h⟩
    have h' := h (1 / 2) ⟨by norm_num, by norm_num⟩
    have e := sub_eq a
    have hpos : 0 < a ^ 2 + 3 * a + 11 / 4 := by nlinarith [ha.1]
    by_contra hne
    have hsq : 0 < (a - 1 / 2) ^ 2 := (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 (sub_ne_zero.2 hne))
    linarith [mul_pos hsq hpos]
  · -- S(1/2) - S(b) = (b - 1/2)²(b² + 3b + 11/4)/6 ≥ 0
    rintro rfl
    refine ⟨⟨by norm_num, by norm_num⟩, fun b hb ↦ ?_⟩
    have e := sub_eq b
    have : 0 ≤ (b - 1 / 2) ^ 2 * (b ^ 2 + 3 * b + 11 / 4) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [hb.1])
    linarith

end Alt.Factorization

end NyushiMath.Chiba.Y2026.General.Problem03
