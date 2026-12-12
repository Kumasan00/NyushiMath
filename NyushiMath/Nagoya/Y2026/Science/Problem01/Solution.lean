module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 名古屋大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Science.Problem01

open MeasureTheory EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
def O : Plane := 0

/-- 曲線 C（y = 1/x の第1象限の部分）上の点 (x, 1/x)。 -/
noncomputable def pt (x : ℝ) : Plane := !₂[x, 1 / x]

/-- 条件：0 < a < 1，a < b。 -/
def Admissible (a b : ℝ) : Prop := 0 < a ∧ a < 1 ∧ a < b

/-- θ = ∠BOA（A = (a, 1/a)，B = (b, 1/b)）。 -/
noncomputable def θ (a b : ℝ) : ℝ := ∠ (pt b) O (pt a)

/-- 曲線 C：y = 1/x の第1象限にある部分。 -/
def C : Set Plane := {P | 0 < P 0 ∧ 0 < P 1 ∧ P 1 = 1 / P 0}

/-- 2直線 OA，OB と C の和集合（A = (a, 1/a)，B = (b, 1/b)）。 -/
noncomputable def boundary (a b : ℝ) : Set Plane :=
  (line[ℝ, O, pt a] : Set Plane) ∪ line[ℝ, O, pt b] ∪ C

/-- 2直線 OA，OB と C で囲まれた部分：2直線 OA，OB，C のどれの上にもない点のうち，これらを
横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体。境界は含めない
（面積は変わらない）。 -/
noncomputable def region (a b : ℝ) : Set Plane :=
  {P | P ∉ boundary a b ∧ Bornology.IsBounded (connectedComponentIn (boundary a b)ᶜ P)}

/-- 面積 S。 -/
noncomputable def S (a b : ℝ) : ℝ := (volume (region a b)).toReal

/-- 0 < a < b のとき，点 P が OA→, OB→ の非負結合で表せることは，
P = (x, y) について x ≤ b²y かつ a²y ≤ x（直線 OB の上側かつ直線 OA の下側）と同値。 -/
theorem mem_cone_iff {a b : ℝ} (ha : 0 < a) (hab : a < b) (P : Plane) :
    (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ P = s • pt a + t • pt b) ↔
      P 0 ≤ b ^ 2 * P 1 ∧ a ^ 2 * P 1 ≤ P 0 := by
  have hb : 0 < b := ha.trans hab
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · have : b ^ 2 * (s * (1 / a) + t * (1 / b)) - (s * a + t * b) = s * (b ^ 2 - a ^ 2) / a := by
        field_simp
        ring
      have : 0 ≤ s * (b ^ 2 - a ^ 2) / a := by positivity
      linarith
    · have : s * a + t * b - a ^ 2 * (s * (1 / a) + t * (1 / b)) = t * (b ^ 2 - a ^ 2) / b := by
        field_simp
        ring
      have : 0 ≤ t * (b ^ 2 - a ^ 2) / b := by positivity
      linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨(b ^ 2 * P 1 - P 0) * a / (b ^ 2 - a ^ 2), (P 0 - a ^ 2 * P 1) * b / (b ^ 2 - a ^ 2),
      by have := sub_nonneg.2 h₁; positivity, by have := sub_nonneg.2 h₂; positivity, ?_⟩
    ext i
    fin_cases i
    · simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring

/-- c > 0 のとき，直線 OP（P = (c, 1/c)）の方程式は y = x/c²。 -/
theorem mem_line_iff {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    !₂[x, y] ∈ (line[ℝ, O, pt c] : Set Plane) ↔ y = x / c ^ 2 := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, O, pt, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
  constructor
  · rintro ⟨r, hr⟩
    have h₀ := congrArg (· 0) hr
    have h₁ := congrArg (· 1) hr
    simp only [Fin.isValue, one_div, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₀ h₁
    rw [← h₀, ← h₁]
    field_simp
  · intro h
    refine ⟨x / c, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
    · simp [h]
      field_simp

/-- 0 < a，0 < b のとき，点 (x, y) が2直線 OA，OB と C の和集合上にあるのは，y = x/a²（直線 OA），
y = x/b²（直線 OB），または x > 0，y > 0，y = 1/x（C）のとき。 -/
theorem mem_boundary_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    !₂[x, y] ∈ boundary a b ↔
      y = x / a ^ 2 ∨ y = x / b ^ 2 ∨ (0 < x ∧ 0 < y ∧ y = 1 / x) := by
  simp only [boundary, Set.mem_union, mem_line_iff ha, mem_line_iff hb, or_assoc]
  rfl

/-- 平面の点 (x, y) を `ℝ × ℝ` の元 (x, y) とみなしても，囲まれた部分（B 上にない点のうち，
Bᶜ の連結成分が有界なもの全体）は変わらない（この対応は連続な線形同型）。 -/
theorem preimage_enclosed (B : Set Plane) :
    (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹'
        {P | P ∉ B ∧ Bornology.IsBounded (connectedComponentIn Bᶜ P)} =
      {p | p ∉ (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' B ∧ Bornology.IsBounded
        (connectedComponentIn ((fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' B)ᶜ p)} := by
  let e : (ℝ × ℝ) ≃L[ℝ] Plane :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  change e ⁻¹' _ = {p | p ∉ e ⁻¹' B ∧ Bornology.IsBounded (connectedComponentIn (e ⁻¹' B)ᶜ p)}
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ?_
  have h : connectedComponentIn Bᶜ (e p) = e '' connectedComponentIn (e ⁻¹' B)ᶜ p := by
    have := e.toHomeomorph.image_connectedComponentIn (s := (e ⁻¹' B)ᶜ) hp
    rw [← Set.preimage_compl] at this
    simp only [ContinuousLinearEquiv.coe_toHomeomorph] at this
    rw [Set.image_preimage_eq _ e.surjective] at this
    rw [← Set.preimage_compl, this]
  rw [h]
  constructor
  · intro hb
    have := e.antilipschitzWith.isBounded_preimage hb
    rwa [Set.preimage_image_eq _ e.injective] at this
  · exact e.lipschitzWith.isBounded_image

/-- x > 0 のとき，min(x/a², 1/max(x, a)) = min(x/a², 1/x)（左辺は x ≤ 0 でも分母が正の，
ℝ 全体で連続な関数）。 -/
theorem min_one_div_max {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    min (x / a ^ 2) (1 / max x a) = min (x / a ^ 2) (1 / x) := by
  rcases le_total x a with hxa | hxa
  · have h₁ : x / a ^ 2 ≤ 1 / a := by
      rw [div_le_div_iff₀ (by positivity) ha]
      nlinarith
    have h₂ : x / a ^ 2 ≤ 1 / x := by
      rw [div_le_div_iff₀ (by positivity) hx]
      nlinarith
    rw [max_eq_right hxa, min_eq_left h₁, min_eq_left h₂]
  · rw [max_eq_left hxa]

/-- 囲まれた部分の外にある，2直線 OA，OB，C のどれの上にもない点 (x, y) からは，これらを
横切らずにいくらでも遠くへ行ける半直線が出る。x > 0，y > 0，xy < 1 でないときは原点から
遠ざかる向き，そうでないときは直線 OA の上側なら左向き，直線 OB の下側なら下向き
（直線 OB の上側かつ直線 OA の下側なら囲まれた部分に入る）。 -/
theorem not_isBounded_of_not_mem {a b : ℝ} (ha : 0 < a) (hab : a < b) (p : ℝ × ℝ)
    (hp : p ∉ (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' boundary a b)
    (hR : p ∉ regionBetween (fun x ↦ x / b ^ 2) (fun x ↦ min (x / a ^ 2) (1 / x)) (Set.Ioo 0 b)) :
    ¬ Bornology.IsBounded
      (connectedComponentIn ((fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' boundary a b)ᶜ p) := by
  have hb : 0 < b := ha.trans hab
  have hmem := mem_boundary_iff ha hb
  obtain ⟨x, y⟩ := p
  simp only [Set.mem_preimage, hmem, not_or] at hp
  obtain ⟨hpa, hpb, hpC⟩ := hp
  have hab2 : a ^ 2 < b ^ 2 := by nlinarith
  by_cases hq : 0 < x ∧ 0 < y ∧ x * y < 1
  · obtain ⟨hx, hy, hxy⟩ := hq
    have hba : x / b ^ 2 < x / a ^ 2 := div_lt_div_of_pos_left hx (by positivity) hab2
    rcases lt_or_gt_of_ne hpa with h₁ | h₁
    · rcases lt_or_gt_of_ne hpb with h₂ | h₂
      · -- 直線 OB の下側：下向きの半直線
        refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
          (fun t ht hq ↦ ?_)
        simp only [Set.mem_preimage, hmem, mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with hq | hq | ⟨-, hq₁, hq⟩
        · linarith
        · linarith
        · have : x * (y + -t) = 1 := by rw [hq]; field_simp
          nlinarith
      · -- 直線 OB の上側かつ直線 OA の下側：囲まれた部分に入る
        refine absurd ⟨⟨hx, ?_⟩, h₂, lt_min h₁ ?_⟩ hR
        · rw [div_lt_iff₀ (by positivity)] at h₂
          nlinarith
        · rw [lt_div_iff₀ hx]
          linarith
    · -- 直線 OA の上側：左向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
        (fun t ht hq ↦ ?_)
      simp only [Set.mem_preimage, hmem, mul_zero, add_zero, mul_neg, mul_one] at hq
      have h₃ : (x + -t) / a ^ 2 ≤ x / a ^ 2 := by gcongr; linarith
      have h₄ : (x + -t) / b ^ 2 ≤ x / b ^ 2 := by gcongr; linarith
      rcases hq with hq | hq | ⟨hq₀, -, hq⟩
      · linarith
      · linarith
      · have : y * (x + -t) = 1 := by rw [hq]; field_simp
        nlinarith
  · -- 原点から遠ざかる向きの半直線
    have hv : (x, y) ≠ 0 := by
      rintro h
      simp only [Prod.mk_eq_zero] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hpa (by simp)
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray hv (fun t ht hq' ↦ ?_)
    simp only [Set.mem_preimage, hmem] at hq'
    rcases hq' with h | h | ⟨h₁, h₂, h₃⟩
    · exact hpa (by
        have : (1 + t) * (y - x / a ^ 2) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · linarith)
    · exact hpb (by
        have : (1 + t) * (y - x / b ^ 2) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · linarith)
    · have hx : 0 < x := by nlinarith
      have hy : 0 < y := by nlinarith
      have h₄ : (y + t * y) * (x + t * x) = 1 := by rw [h₃]; field_simp
      have hxy : 1 ≤ x * y := by
        by_contra h'
        exact hq ⟨hx, hy, by linarith⟩
      have h₅ : (1 + t) ^ 2 * (x * y) = 1 := by linear_combination h₄
      have hxy' : x * y = 1 := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * t + t ^ 2) (by linarith : 0 ≤ x * y)]
      exact hpC ⟨hx, hy, by field_simp; linarith⟩

/-- 0 < a < b のとき，図形（平面の点 (x, y) を `ℝ × ℝ` の元とみなす）は 0 < x < b で
x/b² < y < min(x/a², 1/x) の部分（下側は直線 OB，上側は 0 < x ≤ a で直線 OA，a ≤ x < b で曲線 C）。 -/
theorem region_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' region a b =
      regionBetween (fun x ↦ x / b ^ 2) (fun x ↦ min (x / a ^ 2) (1 / x)) (Set.Ioo 0 b) := by
  have hb : 0 < b := ha.trans hab
  have hmem := mem_boundary_iff ha hb
  have hab2 : a ^ 2 < b ^ 2 := by nlinarith
  -- 上側の境界を ℝ 全体で連続な関数 min(x/a², 1/max(x, a)) に取り替える（0 < x では一致する）
  have hv : regionBetween (fun x ↦ x / b ^ 2) (fun x ↦ min (x / a ^ 2) (1 / max x a))
      (Set.Ioo 0 b) =
      regionBetween (fun x ↦ x / b ^ 2) (fun x ↦ min (x / a ^ 2) (1 / x)) (Set.Ioo 0 b) := by
    ext ⟨x, y⟩
    simp only [regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨hx, h₁, h₂⟩
      exact ⟨hx, h₁, by rwa [← min_one_div_max ha hx.1]⟩
    · rintro ⟨hx, h₁, h₂⟩
      exact ⟨hx, h₁, by rwa [min_one_div_max ha hx.1]⟩
  have hcont : Continuous fun x : ℝ ↦ min (x / a ^ 2) (1 / max x a) :=
    (continuous_id.div_const _).min (continuous_const.div (continuous_id.max continuous_const)
      fun x ↦ (ha.trans_le (le_max_right x a)).ne')
  rw [region, preimage_enclosed, ← hv]
  refine NyushiMath.enclosed_eq_regionBetween (by fun_prop) hcont ?_ ?_ ?_ ?_
  · -- 0 < x < b で x/b² < min(x/a², 1/x)
    intro x hx
    simp only [min_one_div_max ha hx.1]
    refine lt_min (div_lt_div_of_pos_left hx.1 (by positivity) hab2) ?_
    rw [div_lt_div_iff₀ (by positivity) hx.1]
    nlinarith [hx.1, hx.2]
  · -- 囲まれた部分は2直線 OA，OB，C と交わらない
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ hq
    simp only [min_one_div_max ha hx.1, lt_min_iff] at h₂
    simp only [Set.mem_preimage, hmem] at hq
    rcases hq with hq | hq | ⟨-, -, hq⟩
    · exact h₂.1.ne hq
    · exact h₁.ne' hq
    · exact h₂.2.ne hq
  · -- 境界を含めた部分のうち，2直線 OA，OB，C の上にない点は囲まれた部分に入る
    rintro ⟨x, y⟩ ⟨hx₀, hxb⟩ ⟨h₁, h₂⟩ hq
    simp only [Set.mem_compl_iff, Set.mem_preimage, hmem, not_or] at hq
    obtain ⟨hqa, hqb, hqC⟩ := hq
    dsimp only at hx₀ hxb h₁ h₂ hqa hqb hqC
    have hx : 0 < x := by
      refine lt_of_le_of_ne hx₀ fun h ↦ hqa ?_
      subst h
      have : y ≤ 0 / a ^ 2 := h₂.trans (min_le_left _ _)
      rw [zero_div] at h₁ this ⊢
      linarith
    rw [min_one_div_max ha hx] at h₂
    have h₁' : x / b ^ 2 < y := lt_of_le_of_ne h₁ (Ne.symm hqb)
    have h₂' : y < min (x / a ^ 2) (1 / x) := by
      refine lt_of_le_of_ne h₂ fun h ↦ ?_
      rcases min_choice (x / a ^ 2) (1 / x) with h' | h' <;> rw [h'] at h
      · exact hqa h
      · exact hqC ⟨hx, h ▸ by positivity, h⟩
    refine ⟨⟨hx, ?_⟩, h₁', ?_⟩
    · have h₃ : y < 1 / x := h₂'.trans_le (min_le_right _ _)
      rw [div_lt_iff₀ (by positivity)] at h₁'
      rw [lt_div_iff₀ hx] at h₃
      nlinarith
    · change y < min (x / a ^ 2) (1 / max x a)
      rwa [min_one_div_max ha hx]
  · -- 囲まれた部分の外の点を含む連結成分は有界でない
    intro p hp hR
    rw [hv] at hR
    exact not_isBounded_of_not_mem ha hab p hp hR

/-- 0 < a ≤ x のとき，曲線 C は直線 OA の下側にある：min(x/a², 1/x) = 1/x。 -/
theorem min_eq_right_of_le {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    min (x / a ^ 2) (1 / x) = 1 / x := by
  have hx0 : 0 < x := ha.trans_le hx
  refine min_eq_right ?_
  rw [div_le_div_iff₀ hx0 (by positivity)]
  nlinarith

/-- 0 ≤ x ≤ a のとき，直線 OA は曲線 C の下側にある：min(x/a², 1/x) = x/a²。 -/
theorem min_eq_left_of_le {a x : ℝ} (ha : 0 < a) (hx₀ : 0 ≤ x) (hx : x ≤ a) :
    min (x / a ^ 2) (1 / x) = x / a ^ 2 := by
  rcases hx₀.eq_or_lt with rfl | hx0
  · simp
  refine min_eq_left ?_
  rw [div_le_div_iff₀ (by positivity) hx0]
  nlinarith

/-- 上側の境界 min(x/a², 1/x) は [0, b] で積分可能。 -/
theorem integrableOn_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun x ↦ min (x / a ^ 2) (1 / x)) (Set.Icc 0 b) := by
  rw [← Set.Icc_union_Icc_eq_Icc ha.le hab.le]
  refine IntegrableOn.union ?_ ?_
  · refine (Continuous.integrableOn_Icc (by fun_prop : Continuous fun x : ℝ ↦ x / a ^ 2)).congr_fun
      (fun x hx ↦ (min_eq_left_of_le ha hx.1 hx.2).symm) measurableSet_Icc
  · refine (ContinuousOn.integrableOn_Icc ?_).congr_fun
      (fun x hx ↦ (min_eq_right_of_le ha hx.1).symm) measurableSet_Icc
    exact continuousOn_const.div continuousOn_id fun x hx ↦ (ha.trans_le hx.1).ne'

/-- 面積の計算：∫_0^b (min(x/a², 1/x) - x/b²) dx
= ∫_0^a (x/a² - x/b²) dx + ∫_a^b (1/x - x/b²) dx = log b - log a。 -/
theorem integral_upper_sub_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫ x in (0 : ℝ)..b, (min (x / a ^ 2) (1 / x) - x / b ^ 2) = log b - log a := by
  have hb : 0 < b := ha.trans hab
  have hi : IntegrableOn (fun x ↦ min (x / a ^ 2) (1 / x) - x / b ^ 2) (Set.Icc 0 b) :=
    (integrableOn_upper ha hab).sub (Continuous.integrableOn_Icc (by fun_prop))
  have hi₁ : IntervalIntegrable (fun x ↦ min (x / a ^ 2) (1 / x) - x / b ^ 2) volume 0 a :=
    (hi.mono_set (by rw [Set.uIcc_of_le ha.le]; exact Set.Icc_subset_Icc_right hab.le)
      ).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun x ↦ min (x / a ^ 2) (1 / x) - x / b ^ 2) volume a b :=
    (hi.mono_set (by rw [Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_left ha.le)
      ).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  have e₁ : ∫ x in (0 : ℝ)..a, (min (x / a ^ 2) (1 / x) - x / b ^ 2) =
      ∫ x in (0 : ℝ)..a, (x / a ^ 2 - x / b ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le ha.le] at hx
    simp only [min_eq_left_of_le ha hx.1 hx.2]
  have e₂ : ∫ x in a..b, (min (x / a ^ 2) (1 / x) - x / b ^ 2) =
      ∫ x in a..b, (1 / x - x / b ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx
    simp only [min_eq_right_of_le ha hx.1]
  have hc (c : ℝ) (u v : ℝ) : IntervalIntegrable (fun x : ℝ ↦ x / c) volume u v :=
    (continuous_id.div_const c).intervalIntegrable u v
  rw [e₁, e₂, intervalIntegral.integral_sub (hc _ _ _) (hc _ _ _),
    intervalIntegral.integral_sub ?_ (hc _ _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_div, integral_id, integral_id,
    integral_one_div_of_pos ha hb, log_div hb.ne' ha.ne']
  · field_simp
    ring
  · exact (continuousOn_const.div continuousOn_id fun x hx ↦
      (ha.trans_le (by rw [Set.uIcc_of_le hab.le] at hx; exact hx.1)).ne').intervalIntegrable

/-- (1) S = log b - log a。 -/
theorem part1 {a b : ℝ} (h : Admissible a b) : S a b = log b - log a := by
  obtain ⟨ha, -, hab⟩ := h
  -- 平面の点 (x, y) を `ℝ × ℝ` の元と同一視しても面積は変わらない。
  let e : ℝ × ℝ ≃ᵐ Plane :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e ⁻¹' region a b = (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' region a b := rfl
  rw [S, ← he.measure_preimage_equiv, hpre, region_eq ha hab,
    NyushiMath.area_regionBetween (ha.trans hab).le (Continuous.integrableOn_Icc (by fun_prop))
      (integrableOn_upper ha hab) ?_, integral_upper_sub_lower ha hab]
  intro x hx
  rcases le_total x a with hxa | hxa
  · rw [min_eq_left_of_le ha hx.1.le hxa]
    exact div_le_div_of_nonneg_left hx.1.le (by positivity) (by nlinarith)
  · rw [min_eq_right_of_le ha hxa, div_le_div_iff₀ (pow_pos (ha.trans hab) 2) (ha.trans_le hxa)]
    nlinarith [hx.2, ha.trans_le hxa]

/-- OA→ と OB→ の内積：OA→ · OB→ = ab + 1/(ab) > 0。 -/
theorem inner_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (pt b 0 - O 0) * (pt a 0 - O 0) + (pt b 1 - O 1) * (pt a 1 - O 1) := by
  simp only [pt, O, Fin.isValue, PiLp.zero_apply, sub_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  positivity

/-- 0 < a < b のとき，tan θ = (b/a - a/b)/(ab + 1/(ab)) = (b² - a²)/(a²b² + 1)。 -/
theorem tan_θ {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    tan (θ a b) = (b ^ 2 - a ^ 2) / (a ^ 2 * b ^ 2 + 1) := by
  have hb : 0 < b := ha.trans hab
  rw [θ, NyushiMath.tan_angle _ _ _ (inner_pos ha hb).ne']
  simp only [pt, O, Fin.isValue, PiLp.zero_apply, sub_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have : b * (1 / a) - a * (1 / b) = (b ^ 2 - a ^ 2) / (a * b) := by
    field_simp
  rw [this, abs_of_pos (div_pos (by nlinarith) (by positivity))]
  field_simp

/-- OA→ · OB→ > 0 なので θ は鋭角：θ < π/2。 -/
theorem θ_lt_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : θ a b < π / 2 := by
  have h := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two O (pt b) (pt a)
  by_contra hθ
  push Not at hθ
  have hπ : θ a b ≤ π := angle_le_pi _ _ _
  have hc : cos (θ a b) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_pos])
  have := inner_pos ha hb
  rw [← h] at this
  have : 0 ≤ dist O (pt b) * dist O (pt a) := by positivity
  rw [θ] at hc
  nlinarith

/-- 0 < a < b のとき，θ = arctan((b² - a²)/(a²b² + 1))。 -/
theorem θ_eq_arctan {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    θ a b = arctan ((b ^ 2 - a ^ 2) / (a ^ 2 * b ^ 2 + 1)) := by
  rw [← tan_θ ha hab, arctan_tan _ (θ_lt_pi_div_two ha (ha.trans hab))]
  linarith [angle_nonneg (pt b) O (pt a), pi_pos, show θ a b = ∠ (pt b) O (pt a) from rfl]

/-- 0 < a < 1，a < b のとき，θ = π/4 ⇔ b² - a² = a²b² + 1 ⇔ b = √((1 + a²)/(1 - a²))。 -/
theorem θ_eq_pi_div_four_iff {a b : ℝ} (h : Admissible a b) :
    θ a b = π / 4 ↔ b = √((1 + a ^ 2) / (1 - a ^ 2)) := by
  obtain ⟨ha, ha1, hab⟩ := h
  have hb : 0 < b := ha.trans hab
  have h1 : 0 < 1 - a ^ 2 := by nlinarith
  rw [θ_eq_arctan ha hab, ← arctan_one, arctan_injective.eq_iff,
    div_eq_one_iff_eq (by positivity)]
  constructor
  · intro h
    rw [← sqrt_sq hb.le]
    congr 1
    field_simp
    linarith
  · intro h
    have : b ^ 2 = (1 + a ^ 2) / (1 - a ^ 2) := by
      rw [h, sq_sqrt (by positivity)]
    field_simp at this
    linarith

/-- (2) θ = π/4 のとき，b = √((1 + a²)/(1 - a²))。 -/
theorem part2 {a b : ℝ} (h : Admissible a b) (hθ : θ a b = π / 4) :
    b = √((1 + a ^ 2) / (1 - a ^ 2)) := by
  exact (θ_eq_pi_div_four_iff h).1 hθ

/-- (3) の対象：A，B が θ = π/4 をみたしながら動くときの S の値全体。 -/
def values3 : Set ℝ := {v | ∃ a b, Admissible a b ∧ θ a b = π / 4 ∧ S a b = v}

/-- (3) の対象：a のとき S が最小となる。 -/
def IsMinimizer3 (a : ℝ) : Prop :=
  ∃ b, Admissible a b ∧ θ a b = π / 4 ∧ IsLeast values3 (S a b)

/-- 0 < a < 1 のとき，b = √((1 + a²)/(1 - a²)) は a < b をみたす（b > 1 > a）。 -/
theorem admissible_sqrt {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Admissible a √((1 + a ^ 2) / (1 - a ^ 2)) := by
  have h1 : 0 < 1 - a ^ 2 := by nlinarith
  refine ⟨ha, ha1, ha1.trans ?_⟩
  rw [lt_sqrt zero_le_one, one_pow, lt_div_iff₀ h1]
  nlinarith

/-- θ = π/4 のとき，S = log b - log a = -(1/2) log(a²(1 - a²)/(1 + a²))。 -/
theorem S_eq_of_θ {a b : ℝ} (h : Admissible a b) (hθ : θ a b = π / 4) :
    S a b = -(1 / 2) * log (a ^ 2 * (1 - a ^ 2) / (1 + a ^ 2)) := by
  have hb := part2 h hθ
  obtain ⟨ha, ha1, -⟩ := h
  have h1 : 0 < 1 - a ^ 2 := by nlinarith
  have h2 : 0 < 1 + a ^ 2 := by positivity
  rw [part1 ⟨ha, ha1, (admissible_sqrt ha ha1).2.2.trans_eq hb.symm⟩, hb, log_sqrt (by positivity),
    log_div h2.ne' h1.ne', log_div (by positivity) h2.ne', log_mul (by positivity) h1.ne',
    log_pow]
  push_cast
  ring

/-- w = 1 + a² とおくと a²(1 - a²)/(1 + a²) = 3 - (w + 2/w) = 3 - 2√2 - (w - √2)²/w。 -/
theorem ratio_eq (a : ℝ) :
    a ^ 2 * (1 - a ^ 2) / (1 + a ^ 2) = 3 - 2 * √2 - (1 + a ^ 2 - √2) ^ 2 / (1 + a ^ 2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hw : 0 < 1 + a ^ 2 := by positivity
  field_simp
  linear_combination h2

/-- 相加平均・相乗平均の関係：a > 0 のとき a²(1 - a²)/(1 + a²) ≤ 3 - 2√2 で，
等号は 1 + a² = √2，すなわち a = √(√2 - 1) のときに限る。 -/
theorem ratio_le {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (1 - a ^ 2) / (1 + a ^ 2) ≤ 3 - 2 * √2 ∧
      (a ^ 2 * (1 - a ^ 2) / (1 + a ^ 2) = 3 - 2 * √2 ↔ a = √(√2 - 1)) := by
  have hw : 0 < 1 + a ^ 2 := by positivity
  rw [ratio_eq]
  refine ⟨by linarith [div_nonneg (sq_nonneg (1 + a ^ 2 - √2)) hw.le], ?_⟩
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left hw.ne', sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    rw [← sqrt_sq ha.le]
    congr 1
    linarith
  · intro h
    have : a ^ 2 = √2 - 1 := by
      rw [h, sq_sqrt]
      linarith [show (1 : ℝ) ≤ √2 from one_le_sqrt.2 (by norm_num)]
    linarith

/-- θ = π/4 のとき S ≥ -(1/2) log(3 - 2√2) で，等号は a = √(√2 - 1) のときに限る。 -/
theorem S_ge {a b : ℝ} (h : Admissible a b) (hθ : θ a b = π / 4) :
    -(1 / 2) * log (3 - 2 * √2) ≤ S a b ∧
      (S a b = -(1 / 2) * log (3 - 2 * √2) ↔ a = √(√2 - 1)) := by
  obtain ⟨ha, ha1, -⟩ := id h
  have hr : 0 < a ^ 2 * (1 - a ^ 2) / (1 + a ^ 2) := by
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  obtain ⟨hle, heq⟩ := ratio_le ha
  rw [S_eq_of_θ h hθ]
  refine ⟨by linarith [log_le_log hr hle], ?_⟩
  rw [← heq]
  constructor
  · intro h'
    have : log (a ^ 2 * (1 - a ^ 2) / (1 + a ^ 2)) = log (3 - 2 * √2) := by linarith
    exact log_injOn_pos hr (hr.trans_le hle) this
  · intro h'
    rw [h']

/-- (3) S の最小値を与える a の値は √(√2 - 1)。 -/
theorem part3 (a : ℝ) : IsMinimizer3 a ↔ a = √(√2 - 1) := by
  have hs : 0 < √2 - 1 := by
    linarith [show (1 : ℝ) < √2 from (lt_sqrt zero_le_one).2 (by norm_num)]
  have ha₀ : 0 < √(√2 - 1) := sqrt_pos.2 hs
  have ha₀1 : √(√2 - 1) < 1 := by
    rw [sqrt_lt' one_pos]
    linarith [show √2 < 2 from (sqrt_lt' two_pos).2 (by norm_num)]
  -- a = √(√2 - 1) に対する b と，そのときの S の値。
  have h₀ := admissible_sqrt ha₀ ha₀1
  have hθ₀ := (θ_eq_pi_div_four_iff h₀).2 rfl
  have hS₀ := (S_ge h₀ hθ₀).2.2 rfl
  constructor
  · rintro ⟨b, h, hθ, hmin⟩
    refine (S_ge h hθ).2.1 (le_antisymm ?_ (S_ge h hθ).1)
    rw [← hS₀]
    exact hmin.2 ⟨_, _, h₀, hθ₀, rfl⟩
  · rintro rfl
    refine ⟨_, h₀, hθ₀, ⟨_, _, h₀, hθ₀, rfl⟩, ?_⟩
    rintro v ⟨a', b', h, hθ, rfl⟩
    rw [hS₀]
    exact (S_ge h hθ).1

namespace Alt.Derivative

/-- θ = π/4 のとき，u = a² とおくと S = (1/2) log((1 + u)/(u(1 - u)))。 -/
theorem S_eq_log {a b : ℝ} (h : Admissible a b) (hθ : θ a b = π / 4) :
    S a b = 1 / 2 * log ((1 + a ^ 2) / (a ^ 2 * (1 - a ^ 2))) := by
  rw [S_eq_of_θ h hθ, ← inv_div (a ^ 2 * (1 - a ^ 2)) (1 + a ^ 2), log_inv]
  ring

/-- 0 < u < 1 のとき，g(u) = (1 + u)/(u(1 - u)) の導関数は g'(u) = (u² + 2u - 1)/(u(1 - u))²。 -/
theorem hasDerivAt_g {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun u ↦ (1 + u) / (u * (1 - u))) ((u ^ 2 + 2 * u - 1) / (u * (1 - u)) ^ 2) u := by
  have hd : u * (1 - u) ≠ 0 := (mul_pos hu (sub_pos.2 hu1)).ne'
  have h₁ : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 u := (hasDerivAt_id' u).const_add 1
  have h₂ : HasDerivAt (fun u : ℝ ↦ u * (1 - u)) (1 * (1 - u) + u * -1) u :=
    (hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)
  convert h₁.div h₂ hd using 1
  field_simp
  ring

/-- 0 < √2 - 1 < 1。 -/
theorem sqrt_two_sub_one_mem : 0 < √2 - 1 ∧ √2 - 1 < 1 := by
  constructor
  · linarith [show (1 : ℝ) < √2 from (lt_sqrt zero_le_one).2 (by norm_num)]
  · linarith [show √2 < 2 from (sqrt_lt' two_pos).2 (by norm_num)]

/-- 0 < u < √2 - 1 で g'(u) < 0 なので，g は (0, √2 - 1] で狭義減少。 -/
theorem g_strictAntiOn :
    StrictAntiOn (fun u : ℝ ↦ (1 + u) / (u * (1 - u))) (Set.Ioc 0 (√2 - 1)) := by
  have hc1 := sqrt_two_sub_one_mem.2
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · exact (hasDerivAt_g hu.1 (hu.2.trans_lt hc1)).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hu
    have hu1 : u < 1 := hu.2.trans hc1
    rw [(hasDerivAt_g hu.1 hu1).deriv]
    have hd : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.2 hu1)
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    -- u² + 2u - 1 = (u + 1)² - (√2)² < 0。
    nlinarith [mul_pos (show 0 < √2 - (u + 1) by linarith [hu.2]) (show 0 < √2 + (u + 1) by
      linarith [hu.1, sqrt_nonneg 2])]

/-- √2 - 1 < u < 1 で g'(u) > 0 なので，g は [√2 - 1, 1) で狭義増加。 -/
theorem g_strictMonoOn :
    StrictMonoOn (fun u : ℝ ↦ (1 + u) / (u * (1 - u))) (Set.Ico (√2 - 1) 1) := by
  have hc0 := sqrt_two_sub_one_mem.1
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · exact (hasDerivAt_g (hc0.trans_le hu.1) hu.2).continuousAt.continuousWithinAt
  · rw [interior_Ico] at hu
    have hu0 : 0 < u := hc0.trans hu.1
    rw [(hasDerivAt_g hu0 hu.2).deriv]
    have hd : 0 < u * (1 - u) := mul_pos hu0 (sub_pos.2 hu.2)
    refine div_pos ?_ (by positivity)
    -- u² + 2u - 1 = (u + 1)² - (√2)² > 0。
    nlinarith [mul_pos (show 0 < u + 1 - √2 by linarith [hu.1]) (show 0 < √2 + (u + 1) by
      linarith [sqrt_nonneg 2])]

/-- 増減表：0 < u < 1 のとき g(u) ≥ g(√2 - 1) で，等号は u = √2 - 1 のときに限る。 -/
theorem g_ge {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    (1 + (√2 - 1)) / ((√2 - 1) * (1 - (√2 - 1))) ≤ (1 + u) / (u * (1 - u)) ∧
      ((1 + u) / (u * (1 - u)) = (1 + (√2 - 1)) / ((√2 - 1) * (1 - (√2 - 1))) ↔
        u = √2 - 1) := by
  obtain ⟨hc0, hc1⟩ := sqrt_two_sub_one_mem
  rcases lt_trichotomy u (√2 - 1) with hlt | rfl | hgt
  · have := g_strictAntiOn ⟨hu, hlt.le⟩ ⟨hc0, le_rfl⟩ hlt
    exact ⟨this.le, iff_of_false this.ne' hlt.ne⟩
  · exact ⟨le_rfl, iff_of_true rfl rfl⟩
  · have := g_strictMonoOn ⟨le_rfl, hc1⟩ ⟨hgt.le, hu1⟩ hgt
    exact ⟨this.le, iff_of_false this.ne' hgt.ne'⟩

/-- θ = π/4 のとき S ≥ (1/2) log g(√2 - 1) で，等号は a = √(√2 - 1) のときに限る
（log は単調増加なので，g(a²) の増減がそのまま S の増減になる）。 -/
theorem S_ge {a b : ℝ} (h : Admissible a b) (hθ : θ a b = π / 4) :
    1 / 2 * log ((1 + (√2 - 1)) / ((√2 - 1) * (1 - (√2 - 1)))) ≤ S a b ∧
      (S a b = 1 / 2 * log ((1 + (√2 - 1)) / ((√2 - 1) * (1 - (√2 - 1)))) ↔
        a = √(√2 - 1)) := by
  obtain ⟨ha, ha1, -⟩ := id h
  obtain ⟨hc0, hc1⟩ := sqrt_two_sub_one_mem
  have hu : 0 < a ^ 2 := by positivity
  have hu1 : a ^ 2 < 1 := by nlinarith
  have hg₀ : 0 < (1 + (√2 - 1)) / ((√2 - 1) * (1 - (√2 - 1))) :=
    div_pos (by linarith) (mul_pos hc0 (by linarith))
  obtain ⟨hle, heq⟩ := g_ge hu hu1
  rw [S_eq_log h hθ]
  refine ⟨by linarith [log_le_log hg₀ hle], ?_⟩
  constructor
  · intro h'
    have : log ((1 + a ^ 2) / (a ^ 2 * (1 - a ^ 2))) =
        log ((1 + (√2 - 1)) / ((√2 - 1) * (1 - (√2 - 1)))) := by linarith
    have hsq := heq.1 (log_injOn_pos (hg₀.trans_le hle) hg₀ this)
    rw [← sqrt_sq ha.le, hsq]
  · intro h'
    have : a ^ 2 = √2 - 1 := by rw [h', sq_sqrt hc0.le]
    rw [this]

/-- (3) 別解（微分による最小化）：S の最小値を与える a の値は √(√2 - 1)。 -/
theorem part3 (a : ℝ) : IsMinimizer3 a ↔ a = √(√2 - 1) := by
  obtain ⟨hs, hs1⟩ := sqrt_two_sub_one_mem
  have ha₀ : 0 < √(√2 - 1) := sqrt_pos.2 hs
  have ha₀1 : √(√2 - 1) < 1 := by
    rw [sqrt_lt' one_pos]
    linarith
  -- a = √(√2 - 1) に対する b と，そのときの S の値。
  have h₀ := admissible_sqrt ha₀ ha₀1
  have hθ₀ := (θ_eq_pi_div_four_iff h₀).2 rfl
  have hS₀ := (S_ge h₀ hθ₀).2.2 rfl
  constructor
  · rintro ⟨b, h, hθ, hmin⟩
    refine (S_ge h hθ).2.1 (le_antisymm ?_ (S_ge h hθ).1)
    rw [← hS₀]
    exact hmin.2 ⟨_, _, h₀, hθ₀, rfl⟩
  · rintro rfl
    refine ⟨_, h₀, hθ₀, ⟨_, _, h₀, hθ₀, rfl⟩, ?_⟩
    rintro v ⟨a', b', h, hθ, rfl⟩
    rw [hS₀]
    exact (S_ge h hθ).1

end Alt.Derivative

end NyushiMath.Nagoya.Y2026.Science.Problem01
