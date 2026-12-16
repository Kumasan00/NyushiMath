module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 京都大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem04

open MeasureTheory

/-- 曲線 C₁ の式 y = x² - 2|x|。 -/
def f₁ (x : ℝ) : ℝ := x ^ 2 - 2 * |x|

/-- 曲線 C₁: y = x² - 2|x|。 -/
def C₁ : Set (ℝ × ℝ) := {X | X.2 = f₁ X.1}

/-- 曲線 C₂ の式 y = x² - 5x + 7/4。 -/
noncomputable def f₂ (x : ℝ) : ℝ := x ^ 2 - 5 * x + 7 / 4

/-- 直線 l₁: x = 3/2。 -/
def l₁ : Set (ℝ × ℝ) := {X | X.1 = 3 / 2}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (f : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 l₂ の条件：点 (0, 0) と異なる点 (a, f₁(a)) で C₁ と接し，さらに C₂ とも接する。 -/
def IsL₂ (l : Set (ℝ × ℝ)) : Prop :=
  (∃ a, (a, f₁ a) ≠ (0, 0) ∧ l = tangent f₁ a) ∧ ∃ b, l = tangent f₂ b

/-- 曲線 C₁ の α ≤ x ≤ 3/2 の部分，線分 PQ，線分 QR の和集合。 -/
def boundary (α : ℝ) (P Q R : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X ∈ C₁ | X.1 ∈ Set.Icc α (3 / 2)} ∪ segment ℝ P Q ∪ segment ℝ Q R

/-- 曲線 C₁ の α ≤ x ≤ 3/2 の部分，線分 PQ，線分 QR で囲まれる図形：これらのどれの上にもない点の
うち，これらを横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた
部分は境界を含む）。 -/
def region (α : ℝ) (P Q R : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure {X | X ∉ boundary α P Q R ∧
    Bornology.IsBounded (connectedComponentIn (boundary α P Q R)ᶜ X)}

/-- 図形の面積。 -/
noncomputable def area (α : ℝ) (P Q R : ℝ × ℝ) : ℝ := (volume (region α P Q R)).toReal

/-- C₂ の x = t における接線は y = (2t - 5)x - t² + 7/4。 -/
theorem tangent_f₂ (t : ℝ) :
    tangent f₂ t = {X | X.2 = (2 * t - 5) * X.1 + (-t ^ 2 + 7 / 4)} := by
  have hd : deriv f₂ t = 2 * t - 5 := by
    have h : HasDerivAt f₂ (2 * t - 5) t := by
      have := ((hasDerivAt_pow 2 t).fun_sub ((hasDerivAt_id' t).const_mul 5)).add_const (7 / 4 : ℝ)
      unfold f₂
      convert this using 1
      ring
    exact h.deriv
  ext X
  simp only [tangent, Set.mem_ofPred_eq, hd, f₂]
  constructor <;> intro h <;> linear_combination h

/-- x > 0 のとき，C₁ の x = b における接線は y = (2b - 2)x - b²。 -/
theorem tangent_f₁_of_pos {b : ℝ} (hb : 0 < b) :
    tangent f₁ b = {X | X.2 = (2 * b - 2) * X.1 + -b ^ 2} := by
  have hd : deriv f₁ b = 2 * b - 2 := by
    have he : f₁ =ᶠ[nhds b] fun x ↦ x ^ 2 - 2 * x :=
      (lt_mem_nhds hb).mono fun x hx ↦ by simp [f₁, abs_of_pos hx]
    rw [he.deriv_eq]
    have := (hasDerivAt_pow 2 b).fun_sub ((hasDerivAt_id' b).const_mul 2)
    rw [this.deriv]
    ring
  ext X
  simp only [tangent, Set.mem_ofPred_eq, hd, f₁, abs_of_pos hb]
  constructor <;> intro h <;> linear_combination h

/-- x < 0 のとき，C₁ の x = a における接線は y = (2a + 2)x - a²。 -/
theorem tangent_f₁_of_neg {a : ℝ} (ha : a < 0) :
    tangent f₁ a = {X | X.2 = (2 * a + 2) * X.1 + -a ^ 2} := by
  have hd : deriv f₁ a = 2 * a + 2 := by
    have he : f₁ =ᶠ[nhds a] fun x ↦ x ^ 2 + 2 * x :=
      (gt_mem_nhds ha).mono fun x hx ↦ by simp [f₁, abs_of_neg hx]
    rw [he.deriv_eq]
    have := (hasDerivAt_pow 2 a).fun_add ((hasDerivAt_id' a).const_mul 2)
    rw [this.deriv]
    ring
  ext X
  simp only [tangent, Set.mem_ofPred_eq, hd, f₁, abs_of_neg ha]
  constructor <;> intro h <;> linear_combination h

/-- 2直線 y = mx + k，y = m'x + k' が一致するならば，傾きと切片がそれぞれ等しい。 -/
theorem line_eq {m k m' k' : ℝ}
    (h : {X : ℝ × ℝ | X.2 = m * X.1 + k} = {X | X.2 = m' * X.1 + k'}) : m = m' ∧ k = k' := by
  have h₀ : ((0 : ℝ), k) ∈ {X : ℝ × ℝ | X.2 = m * X.1 + k} := by simp
  have h₁ : ((1 : ℝ), m + k) ∈ {X : ℝ × ℝ | X.2 = m * X.1 + k} := by simp
  rw [h] at h₀ h₁
  simp only [Set.mem_ofPred_eq] at h₀ h₁
  constructor <;> linarith

/-- C₁ の x > 0 の部分の接線は C₂ に接しない（一致すると接点が b = -1/6 となり不適）。 -/
theorem not_tangent_of_pos {b t : ℝ} (hb : 0 < b) : tangent f₁ b ≠ tangent f₂ t := by
  intro h
  rw [tangent_f₁_of_pos hb, tangent_f₂] at h
  obtain ⟨h₁, h₂⟩ := line_eq h
  have ht : t = 4 / 3 := by
    have : b = t - 3 / 2 := by linarith
    subst this
    nlinarith
  linarith

/-- C₁ の x < 0 の部分の接線が C₂ の x = t における接線と一致するならば，a = -3/2，t = 2。 -/
theorem eq_of_tangent_of_neg {a t : ℝ} (ha : a < 0) (h : tangent f₁ a = tangent f₂ t) :
    a = -3 / 2 ∧ t = 2 := by
  rw [tangent_f₁_of_neg ha, tangent_f₂] at h
  obtain ⟨h₁, h₂⟩ := line_eq h
  have ht : t = 2 := by
    have : a = t - 7 / 2 := by linarith
    subst this
    nlinarith
  constructor <;> linarith

/-- 直線 l₂ の条件を満たすのは直線 y = -x - 9/4 だけである。 -/
theorem isL₂_iff (l : Set (ℝ × ℝ)) : IsL₂ l ↔ l = {X | X.2 = -X.1 - 9 / 4} := by
  have hl : {X : ℝ × ℝ | X.2 = -X.1 - 9 / 4} =
      {X | X.2 = (2 * (-3 / 2) + 2) * X.1 + -(-3 / 2) ^ 2} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨⟨a, ha0, rfl⟩, t, ht⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact ha0 (by simp [f₁])
    rcases ha.lt_or_gt with ha | ha
    · obtain ⟨rfl, -⟩ := eq_of_tangent_of_neg ha ht
      rw [hl, tangent_f₁_of_neg (by norm_num)]
    · exact absurd ht (not_tangent_of_pos ha)
  · rintro rfl
    refine ⟨⟨-3 / 2, by simp, ?_⟩, 2, ?_⟩
    · rw [hl, tangent_f₁_of_neg (by norm_num)]
    · rw [tangent_f₂]
      ext X
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linear_combination h

/-- (1) 点 (0, 0) と異なる点で C₁ と接し，さらに C₂ とも接する直線 l₂ はただ一つ存在する。 -/
theorem part1 : ∃! l : Set (ℝ × ℝ), IsL₂ l :=
  ⟨_, (isL₂_iff _).2 rfl, fun l hl ↦ (isL₂_iff l).1 hl⟩

/-- C₁ と l₂ の共有点 P は (-3/2, -3/4)。 -/
theorem P_eq {P : ℝ × ℝ} (hP : P ∈ C₁ ∩ {X | X.2 = -X.1 - 9 / 4}) : P = (-3 / 2, -3 / 4) := by
  obtain ⟨h₁, h₂⟩ := hP
  simp only [C₁, f₁, Set.mem_ofPred_eq] at h₁ h₂
  have hx : P.1 = -3 / 2 := by
    rcases le_or_gt 0 P.1 with h | h
    · rw [abs_of_nonneg h] at h₁
      nlinarith [sq_nonneg (P.1 - 1 / 2)]
    · rw [abs_of_neg h] at h₁
      have : (P.1 + 3 / 2) ^ 2 = 0 := by linear_combination h₁.symm.trans h₂
      linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  ext
  · exact hx
  · rw [h₂, hx]; norm_num

/-- l₁ と l₂ の共有点 Q は (3/2, -15/4)。 -/
theorem Q_eq {Q : ℝ × ℝ} (hQ : Q ∈ l₁ ∩ {X | X.2 = -X.1 - 9 / 4}) : Q = (3 / 2, -15 / 4) := by
  obtain ⟨h₁, h₂⟩ := hQ
  simp only [l₁, Set.mem_ofPred_eq] at h₁ h₂
  ext
  · exact h₁
  · rw [h₂, h₁]; norm_num

/-- 線分 PQ 上の点 Y は，x 座標が -3/2 ≤ x ≤ 3/2 の範囲の直線 y = -x - 9/4 上の点にほかならない。 -/
theorem mem_segment_iff (Y : ℝ × ℝ) :
    Y ∈ segment ℝ ((-3 / 2 : ℝ), (-3 / 4 : ℝ)) ((3 / 2 : ℝ), (-15 / 4 : ℝ)) ↔
      Y.1 ∈ Set.Icc (-3 / 2) (3 / 2) ∧ Y.2 = -Y.1 - 9 / 4 := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_Icc]
    refine ⟨⟨by linarith, by linarith⟩, by linear_combination (-9 / 4 : ℝ) * hst⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨(3 / 2 - Y.1) / 3, (Y.1 + 3 / 2) / 3, by linarith, by linarith, by ring, ?_⟩
    ext
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; rw [h₃]; ring

/-- -3/2 ≤ x ≤ 3/2 では C₁ は l₂ より上（l₂ 上を含む）にある。 -/
theorem l₂_le_f₁ (x : ℝ) : -x - 9 / 4 ≤ f₁ x := by
  unfold f₁
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (x + 3 / 2)]

/-- C₁ と l₁ の共有点 R は (3/2, -3/4)。 -/
theorem R_eq {R : ℝ × ℝ} (hR : R ∈ C₁ ∩ l₁) : R = (3 / 2, -3 / 4) := by
  obtain ⟨h₁, h₂⟩ := hR
  simp only [C₁, f₁, l₁, Set.mem_ofPred_eq] at h₁ h₂
  ext
  · exact h₂
  · rw [h₁, h₂]; norm_num [abs_of_pos]

/-- 線分 QR 上の点 Y は，x 座標が 3/2 で y 座標が -15/4 ≤ y ≤ -3/4 の範囲の点にほかならない。 -/
theorem mem_segment_QR_iff (Y : ℝ × ℝ) :
    Y ∈ segment ℝ ((3 / 2 : ℝ), (-15 / 4 : ℝ)) ((3 / 2 : ℝ), (-3 / 4 : ℝ)) ↔
      Y.1 = 3 / 2 ∧ Y.2 ∈ Set.Icc (-15 / 4) (-3 / 4) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_Icc]
    refine ⟨by linear_combination (3 / 2 : ℝ) * hst, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(-3 / 4 - Y.2) / 3, (Y.2 + 15 / 4) / 3, by linarith, by linarith, by ring, ?_⟩
    ext
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; rw [h₁]; ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; ring

/-- 境界上の点は，C₁ の -3/2 ≤ x ≤ 3/2 の部分，直線 y = -x - 9/4 の -3/2 ≤ x ≤ 3/2 の部分（線分 PQ），
x = 3/2，-15/4 ≤ y ≤ -3/4 の部分（線分 QR）のどれかの上の点にほかならない。 -/
theorem mem_boundary_iff (X : ℝ × ℝ) :
    X ∈ boundary (-3 / 2) (-3 / 2, -3 / 4) (3 / 2, -15 / 4) (3 / 2, -3 / 4) ↔
      (X.1 ∈ Set.Icc (-3 / 2) (3 / 2) ∧ X.2 = f₁ X.1) ∨
        (X.1 ∈ Set.Icc (-3 / 2) (3 / 2) ∧ X.2 = -X.1 - 9 / 4) ∨
          (X.1 = 3 / 2 ∧ X.2 ∈ Set.Icc (-15 / 4) (-3 / 4)) := by
  simp only [boundary, Set.mem_union, Set.mem_ofPred_eq, C₁, mem_segment_iff, mem_segment_QR_iff]
  tauto

/-- -3/2 < x < 3/2 では C₁ は l₂ より真に上にある。 -/
theorem l₂_lt_f₁ {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 2) (3 / 2)) : -x - 9 / 4 < f₁ x := by
  obtain ⟨h₁, -⟩ := hx
  unfold f₁
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x - 1 / 2)]
  · rw [abs_of_neg h]; nlinarith [mul_pos (by linarith : (0 : ℝ) < x + 3 / 2)
      (by linarith : (0 : ℝ) < x + 3 / 2)]

/-- 図形は -3/2 ≤ x ≤ 3/2 で -x - 9/4 ≤ y ≤ f₁(x) の部分。 -/
theorem region_eq :
    region (-3 / 2) (-3 / 2, -3 / 4) (3 / 2, -15 / 4) (3 / 2, -3 / 4) =
      {X | X.1 ∈ Set.Icc (-3 / 2) (3 / 2) ∧ X.2 ∈ Set.Icc (-X.1 - 9 / 4) (f₁ X.1)} := by
  have hc : Continuous f₁ := by unfold f₁; fun_prop
  have hf : f₁ (3 / 2) = -3 / 4 := by norm_num [f₁, abs_of_pos]
  have hf' : f₁ (-3 / 2) = -3 / 4 := by norm_num [f₁, abs_of_neg]
  refine NyushiMath.closure_enclosed_eq_between (by fun_prop) hc (by norm_num)
    (fun x hx ↦ l₂_lt_f₁ hx) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ hS
    rw [mem_boundary_iff] at hS
    simp only at hS h₁ h₂
    rcases hS with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · linarith
    · linarith [hx.2]
  · rintro ⟨x, y⟩ ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hS
    rw [Set.mem_compl_iff, mem_boundary_iff] at hS
    simp only at hS hx₁ hx₂ hy₁ hy₂ ⊢
    have hc' : y ≠ f₁ x := fun h ↦ hS (Or.inl ⟨⟨hx₁, hx₂⟩, h⟩)
    have hl : y ≠ -x - 9 / 4 := fun h ↦ hS (Or.inr (Or.inl ⟨⟨hx₁, hx₂⟩, h⟩))
    have hy₂' : y < f₁ x := lt_of_le_of_ne hy₂ hc'
    refine ⟨⟨lt_of_le_of_ne hx₁ ?_, lt_of_le_of_ne hx₂ ?_⟩, lt_of_le_of_ne hy₁ hl.symm, hy₂'⟩
    · rintro rfl
      rw [hf'] at hy₂'
      linarith
    · rintro rfl
      rw [hf] at hy₂
      exact hS (Or.inr (Or.inr ⟨rfl, by linarith, hy₂⟩))
  rintro ⟨x, y⟩ hpS hR
  rw [mem_boundary_iff] at hpS
  simp only [regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo] at hpS hR
  rcases le_or_gt x (-3 / 2) with hx | hx
  · -- x ≤ -3/2：左向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
      (fun t ht hq ↦ ?_)
    rw [mem_boundary_iff] at hq
    simp only [mul_zero, add_zero, mul_neg, mul_one, Set.mem_Icc] at hq
    obtain rfl : t = 0 := by rcases hq with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ <;> linarith
    simp only [neg_zero, add_zero] at hq
    exact hpS hq
  rcases le_or_gt (3 / 2) x with hx' | hx'
  · -- x ≥ 3/2：右向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
      (fun t ht hq ↦ ?_)
    rw [mem_boundary_iff] at hq
    simp only [mul_zero, add_zero, mul_one, Set.mem_Icc] at hq
    obtain rfl : t = 0 := by rcases hq with ⟨⟨-, h⟩, -⟩ | ⟨⟨-, h⟩, -⟩ | ⟨h, -⟩ <;> linarith
    simp only [add_zero] at hq
    exact hpS hq
  have hx₀ : x ∈ Set.Icc (-3 / 2) (3 / 2) := ⟨hx.le, hx'.le⟩
  have hc' : y ≠ f₁ x := fun h ↦ hpS (Or.inl ⟨hx₀, h⟩)
  have hl : y ≠ -x - 9 / 4 := fun h ↦ hpS (Or.inr (Or.inl ⟨hx₀, h⟩))
  rcases lt_or_gt_of_ne hl with hl | hl
  · -- 直線 y = -x - 9/4 より下：下向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
      (fun t ht hq ↦ ?_)
    rw [mem_boundary_iff] at hq
    simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
    rcases hq with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · linarith [l₂_le_f₁ x]
    · linarith
    · linarith
  have hu : f₁ x < y := by
    rcases lt_or_gt_of_ne hc' with h | h
    · exact absurd ⟨⟨hx, hx'⟩, hl, h⟩ hR
    · exact h
  -- C₁ より上：上向きの半直線
  refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
    (fun t ht hq ↦ ?_)
  rw [mem_boundary_iff] at hq
  simp only [mul_zero, add_zero, mul_one] at hq
  rcases hq with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · linarith
  · linarith [l₂_le_f₁ x]
  · linarith

/-- 面積は ∫_{-3/2}^0 (x + 3/2)² dx + ∫_0^{3/2} (x² - x + 9/4) dx。 -/
theorem area_eq_integral :
    area (-3 / 2) (-3 / 2, -3 / 4) (3 / 2, -15 / 4) (3 / 2, -3 / 4) =
      (∫ x in (-3 / 2 : ℝ)..0, (x + 3 / 2) ^ 2) + ∫ x in (0 : ℝ)..3 / 2, (x ^ 2 - x + 9 / 4) := by
  have hc : Continuous f₁ := by unfold f₁; fun_prop
  have hg : Continuous fun x : ℝ ↦ -x - 9 / 4 := by fun_prop
  rw [area, region_eq, NyushiMath.area_between hg.measurable hc.measurable (by norm_num)
    hg.integrableOn_Icc hc.integrableOn_Icc (fun x _ ↦ l₂_le_f₁ x)]
  have hi : Continuous fun x ↦ f₁ x - (-x - 9 / 4) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [f₁, abs_of_nonpos hx.2]
    ring
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [f₁, abs_of_nonneg hx.1]
    ring

/-- ∫_{-3/2}^0 (x + 3/2)² dx = 9/8。 -/
theorem integral_left : ∫ x in (-3 / 2 : ℝ)..0, (x + 3 / 2) ^ 2 = 9 / 8 := by
  rw [intervalIntegral.integral_comp_add_right (fun x ↦ x ^ 2), integral_pow]
  norm_num

/-- ∫_0^{3/2} (x² - x + 9/4) dx = 27/8。 -/
theorem integral_right : ∫ x in (0 : ℝ)..3 / 2, (x ^ 2 - x + 9 / 4) = 27 / 8 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · norm_num [integral_pow]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- (2) の l₂，P，α，Q，R が存在する：l₂: y = -x - 9/4，P(-3/2, -3/4)，α = -3/2，
Q(3/2, -15/4)，R(3/2, -3/4)。 -/
theorem exists_PQR : ∃ (l₂ : Set (ℝ × ℝ)) (P : ℝ × ℝ) (α : ℝ) (Q R : ℝ × ℝ),
    IsL₂ l₂ ∧ P ∈ C₁ ∩ l₂ ∧ P.1 = α ∧ Q ∈ l₁ ∩ l₂ ∧ R ∈ C₁ ∩ l₁ := by
  refine ⟨_, (-3 / 2, -3 / 4), -3 / 2, (3 / 2, -15 / 4), (3 / 2, -3 / 4), (isL₂_iff _).2 rfl,
    ?_, rfl, ?_, ?_⟩ <;>
    norm_num [C₁, f₁, l₁, abs_of_neg, abs_of_pos]

/-- (2) (1) の直線 l₂ について，C₁ と l₂ の共有点を P，その x 座標を α，l₁ と l₂ の共有点を Q，
C₁ と l₁ の共有点を R とすると，図形の面積は 9/2 である。 -/
theorem part2 (l₂ : Set (ℝ × ℝ)) (hl₂ : IsL₂ l₂) (P : ℝ × ℝ) (α : ℝ) (Q R : ℝ × ℝ)
    (hP : P ∈ C₁ ∩ l₂) (hα : P.1 = α) (hQ : Q ∈ l₁ ∩ l₂) (hR : R ∈ C₁ ∩ l₁) :
    area α P Q R = 9 / 2 := by
  rw [isL₂_iff] at hl₂
  subst hl₂
  obtain rfl := P_eq hP
  obtain rfl := Q_eq hQ
  obtain rfl := R_eq hR
  subst hα
  rw [area_eq_integral, integral_left, integral_right]
  norm_num

namespace Alt.Discriminant

/-- 曲線 y = f(x) の x = t における接線は，傾き f'(t)，切片 f(t) - f'(t)t の直線
y = f'(t)x + (f(t) - f'(t)t)。 -/
theorem tangent_eq_line (f : ℝ → ℝ) (t : ℝ) :
    tangent f t = {X | X.2 = deriv f t * X.1 + (f t - deriv f t * t)} := by
  ext X
  simp only [tangent, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

/-- x = t の近くで f と g が一致するならば，y = f(x) と y = g(x) の x = t における接線は一致する。 -/
theorem tangent_congr {f g : ℝ → ℝ} {t : ℝ} (h : f =ᶠ[nhds t] g) : tangent f t = tangent g t := by
  simp only [tangent, h.deriv_eq, h.eq_of_nhds]

/-- 放物線 y = x² + px + q の x = t における接線が直線 y = mx + k であることは，
x² + px + q - (mx + k) = (x - t)² が恒等的に成り立つ（x = t を重解にもつ）ことと同値。 -/
theorem line_eq_tangent_iff (p q m k t : ℝ) :
    {X : ℝ × ℝ | X.2 = m * X.1 + k} = tangent (fun x ↦ x ^ 2 + p * x + q) t ↔
      ∀ x, x ^ 2 + p * x + q - (m * x + k) = (x - t) ^ 2 := by
  have hd : deriv (fun x ↦ x ^ 2 + p * x + q) t = 2 * t + p := by
    have := ((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul p)).add_const q
    rw [this.deriv]
    ring
  rw [tangent_eq_line, hd]
  constructor
  · intro h
    obtain ⟨hm, hk⟩ := line_eq h
    intro x
    rw [hm, hk]
    ring
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have hm : m = 2 * t + p := by linarith
    have hk : k = t ^ 2 + p * t + q - (2 * t + p) * t := by linarith
    rw [hm, hk]

/-- x² + px + q - (mx + k) = (x - t)² が恒等的に成り立つことは，係数を比べて，
重解が t = (m - p)/2 で判別式 (p - m)² - 4(q - k) が 0 であることと同値。 -/
theorem forall_sq_iff (p q m k t : ℝ) :
    (∀ x, x ^ 2 + p * x + q - (m * x + k) = (x - t) ^ 2) ↔
      t = (m - p) / 2 ∧ (p - m) ^ 2 = 4 * (q - k) := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have ht : t = (m - p) / 2 := by linarith
    refine ⟨ht, ?_⟩
    subst ht
    linear_combination (-4 : ℝ) * h₀
  · rintro ⟨rfl, h⟩ x
    linear_combination (-1 / 4 : ℝ) * h

/-- 直線 y = mx + k が C₂ と接する条件：x² - (5 + m)x + 7/4 - k = 0 が重解をもつ，
すなわち (5 + m)² = 7 - 4k。 -/
theorem exists_tangent_f₂_iff (m k : ℝ) :
    (∃ t, {X : ℝ × ℝ | X.2 = m * X.1 + k} = tangent f₂ t) ↔ (5 + m) ^ 2 = 7 - 4 * k := by
  have hf : f₂ = fun x ↦ x ^ 2 + -5 * x + 7 / 4 := by
    funext x
    simp only [f₂]
    ring
  simp only [hf, line_eq_tangent_iff, forall_sq_iff]
  constructor
  · rintro ⟨t, -, h⟩
    linear_combination h
  · intro h
    exact ⟨_, rfl, by linear_combination h⟩

/-- 直線 y = mx + k が C₁ の x < 0 の部分 y = x² + 2x と接する条件：x² + (2 - m)x - k = 0 が
重解 x = (m - 2)/2 をもち，それが x < 0 を満たす，すなわち (2 - m)² = -4k かつ (m - 2)/2 < 0。 -/
theorem exists_tangent_f₁_neg_iff (m k : ℝ) :
    (∃ a < 0, {X : ℝ × ℝ | X.2 = m * X.1 + k} = tangent f₁ a) ↔
      (2 - m) ^ 2 = -4 * k ∧ (m - 2) / 2 < 0 := by
  have he {a : ℝ} (ha : a < 0) : tangent f₁ a = tangent (fun x ↦ x ^ 2 + 2 * x + 0) a :=
    tangent_congr <| (gt_mem_nhds ha).mono fun x hx ↦ by simp [f₁, abs_of_neg hx]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [he ha, line_eq_tangent_iff, forall_sq_iff] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨by linear_combination h, ha⟩
  · rintro ⟨h, ha⟩
    refine ⟨_, ha, ?_⟩
    rw [he ha, line_eq_tangent_iff, forall_sq_iff]
    exact ⟨rfl, by linear_combination h⟩

/-- 直線 y = mx + k が C₁ の x > 0 の部分 y = x² - 2x と接する条件：x² - (2 + m)x - k = 0 が
重解 x = (m + 2)/2 をもち，それが x > 0 を満たす，すなわち (2 + m)² = -4k かつ (m + 2)/2 > 0。 -/
theorem exists_tangent_f₁_pos_iff (m k : ℝ) :
    (∃ b > 0, {X : ℝ × ℝ | X.2 = m * X.1 + k} = tangent f₁ b) ↔
      (2 + m) ^ 2 = -4 * k ∧ 0 < (m + 2) / 2 := by
  have he {b : ℝ} (hb : 0 < b) : tangent f₁ b = tangent (fun x ↦ x ^ 2 + -2 * x + 0) b :=
    tangent_congr <| (lt_mem_nhds hb).mono fun x hx ↦ by simp [f₁, abs_of_pos hx]; ring
  constructor
  · rintro ⟨b, hb, h⟩
    rw [he hb, line_eq_tangent_iff, forall_sq_iff] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨by linear_combination h, ?_⟩
    linarith
  · rintro ⟨h, hb⟩
    refine ⟨(m - -2) / 2, by linarith, ?_⟩
    rw [he (by linarith), line_eq_tangent_iff, forall_sq_iff]
    exact ⟨rfl, by linear_combination h⟩

/-- (5 + m)² = 7 - 4k，(2 - m)² = -4k ならば，2式の差から m = -1，k = -9/4。 -/
theorem eq_of_neg {m k : ℝ} (h₂ : (5 + m) ^ 2 = 7 - 4 * k) (h₁ : (2 - m) ^ 2 = -4 * k) :
    m = -1 ∧ k = -9 / 4 := by
  have hm : m = -1 := by linear_combination (h₂ - h₁) / 14
  subst hm
  constructor
  · rfl
  · linear_combination h₁ / 4

/-- (5 + m)² = 7 - 4k，(2 + m)² = -4k ならば，2式の差から m = -7/3。 -/
theorem eq_of_pos {m k : ℝ} (h₂ : (5 + m) ^ 2 = 7 - 4 * k) (h₁ : (2 + m) ^ 2 = -4 * k) :
    m = -7 / 3 := by
  linear_combination (h₂ - h₁) / 6

/-- 直線 l₂ の条件を満たすのは直線 y = -x - 9/4 だけである。 -/
theorem isL₂_iff (l : Set (ℝ × ℝ)) : IsL₂ l ↔ l = {X | X.2 = -X.1 - 9 / 4} := by
  have hl : {X : ℝ × ℝ | X.2 = -X.1 - 9 / 4} = {X | X.2 = -1 * X.1 + -9 / 4} := by
    ext X
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨⟨a, ha0, rfl⟩, ht⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact ha0 (by simp [f₁])
    rw [tangent_eq_line] at ht ⊢
    set m := deriv f₁ a
    set k := f₁ a - m * a
    have hC₂ := (exists_tangent_f₂_iff m k).1 (ht.imp fun _ h ↦ h)
    rcases ha.lt_or_gt with ha | ha
    · obtain ⟨h₁, -⟩ := (exists_tangent_f₁_neg_iff m k).1 ⟨a, ha, (tangent_eq_line f₁ a).symm⟩
      obtain ⟨hm, hk⟩ := eq_of_neg hC₂ h₁
      rw [hl, hm, hk]
    · obtain ⟨h₁, h₀⟩ := (exists_tangent_f₁_pos_iff m k).1 ⟨a, ha, (tangent_eq_line f₁ a).symm⟩
      have hm := eq_of_pos hC₂ h₁
      rw [hm] at h₀
      norm_num at h₀
  · rintro rfl
    rw [hl]
    obtain ⟨a, ha, h⟩ := (exists_tangent_f₁_neg_iff (-1) (-9 / 4)).2 ⟨by norm_num, by norm_num⟩
    refine ⟨⟨a, fun h₀ ↦ ha.ne (congrArg Prod.fst h₀), h⟩, ?_⟩
    exact (exists_tangent_f₂_iff (-1) (-9 / 4)).2 (by norm_num)

/-- (1) 別解（判別式）：点 (0, 0) と異なる点で C₁ と接し，さらに C₂ とも接する直線 l₂ はただ一つ
存在する。 -/
theorem part1 : ∃! l : Set (ℝ × ℝ), IsL₂ l :=
  ⟨_, (isL₂_iff _).2 rfl, fun l hl ↦ (isL₂_iff l).1 hl⟩

end Alt.Discriminant

end NyushiMath.Kyoto.Y2025.Humanities.Problem04
