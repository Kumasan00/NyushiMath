module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Vector

/-!
# 慶應義塾大学 2026年度入試 理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem02

open EuclideanGeometry

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 問題の設定：α は平面で，O，A，B は α 上の点。OP = 2，OA = √2，OB = √3，
OP→・OB→ = OA→・OB→ = -2。 -/
def Setting (α : AffineSubspace ℝ Space) (P O A B : Space) : Prop :=
  Module.finrank ℝ α.direction = 2 ∧ O ∈ α ∧ A ∈ α ∧ B ∈ α ∧
    dist O P = 2 ∧ dist O A = √2 ∧ dist O B = √3 ∧
    inner ℝ (P - O) (B - O) = -2 ∧ inner ℝ (A - O) (B - O) = -2

/-- Q は線分 AB 上の点で，OQ→ と OB→ は垂直。 -/
def IsQ (O A B Q : Space) : Prop :=
  Q ∈ segment ℝ A B ∧ inner ℝ (Q - O) (B - O) = 0

/-- 点 P を通り平面 α に垂直な直線：P を通り，方向が α の方向の直交補空間であるもの。 -/
noncomputable def perpLine (α : AffineSubspace ℝ Space) (P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' P α.directionᗮ

/-- (4) の H：点 P を通り平面 α に垂直な直線と α の交点。 -/
def IsH (α : AffineSubspace ℝ Space) (P H : Space) : Prop := H ∈ perpLine α P ∧ H ∈ α

/-- (5) の対象：点 P が平面 α 上にあるときの OP→・OA→ の値全体。 -/
def innerValues : Set ℝ :=
  {c | ∃ α P O A B, Setting α P O A B ∧ P ∈ α ∧ inner ℝ (P - O) (A - O) = c}

/-- 条件の言い換え：|OP→|² = 4，|OA→|² = 2，|OB→|² = 3。 -/
theorem Setting.inner_self {α : AffineSubspace ℝ Space} {P O A B : Space}
    (h : Setting α P O A B) :
    inner ℝ (P - O) (P - O) = 4 ∧ inner ℝ (A - O) (A - O) = 2 ∧ inner ℝ (B - O) (B - O) = 3 := by
  obtain ⟨_, _, _, _, hP, hA, hB, _⟩ := h
  rw [dist_comm, dist_eq_norm] at hP hA hB
  simp only [real_inner_self_eq_norm_sq, hP, hA, hB]
  norm_num

/-- OA→，OB→ は1次独立（xOA→ + yOB→ = 0 と OA→，OB→ の内積をとると 2x - 2y = 0，-2x + 3y = 0）。 -/
theorem linearIndependent_of_inner {a b : Space} (haa : inner ℝ a a = 2) (hbb : inner ℝ b b = 3)
    (hab : inner ℝ a b = -2) : LinearIndependent ℝ ![a, b] := by
  refine LinearIndependent.pair_iff.2 fun x y h ↦ ?_
  have h₁ : inner ℝ (x • a + y • b) a = 0 := by rw [h, inner_zero_left]
  have h₂ : inner ℝ (x • a + y • b) b = 0 := by rw [h, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h₁ h₂
  rw [real_inner_comm a b, haa, hab] at h₁
  rw [hab, hbb] at h₂
  constructor <;> linarith

/-- 具体例の平面：O を原点，A(1, 1, 0)，B(-1, -1, 1) とするとき，点 P が平面 OAB 上にあるのは，
OP→ = sOA→ + tOB→ と書けるとき。 -/
theorem mem_example {P : Space} :
    P ∈ affineSpan ℝ {(0 : Space), !₂[1, 1, 0], !₂[-1, -1, 1]} ↔
      ∃ s t : ℝ, P = s • !₂[1, 1, 0] + t • !₂[-1, -1, 1] := by
  simpa only [vsub_eq_sub, sub_zero] using NyushiMath.mem_affineSpan_iff_exists_vsub_eq
    (O := (0 : Space)) (P := !₂[1, 1, 0]) (Q := !₂[-1, -1, 1]) (X := P)

/-- 具体例：O を原点，A(1, 1, 0)，B(-1, -1, 1) とし，|OP→|² = 4，OP→・OB→ = -2 となる P をとると，
平面 OAB と P，O，A，B は条件を満たす。 -/
theorem setting_example {P : Space} (hP : inner ℝ P P = 4)
    (hPB : inner ℝ P !₂[-1, -1, 1] = -2) :
    Setting (affineSpan ℝ {(0 : Space), !₂[1, 1, 0], !₂[-1, -1, 1]}) P 0
      !₂[1, 1, 0] !₂[-1, -1, 1] := by
  have hAA : inner ℝ (!₂[1, 1, 0] : Space) !₂[1, 1, 0] = 2 := by
    rw [NyushiMath.vec_inner_fin_three]; norm_num
  have hBB : inner ℝ (!₂[-1, -1, 1] : Space) !₂[-1, -1, 1] = 3 := by
    rw [NyushiMath.vec_inner_fin_three]; norm_num
  have hAB : inner ℝ (!₂[1, 1, 0] : Space) !₂[-1, -1, 1] = -2 := by
    rw [NyushiMath.vec_inner_fin_three]; norm_num
  refine ⟨?_, mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp),
    ?_, ?_, ?_, ?_, ?_⟩
  · have hr := finrank_span_eq_card (linearIndependent_of_inner hAA hBB hAB)
    rw [Matrix.range_cons_cons_empty] at hr
    rw [NyushiMath.direction_affineSpan_triple, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, hr,
      Fintype.card_fin]
  · rw [dist_zero_left, norm_eq_sqrt_real_inner, hP, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  · rw [dist_zero_left, norm_eq_sqrt_real_inner, hAA]
  · rw [dist_zero_left, norm_eq_sqrt_real_inner, hBB]
  · rw [sub_zero, sub_zero, hPB]
  · rw [sub_zero, sub_zero, hAB]

/-- 条件を満たす配置は，P が α 上にあるものも，α 上にないものも存在する。 -/
theorem exists_setting :
    (∃ α P O A B, Setting α P O A B ∧ P ∈ α) ∧ ∃ α P O A B, Setting α P O A B ∧ P ∉ α := by
  constructor
  · refine ⟨_, _, _, _, _, setting_example (P := !₂[0, 0, -2]) ?_ ?_,
      mem_example.2 ⟨-2, -2, ?_⟩⟩
    · rw [NyushiMath.vec_inner_fin_three]; norm_num
    · rw [NyushiMath.vec_inner_fin_three]; norm_num
    · rw [NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
      norm_num
  · refine ⟨_, _, _, _, _, setting_example (P := !₂[2, 0, 0]) ?_ ?_, fun hP ↦ ?_⟩
    · rw [NyushiMath.vec_inner_fin_three]; norm_num
    · rw [NyushiMath.vec_inner_fin_three]; norm_num
    · obtain ⟨s, t, h⟩ := mem_example.1 hP
      rw [NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three] at h
      obtain ⟨h₁, h₂, _⟩ := h
      linarith

/-- 線分 AB を t : (1 - t) に分ける点 X に対して，OX→ = (1 - t)OA→ + tOB→。 -/
theorem lineMap_sub_eq (O A B : Space) (t : ℝ) :
    AffineMap.lineMap A B t - O = (1 - t) • (A - O) + t • (B - O) := by
  rw [AffineMap.lineMap_apply_module]
  module

/-- 線分 AB を t : (1 - t) に分ける点 X に対して，OX→・OB→ = -2(1 - t) + 3t = 5t - 2。 -/
theorem inner_lineMap_sub {α : AffineSubspace ℝ Space} {P O A B : Space}
    (h : Setting α P O A B) (t : ℝ) :
    inner ℝ (AffineMap.lineMap A B t - O) (B - O) = 5 * t - 2 := by
  obtain ⟨_, _, hBB⟩ := h.inner_self
  obtain ⟨_, _, _, _, _, _, _, _, hAB⟩ := h
  rw [lineMap_sub_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hAB, hBB]
  ring

/-- 条件を満たすどの配置に対しても，点 Q が存在する。 -/
theorem exists_isQ {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    ∃ Q, IsQ O A B Q := by
  refine ⟨AffineMap.lineMap A B (2 / 5 : ℝ), ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨2 / 5, by norm_num, rfl⟩
  · rw [inner_lineMap_sub h]
    norm_num

/-- 条件を満たすどの配置に対しても，点 H が存在する。 -/
theorem exists_isH {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    ∃ H, IsH α P H := by
  have : Nonempty α := ⟨O, h.2.1⟩
  exact ⟨EuclideanGeometry.orthogonalProjection α P,
    AffineSubspace.mem_mk'.2
      (EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal α P),
    EuclideanGeometry.orthogonalProjection_mem P⟩

/-- (1) (キ) cos∠POB = -√3/3。 -/
theorem part1 {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    Real.cos (∠ P O B) = -√3 / 3 := by
  obtain ⟨_, _, _, _, hP, _, hB, hPB, _⟩ := h
  rw [dist_comm, dist_eq_norm] at hP hB
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, hPB, hP,
    hB]
  have h3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- (2) の途中：OQ→・OB→ = 5t - 2 = 0 より，Q は線分 AB を 2/5 : 3/5 に内分する点。 -/
theorem IsQ.eq_lineMap {α : AffineSubspace ℝ Space} {P O A B Q : Space} (hQ : IsQ O A B Q)
    (h : Setting α P O A B) : Q = AffineMap.lineMap A B (2 / 5 : ℝ) := by
  obtain ⟨hseg, hperp⟩ := hQ
  rw [segment_eq_image_lineMap] at hseg
  obtain ⟨t, _, rfl⟩ := hseg
  rw [inner_lineMap_sub h] at hperp
  rw [show t = 2 / 5 by linarith]

/-- (2) t = AQ/AB の値は 2/5。 -/
theorem part2 {α : AffineSubspace ℝ Space} {P O A B Q : Space} (h : Setting α P O A B)
    (hQ : IsQ O A B Q) : dist A Q / dist A B = 2 / 5 := by
  have hAB : dist A B ≠ 0 := by
    intro h0
    -- A = B なら |OB→|² = OA→・OB→ となるが，3 ≠ -2
    obtain ⟨_, _, hBB⟩ := h.inner_self
    have hAB := h.2.2.2.2.2.2.2.2
    rw [dist_eq_zero.1 h0, hBB] at hAB
    norm_num at hAB
  rw [hQ.eq_lineMap h, dist_left_lineMap, mul_div_cancel_right₀ _ hAB]
  norm_num

/-- (2) より，OQ→ = (3/5)OA→ + (2/5)OB→。 -/
theorem IsQ.sub_eq {α : AffineSubspace ℝ Space} {P O A B Q : Space} (hQ : IsQ O A B Q)
    (h : Setting α P O A B) : Q - O = (3 / 5 : ℝ) • (A - O) + (2 / 5 : ℝ) • (B - O) := by
  rw [hQ.eq_lineMap h, lineMap_sub_eq]
  norm_num

/-- (3) の途中：|OQ→|² = (9・2 + 12・(-2) + 4・3)/25 = 6/25。 -/
theorem IsQ.inner_self {α : AffineSubspace ℝ Space} {P O A B Q : Space} (hQ : IsQ O A B Q)
    (h : Setting α P O A B) : inner ℝ (Q - O) (Q - O) = 6 / 25 := by
  obtain ⟨_, hAA, hBB⟩ := h.inner_self
  have hAB := h.2.2.2.2.2.2.2.2
  rw [real_inner_self_eq_norm_sq] at hAA hBB ⊢
  rw [hQ.sub_eq h, NyushiMath.norm_smul_add_smul_sq, hAA, hBB, hAB]
  norm_num

/-- (3) (ク) OQ = √6/5。 -/
theorem part3 {α : AffineSubspace ℝ Space} {P O A B Q : Space} (h : Setting α P O A B)
    (hQ : IsQ O A B Q) : dist O Q = √6 / 5 := by
  rw [dist_comm, dist_eq_norm, norm_eq_sqrt_real_inner, hQ.inner_self h,
    Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- 平面 α の方向は，その中の1次独立な2つのベクトル u，v の1次結合全体。 -/
theorem exists_eq_add_of_mem_direction {α : AffineSubspace ℝ Space}
    (hα : Module.finrank ℝ α.direction = 2) {u v w : Space} (hu : u ∈ α.direction)
    (hv : v ∈ α.direction) (huv : LinearIndependent ℝ ![u, v]) (hw : w ∈ α.direction) :
    ∃ k l : ℝ, w = k • u + l • v := by
  have hr := finrank_span_eq_card huv
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at hr
  have hle : Submodule.span ℝ {u, v} ≤ α.direction :=
    Submodule.span_le.2 (Set.insert_subset hu (Set.singleton_subset_iff.2 hv))
  rw [← Submodule.eq_of_le_of_finrank_eq hle (hr.trans hα.symm)] at hw
  obtain ⟨k, l, hkl⟩ := Submodule.mem_span_pair.1 hw
  exact ⟨k, l, hkl.symm⟩

/-- OQ→ は平面 α に平行（Q は α 上の線分 AB 上にあるから）。 -/
theorem IsQ.sub_mem_direction {α : AffineSubspace ℝ Space} {P O A B Q : Space}
    (hQ : IsQ O A B Q) (h : Setting α P O A B) : Q - O ∈ α.direction := by
  obtain ⟨_, hO, hA, hB, _⟩ := h
  exact AffineSubspace.vsub_mem_direction
    (AffineSubspace.convex α |>.segment_subset hA hB hQ.1) hO

/-- OQ→，OB→ は1次独立（0 でなく，互いに垂直だから）。 -/
theorem IsQ.linearIndependent {α : AffineSubspace ℝ Space} {P O A B Q : Space}
    (hQ : IsQ O A B Q) (h : Setting α P O A B) : LinearIndependent ℝ ![Q - O, B - O] := by
  obtain ⟨_, _, hBB⟩ := h.inner_self
  refine LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_
  have h₁ : inner ℝ (x • (Q - O) + y • (B - O)) (Q - O) = 0 := by rw [hxy, inner_zero_left]
  have h₂ : inner ℝ (x • (Q - O) + y • (B - O)) (B - O) = 0 := by rw [hxy, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h₁ h₂
  rw [real_inner_comm (Q - O) (B - O), hQ.2, hQ.inner_self h] at h₁
  rw [hQ.2, hBB] at h₂
  constructor <;> linarith

/-- PH→ は平面 α に垂直なので，α 上の点 X に対して OH→・OX→ = OP→・OX→。 -/
theorem IsH.inner_eq {α : AffineSubspace ℝ Space} {P O A B H X : Space} (hH : IsH α P H)
    (h : Setting α P O A B) (hX : X ∈ α) :
    inner ℝ (H - O) (X - O) = inner ℝ (P - O) (X - O) := by
  have hperp := Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction hX h.2.1) (AffineSubspace.mem_mk'.1 hH.1)
  rw [vsub_eq_sub, vsub_eq_sub, ← sub_sub_sub_cancel_right H P O, inner_sub_left] at hperp
  linarith

/-- (4) (ケ) OH→ は実数 k，l を用いて OH→ = kOQ→ + lOB→ と表すことができ，このとき l = -2/3。 -/
theorem part4 {α : AffineSubspace ℝ Space} {P O A B Q H : Space} (h : Setting α P O A B)
    (hQ : IsQ O A B Q) (hH : IsH α P H) :
    (∃ k l : ℝ, H - O = k • (Q - O) + l • (B - O)) ∧
      ∀ k l : ℝ, H - O = k • (Q - O) + l • (B - O) → l = -2 / 3 := by
  have hHO : H - O ∈ α.direction := AffineSubspace.vsub_mem_direction hH.2 h.2.1
  refine ⟨exists_eq_add_of_mem_direction h.1 (hQ.sub_mem_direction h)
    (AffineSubspace.vsub_mem_direction h.2.2.2.1 h.2.1) (hQ.linearIndependent h) hHO, ?_⟩
  intro k l hkl
  obtain ⟨_, _, hBB⟩ := h.inner_self
  -- PH→・OB→ = 0，つまり OH→・OB→ = OP→・OB→
  have hperp := hH.inner_eq h h.2.2.2.1
  rw [h.2.2.2.2.2.2.2.1, hkl, inner_add_left, real_inner_smul_left, real_inner_smul_left, hQ.2,
    hBB] at hperp
  linarith

/-- (5) の途中：OH→ = kOQ→ - (2/3)OB→ と表すと，OP→・OA→ = (2/5)k + 4/3
（OP→・OQ→ = OH→・OQ→ = (6/25)k に OQ→ = (3/5)OA→ + (2/5)OB→ を代入する）。 -/
theorem inner_OP_OA_eq {α : AffineSubspace ℝ Space} {P O A B Q H : Space}
    (h : Setting α P O A B) (hQ : IsQ O A B Q) (hH : IsH α P H) {k : ℝ}
    (hk : H - O = k • (Q - O) + (-2 / 3 : ℝ) • (B - O)) :
    inner ℝ (P - O) (A - O) = 2 / 5 * k + 4 / 3 := by
  have hQα : Q ∈ α := AffineSubspace.convex α |>.segment_subset h.2.2.1 h.2.2.2.1 hQ.1
  have h₁ := hH.inner_eq h hQα
  rw [hk, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (Q - O) (B - O), hQ.2, hQ.inner_self h, hQ.sub_eq h, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, h.2.2.2.2.2.2.2.1] at h₁
  linarith

/-- (5) の途中：OH→ = kOQ→ - (2/3)OB→ と表すと，
PH² = OP² - OH² = 4 - ((6/25)k² + 4/3)。 -/
theorem inner_PH_self {α : AffineSubspace ℝ Space} {P O A B Q H : Space}
    (h : Setting α P O A B) (hQ : IsQ O A B Q) (hH : IsH α P H) {k : ℝ}
    (hk : H - O = k • (Q - O) + (-2 / 3 : ℝ) • (B - O)) :
    inner ℝ (P - H) (P - H) = 4 - (6 / 25 * k ^ 2 + 4 / 3) := by
  obtain ⟨hPP, _, hBB⟩ := h.inner_self
  have hHH : inner ℝ (H - O) (H - O) = 6 / 25 * k ^ 2 + 4 / 3 := by
    have hQQ := hQ.inner_self h
    rw [real_inner_self_eq_norm_sq] at hQQ hBB
    rw [hk, NyushiMath.inner_smul_add_smul_smul_add_smul, hQQ, hBB, hQ.2]
    ring
  rw [← sub_sub_sub_cancel_right P H O, real_inner_sub_sub_self, hPP,
    ← hH.inner_eq h hH.2, hHH]
  ring

/-- (5) の本体：P が α 上にある ⟺ PH = 0 ⟺ k² = 100/9 ⟺ k = ±10/3 ⟺ OP→・OA→ = 0，8/3。 -/
theorem mem_iff {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3 := by
  obtain ⟨Q, hQ⟩ := exists_isQ h
  obtain ⟨H, hH⟩ := exists_isH h
  obtain ⟨⟨k, l, hkl⟩, hl⟩ := part4 h hQ hH
  obtain rfl := hl k l hkl
  have hPH := inner_PH_self h hQ hH hkl
  have hPα : P ∈ α ↔ inner ℝ (P - H) (P - H) = 0 := by
    rw [inner_self_eq_zero, sub_eq_zero]
    refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸ hH.2⟩
    -- P が α 上にあれば，PH→ は α に平行かつ垂直なので 0
    have h₁ := hH.inner_eq h hP
    have h₂ := hH.inner_eq h hH.2
    rw [real_inner_comm] at h₁
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← sub_sub_sub_cancel_right P H O,
      real_inner_sub_sub_self]
    linarith
  rw [hPα, hPH, inner_OP_OA_eq h hQ hH hkl]
  constructor
  · intro hk
    have : (k + 10 / 3) * (k - 10 / 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with hk | hk
    · left; linarith
    · right; linarith
  · rintro (hk | hk)
    · rw [show k = -10 / 3 by linarith]; norm_num
    · rw [show k = 10 / 3 by linarith]; norm_num

/-- P が α 上にあるための条件から，OP→・OA→ の値全体が {0, 8/3} であることが従う。0 と 8/3 は，
A(1, 1, 0)，B(-1, -1, 1) に対して P(0, 0, -2)，P(4/3, 4/3, 2/3) で実際にとる。 -/
theorem innerValues_eq
    (hiff : ∀ α P O A B, Setting α P O A B →
      (P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3)) :
    innerValues = {0, 8 / 3} := by
  ext c
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, P, O, A, B, h, hP, rfl⟩
    exact (hiff α P O A B h).1 hP
  · rintro (rfl | rfl)
    · have h := setting_example (P := !₂[0, 0, -2])
        (by rw [NyushiMath.vec_inner_fin_three]; norm_num)
        (by rw [NyushiMath.vec_inner_fin_three]; norm_num)
      have hc : inner ℝ ((!₂[0, 0, -2] : Space) - 0) (!₂[1, 1, 0] - 0) = 0 := by
        rw [sub_zero, sub_zero, NyushiMath.vec_inner_fin_three]; norm_num
      exact ⟨_, _, _, _, _, h, (hiff _ _ _ _ _ h).2 (.inl hc), hc⟩
    · have h := setting_example (P := !₂[4 / 3, 4 / 3, 2 / 3])
        (by rw [NyushiMath.vec_inner_fin_three]; norm_num)
        (by rw [NyushiMath.vec_inner_fin_three]; norm_num)
      have hc : inner ℝ ((!₂[4 / 3, 4 / 3, 2 / 3] : Space) - 0) (!₂[1, 1, 0] - 0) = 8 / 3 := by
        rw [sub_zero, sub_zero, NyushiMath.vec_inner_fin_three]; norm_num
      exact ⟨_, _, _, _, _, h, (hiff _ _ _ _ _ h).2 (.inr hc), hc⟩

/-- (5) (コ) 0，(サ) 8/3：点 P が平面 α 上にあるときの OP→・OA→ の値は 0 と 8/3 の2つ（どちらも
実際にとる）で，点 P が平面 α 上にあるのは，OP→・OA→ の値が 0 または 8/3 のときである。 -/
theorem part5 :
    innerValues = {0, 8 / 3} ∧
      ∀ α P O A B, Setting α P O A B →
        (P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3) := by
  exact ⟨innerValues_eq fun _ _ _ _ _ ↦ mem_iff, fun _ _ _ _ _ ↦ mem_iff⟩

namespace Alt.Pythagoras

/-- AB² = OA² + OB² - 2OA→・OB→ = 9 より，AB = 3。 -/
theorem dist_AB {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    dist A B = 3 := by
  obtain ⟨_, hAA, hBB⟩ := h.inner_self
  rw [dist_eq_norm, norm_eq_sqrt_real_inner, ← sub_sub_sub_cancel_right A B O,
    real_inner_sub_sub_self, hAA, hBB, h.2.2.2.2.2.2.2.2,
    show (2 - 2 * -2 + 3 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- (3) 別解（三平方の定理）：AB = 3 と (2) より BQ = 9/5 で，∠QOB = 90° だから
OQ² = BQ² - OB² = 81/25 - 3 = 6/25。よって OQ = √6/5。 -/
theorem part3 {α : AffineSubspace ℝ Space} {P O A B Q : Space} (h : Setting α P O A B)
    (hQ : IsQ O A B Q) : dist O Q = √6 / 5 := by
  have hBQ : dist B Q = 9 / 5 := by
    rw [hQ.eq_lineMap h, dist_comm, dist_lineMap_right, dist_AB h]
    norm_num
  have hpyth := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two Q O B).2
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 hQ.2)
  rw [dist_comm Q B, dist_comm Q O, dist_comm B O, hBQ, h.2.2.2.2.2.2.1, ← sq, ← sq, ← sq,
    Real.sq_sqrt (by norm_num)] at hpyth
  rw [← Real.sqrt_sq (dist_nonneg (x := O) (y := Q)), show dist O Q ^ 2 = 6 / 5 ^ 2 by linarith,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

end Alt.Pythagoras

namespace Alt.LinearCombination

/-- P が α 上にあるとき，OP→ = mOA→ + nOB→ と表すと，OP→・OB→ = -2 と |OP→|² = 4 から
(m, n) = (-2, -2)，(2, 2/3)。 -/
theorem coeff_eq {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B)
    {m n : ℝ} (hmn : P - O = m • (A - O) + n • (B - O)) :
    m = -2 ∧ n = -2 ∨ m = 2 ∧ n = 2 / 3 := by
  obtain ⟨hPP, hAA, hBB⟩ := h.inner_self
  have hPB := h.2.2.2.2.2.2.2.1
  have hAB := h.2.2.2.2.2.2.2.2
  rw [hmn, inner_add_left, real_inner_smul_left, real_inner_smul_left, hAB, hBB] at hPB
  rw [real_inner_self_eq_norm_sq] at hAA hBB
  rw [hmn, NyushiMath.inner_smul_add_smul_smul_add_smul, hAA, hBB, hAB] at hPP
  obtain rfl : n = (2 * m - 2) / 3 := by linarith
  have : (m + 2) * (m - 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with hm | hm
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- |OP→ - mOA→ - nOB→|² = 0 ならば，P は平面 α 上にある。 -/
theorem mem_of_inner_self_eq_zero {α : AffineSubspace ℝ Space} {P O A B : Space}
    (h : Setting α P O A B) {m n : ℝ}
    (h0 : inner ℝ (P - O - (m • (A - O) + n • (B - O))) (P - O - (m • (A - O) + n • (B - O))) =
      (0 : ℝ)) : P ∈ α := by
  obtain ⟨_, hO, hA, hB, _⟩ := h
  rw [inner_self_eq_zero, sub_eq_zero] at h0
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hO, vsub_eq_sub, h0]
  exact add_mem (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hA hO))
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hB hO))

/-- (5) の本体。必要性は OP→ = mOA→ + nOB→ と表して (m, n) を求める。十分性は，OP→・OA→ の値が
0，8/3 のとき，それぞれ |OP→ + 2OA→ + 2OB→|² = 0，|OP→ - 2OA→ - (2/3)OB→|² = 0 となることによる。 -/
theorem mem_iff {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3 := by
  obtain ⟨hPP, hAA, hBB⟩ := h.inner_self
  have hPB := h.2.2.2.2.2.2.2.1
  have hAB := h.2.2.2.2.2.2.2.2
  -- |OP→ - mOA→ - nOB→|² を展開する
  have hsq (m n : ℝ) : inner ℝ (P - O - (m • (A - O) + n • (B - O)))
      (P - O - (m • (A - O) + n • (B - O))) =
      4 - 2 * (m * inner ℝ (P - O) (A - O) - 2 * n) + (2 * m ^ 2 - 4 * m * n + 3 * n ^ 2) := by
    rw [real_inner_self_eq_norm_sq] at hAA hBB
    rw [real_inner_sub_sub_self, hPP, NyushiMath.inner_smul_add_smul_smul_add_smul, hAA, hBB, hAB,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hPB]
    ring
  constructor
  · intro hP
    have hO := h.2.1
    obtain ⟨m, n, hmn⟩ := exists_eq_add_of_mem_direction h.1
      (AffineSubspace.vsub_mem_direction h.2.2.1 hO)
      (AffineSubspace.vsub_mem_direction h.2.2.2.1 hO)
      (linearIndependent_of_inner hAA hBB hAB) (AffineSubspace.vsub_mem_direction hP hO)
    simp only [vsub_eq_sub] at hmn
    rw [hmn, inner_add_left, real_inner_smul_left, real_inner_smul_left, hAA,
      real_inner_comm (A - O) (B - O), hAB]
    rcases coeff_eq h hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; norm_num
    · right; norm_num
  · rintro (hc | hc)
    · exact mem_of_inner_self_eq_zero h (m := -2) (n := -2) (by rw [hsq, hc]; norm_num)
    · exact mem_of_inner_self_eq_zero h (m := 2) (n := 2 / 3) (by rw [hsq, hc]; norm_num)

/-- (5) 別解（OP→ = mOA→ + nOB→ と表す）：P が α 上にあるときの (m, n) は (-2, -2)，(2, 2/3) で，
OP→・OA→ = 2m - 2n の値は 0，8/3。 -/
theorem part5 :
    innerValues = {0, 8 / 3} ∧
      ∀ α P O A B, Setting α P O A B →
        (P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3) := by
  exact ⟨innerValues_eq fun _ _ _ _ _ ↦ mem_iff, fun _ _ _ _ _ ↦ mem_iff⟩

end Alt.LinearCombination

namespace Alt.Gram

/-- OP→・OA→ = c とおくと，OP→，OA→，OB→ のグラム行列式は c(8 - 3c)。 -/
theorem det_gram {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    (Matrix.gram ℝ ![P - O, A - O, B - O]).det =
      inner ℝ (P - O) (A - O) * (8 - 3 * inner ℝ (P - O) (A - O)) := by
  obtain ⟨hPP, hAA, hBB⟩ := h.inner_self
  have hPB := h.2.2.2.2.2.2.2.1
  have hAB := h.2.2.2.2.2.2.2.2
  rw [Matrix.det_fin_three]
  simp only [Matrix.gram_apply, Matrix.cons_val]
  rw [real_inner_comm (P - O) (A - O), real_inner_comm (P - O) (B - O),
    real_inner_comm (A - O) (B - O), hPP, hAA, hBB, hPB, hAB]
  ring

/-- P が α 上にあるのは，OP→，OA→，OB→ が1次従属のとき。 -/
theorem mem_iff_not_linearIndependent {α : AffineSubspace ℝ Space} {P O A B : Space}
    (h : Setting α P O A B) : P ∈ α ↔ ¬ LinearIndependent ℝ ![P - O, A - O, B - O] := by
  obtain ⟨_, hAA, hBB⟩ := h.inner_self
  have hli := linearIndependent_of_inner hAA hBB h.2.2.2.2.2.2.2.2
  obtain ⟨hα, hO, hA, hB, _⟩ := h
  have hA' := AffineSubspace.vsub_mem_direction hA hO
  have hB' := AffineSubspace.vsub_mem_direction hB hO
  rw [Matrix.vecCons, linearIndependent_finCons, not_and_not_right, Matrix.range_cons_cons_empty,
    ← AffineSubspace.vsub_right_mem_direction_iff_mem hO]
  constructor
  · intro hP _
    obtain ⟨k, l, hkl⟩ := exists_eq_add_of_mem_direction hα hA' hB' hli hP
    exact Submodule.mem_span_pair.2 ⟨k, l, hkl.symm⟩
  · intro hP
    exact Submodule.span_le.2 (Set.insert_subset hA' (Set.singleton_subset_iff.2 hB')) (hP hli)

/-- (5) の本体：P が α 上にある ⟺ OP→，OA→，OB→ が1次従属 ⟺ グラム行列式 c(8 - 3c) が 0。 -/
theorem mem_iff {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3 := by
  rw [mem_iff_not_linearIndependent h, ← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ),
    not_not, det_gram h, mul_eq_zero]
  refine or_congr_right ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> linarith

/-- (5) 別解（グラム行列式）：OP→・OA→ = c とおくと，P が α 上にあるのは，OP→，OA→，OB→ の
グラム行列式 c(8 - 3c) が 0，つまり c = 0，8/3 のとき。 -/
theorem part5 :
    innerValues = {0, 8 / 3} ∧
      ∀ α P O A B, Setting α P O A B →
        (P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3) := by
  exact ⟨innerValues_eq fun _ _ _ _ _ ↦ mem_iff, fun _ _ _ _ _ ↦ mem_iff⟩

end Alt.Gram

end NyushiMath.Keio.Y2026.SciEng.Problem02
