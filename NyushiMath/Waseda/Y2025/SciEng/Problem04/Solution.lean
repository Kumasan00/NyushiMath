module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Vector

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem04

open MeasureTheory Metric

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 中心 A，半径 a の球面と中心 B，半径 b の球面が外接する：共有点がただ1つで，互いに他方の外側に
ある（2つの球面の内部が共有点をもたない）。 -/
def ExternallyTangent (A : Space) (a : ℝ) (B : Space) (b : ℝ) : Prop :=
  (sphere A a ∩ sphere B b).encard = 1 ∧ Disjoint (ball A a) (ball B b)

/-- 原点 O を中心とする半径 r の球面 S と，P₁，P₂，P₃ を中心とする半径 1，2，3 の球面 S₁，S₂，S₃ の
うち，どの2つも互いに外接する。 -/
def PairwiseTangent (r : ℝ) (P₁ P₂ P₃ : Space) : Prop :=
  ExternallyTangent 0 r P₁ 1 ∧ ExternallyTangent 0 r P₂ 2 ∧ ExternallyTangent 0 r P₃ 3 ∧
    ExternallyTangent P₁ 1 P₂ 2 ∧ ExternallyTangent P₂ 2 P₃ 3 ∧ ExternallyTangent P₃ 3 P₁ 1

/-- T₁，T₂，T₃ は，球面 S が球面 S₁，S₂，S₃ と接する点（S と S₁，S₂，S₃ それぞれとのただ1つの
共有点）。 -/
def IsContact (r : ℝ) (P₁ P₂ P₃ T₁ T₂ T₃ : Space) : Prop :=
  sphere 0 r ∩ sphere P₁ 1 = {T₁} ∧ sphere 0 r ∩ sphere P₂ 2 = {T₂} ∧
    sphere 0 r ∩ sphere P₃ 3 = {T₃}

/-- 点 Q は OQ→ = (1/4)(OP₁→ + OP₂→ + OP₃→) により定まる（O は原点）。 -/
def IsQ (P₁ P₂ P₃ Q : Space) : Prop := Q = (1 / 4 : ℝ) • (P₁ + P₂ + P₃)

/-- 問題の設定：半径 r は正で，4つの球面 S，S₁，S₂，S₃ はどの2つも互いに外接し，O，P₁，P₂，P₃ は
同一平面上になく，S が S₁，S₂，S₃ と接する3点 T₁，T₂，T₃ と点 Q は同一平面上にある。 -/
def Setting (r : ℝ) (P₁ P₂ P₃ T₁ T₂ T₃ Q : Space) : Prop :=
  0 < r ∧ PairwiseTangent r P₁ P₂ P₃ ∧ ¬ Coplanar ℝ ({0, P₁, P₂, P₃} : Set Space) ∧
    IsContact r P₁ P₂ P₃ T₁ T₂ T₃ ∧ IsQ P₁ P₂ P₃ Q ∧ Coplanar ℝ ({T₁, T₂, T₃, Q} : Set Space)

/-- 四面体 OP₁P₂P₃（4点 O，P₁，P₂，P₃ の凸包）の体積。 -/
noncomputable def tetraVolume (P₁ P₂ P₃ : Space) : ℝ :=
  (volume (convexHull ℝ ({0, P₁, P₂, P₃} : Set Space))).toReal

open RealInnerProductSpace

/-- 中心間の距離が半径の和 a + b に等しい2つの球面の共有点は，中心を結ぶ線分を a : b に内分する点
だけである。 -/
theorem sphere_inter_sphere_eq_singleton {A B : Space} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : dist A B = a + b) :
    sphere A a ∩ sphere B b = {AffineMap.lineMap A B (a / (a + b))} := by
  have hab : a + b ≠ 0 := by positivity
  ext X
  simp only [Set.mem_inter_iff, mem_sphere, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · rw [dist_comm, h₁, h]
      field_simp
    · rw [h₂, h]
      field_simp
      ring
  · rintro rfl
    rw [dist_lineMap_left, dist_lineMap_right, h, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)]
    constructor
    · field_simp
    · field_simp
      ring

/-- 半径 a，b の2つの球面が外接するのは，中心間の距離が a + b のとき。 -/
theorem externallyTangent_iff {A B : Space} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ExternallyTangent A a B b ↔ dist A B = a + b := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨X, hX⟩ := Set.encard_eq_one.1 h₁
    have hXm : X ∈ sphere A a ∩ sphere B b := hX ▸ rfl
    refine le_antisymm ?_ ((disjoint_ball_ball_iff ha hb).1 h₂)
    calc dist A B ≤ dist A X + dist X B := dist_triangle _ _ _
      _ = a + b := by rw [dist_comm A X, mem_sphere.1 hXm.1, mem_sphere.1 hXm.2]
  · intro h
    exact ⟨by rw [sphere_inter_sphere_eq_singleton ha hb h, Set.encard_singleton],
      ball_disjoint_ball h.ge⟩

/-- 球面 S と，中心 P，半径 a の球面が外接するとき，接点 T は OT→ = r/(r + a) OP→ をみたす。 -/
theorem inter_eq_singleton_smul {r a : ℝ} {P : Space} (hr : 0 < r) (ha : 0 < a)
    (h : dist 0 P = r + a) : sphere 0 r ∩ sphere P a = {(r / (r + a)) • P} := by
  rw [sphere_inter_sphere_eq_singleton hr ha h, AffineMap.lineMap_apply]
  simp

/-- 問題の設定を満たすものが存在する：r = 6，P₁(1, 2, 2√11)，P₂(4, 2, 2√11)，P₃(1, 6, 2√11)，
T₁ = (6/7)P₁，T₂ = (3/4)P₂，T₃ = (2/3)P₃，Q(3/2, 5/2, 3√11/2)。 -/
theorem exists_setting : ∃ r P₁ P₂ P₃ T₁ T₂ T₃ Q, Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q := by
  have h11 : √11 ^ 2 = (11 : ℝ) := Real.sq_sqrt (by norm_num)
  have h11p : (0 : ℝ) < √11 := by positivity
  -- 座標で与えた2点の距離が d であることは，成分の差の2乗の和が d² であることから分かる。
  have hd {x y z x' y' z' d : ℝ} (hd0 : 0 ≤ d)
      (h : (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2 = d ^ 2) :
      dist (!₂[x, y, z] : Space) !₂[x', y', z'] = d := by
    rw [NyushiMath.vec_dist_fin_three, h, Real.sqrt_sq hd0]
  have h0 : (0 : Space) = !₂[0, 0, 0] := NyushiMath.eq_vec_iff_fin_three.2 ⟨rfl, rfl, rfl⟩
  have d₁ : dist (0 : Space) !₂[1, 2, 2 * √11] = 6 + 1 := by
    rw [h0]; exact hd (by norm_num) (by linear_combination 4 * h11)
  have d₂ : dist (0 : Space) !₂[4, 2, 2 * √11] = 6 + 2 := by
    rw [h0]; exact hd (by norm_num) (by linear_combination 4 * h11)
  have d₃ : dist (0 : Space) !₂[1, 6, 2 * √11] = 6 + 3 := by
    rw [h0]; exact hd (by norm_num) (by linear_combination 4 * h11)
  refine ⟨6, !₂[1, 2, 2 * √11], !₂[4, 2, 2 * √11], !₂[1, 6, 2 * √11], _, _, _, _, by norm_num,
    ⟨(externallyTangent_iff (by norm_num) (by norm_num)).2 d₁,
      (externallyTangent_iff (by norm_num) (by norm_num)).2 d₂,
      (externallyTangent_iff (by norm_num) (by norm_num)).2 d₃,
      (externallyTangent_iff (by norm_num) (by norm_num)).2 (hd (by norm_num) (by ring)),
      (externallyTangent_iff (by norm_num) (by norm_num)).2 (hd (by norm_num) (by ring)),
      (externallyTangent_iff (by norm_num) (by norm_num)).2 (hd (by norm_num) (by ring))⟩,
    ?_, ⟨inter_eq_singleton_smul (by norm_num) (by norm_num) d₁,
      inter_eq_singleton_smul (by norm_num) (by norm_num) d₂,
      inter_eq_singleton_smul (by norm_num) (by norm_num) d₃⟩, rfl, ?_⟩
  · -- x OP₁→ + y OP₂→ + z OP₃→ = 0 の成分を比べると x = y = z = 0。
    rw [NyushiMath.not_coplanar_iff]
    intro x y z h
    have e₀ := congrArg (· 0) h
    have e₁ := congrArg (· 1) h
    have e₂ := congrArg (· 2) h
    simp only [vsub_eq_sub, sub_zero, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, mul_one, PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val] at e₀ e₁ e₂
    have e₂' : x + y + z = 0 :=
      (mul_eq_zero.1 (show 2 * √11 * (x + y + z) = 0 by linear_combination e₂)).resolve_left
        (by positivity)
    exact ⟨by linarith, by linarith, by linarith⟩
  · -- T₁Q→ = (1/3) T₁T₂→ + (3/8) T₁T₃→。
    refine NyushiMath.coplanar_of_vsub_eq (s := 1 / 3) (t := 3 / 8) ?_
    simp only [vsub_eq_sub]
    module

/-- 設定から，OP₁ = r + 1，OP₂ = r + 2，OP₃ = r + 3，P₁P₂ = 3，P₂P₃ = 5，P₃P₁ = 4。 -/
theorem dist_of_setting {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space}
    (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    dist 0 P₁ = r + 1 ∧ dist 0 P₂ = r + 2 ∧ dist 0 P₃ = r + 3 ∧
      dist P₁ P₂ = 3 ∧ dist P₂ P₃ = 5 ∧ dist P₃ P₁ = 4 := by
  obtain ⟨hr, ⟨h₁, h₂, h₃, h₁₂, h₂₃, h₃₁⟩, -⟩ := h
  rw [externallyTangent_iff (by linarith) (by norm_num)] at h₁ h₂ h₃ h₁₂ h₂₃ h₃₁
  exact ⟨h₁, h₂, h₃, by linarith, by linarith, by linarith⟩

/-- 設定から，OT₁→ = r/(r + 1) OP₁→，OT₂→ = r/(r + 2) OP₂→，OT₃→ = r/(r + 3) OP₃→。 -/
theorem contact_eq {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    T₁ = (r / (r + 1)) • P₁ ∧ T₂ = (r / (r + 2)) • P₂ ∧ T₃ = (r / (r + 3)) • P₃ := by
  obtain ⟨d₁, d₂, d₃, -⟩ := dist_of_setting h
  obtain ⟨hr, -, -, ⟨t₁, t₂, t₃⟩, -⟩ := h
  rw [inter_eq_singleton_smul hr (by norm_num) ‹_›, Set.singleton_eq_singleton_iff] at t₁ t₂ t₃
  exact ⟨t₁.symm, t₂.symm, t₃.symm⟩

/-- OQ→ = (r + 1)/(4r) OT₁→ + (r + 2)/(4r) OT₂→ + (r + 3)/(4r) OT₃→。 -/
theorem Q_eq {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    Q = ((r + 1) / (4 * r)) • T₁ + ((r + 2) / (4 * r)) • T₂ + ((r + 3) / (4 * r)) • T₃ := by
  obtain ⟨t₁, t₂, t₃⟩ := contact_eq h
  obtain ⟨hr, -, -, -, hQ, -⟩ := h
  have hc {a : ℝ} (ha : 0 < a) : (r + a) / (4 * r) * (r / (r + a)) = 1 / 4 := by
    have : r + a ≠ 0 := by positivity
    field_simp
  rw [hQ, t₁, t₂, t₃, smul_smul, smul_smul, smul_smul, hc one_pos, hc two_pos, hc three_pos]
  module

/-- O，P₁，P₂，P₃ が同一平面上にないので，O，T₁，T₂，T₃ も同一平面上にない
（OT₁→，OT₂→，OT₃→ は1次独立）。 -/
theorem not_coplanar_contact {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space}
    (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) : ¬ Coplanar ℝ ({0, T₁, T₂, T₃} : Set Space) := by
  obtain ⟨t₁, t₂, t₃⟩ := contact_eq h
  obtain ⟨hr, -, hP, -⟩ := h
  rw [NyushiMath.not_coplanar_iff] at hP ⊢
  intro x y z hxyz
  obtain ⟨hx, hy, hz⟩ := hP (x * (r / (r + 1))) (y * (r / (r + 2))) (z * (r / (r + 3))) (by
    simp only [vsub_eq_sub, sub_zero] at hxyz ⊢
    rw [← hxyz, t₁, t₂, t₃]
    module)
  exact ⟨(mul_eq_zero.1 hx).resolve_right (by positivity),
    (mul_eq_zero.1 hy).resolve_right (by positivity),
    (mul_eq_zero.1 hz).resolve_right (by positivity)⟩

/-- O，A，B，C が同一平面上になく，A，B，C，X が同一平面上にあるとき，
OX→ = x OA→ + y OB→ + z OC→ の係数の和は 1。 -/
theorem coeff_sum_eq_one {A B C X : Space} (hO : ¬ Coplanar ℝ ({0, A, B, C} : Set Space))
    (hX : Coplanar ℝ ({A, B, C, X} : Set Space)) {x y z : ℝ}
    (h : X = x • A + y • B + z • C) : x + y + z = 1 := by
  -- AB→，AC→ は1次独立なので，AX→ = s AB→ + t AC→ と書ける。
  have hi : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨-, hs, ht⟩ := NyushiMath.eq_zero_of_not_coplanar hO (x := -s - t) (y := s) (z := t) (by
      simp only [vsub_eq_sub, sub_zero] at hst ⊢
      rw [← hst]
      module)
    exact ⟨hs, ht⟩
  obtain ⟨s, t, hst⟩ := NyushiMath.exists_eq_add_of_coplanar hX hi
  -- OX→ = (1 - s - t) OA→ + s OB→ + t OC→ と係数を比べる。
  obtain ⟨hx, hy, hz⟩ := NyushiMath.coeff_eq_of_not_coplanar hO (x := x) (y := y) (z := z)
    (x' := 1 - s - t) (y' := s) (z' := t) (by
      simp only [vsub_eq_sub, sub_zero] at hst ⊢
      rw [← h]
      linear_combination (norm := module) hst)
  linarith

/-- (1) r = 6 である。 -/
theorem part1 {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    r = 6 := by
  have hsum := coeff_sum_eq_one (not_coplanar_contact h) h.2.2.2.2.2 (Q_eq h)
  have hr : r ≠ 0 := h.1.ne'
  field_simp at hsum
  linarith

/-- 余弦定理：|OP₁→|² = 49，|OP₂→|² = 64，|OP₃→|² = 81，OP₁→・OP₂→ = 52，OP₂→・OP₃→ = 60，
OP₁→・OP₃→ = 57。 -/
theorem inner_of_setting {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space}
    (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    ⟪P₁, P₁⟫ = 49 ∧ ⟪P₂, P₂⟫ = 64 ∧ ⟪P₃, P₃⟫ = 81 ∧
      ⟪P₁, P₂⟫ = 52 ∧ ⟪P₂, P₃⟫ = 60 ∧ ⟪P₁, P₃⟫ = 57 := by
  obtain ⟨d₁, d₂, d₃, d₁₂, d₂₃, d₃₁⟩ := dist_of_setting h
  rw [part1 h, dist_zero_left] at d₁ d₂ d₃
  rw [dist_eq_norm] at d₁₂ d₂₃ d₃₁
  have e₁₂ := norm_sub_sq_real P₁ P₂
  have e₂₃ := norm_sub_sq_real P₂ P₃
  have e₃₁ := norm_sub_sq_real P₃ P₁
  rw [d₁₂, d₁, d₂] at e₁₂
  rw [d₂₃, d₂, d₃] at e₂₃
  rw [d₃₁, d₃, d₁, real_inner_comm] at e₃₁
  simp only [real_inner_self_eq_norm_sq, d₁, d₂, d₃]
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith, by linarith⟩

/-- O から平面 P₁P₂P₃ に下ろした垂線の足 H は OH→ = (11/6) OP₁→ - (1/3) OP₂→ - (1/2) OP₃→ で，
OH = 2√11。よって O と平面 P₁P₂P₃ の距離は 2√11。 -/
theorem infDist_plane {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space}
    (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    infDist 0 (affineSpan ℝ {P₁, P₂, P₃} : Set Space) = 2 * √11 := by
  obtain ⟨i₁, i₂, i₃, i₁₂, i₂₃, i₁₃⟩ := inner_of_setting h
  have i₂₁ : ⟪P₂, P₁⟫ = 52 := by rw [real_inner_comm, i₁₂]
  have i₃₂ : ⟪P₃, P₂⟫ = 60 := by rw [real_inner_comm, i₂₃]
  have i₃₁ : ⟪P₃, P₁⟫ = 57 := by rw [real_inner_comm, i₁₃]
  set H : Space := (11 / 6 : ℝ) • P₁ + (-1 / 3 : ℝ) • P₂ + (-1 / 2 : ℝ) • P₃ with hH
  -- 係数の和が 1 なので，H は平面 P₁P₂P₃ 上にある。
  have hmem : H ∈ affineSpan ℝ {P₁, P₂, P₃} :=
    NyushiMath.mem_affineSpan_of_vsub_eq (O := 0) (a := 11 / 6) (b := -1 / 3) (c := -1 / 2)
      (by norm_num) (by simp [hH])
  -- OH→・OP₁→ = OH→・OP₂→ = OH→・OP₃→ = 44。
  have j₁ : ⟪H, P₁⟫ = 44 := by
    simp only [hH, inner_add_left, real_inner_smul_left, i₁, i₂₁, i₃₁]; norm_num
  have j₂ : ⟪H, P₂⟫ = 44 := by
    simp only [hH, inner_add_left, real_inner_smul_left, i₁₂, i₂, i₃₂]; norm_num
  have j₃ : ⟪H, P₃⟫ = 44 := by
    simp only [hH, inner_add_left, real_inner_smul_left, i₁₃, i₂₃, i₃]; norm_num
  -- |OH→|² = 44。
  have hHH : ⟪H, H⟫ = 44 := by
    nth_rw 2 [hH]
    simp only [inner_add_right, real_inner_smul_right, j₁, j₂, j₃]; norm_num
  rw [NyushiMath.infDist_eq_dist_of_inner_eq_zero hmem, dist_zero_left, norm_eq_sqrt_real_inner,
    hHH, show (44 : ℝ) = 2 ^ 2 * 11 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  -- 平面上の点 X = l P₁ + m P₂ + n P₃（l + m + n = 1）について OH→・HX→ = 0。
  intro X hX
  obtain ⟨l, m, n, hlmn, hX⟩ :=
    (NyushiMath.mem_affineSpan_iff_exists_add_eq_one (O := (0 : Space))).1 hX
  simp only [vsub_eq_sub, sub_zero] at hX
  rw [hX, zero_sub, inner_neg_left, inner_sub_right, hHH]
  simp only [inner_add_right, real_inner_smul_right, j₁, j₂, j₃]
  linear_combination -44 * hlmn

/-- (2) 四面体 OP₁P₂P₃ の体積は 4√11 である。 -/
theorem part2 {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    tetraVolume P₁ P₂ P₃ = 4 * √11 := by
  obtain ⟨i₁, i₂, i₃, i₁₂, i₂₃, i₁₃⟩ := inner_of_setting h
  obtain ⟨-, -, -, d₁₂, -, d₃₁⟩ := dist_of_setting h
  -- P₁P₂→・P₁P₃→ = 0 なので，△P₁P₂P₃ は ∠P₁ が直角で，面積は (1/2)・3・4 = 6。
  have hperp : ⟪P₂ - P₁, P₃ - P₁⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm P₁ P₂, i₁, i₁₂, i₂₃, i₁₃]
    norm_num
  rw [tetraVolume, show ({0, P₁, P₂, P₃} : Set Space) = {P₁, P₂, P₃, 0} by ext; simp; tauto,
    NyushiMath.volume_tetrahedron_base_height, infDist_plane h, vsub_eq_sub, vsub_eq_sub, hperp,
    ← dist_eq_norm, ← dist_eq_norm, dist_comm P₂, d₁₂, d₃₁,
    show (3 : ℝ) ^ 2 * 4 ^ 2 - 0 ^ 2 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

namespace Alt.Coordinate

/-- ∠P₁ が直角で P₁P₂ = 3，P₁P₃ = 4 なので，P₁，P₂，P₃ がそれぞれ (0, 0, 0)，(3, 0, 0)，(0, 4, 0)
となるように座標軸をとれる（長さを変えない座標変換 f がある）。 -/
theorem exists_frame {A B C : Space} (hAB : ‖B - A‖ = 3) (hAC : ‖C - A‖ = 4)
    (hperp : ⟪B - A, C - A⟫ = 0) :
    ∃ f : Space ≃ᵃⁱ[ℝ] Space, f A = !₂[0, 0, 0] ∧ f B = !₂[3, 0, 0] ∧ f C = !₂[0, 4, 0] := by
  -- x 軸，y 軸の向きの単位ベクトルを AB→/3，AC→/4 とし，正規直交基底に延長する。
  have hon : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict
      ![(1 / 3 : ℝ) • (B - A), (1 / 4 : ℝ) • (C - A), 0]) := by
    constructor
    · rintro ⟨i, rfl | rfl⟩ <;> simp [norm_smul, hAB, hAC]
    · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij <;>
        simp_all [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hB : B - A = (3 : ℝ) • b 0 := by
    rw [hb 0 (by simp)]
    simp [smul_smul]
  have hC : C - A = (4 : ℝ) • b 1 := by
    rw [hb 1 (by simp)]
    simp [smul_smul]
  refine ⟨(AffineIsometryEquiv.vaddConst ℝ A).symm.trans b.repr.toAffineIsometryEquiv, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [hB]
  · ext i
    fin_cases i <;> simp [hC]

/-- (2) 別解（空間座標）：四面体 OP₁P₂P₃ の体積は 4√11 である。P₁(0, 0, 0)，P₂(3, 0, 0)，
P₃(0, 4, 0) となる座標軸をとり，OP₁ = 7，OP₂ = 8，OP₃ = 9 から O の座標を求める。 -/
theorem part2 {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    tetraVolume P₁ P₂ P₃ = 4 * √11 := by
  obtain ⟨d₁, d₂, d₃, d₁₂, d₂₃, d₃₁⟩ := dist_of_setting h
  rw [part1 h] at d₁ d₂ d₃
  rw [dist_eq_norm'] at d₁₂
  rw [dist_eq_norm] at d₃₁
  -- 3² + 4² = 5² より ∠P₁ は直角。
  have hperp : ⟪P₂ - P₁, P₃ - P₁⟫ = 0 := by
    have e := norm_sub_sq_real (P₂ - P₁) (P₃ - P₁)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, d₂₃, d₁₂, d₃₁] at e
    linarith
  obtain ⟨f, f₁, f₂, f₃⟩ := exists_frame d₁₂ d₃₁ hperp
  -- 座標変換で体積は変わらない。
  have hvol : tetraVolume P₁ P₂ P₃ =
      (volume (convexHull ℝ ({f P₁, f P₂, f P₃, f 0} : Set Space))).toReal := by
    have himg : convexHull ℝ ({f P₁, f P₂, f P₃, f 0} : Set Space) =
        f '' convexHull ℝ {0, P₁, P₂, P₃} := by
      have := AffineMap.image_convexHull f.toAffineEquiv.toAffineMap ({0, P₁, P₂, P₃} : Set Space)
      rw [show ({f P₁, f P₂, f P₃, f 0} : Set Space) = f '' {0, P₁, P₂, P₃} by
        simp only [Set.image_insert_eq, Set.image_singleton]; ext; simp; tauto]
      exact this.symm
    rw [himg, tetraVolume, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      f.isometry.euclideanHausdorffMeasure_image]
  -- O(x, y, z) とすると x² + y² + z² = 49，(x - 3)² + y² + z² = 64，x² + (y - 4)² + z² = 81。
  have e₁ := NyushiMath.dist_sq_eq_fin_three (f 0) (f P₁)
  have e₂ := NyushiMath.dist_sq_eq_fin_three (f 0) (f P₂)
  have e₃ := NyushiMath.dist_sq_eq_fin_three (f 0) (f P₃)
  rw [f.dist_map] at e₁ e₂ e₃
  rw [d₁, f₁] at e₁
  rw [d₂, f₂] at e₂
  rw [d₃, f₃] at e₃
  simp only [Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one, Matrix.cons_val] at e₁ e₂ e₃
  -- 差をとって x = -1，y = -2。よって z² = 44。
  have hx : f 0 0 = -1 := by linarith
  have hy : f 0 1 = -2 := by linarith
  have hz : f 0 2 ^ 2 = 2 ^ 2 * 11 := by rw [hx, hy] at e₁; linarith
  have hz' : |f 0 2| = 2 * √11 := by
    rw [← Real.sqrt_sq_eq_abs, hz, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hvol, NyushiMath.volume_tetrahedron, f₁, f₂, f₃, Matrix.det_fin_three]
  simp [abs_mul, hz']
  ring

end Alt.Coordinate

namespace Alt.Gram

/-- (2) 別解（グラム行列式）：四面体 OP₁P₂P₃ の体積は 4√11 である。体積 V は
V = (1/6)|det(OP₁→, OP₂→, OP₃→)| で，行列式の2乗は内積 OPᵢ→・OPⱼ→ を並べた行列の行列式に等しい。 -/
theorem part2 {r : ℝ} {P₁ P₂ P₃ T₁ T₂ T₃ Q : Space} (h : Setting r P₁ P₂ P₃ T₁ T₂ T₃ Q) :
    tetraVolume P₁ P₂ P₃ = 4 * √11 := by
  obtain ⟨i₁, i₂, i₃, i₁₂, i₂₃, i₁₃⟩ := inner_of_setting h
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![P₁ 0, P₁ 1, P₁ 2; P₂ 0, P₂ 1, P₂ 2; P₃ 0, P₃ 1, P₃ 2] with hM
  -- M Mᵀ は内積を並べた行列。
  have hG : M * M.transpose = !![49, 52, 57; 52, 64, 60; 57, 60, 81] := by
    rw [NyushiMath.inner_eq_fin_three] at i₁ i₂ i₃ i₁₂ i₂₃ i₁₃
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hM, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hdet : M.det ^ 2 = 24 ^ 2 * 11 := by
    have := congrArg Matrix.det hG
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_three !![49, 52, 57; _, _, _; _, _, _]]
      at this
    rw [sq, this]
    simp
    norm_num
  rw [tetraVolume, NyushiMath.volume_tetrahedron_origin, ← hM, ← Real.sqrt_sq_eq_abs, hdet,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

end Alt.Gram

end NyushiMath.Waseda.Y2025.SciEng.Problem04
