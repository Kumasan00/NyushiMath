module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Vector

/-!
# 一橋大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点を中心とする半径 3 の円 C₁。 -/
noncomputable def C₁ : Set Plane := Metric.sphere 0 3

/-- 点 P を中心とする半径 1 の円 C₂。 -/
noncomputable def C₂ (P : Plane) : Set Plane := Metric.sphere P 1

/-- P は直線 x = 2 上の点。 -/
def OnLine (P : Plane) : Prop := P 0 = 2

/-- C₁ と C₂ が共有点を 2 つ持つ。 -/
def TwoCommon (P : Plane) : Prop := (C₁ ∩ C₂ P).ncard = 2

/-- P = (2, t) のとき，C₁ と C₂ の共有点は，円 x² + y² = 9 と直線 4x + 2ty = 12 + t² の
共有点（2 円の方程式の差をとる）。 -/
theorem mem_inter_iff {P X : Plane} (hP : OnLine P) :
    X ∈ C₁ ∩ C₂ P ↔ X 0 ^ 2 + X 1 ^ 2 = 9 ∧ 4 * X 0 + 2 * P 1 * X 1 = 12 + P 1 ^ 2 := by
  unfold OnLine at hP
  rw [C₁, C₂, NyushiMath.sphere_inter_sphere_eq_inter_radicalAxis_fin_two zero_le_one,
    Set.mem_inter_iff, NyushiMath.mem_sphere_zero_iff_fin_two (by norm_num), Set.mem_ofPred_eq,
    hP]
  simp only [PiLp.zero_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linear_combination h₁, by linear_combination h₂⟩

/-- P が直線 x = 2 上にあるとき，C₁ と C₂ が共有点を 2 つ持つことは，相異なる共有点 A, B が
あることと同値（中心の異なる 2 円の共有点は高々 2 つ）。 -/
theorem twoCommon_iff {P : Plane} (hP : OnLine P) :
    TwoCommon P ↔ ∃ A B, A ≠ B ∧ A ∈ C₁ ∩ C₂ P ∧ B ∈ C₁ ∩ C₂ P := by
  constructor
  · intro h
    obtain ⟨A, B, hAB, hs⟩ := Set.ncard_eq_two.1 h
    exact ⟨A, B, hAB, hs ▸ Set.mem_insert _ _, hs ▸ Set.mem_insert_of_mem _ rfl⟩
  · rintro ⟨A, B, hAB, hA, hB⟩
    refine Set.ncard_eq_two.2 ⟨A, B, hAB, ?_⟩
    ext X
    constructor
    · intro hX
      have h0P : (0 : Plane) ≠ P := by
        intro h
        unfold OnLine at hP
        rw [← h] at hP
        simp at hP
      rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
        h0P hAB hA.1 hB.1 hX.1 hA.2 hB.2 hX.2 with h | h <;> simp [h]
    · rintro (rfl | rfl) <;> assumption

/-- 相異なる共有点 A, B があれば，P の y 座標 t は 0 < t² < 12 を満たす（AB の中点は C₁ の
内部にあって直線 4x + 2ty = 12 + t² 上にあるので，原点と直線の距離は 3 未満）。 -/
theorem sq_bounds {P A B : Plane} (hP : OnLine P) (hAB : A ≠ B)
    (hA : A ∈ C₁ ∩ C₂ P) (hB : B ∈ C₁ ∩ C₂ P) : 0 < P 1 ^ 2 ∧ P 1 ^ 2 < 12 := by
  rw [mem_inter_iff hP] at hA hB
  obtain ⟨hA₁, hA₂⟩ := hA
  obtain ⟨hB₁, hB₂⟩ := hB
  have hne : 0 < (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
    by_contra h
    apply hAB
    have h0 : (A 0 - B 0) ^ 2 = 0 := by nlinarith [sq_nonneg (A 0 - B 0), sq_nonneg (A 1 - B 1)]
    have h1 : (A 1 - B 1) ^ 2 = 0 := by nlinarith [sq_nonneg (A 0 - B 0), sq_nonneg (A 1 - B 1)]
    rw [sq_eq_zero_iff, sub_eq_zero] at h0 h1
    ext i
    fin_cases i <;> simpa
  have hM : ((A 0 + B 0) / 2) ^ 2 + ((A 1 + B 1) / 2) ^ 2 < 9 := by linarith
  have hl : 4 * ((A 0 + B 0) / 2) + 2 * P 1 * ((A 1 + B 1) / 2) = 12 + P 1 ^ 2 := by
    linarith
  set t := P 1
  set m₀ := (A 0 + B 0) / 2
  set m₁ := (A 1 + B 1) / 2
  have hcs : (12 + t ^ 2) ^ 2 ≤ (16 + 4 * t ^ 2) * (m₀ ^ 2 + m₁ ^ 2) := by
    rw [← hl]
    nlinarith [sq_nonneg (4 * m₁ - 2 * t * m₀)]
  have : (12 + t ^ 2) ^ 2 < 36 * (4 + t ^ 2) := by nlinarith [sq_nonneg t]
  constructor <;> nlinarith [sq_nonneg t]

/-- 0 < t² < 12 のとき，P = (2, t) に対して C₁ と C₂ の相異なる共有点がある：r = √(12 - t²)
として ((2(12 + t²) ∓ t²r)/(2(4 + t²)), t(12 + t² ± 2r)/(2(4 + t²)))。 -/
theorem exists_two_points {t : ℝ} (h0 : 0 < t ^ 2) (h12 : t ^ 2 < 12) :
    ∃ A B, A ≠ B ∧ A ∈ C₁ ∩ C₂ !₂[2, t] ∧ B ∈ C₁ ∩ C₂ !₂[2, t] := by
  set r := √(12 - t ^ 2)
  have hr2 : r ^ 2 = 12 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hP : OnLine !₂[2, t] := by simp [OnLine]
  have hd : 0 < 4 + t ^ 2 := by positivity
  refine ⟨!₂[(2 * (12 + t ^ 2) - t ^ 2 * r) / (2 * (4 + t ^ 2)),
      t * (12 + t ^ 2 + 2 * r) / (2 * (4 + t ^ 2))],
    !₂[(2 * (12 + t ^ 2) + t ^ 2 * r) / (2 * (4 + t ^ 2)),
      t * (12 + t ^ 2 - 2 * r) / (2 * (4 + t ^ 2))], ?_, ?_, ?_⟩
  · intro h
    have := congrArg (· 0) h
    simp only [Matrix.cons_val_zero] at this
    field_simp at this
    nlinarith [mul_pos h0 hr0]
  · rw [mem_inter_iff hP]
    simp
    constructor
    · field_simp
      linear_combination (4 + t ^ 2) * t ^ 2 * hr2
    · field_simp
      ring
  · rw [mem_inter_iff hP]
    simp
    constructor
    · field_simp
      linear_combination (4 + t ^ 2) * t ^ 2 * hr2
    · field_simp
      ring

/-- P の y 座標 t が -2√3 < t < 0，0 < t < 2√3 にあることは 0 < t² < 12 と同値。 -/
theorem mem_range_iff (t : ℝ) :
    t ∈ Set.Ioo (-2 * √3) 0 ∪ Set.Ioo 0 (2 * √3) ↔ 0 < t ^ 2 ∧ t ^ 2 < 12 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have ht : t ≠ 0 := by
      rintro rfl
      simp at h1
    rcases ht.lt_or_gt with h | h
    · exact Or.inl ⟨by nlinarith, h⟩
    · exact Or.inr ⟨h, by nlinarith⟩

/-- (1) C₁ と C₂ が共有点を 2 つ持つような P の y 座標の範囲は
-2√3 < y < 0，0 < y < 2√3。 -/
theorem part1 (s : ℝ) :
    (∃ P, OnLine P ∧ TwoCommon P ∧ P 1 = s) ↔
      s ∈ Set.Ioo (-2 * √3) 0 ∪ Set.Ioo 0 (2 * √3) := by
  rw [mem_range_iff]
  constructor
  · rintro ⟨P, hP, h2, rfl⟩
    obtain ⟨A, B, hAB, hA, hB⟩ := (twoCommon_iff hP).1 h2
    exact sq_bounds hP hAB hA hB
  · rintro ⟨h0, h12⟩
    have hP : OnLine !₂[2, s] := by simp [OnLine]
    exact ⟨!₂[2, s], hP, (twoCommon_iff hP).2 (exists_two_points h0 h12), by simp⟩

/-- Q は，C₁ と C₂ の 2 つの共有点 A, B を通る直線 ℓ に関して P と対称な点（P が ℓ 上に
あるときは，鏡映で P は動かないので Q = P）。 -/
def IsQ (P Q : Plane) : Prop :=
  ∃ A B, A ≠ B ∧ A ∈ C₁ ∩ C₂ P ∧ B ∈ C₁ ∩ C₂ P ∧
    Q = EuclideanGeometry.reflection line[ℝ, A, B] P

/-- 直線 ℓ = AB への P の正射影は (12 + t²)/(2(4 + t²)) • P（ℓ は直線 OP に垂直で，
OP との交点が P からの垂線の足）。 -/
theorem orthogonalProjection_eq {P A B : Plane} (hP : OnLine P) (hAB : A ≠ B)
    (hA : A ∈ C₁ ∩ C₂ P) (hB : B ∈ C₁ ∩ C₂ P) :
    (EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P : Plane) =
      ((12 + P 1 ^ 2) / (2 * (4 + P 1 ^ 2))) • P := by
  rw [EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  rw [mem_inter_iff hP] at hA hB
  have hd : 0 < 4 + P 1 ^ 2 := by positivity
  unfold OnLine at hP
  constructor
  · have hv0 : B 0 - A 0 = -(P 1 * (B 1 - A 1)) / 2 := by linarith
    have hv1 : B 1 - A 1 ≠ 0 := by
      intro h
      apply hAB
      rw [h] at hv0
      ext i
      fin_cases i <;> simp <;> linarith
    convert smul_vsub_vadd_mem_affineSpan_pair (k := ℝ)
      (((12 + P 1 ^ 2) / (2 * (4 + P 1 ^ 2)) * P 1 - A 1) / (B 1 - A 1)) A B using 1
    ext i
    fin_cases i
    · simp [hP, hv0]
      field_simp
      linear_combination (-(4 + P 1 ^ 2)) * hA.2
    · simp
      field_simp
      ring
  · rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [NyushiMath.inner_eq_fin_two, hP]
    field_simp
    linear_combination (P 1 ^ 2 - 4) / 2 * (hA.2 - hB.2)

/-- Q（ℓ に関する P の対称点）は 2·(正射影) - P = 8/(4 + t²) • P。 -/
theorem reflection_eq {P A B : Plane} (hP : OnLine P) (hAB : A ≠ B)
    (hA : A ∈ C₁ ∩ C₂ P) (hB : B ∈ C₁ ∩ C₂ P) :
    EuclideanGeometry.reflection line[ℝ, A, B] P = (8 / (4 + P 1 ^ 2)) • P := by
  rw [EuclideanGeometry.reflection_apply', orthogonalProjection_eq hP hAB hA hB]
  have hd : 0 < 4 + P 1 ^ 2 := by positivity
  ext i
  simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp
  ring

/-- (2) P の y 座標が (1) の範囲を動くとき，Q の軌跡は円 (x - 2)² + y² = 4 の
1 < x < 4 の部分。 -/
theorem part2 :
    {Q | ∃ P, OnLine P ∧ TwoCommon P ∧ IsQ P Q} =
      {X : Plane | (X 0 - 2) ^ 2 + X 1 ^ 2 = 4 ∧ 1 < X 0 ∧ X 0 < 4} := by
  ext Q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, -, A, B, hAB, hA, hB, rfl⟩
    obtain ⟨h0, h12⟩ := sq_bounds hP hAB hA hB
    rw [reflection_eq hP hAB hA hB]
    have hd : 0 < 4 + P 1 ^ 2 := by positivity
    unfold OnLine at hP
    simp only [PiLp.smul_apply, smul_eq_mul, hP]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
      ring
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hd]
      linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
      linarith
  · rintro ⟨hc, h1, h4⟩
    have hx : 0 < Q 0 := by linarith
    set t := 2 * Q 1 / Q 0
    have h4t : 4 + t ^ 2 = 16 / Q 0 := by
      simp only [t]
      field_simp
      linear_combination 4 * hc
    have h0 : 0 < t ^ 2 := by
      have : 4 < 16 / Q 0 := by rw [lt_div_iff₀ hx]; linarith
      linarith
    have h12 : t ^ 2 < 12 := by
      have : 16 / Q 0 < 16 := by rw [div_lt_iff₀ hx]; linarith
      linarith
    have hP : OnLine !₂[2, t] := by simp [OnLine]
    obtain ⟨A, B, hAB, hA, hB⟩ := exists_two_points h0 h12
    refine ⟨!₂[2, t], hP, (twoCommon_iff hP).2 ⟨A, B, hAB, hA, hB⟩, A, B, hAB, hA, hB, ?_⟩
    rw [reflection_eq hP hAB hA hB]
    ext i
    fin_cases i
    · simp [h4t]
      field_simp
      ring
    · simp [h4t, t]
      field_simp
      ring

namespace Alt.CenterDistance

/-- P が直線 x = 2 上にあるとき，C₁ と C₂ が共有点を 2 つ持つことは，中心間の距離 OP が
3 - 1 < OP < 3 + 1 を満たすことと同値（2 円の位置関係）。 -/
theorem twoCommon_iff_dist {P : Plane} (hP : OnLine P) :
    TwoCommon P ↔ 2 < dist (0 : Plane) P ∧ dist (0 : Plane) P < 4 := by
  have h0P : (0 : Plane) ≠ P := by
    intro h
    unfold OnLine at hP
    rw [← h] at hP
    simp at hP
  have hcard := NyushiMath.encard_sphere_inter_sphere h0P (r₁ := 3) (r₂ := 1)
    (by norm_num) (by norm_num)
  have h31 : |(3 : ℝ) - 1| = 2 := by norm_num [abs_of_pos]
  rw [h31, show (3 : ℝ) + 1 = 4 by norm_num] at hcard
  rw [TwoCommon, C₁, C₂, Set.ncard_eq_two, ← Set.encard_eq_two, hcard]
  split_ifs with h₁ h₂
  · simpa using h₁
  · exact iff_of_false (by simp) h₁
  · exact iff_of_false (by simp) h₁

/-- P = (2, t) のとき OP² = 4 + t²。 -/
theorem dist_sq {P : Plane} (hP : OnLine P) : dist (0 : Plane) P ^ 2 = 4 + P 1 ^ 2 := by
  unfold OnLine at hP
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, hP]
  norm_num

/-- OP ≥ 0，OP² = 4 + t² のとき，2 < OP < 4 は 0 < t² < 12 と同値。 -/
theorem dist_bounds_iff {d t : ℝ} (hd : 0 ≤ d) (h : d ^ 2 = 4 + t ^ 2) :
    2 < d ∧ d < 4 ↔ 0 < t ^ 2 ∧ t ^ 2 < 12 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith

/-- (1) 別解（中心間の距離）：C₁ と C₂ が共有点を 2 つ持つような P の y 座標の範囲は
-2√3 < y < 0，0 < y < 2√3。 -/
theorem part1 (s : ℝ) :
    (∃ P, OnLine P ∧ TwoCommon P ∧ P 1 = s) ↔
      s ∈ Set.Ioo (-2 * √3) 0 ∪ Set.Ioo 0 (2 * √3) := by
  rw [mem_range_iff]
  constructor
  · rintro ⟨P, hP, h2, rfl⟩
    exact (dist_bounds_iff dist_nonneg (dist_sq hP)).1 ((twoCommon_iff_dist hP).1 h2)
  · intro h
    have hP : OnLine !₂[2, s] := by simp [OnLine]
    refine ⟨!₂[2, s], hP, (twoCommon_iff_dist hP).2 ?_, by simp⟩
    exact (dist_bounds_iff dist_nonneg (dist_sq hP)).2 (by simpa using h)

end Alt.CenterDistance

namespace Alt.Inversion

open RealInnerProductSpace

/-- 直線 OP は ℓ = AB に垂直：OA = OB，PA = PB より OP→ · AB→ = 0。 -/
theorem inner_P_sub_eq_zero {P A B : Plane} (hA : A ∈ C₁ ∩ C₂ P) (hB : B ∈ C₁ ∩ C₂ P) :
    ⟪P, B - A⟫ = 0 := by
  have hA₁ : ‖A‖ = 3 := by simpa [C₁] using hA.1
  have hB₁ : ‖B‖ = 3 := by simpa [C₁] using hB.1
  have hA₂ : ‖A - P‖ = 1 := by simpa [C₂, dist_eq_norm] using hA.2
  have hB₂ : ‖B - P‖ = 1 := by simpa [C₂, dist_eq_norm] using hB.2
  have h₁ := norm_sub_sq_real A P
  have h₂ := norm_sub_sq_real B P
  rw [hA₁, hA₂] at h₁
  rw [hB₁, hB₂] at h₂
  rw [inner_sub_right, real_inner_comm, real_inner_comm A]
  linarith

/-- PQ の中点 M（P から ℓ に下ろした垂線の足）について，PM→ は ℓ 上の点 R，R' を結ぶベクトルに
垂直。 -/
theorem inner_foot_sub_eq_zero {P A B R R' : Plane} (hR : R ∈ line[ℝ, A, B])
    (hR' : R' ∈ line[ℝ, A, B]) :
    ⟪P - EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P, R - R'⟫ = 0 := by
  have h := EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal line[ℝ, A, B] P
  exact (Submodule.mem_orthogonal' _ _).1 h _ (AffineSubspace.vsub_mem_direction hR hR')

/-- PM ⊥ ℓ，OP ⊥ ℓ より，O，P，M は同一直線上にあり，OM→ = k OP→ と表せる。 -/
theorem exists_foot_eq_smul {P A B : Plane} (hP : OnLine P) (hAB : A ≠ B)
    (hA : A ∈ C₁ ∩ C₂ P) (hB : B ∈ C₁ ∩ C₂ P) :
    ∃ k : ℝ, (EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P : Plane) = k • P := by
  have h₁ := inner_P_sub_eq_zero hA hB
  have h₂ := inner_foot_sub_eq_zero (P := P) (right_mem_affineSpan_pair ℝ A B)
    (left_mem_affineSpan_pair ℝ A B)
  set M : Plane := (EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P : Plane)
  rw [inner_sub_left, h₁, zero_sub, neg_eq_zero] at h₂
  unfold OnLine at hP
  simp only [NyushiMath.inner_eq_fin_two, PiLp.sub_apply, hP] at h₁ h₂
  -- OP→ の x 座標が 2 なので，AB→ の y 成分は 0 でない
  have hd : B 1 - A 1 ≠ 0 := by
    intro h
    rw [h] at h₁
    apply hAB
    ext i
    fin_cases i <;> simp <;> linarith
  refine ⟨M 0 / 2, ?_⟩
  ext i
  fin_cases i
  · simp [hP]
  · have : (M 1 - M 0 / 2 * P 1) * (B 1 - A 1) = 0 := by linear_combination h₂ - M 0 / 2 * h₁
    simpa [sub_eq_zero, hd] using this

/-- 共有点 A について，AM ⊥ PM，AM ⊥ OM だから OM² - PM² = OA² - PA² = 9 - 1 = 8。 -/
theorem norm_foot_sq_sub {P A B : Plane} (hA : A ∈ C₁ ∩ C₂ P) (hB : B ∈ C₁ ∩ C₂ P) :
    ‖(EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P : Plane)‖ ^ 2 -
      ‖P - EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P‖ ^ 2 = 8 := by
  have h₂ := inner_foot_sub_eq_zero (P := P) (left_mem_affineSpan_pair ℝ A B)
    (EuclideanGeometry.orthogonalProjection_mem P)
  have h₃ : ⟪P, A - EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P⟫ = 0 := by
    -- M は直線 AB 上にあるので，AM→ は AB→ の実数倍
    obtain ⟨t, ht⟩ := NyushiMath.mem_line_iff_exists_eq_add_smul.1
      (EuclideanGeometry.orthogonalProjection_mem (s := line[ℝ, A, B]) P)
    have : A - EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P = (-t) • (B - A) := by
      rw [ht]
      module
    rw [this, inner_smul_right, inner_P_sub_eq_zero hA hB, mul_zero]
  have hA₁ : ‖A‖ = 3 := by simpa [C₁] using hA.1
  have hA₂ : ‖A - P‖ = 1 := by simpa [C₂, dist_eq_norm] using hA.2
  set M : Plane := (EuclideanGeometry.orthogonalProjection line[ℝ, A, B] P : Plane)
  rw [inner_sub_left, h₃, zero_sub, neg_eq_zero] at h₂
  have h₄ := norm_add_sq_real M (A - M)
  have h₅ := norm_sub_sq_real (A - M) (P - M)
  rw [add_sub_cancel, hA₁, h₂] at h₄
  rw [sub_sub_sub_cancel_right, hA₂, real_inner_comm, inner_sub_left, h₂, h₃] at h₅
  linarith

/-- Q は P の反転：OP→ · OQ→ = (OM→ - MQ→) · (OM→ + MQ→) = OM² - PM² = 8 で，Q は直線 OP 上に
あるから，原点中心・半径 2√2 の円に関する反転で P は Q に移る。 -/
theorem reflection_eq_inversion {P A B : Plane} (hP : OnLine P) (hAB : A ≠ B)
    (hA : A ∈ C₁ ∩ C₂ P) (hB : B ∈ C₁ ∩ C₂ P) :
    EuclideanGeometry.reflection line[ℝ, A, B] P =
      EuclideanGeometry.inversion (0 : Plane) (2 * √2) P := by
  obtain ⟨k, hk⟩ := exists_foot_eq_smul hP hAB hA hB
  have h := norm_foot_sq_sub hA hB
  have hP0 : ‖P‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    rintro rfl
    simp [OnLine] at hP
  -- OM² - PM² = (k² - (1 - k)²)OP² = (2k - 1)OP²
  rw [hk, show P - k • P = (1 - k) • P by module, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  have hk' : 2 * k - 1 = (2 * √2 / ‖P‖) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), eq_div_iff (pow_ne_zero 2 hP0)]
    linear_combination h
  rw [EuclideanGeometry.reflection_apply', hk, EuclideanGeometry.inversion, dist_zero_right,
    ← hk', vsub_eq_sub, vadd_eq_add, vsub_eq_sub, vadd_eq_add]
  module

/-- 原点中心・半径 2√2 の円に関する反転は，直線 x = 2 を円 x² + y² = 4x から原点を除いたものに
移す：X が P の反転で P の x 座標が 2 なら，P = 8X/|X|² より 8x/(x² + y²) = 2。 -/
theorem onLine_inversion_iff {X : Plane} (hX : X ≠ 0) :
    OnLine (EuclideanGeometry.inversion (0 : Plane) (2 * √2) X) ↔
      (X 0 - 2) ^ 2 + X 1 ^ 2 = 4 := by
  have hX0 : ‖X‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hX)
  rw [OnLine, EuclideanGeometry.inversion, dist_zero_right, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num), vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, PiLp.smul_apply,
    smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hX0, NyushiMath.norm_sq_eq_fin_two]
  constructor <;> intro h <;> linarith

/-- 円 x² + y² = 4x 上の点 X の反転 P について，OP · OX = 8 より OP² = 16/x だから，
2 < OP < 4 は 1 < x < 4 と同値。 -/
theorem dist_inversion_bounds_iff {X : Plane} (hX : X ≠ 0) (hc : (X 0 - 2) ^ 2 + X 1 ^ 2 = 4) :
    (2 < dist (0 : Plane) (EuclideanGeometry.inversion (0 : Plane) (2 * √2) X) ∧
      dist (0 : Plane) (EuclideanGeometry.inversion (0 : Plane) (2 * √2) X) < 4) ↔
      1 < X 0 ∧ X 0 < 4 := by
  have hd : 0 < dist X 0 := dist_pos.2 hX
  have hd2 : dist X 0 ^ 2 = 4 * X 0 := by
    rw [dist_zero_right, NyushiMath.norm_sq_eq_fin_two]
    linarith
  rw [EuclideanGeometry.dist_center_inversion, mul_pow, Real.sq_sqrt (by norm_num), dist_comm,
    lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> nlinarith

/-- (2) 別解（反転）：P の y 座標が (1) の範囲を動くとき，Q の軌跡は円 (x - 2)² + y² = 4 の
1 < x < 4 の部分。 -/
theorem part2 :
    {Q | ∃ P, OnLine P ∧ TwoCommon P ∧ IsQ P Q} =
      {X : Plane | (X 0 - 2) ^ 2 + X 1 ^ 2 = 4 ∧ 1 < X 0 ∧ X 0 < 4} := by
  have hr : (2 * √2 : ℝ) ≠ 0 := by positivity
  ext Q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, h2, A, B, hAB, hA, hB, rfl⟩
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp [OnLine] at hP
    rw [reflection_eq_inversion hP hAB hA hB]
    -- P は Q の反転
    set Q := EuclideanGeometry.inversion (0 : Plane) (2 * √2) P
    have hPQ : EuclideanGeometry.inversion (0 : Plane) (2 * √2) Q = P :=
      EuclideanGeometry.inversion_inversion 0 hr P
    have hQ : Q ≠ 0 := by
      intro h
      rw [h, EuclideanGeometry.inversion_self] at hPQ
      exact hP0 hPQ.symm
    have hc := (onLine_inversion_iff hQ).1 (hPQ ▸ hP)
    exact ⟨hc, (dist_inversion_bounds_iff hQ hc).1
      (hPQ ▸ (Alt.CenterDistance.twoCommon_iff_dist hP).1 h2)⟩
  · rintro ⟨hc, h⟩
    have hQ : Q ≠ 0 := by
      rintro rfl
      norm_num at h
    -- 逆に，Q の反転を P とする
    have hP := (onLine_inversion_iff hQ).2 hc
    have h2 := (Alt.CenterDistance.twoCommon_iff_dist hP).2
      ((dist_inversion_bounds_iff hQ hc).2 h)
    obtain ⟨A, B, hAB, hA, hB⟩ := (twoCommon_iff hP).1 h2
    exact ⟨_, hP, h2, A, B, hAB, hA, hB, by
      rw [reflection_eq_inversion hP hAB hA hB, EuclideanGeometry.inversion_inversion 0 hr]⟩

end Alt.Inversion

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem02
