module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Circle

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

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem02
