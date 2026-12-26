module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem03/README.md)

複素数平面上の点を，それを表す複素数（`ℂ` の元）と同一視する。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem03

open Complex

/-- 点 A(1)。 -/
def A : ℂ := 1

/-- 点 B(2 + i)。 -/
def B : ℂ := 2 + I

/-- 点 C(1 + bi)。 -/
def C (b : ℝ) : ℂ := 1 + b * I

/-- 点 D(-2 - i)。 -/
def D : ℂ := -2 - I

/-- 線分 AB の垂直二等分線 ℓ₁（A，B から等距離にある点の全体）。 -/
def ℓ₁ : Set ℂ := {z | dist z A = dist z B}

/-- 線分 BD の垂直二等分線 ℓ₂（B，D から等距離にある点の全体）。 -/
def ℓ₂ : Set ℂ := {z | dist z B = dist z D}

/-- 点 E(α) の条件：線分 AC と線分 BD の交点である。 -/
def IsE (b : ℝ) (α : ℂ) : Prop := α ∈ segment ℝ A (C b) ∩ segment ℝ B D

/-- 点 F(β) の条件：ℓ₁ と ℓ₂ の交点である。 -/
def IsF (β : ℂ) : Prop := β ∈ ℓ₁ ∩ ℓ₂

/-- S は2点 P，Q を焦点とする楕円である：S は P，Q からの距離の和が一定値 k（k は焦点間の距離 PQ より
大きい）である点の全体。 -/
def IsEllipse (P Q : ℂ) (S : Set ℂ) : Prop :=
  ∃ k : ℝ, dist P Q < k ∧ S = {z | dist z P + dist z Q = k}

/-- 線分 AC 上の点は直線 x = 1 上にある。 -/
theorem re_eq_of_mem_segment_AC {b : ℝ} {z : ℂ} (hz : z ∈ segment ℝ A (C b)) : z.re = 1 := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, -, rfl⟩ := hz
  simp [A, C]

/-- 線分 BD 上の点は直線 y = x/2 上にある。 -/
theorem im_eq_of_mem_segment_BD {z : ℂ} (hz : z ∈ segment ℝ B D) : z.im = z.re / 2 := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, -, rfl⟩ := hz
  simp [B, D]
  ring

/-- b > 5 のとき，直線 x = 1 と直線 y = x/2 の交点 1 + (1/2)i は線分 AC 上にも線分 BD 上にもあり，
E はこの点である。 -/
theorem isE_iff {b : ℝ} (hb : 5 < b) {α : ℂ} : IsE b α ↔ α = 1 + 1 / 2 * I := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hre := re_eq_of_mem_segment_AC h₁
    have him := im_eq_of_mem_segment_BD h₂
    rw [hre] at him
    apply Complex.ext <;> simp [hre, him]
  · rintro rfl
    have hb₀ : 0 < b := by linarith
    refine ⟨?_, ?_⟩ <;> rw [segment_eq_image']
    · refine ⟨1 / (2 * b), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        linarith
      · apply Complex.ext <;> simp [A, C]
        field_simp
    · refine ⟨1 / 4, by norm_num, ?_⟩
      apply Complex.ext <;> simp [B, D] <;> norm_num

/-- b > 5 のとき，線分 AC と線分 BD の交点 E がただ1つ存在する。 -/
theorem existsUnique_isE {b : ℝ} (hb : 5 < b) : ∃! α, IsE b α := by
  simp only [isE_iff hb, existsUnique_eq]

/-- 線分 AB の垂直二等分線 ℓ₁ の方程式は y = -x + 2。 -/
theorem mem_ℓ₁_iff {z : ℂ} : z ∈ ℓ₁ ↔ z.im = -z.re + 2 := by
  rw [ℓ₁, Set.mem_ofPred_eq, dist_eq_re_im, dist_eq_re_im,
    Real.sqrt_inj (by positivity) (by positivity)]
  simp only [A, B, one_re, one_im, add_re, add_im, re_ofNat, im_ofNat, I_re, I_im]
  constructor <;> intro h <;> linarith

/-- 線分 BD の垂直二等分線 ℓ₂ の方程式は y = -2x。 -/
theorem mem_ℓ₂_iff {z : ℂ} : z ∈ ℓ₂ ↔ z.im = -2 * z.re := by
  rw [ℓ₂, Set.mem_ofPred_eq, dist_eq_re_im, dist_eq_re_im,
    Real.sqrt_inj (by positivity) (by positivity)]
  simp only [B, D, add_re, add_im, sub_re, sub_im, neg_re, neg_im, re_ofNat, im_ofNat, I_re, I_im]
  constructor <;> intro h <;> linarith

/-- ℓ₁ と ℓ₂ の方程式を連立すると x = -2，y = 4 となり，F は -2 + 4i である。 -/
theorem isF_iff {β : ℂ} : IsF β ↔ β = -2 + 4 * I := by
  rw [IsF, Set.mem_inter_iff, mem_ℓ₁_iff, mem_ℓ₂_iff, Complex.ext_iff]
  simp only [add_re, add_im, neg_re, neg_im, mul_re, mul_im, re_ofNat, im_ofNat, I_re, I_im]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- ℓ₁ と ℓ₂ の交点 F がただ1つ存在する。 -/
theorem existsUnique_isF : ∃! β, IsF β := by
  simp only [isF_iff, existsUnique_eq]

/-- (1) 点 E を表す複素数は α = 1 + (1/2)i，点 F を表す複素数は β = -2 + 4i。 -/
theorem part1 {b : ℝ} (hb : 5 < b) {α β : ℂ} (hE : IsE b α) (hF : IsF β) :
    α = 1 + 1 / 2 * I ∧ β = -2 + 4 * I :=
  ⟨(isE_iff hb).1 hE, isF_iff.1 hF⟩

/-- 2点 A，B を焦点とする楕円が点 C と点 D の両方を通るならば，CA + CB = DA + DB。 -/
theorem dist_add_dist_eq {b : ℝ} (h : ∃ S, IsEllipse A B S ∧ C b ∈ S ∧ D ∈ S) :
    dist (C b) A + dist (C b) B = dist D A + dist D B := by
  obtain ⟨_, ⟨k, -, rfl⟩, hC, hD⟩ := h
  exact hC.trans hD.symm

/-- b > 0 のとき CA = b。 -/
theorem dist_C_A {b : ℝ} (hb : 0 < b) : dist (C b) A = b := by
  simp [A, C, hb.le]

/-- CB = √(1 + (b - 1)²)。 -/
theorem dist_C_B (b : ℝ) : dist (C b) B = √(1 + (b - 1) ^ 2) := by
  rw [dist_eq_re_im]
  congr 1
  simp [B, C]
  ring

/-- DA = √10。 -/
theorem dist_D_A : dist D A = √10 := by
  rw [dist_eq_re_im]
  congr 1
  simp [A, D]
  norm_num

/-- DB = √20（= 2√5）。 -/
theorem dist_D_B : dist D B = √20 := by
  rw [dist_eq_re_im]
  congr 1
  simp [B, D]
  norm_num

/-- (2) b > 5 を満たすどの b についても，2点 A，B を焦点とする楕円で，点 C と点 D の両方を通るものは
存在しない。 -/
theorem part2 {b : ℝ} (hb : 5 < b) : ¬∃ S, IsEllipse A B S ∧ C b ∈ S ∧ D ∈ S := by
  intro h
  have h := dist_add_dist_eq h
  rw [dist_C_A (by linarith), dist_C_B, dist_D_A, dist_D_B] at h
  have h₁ : √10 < √(1 + (b - 1) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have h₂ : √20 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

namespace Alt.Intersection

/-- 半直線 AC 上の点 C が焦点からの距離の和 k の楕円上にあるとき，CB = k - b の両辺を2乗して
b² が消え，2(k - 1)b = k² - 2 となる。 -/
theorem two_mul_sub_one_mul_eq {b k : ℝ} (hb : 0 < b) (h : dist (C b) A + dist (C b) B = k) :
    2 * (k - 1) * b = k ^ 2 - 2 := by
  rw [dist_C_A hb, dist_C_B] at h
  have hs := Real.sq_sqrt (show 0 ≤ 1 + (b - 1) ^ 2 by positivity)
  rw [show √(1 + (b - 1) ^ 2) = k - b by linarith] at hs
  linarith

/-- 点 D を通る楕円の，焦点からの距離の和 k = √10 + √20 は 7 < k < 9 を満たす。 -/
theorem dist_D_add_mem : dist D A + dist D B ∈ Set.Ioo 7 9 := by
  rw [dist_D_A, dist_D_B]
  have h₁ : 3 < √10 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₂ : √10 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h₃ : 4 < √20 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₄ : √20 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- (2) 別解（楕円と半直線 AC の交点）：b > 5 を満たすどの b についても，2点 A，B を焦点とする楕円で，
点 C と点 D の両方を通るものは存在しない。 -/
theorem part2 {b : ℝ} (hb : 5 < b) : ¬∃ S, IsEllipse A B S ∧ C b ∈ S ∧ D ∈ S := by
  intro h
  have hk := two_mul_sub_one_mul_eq (by linarith) (dist_add_dist_eq h)
  obtain ⟨h₁, h₂⟩ := dist_D_add_mem
  -- b > 5 より k² - 2 > 10(k - 1)，すなわち k² - 10k + 8 > 0 だが，7 < k < 9 では負
  nlinarith

end Alt.Intersection

namespace Alt.TriangleInequality

/-- 三角不等式：点 E が線分 CA 上にも線分 BD 上にもあるとき，
CA + CB ≧ (CE + EA) + (CE - EB)，DA + DB ≦ (DE + EA) + (DE + EB) より，
(CA + CB) - (DA + DB) ≧ 2(CE - BD)。 -/
theorem two_mul_sub_le {A B C D E : ℂ} (h₁ : E ∈ segment ℝ A C) (h₂ : E ∈ segment ℝ B D) :
    2 * (dist C E - dist D B) ≤ dist C A + dist C B - (dist D A + dist D B) := by
  have hCA := dist_add_dist_of_mem_segment h₁
  have hBD := dist_add_dist_of_mem_segment h₂
  have hCB := dist_triangle C B E
  have hDA := dist_triangle D E A
  rw [dist_comm A E, dist_comm E C, dist_comm A C] at hCA
  rw [dist_comm E D, dist_comm B D] at hBD
  linarith

/-- (1) の点 E(1 + (1/2)i) について，b > 5 のとき CE = b - 1/2。 -/
theorem dist_C_E {b : ℝ} (hb : 5 < b) : dist (C b) (1 + 1 / 2 * I) = b - 1 / 2 := by
  have h : C b - (1 + 1 / 2 * I) = ((b - 1 / 2 : ℝ) : ℂ) * I := by
    rw [C]
    push_cast
    ring
  rw [dist_eq, h, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]

/-- (2) 別解（交点 E と三角不等式）：b > 5 を満たすどの b についても，2点 A，B を焦点とする楕円で，
点 C と点 D の両方を通るものは存在しない。 -/
theorem part2 {b : ℝ} (hb : 5 < b) : ¬∃ S, IsEllipse A B S ∧ C b ∈ S ∧ D ∈ S := by
  intro h
  obtain ⟨h₁, h₂⟩ := (isE_iff hb).2 rfl
  have hE := two_mul_sub_le h₁ h₂
  rw [dist_add_dist_eq h, dist_C_E hb, dist_D_B] at hE
  -- CE > 9/2 > √20 = BD
  have h₃ : √20 < 9 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Alt.TriangleInequality

end NyushiMath.OMPU.Y2026.Medicine.Problem03
