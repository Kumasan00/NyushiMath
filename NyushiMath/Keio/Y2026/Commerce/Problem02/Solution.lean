module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.NormalVector
import NyushiMath.Lib.Vector

/-!
# 慶應義塾大学 2026年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Commerce/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Commerce.Problem02

open EuclideanGeometry
open RealInnerProductSpace

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Space := !₂[0, 0, 0]

/-- 点 A(3, 0, 0)。 -/
noncomputable def A : Space := !₂[3, 0, 0]

/-- 点 B(2/3, 2/3, 1/3)。 -/
noncomputable def B : Space := !₂[2 / 3, 2 / 3, 1 / 3]

/-- 点 C(2, 1, 2)。 -/
noncomputable def C : Space := !₂[2, 1, 2]

/-- 点 P：OP→ = s OB→ となる点。 -/
noncomputable def P (s : ℝ) : Space := O + s • (B - O)

/-- 点 Q：OQ→ = t OC→ となる点。 -/
noncomputable def Q (t : ℝ) : Space := O + t • (C - O)

/-- OB→ = (2/3, 2/3, 1/3)。 -/
theorem B_sub_O : B - O = !₂[2 / 3, 2 / 3, 1 / 3] := by
  simp only [B, O, NyushiMath.vec_sub_fin_three, sub_zero]

/-- OC→ = (2, 1, 2)。 -/
theorem C_sub_O : C - O = !₂[2, 1, 2] := by
  simp only [C, O, NyushiMath.vec_sub_fin_three, sub_zero]

/-- |OB→| = 1。 -/
theorem norm_OB : ‖B - O‖ = 1 := by
  rw [B_sub_O, NyushiMath.norm_eq_fin_three, Real.sqrt_eq_one]
  simp
  norm_num

/-- |OC→| = 3。 -/
theorem norm_OC : ‖C - O‖ = 3 := by
  rw [C_sub_O, NyushiMath.norm_eq_fin_three, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  simp
  norm_num

/-- OB→·OC→ = 8/3。 -/
theorem inner_OB_OC : ⟪B - O, C - O⟫ = 8 / 3 := by
  rw [B_sub_O, C_sub_O, NyushiMath.vec_inner_fin_three]
  norm_num

/-- P の成分表示：P(2s/3, 2s/3, s/3)。 -/
theorem P_eq (s : ℝ) : P s = !₂[s * (2 / 3), s * (2 / 3), s * (1 / 3)] := by
  rw [P, B_sub_O, O, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three]
  simp only [zero_add]

/-- Q の成分表示：Q(2t, t, 2t)。 -/
theorem Q_eq (t : ℝ) : Q t = !₂[t * 2, t * 1, t * 2] := by
  rw [Q, C_sub_O, O, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three]
  simp only [zero_add]

/-- (i) (25)(26) OB→ と OC→ のなす角 θ について cos θ = 8/9。 -/
theorem part1 : Real.cos (∠ B O C) = 8 / 9 := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
    inner_OB_OC, norm_OB, norm_OC]
  norm_num

/-- 平面 x - py - qz = 0 が 2 点 B，C を通るのは p = q = 2/3 のとき。 -/
theorem B_C_mem_iff (p q : ℝ) :
    B 0 - p * B 1 - q * B 2 = 0 ∧ C 0 - p * C 1 - q * C 2 = 0 ↔ p = 2 / 3 ∧ q = 2 / 3 := by
  simp only [B, C, PiLp.toLp_apply, Matrix.cons_val]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- 平面 x - py - qz = 0 が 2 点 B，C を通れば，平面 OBC 上のすべての点 X がこの平面上にある
（OX→ = s OB→ + t OC→ と表して代入する）。 -/
theorem plane_eq_of_B_C_mem {p q : ℝ} (hB : B 0 - p * B 1 - q * B 2 = 0)
    (hC : C 0 - p * C 1 - q * C 2 = 0) {X : Space} (hX : X ∈ affineSpan ℝ {O, B, C}) :
    X 0 - p * X 1 - q * X 2 = 0 := by
  obtain ⟨s, t, h⟩ := NyushiMath.mem_affineSpan_iff_exists_vsub_eq.1 hX
  have hO (i : Fin 3) : O i = 0 := by fin_cases i <;> simp [O]
  have hi (i : Fin 3) : X i = s * B i + t * C i := by
    have := congrArg (fun v : Space ↦ v i) h
    simpa [hO] using this
  rw [hi, hi, hi]
  linear_combination s * hB + t * hC

/-- (ii) 3 点 O，B，C が定める平面上のすべての点 (x, y, z) が x - py - qz = 0 を満たすのは，
(27)(28) p = 2/3，(29)(30) q = 2/3 のときである。 -/
theorem part2 (p q : ℝ) :
    (∀ X ∈ affineSpan ℝ {O, B, C}, X 0 - p * X 1 - q * X 2 = 0) ↔ p = 2 / 3 ∧ q = 2 / 3 := by
  rw [← B_C_mem_iff]
  constructor
  · intro h
    exact ⟨h B (mem_affineSpan ℝ (by simp)), h C (mem_affineSpan ℝ (by simp))⟩
  · rintro ⟨hB, hC⟩ X hX
    exact plane_eq_of_B_C_mem hB hC hX

/-- (iii) (31)(32) |AP→| = √(s² - 4s + 9)。 -/
theorem part3 (s : ℝ) : dist A (P s) = √(s ^ 2 - 4 * s + 9) := by
  rw [A, P_eq, NyushiMath.vec_dist_fin_three]
  congr 1
  ring

/-- |AQ→| = √(9t² - 12t + 9)。 -/
theorem dist_A_Q (t : ℝ) : dist A (Q t) = √(9 * t ^ 2 - 12 * t + 9) := by
  rw [A, Q_eq, NyushiMath.vec_dist_fin_three]
  congr 1
  ring

/-- |AP→| = |AQ→| は s² - 4s + 9 = 9t² - 12t + 9 と同値（根号の中はどちらも正）。 -/
theorem dist_A_P_eq_dist_A_Q_iff (s t : ℝ) :
    dist A (P s) = dist A (Q t) ↔ s ^ 2 - 4 * s + 9 = 9 * t ^ 2 - 12 * t + 9 := by
  rw [part3, dist_A_Q, Real.sqrt_inj (by nlinarith [sq_nonneg (s - 2)])
    (by nlinarith [sq_nonneg (3 * t - 2)])]

/-- (iv) |AP→| = |AQ→| となるのは，(33)(34) t = (1/3)s または (35)〜(38) t = -(1/3)s + 4/3 が
成り立つときである。 -/
theorem part4 (s t : ℝ) :
    dist A (P s) = dist A (Q t) ↔ t = 1 / 3 * s ∨ t = -(1 / 3) * s + 4 / 3 := by
  have hfac : s ^ 2 - 4 * s + 9 = 9 * t ^ 2 - 12 * t + 9 ↔
      (3 * t - s) * (3 * t + (s - 4)) = 0 := by
    constructor <;> intro h <;> linarith
  rw [dist_A_P_eq_dist_A_Q_iff, hfac, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-- (v) (39)〜(42) |PQ→| = √(s² - (16/3)st + 9t²)。 -/
theorem part5 (s t : ℝ) :
    dist (P s) (Q t) = √(s ^ 2 - 16 / 3 * s * t + 9 * t ^ 2) := by
  rw [P_eq, Q_eq, NyushiMath.vec_dist_fin_three]
  congr 1
  ring

/-- |AP→| = |PQ→| は -4s + 9 = -(16/3)st + 9t² と同値。 -/
theorem dist_A_P_eq_dist_P_Q_iff (s t : ℝ) :
    dist A (P s) = dist (P s) (Q t) ↔ -4 * s + 9 = -(16 / 3) * s * t + 9 * t ^ 2 := by
  rw [part3, part5, Real.sqrt_inj (by nlinarith [sq_nonneg (s - 2)])
    (by nlinarith [sq_nonneg (s - 8 / 3 * t), sq_nonneg t])]
  constructor <;> intro h <;> linarith

/-- t = (1/3)s のとき，7s² - 36s + 81 = 0 は実数解をもたないので，|AP→| = |PQ→| とならない。 -/
theorem not_of_eq_third {s t : ℝ} (ht : t = 1 / 3 * s) :
    ¬ -4 * s + 9 = -(16 / 3) * s * t + 9 * t ^ 2 := by
  subst ht
  intro h
  have hs : 7 * s ^ 2 - 36 * s + 81 = 0 := by linarith
  -- 7s² - 36s + 81 = 7(s - 18/7)² + 243/7 > 0
  nlinarith [sq_nonneg (7 * s - 18)]

/-- 25s² - 100s + 63 = 0 の解は s = (10 ± √37)/5。 -/
theorem quadratic_iff (s : ℝ) :
    25 * s ^ 2 - 100 * s + 63 = 0 ↔ s = (10 - √37) / 5 ∨ s = (10 + √37) / 5 := by
  have h37 : √37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hfac : 25 * s ^ 2 - 100 * s + 63 =
      25 * ((s - (10 - √37) / 5) * (s - (10 + √37) / 5)) := by
    linear_combination h37
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_num

/-- t = -(1/3)s + 4/3 のとき，|AP→| = |PQ→| は 25s² - 100s + 63 = 0 と同値。 -/
theorem iff_quadratic_of_eq {s t : ℝ} (ht : t = -(1 / 3) * s + 4 / 3) :
    -4 * s + 9 = -(16 / 3) * s * t + 9 * t ^ 2 ↔ 25 * s ^ 2 - 100 * s + 63 = 0 := by
  subst ht
  constructor <;> intro h <;> linarith

/-- (vi) |AP→| = |AQ→| = |PQ→| となる実数の組 (s, t) は
((10 - √37)/5, (10 + √37)/15)，((10 + √37)/5, (10 - √37)/15) の 2 つ。 -/
theorem part6 :
    {p : ℝ × ℝ | dist A (P p.1) = dist A (Q p.2) ∧ dist A (Q p.2) = dist (P p.1) (Q p.2)} =
      {((10 - √37) / 5, (10 + √37) / 15), ((10 + √37) / 5, (10 - √37) / 15)} := by
  ext ⟨s, t⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [← h₁, dist_A_P_eq_dist_P_Q_iff] at h₂
    obtain ht | ht := (part4 s t).1 h₁
    · exact absurd h₂ (not_of_eq_third ht)
    · obtain hs | hs := (quadratic_iff s).1 ((iff_quadratic_of_eq ht).1 h₂)
      · exact Or.inl ⟨hs, by linarith⟩
      · exact Or.inr ⟨hs, by linarith⟩
  · intro h
    have ht : t = -(1 / 3) * s + 4 / 3 := by
      obtain ⟨hs, ht⟩ | ⟨hs, ht⟩ := h <;> linarith
    have h₁ := (part4 s t).2 (Or.inr ht)
    refine ⟨h₁, ?_⟩
    rw [← h₁, dist_A_P_eq_dist_P_Q_iff, iff_quadratic_of_eq ht, quadratic_iff]
    exact h.imp And.left And.left

namespace Alt.NormalVector

/-- 3 点 O，B，C は一直線上にない（OB→ と OC→ は平行でない）。 -/
theorem affineIndependent_O_B_C : AffineIndependent ℝ ![O, B, C] := by
  rw [NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub, vsub_eq_sub, vsub_eq_sub,
    B_sub_O, C_sub_O, LinearIndependent.pair_iff]
  intro s t h
  have h₀ := congrArg (fun v : Space ↦ v 0) h
  have h₁ := congrArg (fun v : Space ↦ v 1) h
  simp at h₀ h₁
  constructor <;> linarith

/-- 平面 OBC の法線ベクトルは (3, -2, -2)：平面 OBC に垂直なベクトルは (3, -2, -2) の実数倍。 -/
theorem mem_orthogonal_iff (v : Space) :
    v ∈ (affineSpan ℝ {O, B, C}).directionᗮ ↔ ∃ k : ℝ, v = k • !₂[3, -2, -2] := by
  refine NyushiMath.mem_orthogonal_direction_affineSpan_iff_exists_smul finrank_euclideanSpace_fin
    affineIndependent_O_B_C ?_ ?_ ?_
  · intro h
    have := congrArg (fun v : Space ↦ v 0) h
    simp at this
  · rw [vsub_eq_sub, B_sub_O, NyushiMath.vec_inner_fin_three]
    norm_num
  · rw [vsub_eq_sub, C_sub_O, NyushiMath.vec_inner_fin_three]
    norm_num

/-- 平面 OBC が平面 x - py - qz = 0 に含まれるのは，(1, -p, -q) が平面 OBC に垂直なとき
（どちらも原点 O を通るから）。 -/
theorem forall_mem_iff_mem_orthogonal (p q : ℝ) :
    (∀ X ∈ affineSpan ℝ {O, B, C}, X 0 - p * X 1 - q * X 2 = 0) ↔
      !₂[1, -p, -q] ∈ (affineSpan ℝ {O, B, C}).directionᗮ := by
  have hinner (X : Space) : ⟪X - O, !₂[1, -p, -q]⟫ = X 0 - p * X 1 - q * X 2 := by
    rw [NyushiMath.inner_eq_fin_three]
    simp [O]
    ring
  have hO : O ∈ affineSpan ℝ {O, B, C} := mem_affineSpan ℝ (by simp)
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    obtain ⟨X, hX, rfl⟩ := (AffineSubspace.mem_direction_iff_eq_vsub_right hO u).1 hu
    rw [vsub_eq_sub, hinner]
    exact h X hX
  · intro h X hX
    rw [← hinner]
    exact h _ (AffineSubspace.vsub_mem_direction hX hO)

/-- (ii) 別解（法線ベクトル）：(1, -p, -q) が平面 OBC の法線ベクトル (3, -2, -2) に平行になる
p，q を求めると p = 2/3，q = 2/3。 -/
theorem part2 (p q : ℝ) :
    (∀ X ∈ affineSpan ℝ {O, B, C}, X 0 - p * X 1 - q * X 2 = 0) ↔ p = 2 / 3 ∧ q = 2 / 3 := by
  rw [forall_mem_iff_mem_orthogonal, mem_orthogonal_iff]
  simp only [NyushiMath.vec_smul_fin_three, NyushiMath.vec_eq_iff_fin_three]
  constructor
  · rintro ⟨k, h₀, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨1 / 3, by norm_num⟩

end Alt.NormalVector

namespace Alt.InnerProduct

/-- |OA→| = 3，OB→·OA→ = 2。 -/
theorem norm_OA_and_inner_OB_OA : ‖A - O‖ = 3 ∧ ⟪B - O, A - O⟫ = 2 := by
  have hA : A - O = !₂[3, 0, 0] := by
    simp only [A, O, NyushiMath.vec_sub_fin_three, sub_zero]
  constructor
  · rw [hA, NyushiMath.norm_eq_fin_three, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    simp
  · rw [hA, B_sub_O, NyushiMath.vec_inner_fin_three]
    norm_num

/-- (iii) 別解（内積）：|AP→|² = |s OB→ - OA→|² = s²|OB→|² - 2s OB→·OA→ + |OA→|² を計算する。 -/
theorem part3 (s : ℝ) : dist A (P s) = √(s ^ 2 - 4 * s + 9) := by
  obtain ⟨hA, hBA⟩ := norm_OA_and_inner_OB_OA
  have hAP : P s - A = s • (B - O) + (-1 : ℝ) • (A - O) := by rw [P]; module
  rw [← Real.sqrt_sq dist_nonneg, dist_comm, dist_eq_norm, hAP, NyushiMath.norm_smul_add_smul_sq,
    norm_OB, hBA, hA]
  congr 1
  ring

/-- (v) 別解（内積）：|PQ→|² = |s OB→ - t OC→|² = s²|OB→|² - 2st OB→·OC→ + t²|OC→|² に
(i) の |OB→| = 1，|OC→| = 3，OB→·OC→ = 8/3 を代入する。 -/
theorem part5 (s t : ℝ) :
    dist (P s) (Q t) = √(s ^ 2 - 16 / 3 * s * t + 9 * t ^ 2) := by
  have hQP : P s - Q t = s • (B - O) + (-t) • (C - O) := by rw [P, Q]; module
  rw [← Real.sqrt_sq dist_nonneg, dist_eq_norm, hQP, NyushiMath.norm_smul_add_smul_sq,
    norm_OB, inner_OB_OC, norm_OC]
  congr 1
  ring

end Alt.InnerProduct

namespace Alt.Symmetric

/-- u = 3t とおくと |AP→|² = (s - 2)² + 5，|AQ→|² = (u - 2)² + 5 と同じ形になるので，
|AP→| = |AQ→| は s = u または s + u = 4 と同値。 -/
theorem dist_eq_iff (s t : ℝ) :
    dist A (P s) = dist A (Q t) ↔ s = 3 * t ∨ s + 3 * t = 4 := by
  have h : s ^ 2 - 4 * s + 9 = 9 * t ^ 2 - 12 * t + 9 ↔ (s - 2) ^ 2 = (3 * t - 2) ^ 2 := by
    constructor <;> intro h <;> linarith
  rw [dist_A_P_eq_dist_A_Q_iff, h, sq_eq_sq_iff_eq_or_eq_neg]
  refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

/-- (iv) 別解（対称性）：u = 3t とおくと |AP→|² = (s - 2)² + 5，|AQ→|² = (u - 2)² + 5 なので，
s - 2 = ±(u - 2)。 -/
theorem part4 (s t : ℝ) :
    dist A (P s) = dist A (Q t) ↔ t = 1 / 3 * s ∨ t = -(1 / 3) * s + 4 / 3 := by
  rw [dist_eq_iff]
  refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

/-- s = u のとき |AP→| ≠ |PQ→|：|PQ→|² = (2/9)s² は |AP→|² = s² - 4s + 9 より小さい。 -/
theorem dist_P_Q_lt_of_eq {s t : ℝ} (h : s = 3 * t) : dist (P s) (Q t) < dist A (P s) := by
  rw [part3, part5]
  apply Real.sqrt_lt_sqrt <;> subst h <;> nlinarith [sq_nonneg (7 * t - 6), sq_nonneg t]

/-- s + u = 4 のとき |AP→|² = 9 - su，|PQ→|² = 16 - (34/9)su となるので，|AP→| = |PQ→| は
su = 63/25 と同値。 -/
theorem dist_eq_iff_mul_eq {s t : ℝ} (h : s + 3 * t = 4) :
    dist A (P s) = dist (P s) (Q t) ↔ s * (3 * t) = 63 / 25 := by
  have hAP : s ^ 2 - 4 * s = -(s * (3 * t)) := by linear_combination s * h
  have hPQ : s ^ 2 + 9 * t ^ 2 = 16 - 2 * (s * (3 * t)) := by
    linear_combination (s + 3 * t + 4) * h
  rw [dist_A_P_eq_dist_P_Q_iff]
  constructor <;> intro h' <;> linarith

/-- s + u = 4，su = 63/25 となるのは，s，u が x² - 4x + 63/25 = 0 の 2 解 (10 ± √37)/5 のとき。 -/
theorem add_eq_and_mul_eq_iff (s u : ℝ) :
    s + u = 4 ∧ s * u = 63 / 25 ↔
      s = (10 - √37) / 5 ∧ u = (10 + √37) / 5 ∨ s = (10 + √37) / 5 ∧ u = (10 - √37) / 5 := by
  have h37 : √37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hadd, hmul⟩
    have : (s - (10 - √37) / 5) * (s - (10 + √37) / 5) = 0 := by
      linear_combination s * hadd - hmul - h37 / 25
    obtain hs | hs := mul_eq_zero.1 this
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> linarith

/-- (vi) 別解（対称性）：u = 3t とおくと条件は s，u の対称式で書け，和 s + u = 4 と積 su = 63/25
から s，u を 2 次方程式の 2 解として求める。 -/
theorem part6 :
    {p : ℝ × ℝ | dist A (P p.1) = dist A (Q p.2) ∧ dist A (Q p.2) = dist (P p.1) (Q p.2)} =
      {((10 - √37) / 5, (10 + √37) / 15), ((10 + √37) / 5, (10 - √37) / 15)} := by
  ext ⟨s, t⟩
  have hiff : dist A (P s) = dist A (Q t) ∧ dist A (Q t) = dist (P s) (Q t) ↔
      s + 3 * t = 4 ∧ s * (3 * t) = 63 / 25 := by
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [← h₁] at h₂
      obtain h | h := (dist_eq_iff s t).1 h₁
      · exact absurd h₂ (dist_P_Q_lt_of_eq h).ne'
      · exact ⟨h, (dist_eq_iff_mul_eq h).1 h₂⟩
    · rintro ⟨h, hmul⟩
      have h₁ := (dist_eq_iff s t).2 (Or.inr h)
      exact ⟨h₁, h₁ ▸ (dist_eq_iff_mul_eq h).2 hmul⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rw [hiff, add_eq_and_mul_eq_iff]
  refine or_congr (and_congr_right fun _ ↦ ?_) (and_congr_right fun _ ↦ ?_) <;>
    constructor <;> intro h <;> linarith

end Alt.Symmetric

end NyushiMath.Keio.Y2026.Commerce.Problem02
