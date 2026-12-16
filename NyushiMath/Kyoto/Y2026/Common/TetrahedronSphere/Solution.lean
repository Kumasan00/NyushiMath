module

public import Mathlib

/-!
# 正四面体の辺上を動く球面（京都大学 2026年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Common/TetrahedronSphere/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere

open Metric Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- OABC は1辺の長さが1の正四面体（6辺の長さがすべて1）。 -/
def IsRegularTetrahedron (O A B C : Space) : Prop :=
  dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧ dist A B = 1 ∧ dist A C = 1 ∧ dist B C = 1

/-- 1辺の長さが1の正四面体が存在する：a = √2/2 として O(0, 0, 0)，A(a, a, 0)，B(a, 0, a)，
C(0, a, a)。 -/
theorem exists_isRegularTetrahedron : ∃ O A B C : Space, IsRegularTetrahedron O A B C := by
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨0, !₂[√2 / 2, √2 / 2, 0], !₂[√2 / 2, 0, √2 / 2], !₂[0, √2 / 2, √2 / 2],
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, PiLp.zero_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    rw [Real.sqrt_eq_one] <;> linear_combination 2 * h2

/-- 点 P が辺 OA 上のどこにあっても，P を中心とする半径 r の球面が辺 BC と共有点をもたない。
辺は両端を含む（`segment`）。 -/
def Cond (O A B C : Space) (r : ℝ) : Prop :=
  ∀ P ∈ segment ℝ O A, sphere P r ∩ segment ℝ B C = ∅

/-- 3辺の長さ OA = OB = AB = 1 から，内積 OA→·OB→ = 1/2。 -/
theorem inner_eq_half {O A B : Space} (hA : dist O A = 1) (hB : dist O B = 1)
    (hAB : dist A B = 1) : inner ℝ (A - O) (B - O) = 1 / 2 := by
  have h₁ : ‖A - O‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hA
  have h₂ : ‖B - O‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hB
  have h₃ : ‖(A - O) - (B - O)‖ = 1 := by rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hAB
  have := norm_sub_sq_real (A - O) (B - O)
  rw [h₁, h₂, h₃] at this
  linarith

/-- 長さ1のベクトル a, b, c の内積がすべて 1/2 のとき，
|s a - (b + t(c - b))|² = 1/2 + (s - 1/2)² + (t - 1/2)²。 -/
theorem norm_sq_eq {a b c : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : inner ℝ a b = 1 / 2) (hac : inner ℝ a c = 1 / 2) (hbc : inner ℝ b c = 1 / 2)
    (s t : ℝ) :
    ‖s • a - (b + t • (c - b))‖ ^ 2 = 1 / 2 + (s - 1 / 2) ^ 2 + (t - 1 / 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hba : inner ℝ b a = 1 / 2 := by rw [real_inner_comm]; exact hab
  have hca : inner ℝ c a = 1 / 2 := by rw [real_inner_comm]; exact hac
  have hcb : inner ℝ c b = 1 / 2 := by rw [real_inner_comm]; exact hbc
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, ha, hb, hc, hab, hac, hbc, hba, hca, hcb,
    RCLike.conj_to_real]
  ring

/-- P = O + s OA→，Q = B + t BC→ とおくと，PQ² = 1/2 + (s - 1/2)² + (t - 1/2)²。 -/
theorem dist_sq_eq {O A B C : Space} (h : IsRegularTetrahedron O A B C) (s t : ℝ) :
    dist (O + s • (A - O)) (B + t • (C - B)) ^ 2 = 1 / 2 + (s - 1 / 2) ^ 2 + (t - 1 / 2) ^ 2 := by
  obtain ⟨hA, hB, hC, hAB, hAC, hBC⟩ := h
  have hn (X : Space) (hX : dist O X = 1) : ‖X - O‖ = 1 := by
    rw [← dist_eq_norm, dist_comm]; exact hX
  rw [dist_eq_norm, ← norm_sq_eq (hn A hA) (hn B hB) (hn C hC) (inner_eq_half hA hB hAB)
    (inner_eq_half hA hC hAC) (inner_eq_half hB hC hBC) s t]
  congr 2
  module

/-- 条件は「0 ≤ s, t ≤ 1 のどの s, t に対しても PQ ≠ r」と言い換えられる。 -/
theorem cond_iff (O A B C : Space) (r : ℝ) :
    Cond O A B C r ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (O + s • (A - O)) (B + t • (C - B)) ≠ r := by
  simp only [Cond, segment_eq_image', Set.forall_mem_image, Set.eq_empty_iff_forall_notMem,
    Set.mem_inter_iff, mem_sphere, not_and]
  refine forall₂_congr fun s _ ↦ ⟨fun h t ht he ↦ h _ (by rw [dist_comm, he]) ⟨t, ht, rfl⟩,
    fun h Q hQ ⟨t, ht, hQt⟩ ↦ h t ht (by subst hQt; rw [dist_comm, ← hQ])⟩

/-- 1/2 ≤ r² ≤ 1 ならば，s = t = 1/2 + √((r² - 1/2)/2) で PQ² = r² となる。 -/
theorem exists_of_mem_Icc {r : ℝ} (h : r ^ 2 ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      1 / 2 + (s - 1 / 2) ^ 2 + (t - 1 / 2) ^ 2 = r ^ 2 := by
  obtain ⟨h₁, h₂⟩ := h
  set u := √((r ^ 2 - 1 / 2) / 2)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u ^ 2 = (r ^ 2 - 1 / 2) / 2 := Real.sq_sqrt (by linarith)
  have hu₁ : u ≤ 1 / 2 := by nlinarith
  exact ⟨1 / 2 + u, ⟨by linarith, by linarith⟩, 1 / 2 + u, ⟨by linarith, by linarith⟩,
    by linarith⟩

/-- r > 0 のとき，0 < r < √2/2 または 1 < r であることは，r² < 1/2 または 1 < r² と同値。 -/
theorem mem_iff_sq {r : ℝ} (hr : 0 < r) :
    r ∈ Set.Ioo 0 (√2 / 2) ∪ Set.Ioi 1 ↔ r ^ 2 < 1 / 2 ∨ 1 < r ^ 2 := by
  have h₂ : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 < √2 / 2 := by positivity
  simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, hr, true_and]
  constructor
  · rintro (h | h)
    · left; nlinarith
    · right; nlinarith
  · rintro (h | h)
    · left; nlinarith
    · right; nlinarith

/-- r の範囲は 0 < r < √2/2 または 1 < r。 -/
theorem main (O A B C : Space) (h : IsRegularTetrahedron O A B C) (r : ℝ) (hr : 0 < r) :
    Cond O A B C r ↔ r ∈ Set.Ioo 0 (√2 / 2) ∪ Set.Ioi 1 := by
  rw [cond_iff, mem_iff_sq hr]
  constructor
  · intro hc
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    obtain ⟨s, hs, t, ht, he⟩ := exists_of_mem_Icc ⟨hn.1, hn.2⟩
    refine hc s hs t ht ((pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 ?_)
    rw [dist_sq_eq h, he]
  · rintro hr₂ s hs t ht he
    have hd := dist_sq_eq h s t
    rw [he] at hd
    rcases hr₂ with hr₂ | hr₂
    · nlinarith
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hs.2), mul_nonneg ht.1 (sub_nonneg.2 ht.2)]

namespace Alt.Synthetic

/-- 二等辺三角形 XBC（XB = XC）の底辺 BC 上の点 Q について，XQ ≤ XB。 -/
theorem dist_le_of_mem_segment {X B C Q : Space} (h : dist X B = dist X C)
    (hQ : Q ∈ segment ℝ B C) : dist X Q ≤ dist X B := by
  have hs : segment ℝ B C ⊆ closedBall X (dist X B) :=
    (convex_closedBall X _).segment_subset (mem_closedBall'.2 le_rfl)
      (mem_closedBall'.2 h.ge)
  exact mem_closedBall'.1 (hs hQ)

/-- 二等辺三角形 XBC（XB = XC）の底辺 BC 上の点 Q について，BC の中点を M とすると XM ≤ XQ。 -/
theorem dist_midpoint_le {X B C Q : Space} (h : dist X B = dist X C)
    (hQ : Q ∈ segment ℝ B C) : dist X (midpoint ℝ B C) ≤ dist X Q := by
  obtain ⟨t, -, rfl⟩ := (segment_eq_image' ℝ B C).subset hQ
  set M := midpoint ℝ B C
  have hperp : inner ℝ (X - M) (C - B) = 0 :=
    EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
      (dist_left_midpoint_eq_dist_right_midpoint B C) (by rw [dist_comm B, dist_comm C, h])
  have hMQ : M - (B + t • (C - B)) = (1 / 2 - t) • (C - B) := by
    simp only [M, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hsplit : X - (B + t • (C - B)) = (X - M) + (1 / 2 - t) • (C - B) := by
    rw [← hMQ]; abel
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (show inner ℝ (X - M) ((1 / 2 - t) • (C - B)) = 0 by rw [inner_smul_right, hperp, mul_zero])
  rw [dist_eq_norm, dist_eq_norm, hsplit]
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  rw [hpy]
  nlinarith [mul_self_nonneg ‖(1 / 2 - t) • (C - B)‖]

/-- 1辺の長さが1の正三角形 XYZ で，YZ の中点を M とすると XM² = 3/4（中線定理）。 -/
theorem dist_midpoint_sq {X Y Z : Space} (hXY : dist X Y = 1) (hXZ : dist X Z = 1)
    (hYZ : dist Y Z = 1) : dist X (midpoint ℝ Y Z) ^ 2 = 3 / 4 := by
  have := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq X Y Z
  rw [hXY, hXZ, hYZ] at this
  linarith


/-- 二等辺三角形 XBC（XB = XC）で BC の中点を M とすると，XB² = XM² + BM²（三平方の定理）。 -/
theorem dist_sq_eq_add {X B C : Space} (h : dist X B = dist X C) :
    dist X B ^ 2 = dist X (midpoint ℝ B C) ^ 2 + dist B (midpoint ℝ B C) ^ 2 := by
  have := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq X B C
  rw [dist_left_midpoint (𝕜 := ℝ) B C, Real.norm_two]
  rw [← h] at this
  linarith

/-- O，A はどちらも B，C から等距離（OB = OC，AB = AC）なので，線分 OA 上の点 P も PB = PC
（△OPB ≡ △OPC）。B，C から等距離な点全体（BC の垂直二等分面）は凸だからである。 -/
theorem dist_eq_of_mem_segment {O A B C P : Space} (h : IsRegularTetrahedron O A B C)
    (hP : P ∈ segment ℝ O A) : dist P B = dist P C := by
  obtain ⟨-, hB, hC, hAB, hAC, -⟩ := h
  have hO : O ∈ AffineSubspace.perpBisector B C :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.2 (by rw [hB, hC])
  have hA : A ∈ AffineSubspace.perpBisector B C :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.2 (by rw [hAB, hAC])
  exact AffineSubspace.mem_perpBisector_iff_dist_eq.1
    ((AffineSubspace.perpBisector B C).convex.segment_subset hO hA hP)

/-- BC の中点を M とすると，MO = MA（正三角形 OBC，ABC の中線）。△MOA は二等辺三角形。 -/
theorem dist_midpoint_eq {O A B C : Space} (h : IsRegularTetrahedron O A B C) :
    dist (midpoint ℝ B C) O = dist (midpoint ℝ B C) A := by
  obtain ⟨-, hB, hC, hAB, hAC, hBC⟩ := h
  rw [dist_comm, dist_comm _ A]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by rw [dist_midpoint_sq hB hC hBC, dist_midpoint_sq hAB hAC hBC])

/-- OA の中点を N，BC の中点を M とすると，MN = √(BN² - BM²) = √2/2。 -/
theorem dist_midpoint_midpoint {O A B C : Space} (h : IsRegularTetrahedron O A B C) :
    dist (midpoint ℝ O A) (midpoint ℝ B C) = √2 / 2 := by
  obtain ⟨hA, hB, hC, hAB, hAC, hBC⟩ := h
  set N := midpoint ℝ O A
  have hNB : dist N B ^ 2 = 3 / 4 := by
    rw [dist_comm]; exact dist_midpoint_sq (by rw [dist_comm]; exact hB)
      (by rw [dist_comm]; exact hAB) hA
  have hNC : dist N C ^ 2 = 3 / 4 := by
    rw [dist_comm]; exact dist_midpoint_sq (by rw [dist_comm]; exact hC)
      (by rw [dist_comm]; exact hAC) hA
  have hNBC : dist N B = dist N C :=
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by rw [hNB, hNC])
  have hBM : dist B (midpoint ℝ B C) = 1 / 2 := by
    rw [dist_left_midpoint (𝕜 := ℝ), Real.norm_two, hBC]; norm_num
  have hpy := dist_sq_eq_add hNBC
  rw [hNB, hBM] at hpy
  have h₂ : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 (by rw [h₂]; linarith)

/-- 辺 OA 上の点 P，辺 BC 上の点 Q について，√2/2 = MN ≤ PM ≤ PQ ≤ PB ≤ 1。 -/
theorem dist_mem_Icc {O A B C P Q : Space} (h : IsRegularTetrahedron O A B C)
    (hP : P ∈ segment ℝ O A) (hQ : Q ∈ segment ℝ B C) : dist P Q ∈ Set.Icc (√2 / 2) 1 := by
  have hMN := dist_midpoint_midpoint h
  have hNP := dist_midpoint_le (dist_midpoint_eq h) hP
  have hPM := dist_midpoint_le (dist_eq_of_mem_segment h hP) hQ
  have hPQ := dist_le_of_mem_segment (dist_eq_of_mem_segment h hP) hQ
  obtain ⟨-, hB, -, hAB, -, -⟩ := h
  have hBP := dist_le_of_mem_segment (X := B) (by rw [dist_comm, hB, dist_comm, hAB]) hP
  rw [dist_comm B O, hB] at hBP
  rw [dist_comm] at hMN hBP
  rw [dist_comm P] at hPM
  constructor <;> linarith

/-- √2/2 ≤ r ≤ 1 ならば，P を N から O まで，Q を M から B まで同時に動かすと，PQ は √2/2 から 1 まで
連続に変わるので（中間値の定理），PQ = r となる辺 OA 上の点 P と辺 BC 上の点 Q がある。 -/
theorem exists_dist_eq {O A B C : Space} (h : IsRegularTetrahedron O A B C) {r : ℝ}
    (h₁ : √2 / 2 ≤ r) (h₂ : r ≤ 1) :
    ∃ P ∈ segment ℝ O A, ∃ Q ∈ segment ℝ B C, dist P Q = r := by
  set N := midpoint ℝ O A
  set M := midpoint ℝ B C
  set f : ℝ → ℝ := fun l ↦ dist (N + l • (O - N)) (M + l • (B - M))
  have hf : ContinuousOn f (Set.Icc 0 1) := by fun_prop
  have hf₀ : f 0 = √2 / 2 := by simp only [f, zero_smul, add_zero]; exact dist_midpoint_midpoint h
  have hf₁ : f 1 = 1 := by simp only [f, one_smul, add_sub_cancel]; exact h.2.1
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc zero_le_one hf (by rw [hf₀, hf₁]; exact ⟨h₁, h₂⟩)
  have hNO : segment ℝ N O ⊆ segment ℝ O A :=
    (convex_segment O A).segment_subset (midpoint_mem_segment O A) (left_mem_segment ℝ O A)
  have hMB : segment ℝ M B ⊆ segment ℝ B C :=
    (convex_segment B C).segment_subset (midpoint_mem_segment B C) (left_mem_segment ℝ B C)
  exact ⟨_, hNO ((segment_eq_image' ℝ N O).superset ⟨l, hl, rfl⟩),
    _, hMB ((segment_eq_image' ℝ M B).superset ⟨l, hl, rfl⟩), hfl⟩

/-- 別解（二等辺三角形）：r の範囲は 0 < r < √2/2 または 1 < r。 -/
theorem main (O A B C : Space) (h : IsRegularTetrahedron O A B C) (r : ℝ) (hr : 0 < r) :
    Cond O A B C r ↔ r ∈ Set.Ioo 0 (√2 / 2) ∪ Set.Ioi 1 := by
  simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi, hr, true_and]
  constructor
  · intro hc
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    obtain ⟨P, hP, Q, hQ, he⟩ := exists_dist_eq h hn.1 hn.2
    have hmem : Q ∈ sphere P r ∩ segment ℝ B C := ⟨by rw [mem_sphere, dist_comm, he], hQ⟩
    rw [hc P hP] at hmem
    exact hmem
  · rintro hr' P hP
    refine Set.eq_empty_iff_forall_notMem.2 fun Q ⟨hQs, hQ⟩ ↦ ?_
    rw [mem_sphere, dist_comm] at hQs
    obtain ⟨h₁, h₂⟩ := dist_mem_Icc h hP hQ
    rcases hr' with hr' | hr' <;> linarith

end Alt.Synthetic

end NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere
