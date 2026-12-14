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

end NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere
