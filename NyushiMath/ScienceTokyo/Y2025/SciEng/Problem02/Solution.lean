module

public import Mathlib
import NyushiMath.Lib.Tetrahedron

/-!
# 東京科学大学 2025年度入試 理工学系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem02

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 直線 ℓ：点 (0, 0, 1) を通り (1, -1, 0) を方向ベクトルとする直線。 -/
noncomputable def ℓ : AffineSubspace ℝ Space := AffineSubspace.mk' !₂[0, 0, 1] (ℝ ∙ !₂[1, -1, 0])

/-- 直線 m：点 (1, 0, 3) を通り (0, 1, -2) を方向ベクトルとする直線。 -/
noncomputable def m : AffineSubspace ℝ Space := AffineSubspace.mk' !₂[1, 0, 3] (ℝ ∙ !₂[0, 1, -2])

/-- (1) の条件：P は ℓ 上の点，Q は m 上の点で，直線 PQ は直線 ℓ と直線 m に垂直。 -/
def Cond (P Q : Space) : Prop :=
  P ∈ ℓ ∧ Q ∈ m ∧ line[ℝ, P, Q].direction ⟂ ℓ.direction ∧ line[ℝ, P, Q].direction ⟂ m.direction

/-- 点 A = (t, -t, 1)。 -/
def A (t : ℝ) : Space := !₂[t, -t, 1]

/-- 点 B = (2 + t + sin t, -2 - t - sin t, 1)。 -/
noncomputable def B (t : ℝ) : Space := !₂[2 + t + Real.sin t, -2 - t - Real.sin t, 1]

/-- 点 C = (1, t, 3 - 2t)。 -/
def C (t : ℝ) : Space := !₂[1, t, 3 - 2 * t]

/-- 点 D = (1, 2 + t + cos t, -1 - 2t - 2cos t)。 -/
noncomputable def D (t : ℝ) : Space := !₂[1, 2 + t + Real.cos t, -1 - 2 * t - 2 * Real.cos t]

/-- 四面体 ABCD（4点 A, B, C, D の凸包）の体積 V(t)。 -/
noncomputable def V (t : ℝ) : ℝ :=
  (volume (convexHull ℝ ({A t, B t, C t, D t} : Set Space))).toReal


/-! ### (1) -/

/-- ℓ 上の点は，実数 s を用いて (s, -s, 1) と表せる点である。 -/
theorem mem_ℓ_iff (P : Space) : P ∈ ℓ ↔ ∃ s : ℝ, P = !₂[s, -s, 1] := by
  rw [ℓ, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    ext i
    have := congrArg (· i) hs
    fin_cases i <;> simp at this ⊢ <;> linarith
  · rintro ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    ext i
    fin_cases i <;> simp

/-- m 上の点は，実数 r を用いて (1, r, 3 - 2r) と表せる点である。 -/
theorem mem_m_iff (Q : Space) : Q ∈ m ↔ ∃ r : ℝ, Q = !₂[1, r, 3 - 2 * r] := by
  rw [m, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    ext i
    have := congrArg (· i) hr
    fin_cases i <;> simp at this ⊢ <;> linarith
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    ext i
    fin_cases i <;> simp
    ring

/-- 直線 PQ が方向ベクトル v の直線と垂直であることは，PQ→ · v = 0 と同値。 -/
theorem perp_iff (P Q v : Space) :
    line[ℝ, P, Q].direction ⟂ (ℝ ∙ v) ↔
      (Q 0 - P 0) * v 0 + (Q 1 - P 1) * v 1 + (Q 2 - P 2) * v 2 = 0 := by
  rw [direction_affineSpan, vectorSpan_pair, Submodule.isOrtho_span]
  simp only [vsub_eq_sub, Set.mem_singleton_iff, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply, star_trivial, Fin.sum_univ_three, Fin.isValue, forall_eq,
    PiLp.sub_apply]
  constructor <;> intro h <;> linarith

/-- P(s, -s, 1)，Q(1, r, 3 - 2r) のとき，PQ ⊥ ℓ は 2s + r = 1 と同値。 -/
theorem perp_ℓ_iff (s r : ℝ) :
    line[ℝ, !₂[s, -s, 1], !₂[1, r, 3 - 2 * r]].direction ⟂ ℓ.direction ↔ 2 * s + r = 1 := by
  rw [ℓ, AffineSubspace.direction_mk', perp_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, sub_neg_eq_add,
    mul_neg, neg_add_rev, Matrix.cons_val, mul_zero, add_zero]
  constructor <;> intro h <;> linarith

/-- P(s, -s, 1)，Q(1, r, 3 - 2r) のとき，PQ ⊥ m は s + 5r = 4 と同値。 -/
theorem perp_m_iff (s r : ℝ) :
    line[ℝ, !₂[s, -s, 1], !₂[1, r, 3 - 2 * r]].direction ⟂ m.direction ↔ s + 5 * r = 4 := by
  rw [m, AffineSubspace.direction_mk', perp_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, sub_neg_eq_add,
    mul_one, zero_add, Matrix.cons_val, mul_neg]
  constructor <;> intro h <;> linarith

/-- 条件は，P(s, -s, 1)，Q(1, r, 3 - 2r) で 2s + r = 1，s + 5r = 4 となることと同値。 -/
theorem cond_iff (P Q : Space) :
    Cond P Q ↔ ∃ s r : ℝ, P = !₂[s, -s, 1] ∧ Q = !₂[1, r, 3 - 2 * r] ∧
      2 * s + r = 1 ∧ s + 5 * r = 4 := by
  constructor
  · rintro ⟨hP, hQ, hℓ, hm⟩
    obtain ⟨s, rfl⟩ := (mem_ℓ_iff P).1 hP
    obtain ⟨r, rfl⟩ := (mem_m_iff Q).1 hQ
    exact ⟨s, r, rfl, rfl, (perp_ℓ_iff s r).1 hℓ, (perp_m_iff s r).1 hm⟩
  · rintro ⟨s, r, rfl, rfl, h₁, h₂⟩
    exact ⟨(mem_ℓ_iff _).2 ⟨s, rfl⟩, (mem_m_iff _).2 ⟨r, rfl⟩, (perp_ℓ_iff s r).2 h₁,
      (perp_m_iff s r).2 h₂⟩

/-- 条件を満たす P, Q は P(1/9, -1/9, 1)，Q(1, 7/9, 13/9) に限る。 -/
theorem cond_iff_eq (P Q : Space) :
    Cond P Q ↔ P = !₂[1 / 9, -1 / 9, 1] ∧ Q = !₂[1, 7 / 9, 13 / 9] := by
  rw [cond_iff]
  constructor
  · rintro ⟨s, r, rfl, rfl, h₁, h₂⟩
    obtain rfl : s = 1 / 9 := by linarith
    obtain rfl : r = 7 / 9 := by linarith
    norm_num
  · rintro ⟨rfl, rfl⟩
    exact ⟨1 / 9, 7 / 9, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- PQ = √((8/9)² + (8/9)² + (4/9)²) = 4/3。 -/
theorem dist_P_Q : dist (!₂[1 / 9, -1 / 9, 1] : Space) !₂[1, 7 / 9, 13 / 9] = 4 / 3 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  simp
  norm_num

/-- (1) P(1/9, -1/9, 1)，Q(1, 7/9, 13/9) で，PQ = 4/3。 -/
theorem part1 :
    (∀ P Q, Cond P Q ↔ P = !₂[1 / 9, -1 / 9, 1] ∧ Q = !₂[1, 7 / 9, 13 / 9]) ∧
      ∀ P Q, Cond P Q → dist P Q = 4 / 3 := by
  refine ⟨cond_iff_eq, fun P Q h ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (cond_iff_eq P Q).1 h
  exact dist_P_Q

/-! ### (2) -/

/-- 四面体の体積公式より V(t) = (2/3)(2 + sin t)(2 + cos t)。 -/
theorem V_eq (t : ℝ) : V t = 2 / 3 * ((2 + Real.sin t) * (2 + Real.cos t)) := by
  rw [V, NyushiMath.volume_tetrahedron, Matrix.det_fin_three]
  simp only [Fin.isValue, B, Matrix.cons_val_zero, A, Matrix.cons_val_one, sub_neg_eq_add,
    Matrix.cons_val, sub_self, C, D, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    zero_mul, add_zero, sub_zero]
  have h1 : 0 ≤ 2 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have h2 : 0 ≤ 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  rw [abs_of_nonpos (by nlinarith [mul_nonneg h1 h2])]
  ring

/-- (2) V(0) = 4。 -/
theorem part2 : V 0 = 4 := by
  rw [V_eq]
  norm_num

/-! ### (3) -/

/-- u = sin t + cos t とおくと V(t) = ((u + 2)² + 3)/3。 -/
theorem V_eq_sq (t : ℝ) : V t = ((Real.sin t + Real.cos t + 2) ^ 2 + 3) / 3 := by
  rw [V_eq]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- -√2 ≤ sin t + cos t ≤ √2。 -/
theorem sin_add_cos_mem (t : ℝ) : Real.sin t + Real.cos t ∈ Set.Icc (-√2) √2 := by
  have h : (Real.sin t + Real.cos t) ^ 2 ≤ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t - Real.cos t)]
  exact abs_le.1 (Real.abs_le_sqrt h)

/-- t = π/4 のとき sin t + cos t = √2 で，V(π/4) = (9 + 4√2)/3。 -/
theorem V_pi_div_four : V (Real.pi / 4) = (9 + 4 * √2) / 3 := by
  rw [V_eq_sq, Real.sin_pi_div_four, Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- t = 5π/4 のとき sin t + cos t = -√2 で，V(5π/4) = (9 - 4√2)/3。 -/
theorem V_five_pi_div_four : V (5 * Real.pi / 4) = (9 - 4 * √2) / 3 := by
  rw [V_eq_sq, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- (3) t ≥ 0 における V(t) の最大値は (9 + 4√2)/3，最小値は (9 - 4√2)/3。 -/
theorem part3 :
    IsGreatest (V '' Set.Ici 0) ((9 + 4 * √2) / 3) ∧
      IsLeast (V '' Set.Ici 0) ((9 - 4 * √2) / 3) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlt : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨⟨⟨Real.pi / 4, by simp only [Set.mem_Ici]; positivity, V_pi_div_four⟩, ?_⟩,
    ⟨⟨5 * Real.pi / 4, by simp only [Set.mem_Ici]; positivity, V_five_pi_div_four⟩, ?_⟩⟩
  · rintro _ ⟨t, -, rfl⟩
    obtain ⟨h₁, h₂⟩ := sin_add_cos_mem t
    rw [V_eq_sq]
    nlinarith
  · rintro _ ⟨t, -, rfl⟩
    obtain ⟨h₁, h₂⟩ := sin_add_cos_mem t
    rw [V_eq_sq]
    nlinarith

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem02
