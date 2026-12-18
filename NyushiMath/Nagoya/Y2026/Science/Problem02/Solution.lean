module

public import Mathlib

/-!
# 名古屋大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Science.Problem02

/-- 座標空間。 -/
abbrev Space := ℝ × ℝ × ℝ

/-- 点 A(2, 1, 3)。 -/
def A : Space := (2, 1, 3)

/-- 点 B(a + 2, 3, 4)。 -/
def B (a : ℝ) : Space := (a + 2, 3, 4)

/-- 点 C(1, 0, 0)。 -/
def C : Space := (1, 0, 0)

/-- 点 D(-1, 2, 1)。 -/
def D : Space := (-1, 2, 1)

/-- 点 E(-3, 1, 0)。 -/
def E : Space := (-3, 1, 0)

/-- 3 点 A, B, C を含む平面 H（A, B, C で張られるアフィン部分空間）。 -/
noncomputable def H (a : ℝ) : AffineSubspace ℝ Space := affineSpan ℝ {A, B a, C}

/-- A, B, C は同一直線上にない（AB→ = (a, 2, 1) と AC→ = (-1, -1, -3) は平行でない）ので，
どの a に対しても H は平面として1つに定まる。 -/
theorem affineIndependent_ABC (a : ℝ) : AffineIndependent ℝ ![A, B a, C] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply] at hs
  simp only [Fin.sum_univ_three] at hw hs
  simp only [A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, vsub_eq_sub, sub_zero, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, Prod.mk_eq_zero] at hs
  obtain ⟨-, h₁, h₂⟩ := hs
  have hw₀ : w 0 = 0 := by linarith
  have hw₁ : w 1 = 0 := by linarith
  have hw₂ : w 2 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- 平面 H 上の点 P は，実数 s, u を用いて CP→ = s CA→ + u CB→ と表せる（逆も成り立つ）。 -/
theorem mem_H_iff (a : ℝ) (P : Space) :
    P ∈ H a ↔ ∃ s u : ℝ, P = C + s • (A - C) + u • (B a - C) := by
  rw [H, ← affineSpan_insert_affineSpan,
    AffineSubspace.mem_affineSpan_insert_iff (right_mem_affineSpan_pair ℝ _ _)]
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add]
  constructor
  · rintro ⟨s, _, ⟨r, rfl⟩, rfl⟩
    exact ⟨s, 1 - r, by module⟩
  · rintro ⟨s, u, rfl⟩
    exact ⟨s, _, ⟨1 - u, rfl⟩, by module⟩

/-- 直線 DE 上の点 P は，実数 t を用いて DP→ = t DE→ と表せる（逆も成り立つ）。 -/
theorem mem_lineDE_iff (P : Space) : P ∈ line[ℝ, D, E] ↔ ∃ t : ℝ, P = D + t • (E - D) := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

/-- 線分 DE 上の点 P は，0 ≤ t ≤ 1 の実数 t を用いて DP→ = t DE→ と表せる（逆も成り立つ）。 -/
theorem mem_segmentDE_iff (P : Space) :
    P ∈ segment ℝ D E ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, P = D + t • (E - D) := by
  rw [segment_eq_image_lineMap]
  simp only [Set.mem_image, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by abel⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by abel⟩

/-- 点 D + t DE→ が平面 H 上にある（CP→ = s CA→ + u CB→ となる s, u がある）ための条件は，
成分を比較した連立方程式を解いて (2a - 9)t = 5a + 10。 -/
theorem exists_mem_H_iff (a t : ℝ) :
    (∃ s u : ℝ, D + t • (E - D) = C + s • (A - C) + u • (B a - C)) ↔
      (2 * a - 9) * t = 5 * a + 10 := by
  constructor
  · rintro ⟨s, u, h⟩
    simp only [D, E, C, A, B, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk.injEq] at h
    obtain ⟨h₀, h₁, h₂⟩ := h
    have hs : s = t / 5 - 1 := by linarith
    have hu : u = 1 - 2 * t / 5 := by linarith
    subst hs hu
    linarith
  · intro h
    refine ⟨t / 5 - 1, 1 - 2 * t / 5, ?_⟩
    simp only [D, E, C, A, B, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- (2a - 9)t = 5a + 10 を満たす実数 t が存在するための条件は a ≠ 9/2。 -/
theorem exists_t_iff (a : ℝ) : (∃ t : ℝ, (2 * a - 9) * t = 5 * a + 10) ↔ a ≠ 9 / 2 := by
  constructor
  · rintro ⟨t, ht⟩ rfl
    norm_num at ht
  · intro ha
    have : 2 * a - 9 ≠ 0 := fun h ↦ ha (by linarith)
    exact ⟨(5 * a + 10) / (2 * a - 9), mul_div_cancel₀ _ this⟩

/-- (2a - 9)t = 5a + 10 を満たす 0 ≤ t ≤ 1 の実数 t が存在するための条件は -19/3 ≤ a ≤ -2。 -/
theorem exists_t_Icc_iff (a : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (2 * a - 9) * t = 5 * a + 10) ↔ a ∈ Set.Icc (-19 / 3) (-2) := by
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, ht⟩
    constructor <;> nlinarith
  · rintro ⟨ha₁, ha₂⟩
    have hneg : 2 * a - 9 < 0 := by linarith
    refine ⟨(5 * a + 10) / (2 * a - 9), ⟨?_, ?_⟩, mul_div_cancel₀ _ hneg.ne⟩
    · exact div_nonneg_of_nonpos (by linarith) hneg.le
    · rw [div_le_one_of_neg hneg]
      linarith

/-- (1) 平面 H が直線 DE と共有点をもつための条件は a ≠ 9/2。 -/
theorem part1 (a : ℝ) : (∃ P, P ∈ H a ∧ P ∈ line[ℝ, D, E]) ↔ a ≠ 9 / 2 := by
  rw [← exists_t_iff]
  constructor
  · rintro ⟨P, hH, hl⟩
    obtain ⟨t, rfl⟩ := (mem_lineDE_iff P).1 hl
    exact ⟨t, (exists_mem_H_iff a t).1 ((mem_H_iff a _).1 hH)⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, (mem_H_iff a _).2 ((exists_mem_H_iff a t).2 ht), (mem_lineDE_iff _).2 ⟨t, rfl⟩⟩

/-- (2) 平面 H が線分 DE（両端を含む）と共有点をもつための条件は -19/3 ≤ a ≤ -2。 -/
theorem part2 (a : ℝ) : (∃ P, P ∈ H a ∧ P ∈ segment ℝ D E) ↔ a ∈ Set.Icc (-19 / 3) (-2) := by
  rw [← exists_t_Icc_iff]
  constructor
  · rintro ⟨P, hH, hl⟩
    obtain ⟨t, ht, rfl⟩ := (mem_segmentDE_iff P).1 hl
    exact ⟨t, ht, (exists_mem_H_iff a t).1 ((mem_H_iff a _).1 hH)⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨_, (mem_H_iff a _).2 ((exists_mem_H_iff a t).2 h),
      (mem_segmentDE_iff _).2 ⟨t, ht, rfl⟩⟩

namespace Alt.NormalVector

/-- CA→ = (1, 1, 3) と CB→ = (a + 1, 3, 4) の外積は (-5, 3a - 1, 2 - a)。これが平面 H の
法線ベクトル。 -/
theorem cross_CA_CB (a : ℝ) :
    crossProduct ![(A - C).1, (A - C).2.1, (A - C).2.2]
        ![(B a - C).1, (B a - C).2.1, (B a - C).2.2] = ![-5, 3 * a - 1, 2 - a] := by
  rw [cross_apply]
  simp only [A, B, C, Prod.mk_sub_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ext i
  fin_cases i <;> simp <;> ring

/-- 法線ベクトル (-5, 3a - 1, 2 - a) は CA→ = (1, 1, 3)，CB→ = (a + 1, 3, 4) のどちらとも
垂直（内積が 0）。 -/
theorem normal_perp (a : ℝ) :
    -5 * 1 + (3 * a - 1) * 1 + (2 - a) * 3 = 0 ∧
      -5 * (a + 1) + (3 * a - 1) * 3 + (2 - a) * 4 = 0 := by
  have h₁ := dot_self_cross ![(A - C).1, (A - C).2.1, (A - C).2.2]
    ![(B a - C).1, (B a - C).2.1, (B a - C).2.2]
  have h₂ := dot_cross_self ![(A - C).1, (A - C).2.1, (A - C).2.2]
    ![(B a - C).1, (B a - C).2.1, (B a - C).2.2]
  rw [cross_CA_CB] at h₁ h₂
  simp only [dotProduct, Fin.sum_univ_three, A, B, C, Prod.mk_sub_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination h₂

/-- 平面 H は，C(1, 0, 0) を通り法線ベクトルが (-5, 3a - 1, 2 - a) の平面
-5(x - 1) + (3a - 1)y + (2 - a)z = 0 と一致する。 -/
theorem H_eq (a : ℝ) :
    (H a : Set Space) = {P | -5 * (P.1 - 1) + (3 * a - 1) * P.2.1 + (2 - a) * P.2.2 = 0} := by
  ext ⟨x, y, z⟩
  simp only [SetLike.mem_coe, mem_H_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, u, h⟩
    simp only [A, B, C, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨h₁, h₂⟩ := normal_perp a
    linear_combination s * h₁ + u * h₂
  · intro h
    -- y, z の成分から s, u を定めると，x の成分は平面の方程式から合う
    refine ⟨(3 * z - 4 * y) / 5, (3 * y - z) / 5, ?_⟩
    simp only [A, B, C, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination -h / 5
    · ring
    · ring

/-- 直線 DE 上の点 P は，実数 t を用いて OP→ = OE→ + t ED→ と表せる（逆も成り立つ）。 -/
theorem mem_lineDE_iff (P : Space) : P ∈ line[ℝ, D, E] ↔ ∃ t : ℝ, P = E + t • (D - E) := by
  rw [Set.pair_comm]
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply, vsub_eq_sub,
    vadd_eq_add]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

/-- 線分 DE 上の点 P は，0 ≤ t ≤ 1 の実数 t を用いて OP→ = OE→ + t ED→ と表せる
（逆も成り立つ）。 -/
theorem mem_segmentDE_iff (P : Space) :
    P ∈ segment ℝ D E ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, P = E + t • (D - E) := by
  rw [segment_symm, segment_eq_image_lineMap]
  simp only [Set.mem_image, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by abel⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by abel⟩

/-- 直線 DE 上の点 OE→ + t ED→ = (2t - 3, t + 1, t) を平面 H の方程式の左辺に代入すると
(2a - 9)t + 3a + 19。 -/
theorem eval_lineDE (a t : ℝ) :
    -5 * ((E + t • (D - E)).1 - 1) + (3 * a - 1) * (E + t • (D - E)).2.1 +
      (2 - a) * (E + t • (D - E)).2.2 = (2 * a - 9) * t + 3 * a + 19 := by
  simp only [D, E, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ring

/-- (2a - 9)t + 3a + 19 = 0 を満たす実数 t が存在するための条件は a ≠ 9/2。 -/
theorem exists_t_iff (a : ℝ) : (∃ t : ℝ, (2 * a - 9) * t + 3 * a + 19 = 0) ↔ a ≠ 9 / 2 := by
  constructor
  · rintro ⟨t, ht⟩ rfl
    norm_num at ht
  · intro ha
    have : 2 * a - 9 ≠ 0 := fun h ↦ ha (by linarith)
    refine ⟨-(3 * a + 19) / (2 * a - 9), ?_⟩
    rw [mul_div_cancel₀ _ this]
    ring

/-- (1) 別解（法線ベクトル）：平面 H が直線 DE と共有点をもつための条件は a ≠ 9/2。 -/
theorem part1 (a : ℝ) : (∃ P, P ∈ H a ∧ P ∈ line[ℝ, D, E]) ↔ a ≠ 9 / 2 := by
  rw [← exists_t_iff]
  constructor
  · rintro ⟨P, hH, hl⟩
    obtain ⟨t, rfl⟩ := (mem_lineDE_iff P).1 hl
    rw [← SetLike.mem_coe, H_eq, Set.mem_ofPred_eq, eval_lineDE] at hH
    exact ⟨t, hH⟩
  · rintro ⟨t, ht⟩
    refine ⟨E + t • (D - E), ?_, (mem_lineDE_iff _).2 ⟨t, rfl⟩⟩
    rw [← SetLike.mem_coe, H_eq, Set.mem_ofPred_eq, eval_lineDE]
    exact ht

/-- 1次関数 (1 - t)p + tq が 0 ≤ t ≤ 1 の範囲で 0 になるための条件は pq ≤ 0
（両端の値 p, q が異符号または 0）。 -/
theorem exists_Icc_linear_eq_zero_iff (p q : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * p + t * q = 0) ↔ p * q ≤ 0 := by
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, h⟩
    -- (1 - t)p + tq = 0 の両辺に p + q を掛けると pq = -(1 - t)p² - tq² ≤ 0
    have h' : p * q = -(1 - t) * p ^ 2 - t * q ^ 2 := by linear_combination (p + q) * h
    nlinarith [mul_nonneg ht₀ (sq_nonneg q), mul_nonneg (sub_nonneg.2 ht₁) (sq_nonneg p)]
  · intro h
    -- 両端の値 p, q の間に 0 がある
    have h0 : (0 : ℝ) ∈ Set.uIcc p q := by
      rw [Set.mem_uIcc]
      rcases le_total p 0 with hp | hp
      · rcases le_or_gt 0 q with hq | hq
        · exact Or.inl ⟨hp, hq⟩
        · exact Or.inr ⟨hq.le, by nlinarith⟩
      · rcases le_or_gt q 0 with hq | hq
        · exact Or.inr ⟨hq, hp⟩
        · exact Or.inl ⟨by nlinarith, hq.le⟩
    -- 中間値の定理
    have hc : ContinuousOn (fun t : ℝ ↦ (1 - t) * p + t * q) (Set.uIcc 0 1) := by fun_prop
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hc (by simpa using h0)
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨t, ht, hft⟩

/-- (5a + 10)(3a + 19) ≤ 0 となるための条件は -19/3 ≤ a ≤ -2。 -/
theorem mul_nonpos_iff_mem_Icc (a : ℝ) :
    (5 * a + 10) * (3 * a + 19) ≤ 0 ↔ a ∈ Set.Icc (-19 / 3) (-2) := by
  constructor
  · intro h
    constructor <;> by_contra h' <;> push Not at h' <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    nlinarith

/-- (2) 別解（法線ベクトル）：平面 H が線分 DE（両端を含む）と共有点をもつための条件は
-19/3 ≤ a ≤ -2。 -/
theorem part2 (a : ℝ) : (∃ P, P ∈ H a ∧ P ∈ segment ℝ D E) ↔ a ∈ Set.Icc (-19 / 3) (-2) := by
  -- 線分 DE 上の点 OE→ + t ED→ での値は (1 - t)f(E) + t f(D)，f(E) = 3a + 19，f(D) = 5a + 10
  have hf (t : ℝ) : (2 * a - 9) * t + 3 * a + 19 = (1 - t) * (3 * a + 19) + t * (5 * a + 10) := by
    ring
  rw [← mul_nonpos_iff_mem_Icc, mul_comm (5 * a + 10), ← exists_Icc_linear_eq_zero_iff]
  constructor
  · rintro ⟨P, hH, hs⟩
    obtain ⟨t, ht, rfl⟩ := (mem_segmentDE_iff P).1 hs
    rw [← SetLike.mem_coe, H_eq, Set.mem_ofPred_eq, eval_lineDE, hf] at hH
    exact ⟨t, ht, hH⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨E + t • (D - E), ?_, (mem_segmentDE_iff _).2 ⟨t, ht, rfl⟩⟩
    rw [← SetLike.mem_coe, H_eq, Set.mem_ofPred_eq, eval_lineDE, hf]
    exact h

end Alt.NormalVector

end NyushiMath.Nagoya.Y2026.Science.Problem02
