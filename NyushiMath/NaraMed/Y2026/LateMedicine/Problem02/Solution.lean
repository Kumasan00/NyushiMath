module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem02

open EuclideanGeometry

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- AB = AC = 2，cos∠BAC = 1/5 なる三角形 ABC。 -/
def Triangle (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A B = 2 ∧ dist A C = 2 ∧ Real.cos (∠ B A C) = 1 / 5

/-- P は辺 AC を n 等分する n - 1 個の点（A から数えて k 番目，k = 1, …, n - 1）の一つ。 -/
def IsP (n : ℕ) (A C P : Plane) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ P = AffineMap.lineMap A C (k / n : ℝ)

/-- Q は点 A から直線 BP におろした垂線と直線 BC との交点。 -/
def IsQ (A B C P Q : Plane) : Prop :=
  Q ∈ line[ℝ, B, C] ∧ inner ℝ (Q - A) (P - B) = 0

/-- 問題の設定：三角形 ABC と点 P，Q。 -/
def Setting (n : ℕ) (A B C P Q : Plane) : Prop :=
  Triangle A B C ∧ IsP n A C P ∧ IsQ A B C P Q

/-- 条件を満たす三角形 ABC が存在する。 -/
theorem exists_triangle : ∃ A B C, Triangle A B C := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √6 := by positivity
  -- A(0, 0)，B(2, 0)，C(2/5, 4√6/5)
  have hAB : dist (!₂[0, 0] : Plane) !₂[2, 0] = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    norm_num
  have hAC : dist (!₂[0, 0] : Plane) !₂[2 / 5, 4 * √6 / 5] = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 16 / 25 * h6
  refine ⟨!₂[0, 0], !₂[2, 0], !₂[2 / 5, 4 * √6 / 5], ?_, hAB, hAC, ?_⟩
  · rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_two]
    simp
  · have h := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two
      !₂[0, 0] !₂[2, 0] !₂[2 / 5, 4 * √6 / 5]
    rw [hAB, hAC] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith

/-- 内積の値：|AB→|² = |AC→|² = 4，AB→ · AC→ = 2 · 2 · 1/5 = 4/5。 -/
theorem inner_values {A B C : Plane} (hT : Triangle A B C) :
    ‖B - A‖ ^ 2 = 4 ∧ ‖C - A‖ ^ 2 = 4 ∧ inner ℝ (B - A) (C - A) = 4 / 5 := by
  obtain ⟨-, hB, hC, hcos⟩ := hT
  rw [dist_comm, dist_eq_norm] at hB hC
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - A) (C - A)
  rw [← vsub_eq_sub, ← vsub_eq_sub, ← EuclideanGeometry.angle, hcos, vsub_eq_sub, vsub_eq_sub,
    hB, hC] at h
  rw [hB, hC]
  exact ⟨by norm_num, by norm_num, by linarith⟩

/-- 三角形の頂点 B と C は異なる。 -/
theorem B_ne_C {A B C : Plane} (hT : Triangle A B C) : B ≠ C :=
  hT.1.injective.ne (a₁ := 1) (a₂ := 2) (by decide)

/-- AQ→ = (1 - s) AB→ + s AC→ のとき，AQ→ · AB→ = 4 - (16/5)s，AQ→ · AC→ = 4/5 + (16/5)s。 -/
theorem inner_AQ {A B C : Plane} (hT : Triangle A B C) (s : ℝ) :
    inner ℝ (B - A) (AffineMap.lineMap B C s - A) = 4 - 16 / 5 * s ∧
      inner ℝ (C - A) (AffineMap.lineMap B C s - A) = 4 / 5 + 16 / 5 * s := by
  obtain ⟨hB, hC, hBC⟩ := inner_values hT
  have hQ : AffineMap.lineMap B C s - A = (1 - s) • (B - A) + s • (C - A) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [hQ, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm, hB, hC, real_inner_comm, hBC]
  constructor <;> ring

/-- AP→ = t AC→ のとき，AQ→ · BP→ = t(AC→ · AQ→) - AB→ · AQ→。 -/
theorem inner_AQ_BP (A B C Q : Plane) (t : ℝ) :
    inner ℝ (Q - A) (AffineMap.lineMap A C t - B) =
      t * inner ℝ (C - A) (Q - A) - inner ℝ (B - A) (Q - A) := by
  have hP : AffineMap.lineMap A C t - B = t • (C - A) - (B - A) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [hP, inner_sub_right, real_inner_smul_right, real_inner_comm, real_inner_comm (B - A)]

/-- AP→ = t AC→，AQ→ = (1 - s) AB→ + s AC→ のとき，AQ ⊥ BP ⟺ 4(1 + t)s = 5 - t。 -/
theorem inner_eq_zero_iff {A B C : Plane} (hT : Triangle A B C) (s t : ℝ) :
    inner ℝ (AffineMap.lineMap B C s - A) (AffineMap.lineMap A C t - B) = 0 ↔
      4 * (1 + t) * s = 5 - t := by
  rw [inner_AQ_BP, (inner_AQ hT s).1, (inner_AQ hT s).2]
  constructor <;> intro h <;> linarith

/-- AP→ = t AC→（t > 0）のとき，Q は辺 BC を s : (1 - s)（s = (5 - t) / (4(1 + t))）に分ける点。 -/
theorem isQ_iff {A B C Q : Plane} (hT : Triangle A B C) {t : ℝ} (ht : 0 < t) :
    IsQ A B C (AffineMap.lineMap A C t) Q ↔
      Q = AffineMap.lineMap B C ((5 - t) / (4 * (1 + t))) := by
  have h0 : 4 * (1 + t) ≠ 0 := by positivity
  constructor
  · rintro ⟨hQ, h⟩
    obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQ
    have hs : s * (4 * (1 + t)) = 5 - t := by linarith [(inner_eq_zero_iff hT s t).1 h]
    rw [eq_div_of_mul_eq h0 hs]
  · rintro rfl
    exact ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _,
      (inner_eq_zero_iff hT _ t).2 (mul_div_cancel₀ _ h0)⟩

/-- AP→ = t AC→（0 < t < 1）のとき，Q が辺 BC 上にある ⟺ t ≧ 1/5。 -/
theorem mem_segment_iff {A B C : Plane} (hT : Triangle A B C) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    AffineMap.lineMap B C ((5 - t) / (4 * (1 + t))) ∈ segment ℝ B C ↔ 1 / 5 ≤ t := by
  obtain ⟨ht0, ht1⟩ := ht
  have hpos : 0 < 4 * (1 + t) := by positivity
  rw [segment_eq_image_lineMap,
    (AffineMap.lineMap_injective ℝ (B_ne_C hT)).mem_set_image, Set.mem_Icc, div_le_one hpos]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨div_nonneg (by linarith) hpos.le, by linarith⟩

/-- 等分点の位置 t = k/n は 0 < t < 1 を満たす。 -/
theorem div_mem_Ioo {k n : ℕ} (hk : 0 < k) (hkn : k < n) : (k / n : ℝ) ∈ Set.Ioo 0 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨by positivity, (div_lt_one hn).2 (by exact_mod_cast hkn)⟩

/-- 三角形 ABC と等分点 P のとり方によらず，垂線と直線 BC の交点 Q がただ1つ存在する。 -/
theorem existsUnique_isQ {n : ℕ} {A B C P : Plane} (hT : Triangle A B C) (hP : IsP n A C P) :
    ∃! Q, IsQ A B C P Q := by
  obtain ⟨k, hk, hkn, rfl⟩ := hP
  exact ⟨_, (isQ_iff hT (div_mem_Ioo hk hkn).1).2 rfl,
    fun Q hQ ↦ (isQ_iff hT (div_mem_Ioo hk hkn).1).1 hQ⟩

/-- (2) の設定（Q が辺 BC を 2 : 1 に内分する）を満たす配置が存在する。 -/
theorem exists_setting_two_one :
    ∃ n A B C P Q, Setting n A B C P Q ∧ Q = AffineMap.lineMap B C (2 / 3 : ℝ) := by
  -- n = 11 として，A から数えて 7 番目の点を P にとる
  obtain ⟨A, B, C, hT⟩ := exists_triangle
  exact ⟨11, A, B, C, _, _, ⟨hT, ⟨7, by norm_num, by norm_num, rfl⟩,
    AffineMap.lineMap_mem_affineSpan_pair _ _ _,
    (inner_eq_zero_iff hT _ _).2 (by norm_num)⟩, rfl⟩

/-- (1) Q が辺 BC 上にないとき，n として考えられる最小値は 6 である。 -/
theorem part1 :
    IsLeast {n : ℕ | ∃ A B C P Q, Setting n A B C P Q ∧ Q ∉ segment ℝ B C} 6 := by
  constructor
  · -- n = 6 のとき，A に最も近い等分点（t = 1/6 < 1/5）を P にとる
    obtain ⟨A, B, C, hT⟩ := exists_triangle
    have hk := div_mem_Ioo (k := 1) (n := 6) (by norm_num) (by norm_num)
    refine ⟨A, B, C, _, _, ⟨hT, ⟨1, by norm_num, by norm_num, rfl⟩, (isQ_iff hT hk.1).2 rfl⟩, ?_⟩
    rw [mem_segment_iff hT hk]
    norm_num
  · rintro n ⟨A, B, C, P, Q, ⟨hT, ⟨k, hk, hkn, rfl⟩, hQ⟩, hmem⟩
    have ht := div_mem_Ioo hk hkn
    rw [(isQ_iff hT ht.1).1 hQ, mem_segment_iff hT ht, not_le,
      div_lt_div_iff₀ (by exact_mod_cast hk.trans hkn) (by norm_num)] at hmem
    -- k/n < 1/5 と k ≧ 1 から n > 5k ≧ 5
    have : k * 5 < 1 * n := by exact_mod_cast hmem
    omega

/-- (2) Q が辺 BC を 2 : 1 に内分するとき，AB→ · AQ→ = 28/15，AP = 14/11 である。 -/
theorem part2 {n : ℕ} {A B C P Q : Plane} (h : Setting n A B C P Q)
    (hQ : Q = AffineMap.lineMap B C (2 / 3 : ℝ)) :
    inner ℝ (B - A) (Q - A) = 28 / 15 ∧ dist A P = 14 / 11 := by
  obtain ⟨hT, ⟨k, hk, hkn, rfl⟩, -, h⟩ := h
  have ht := (div_mem_Ioo hk hkn).1
  subst hQ
  obtain ⟨h₁, h₂⟩ := inner_AQ hT (2 / 3)
  -- AP→ = t AC→ とおくと，AQ ⊥ BP から t(AC→ · AQ→) = AB→ · AQ→，つまり (44/15)t = 28/15
  rw [inner_AQ_BP, h₁, h₂] at h
  refine ⟨by rw [h₁]; norm_num, ?_⟩
  rw [dist_left_lineMap, hT.2.2.1, Real.norm_of_nonneg ht.le]
  linarith

/-- (3) n が 5 で割って 1 余る数のとき，P をうまくとれば，Q は辺 BC を内分し，辺 BC の長さは
線分 QC の長さの整数倍になる。等分点 P がとれるのは n ≧ 2 のときだけなので（n = 1 では
n - 1 = 0 個），問題文の前提として 2 ≦ n を仮定する。 -/
theorem part3 {n : ℕ} (hn : 2 ≤ n) (hmod : n % 5 = 1) {A B C : Plane} (hT : Triangle A B C) :
    ∃ P Q, IsP n A C P ∧ IsQ A B C P Q ∧ Sbtw ℝ B Q C ∧
      ∃ m : ℤ, dist B C = m * dist Q C := by
  -- n = 5l + 1 とおき，A から数えて l + 1 番目の点を P にとると BC = (n + l + 1) QC
  obtain ⟨l, rfl⟩ : ∃ l, n = 5 * l + 1 := ⟨n / 5, by omega⟩
  have hl : 0 < l := by omega
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have ht := div_mem_Ioo (k := l + 1) (n := 5 * l + 1) (by omega) (by omega)
  have hs : (5 - ((l + 1 : ℕ) / (5 * l + 1 : ℕ) : ℝ)) /
      (4 * (1 + ((l + 1 : ℕ) / (5 * l + 1 : ℕ) : ℝ))) = 1 - 1 / (6 * l + 2) := by
    push_cast
    have h1 : (5 * l + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (6 * l + 2 : ℝ) ≠ 0 := by positivity
    have h3 : (1 + (l + 1) / (5 * l + 1) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hr0 : (0 : ℝ) < 1 / (6 * l + 2) := by positivity
  have hr1 : (1 : ℝ) / (6 * l + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨_, _, ⟨l + 1, by omega, by omega, rfl⟩, (isQ_iff hT ht.1).2 rfl, ?_, 6 * l + 2, ?_⟩
  · rw [hs, sbtw_lineMap_iff]
    exact ⟨B_ne_C hT, by linarith, by linarith⟩
  · rw [hs, dist_lineMap_right, sub_sub_cancel, Real.norm_of_nonneg hr0.le]
    push_cast
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

namespace Alt.Separation

/-- 直線 BC 上の点 Q = (1 - s)B + sC について，AQ→ · BP→ は AB→ · BP→ と AC→ · BP→ を
s : (1 - s) に内分・外分した値になる。 -/
theorem inner_lineMap (A B C P : Plane) (s : ℝ) :
    inner ℝ (AffineMap.lineMap B C s - A) (P - B) =
      (1 - s) * inner ℝ (B - A) (P - B) + s * inner ℝ (C - A) (P - B) := by
  have hQ : AffineMap.lineMap B C s - A = (1 - s) • (B - A) + s • (C - A) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [hQ, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- AP→ = t AC→ のとき，AB→ · BP→ = (4/5)t - 4，AC→ · BP→ = 4t - 4/5。
後者の符号は，B から AC におろした垂線の足（t = 1/5）のどちら側に P があるかで決まる。 -/
theorem inner_BP {A B C : Plane} (hT : Triangle A B C) (t : ℝ) :
    inner ℝ (B - A) (AffineMap.lineMap A C t - B) = 4 / 5 * t - 4 ∧
      inner ℝ (C - A) (AffineMap.lineMap A C t - B) = 4 * t - 4 / 5 := by
  obtain ⟨hB, hC, hBC⟩ := inner_values hT
  rw [inner_AQ_BP, inner_AQ_BP, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (B - A) (C - A), hB, hC, hBC]
  exact ⟨by ring, by ring⟩

/-- P が B から AC におろした垂線の足より C の側（足を含む）にあれば，A を通り BP に垂直な直線は
B と C を分け（C を通る場合を含む），Q は辺 BC 上にある。 -/
theorem mem_segment {A B C Q : Plane} (hT : Triangle A B C) {t : ℝ} (ht : 1 / 5 ≤ t)
    (ht1 : t < 1) (hQ : IsQ A B C (AffineMap.lineMap A C t) Q) : Q ∈ segment ℝ B C := by
  obtain ⟨hQ, h⟩ := hQ
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQ
  rw [inner_lineMap, (inner_BP hT t).1, (inner_BP hT t).2] at h
  rw [segment_eq_image_lineMap]
  refine ⟨s, ⟨?_, ?_⟩, rfl⟩
  · by_contra! hs
    nlinarith
  · by_contra! hs
    nlinarith

/-- P が B から AC におろした垂線の足より A の側にあれば，A を通り BP に垂直な直線に関して
B と C は同じ側にあり，Q は辺 BC 上にない。 -/
theorem notMem_segment {A B C Q : Plane} (hT : Triangle A B C) {t : ℝ} (ht : t < 1 / 5)
    (hQ : IsQ A B C (AffineMap.lineMap A C t) Q) : Q ∉ segment ℝ B C := by
  rw [segment_eq_image_lineMap]
  rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
  have h := hQ.2
  rw [inner_lineMap, (inner_BP hT t).1, (inner_BP hT t).2] at h
  nlinarith

/-- (1) 別解（垂線が B と C を分けるか）：Q が辺 BC 上にないとき，n として考えられる最小値は
6 である。 -/
theorem part1 :
    IsLeast {n : ℕ | ∃ A B C P Q, Setting n A B C P Q ∧ Q ∉ segment ℝ B C} 6 := by
  constructor
  · obtain ⟨A, B, C, hT⟩ := exists_triangle
    have hP : IsP 6 A C (AffineMap.lineMap A C ((1 : ℕ) / (6 : ℕ) : ℝ)) :=
      ⟨1, by norm_num, by norm_num, rfl⟩
    obtain ⟨Q, hQ, -⟩ := existsUnique_isQ hT hP
    exact ⟨A, B, C, _, Q, ⟨hT, hP, hQ⟩, notMem_segment hT (by norm_num) hQ⟩
  · rintro n ⟨A, B, C, P, Q, ⟨hT, ⟨k, hk, hkn, rfl⟩, hQ⟩, hmem⟩
    by_contra! hn
    -- n ≦ 5 なら k/n ≧ 1/5
    refine hmem (mem_segment hT ?_ (div_mem_Ioo hk hkn).2 hQ)
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hk.trans hkn)]
    have : 1 * n ≤ k * 5 := by omega
    exact_mod_cast this

end Alt.Separation

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem02
