module

public import Mathlib
import NyushiMath.Lib.Sphere

/-!
# 球面上の内積の和と円（東北大学 2026年度入試 後期 理系 第1問 (2)(3)・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/SphereDotProducts/README.md)

理系 (2)(3) が文系と共通。理系 (1) は `NyushiMath.Tohoku.Y2026.LateScience.Problem01` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.SphereDotProducts

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 球面 S：原点 O を中心とする半径 1 の球面。 -/
noncomputable def S : Set Space := Metric.sphere 0 1

/-- 点 A(1, 0, 0)，B(0, 1, 0)，C(0, 0, 1)。 -/
def A : Space := !₂[1, 0, 0]
@[inherit_doc A] def B : Space := !₂[0, 1, 0]
@[inherit_doc A] def C : Space := !₂[0, 0, 1]

/-- 点 D(1, 2, 3)。 -/
def D : Space := !₂[1, 2, 3]

/-- 内積の和 w = AP→·BP→ + BP→·CP→ + CP→·AP→。 -/
noncomputable def w (P : Space) : ℝ :=
  inner ℝ (P - A) (P - B) + inner ℝ (P - B) (P - C) + inner ℝ (P - C) (P - A)

/-- 球面 S 上の点 P で w = 1 を満たすもの全体（(2) の円）。 -/
noncomputable def wCircle : Set Space := {P | P ∈ S ∧ w P = 1}

/-- P に対する |PD→|²。 -/
noncomputable def pdSq (P : Space) : ℝ := ‖D - P‖ ^ 2

/-- (3) の対象：P が (2) の円周上を動くとき |PD→|² を最大にする点 P 全体。 -/
def pdSqMaximizers : Set Space := {P | P ∈ wCircle ∧ IsGreatest (pdSq '' wCircle) (pdSq P)}

/-- (3) の対象：P が (2) の円周上を動くとき |PD→|² を最小にする点 P 全体。 -/
def pdSqMinimizers : Set Space := {P | P ∈ wCircle ∧ IsLeast (pdSq '' wCircle) (pdSq P)}

/-! ### w と球面 S の座標での表示 -/

/-- P(x, y, z) とおくと，w = 3(x² + y² + z²) - 2(x + y + z)。 -/
theorem w_eq_coord (P : Space) :
    w P = 3 * (P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2) - 2 * (P 0 + P 1 + P 2) := by
  simp [w, A, B, C, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- P(x, y, z) が球面 S 上にあることは x² + y² + z² = 1 と同値。 -/
theorem mem_S_iff_coord (P : Space) : P ∈ S ↔ P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 := by
  rw [S, NyushiMath.mem_sphere_zero_iff_fin_three zero_le_one, one_pow]

/-- |OP| = 1 を代入すると，球面 S 上の点 P(x, y, z) で w = 3 - 2(x + y + z)。 -/
theorem w_eq_of_mem_S {P : Space} (hP : P ∈ S) : w P = 3 - 2 * (P 0 + P 1 + P 2) := by
  rw [w_eq_coord, (mem_S_iff_coord P).1 hP]
  ring

/-- 球面 S 上の点 P で，w = 3 - 2 (1, 1, 1)·OP→（内積での表示）。 -/
theorem w_eq_inner_of_mem_S {P : Space} (hP : P ∈ S) :
    w P = 3 - 2 * inner ℝ (!₂[1, 1, 1] : Space) P := by
  rw [w_eq_of_mem_S hP]
  simp [PiLp.inner_apply, Fin.sum_univ_three]

/-! ### (2) -/

/-- 球面 S 上の点 P(x, y, z) で，w = 1 は x + y + z = 1 と同値。 -/
theorem w_eq_one_iff {P : Space} (hP : P ∈ S) : w P = 1 ↔ P 0 + P 1 + P 2 = 1 := by
  rw [w_eq_of_mem_S hP]
  constructor <;> intro h <;> linarith

/-- P(x, y, z) が (2) の円の上にあることは，x² + y² + z² = 1 かつ x + y + z = 1 と同値。 -/
theorem mem_wCircle_iff_coord (P : Space) :
    P ∈ wCircle ↔ P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 ∧ P 0 + P 1 + P 2 = 1 := by
  constructor
  · rintro ⟨hS, hw⟩
    exact ⟨(mem_S_iff_coord P).1 hS, (w_eq_one_iff hS).1 hw⟩
  · rintro ⟨hS, hw⟩
    have hS' := (mem_S_iff_coord P).2 hS
    exact ⟨hS', (w_eq_one_iff hS').2 hw⟩

/-- 点 G(1/3, 1/3, 1/3) を通り (1, 1, 1) に垂直な平面は，平面 x + y + z = 1 である。 -/
theorem mem_plane_iff (X : Space) :
    X ∈ AffineSubspace.mk' (!₂[1 / 3, 1 / 3, 1 / 3] : Space) (ℝ ∙ (!₂[1, 1, 1] : Space))ᗮ ↔
      X 0 + X 1 + X 2 = 1 := by
  have h : inner ℝ (!₂[1, 1, 1] : Space) (X - !₂[1 / 3, 1 / 3, 1 / 3]) = X 0 + X 1 + X 2 - 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right, h,
    sub_eq_zero]

/-- (1, 1, 1) に垂直なベクトル全体は 2 次元（平面の方向）。 -/
theorem finrank_orthogonal_one_one_one :
    Module.finrank ℝ (ℝ ∙ (!₂[1, 1, 1] : Space))ᗮ = 2 := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  refine Submodule.finrank_orthogonal_span_singleton ?_
  intro h
  have := congrArg (· 0) h
  simp at this

/-- 平面 x + y + z = 1 上の点 X について，GX² = OX² - OG² = |OX→|² - 1/3（三平方の定理）。 -/
theorem dist_center_sq {X : Space} (hX : X 0 + X 1 + X 2 = 1) :
    dist X !₂[1 / 3, 1 / 3, 1 / 3] ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1 / 3 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]
  simp
  linear_combination (-2 / 3 : ℝ) * hX

/-- (2) 球面 S 上の点 P で w = 1 を満たすもの全体は，ある平面上の，
中心 (1/3, 1/3, 1/3)，半径 √(2/3) の円である。 -/
theorem part2 :
    ∃ H : AffineSubspace ℝ Space, Module.finrank ℝ H.direction = 2 ∧
      !₂[1 / 3, 1 / 3, 1 / 3] ∈ H ∧
      wCircle = {X | X ∈ H ∧ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3)} := by
  refine ⟨AffineSubspace.mk' !₂[1 / 3, 1 / 3, 1 / 3] (ℝ ∙ (!₂[1, 1, 1] : Space))ᗮ, ?_,
    AffineSubspace.self_mem_mk' _ _, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact finrank_orthogonal_one_one_one
  ext X
  simp only [Set.mem_ofPred_eq, mem_wCircle_iff_coord, mem_plane_iff]
  rw [eq_comm (a := dist _ _), Real.sqrt_eq_iff_eq_sq (by norm_num) dist_nonneg]
  constructor
  · rintro ⟨hS, hX⟩
    refine ⟨hX, ?_⟩
    rw [dist_center_sq hX, hS]
    norm_num
  · rintro ⟨hX, hd⟩
    refine ⟨?_, hX⟩
    rw [dist_center_sq hX] at hd
    linarith

/-! ### (3)

円の中心を G(1/3, 1/3, 1/3)，u→ = GP→，v→ = (-1, 0, 1) とおく。 -/

/-- 円周上の点 P で |GP→|² = 2/3（半径の 2 乗）。 -/
theorem norm_sub_center_sq {P : Space} (hP : P ∈ wCircle) :
    ‖P - !₂[1 / 3, 1 / 3, 1 / 3]‖ ^ 2 = 2 / 3 := by
  obtain ⟨hS, hX⟩ := (mem_wCircle_iff_coord P).1 hP
  rw [← dist_eq_norm, dist_center_sq hX, hS]
  norm_num

/-- |v→|² = 2。 -/
theorem norm_v_sq : ‖(!₂[-1, 0, 1] : Space)‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num

/-- 円周上の点 P で，|PD→|² = |GD→ - u→|² = 11 - 2 u→·v→
（GD→ = (5/3)(1, 1, 1) + v→ で，u→ は (1, 1, 1) に垂直）。 -/
theorem pdSq_eq_of_mem_wCircle {P : Space} (hP : P ∈ wCircle) :
    pdSq P = 11 - 2 * inner ℝ (P - !₂[1 / 3, 1 / 3, 1 / 3]) (!₂[-1, 0, 1] : Space) := by
  obtain ⟨hS, hX⟩ := (mem_wCircle_iff_coord P).1 hP
  rw [pdSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [D, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination hS - 4 * hX

/-- 円周上の点 P で，(u→·v→)² ≤ |u→|²|v→|² = 4/3（コーシー・シュワルツの不等式）。 -/
theorem inner_sq_le {P : Space} (hP : P ∈ wCircle) :
    inner ℝ (P - !₂[1 / 3, 1 / 3, 1 / 3]) (!₂[-1, 0, 1] : Space) ^ 2 ≤ 4 / 3 := by
  have h := real_inner_mul_inner_self_le (P - !₂[1 / 3, 1 / 3, 1 / 3]) (!₂[-1, 0, 1] : Space)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sub_center_sq hP,
    norm_v_sq] at h
  nlinarith

/-- 円周上の点 P で，11 - 4/√3 ≤ |PD→|² ≤ 11 + 4/√3。 -/
theorem pdSq_mem_Icc {P : Space} (hP : P ∈ wCircle) :
    11 - 4 / √3 ≤ pdSq P ∧ pdSq P ≤ 11 + 4 / √3 := by
  have h := inner_sq_le hP
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [pdSq_eq_of_mem_wCircle hP]
  set t := inner ℝ (P - !₂[1 / 3, 1 / 3, 1 / 3]) (!₂[-1, 0, 1] : Space)
  have ht : |t| ≤ 2 / √3 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [div_pow, h3']
    linarith
  rw [abs_le] at ht
  have h4 : 4 / √3 = 2 * (2 / √3) := by ring
  constructor <;> linarith

/-- 円周上の点 P で，k² = 1/3 かつ u→·v→ = 2k ならば u→ = k v→（コーシー・シュワルツの不等式の
等号成立）。|u→ - k v→|² = |u→|² - 2k u→·v→ + k²|v→|² = 2/3 - 4k² + 2k² = 0 による。 -/
theorem sub_center_eq_smul {P : Space} (hP : P ∈ wCircle) {k : ℝ} (hk : k ^ 2 = 1 / 3)
    (h : inner ℝ (P - !₂[1 / 3, 1 / 3, 1 / 3]) (!₂[-1, 0, 1] : Space) = 2 * k) :
    P - !₂[1 / 3, 1 / 3, 1 / 3] = k • (!₂[-1, 0, 1] : Space) := by
  have h0 : ‖P - !₂[1 / 3, 1 / 3, 1 / 3] - k • (!₂[-1, 0, 1] : Space)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, h, norm_smul, mul_pow, norm_v_sq,
      norm_sub_center_sq hP, Real.norm_eq_abs, sq_abs]
    linear_combination (-2 : ℝ) * hk
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- k² = 1/3 のとき，G + k v→ = (1/3 - k, 1/3, 1/3 + k) は円周上にある。 -/
theorem center_add_smul_mem {k : ℝ} (hk : k ^ 2 = 1 / 3) :
    !₂[1 / 3, 1 / 3, 1 / 3] + k • (!₂[-1, 0, 1] : Space) ∈ wCircle := by
  rw [mem_wCircle_iff_coord]
  simp
  constructor
  · linear_combination 2 * hk
  · ring

/-- 点 G + k v→ で，|PD→|² = 11 - 2 u→·v→ = 11 - 4k。 -/
theorem pdSq_center_add_smul {k : ℝ} (hk : k ^ 2 = 1 / 3) :
    pdSq (!₂[1 / 3, 1 / 3, 1 / 3] + k • (!₂[-1, 0, 1] : Space)) = 11 - 4 * k := by
  rw [pdSq_eq_of_mem_wCircle (center_add_smul_mem hk), add_sub_cancel_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_v_sq]
  ring

/-- (3) |PD→|² の最大値は 11 + 4/√3 で，それを与える点は P(1/3 + 1/√3, 1/3, 1/3 - 1/√3)。
最小値は 11 - 4/√3 で，それを与える点は P(1/3 - 1/√3, 1/3, 1/3 + 1/√3)。 -/
theorem part3 :
    IsGreatest (pdSq '' wCircle) (11 + 4 / √3) ∧
      pdSqMaximizers = {!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3]} ∧
      IsLeast (pdSq '' wCircle) (11 - 4 / √3) ∧
      pdSqMinimizers = {!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3]} := by
  have hk : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk' : (-(1 / √3)) ^ 2 = 1 / 3 := by rw [neg_sq, hk]
  have hmax : (!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3] : Space) =
      !₂[1 / 3, 1 / 3, 1 / 3] + (-(1 / √3)) • (!₂[-1, 0, 1] : Space) := by
    ext i
    fin_cases i <;> simp
    ring
  have hmin : (!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3] : Space) =
      !₂[1 / 3, 1 / 3, 1 / 3] + (1 / √3) • (!₂[-1, 0, 1] : Space) := by
    ext i
    fin_cases i <;> simp
    ring
  have hvmax : pdSq !₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3] = 11 + 4 / √3 := by
    rw [hmax, pdSq_center_add_smul hk']
    ring
  have hvmin : pdSq !₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3] = 11 - 4 / √3 := by
    rw [hmin, pdSq_center_add_smul hk]
    ring
  have hG : IsGreatest (pdSq '' wCircle) (11 + 4 / √3) := by
    refine ⟨⟨_, hmax ▸ center_add_smul_mem hk', hvmax⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (pdSq_mem_Icc hP).2
  have hL : IsLeast (pdSq '' wCircle) (11 - 4 / √3) := by
    refine ⟨⟨_, hmin ▸ center_add_smul_mem hk, hvmin⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (pdSq_mem_Icc hP).1
  refine ⟨hG, ?_, hL, ?_⟩
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨hmax ▸ center_add_smul_mem hk', hvmax ▸ hG⟩, ?_⟩
    rintro P ⟨hP, hPG⟩
    have hv := hPG.unique hG
    rw [pdSq_eq_of_mem_wCircle hP] at hv
    have hu := sub_center_eq_smul hP hk' (by linear_combination (-1 / 2 : ℝ) * hv)
    rw [hmax, ← hu, add_sub_cancel]
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨hmin ▸ center_add_smul_mem hk, hvmin ▸ hL⟩, ?_⟩
    rintro P ⟨hP, hPL⟩
    have hv := hPL.unique hL
    rw [pdSq_eq_of_mem_wCircle hP] at hv
    have hu := sub_center_eq_smul hP hk (by linear_combination (-1 / 2 : ℝ) * hv)
    rw [hmin, ← hu, add_sub_cancel]

namespace Alt.Projection

/-! ### (3) 別解（D の平面への正射影）

円の中心を G(1/3, 1/3, 1/3)，D から平面 x + y + z = 1 に下ろした垂線の足を D'(-2/3, 1/3, 4/3) とする。 -/

/-- 円周上の点 P で，|PD→|² = |PD'→|² + DD'² = |PD'→|² + 25/3（三平方の定理）。 -/
theorem pdSq_eq_norm_sq_add {P : Space} (hP : P ∈ wCircle) :
    pdSq P = ‖P - !₂[-2 / 3, 1 / 3, 4 / 3]‖ ^ 2 + 25 / 3 := by
  obtain ⟨-, hX⟩ := (mem_wCircle_iff_coord P).1 hP
  rw [pdSq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp [D]
  linear_combination (-10 / 3 : ℝ) * hX

/-- |GD'→| = √2。 -/
theorem norm_center_sub_foot :
    ‖(!₂[1 / 3, 1 / 3, 1 / 3] : Space) - !₂[-2 / 3, 1 / 3, 4 / 3]‖ = √2 := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num

/-- 円周上の点 P で，|GP→| = √(2/3)（円の半径）。 -/
theorem norm_sub_center {P : Space} (hP : P ∈ wCircle) :
    ‖P - !₂[1 / 3, 1 / 3, 1 / 3]‖ = √(2 / 3) := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _), norm_sub_center_sq hP]

/-- 円周上の点 P で，|PD'→| ≤ |PG→| + |GD'→| = √(2/3) + √2（三角不等式）。 -/
theorem norm_sub_foot_le {P : Space} (hP : P ∈ wCircle) :
    ‖P - !₂[-2 / 3, 1 / 3, 4 / 3]‖ ≤ √(2 / 3) + √2 := by
  rw [← norm_sub_center hP, ← norm_center_sub_foot]
  convert norm_add_le (P - !₂[1 / 3, 1 / 3, 1 / 3])
    ((!₂[1 / 3, 1 / 3, 1 / 3] : Space) - !₂[-2 / 3, 1 / 3, 4 / 3]) using 2
  abel

/-- 円周上の点 P で，|PD'→| ≥ |GD'→| - |GP→| = √2 - √(2/3)（三角不等式）。 -/
theorem le_norm_sub_foot {P : Space} (hP : P ∈ wCircle) :
    √2 - √(2 / 3) ≤ ‖P - !₂[-2 / 3, 1 / 3, 4 / 3]‖ := by
  rw [← norm_sub_center hP, ← norm_center_sub_foot, norm_sub_rev P]
  have := norm_add_le ((!₂[1 / 3, 1 / 3, 1 / 3] : Space) - P) (P - !₂[-2 / 3, 1 / 3, 4 / 3])
  rw [sub_add_sub_cancel] at this
  linarith

/-- √(2/3) = √2/√3。 -/
theorem sqrt_two_div_three : √(2 / 3) = √2 / √3 := Real.sqrt_div' 2 (by norm_num)

/-- (√2 + √(2/3))² + 25/3 = 11 + 4/√3。 -/
theorem sq_add_add : (√2 + √(2 / 3)) ^ 2 + 25 / 3 = 11 + 4 / √3 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  rw [sqrt_two_div_three]
  field_simp
  linear_combination (6 * √3 + 3 * √3 ^ 2 + 3) * h2 - 2 * h3

/-- (√2 - √(2/3))² + 25/3 = 11 - 4/√3。 -/
theorem sq_sub_add : (√2 - √(2 / 3)) ^ 2 + 25 / 3 = 11 - 4 / √3 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  rw [sqrt_two_div_three]
  field_simp
  linear_combination (-6 * √3 + 3 * √3 ^ 2 + 3) * h2 - 2 * h3

/-- √(2/3) ≤ √2。 -/
theorem sqrt_two_div_three_le : √(2 / 3) ≤ √2 := Real.sqrt_le_sqrt (by norm_num)

/-- 円周上の点 P で，11 - 4/√3 ≤ |PD→|² ≤ 11 + 4/√3。 -/
theorem pdSq_mem_Icc {P : Space} (hP : P ∈ wCircle) :
    11 - 4 / √3 ≤ pdSq P ∧ pdSq P ≤ 11 + 4 / √3 := by
  have h1 := norm_sub_foot_le hP
  have h2 := le_norm_sub_foot hP
  have h0 : 0 ≤ √2 - √(2 / 3) := sub_nonneg.2 sqrt_two_div_three_le
  rw [pdSq_eq_norm_sq_add hP, ← sq_add_add, ← sq_sub_add, add_comm (√2) (√(2 / 3))]
  constructor
  · gcongr
  · gcongr

/-- 円周上の点 P で |PD→|² が最大値 11 + 4/√3 をとるのは，|PD'→| = |PG→| + |GD'→|，つまり
PG→ と GD'→ が同じ向きのときで，P(1/3 + 1/√3, 1/3, 1/3 - 1/√3) に限る。 -/
theorem eq_of_pdSq_eq_max {P : Space} (hP : P ∈ wCircle) (h : pdSq P = 11 + 4 / √3) :
    P = !₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3] := by
  have hd : ‖P - !₂[-2 / 3, 1 / 3, 4 / 3]‖ = √(2 / 3) + √2 := by
    rw [pdSq_eq_norm_sq_add hP, ← sq_add_add, add_comm (√2)] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by linarith)
  have hray : SameRay ℝ (P - !₂[1 / 3, 1 / 3, 1 / 3])
      ((!₂[1 / 3, 1 / 3, 1 / 3] : Space) - !₂[-2 / 3, 1 / 3, 4 / 3]) := by
    rw [sameRay_iff_norm_add, sub_add_sub_cancel, hd, norm_sub_center hP, norm_center_sub_foot]
  rw [sameRay_iff_norm_smul_eq, norm_sub_center hP, norm_center_sub_foot,
    sqrt_two_div_three] at hray
  have h2 : √2 ≠ 0 := by positivity
  have hray' : (1 / √3) • ((!₂[1 / 3, 1 / 3, 1 / 3] : Space) - !₂[-2 / 3, 1 / 3, 4 / 3]) =
      P - !₂[1 / 3, 1 / 3, 1 / 3] := by
    apply smul_right_injective Space h2
    dsimp only
    rw [smul_smul]
    convert hray using 2
    ring
  ext i
  have hi := congrArg (· i) hray'
  fin_cases i <;> simp at hi ⊢ <;> linarith

/-- 円周上の点 P で |PD→|² が最小値 11 - 4/√3 をとるのは，|GD'→| = |GP→| + |PD'→|，つまり
GP→ と PD'→ が同じ向きのときで，P(1/3 - 1/√3, 1/3, 1/3 + 1/√3) に限る。 -/
theorem eq_of_pdSq_eq_min {P : Space} (hP : P ∈ wCircle) (h : pdSq P = 11 - 4 / √3) :
    P = !₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3] := by
  have h0 : 0 ≤ √2 - √(2 / 3) := sub_nonneg.2 sqrt_two_div_three_le
  have hd : ‖P - !₂[-2 / 3, 1 / 3, 4 / 3]‖ = √2 - √(2 / 3) := by
    rw [pdSq_eq_norm_sq_add hP, ← sq_sub_add] at h
    exact (sq_eq_sq₀ (norm_nonneg _) h0).1 (by linarith)
  have hray : SameRay ℝ ((!₂[1 / 3, 1 / 3, 1 / 3] : Space) - P)
      (P - !₂[-2 / 3, 1 / 3, 4 / 3]) := by
    rw [sameRay_iff_norm_add, sub_add_sub_cancel, hd,
      norm_sub_rev (!₂[1 / 3, 1 / 3, 1 / 3] : Space) P, norm_sub_center hP, norm_center_sub_foot]
    ring
  rw [sameRay_iff_norm_smul_eq, hd, norm_sub_rev (!₂[1 / 3, 1 / 3, 1 / 3] : Space) P,
    norm_sub_center hP, sqrt_two_div_three] at hray
  have h2 : √2 ≠ 0 := by positivity
  have hray' : (1 / √3) • (P - !₂[-2 / 3, 1 / 3, 4 / 3]) =
      (1 - 1 / √3) • ((!₂[1 / 3, 1 / 3, 1 / 3] : Space) - P) := by
    apply smul_right_injective Space h2
    dsimp only
    rw [smul_smul, smul_smul]
    convert hray using 2 <;> ring
  ext i
  have hi := congrArg (· i) hray'
  fin_cases i <;> simp at hi ⊢ <;> linarith

/-- (3) 別解（D の平面への正射影）：|PD→|² の最大値は 11 + 4/√3 で，それを与える点は
P(1/3 + 1/√3, 1/3, 1/3 - 1/√3)。最小値は 11 - 4/√3 で，それを与える点は
P(1/3 - 1/√3, 1/3, 1/3 + 1/√3)。 -/
theorem part3 :
    IsGreatest (pdSq '' wCircle) (11 + 4 / √3) ∧
      pdSqMaximizers = {!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3]} ∧
      IsLeast (pdSq '' wCircle) (11 - 4 / √3) ∧
      pdSqMinimizers = {!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3]} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, h3]; norm_num
  have hmax : (!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3] : Space) ∈ wCircle := by
    rw [mem_wCircle_iff_coord]
    simp
    constructor
    · linear_combination 2 * hk
    · ring
  have hmin : (!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3] : Space) ∈ wCircle := by
    rw [mem_wCircle_iff_coord]
    simp
    constructor
    · linear_combination 2 * hk
    · ring
  have hvmax : pdSq !₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3] = 11 + 4 / √3 := by
    rw [pdSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [D]
    linear_combination 2 * hk
  have hvmin : pdSq !₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3] = 11 - 4 / √3 := by
    rw [pdSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [D]
    linear_combination 2 * hk
  have hG : IsGreatest (pdSq '' wCircle) (11 + 4 / √3) := by
    refine ⟨⟨_, hmax, hvmax⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (pdSq_mem_Icc hP).2
  have hL : IsLeast (pdSq '' wCircle) (11 - 4 / √3) := by
    refine ⟨⟨_, hmin, hvmin⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (pdSq_mem_Icc hP).1
  refine ⟨hG, ?_, hL, ?_⟩
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨hmax, hvmax ▸ hG⟩, ?_⟩
    rintro P ⟨hP, hPG⟩
    exact eq_of_pdSq_eq_max hP (hPG.unique hG)
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨hmin, hvmin ▸ hL⟩, ?_⟩
    rintro P ⟨hP, hPL⟩
    exact eq_of_pdSq_eq_min hP (hPL.unique hL)

end Alt.Projection

namespace Alt.Circumcircle

/-! ### (2) 別解（△ABC の外接円）

平面 x + y + z = 1 は A，B，C を通るので，球面 S との交わりの円は A，B，C を通り，
△ABC の外接円になる。 -/

/-- A，B，C は一直線上にない（アフィン独立。3 つとも基本ベクトルなので 1 次独立）。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  have h : LinearIndependent ℝ ![A, B, C] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (· 0) hg
    have h1 := congrArg (· 1) hg
    have h2 := congrArg (· 2) hg
    simp [Fin.sum_univ_three, A, B, C] at h0 h1 h2
    fin_cases i <;> simp [h0, h1, h2]
  exact h.affineIndependent

/-- 平面 ABC は平面 x + y + z = 1 である。 -/
theorem mem_affineSpan_iff (X : Space) :
    X ∈ affineSpan ℝ (Set.range ![A, B, C]) ↔ X 0 + X 1 + X 2 = 1 := by
  constructor
  · intro hX
    rw [← mem_plane_iff]
    refine affineSpan_le.2 ?_ hX
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_plane_iff]
    fin_cases i <;> simp [A, B, C]
  · intro hX
    have hmem : ∀ i, ![A, B, C] i ∈ affineSpan ℝ (Set.range ![A, B, C]) :=
      fun i => mem_affineSpan ℝ (Set.mem_range_self i)
    have hXeq : X = (X 1 • (B - A) + X 2 • (C - A)) +ᵥ A := by
      ext i
      fin_cases i <;> simp [A, B, C]
      linarith
    rw [hXeq]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (hmem 0)
    rw [direction_affineSpan]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0)))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (Set.mem_range_self 2) (Set.mem_range_self 0)))

/-- △ABC の重心 G(1/3, 1/3, 1/3) は平面 ABC 上にある。 -/
theorem center_mem_affineSpan :
    (!₂[1 / 3, 1 / 3, 1 / 3] : Space) ∈ affineSpan ℝ (Set.range ![A, B, C]) := by
  rw [mem_affineSpan_iff]
  norm_num

/-- G から A，B，C までの距離はいずれも √(2/3)（△ABC は 1 辺 √2 の正三角形で，重心 G は外心）。 -/
theorem dist_vertex_center (i : Fin 3) :
    dist (![A, B, C] i) !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3) := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) dist_nonneg, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_three]
  fin_cases i <;> simp [A, B, C, Real.dist_eq] <;> norm_num

/-- A，B，C は球面 S 上にある。 -/
theorem vertex_mem_S (i : Fin 3) : ![A, B, C] i ∈ S := by
  rw [mem_S_iff_coord]
  fin_cases i <;> simp [A, B, C]

/-- 平面 ABC 上の点 X について，OX² = QX² + OQ²（Q は O から平面 ABC に下ろした垂線の足。
三平方の定理）。 -/
theorem dist_sq_eq_add {X : Space} (hX : X ∈ affineSpan ℝ (Set.range ![A, B, C])) :
    dist X 0 ^ 2 =
      dist X (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (Set.range ![A, B, C])) 0) ^ 2 +
        dist (0 : Space)
          (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (Set.range ![A, B, C])) 0) ^ 2 := by
  simp only [sq]
  exact EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
    _ hX

/-- 球面 S と平面 ABC の交わりの円の中心 Q（O から平面 ABC に下ろした垂線の足）は，
A，B，C から等距離にあるので △ABC の外心で，G に一致する。 -/
theorem orthogonalProjection_eq_center :
    (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (Set.range ![A, B, C])) (0 : Space) :
      Space) = !₂[1 / 3, 1 / 3, 1 / 3] := by
  set T : Affine.Simplex ℝ Space 2 := ⟨![A, B, C], affineIndependent_ABC⟩
  set Q := (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (Set.range ![A, B, C]))
    (0 : Space) : Space)
  have hQ : Q = T.circumcenter := by
    refine T.eq_circumcenter_of_dist_eq (EuclideanGeometry.orthogonalProjection_mem _)
      (r := √(1 - dist (0 : Space) Q ^ 2)) fun i => ?_
    have h := dist_sq_eq_add (mem_affineSpan ℝ (Set.mem_range_self i))
    have hS := vertex_mem_S i
    rw [S, Metric.mem_sphere] at hS
    rw [hS] at h
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by nlinarith) dist_nonneg]
    change _ = dist (![A, B, C] i) Q ^ 2
    linarith
  have hG : (!₂[1 / 3, 1 / 3, 1 / 3] : Space) = T.circumcenter :=
    T.eq_circumcenter_of_dist_eq center_mem_affineSpan dist_vertex_center
  rw [hQ, hG]

/-- 平面 ABC 上の点 X について，X が球面 S 上にあることは GX = √(2/3) と同値
（OX² = GX² + OG² で，X = A とすると OG² = OA² - GA² = 1/3）。 -/
theorem mem_S_iff_dist {X : Space} (hX : X ∈ affineSpan ℝ (Set.range ![A, B, C])) :
    X ∈ S ↔ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3) := by
  have h := dist_sq_eq_add hX
  have hA := dist_sq_eq_add (mem_affineSpan ℝ (Set.mem_range_self 0))
  have hAS := vertex_mem_S 0
  rw [S, Metric.mem_sphere] at hAS
  rw [orthogonalProjection_eq_center] at h hA
  rw [hAS, dist_vertex_center] at hA
  rw [Real.sq_sqrt (by norm_num)] at hA
  rw [S, Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num), ← sq_eq_sq₀ dist_nonneg zero_le_one]
  constructor <;> intro h1 <;> linarith

/-- (2) 別解（△ABC の外接円）：球面 S 上の点 P で w = 1 を満たすもの全体は，ある平面上の，
中心 (1/3, 1/3, 1/3)，半径 √(2/3) の円である。 -/
theorem part2 :
    ∃ H : AffineSubspace ℝ Space, Module.finrank ℝ H.direction = 2 ∧
      !₂[1 / 3, 1 / 3, 1 / 3] ∈ H ∧
      wCircle = {X | X ∈ H ∧ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3)} := by
  refine ⟨affineSpan ℝ (Set.range ![A, B, C]), ?_, center_mem_affineSpan, ?_⟩
  · rw [direction_affineSpan]
    exact affineIndependent_ABC.finrank_vectorSpan (by simp)
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, hw⟩
    have hX := (mem_affineSpan_iff X).2 ((w_eq_one_iff hS).1 hw)
    exact ⟨hX, (mem_S_iff_dist hX).1 hS⟩
  · rintro ⟨hX, hd⟩
    have hS := (mem_S_iff_dist hX).2 hd
    exact ⟨hS, (w_eq_one_iff hS).2 ((mem_affineSpan_iff X).1 hX)⟩

end Alt.Circumcircle

end NyushiMath.Tohoku.Y2026.Common.SphereDotProducts
