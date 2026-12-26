module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Vector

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
  simp [w, A, B, C, NyushiMath.inner_eq_fin_three]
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
  simp [NyushiMath.inner_eq_fin_three]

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
  rw [NyushiMath.mem_mk'_orthogonal_singleton_iff_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul]
  constructor <;> intro h <;> linarith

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
  rw [NyushiMath.dist_sq_eq_fin_three]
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
  rw [NyushiMath.norm_sq_eq_fin_three]
  norm_num

/-- 円周上の点 P で，|PD→|² = |GD→ - u→|² = 11 - 2 u→·v→
（GD→ = (5/3)(1, 1, 1) + v→ で，u→ は (1, 1, 1) に垂直）。 -/
theorem pdSq_eq_of_mem_wCircle {P : Space} (hP : P ∈ wCircle) :
    pdSq P = 11 - 2 * inner ℝ (P - !₂[1 / 3, 1 / 3, 1 / 3]) (!₂[-1, 0, 1] : Space) := by
  obtain ⟨hS, hX⟩ := (mem_wCircle_iff_coord P).1 hP
  rw [pdSq, NyushiMath.norm_sq_eq_fin_three]
  simp [D, NyushiMath.inner_eq_fin_three]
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
  have hG := NyushiMath.isGreatest_and_sep_eq_singleton_of_le (hmax ▸ center_add_smul_mem hk')
    hvmax (fun _ hP ↦ (pdSq_mem_Icc hP).2) fun P hP hv ↦ by
      rw [pdSq_eq_of_mem_wCircle hP] at hv
      have hu := sub_center_eq_smul hP hk' (by linear_combination (-1 / 2 : ℝ) * hv)
      rw [hmax, ← hu, add_sub_cancel]
  have hL := NyushiMath.isLeast_and_sep_eq_singleton_of_le (hmin ▸ center_add_smul_mem hk)
    hvmin (fun _ hP ↦ (pdSq_mem_Icc hP).1) fun P hP hv ↦ by
      rw [pdSq_eq_of_mem_wCircle hP] at hv
      have hu := sub_center_eq_smul hP hk (by linear_combination (-1 / 2 : ℝ) * hv)
      rw [hmin, ← hu, add_sub_cancel]
  exact ⟨hG.1, hG.2, hL.1, hL.2⟩

namespace Alt.Projection

/-! ### (3) 別解（D の平面への正射影）

円の中心を G(1/3, 1/3, 1/3)，D から平面 x + y + z = 1 に下ろした垂線の足を D'(-2/3, 1/3, 4/3) とする。 -/

/-- 円周上の点 P で，|PD→|² = |PD'→|² + DD'² = |PD'→|² + 25/3（三平方の定理）。 -/
theorem pdSq_eq_norm_sq_add {P : Space} (hP : P ∈ wCircle) :
    pdSq P = ‖P - !₂[-2 / 3, 1 / 3, 4 / 3]‖ ^ 2 + 25 / 3 := by
  obtain ⟨-, hX⟩ := (mem_wCircle_iff_coord P).1 hP
  rw [pdSq, NyushiMath.norm_sq_eq_fin_three, NyushiMath.norm_sq_eq_fin_three]
  simp [D]
  linear_combination (-10 / 3 : ℝ) * hX

/-- |GD'→| = √2。 -/
theorem norm_center_sub_foot :
    ‖(!₂[1 / 3, 1 / 3, 1 / 3] : Space) - !₂[-2 / 3, 1 / 3, 4 / 3]‖ = √2 := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _),
    NyushiMath.norm_sq_eq_fin_three]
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

/-- 円周上の点 P は G を中心とする半径 √(2/3) の球面上にある。 -/
theorem mem_sphere_center {P : Space} (hP : P ∈ wCircle) :
    P ∈ Metric.sphere !₂[1 / 3, 1 / 3, 1 / 3] √(2 / 3) := by
  rw [Metric.mem_sphere, dist_eq_norm, norm_sub_center hP]

/-- G ≠ D'。 -/
theorem center_ne_foot : (!₂[1 / 3, 1 / 3, 1 / 3] : Space) ≠ !₂[-2 / 3, 1 / 3, 4 / 3] :=
  dist_pos.1 (by rw [dist_eq_norm, norm_center_sub_foot]; positivity)

/-- 円周上の点 P で |PD→|² が最大値 11 + 4/√3 をとるのは，|PD'→| = |PG→| + |GD'→|，つまり
D'，G，P がこの順に一直線上にあるときで，P = G + (1/√3)(G - D') = (1/3 + 1/√3, 1/3, 1/3 - 1/√3)
に限る（円周上の点と定点の距離が最大になる点）。 -/
theorem eq_of_pdSq_eq_max {P : Space} (hP : P ∈ wCircle) (h : pdSq P = 11 + 4 / √3) :
    P = !₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3] := by
  have hG : dist (!₂[1 / 3, 1 / 3, 1 / 3] : Space) !₂[-2 / 3, 1 / 3, 4 / 3] = √2 := by
    rw [dist_eq_norm, norm_center_sub_foot]
  have hd : dist P !₂[-2 / 3, 1 / 3, 4 / 3] = √(2 / 3) + √2 := by
    rw [pdSq_eq_norm_sq_add hP, ← sq_add_add, add_comm (√2)] at h
    rw [dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by linarith)
  have h2 : √2 ≠ 0 := by positivity
  rw [NyushiMath.eq_of_dist_eq_add center_ne_foot (mem_sphere_center hP) (hG ▸ hd), hG,
    sqrt_two_div_three, div_div_cancel_left₀ h2]
  ext i
  fin_cases i <;> simp <;> ring

/-- 円周上の点 P で |PD→|² が最小値 11 - 4/√3 をとるのは，|GD'→| = |GP→| + |PD'→|，つまり
G，P，D' がこの順に一直線上にあるときで，P = G + (1/√3)(D' - G) = (1/3 - 1/√3, 1/3, 1/3 + 1/√3)
に限る（円周上の点と定点の距離が最小になる点）。 -/
theorem eq_of_pdSq_eq_min {P : Space} (hP : P ∈ wCircle) (h : pdSq P = 11 - 4 / √3) :
    P = !₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3] := by
  have hG : dist (!₂[1 / 3, 1 / 3, 1 / 3] : Space) !₂[-2 / 3, 1 / 3, 4 / 3] = √2 := by
    rw [dist_eq_norm, norm_center_sub_foot]
  have h0 : 0 ≤ √2 - √(2 / 3) := sub_nonneg.2 sqrt_two_div_three_le
  have hd : dist P !₂[-2 / 3, 1 / 3, 4 / 3] = |√(2 / 3) - √2| := by
    rw [pdSq_eq_norm_sq_add hP, ← sq_sub_add] at h
    rw [dist_eq_norm, abs_sub_comm, abs_of_nonneg h0]
    exact (sq_eq_sq₀ (norm_nonneg _) h0).1 (by linarith)
  have h2 : √2 ≠ 0 := by positivity
  rw [NyushiMath.eq_of_dist_eq_abs_sub center_ne_foot (mem_sphere_center hP) (hG ▸ hd), hG,
    sqrt_two_div_three, div_div_cancel_left₀ h2]
  ext i
  fin_cases i <;> simp <;> ring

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
    rw [pdSq, NyushiMath.norm_sq_eq_fin_three]
    simp [D]
    linear_combination 2 * hk
  have hvmin : pdSq !₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3] = 11 - 4 / √3 := by
    rw [pdSq, NyushiMath.norm_sq_eq_fin_three]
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

/-- A，B，C は一直線上にない（アフィン独立）：AB→ = (-1, 1, 0)，AC→ = (-1, 0, 1) の外積は 0 でない。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  -- AB→ × AC→ = (1, 1, 1) ≠ 0
  rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_three]
  intro h
  have := congrFun h 0
  simp [cross_apply, A, B, C] at this

/-- 平面 ABC は平面 x + y + z = 1 である。 -/
theorem mem_affineSpan_iff (X : Space) :
    X ∈ affineSpan ℝ (Set.range ![A, B, C]) ↔ X 0 + X 1 + X 2 = 1 := by
  have hr : Set.range ![A, B, C] = {A, B, C} := by
    ext
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  -- A，B，C は x + y + z - 1 = 0 を満たす
  rw [hr, ← SetLike.mem_coe, NyushiMath.affineSpan_eq_setOf_fin_three (a := 1) (b := 1) (c := 1)
    (d := -1) (Or.inl one_ne_zero) affineIndependent_ABC (by norm_num [A]) (by norm_num [B])
    (by norm_num [C]), Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- △ABC の重心 G(1/3, 1/3, 1/3) は平面 ABC 上にある。 -/
theorem center_mem_affineSpan :
    (!₂[1 / 3, 1 / 3, 1 / 3] : Space) ∈ affineSpan ℝ (Set.range ![A, B, C]) := by
  rw [mem_affineSpan_iff]
  norm_num

/-- G から A，B，C までの距離はいずれも √(2/3)（△ABC は 1 辺 √2 の正三角形で，重心 G は外心）。 -/
theorem dist_vertex_center (i : Fin 3) :
    dist (![A, B, C] i) !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3) := by
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) dist_nonneg,
    NyushiMath.dist_sq_eq_fin_three]
  fin_cases i <;> simp [A, B, C] <;> norm_num

/-- A，B，C は球面 S 上にある。 -/
theorem vertex_mem_S (i : Fin 3) : ![A, B, C] i ∈ S := by
  rw [mem_S_iff_coord]
  fin_cases i <;> simp [A, B, C]

/-- 球面 S と平面 ABC の交わりの円の中心 Q（O から平面 ABC に下ろした垂線の足）は，
A，B，C から等距離にあるので △ABC の外心で，G に一致する。 -/
theorem orthogonalProjection_eq_center :
    (EuclideanGeometry.orthogonalProjection (affineSpan ℝ (Set.range ![A, B, C])) (0 : Space) :
      Space) = !₂[1 / 3, 1 / 3, 1 / 3] := by
  set T : Affine.Simplex ℝ Space 2 := ⟨![A, B, C], affineIndependent_ABC⟩
  -- O は A，B，C から等距離（距離 1）にあるので，垂線の足 Q は △ABC の外心
  have hQ := T.orthogonalProjection_eq_circumcenter_of_dist_eq (p := 0) (r := 1) vertex_mem_S
  have hG : (!₂[1 / 3, 1 / 3, 1 / 3] : Space) = T.circumcenter :=
    T.eq_circumcenter_of_dist_eq center_mem_affineSpan dist_vertex_center
  exact hQ.trans hG.symm

/-- 平面 ABC 上の点 X について，X が球面 S 上にあることは GX = √(2/3) と同値
（G は O から平面 ABC に下ろした垂線の足なので，OX = OA ⇔ GX = GA）。 -/
theorem mem_S_iff_dist {X : Space} (hX : X ∈ affineSpan ℝ (Set.range ![A, B, C])) :
    X ∈ S ↔ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3) := by
  have hA : dist (![A, B, C] 0) 0 = 1 := vertex_mem_S 0
  rw [S, Metric.mem_sphere, ← dist_vertex_center 0, ← orthogonalProjection_eq_center,
    ← EuclideanGeometry.dist_eq_iff_dist_orthogonalProjection_eq _ hX
      (mem_affineSpan ℝ (Set.mem_range_self 0)), hA]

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

namespace Alt.Elimination

/-! ### (3) 別解（文字の消去）

円周上の点 P(x, y, z) について，d = z - x，s = x + z とおき，y = 1 - s を消去する。 -/

/-- 円周上の点 P(x, y, z) で，|PD→|² = 15 - 2(x + 2y + 3z) = 11 - 2(z - x)
（x + y + z = 1 より x + 2y + 3z = 2 + (z - x)）。 -/
theorem pdSq_eq {P : Space} (hP : P ∈ wCircle) : pdSq P = 11 - 2 * (P 2 - P 0) := by
  obtain ⟨hS, hX⟩ := (mem_wCircle_iff_coord P).1 hP
  rw [pdSq, NyushiMath.norm_sq_eq_fin_three]
  simp [D]
  linear_combination hS - 4 * hX

/-- 円周上の点 P(x, y, z) で，y = 1 - s を x² + y² + z² = (s² + d²)/2 + y² = 1 に代入して
d² = 4s - 3s² = 4/3 - 3(s - 2/3)²。 -/
theorem sub_sq_eq {P : Space} (hP : P ∈ wCircle) :
    (P 2 - P 0) ^ 2 = 4 / 3 - 3 * (P 0 + P 2 - 2 / 3) ^ 2 := by
  obtain ⟨hS, hX⟩ := (mem_wCircle_iff_coord P).1 hP
  linear_combination 2 * hS - 2 * (P 1 + 1 - (P 0 + P 2)) * hX

/-- 円周上の点 P で，d² ≤ 4/3 より -2/√3 ≤ d ≤ 2/√3 なので，11 - 4/√3 ≤ |PD→|² ≤ 11 + 4/√3。 -/
theorem pdSq_mem_Icc {P : Space} (hP : P ∈ wCircle) :
    11 - 4 / √3 ≤ pdSq P ∧ pdSq P ≤ 11 + 4 / √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : |P 2 - P 0| ≤ 2 / √3 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [sub_sq_eq hP, div_pow, h3]
    linarith [sq_nonneg (P 0 + P 2 - 2 / 3)]
  rw [abs_le] at hd
  have h4 : 4 / √3 = 2 * (2 / √3) := by ring
  rw [pdSq_eq hP]
  constructor <;> linarith

/-- 円周上の点 P で，k² = 1/3 かつ d = 2k ならば，d² = 4/3 より s = 2/3 なので
P = (1/3 - k, 1/3, 1/3 + k)。 -/
theorem eq_of_sub_eq {P : Space} (hP : P ∈ wCircle) {k : ℝ} (hk : k ^ 2 = 1 / 3)
    (h : P 2 - P 0 = 2 * k) : P = !₂[1 / 3 - k, 1 / 3, 1 / 3 + k] := by
  have hd := sub_sq_eq hP
  rw [h] at hd
  have hs : P 0 + P 2 - 2 / 3 = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination (-4 / 3 : ℝ) * hk + hd / 3)
  have hX := ((mem_wCircle_iff_coord P).1 hP).2
  rw [NyushiMath.eq_vec_iff_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- k² = 1/3 のとき，点 (1/3 - k, 1/3, 1/3 + k) は円周上にあり，そこで |PD→|² = 11 - 4k。 -/
theorem mem_and_pdSq_eq {k : ℝ} (hk : k ^ 2 = 1 / 3) :
    (!₂[1 / 3 - k, 1 / 3, 1 / 3 + k] : Space) ∈ wCircle ∧
      pdSq !₂[1 / 3 - k, 1 / 3, 1 / 3 + k] = 11 - 4 * k := by
  have hmem : (!₂[1 / 3 - k, 1 / 3, 1 / 3 + k] : Space) ∈ wCircle := by
    rw [mem_wCircle_iff_coord]
    simp
    constructor
    · linear_combination 2 * hk
    · ring
  refine ⟨hmem, ?_⟩
  rw [pdSq_eq hmem]
  simp
  ring

/-- (3) 別解（文字の消去）：|PD→|² の最大値は 11 + 4/√3 で，それを与える点は
P(1/3 + 1/√3, 1/3, 1/3 - 1/√3)。最小値は 11 - 4/√3 で，それを与える点は
P(1/3 - 1/√3, 1/3, 1/3 + 1/√3)。 -/
theorem part3 :
    IsGreatest (pdSq '' wCircle) (11 + 4 / √3) ∧
      pdSqMaximizers = {!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3]} ∧
      IsLeast (pdSq '' wCircle) (11 - 4 / √3) ∧
      pdSqMinimizers = {!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3]} := by
  have hk : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk' : (-(1 / √3)) ^ 2 = 1 / 3 := by rw [neg_sq, hk]
  obtain ⟨hmin, hvmin⟩ := mem_and_pdSq_eq hk
  obtain ⟨hmax, hvmax⟩ := mem_and_pdSq_eq hk'
  have heq := fun P hP ↦ eq_of_sub_eq (P := P) hP hk'
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hmax hvmax heq
  have hG := NyushiMath.isGreatest_and_sep_eq_singleton_of_le hmax
    (hvmax.trans (by ring : _ = 11 + 4 / √3)) (fun _ hP ↦ (pdSq_mem_Icc hP).2) fun P hP hv ↦ by
      rw [pdSq_eq hP] at hv
      exact heq P hP (by linear_combination (-1 / 2 : ℝ) * hv)
  have hL := NyushiMath.isLeast_and_sep_eq_singleton_of_le hmin
    (hvmin.trans (by ring : _ = 11 - 4 / √3)) (fun _ hP ↦ (pdSq_mem_Icc hP).1) fun P hP hv ↦ by
      rw [pdSq_eq hP] at hv
      exact eq_of_sub_eq hP hk (by linear_combination (-1 / 2 : ℝ) * hv)
  exact ⟨hG.1, hG.2, hL.1, hL.2⟩

end Alt.Elimination

namespace Alt.Centroid

/-! ### (2) 別解（重心を始点にとる）

△ABC の重心を G(1/3, 1/3, 1/3) とし，ベクトルの始点を G に移す。 -/

/-- 重心の性質：GA→ + GB→ + GC→ = 0→。 -/
theorem sum_sub_center :
    (A - !₂[1 / 3, 1 / 3, 1 / 3]) + (B - !₂[1 / 3, 1 / 3, 1 / 3]) +
      (C - !₂[1 / 3, 1 / 3, 1 / 3]) = 0 := by
  ext i
  fin_cases i <;> simp [A, B, C] <;> norm_num

/-- GA→·GB→ + GB→·GC→ + GC→·GA→ = -1（|GA→|² = |GB→|² = |GC→|² = 2/3 と
|GA→ + GB→ + GC→|² = 0 による）。 -/
theorem sum_inner_sub_center :
    inner ℝ (A - !₂[1 / 3, 1 / 3, 1 / 3]) (B - !₂[1 / 3, 1 / 3, 1 / 3]) +
      inner ℝ (B - !₂[1 / 3, 1 / 3, 1 / 3]) (C - !₂[1 / 3, 1 / 3, 1 / 3]) +
      inner ℝ (C - !₂[1 / 3, 1 / 3, 1 / 3]) (A - !₂[1 / 3, 1 / 3, 1 / 3]) = (-1 : ℝ) := by
  have hA : ‖A - !₂[1 / 3, 1 / 3, 1 / 3]‖ ^ 2 = 2 / 3 := by
    rw [NyushiMath.norm_sq_eq_fin_three]; simp [A]; norm_num
  have hB : ‖B - !₂[1 / 3, 1 / 3, 1 / 3]‖ ^ 2 = 2 / 3 := by
    rw [NyushiMath.norm_sq_eq_fin_three]; simp [B]; norm_num
  have hC : ‖C - !₂[1 / 3, 1 / 3, 1 / 3]‖ ^ 2 = 2 / 3 := by
    rw [NyushiMath.norm_sq_eq_fin_three]; simp [C]; norm_num
  have h := congrArg (‖·‖ ^ 2) sum_sub_center
  simp only [norm_zero] at h
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hA, hB, hC,
    real_inner_comm (C - _) (A - _)] at h
  linarith

/-- 始点を G に移すと，空間の任意の点 P で w = 3|GP→|² - 1。 -/
theorem w_eq (P : Space) : w P = 3 * ‖P - !₂[1 / 3, 1 / 3, 1 / 3]‖ ^ 2 - 1 := by
  have h₀ := congrArg (inner ℝ (P - !₂[1 / 3, 1 / 3, 1 / 3])) sum_sub_center
  have h₁ := sum_inner_sub_center
  rw [inner_add_right, inner_add_right, inner_zero_right] at h₀
  rw [w, ← sub_sub_sub_cancel_right P A !₂[1 / 3, 1 / 3, 1 / 3],
    ← sub_sub_sub_cancel_right P B !₂[1 / 3, 1 / 3, 1 / 3],
    ← sub_sub_sub_cancel_right P C !₂[1 / 3, 1 / 3, 1 / 3], ← real_inner_self_eq_norm_sq]
  generalize P - !₂[1 / 3, 1 / 3, 1 / 3] = u at h₀ ⊢
  generalize A - !₂[1 / 3, 1 / 3, 1 / 3] = a at h₀ h₁ ⊢
  generalize B - !₂[1 / 3, 1 / 3, 1 / 3] = b at h₀ h₁ ⊢
  generalize C - !₂[1 / 3, 1 / 3, 1 / 3] = c at h₀ h₁ ⊢
  simp only [inner_sub_left, inner_sub_right, real_inner_comm u]
  linear_combination h₁ - 2 * h₀

/-- |OG→|² = 1/3。 -/
theorem norm_center_sq : ‖(!₂[1 / 3, 1 / 3, 1 / 3] : Space)‖ ^ 2 = 1 / 3 := by
  rw [NyushiMath.norm_sq_eq_fin_three]
  norm_num

/-- OP→ = OG→ + GP→ より |OP→|² = 1/3 + 2 OG→·GP→ + |GP→|²。 -/
theorem norm_sq_eq (P : Space) :
    ‖P‖ ^ 2 = 1 / 3 + 2 * inner ℝ (!₂[1 / 3, 1 / 3, 1 / 3] : Space) (P - !₂[1 / 3, 1 / 3, 1 / 3]) +
      ‖P - !₂[1 / 3, 1 / 3, 1 / 3]‖ ^ 2 := by
  have h := norm_add_sq_real (!₂[1 / 3, 1 / 3, 1 / 3] : Space) (P - !₂[1 / 3, 1 / 3, 1 / 3])
  rwa [add_sub_cancel, norm_center_sq] at h

/-- P が (2) の円の上にあることは，OG→·GP→ = 0 かつ |GP→| = √(2/3) と同値
（w = 1 ⟺ |GP→|² = 2/3 で，このとき |OP→| = 1 ⟺ OG→·GP→ = 0）。 -/
theorem mem_wCircle_iff (P : Space) :
    P ∈ wCircle ↔
      inner ℝ (!₂[1 / 3, 1 / 3, 1 / 3] : Space) (P - !₂[1 / 3, 1 / 3, 1 / 3]) = 0 ∧
        dist P !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3) := by
  have hS : P ∈ S ↔ ‖P‖ ^ 2 = 1 := by
    rw [S, mem_sphere_zero_iff_norm, pow_eq_one_iff_of_nonneg (norm_nonneg P) two_ne_zero]
  rw [wCircle, Set.mem_ofPred_eq, hS, w_eq, norm_sq_eq, dist_eq_norm, eq_comm (b := √(2 / 3)),
    Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- (2) 別解（重心を始点にとる）：球面 S 上の点 P で w = 1 を満たすもの全体は，ある平面上の，
中心 (1/3, 1/3, 1/3)，半径 √(2/3) の円である。平面は G を通り OG→ に垂直な平面。 -/
theorem part2 :
    ∃ H : AffineSubspace ℝ Space, Module.finrank ℝ H.direction = 2 ∧
      !₂[1 / 3, 1 / 3, 1 / 3] ∈ H ∧
      wCircle = {X | X ∈ H ∧ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3)} := by
  refine ⟨AffineSubspace.mk' !₂[1 / 3, 1 / 3, 1 / 3]
    (ℝ ∙ (!₂[1 / 3, 1 / 3, 1 / 3] : Space))ᗮ, ?_, AffineSubspace.self_mem_mk' _ _, ?_⟩
  · have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
    rw [AffineSubspace.direction_mk']
    refine Submodule.finrank_orthogonal_span_singleton fun h ↦ ?_
    have := norm_center_sq
    rw [h, norm_zero] at this
    norm_num at this
  ext X
  rw [mem_wCircle_iff, Set.mem_ofPred_eq, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

end Alt.Centroid

end NyushiMath.Tohoku.Y2026.Common.SphereDotProducts
