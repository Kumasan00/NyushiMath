module

public import Mathlib
public import NyushiMath.Tohoku.Y2026.Common.SphereDotProducts.Solution
import NyushiMath.Lib.Coordinate

/-!
# 東北大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem01/README.md)

(2)(3) は文系 第1問 (1)(2) と共通。設定と証明は `NyushiMath.Tohoku.Y2026.Common.SphereDotProducts`
にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem01

open NyushiMath.Tohoku.Y2026.Common.SphereDotProducts Real

/-- (1) の対象：P が球面 S 上を動くとき w を最大にする点 P 全体。 -/
def wMaximizers : Set Space := {P | P ∈ S ∧ IsGreatest (w '' S) (w P)}

/-- (1) の対象：P が球面 S 上を動くとき w を最小にする点 P 全体。 -/
def wMinimizers : Set Space := {P | P ∈ S ∧ IsLeast (w '' S) (w P)}

/-! ### (1)

P(x, y, z) とおくと，球面 S 上で w = 3 - 2(x + y + z)（`w_eq_of_mem_S`）。 -/

/-- 球面 S 上の点 P(x, y, z) で，(x + y + z)² ≤ 3(x² + y² + z²) = 3。
3(x² + y² + z²) - (x + y + z)² = (x - y)² + (y - z)² + (z - x)² ≥ 0 による。 -/
theorem sum_coord_sq_le {P : Space} (hP : P ∈ S) : (P 0 + P 1 + P 2) ^ 2 ≤ 3 := by
  rw [mem_S_iff_coord] at hP
  nlinarith [sq_nonneg (P 0 - P 1), sq_nonneg (P 1 - P 2), sq_nonneg (P 2 - P 0)]

/-- 球面 S 上の点 P で，3 - 2√3 ≤ w ≤ 3 + 2√3（|x + y + z| ≤ √3 による）。 -/
theorem w_mem_Icc {P : Space} (hP : P ∈ S) : 3 - 2 * √3 ≤ w P ∧ w P ≤ 3 + 2 * √3 := by
  have h := abs_le.1 (Real.abs_le_sqrt (sum_coord_sq_le hP))
  rw [w_eq_of_mem_S hP]
  constructor <;> linarith [h.1, h.2]

/-- 球面 S 上の点 P(x, y, z) で，k² = 1/3 かつ x + y + z = 3k ならば x = y = z = k
（(x - y)² + (y - z)² + (z - x)² = 3(x² + y² + z²) - (x + y + z)² = 3 - 9k² = 0 による）。 -/
theorem eq_const_of_sum_eq {P : Space} (hP : P ∈ S) {k : ℝ} (hk : k ^ 2 = 1 / 3)
    (h : P 0 + P 1 + P 2 = 3 * k) : P = !₂[k, k, k] := by
  rw [mem_S_iff_coord] at hP
  have h0 : (P 0 - P 1) ^ 2 + (P 1 - P 2) ^ 2 + (P 2 - P 0) ^ 2 = 0 := by
    linear_combination 3 * hP - (P 0 + P 1 + P 2 + 3 * k) * h - 9 * hk
  have h01 : P 0 - P 1 = 0 := by
    nlinarith [sq_nonneg (P 0 - P 1), sq_nonneg (P 1 - P 2), sq_nonneg (P 2 - P 0)]
  have h12 : P 1 - P 2 = 0 := by
    nlinarith [sq_nonneg (P 0 - P 1), sq_nonneg (P 1 - P 2), sq_nonneg (P 2 - P 0)]
  ext i
  fin_cases i <;> simp <;> linarith

/-- k² = 1/3 のとき，点 (k, k, k) は球面 S 上にある。 -/
theorem const_mem_S {k : ℝ} (hk : k ^ 2 = 1 / 3) : (!₂[k, k, k] : Space) ∈ S := by
  rw [mem_S_iff_coord]
  simp
  linear_combination 3 * hk

/-- k² = 1/3 のとき，点 (k, k, k) で w = 3 - 6k。 -/
theorem w_const {k : ℝ} (hk : k ^ 2 = 1 / 3) : w !₂[k, k, k] = 3 - 6 * k := by
  rw [w_eq_of_mem_S (const_mem_S hk)]
  simp
  ring

/-- (1) w の最大値は 3 + 2√3 で，それを与える点は P(-1/√3, -1/√3, -1/√3)。
最小値は 3 - 2√3 で，それを与える点は P(1/√3, 1/√3, 1/√3)。 -/
theorem part1 :
    IsGreatest (w '' S) (3 + 2 * √3) ∧ wMaximizers = {!₂[-1 / √3, -1 / √3, -1 / √3]} ∧
      IsLeast (w '' S) (3 - 2 * √3) ∧ wMinimizers = {!₂[1 / √3, 1 / √3, 1 / √3]} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  have hk : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, h3]; norm_num
  have hk' : (-1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, h3]; norm_num
  have hvmax : w !₂[-1 / √3, -1 / √3, -1 / √3] = 3 + 2 * √3 := by
    rw [w_const hk']
    field_simp
    linear_combination (-2 : ℝ) * h3
  have hvmin : w !₂[1 / √3, 1 / √3, 1 / √3] = 3 - 2 * √3 := by
    rw [w_const hk]
    field_simp
    linear_combination 2 * h3
  have hG : IsGreatest (w '' S) (3 + 2 * √3) := by
    refine ⟨⟨_, const_mem_S hk', hvmax⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (w_mem_Icc hP).2
  have hL : IsLeast (w '' S) (3 - 2 * √3) := by
    refine ⟨⟨_, const_mem_S hk, hvmin⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (w_mem_Icc hP).1
  refine ⟨hG, ?_, hL, ?_⟩
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨const_mem_S hk', hvmax ▸ hG⟩, ?_⟩
    rintro P ⟨hP, hPG⟩
    have hv := hPG.unique hG
    rw [w_eq_of_mem_S hP] at hv
    refine eq_const_of_sum_eq hP hk' ?_
    field_simp
    linear_combination (-1 / 2 : ℝ) * √3 * hv - h3
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨const_mem_S hk, hvmin ▸ hL⟩, ?_⟩
    rintro P ⟨hP, hPL⟩
    have hv := hPL.unique hL
    rw [w_eq_of_mem_S hP] at hv
    refine eq_const_of_sum_eq hP hk ?_
    field_simp
    linear_combination (-1 / 2 : ℝ) * √3 * hv + h3

/-- (2) 球面 S 上の点 P で w = 1 を満たすもの全体は，ある平面上の，
中心 (1/3, 1/3, 1/3)，半径 √(2/3) の円である。 -/
theorem part2 :
    ∃ H : AffineSubspace ℝ Space, Module.finrank ℝ H.direction = 2 ∧
      !₂[1 / 3, 1 / 3, 1 / 3] ∈ H ∧
      wCircle = {X | X ∈ H ∧ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3)} :=
  Common.SphereDotProducts.part2

/-- (3) |PD→|² の最大値は 11 + 4/√3 で，それを与える点は P(1/3 + 1/√3, 1/3, 1/3 - 1/√3)。
最小値は 11 - 4/√3 で，それを与える点は P(1/3 - 1/√3, 1/3, 1/3 + 1/√3)。 -/
theorem part3 :
    IsGreatest (pdSq '' wCircle) (11 + 4 / √3) ∧
      pdSqMaximizers = {!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3]} ∧
      IsLeast (pdSq '' wCircle) (11 - 4 / √3) ∧
      pdSqMinimizers = {!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3]} :=
  Common.SphereDotProducts.part3

namespace Alt.Vector

/-! ### (1) 別解（ベクトルの内積）

n→ = (1, 1, 1) とおくと，球面 S 上で w = 3 - 2 n→·OP→（`w_eq_inner_of_mem_S`）。
|n→| = √3，|OP→| = 1 から n→·OP→ の範囲を調べる。 -/

/-- |n→| = √3。 -/
theorem norm_one_one_one : ‖(!₂[1, 1, 1] : Space)‖ = √3 := by
  rw [NyushiMath.norm_eq_fin_three]
  norm_num

/-- 球面 S 上の点 P で |OP→| = 1。 -/
theorem norm_of_mem_S {P : Space} (hP : P ∈ S) : ‖P‖ = 1 := mem_sphere_zero_iff_norm.1 hP

/-- 球面 S 上の点 P で，|n→·OP→| ≤ |n→||OP→| = √3（コーシー・シュワルツの不等式）。 -/
theorem abs_inner_le {P : Space} (hP : P ∈ S) : |inner ℝ (!₂[1, 1, 1] : Space) P| ≤ √3 := by
  have h := abs_real_inner_le_norm (!₂[1, 1, 1] : Space) P
  rwa [norm_one_one_one, norm_of_mem_S hP, mul_one] at h

/-- 球面 S 上の点 P で，3 - 2√3 ≤ w ≤ 3 + 2√3。 -/
theorem w_mem_Icc {P : Space} (hP : P ∈ S) : 3 - 2 * √3 ≤ w P ∧ w P ≤ 3 + 2 * √3 := by
  have h := abs_le.1 (abs_inner_le hP)
  rw [w_eq_inner_of_mem_S hP]
  constructor <;> linarith [h.1, h.2]

/-- |v→| = √3 のベクトル v→ と球面 S 上の点 P で，v→·OP→ = √3 = |v→||OP→| ならば，
OP→ は v→ と同じ向きの単位ベクトル (1/√3) v→（コーシー・シュワルツの不等式の等号成立）。 -/
theorem eq_smul_of_inner_eq {v P : Space} (hv : ‖v‖ = √3) (hP : P ∈ S)
    (h : inner ℝ v P = √3) : P = (1 / √3) • v := by
  have h3 : √3 ≠ 0 := by positivity
  have h' : inner ℝ v P = ‖v‖ * ‖P‖ := by rw [hv, norm_of_mem_S hP, mul_one, h]
  rw [inner_eq_norm_mul_iff_real, norm_of_mem_S hP, one_smul, hv] at h'
  rw [h', smul_smul, one_div, inv_mul_cancel₀ h3, one_smul]

/-- |v→| = √3 のとき，(1/√3) v→ は球面 S 上にある。 -/
theorem smul_mem_S {v : Space} (hv : ‖v‖ = √3) : (1 / √3) • v ∈ S := by
  have h3 : √3 ≠ 0 := by positivity
  rw [S, mem_sphere_zero_iff_norm, norm_smul, hv, Real.norm_eq_abs,
    abs_of_pos (by positivity), one_div, inv_mul_cancel₀ h3]

/-- |v→| = √3 のとき，v→·(1/√3) v→ = |v→|²/√3 = √3。 -/
theorem inner_smul_self {v : Space} (hv : ‖v‖ = √3) : inner ℝ v ((1 / √3) • v) = √3 := by
  have h3 : √3 ≠ 0 := by positivity
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  field_simp

/-- (1) 別解（ベクトルの内積）：w の最大値は 3 + 2√3 で，それを与える点は
P(-1/√3, -1/√3, -1/√3)。最小値は 3 - 2√3 で，それを与える点は P(1/√3, 1/√3, 1/√3)。 -/
theorem part1 :
    IsGreatest (w '' S) (3 + 2 * √3) ∧ wMaximizers = {!₂[-1 / √3, -1 / √3, -1 / √3]} ∧
      IsLeast (w '' S) (3 - 2 * √3) ∧ wMinimizers = {!₂[1 / √3, 1 / √3, 1 / √3]} := by
  have hn := norm_one_one_one
  have hn' : ‖-(!₂[1, 1, 1] : Space)‖ = √3 := by rw [norm_neg, hn]
  have hmax : (!₂[-1 / √3, -1 / √3, -1 / √3] : Space) = (1 / √3) • -(!₂[1, 1, 1] : Space) := by
    ext i
    fin_cases i <;> simp [neg_div]
  have hmin : (!₂[1 / √3, 1 / √3, 1 / √3] : Space) = (1 / √3) • (!₂[1, 1, 1] : Space) := by
    ext i
    fin_cases i <;> simp
  have hvmax : w !₂[-1 / √3, -1 / √3, -1 / √3] = 3 + 2 * √3 := by
    rw [hmax, w_eq_inner_of_mem_S (smul_mem_S hn'), ← neg_neg (!₂[1, 1, 1] : Space),
      inner_neg_left, neg_neg, inner_smul_self hn']
    ring
  have hvmin : w !₂[1 / √3, 1 / √3, 1 / √3] = 3 - 2 * √3 := by
    rw [hmin, w_eq_inner_of_mem_S (smul_mem_S hn), inner_smul_self hn]
  have hG : IsGreatest (w '' S) (3 + 2 * √3) := by
    refine ⟨⟨_, hmax ▸ smul_mem_S hn', hvmax⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (w_mem_Icc hP).2
  have hL : IsLeast (w '' S) (3 - 2 * √3) := by
    refine ⟨⟨_, hmin ▸ smul_mem_S hn, hvmin⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (w_mem_Icc hP).1
  refine ⟨hG, ?_, hL, ?_⟩
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨hmax ▸ smul_mem_S hn', hvmax ▸ hG⟩, ?_⟩
    rintro P ⟨hP, hPG⟩
    have hv := hPG.unique hG
    rw [w_eq_inner_of_mem_S hP] at hv
    rw [hmax]
    refine eq_smul_of_inner_eq hn' hP ?_
    rw [inner_neg_left]
    linarith
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨⟨hmin ▸ smul_mem_S hn, hvmin ▸ hL⟩, ?_⟩
    rintro P ⟨hP, hPL⟩
    have hv := hPL.unique hL
    rw [w_eq_inner_of_mem_S hP] at hv
    rw [hmin]
    exact eq_smul_of_inner_eq hn hP (by linarith)

end Alt.Vector

end NyushiMath.Tohoku.Y2026.LateScience.Problem01
