module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.InscribedAngle
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Trigonometric

/-!
# 東北大学 2025年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateHumanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateHumanities.Problem03

open Metric Real EuclideanGeometry MeasureTheory

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(0, 1)，B(-√3/2, -1/2)。 -/
noncomputable def A : Plane := !₂[0, 1]
@[inherit_doc A] noncomputable def B : Plane := !₂[-√3 / 2, -1 / 2]

/-- 原点を中心とする半径 1 の円 S。 -/
noncomputable def S : Set Plane := sphere 0 1

/-- S 上を動く点 P に対し l = AP · BP。 -/
noncomputable def l (P : Plane) : ℝ := dist A P * dist B P

/-- 問いの対象：S 上で l の値を最大にする点 C 全体。 -/
def maximizers : Set Plane := {C | C ∈ S ∧ IsGreatest (l '' S) (l C)}

/-- 座標平面の 2 点間の距離の 2 乗は，座標の差の 2 乗の和。 -/
theorem dist_sq_eq (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [NyushiMath.dist_sq_eq_fin_two]

/-- 点 P が S 上にあることは x² + y² = 1 と同値。 -/
theorem mem_S_iff (P : Plane) : P ∈ S ↔ P 0 ^ 2 + P 1 ^ 2 = 1 := by
  rw [S, NyushiMath.mem_sphere_zero_iff_fin_two zero_le_one, one_pow]

/-- A，B は S 上にある。 -/
theorem A_mem : A ∈ S := by
  rw [mem_S_iff]
  simp [A]

@[inherit_doc A_mem]
theorem B_mem : B ∈ S := by
  rw [mem_S_iff]
  simp only [B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- 中心角：∠AOB = 2π/3。 -/
theorem angle_AOB : ∠ A 0 B = 2 * π / 3 := by
  have hA : dist (0 : Plane) A = 1 := by rw [dist_comm]; exact Metric.mem_sphere.1 A_mem
  have hB : dist (0 : Plane) B = 1 := by rw [dist_comm]; exact Metric.mem_sphere.1 B_mem
  have h := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two 0 A B
  have hr : (A 0 - (0 : Plane) 0) * (B 0 - (0 : Plane) 0) +
      (A 1 - (0 : Plane) 1) * (B 1 - (0 : Plane) 1) = -1 / 2 := by
    simp [A, B]
  rw [hA, hB, mul_one, mul_one, hr, ← NyushiMath.cos_two_pi_div_three] at h
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [pi_pos]⟩ h

/-- 円周角の定理：P が S 上の A，B と異なる点のとき，∠APB = π/3 または 2π/3。 -/
theorem angle_APB {P : Plane} (hP : P ∈ S) (hPA : P ≠ A) (hPB : P ≠ B) :
    ∠ A P B = π / 3 ∨ ∠ A P B = 2 * π / 3 := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  let s : Sphere Plane := ⟨0, 1⟩
  have hs (X : Plane) (hX : X ∈ S) : X ∈ s :=
    EuclideanGeometry.mem_sphere.2 (Metric.mem_sphere.1 hX)
  rcases le_total (2 * ∠ A P B) π with h | h
  · have h' := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi (hs A A_mem) (hs P hP)
      (hs B B_mem) hPA hPB h
    change ∠ A 0 B = _ at h'
    rw [angle_AOB] at h'
    left
    linarith
  · have h' := Sphere.angle_center_eq_two_pi_sub_two_mul_angle_of_pi_le_two_mul_angle (hs A A_mem)
      (hs P hP) (hs B B_mem) hPA hPB h
    change ∠ A 0 B = _ at h'
    rw [angle_AOB] at h'
    right
    linarith

/-- P が S 上の A，B と異なる点のとき，sin∠APB = √3/2。 -/
theorem sin_angle_APB {P : Plane} (hP : P ∈ S) (hPA : P ≠ A) (hPB : P ≠ B) :
    sin (∠ A P B) = √3 / 2 := by
  rcases angle_APB hP hPA hPB with h | h <;> rw [h]
  · exact sin_pi_div_three
  · exact NyushiMath.sin_two_pi_div_three

/-- P が S 上の A，B と異なる点のとき，△PAB の面積 T は T = (1/2) AP · BP sin∠APB = (√3/4) l。 -/
theorem area_PAB {P : Plane} (hP : P ∈ S) (hPA : P ≠ A) (hPB : P ≠ B) :
    (volume (convexHull ℝ {P, A, B})).toReal = √3 / 4 * l P := by
  rw [NyushiMath.area_triangle_sin, sin_angle_APB hP hPA hPB, l, dist_comm A P, dist_comm B P]
  ring

/-- AB = √3。 -/
theorem dist_A_B : dist A B = √3 := by
  rw [A, B, NyushiMath.vec_dist_fin_two]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- △PAB の面積 T は，底辺 AB と，P と直線 AB：√3x - y + 1 = 0 の距離 d を高さとして
T = (1/2) AB · d。 -/
theorem area_PAB_eq_height (P : Plane) :
    (volume (convexHull ℝ {P, A, B})).toReal =
      1 / 2 * dist A B * infDist P {X : Plane | √3 * X 0 - X 1 + 1 = 0} := by
  have hset : {X : Plane | √3 * X 0 - X 1 + 1 = 0} = {X | √3 * X 0 + (-1) * X 1 + 1 = 0} := by
    ext X
    simp only [Set.mem_ofPred_eq, neg_one_mul, ← sub_eq_add_neg]
  have hAB : A ≠ B := dist_pos.1 (by rw [dist_A_B]; positivity)
  have hA : √3 * A 0 + (-1) * A 1 + 1 = 0 := by simp [A]
  have hB : √3 * B 0 + (-1) * B 1 + 1 = 0 := by
    simp only [B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [NyushiMath.area_triangle_infDist P A B,
    NyushiMath.line_eq_setOf_fin_two (Or.inl (by positivity)) hAB hA hB, ← hset]
  ring

/-- P が S 上の A，B と異なる点のとき，T を2通りに表した式から l = 2d
（d は P と直線 AB：√3x - y + 1 = 0 の距離）。 -/
theorem l_eq_two_mul_height {P : Plane} (hP : P ∈ S) (hPA : P ≠ A) (hPB : P ≠ B) :
    l P = 2 * infDist P {X : Plane | √3 * X 0 - X 1 + 1 = 0} := by
  have h := (area_PAB hP hPA hPB).symm.trans (area_PAB_eq_height P)
  rw [dist_A_B] at h
  exact mul_left_cancel₀ (by positivity : (√3 : ℝ) ≠ 0) (by linear_combination 4 * h)

/-- 線分 AB の中点 M(-√3/4, 1/4) は直線 AB：√3x - y + 1 = 0 上にあるので，d ≤ PM。 -/
theorem height_le_dist_M (P : Plane) :
    infDist P {X : Plane | √3 * X 0 - X 1 + 1 = 0} ≤ dist P !₂[-√3 / 4, 1 / 4] := by
  apply infDist_le_dist_of_mem
  simp only [Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- OM = 1/2。 -/
theorem dist_O_M : dist (0 : Plane) !₂[-√3 / 4, 1 / 4] = 1 / 2 := by
  rw [show (0 : Plane) = !₂[0, 0] by ext i; fin_cases i <;> rfl, NyushiMath.vec_dist_fin_two,
    Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- S 上の点 P に対し PM ≤ PO + OM = 1 + 1/2 = 3/2（円周上の点と定点の距離の最大値）。 -/
theorem dist_M_le {P : Plane} (hP : P ∈ S) : dist P !₂[-√3 / 4, 1 / 4] ≤ 3 / 2 := by
  have h := (NyushiMath.isGreatest_dist_sphere zero_le_one
    (dist_pos.1 (by rw [dist_O_M]; norm_num))).2 ⟨P, hP, rfl⟩
  rw [dist_O_M] at h
  linarith

/-- S 上の点 P で PM = 3/2 となるのは，M，O，P がこの順に一直線上にあるとき，
つまり P = O + 2(O - M) = (√3/2, -1/2) のときに限る。 -/
theorem eq_of_dist_M_eq {P : Plane} (hP : P ∈ S) (h : dist P !₂[-√3 / 4, 1 / 4] = 3 / 2) :
    P = !₂[√3 / 2, -1 / 2] := by
  rw [NyushiMath.eq_of_dist_eq_add (dist_pos.1 (by rw [dist_O_M]; norm_num)) hP
    (by rw [h, dist_O_M]; norm_num), dist_O_M, NyushiMath.eq_vec_iff_fin_two]
  constructor <;> simp <;> ring

/-- S 上の点 P に対し l ≤ 3。P = A，B のときは l = 0，それ以外では l = 2d ≤ 2PM ≤ 3。 -/
theorem l_le_three {P : Plane} (hP : P ∈ S) : l P ≤ 3 := by
  by_cases hPA : P = A
  · rw [hPA, l, dist_self, zero_mul]
    norm_num
  by_cases hPB : P = B
  · rw [hPB, l, dist_self, mul_zero]
    norm_num
  rw [l_eq_two_mul_height hP hPA hPB]
  linarith [height_le_dist_M P, dist_M_le hP]

/-- S 上の点 P で l = 3 となるのは P = (√3/2, -1/2) のときに限る。 -/
theorem eq_of_l_eq_three {P : Plane} (hP : P ∈ S) (hl : l P = 3) :
    P = !₂[√3 / 2, -1 / 2] := by
  have hPA : P ≠ A := by
    rintro rfl
    rw [l, dist_self, zero_mul] at hl
    norm_num at hl
  have hPB : P ≠ B := by
    rintro rfl
    rw [l, dist_self, mul_zero] at hl
    norm_num at hl
  rw [l_eq_two_mul_height hP hPA hPB] at hl
  exact eq_of_dist_M_eq hP (le_antisymm (dist_M_le hP) (by linarith [height_le_dist_M P]))

/-- C(√3/2, -1/2) について CA = CB = AB = √3（△ABC は正三角形）。 -/
theorem dist_A_C_and_dist_B_C :
    dist A !₂[√3 / 2, -1 / 2] = √3 ∧ dist B !₂[√3 / 2, -1 / 2] = √3 := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [A, B, NyushiMath.vec_dist_fin_two, NyushiMath.vec_dist_fin_two]
  constructor <;> congr 1 <;> nlinarith

/-- 点 C(√3/2, -1/2) は S 上にあり，そこで l = AC · BC = √3 · √3 = 3。 -/
theorem C_mem_and_l_eq : (!₂[√3 / 2, -1 / 2] : Plane) ∈ S ∧ l !₂[√3 / 2, -1 / 2] = 3 := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨?_, ?_⟩
  · rw [mem_S_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  · rw [l, dist_A_C_and_dist_B_C.1, dist_A_C_and_dist_B_C.2, ← sq, h3]

/-- l の値を最大にする点 C は C(√3/2, -1/2) ただ1つで，AC · BC = 3。 -/
theorem main : maximizers = {!₂[√3 / 2, -1 / 2]} ∧ IsGreatest (l '' S) 3 := by
  obtain ⟨hS, hl⟩ := C_mem_and_l_eq
  exact (NyushiMath.isGreatest_and_sep_eq_singleton_of_le hS hl (fun _ hP ↦ l_le_three hP)
    fun _ hP h ↦ eq_of_l_eq_three hP h).symm

namespace Alt.Coordinate

/-- P(x, y) が S 上にあるとき，AP² = 2 - 2y。 -/
theorem dist_A_sq {P : Plane} (hP : P ∈ S) : dist A P ^ 2 = 2 - 2 * P 1 := by
  rw [mem_S_iff] at hP
  rw [dist_sq_eq]
  simp only [A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith

/-- P(x, y) が S 上にあるとき，BP² = 2 + √3 x + y。 -/
theorem dist_B_sq {P : Plane} (hP : P ∈ S) : dist B P ^ 2 = 2 + √3 * P 0 + P 1 := by
  rw [mem_S_iff] at hP
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [dist_sq_eq]
  simp only [B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith

/-- P(x, y) が S 上にあるとき，l = |1 + √3 x - y|。 -/
theorem l_eq {P : Plane} (hP : P ∈ S) : l P = |1 + √3 * P 0 - P 1| := by
  have hA := dist_A_sq hP
  have hB := dist_B_sq hP
  rw [mem_S_iff] at hP
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hl : 0 ≤ l P := mul_nonneg dist_nonneg dist_nonneg
  rw [← sq_eq_sq₀ hl (abs_nonneg _), sq_abs, l, mul_pow, hA, hB]
  nlinarith

/-- P(x, y) が S 上にあるとき，(√3 x - y)² + (x + √3 y)² = 4。 -/
theorem sq_add_sq_eq_four {P : Plane} (hP : P ∈ S) :
    (√3 * P 0 - P 1) ^ 2 + (P 0 + √3 * P 1) ^ 2 = 4 := by
  rw [mem_S_iff] at hP
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith

/-- S 上の点 P に対し l ≤ 3。 -/
theorem l_le_three {P : Plane} (hP : P ∈ S) : l P ≤ 3 := by
  have h := sq_add_sq_eq_four hP
  rw [l_eq hP, abs_le]
  constructor <;> nlinarith [sq_nonneg (P 0 + √3 * P 1), sq_nonneg (√3 * P 0 - P 1 + 2),
    sq_nonneg (√3 * P 0 - P 1 - 2)]

/-- S 上の点 P で l = 3 となるのは P = (√3/2, -1/2) のときに限る。 -/
theorem eq_of_l_eq_three {P : Plane} (hP : P ∈ S) (hl : l P = 3) :
    P = !₂[√3 / 2, -1 / 2] := by
  have h := sq_add_sq_eq_four hP
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [l_eq hP] at hl
  rcases eq_or_eq_neg_of_abs_eq hl with h₁ | h₁
  · have h₂ : (P 0 + √3 * P 1) ^ 2 = 0 := by
      rw [show √3 * P 0 - P 1 = 2 by linarith] at h
      linarith
    have h₃ : P 0 + √3 * P 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h₂
    have hy : P 1 = -1 / 2 := by linear_combination (-1 / 4) * (h₁ - √3 * h₃ + P 1 * h3)
    have hx : P 0 = √3 / 2 := by rw [hy] at h₃; linarith
    rw [NyushiMath.eq_vec_iff_fin_two]
    exact ⟨hx, hy⟩
  · rw [show √3 * P 0 - P 1 = -4 by linarith] at h
    nlinarith [sq_nonneg (P 0 + √3 * P 1)]

/-- 別解（座標）：l の値を最大にする点 C は C(√3/2, -1/2) ただ1つで，AC · BC = 3。 -/
theorem main : maximizers = {!₂[√3 / 2, -1 / 2]} ∧ IsGreatest (l '' S) 3 := by
  obtain ⟨hS, hl⟩ := C_mem_and_l_eq
  have hG : IsGreatest (l '' S) 3 := by
    refine ⟨⟨_, hS, hl⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact l_le_three hP
  refine ⟨?_, hG⟩
  ext P
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hP, hmax⟩
    have h₁ : 3 ≤ l P := hl ▸ hmax.2 ⟨_, hS, rfl⟩
    exact eq_of_l_eq_three hP (le_antisymm (l_le_three hP) h₁)
  · rintro rfl
    refine ⟨hS, ?_⟩
    rw [hl]
    exact hG

end Alt.Coordinate

namespace Alt.Trigonometric

/-- S 上の点 P は P(cos θ, sin θ) と表せる。 -/
theorem exists_eq_cos_sin {P : Plane} (hP : P ∈ S) : ∃ θ, P = !₂[cos θ, sin θ] := by
  rw [S, Metric.mem_sphere] at hP
  obtain ⟨θ, -, h⟩ := NyushiMath.exists_eq_cos_sin_fin_two hP 0
  exact ⟨θ, h⟩

/-- 弦の長さ：2点 (cos a, sin a)，(cos b, sin b) の距離は 2|sin((a - b)/2)|。 -/
theorem dist_cos_sin (a b : ℝ) :
    dist (!₂[cos a, sin a] : Plane) !₂[cos b, sin b] = 2 * |sin ((a - b) / 2)| := by
  simpa using NyushiMath.dist_of_sub_eq_smul (O := 0) (X := !₂[cos a, sin a])
    (Y := !₂[cos b, sin b]) zero_le_one (by simp) (by simp)

/-- A = (cos(π/2), sin(π/2))，B = (cos(7π/6), sin(7π/6))。 -/
theorem A_eq_and_B_eq :
    A = !₂[cos (π / 2), sin (π / 2)] ∧ B = !₂[cos (7 * π / 6), sin (7 * π / 6)] := by
  rw [cos_pi_div_two, sin_pi_div_two, NyushiMath.cos_seven_pi_div_six,
    NyushiMath.sin_seven_pi_div_six, NyushiMath.eq_vec_iff_fin_two, NyushiMath.eq_vec_iff_fin_two]
  simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨⟨trivial, trivial⟩, by ring, by ring⟩

/-- 積和公式：P(cos θ, sin θ) のとき l = |1 - 2cos(θ - 5π/6)|。 -/
theorem l_eq (θ : ℝ) : l !₂[cos θ, sin θ] = |1 - 2 * cos (θ - 5 * π / 6)| := by
  rw [l, A_eq_and_B_eq.1, A_eq_and_B_eq.2, dist_cos_sin, dist_cos_sin]
  set α := (π / 2 - θ) / 2
  set β := (7 * π / 6 - θ) / 2
  have h1 : cos (α - β) = 1 / 2 := by
    rw [show α - β = -(π / 3) by simp only [α, β]; ring, cos_neg, cos_pi_div_three]
  have h2 : cos (α + β) = cos (θ - 5 * π / 6) := by
    rw [show α + β = -(θ - 5 * π / 6) by simp only [α, β]; ring, cos_neg]
  have h3 := cos_sub α β
  have h4 := cos_add α β
  rw [show 2 * |sin α| * (2 * |sin β|) = |4 * (sin α * sin β)| by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring]
  congr 1
  linarith

/-- -1 ≤ cos(θ - 5π/6) ≤ 1 より l = |1 - 2cos(θ - 5π/6)| ≤ 3。 -/
theorem l_le_three (θ : ℝ) : l !₂[cos θ, sin θ] ≤ 3 := by
  rw [l_eq, abs_le]
  constructor <;> linarith [neg_one_le_cos (θ - 5 * π / 6), cos_le_one (θ - 5 * π / 6)]

/-- l = 3 となるのは cos(θ - 5π/6) = -1 のとき，つまり (cos θ, sin θ) = (√3/2, -1/2) のときに
限る。 -/
theorem eq_of_l_eq_three (θ : ℝ) (hl : l !₂[cos θ, sin θ] = 3) :
    (!₂[cos θ, sin θ] : Plane) = !₂[√3 / 2, -1 / 2] := by
  obtain ⟨φ, rfl⟩ : ∃ φ, θ = φ + 5 * π / 6 := ⟨θ - 5 * π / 6, by ring⟩
  rw [l_eq, show φ + 5 * π / 6 - 5 * π / 6 = φ by ring] at hl
  have hc : cos φ = -1 := by
    rcases eq_or_eq_neg_of_abs_eq hl with h | h
    · linarith
    · linarith [cos_le_one φ]
  have hs : sin φ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sin_sq_add_cos_sq φ])
  rw [NyushiMath.eq_vec_iff_fin_two, cos_add, sin_add, hc, hs, NyushiMath.cos_five_pi_div_six,
    NyushiMath.sin_five_pi_div_six]
  constructor <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- 別解（三角関数）：l の値を最大にする点 C は C(√3/2, -1/2) ただ1つで，AC · BC = 3。 -/
theorem main : maximizers = {!₂[√3 / 2, -1 / 2]} ∧ IsGreatest (l '' S) 3 := by
  obtain ⟨hS, hl⟩ := C_mem_and_l_eq
  have hG : IsGreatest (l '' S) 3 := by
    refine ⟨⟨_, hS, hl⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨θ, rfl⟩ := exists_eq_cos_sin hP
    exact l_le_three θ
  refine ⟨?_, hG⟩
  ext P
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hP, hmax⟩
    have h₁ : 3 ≤ l P := hl ▸ hmax.2 ⟨_, hS, rfl⟩
    obtain ⟨θ, rfl⟩ := exists_eq_cos_sin hP
    exact eq_of_l_eq_three θ (le_antisymm (l_le_three θ) h₁)
  · rintro rfl
    refine ⟨hS, ?_⟩
    rw [hl]
    exact hG

end Alt.Trigonometric

namespace Alt.CosineLaw

/-- ∠APB = π/3 のとき，余弦定理より 3 = AB² = AP² + BP² - AP · BP。 -/
theorem sq_add_sq_of_angle_eq_pi_div_three {P : Plane} (h : ∠ A P B = π / 3) :
    dist A P ^ 2 + dist B P ^ 2 - dist A P * dist B P = 3 := by
  have hc := law_cos A P B
  rw [h, cos_pi_div_three, dist_A_B, Real.mul_self_sqrt (by norm_num)] at hc
  linarith

/-- ∠APB = 2π/3 のとき，余弦定理より 3 = AB² = AP² + BP² + AP · BP。 -/
theorem sq_add_sq_of_angle_eq_two_pi_div_three {P : Plane} (h : ∠ A P B = 2 * π / 3) :
    dist A P ^ 2 + dist B P ^ 2 + dist A P * dist B P = 3 := by
  have hc := law_cos A P B
  rw [h, NyushiMath.cos_two_pi_div_three, dist_A_B, Real.mul_self_sqrt (by norm_num)] at hc
  linarith

/-- ∠APB = 2π/3 のとき，3 = AP² + BP² + AP · BP ≧ 3 AP · BP より l ≤ 1。 -/
theorem l_le_one {P : Plane} (h : ∠ A P B = 2 * π / 3) : l P ≤ 1 := by
  rw [l]
  linarith [sq_add_sq_of_angle_eq_two_pi_div_three h, two_mul_le_add_sq (dist A P) (dist B P)]

/-- S 上の点 P に対し l ≤ 3。P = A，B のときは l = 0，∠APB = π/3 のときは
3 = AP² + BP² - AP · BP ≧ AP · BP（相加・相乗平均の関係），∠APB = 2π/3 のときは l ≤ 1。 -/
theorem l_le_three {P : Plane} (hP : P ∈ S) : l P ≤ 3 := by
  by_cases hPA : P = A
  · rw [hPA, l, dist_self, zero_mul]
    norm_num
  by_cases hPB : P = B
  · rw [hPB, l, dist_self, mul_zero]
    norm_num
  rcases angle_APB hP hPA hPB with h | h
  · rw [l]
    linarith [sq_add_sq_of_angle_eq_pi_div_three h, two_mul_le_add_sq (dist A P) (dist B P)]
  · linarith [l_le_one h]

/-- S 上の点 P で l = 3 となるのは，∠APB = π/3 かつ AP = BP のときで，AP = BP = √3 = AB
（△PAB は正三角形）。 -/
theorem dist_eq_of_l_eq_three {P : Plane} (hP : P ∈ S) (hl : l P = 3) :
    dist A P = √3 ∧ dist B P = √3 := by
  have hPA : P ≠ A := by
    rintro rfl
    rw [l, dist_self, zero_mul] at hl
    norm_num at hl
  have hPB : P ≠ B := by
    rintro rfl
    rw [l, dist_self, mul_zero] at hl
    norm_num at hl
  have h := (angle_APB hP hPA hPB).resolve_right fun h ↦ by linarith [l_le_one h]
  have hc := sq_add_sq_of_angle_eq_pi_div_three h
  rw [l] at hl
  -- 等号成立：(AP - BP)² = 3 - AP · BP = 0
  have heq : dist A P = dist B P :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hc - hl))
  have hB : dist B P = √3 := by
    rw [heq] at hl
    rw [← hl, Real.sqrt_mul_self dist_nonneg]
  exact ⟨heq.trans hB, hB⟩

/-- S 上の点 P で l = 3 となるのは P = (√3/2, -1/2) のときに限る：P(x, y) とおくと
AP² = 2 - 2y = 3，BP² = 2 + √3 x + y = 3。 -/
theorem eq_of_l_eq_three {P : Plane} (hP : P ∈ S) (hl : l P = 3) :
    P = !₂[√3 / 2, -1 / 2] := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨hA, hB⟩ := dist_eq_of_l_eq_three hP hl
  have hy := Alt.Coordinate.dist_A_sq hP
  have hx := Alt.Coordinate.dist_B_sq hP
  rw [hA, h3] at hy
  rw [hB, h3] at hx
  rw [NyushiMath.eq_vec_iff_fin_two]
  constructor
  · linear_combination (-√3 / 3) * hx - (√3 / 6) * hy - (P 0 / 3) * h3
  · linarith

/-- 別解（余弦定理と相加・相乗平均の関係）：l の値を最大にする点 C は C(√3/2, -1/2) ただ1つで，
AC · BC = 3。 -/
theorem main : maximizers = {!₂[√3 / 2, -1 / 2]} ∧ IsGreatest (l '' S) 3 := by
  obtain ⟨hS, hl⟩ := C_mem_and_l_eq
  exact (NyushiMath.isGreatest_and_sep_eq_singleton_of_le hS hl (fun _ hP ↦ l_le_three hP)
    fun _ hP h ↦ eq_of_l_eq_three hP h).symm

end Alt.CosineLaw

end NyushiMath.Tohoku.Y2025.LateHumanities.Problem03
