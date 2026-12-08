module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Triangle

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
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- 点 P が S 上にあることは x² + y² = 1 と同値。 -/
theorem mem_S_iff (P : Plane) : P ∈ S ↔ P 0 ^ 2 + P 1 ^ 2 = 1 := by
  rw [S, Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg zero_le_one, dist_sq_eq]
  simp

/-- 点 X が (u, v) であることは，X の x 座標が u，y 座標が v であること。 -/
theorem eq_iff_coord (X : Plane) (u v : ℝ) : X = !₂[u, v] ↔ X 0 = u ∧ X 1 = v := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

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
  rw [hA, hB, mul_one, mul_one, hr] at h
  have hc : cos (∠ A 0 B) = cos (2 * π / 3) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three, h]
    norm_num
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [pi_pos]⟩ hc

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
  · rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- P が S 上の A，B と異なる点のとき，△PAB の面積 T は T = (1/2) AP · BP sin∠APB = (√3/4) l。 -/
theorem area_PAB {P : Plane} (hP : P ∈ S) (hPA : P ≠ A) (hPB : P ≠ B) :
    (volume (convexHull ℝ {P, A, B})).toReal = √3 / 4 * l P := by
  rw [NyushiMath.area_triangle_sin, sin_angle_APB hP hPA hPB, l, dist_comm A P, dist_comm B P]
  ring

/-- AB = √3。 -/
theorem dist_A_B : dist A B = √3 := by
  rw [← sqrt_sq dist_nonneg, dist_sq_eq]
  congr 1
  simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- △PAB の面積 T は，底辺 AB と，P と直線 AB：√3x - y + 1 = 0 の距離 d を高さとして
T = (1/2) AB · d。 -/
theorem area_PAB_eq_height (P : Plane) :
    (volume (convexHull ℝ {P, A, B})).toReal =
      1 / 2 * dist A B * infDist P {X : Plane | √3 * X 0 - X 1 + 1 = 0} := by
  have hset : {X : Plane | √3 * X 0 - X 1 + 1 = 0} = {X | √3 * X 0 + (-1) * X 1 + 1 = 0} := by
    ext X
    simp only [Set.mem_ofPred_eq, neg_one_mul, ← sub_eq_add_neg]
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [NyushiMath.area_triangle_sin, mul_comm (dist P A * dist P B),
    NyushiMath.sin_angle_mul_dist_mul_dist, dist_A_B, hset,
    NyushiMath.infDist_line P (Or.inl (by positivity)) 1,
    show √3 ^ 2 + (-1) ^ 2 = (2 : ℝ) ^ 2 by rw [h3]; norm_num, sqrt_sq (by norm_num)]
  have hc : (A 0 - P 0) * (B 1 - P 1) - (B 0 - P 0) * (A 1 - P 1) =
      √3 / 2 * (√3 * P 0 + -1 * P 1 + 1) := by
    simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination (-1 / 2 : ℝ) * P 0 * h3
  rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √3 / 2)]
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
  rw [← sqrt_sq dist_nonneg, dist_sq_eq, show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by
    rw [sqrt_sq (by norm_num)]]
  congr 1
  simp only [PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- S 上の点 P に対し PM ≤ PO + OM = 1 + 1/2 = 3/2。 -/
theorem dist_M_le {P : Plane} (hP : P ∈ S) : dist P !₂[-√3 / 4, 1 / 4] ≤ 3 / 2 := by
  have h := dist_triangle P 0 !₂[-√3 / 4, 1 / 4]
  rw [Metric.mem_sphere.1 hP, dist_O_M] at h
  linarith

/-- S 上の点 P で PM = 3/2 となるのは，M，O，P がこの順に一直線上にあるとき，
つまり P = (√3/2, -1/2) のときに限る。 -/
theorem eq_of_dist_M_eq {P : Plane} (hP : P ∈ S) (h : dist P !₂[-√3 / 4, 1 / 4] = 3 / 2) :
    P = !₂[√3 / 2, -1 / 2] := by
  have hO := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x := (!₂[-√3 / 4, 1 / 4] : Plane))
    (y := 0) (z := P) (r := 1 / 3)
    (by rw [dist_comm, dist_O_M, dist_comm, h]; norm_num)
    (by rw [dist_comm, Metric.mem_sphere.1 hP, dist_comm, h]; norm_num)
  rw [AffineMap.lineMap_apply_module'] at hO
  have h0 := congrArg (· 0) hO
  have h1 := congrArg (· 1) hO
  simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  rw [eq_iff_coord]
  constructor <;> linarith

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
  constructor <;> rw [← sqrt_sq dist_nonneg, dist_sq_eq] <;> congr 1 <;>
    simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    nlinarith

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
    rw [eq_iff_coord]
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
  rw [mem_S_iff] at hP
  set z : ℂ := ⟨P 0, P 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
    exact (congrArg Real.sqrt hP).trans sqrt_one
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  refine ⟨Complex.arg z, ?_⟩
  rw [eq_iff_coord, Complex.cos_arg hz0, Complex.sin_arg, hz, div_one, div_one]
  exact ⟨rfl, rfl⟩

/-- 弦の長さ：2点 (cos a, sin a)，(cos b, sin b) の距離は 2|sin((a - b)/2)|。 -/
theorem dist_cos_sin (a b : ℝ) :
    dist (!₂[cos a, sin a] : Plane) !₂[cos b, sin b] = 2 * |sin ((a - b) / 2)| := by
  rw [← sqrt_sq dist_nonneg, dist_sq_eq, ← sqrt_sq (by positivity : 0 ≤ 2 * |sin ((a - b) / 2)|)]
  congr 1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 := cos_sub a b
  have h2 := cos_two_mul ((a - b) / 2)
  rw [show 2 * ((a - b) / 2) = a - b by ring] at h2
  rw [mul_pow, sq_abs]
  nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b, sin_sq_add_cos_sq ((a - b) / 2)]

/-- A = (cos(π/2), sin(π/2))，B = (cos(7π/6), sin(7π/6))。 -/
theorem A_eq_and_B_eq :
    A = !₂[cos (π / 2), sin (π / 2)] ∧ B = !₂[cos (7 * π / 6), sin (7 * π / 6)] := by
  rw [cos_pi_div_two, sin_pi_div_two, show 7 * π / 6 = π / 6 + π by ring, cos_add_pi, sin_add_pi,
    cos_pi_div_six, sin_pi_div_six, eq_iff_coord, eq_iff_coord]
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
  have h5c : cos (5 * π / 6) = -(√3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
  have h5s : sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]
  rw [eq_iff_coord, cos_add, sin_add, hc, hs, h5c, h5s]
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

end NyushiMath.Tohoku.Y2025.LateHumanities.Problem03
