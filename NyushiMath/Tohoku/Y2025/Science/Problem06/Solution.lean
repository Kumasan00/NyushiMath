module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Polygon
import NyushiMath.Lib.RegularPolygon
import NyushiMath.Lib.Trigonometric

/-!
# 東北大学 2025年度入試 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem06

open EuclideanGeometry MeasureTheory Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- K = A₀A₁A₂A₃A₄ が1辺の長さが1の正五角形：へこみのない五角形（各辺を通る直線に関して，
残りの頂点がすべて同じ側にある）で，辺の長さがすべて1，内角の大きさがすべて等しい。
添字は mod 5 で考える。 -/
def IsRegularPentagon (A : Fin 5 → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, A i, A (i + 1)].SSameSide (A j) (A k)) ∧
    (∀ i, dist (A i) (A (i + 1)) = 1) ∧
    ∀ i j, ∠ (A (i - 1)) (A i) (A (i + 1)) = ∠ (A (j - 1)) (A j) (A (j + 1))

/-- 1辺の長さが1の正五角形が存在する：円に内接する正 N 角形の存在で，N = 5，半径
r = 1/(2 sin(π/5)) とする（1辺の長さは 2r sin(π/5) = 1）。外接円の中心の存在は
`exists_circumcenter`。 -/
theorem exists_isRegularPentagon : ∃ A : Fin 5 → Plane, IsRegularPentagon A := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hs : 0 < sin (π / 5) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hr : 0 < 1 / (2 * sin (π / 5)) := by positivity
  obtain ⟨V, -, -, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon 5 (by norm_num)
    (0 : Plane) (EuclideanSpace.single 0 (1 / (2 * sin (π / 5)))) hr (by simp [hs.le])
  refine ⟨V, hconv, fun i ↦ ?_, hangle⟩
  rw [hside]
  push_cast
  field_simp

/-- O は K の外接円の中心：5つの頂点から等距離にある点。 -/
def IsCircumcenter (A : Fin 5 → Plane) (O : Plane) : Prop :=
  ∀ i, dist (A i) O = dist (A 0) O

/-- K の周：5辺の和集合。 -/
def perimeter (A : Fin 5 → Plane) : Set Plane := ⋃ i, segment ℝ (A i) (A (i + 1))

/-- P：K の周で囲まれた図形。K の周上にない点のうち，周の補集合で属する連結成分が有界なもの全体の
閉包（囲まれた図形は境界を含む）。 -/
def P (A : Fin 5 → Plane) : Set Plane :=
  closure {p | p ∉ perimeter A ∧ Bornology.IsBounded (connectedComponentIn (perimeter A)ᶜ p)}

/-- 点 O の周りに角 θ だけ（反時計まわりに）回転させる写像。 -/
noncomputable def rotate (O : Plane) (θ : ℝ) (p : Plane) : Plane :=
  !₂[O 0 + (p 0 - O 0) * cos θ - (p 1 - O 1) * sin θ,
    O 1 + (p 0 - O 0) * sin θ + (p 1 - O 1) * cos θ]

/-- P_θ：P を O の周りに角 θ だけ回転して得られる図形。 -/
noncomputable def Pθ (A : Fin 5 → Plane) (O : Plane) (θ : ℝ) : Set Plane := rotate O θ '' P A

/-- ℓ_θ：P と P_θ の共通部分の周の長さ（共通部分の境界の1次元ハウスドルフ測度）。 -/
noncomputable def ℓ (A : Fin 5 → Plane) (O : Plane) (θ : ℝ) : ℝ :=
  (μH[1] (frontier (P A ∩ Pθ A O θ))).toReal

/-- 平面の2点の距離の2乗は，座標の差の2乗の和。 -/
theorem dist_sq_coord (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [NyushiMath.dist_sq_eq_fin_two]

/-- cos(3π/5) = -(√5 - 1)/4（cos 108° の値）。 -/
theorem cos_three_pi_div_five : cos (3 * π / 5) = -(√5 - 1) / 4 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [show 3 * π / 5 = π - 2 * (π / 5) by ring, cos_pi_sub, cos_two_mul, cos_pi_div_five]
  linear_combination -h5 / 8

/-- PQ = 1 のとき，X，Y が直線 PQ に関して同じ側にある（直線上にない）ならば，ベクトル PQ と
PX，PY の外積は同符号（積が正）。 -/
theorem cross_mul_cross_pos {P Q X Y : Plane} (hPQ : dist P Q = 1)
    (h : line[ℝ, P, Q].SSameSide X Y) :
    0 < ((Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)) *
      ((Q 0 - P 0) * (Y 1 - P 1) - (Q 1 - P 1) * (Y 0 - P 0)) :=
  NyushiMath.cross_mul_cross_pos_of_sSameSide (dist_ne_zero.1 (by rw [hPQ]; norm_num)) h

/-- 正五角形の内角は 3π/5（108°）：正 N 角形の内角 (N - 2)π/N で N = 5 の場合。 -/
theorem interior_angle {A : Fin 5 → Plane} (hA : IsRegularPentagon A) (i : Fin 5) :
    ∠ (A (i - 1)) (A i) (A (i + 1)) = 3 * π / 5 := by
  obtain ⟨hconv, hside, hang⟩ := hA
  rw [NyushiMath.angle_regularPolygon (by norm_num) hconv (fun i j ↦ by rw [hside i, hside j])
    hang i]
  norm_num

/-- ∠ABC = 3π/5 は鈍角なので，AB = BC = 1 のとき AC > 1（余弦定理で AC² > AB² + BC²）。 -/
theorem one_lt_dist_of_obtuse {A B C : Plane} (hAB : dist A B = 1) (hBC : dist B C = 1)
    (hB : ∠ A B C = 3 * π / 5) : 1 < dist A C := by
  have hA : A ≠ B := dist_ne_zero.1 (by rw [hAB]; exact one_ne_zero)
  have hC : C ≠ B := (dist_ne_zero.1 (by rw [hBC]; exact one_ne_zero)).symm
  have h := (NyushiMath.pi_div_two_lt_angle_iff_dist_sq hA hC).1
    (show π / 2 < ∠ A B C by rw [hB]; linarith [pi_pos])
  rw [dist_comm B A, hAB, hBC] at h
  nlinarith [dist_nonneg (x := A) (y := C)]

/-- 対角線 PQ（PQ > 1）上に PD = 1 となる点 D をとると，D は P と Q の間にあり DQ = PQ - 1。 -/
theorem exists_point_on_diagonal {P Q : Plane} (h : 1 < dist P Q) :
    ∃ D, Sbtw ℝ P D Q ∧ dist P D = 1 ∧ dist D Q = dist P Q - 1 := by
  have hd : 0 < dist P Q := by linarith
  refine ⟨AffineMap.lineMap P Q (1 / dist P Q), ?_, ?_, ?_⟩
  · refine sbtw_lineMap_iff.2 ⟨dist_pos.1 hd, ?_, ?_⟩
    · positivity
    · exact (div_lt_one hd).2 h
  · rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
      inv_mul_cancel₀ hd.ne']
  · have hlt : 1 / dist P Q < 1 := (div_lt_one hd).2 h
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hlt), sub_mul, one_div,
      inv_mul_cancel₀ hd.ne', one_mul]

/-- 三角形 B₀B₁D は B₀B₁ = B₀D = 1 の二等辺三角形で頂角 ∠B₁B₀D = π/5 なので底角は 2π/5，
よって ∠B₁DB₂ = π - 2π/5 = 3π/5。 -/
theorem angle_at_point {B₀ B₁ B₂ D : Plane} (hD : Sbtw ℝ B₀ D B₂) (h₁ : dist B₀ B₁ = 1)
    (h₂ : dist B₀ D = 1) (hA : ∠ B₁ B₀ B₂ = π / 5) : ∠ B₁ D B₂ = 3 * π / 5 := by
  have hray : ∠ B₁ B₀ D = π / 5 := by rw [hD.angle_eq_right B₁, hA]
  have hbase := NyushiMath.angle_eq_pi_sub_div_two_of_dist_eq (A := D) (B := B₀) (C := B₁)
    (by rw [h₁, h₂]) hD.ne_left
  rw [angle_comm D B₀ B₁, hray] at hbase
  have hsupp := angle_add_angle_eq_pi_of_angle_eq_pi B₁ hD.angle₁₂₃_eq_pi
  rw [angle_comm B₁ D B₀, hbase] at hsupp
  linarith

/-- △B₀B₁B₂ ∽ △B₁DB₂（2角が等しい）より B₀B₂ : B₁B₂ = B₁B₂ : DB₂。 -/
theorem dist_mul_dist_of_similar {B₀ B₁ B₂ D : Plane} (hcol : ¬ Collinear ℝ {B₀, B₁, B₂})
    (h₁ : ∠ B₀ B₁ B₂ = ∠ B₁ D B₂) (h₂ : ∠ B₁ B₂ B₀ = ∠ D B₂ B₁) :
    dist B₀ B₂ * dist D B₂ = dist B₁ B₂ ^ 2 := by
  obtain ⟨r, -, hr⟩ := similar_iff_exists_pos_dist_eq.1 (similar_of_angle_angle hcol h₁ h₂)
  have h02 := hr 0 2
  have h12 := hr 1 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h02 h12
  linear_combination dist D B₂ * h02 - dist B₁ B₂ * h12

/-- x : 1 = 1 : (x - 1)，すなわち x(x - 1) = 1 で x > 0 ならば x = (1 + √5)/2。 -/
theorem eq_of_mul_sub_one {x : ℝ} (hx : 0 < x) (h : x * (x - 1) = 1) : x = (1 + √5) / 2 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hfac : (x - (1 + √5) / 2) * (x - (1 - √5) / 2) = 0 := by
    linear_combination h - h5 / 4
  rcases mul_eq_zero.1 hfac with h' | h'
  · linarith
  · nlinarith [Real.sqrt_nonneg 5]

/-- (1) K の対角線の長さは (1 + √5)/2。 -/
theorem part1 (A : Fin 5 → Plane) (hA : IsRegularPentagon A) (i : Fin 5) :
    dist (A i) (A (i + 2)) = (1 + √5) / 2 := by
  have hside := hA.2.1
  have h2 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have h₁ : dist (A i) (A (i + 1)) = 1 := hside i
  have h₂ : dist (A (i + 1)) (A (i + 2)) = 1 := by rw [← h2]; exact hside (i + 1)
  have hθ : ∠ (A i) (A (i + 1)) (A (i + 2)) = 3 * π / 5 := by
    have h' := interior_angle hA (i + 1)
    rwa [add_sub_cancel_right, h2] at h'
  -- 三角形 A_iA_{i+1}A_{i+2} は頂角 3π/5 の二等辺三角形で，底角は π/5
  have hne₀ : A i ≠ A (i + 1) := dist_pos.1 (by rw [h₁]; norm_num)
  have hne₂ : A (i + 2) ≠ A (i + 1) := dist_pos.1 (by rw [dist_comm, h₂]; norm_num)
  have hb₀ : ∠ (A (i + 1)) (A i) (A (i + 2)) = π / 5 := by
    rw [NyushiMath.angle_eq_pi_sub_div_two_of_dist_eq (by rw [dist_comm, h₁, h₂]) hne₀, hθ]; ring
  have hb₂ : ∠ (A (i + 1)) (A (i + 2)) (A i) = π / 5 := by
    rw [NyushiMath.angle_eq_pi_sub_div_two_of_dist_eq (by rw [h₂, dist_comm, h₁]) hne₂,
      angle_comm, hθ]; ring
  -- 対角線 A_iA_{i+2} 上に A_iD = 1 となる点 D をとり，△A_iA_{i+1}A_{i+2} ∽ △A_{i+1}DA_{i+2} を示す
  have hgt := one_lt_dist_of_obtuse h₁ h₂ hθ
  obtain ⟨D, hD, hD₁, hD₂⟩ := exists_point_on_diagonal hgt
  have hθD := angle_at_point hD (by rw [h₁]) hD₁ hb₀
  have hb₂D : ∠ D (A (i + 2)) (A (i + 1)) = π / 5 := by
    rw [hD.symm.angle_eq_left, angle_comm, hb₂]
  have hcol : ¬ Collinear ℝ {A i, A (i + 1), A (i + 2)} := by
    rw [NyushiMath.collinear_iff_angle hne₀ hne₂, hθ]
    rintro (h | h) <;> linarith [pi_pos]
  have hsim := dist_mul_dist_of_similar hcol (hθ.trans hθD.symm)
    (by rw [hb₂, hb₂D])
  rw [hD₂, h₂] at hsim
  exact eq_of_mul_sub_one (by linarith) (by linarith)

namespace Alt.CosineLaw

/-- (1) 別解（余弦定理）：内角 3π/5 と余弦定理より，K の対角線の長さは (1 + √5)/2。 -/
theorem part1 (A : Fin 5 → Plane) (hA : IsRegularPentagon A) (i : Fin 5) :
    dist (A i) (A (i + 2)) = (1 + √5) / 2 := by
  have hside := hA.2.1
  have h := law_cos (A i) (A (i + 1)) (A (i + 2))
  have h2 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
  have h₂ : dist (A (i + 2)) (A (i + 1)) = 1 := by
    rw [dist_comm, ← h2]
    exact hside (i + 1)
  have hθ : ∠ (A i) (A (i + 1)) (A (i + 2)) = 3 * π / 5 := by
    have h' := interior_angle hA (i + 1)
    rwa [add_sub_cancel_right, h2] at h'
  rw [hside i, h₂, hθ, cos_three_pi_div_five] at h
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  linear_combination h - h5 / 4

end Alt.CosineLaw

/-! ### 回転 -/

/-- 点 x の，O から見た (cos α, sin α) 方向の成分（ベクトル Ox と単位ベクトルの内積）。 -/
noncomputable def proj (O : Plane) (α : ℝ) (x : Plane) : ℝ :=
  (x 0 - O 0) * cos α + (x 1 - O 1) * sin α

/-- rotate O (-θ) で戻した点の成分：proj O α (rotate O (-θ) x) = proj O (α + θ) x。 -/
theorem proj_rotate_neg (O : Plane) (α θ : ℝ) (x : Plane) :
    proj O α (rotate O (-θ) x) = proj O (α + θ) x := by
  simp [proj, rotate, cos_add, sin_add]
  ring

/-- rotate O (-θ) は rotate O θ の左逆写像。 -/
theorem rotate_neg_rotate (O : Plane) (θ : ℝ) (x : Plane) : rotate O (-θ) (rotate O θ x) = x := by
  have h := sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · simp [rotate]
    linear_combination (x 0 - O 0) * h
  · simp [rotate]
    linear_combination (x 1 - O 1) * h

/-- rotate O (-θ) は rotate O θ の右逆写像。 -/
theorem rotate_rotate_neg (O : Plane) (θ : ℝ) (x : Plane) : rotate O θ (rotate O (-θ) x) = x := by
  simpa using rotate_neg_rotate O (-θ) x

/-- 半平面の共通部分を O の周りに θ 回転すると，法線の角が θ 増える。 -/
theorem rotate_image {ι : Type*} (O : Plane) (θ : ℝ) (α : ι → ℝ) (r : ℝ) :
    rotate O θ '' {x | ∀ k, proj O (α k) x ≤ r} = {x | ∀ k, proj O (α k + θ) x ≤ r} := by
  rw [Set.image_eq_preimage_of_inverse (rotate_neg_rotate O θ) (rotate_rotate_neg O θ)]
  ext x
  simp [proj_rotate_neg]

/-! ### 正五角形を半平面の共通部分で表す -/

/-- 正五角形の辺ベクトルは単位ベクトル。 -/
theorem edge_unit {A : Fin 5 → Plane} (hA : IsRegularPentagon A) (k : Fin 5) :
    (A (k + 1) 0 - A k 0) ^ 2 + (A (k + 1) 1 - A k 1) ^ 2 = 1 := by
  have h := dist_sq_coord (A (k + 1)) (A k)
  rw [dist_comm, hA.2.1 k] at h
  linarith

/-- 正五角形の辺ベクトルは，一定の回転（余弦 cos(2π/5)，正弦 s = ±sin(2π/5)）で次の辺ベクトルに
移る（外角 72° で，へこみがないので回る向きが一定）。 -/
theorem edge_rotate_all {A : Fin 5 → Plane} (hA : IsRegularPentagon A) :
    ∃ s, s ^ 2 = sin (2 * π / 5) ^ 2 ∧ ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1) := by
  -- 頂点は中心のまわりの角 ±2π/5 の回転 z で移り合う（正 N 角形で N = 5 の場合）
  obtain ⟨z, c, hz1, hzre, -, -, hrot⟩ := NyushiMath.exists_rotation_regularPolygon (by norm_num)
    hA.1 (fun i j ↦ by rw [hA.2.1 i, hA.2.1 j]) hA.2.2
  simp only [Nat.cast_ofNat] at hzre
  refine ⟨z.im, ?_, fun k ↦ ?_⟩
  · have h := Complex.sq_norm z
    rw [hz1, Complex.normSq_apply] at h
    rw [sin_sq, ← hzre]
    linear_combination -h
  · have r1 := congrArg Complex.re (hrot (k + 1))
    have i1 := congrArg Complex.im (hrot (k + 1))
    have r0 := congrArg Complex.re (hrot k)
    have i0 := congrArg Complex.im (hrot k)
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] at r1 i1 r0 i0
    constructor
    · linear_combination r1 - r0 + (A (k + 1) 0 - A k 0) * hzre
    · linear_combination i1 - i0 + (A (k + 1) 1 - A k 1) * hzre

/-- 外接円の中心 O は各辺の垂直二等分線上にある：(O - A_k)·(A_{k+1} - A_k) = 1/2。 -/
theorem circumcenter_dot {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) (k : Fin 5) :
    (O 0 - A k 0) * (A (k + 1) 0 - A k 0) + (O 1 - A k 1) * (A (k + 1) 1 - A k 1) = 1 / 2 := by
  have h1 := dist_sq_coord (A k) O
  have h2 := dist_sq_coord (A (k + 1)) O
  rw [hO k] at h1
  rw [hO (k + 1)] at h2
  linear_combination (h2 - h1 + edge_unit hA k) / 2

/-- O から各辺の直線への（向きつきの）距離は一定：s × (辺ベクトルと A_k O の外積) = (1 + cos(2π/5))/2。 -/
theorem circumcenter_cross {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) {s : ℝ} (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) (k : Fin 5) :
    s * ((A (k + 1) 0 - A k 0) * (O 1 - A k 1) - (A (k + 1) 1 - A k 1) * (O 0 - A k 0)) =
      (1 + cos (2 * π / 5)) / 2 := by
  have e0 := circumcenter_dot hA hO k
  have e1 := circumcenter_dot hA hO (k + 1)
  obtain ⟨he0, he1⟩ := hs k
  linear_combination e1 - (O 0 - A (k + 1) 0) * he0 - (O 1 - A (k + 1) 1) * he1 -
    cos (2 * π / 5) * e0 + cos (2 * π / 5) * edge_unit hA k

/-- 辺の直線に関して，頂点はすべて同じ側（s × 外積 ≥ 0 の側）にある。 -/
theorem vertex_inside {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {s : ℝ} (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) (j k : Fin 5) :
    0 ≤ s * ((A (k + 1) 0 - A k 0) * (A j 1 - A k 1) - (A (k + 1) 1 - A k 1) * (A j 0 - A k 0)) :=
        by
  by_cases hjk : j = k
  · rw [hjk]; simp
  by_cases hjk1 : j = k + 1
  · rw [hjk1]; exact le_of_eq (by ring)
  have n1 : ∀ k : Fin 5, k + 1 + 1 ≠ k := by decide
  have n2 : ∀ k : Fin 5, k + 1 + 1 ≠ k + 1 := by decide
  have h := cross_mul_cross_pos (hA.2.1 k) (hA.1 k (k + 1 + 1) j (n1 k) (n2 k) hjk hjk1)
  have hcr : (A (k + 1) 0 - A k 0) * (A (k + 1 + 1) 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (A (k + 1 + 1) 0 - A k 0) = s := by
    obtain ⟨h0, h1⟩ := hs k
    linear_combination (A (k + 1) 0 - A k 0) * h1 - (A (k + 1) 1 - A k 1) * h0 +
      s * edge_unit hA k
  rw [hcr] at h
  exact h.le

/-- 各辺の直線に関して頂点と同じ側（s × 外積 ≥ 0 の側）にある点全体は凸。 -/
theorem convex_inside (A : Fin 5 → Plane) (s : ℝ) :
    Convex ℝ {x : Plane | ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0))} := by
  intro x hx y hy a b ha hb hab k
  have h1 := hx k
  have h2 := hy k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e : s * ((A (k + 1) 0 - A k 0) * (a * x 1 + b * y 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (a * x 0 + b * y 0 - A k 0)) =
      a * (s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0))) +
      b * (s * ((A (k + 1) 0 - A k 0) * (y 1 - A k 1) -
        (A (k + 1) 1 - A k 1) * (y 0 - A k 0))) := by
    linear_combination (s * ((A (k + 1) 0 - A k 0) * A k 1 - (A (k + 1) 1 - A k 1) * A k 0)) * hab
  rw [e]
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

/-- 三角形分割の係数：辺 k の座標系（辺ベクトル方向の成分 p，垂直方向の成分 q）で，点が辺 k の
内側にあり，辺 k の直線への距離が隣の辺 k ± 1 の直線への距離以下ならば，点は三角形 O A_k A_{k+1}
に入る（係数 α = -sq/(1+c) - p，β = -sq/(1+c) + p が 0 以上で α + β ≤ 1）。 -/
theorem fan_coeffs {c s p q qa : ℝ} (hc : 0 < c) (hc1 : c < 1) (hs : s ^ 2 = 1 - c ^ 2)
    (hqa : s * qa = -(1 + c) / 2) (h0 : 0 ≤ s * (q - qa))
    (h1 : s * (q - qa) ≤ s * (c * (q - qa) - s * (p - 1 / 2)))
    (h2 : s * (q - qa) ≤ s * (c * (q - qa) + s * (p + 1 / 2))) :
    0 ≤ -(s * q) / (1 + c) - p ∧ 0 ≤ -(s * q) / (1 + c) + p ∧
      (-(s * q) / (1 + c) - p) + (-(s * q) / (1 + c) + p) ≤ 1 := by
  have hc0 : 0 < 1 + c := by linarith
  have k1 : (1 - c) * (s * q + (1 + c) * p) ≤ (1 - c) * 0 := by
    linear_combination h1 + (1 - c) * hqa - (p - 1 / 2) * hs
  have k2 : (1 - c) * (s * q - (1 + c) * p) ≤ (1 - c) * 0 := by
    linear_combination h2 + (1 - c) * hqa + (p + 1 / 2) * hs
  have k1' := le_of_mul_le_mul_left k1 (by linarith)
  have k2' := le_of_mul_le_mul_left k2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_sub' hc0.ne', le_div_iff₀ hc0]; linarith
  · rw [div_add' _ _ _ hc0.ne', le_div_iff₀ hc0]; linarith
  · rw [← sub_nonneg]
    have : 1 - ((-(s * q) / (1 + c) - p) + (-(s * q) / (1 + c) + p)) =
        (1 + c + 2 * (s * q)) / (1 + c) := by field_simp; ring
    rw [this]
    apply div_nonneg _ hc0.le
    linarith

/-- 三角形 O A_k A_{k+1} の点は5頂点の凸包に含まれる（O が凸包に含まれることと凸性）。 -/
theorem mem_hull_of_combo {A : Fin 5 → Plane} {O x : Plane} (hO : O ∈ convexHull ℝ (Set.range A))
    (k : Fin 5) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hx : x = (1 - α - β) • O + α • A k + β • A (k + 1)) : x ∈ convexHull ℝ (Set.range A) := by
  have h := (convex_convexHull ℝ (Set.range A)).sum_mem (t := Finset.univ)
    (w := ![1 - α - β, α, β]) (z := ![O, A k, A (k + 1)])
    (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (fun i _ ↦ by
      fin_cases i
      · exact hO
      · exact subset_convexHull ℝ _ (Set.mem_range_self _)
      · exact subset_convexHull ℝ _ (Set.mem_range_self _))
  simpa [Fin.sum_univ_three, ← hx] using h

/-- 外接円の中心は5頂点の重心なので5頂点の凸包に含まれる。 -/
theorem center_mem_hull {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) {s : ℝ} (hs2 : s ^ 2 = sin (2 * π / 5) ^ 2) (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) :
    O ∈ convexHull ℝ (Set.range A) := by
  have hsin : 0 < sin (2 * π / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hs0 : s ≠ 0 := by rintro rfl; nlinarith
  have hdec (k : Fin 5) : A k 0 - O 0 = -(A (k + 1) 0 - A k 0) / 2 + (1 + cos (2 * π / 5)) / (2 *
      s) * (A (k + 1) 1 - A k 1) ∧
      A k 1 - O 1 = -(A (k + 1) 1 - A k 1) / 2 - (1 + cos (2 * π / 5)) / (2 * s) * (A (k + 1) 0 - A
          k 0) := by
    have hd := circumcenter_dot hA hO k
    have hc := circumcenter_cross hA hO hs k
    have hu := edge_unit hA k
    have hqa : ((A (k + 1) 0 - A k 0) * (A k 1 - O 1) - (A (k + 1) 1 - A k 1) * (A k 0 - O 0)) =
        -(1 + cos (2 * π / 5)) / (2 * s) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hs0)]
      linear_combination -2 * hc
    constructor
    · linear_combination -(A k 0 - O 0) * hu - (A (k + 1) 0 - A k 0) * hd - (A (k + 1) 1 - A k 1) *
          hqa
    · linear_combination -(A k 1 - O 1) * hu - (A (k + 1) 1 - A k 1) * hd + (A (k + 1) 0 - A k 0) *
          hqa
  have h0 := (hdec 0).1
  have h1 := (hdec 1).1
  have h2 := (hdec 2).1
  have h3 := (hdec 3).1
  have h4 : A 4 0 - O 0 = -(A 0 0 - A 4 0) / 2 + (1 + cos (2 * π / 5)) / (2 * s) * (A 0 1 - A 4 1)
      :=
    (hdec 4).1
  have g0 := (hdec 0).2
  have g1 := (hdec 1).2
  have g2 := (hdec 2).2
  have g3 := (hdec 3).2
  have g4 : A 4 1 - O 1 = -(A 0 1 - A 4 1) / 2 - (1 + cos (2 * π / 5)) / (2 * s) * (A 0 0 - A 4 0)
      :=
    (hdec 4).2
  have hOeq : O = ∑ k, (1 / 5 : ℝ) • A k := by
    ext i
    fin_cases i
    · simp [Fin.sum_univ_five] at h0 h1 h2 h3 ⊢
      linear_combination (-(h0 + h1 + h2 + h3 + h4)) / 5
    · simp [Fin.sum_univ_five] at g0 g1 g2 g3 ⊢
      linear_combination (-(g0 + g1 + g2 + g3 + g4)) / 5
  rw [hOeq]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ by norm_num) (by simp)
    fun k _ ↦ subset_convexHull ℝ _ (Set.mem_range_self k)

/-- 各辺の直線に関して頂点と同じ側（s × 外積 ≥ 0 の側）にある点は5頂点の凸包に含まれる：辺 k の直線への
距離が最小になる k をとると，点は三角形 O A_k A_{k+1} に入る。 -/
theorem mem_hull_of_inside {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) {s : ℝ} (hs2 : s ^ 2 = sin (2 * π / 5) ^ 2) (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) {x : Plane}
    (hx : ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0))) : x ∈ convexHull ℝ (Set.range A) := by
  have hc : 0 < cos (2 * π / 5) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hc1 : cos (2 * π / 5) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (by positivity)
  have hsc : s ^ 2 = 1 - cos (2 * π / 5) ^ 2 := by rw [hs2, sin_sq]
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun j : Fin 5 ↦
    s * ((A (j + 1) 0 - A j 0) * (x 1 - A j 1) - (A (j + 1) 1 - A j 1) * (x 0 - A j 0)))
    ⟨0, Finset.mem_univ _⟩
  have hk1 := hk (k + 1) (Finset.mem_univ _)
  have hk4 := hk (k + 4) (Finset.mem_univ _)
  have h41 : ∀ j : Fin 5, j + 4 + 1 = j := by decide
  simp only [h41] at hk1 hk4
  obtain ⟨hr0, hr1⟩ := hs k
  obtain ⟨hv0, hv1⟩ := hs (k + 4)
  rw [h41] at hv0 hv1
  rw [hr0, hr1] at hk1
  have hd := circumcenter_dot hA hO k
  have hu := edge_unit hA k
  have hqa : s * ((A (k + 1) 0 - A k 0) * (A k 1 - O 1) - (A (k + 1) 1 - A k 1) * (A k 0 - O 0)) =
      -(1 + cos (2 * π / 5)) / 2 := by
    linear_combination -circumcenter_cross hA hO hs k
  have hu0 : A k 0 - A (k + 4) 0 = cos (2 * π / 5) * (A (k + 1) 0 - A k 0) + s * (A (k + 1) 1 - A k
      1) := by
    linear_combination (-cos (2 * π / 5)) * hv0 - s * hv1 - (A k 0 - A (k + 4) 0) * hsc
  have hu1 : A k 1 - A (k + 4) 1 = -s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A
      k 1) := by
    linear_combination s * hv0 - cos (2 * π / 5) * hv1 - (A k 1 - A (k + 4) 1) * hsc
  have hw0 : 0 ≤ s * (((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) -
      ((A (k + 1) 0 - A k 0) * (A k 1 - O 1) - (A (k + 1) 1 - A k 1) * (A k 0 - O 0))) := (hx
      k).trans_eq (by ring)
  have hw1 : s * (((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) - ((A
      (k + 1) 0 - A k 0) * (A k 1 - O 1) - (A (k + 1) 1 - A k 1) * (A k 0 - O 0))) ≤ s * (cos (2 *
      π / 5) * (((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) - ((A
      (k + 1) 0 - A k 0) * (A k 1 - O 1) - (A (k + 1) 1 - A k 1) * (A k 0 - O 0))) - s * (((A (k +
      1) 0 - A k 0) * (x 0 - O 0) + (A (k + 1) 1 - A k 1) * (x 1 - O 1)) - 1 / 2)) := by
    linear_combination hk1 + s ^ 2 * hu - s ^ 2 * hd
  have hw4 : s * (((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) - ((A
      (k + 1) 0 - A k 0) * (A k 1 - O 1) - (A (k + 1) 1 - A k 1) * (A k 0 - O 0))) ≤ s * (cos (2 *
      π / 5) * (((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) - ((A
      (k + 1) 0 - A k 0) * (A k 1 - O 1) - (A (k + 1) 1 - A k 1) * (A k 0 - O 0))) + s * (((A (k +
      1) 0 - A k 0) * (x 0 - O 0) + (A (k + 1) 1 - A k 1) * (x 1 - O 1)) + 1 / 2)) := by
    linear_combination hk4 + s * (x 1 - A k 1) * hu0 - s * (x 0 - A k 0) * hu1 + s ^ 2 * hd
  obtain ⟨hα, hβ, hαβ⟩ := fan_coeffs hc hc1 hsc hqa hw0 hw1 hw4
  refine mem_hull_of_combo (center_mem_hull hA hO hs2 hs) k hα hβ hαβ ?_
  have hc0 : 1 + cos (2 * π / 5) ≠ 0 := by linarith
  have D1 : s * (2 * (A k 0 - O 0) + (A (k + 1) 0 - A k 0)) = (1 + cos (2 * π / 5)) * (A (k + 1) 1
      - A k 1) := by
    linear_combination -2 * s * (A k 0 - O 0) * hu - 2 * s * (A (k + 1) 0 - A k 0) * hd - 2 * (A (k
        + 1) 1 - A k 1) * hqa
  have D2 : s * (2 * (A k 1 - O 1) + (A (k + 1) 1 - A k 1)) = -(1 + cos (2 * π / 5)) * (A (k + 1) 0
      - A k 0) := by
    linear_combination -2 * s * (A k 1 - O 1) * hu - 2 * s * (A (k + 1) 1 - A k 1) * hd + 2 * (A (k
        + 1) 0 - A k 0) * hqa
  have hT0 : -(s * ((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0))) /
      (1 + cos (2 * π / 5)) * (2 * (A k 0 - O 0) + (A (k + 1) 0 - A k 0)) = -((A (k + 1) 0 - A k 0)
      * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) * (A (k + 1) 1 - A k 1) := by
    rw [div_mul_eq_mul_div, div_eq_iff hc0]
    linear_combination (-((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O
        0))) * D1
  have hT1 : -(s * ((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0))) /
      (1 + cos (2 * π / 5)) * (2 * (A k 1 - O 1) + (A (k + 1) 1 - A k 1)) = ((A (k + 1) 0 - A k 0)
      * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) * (A (k + 1) 0 - A k 0) := by
    rw [div_mul_eq_mul_div, div_eq_iff hc0]
    linear_combination (-((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O
        0))) * D2
  ext i
  fin_cases i
  · simp
    linear_combination -hT0 - (x 0 - O 0) * hu
  · simp
    linear_combination -hT1 - (x 1 - O 1) * hu

/-- 5頂点の凸包は，各辺の直線に関して頂点と同じ側（s × 外積 ≥ 0 の側）にある点全体。 -/
theorem hull_eq_inside {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) {s : ℝ} (hs2 : s ^ 2 = sin (2 * π / 5) ^ 2) (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) :
    convexHull ℝ (Set.range A) = {x | ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0))} :=
  Set.Subset.antisymm
    (convexHull_min (Set.range_subset_iff.2 fun j k ↦ vertex_inside hA hs j k) (convex_inside A s))
    fun _ hx ↦ mem_hull_of_inside hA hO hs2 hs hx


/-- proj は角に 2π の整数倍を足しても変わらない。 -/
theorem proj_add_int_mul_two_pi (O : Plane) (α : ℝ) (m : ℤ) (x : Plane) :
    proj O (α + m * (2 * π)) x = proj O α x := by
  simp only [proj, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- 回転 (cos(2π/5), σ sin(2π/5))（σ = ±1）で，角 α の単位ベクトルは角 α + σ·2π/5 の単位ベクトルに
移る。 -/
theorem rotate_angle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (α : ℝ) :
    cos (2 * π / 5) * cos α - σ * sin (2 * π / 5) * sin α = cos (α + σ * (2 * π / 5)) ∧
      σ * sin (2 * π / 5) * cos α + cos (2 * π / 5) * sin α = sin (α + σ * (2 * π / 5)) := by
  rcases hσ with rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
    simp only [cos_add, sin_add, one_mul, neg_mul, cos_neg, sin_neg] <;> ring

/-- 角 φ - 2πk/5（k = 0, …, 4）の5方向は，2π を法として角 φ + 2πk/5 の5方向の並べ替え。 -/
theorem forall_proj_neg (O : Plane) (φ r : ℝ) (x : Plane) :
    (∀ k : Fin 5, proj O (φ + -1 * (2 * π * (k : ℕ) / 5)) x ≤ r) ↔
      ∀ k : Fin 5, proj O (φ + 2 * π * (k : ℕ) / 5) x ≤ r := by
  have e (a b : ℝ) (m : ℤ) (hab : b = a + m * (2 * π)) : proj O b x = proj O a x := by
    rw [hab, proj_add_int_mul_two_pi]
  constructor
  · intro h k
    fin_cases k
    · exact (e _ _ 0 (by simp)).trans_le (h 0)
    · exact (e _ _ 1 (by simp; ring)).trans_le (h 4)
    · exact (e _ _ 1 (by simp; ring)).trans_le (h 3)
    · exact (e _ _ 1 (by simp; ring)).trans_le (h 2)
    · exact (e _ _ 1 (by simp; ring)).trans_le (h 1)
  · intro h k
    fin_cases k
    · exact (e _ _ 0 (by simp)).trans_le (h 0)
    · exact (e _ _ (-1) (by simp; ring)).trans_le (h 4)
    · exact (e _ _ (-1) (by simp; ring)).trans_le (h 3)
    · exact (e _ _ (-1) (by simp; ring)).trans_le (h 2)
    · exact (e _ _ (-1) (by simp; ring)).trans_le (h 1)

/-- 5頂点の凸包は，O からの距離が (1 + cos(2π/5))/(2 sin(2π/5))（内接円の半径）で，単位法線の角が
φ + 2πk/5（k = 0, …, 4）の5本の直線で区切られる半平面の共通部分。 -/
theorem hull_eq_proj {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) : ∃ φ, convexHull ℝ (Set.range A) = {x | ∀ k : Fin 5,
      proj O (φ + 2 * π * (k : ℕ) / 5) x ≤ (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5))} := by
  obtain ⟨s, hs2, hs⟩ := edge_rotate_all hA
  have hsin : 0 < sin (2 * π / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = s / sin (2 * π / 5) := ⟨_, rfl⟩
  have hsσ : s = σ * sin (2 * π / 5) := by rw [hσdef]; field_simp
  have hσ : σ = 1 ∨ σ = -1 := by
    have h1 : (σ - 1) * (σ + 1) = 0 := by
      have : σ ^ 2 * sin (2 * π / 5) ^ 2 = 1 * sin (2 * π / 5) ^ 2 := by
        rw [one_mul, ← mul_pow, ← hsσ, hs2]
      have := mul_right_cancel₀ (pow_ne_zero 2 hsin.ne') this
      linear_combination this
    rcases mul_eq_zero.1 h1 with h | h
    · left; linarith
    · right; linarith
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- 外向きの単位法線 (N0 k, N1 k)
  set N0 : Fin 5 → ℝ := fun k ↦ σ * (A (k + 1) 1 - A k 1) with hN0
  set N1 : Fin 5 → ℝ := fun k ↦ -σ * (A (k + 1) 0 - A k 0) with hN1
  have hunit : N0 0 ^ 2 + N1 0 ^ 2 = 1 ^ 2 := by
    simp only [hN0, hN1]
    linear_combination σ ^ 2 * edge_unit hA 0 + hσ2
  obtain ⟨φ, hφ0, hφ1⟩ := NyushiMath.exists_polar hunit
  rw [one_mul] at hφ0 hφ1
  have step (k : Fin 5) (α : ℝ) (h : N0 k = cos α ∧ N1 k = sin α) :
      N0 (k + 1) = cos (α + σ * (2 * π / 5)) ∧ N1 (k + 1) = sin (α + σ * (2 * π / 5)) := by
    obtain ⟨r0, r1⟩ := rotate_angle hσ α
    rw [← h.1, ← h.2, ← hsσ] at r0 r1
    obtain ⟨h0, h1⟩ := hs k
    refine ⟨?_, ?_⟩
    · rw [← r0]; simp only [hN0, hN1]; linear_combination σ * h1
    · rw [← r1]; simp only [hN0, hN1]; linear_combination -σ * h0
  have e1 := step 0 φ ⟨hφ0, hφ1⟩
  have e2 := step 1 _ e1
  have e3 := step 2 _ e2
  have e4 := step 3 _ e3
  have hN (k : Fin 5) : N0 k = cos (φ + σ * (2 * π * (k : ℕ) / 5)) ∧
      N1 k = sin (φ + σ * (2 * π * (k : ℕ) / 5)) := by
    fin_cases k
    · simpa using And.intro hφ0 hφ1
    · convert e1 using 3 <;> simp
    · convert e2 using 3 <;> simp <;> ring
    · convert e3 using 3 <;> simp <;> ring
    · convert e4 using 3 <;> simp <;> ring
  have hset : convexHull ℝ (Set.range A) =
      {x | ∀ k : Fin 5, proj O (φ + σ * (2 * π * (k : ℕ) / 5)) x ≤
        (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5))} := by
    rw [hull_eq_inside hA hO hs2 hs]
    ext x
    refine forall_congr' fun k ↦ ?_
    have hc := circumcenter_cross hA hO hs k
    have hp : proj O (φ + σ * (2 * π * (k : ℕ) / 5)) x =
        (x 0 - O 0) * N0 k + (x 1 - O 1) * N1 k := by
      rw [(hN k).1, (hN k).2]; rfl
    have hw : s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0)) =
        (1 + cos (2 * π / 5)) / 2 - sin (2 * π / 5) * proj O (φ + σ * (2 * π * (k : ℕ) / 5)) x := by
      rw [hp]
      simp only [hN0, hN1]
      linear_combination hc +
        ((A (k + 1) 0 - A k 0) * (x 1 - O 1) - (A (k + 1) 1 - A k 1) * (x 0 - O 0)) * hsσ
    rw [hw, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  refine ⟨φ, ?_⟩
  rw [hset]
  rcases hσ with rfl | rfl
  · simp only [one_mul]
  · ext x
    exact forall_proj_neg O φ _ x

/-- Fin 5 の足し算：k + d の値は，k と d の値の和から 5 の倍数を引いたもの。 -/
theorem cast_fin_add (k d : Fin 5) :
    ∃ m : ℤ, (((k + d : Fin 5) : ℕ) : ℝ) = (k : ℕ) + (d : ℕ) + 5 * m := by
  refine ⟨-((((k : ℕ) + d) / 5 : ℕ) : ℤ), ?_⟩
  rw [Fin.val_add]
  have h : ((((k : ℕ) + d) % 5 : ℕ) : ℝ) + 5 * ((((k : ℕ) + d) / 5 : ℕ) : ℝ) = (k : ℕ) + (d : ℕ) :=
      by
    exact_mod_cast Nat.mod_add_div ((k : ℕ) + d) 5
  rw [Int.cast_neg, Int.cast_natCast]
  linarith

/-- 周の長さの計算：10 r (tan(π/5 - θ/2) + tan(θ/2)) = 10 cos(π/5)/(cos(π/5) + cos(θ - π/5))
（r = (1 + cos(2π/5))/(2 sin(2π/5)) = cos(π/5)/(2 sin(π/5)) は内接円の半径）。 -/
theorem perimeter_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π / 5)) :
    10 * ((1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5)) * (tan (π / 5 - θ / 2) + tan (θ / 2))) =
      10 * cos (π / 5) / (cos (π / 5) + cos (θ - π / 5)) := by
  obtain ⟨h0, h1⟩ := hθ
  obtain ⟨x, hx⟩ : ∃ x, x = θ / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = π / 5 - θ / 2 := ⟨_, rfl⟩
  rw [← hy, ← hx, show θ - π / 5 = x - y by rw [hx, hy]; ring,
    show 2 * π / 5 = 2 * (x + y) by rw [hx, hy]; ring, show π / 5 = x + y by rw [hx, hy]; ring]
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hs : 0 < sin (x + y) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hc : 0 < cos (x + y) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have e1 : cos (x + y) + cos (x - y) = 2 * cos x * cos y := by rw [cos_add, cos_sub]; ring
  have e2 : tan y + tan x = sin (x + y) / (cos x * cos y) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_add]; field_simp; ring
  rw [e1, e2, cos_two_mul, sin_two_mul]
  field_simp
  ring

/-! ### 周で囲まれた部分 -/

/-- 正五角形には外接円の中心がある：正 N 角形の外接円の中心の存在で N = 5 の場合。 -/
theorem exists_circumcenter {A : Fin 5 → Plane} (hA : IsRegularPentagon A) :
    ∃ O, IsCircumcenter A O :=
  NyushiMath.exists_center_regularPolygon (by norm_num) hA.1
    (fun i j ↦ by rw [hA.2.1 i, hA.2.1 j]) hA.2.2

/-- 辺 A_kA_{k+1} 上の点 x は，辺 k の直線上にある：s × (辺ベクトルと A_k x の外積) = 0。 -/
theorem inside_eq_zero_of_mem_segment (A : Fin 5 → Plane) (s : ℝ) (k : Fin 5) {x : Plane}
    (hx : x ∈ segment ℝ (A k) (A (k + 1))) :
    s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0)) = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination s * ((A (k + 1) 0 - A k 0) * A k 1 - (A (k + 1) 1 - A k 1) * A k 0) * hab

/-- 辺 k の直線上の点 x（s × 外積 = 0）は，各辺の直線に関して頂点と同じ側にある点全体の内部にない：
x から外向きの法線方向にわずかに進んだ点は，辺 k の直線の外側にある。 -/
theorem notMem_interior_of_inside_eq_zero {A : Fin 5 → Plane} (hA : IsRegularPentagon A)
    {s : ℝ} (hs0 : s ≠ 0) (k : Fin 5) {x : Plane}
    (hxk : s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0)) =
      0) :
    x ∉ interior {x : Plane | ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0))} := by
  intro hint
  set v : Plane := !₂[s * (A (k + 1) 1 - A k 1), -(s * (A (k + 1) 0 - A k 0))] with hv
  have hev : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + u • v ∈
      {x : Plane | ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
        (A (k + 1) 1 - A k 1) * (x 0 - A k 0))} :=
    (((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) x
      (by simp)).mono_left nhdsWithin_le_nhds).eventually (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨u, hu, hu0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h := hu k
  simp only [hv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have hpos : 0 < u * s ^ 2 := mul_pos hu0 (by positivity)
  have e : s * ((A (k + 1) 0 - A k 0) * (x 1 + u * -(s * (A (k + 1) 0 - A k 0)) - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 + u * (s * (A (k + 1) 1 - A k 1)) - A k 0)) =
      -(u * s ^ 2) := by
    linear_combination hxk - u * s ^ 2 * edge_unit hA k
  linarith

/-- 各辺の直線に関して頂点と同じ側にある点 x が，その全体の内部にないならば，x はいずれかの辺の
直線上にある（どの直線上にもなければ，x は開集合 {∀ k, s × 外積 > 0} に含まれる）。 -/
theorem exists_inside_eq_zero (A : Fin 5 → Plane) (s : ℝ) {x : Plane}
    (hx : ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0)))
    (hint : x ∉ interior {x : Plane | ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) *
      (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0))}) :
    ∃ k : Fin 5, s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0)) = 0 := by
  by_contra hne
  push Not at hne
  have hopen : IsOpen {x : Plane | ∀ k : Fin 5, 0 < s * ((A (k + 1) 0 - A k 0) *
      (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0))} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (by fun_prop)
  refine hint (interior_maximal ?_ hopen fun k ↦ lt_of_le_of_ne (hx k) (hne k).symm)
  intro y hy k
  exact (hy k).le

/-- 各辺の直線に関して頂点と同じ側にあり，辺 k の直線上にある点 x は辺 A_kA_{k+1} 上にある：
x = A_k + λ(A_{k+1} - A_k) と表すと，隣の辺 k + 1，k - 1 の直線の内側にあることから
λ ≤ 1，λ ≥ 0。 -/
theorem mem_segment_of_inside_eq_zero {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {s : ℝ}
    (hs0 : s ≠ 0) (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) (k : Fin 5)
    {x : Plane} (hx : ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0)))
    (hxk : s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0)) =
      0) :
    x ∈ segment ℝ (A k) (A (k + 1)) := by
  have hcr : (A (k + 1) 0 - A k 0) * (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0) = 0 :=
    (mul_eq_zero.1 hxk).resolve_left hs0
  have hu := edge_unit hA k
  obtain ⟨l, hl⟩ : ∃ l, l = (A (k + 1) 0 - A k 0) * (x 0 - A k 0) +
      (A (k + 1) 1 - A k 1) * (x 1 - A k 1) := ⟨_, rfl⟩
  have hx0 : x 0 - A k 0 = l * (A (k + 1) 0 - A k 0) := by
    rw [hl]; linear_combination -(x 0 - A k 0) * hu - (A (k + 1) 1 - A k 1) * hcr
  have hx1 : x 1 - A k 1 = l * (A (k + 1) 1 - A k 1) := by
    rw [hl]; linear_combination (A (k + 1) 0 - A k 0) * hcr - (x 1 - A k 1) * hu
  have hs2 : 0 < s ^ 2 := by positivity
  -- 辺 k + 1 の直線の内側にあるので l ≤ 1
  have hl1 : l ≤ 1 := by
    obtain ⟨h0, h1⟩ := hs k
    have e : s * ((A (k + 1 + 1) 0 - A (k + 1) 0) * (x 1 - A (k + 1) 1) -
        (A (k + 1 + 1) 1 - A (k + 1) 1) * (x 0 - A (k + 1) 0)) = s ^ 2 * (1 - l) := by
      linear_combination s * (x 1 - A (k + 1) 1) * h0 - s * (x 0 - A (k + 1) 0) * h1 +
        s * (cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1)) * hx1 -
        s * (s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) * hx0 -
        s ^ 2 * (l - 1) * hu
    have h := hx (k + 1)
    rw [e] at h
    nlinarith
  -- 辺 k - 1 の直線の内側にあるので l ≥ 0
  have hl0 : 0 ≤ l := by
    have h41 : k + 4 + 1 = k := by
      have : ∀ j : Fin 5, j + 4 + 1 = j := by decide
      exact this k
    obtain ⟨h0, h1⟩ := hs (k + 4)
    have hu4 := edge_unit hA (k + 4)
    rw [h41] at h0 h1 hu4
    have e : s * ((A k 0 - A (k + 4) 0) * (x 1 - A (k + 4) 1) -
        (A k 1 - A (k + 4) 1) * (x 0 - A (k + 4) 0)) = s ^ 2 * l := by
      linear_combination s * (A k 0 - A (k + 4) 0) * hx1 - s * (A k 1 - A (k + 4) 1) * hx0 +
        s * l * (A k 0 - A (k + 4) 0) * h1 - s * l * (A k 1 - A (k + 4) 1) * h0 +
        s ^ 2 * l * hu4
    have h := hx (k + 4)
    rw [h41, e] at h
    nlinarith
  refine ⟨1 - l, l, by linarith, hl0, by ring, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -hx0
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -hx1

/-- K の周は5頂点の凸包の境界：凸包は各辺の直線に関して頂点と同じ側にある点全体で，その境界は
いずれかの辺の直線上にある点全体，すなわち5辺の和集合。 -/
theorem perimeter_eq_frontier {A : Fin 5 → Plane} (hA : IsRegularPentagon A) :
    perimeter A = frontier (convexHull ℝ (Set.range A)) := by
  obtain ⟨O, hO⟩ := exists_circumcenter hA
  obtain ⟨s, hs2, hs⟩ := edge_rotate_all hA
  have hsin : 0 < sin (2 * π / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hs0 : s ≠ 0 := by rintro rfl; nlinarith
  have hseg (k : Fin 5) : segment ℝ (A k) (A (k + 1)) ⊆ convexHull ℝ (Set.range A) :=
    segment_subset_convexHull (Set.mem_range_self k) (Set.mem_range_self (k + 1))
  rw [hull_eq_inside hA hO hs2 hs] at hseg ⊢
  have hclosed : IsClosed {x : Plane | ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) *
      (x 1 - A k 1) - (A (k + 1) 1 - A k 1) * (x 0 - A k 0))} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (by fun_prop)
  rw [hclosed.frontier_eq]
  ext x
  simp only [perimeter, Set.mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨hseg k hk,
      notMem_interior_of_inside_eq_zero hA hs0 k (inside_eq_zero_of_mem_segment A s k hk)⟩
  · rintro ⟨hx, hint⟩
    obtain ⟨k, hk⟩ := exists_inside_eq_zero A s hx hint
    exact ⟨k, mem_segment_of_inside_eq_zero hA hs0 hs k hx hk⟩

/-- r > 0 のとき，O は有限個の半平面 proj O α_k x ≤ r の共通部分の内部にある。 -/
theorem center_mem_interior_halfPlanes {ι : Type*} [Finite ι] (O : Plane) (α : ι → ℝ) {r : ℝ}
    (hr : 0 < r) : O ∈ interior {x : Plane | ∀ k, proj O (α k) x ≤ r} := by
  have hopen : IsOpen {x : Plane | ∀ k, proj O (α k) x < r} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (by unfold proj; fun_prop) continuous_const
  refine interior_maximal ?_ hopen fun k ↦ by simpa [proj] using hr
  intro x hx k
  exact (hx k).le

/-- P は5頂点の凸包（へこみのない多角形の周で囲まれた部分は，頂点の凸包）。凸包の内部は外接円の
中心を含み空でないので，内部の閉包は凸包に戻る。 -/
theorem P_eq_convexHull {A : Fin 5 → Plane} (hA : IsRegularPentagon A) :
    P A = convexHull ℝ (Set.range A) := by
  have hb : IsCompact (convexHull ℝ (Set.range A)) :=
    (Set.finite_range A).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨O, hO⟩ := exists_circumcenter hA
  obtain ⟨φ, hP⟩ := hull_eq_proj hA hO
  have hsin : 0 < sin (2 * π / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hcos : 0 < cos (2 * π / 5) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hr : 0 < (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5)) := by positivity
  have hne : (interior (convexHull ℝ (Set.range A))).Nonempty :=
    ⟨O, by rw [hP]; exact center_mem_interior_halfPlanes O _ hr⟩
  rw [P, perimeter_eq_frontier hA,
    NyushiMath.enclosed_frontier_eq_interior (convex_convexHull ℝ _) hb.isBounded
      ⟨A 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩,
    (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne,
    hb.isClosed.closure_eq]

/-- 0 < θ < 2π/5 のとき，P と P_θ の共通部分は，K の内接円（半径 r）に外接する十角形で，各辺は
接点で長さ r tan(θ/2) と r tan(π/5 - θ/2) に分かれる。よって
ℓ_θ = 10r(tan(θ/2) + tan(π/5 - θ/2)) = 10 cos(π/5)/(cos(π/5) + cos(θ - π/5))
（= 10 sin 54°/(sin 54° + sin(126° - θ))）。 -/
theorem ℓ_eq {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane} (hO : IsCircumcenter A O)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π / 5)) :
    ℓ A O θ = 10 * cos (π / 5) / (cos (π / 5) + cos (θ - π / 5)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨φ, hP⟩ := hull_eq_proj hA hO
  have hsin : 0 < sin (2 * π / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hcos : 0 < cos (2 * π / 5) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hr : 0 < (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5)) := by positivity
  -- 凸包とその回転の共通部分は，法線の角が φ + 2πk/5 と φ + 2πk/5 + θ の10本の直線で区切られる
  -- 半平面の共通部分
  have hint : convexHull ℝ (Set.range A) ∩ rotate O θ '' convexHull ℝ (Set.range A) =
      {x | ∀ j : Fin 5 × Fin 2,
        proj O (φ + 2 * π * (j.1 : ℕ) / 5 + (j.2 : ℕ) * θ) x ≤
          (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5))} := by
    rw [hP, rotate_image]
    ext x
    simp [Prod.forall, Fin.forall_fin_two, forall_and]
  have ha : ∀ j : Fin 5 × Fin 2, ![2 * π / 5 - θ, θ] j.2 ∈ Set.Ioo 0 π := by
    rintro ⟨k, i⟩
    fin_cases i <;> simp <;> constructor <;> linarith [pi_pos]
  have hb : ∀ j : Fin 5 × Fin 2, ![θ, 2 * π / 5 - θ] j.2 ∈ Set.Ioo 0 π := by
    rintro ⟨k, i⟩
    fin_cases i <;> simp <;> constructor <;> linarith [pi_pos]
  -- 隣の直線
  have hnext : ∀ j : Fin 5 × Fin 2, ∃ k : Fin 5 × Fin 2, ∃ m : ℤ,
      φ + 2 * π * (k.1 : ℕ) / 5 + (k.2 : ℕ) * θ =
        φ + 2 * π * (j.1 : ℕ) / 5 + (j.2 : ℕ) * θ + ![θ, 2 * π / 5 - θ] j.2 + m * (2 * π) := by
    rintro ⟨k, i⟩
    fin_cases i
    · exact ⟨(k, 1), 0, by simp⟩
    · obtain ⟨m, hm⟩ := cast_fin_add k 1
      refine ⟨(k + 1, 0), m, ?_⟩
      simp only [hm]
      simp
      ring
  have hprev : ∀ j : Fin 5 × Fin 2, ∃ k : Fin 5 × Fin 2, ∃ m : ℤ,
      φ + 2 * π * (k.1 : ℕ) / 5 + (k.2 : ℕ) * θ =
        φ + 2 * π * (j.1 : ℕ) / 5 + (j.2 : ℕ) * θ - ![2 * π / 5 - θ, θ] j.2 + m * (2 * π) := by
    rintro ⟨k, i⟩
    fin_cases i
    · obtain ⟨m, hm⟩ := cast_fin_add k 4
      refine ⟨(k + 4, 1), m + 1, ?_⟩
      simp only [hm]
      simp
      ring
    · exact ⟨(k, 0), 0, by simp⟩
  -- 他の直線の法線の角は，隣の2本の間にない
  have hother : ∀ j k : Fin 5 × Fin 2, k ≠ j → ∃ m : ℤ,
      (φ + 2 * π * (k.1 : ℕ) / 5 + (k.2 : ℕ) * θ) - (φ + 2 * π * (j.1 : ℕ) / 5 + (j.2 : ℕ) * θ) +
        m * (2 * π) ∈ Set.Icc (![θ, 2 * π / 5 - θ] j.2) (2 * π - ![2 * π / 5 - θ, θ] j.2) := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ hne
    obtain ⟨m, hm⟩ := cast_fin_add k (k' - k)
    rw [add_sub_cancel] at hm
    have hd5 : ((k' - k : Fin 5) : ℕ) < 5 := (k' - k).isLt
    have hd0 : ((k' - k : Fin 5) : ℕ) = 0 → k' = k := fun h ↦
      sub_eq_zero.1 (Fin.ext h)
    have hd4 : (((k' - k : Fin 5) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 hd5
    have p4 : π * (((k' - k : Fin 5) : ℕ) : ℝ) ≤ π * 4 := mul_le_mul_of_nonneg_left hd4 pi_pos.le
    have p0 : 0 ≤ π * (((k' - k : Fin 5) : ℕ) : ℝ) := by positivity
    simp only [hm]
    by_cases h0 : ((k' - k : Fin 5) : ℕ) = 0
    · have hk := hd0 h0
      subst hk
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hne
      · exact ⟨-m, by simp; constructor <;> linarith [pi_pos]⟩
      · exact ⟨-m + 1, by simp; constructor <;> linarith [pi_pos]⟩
      · exact absurd rfl hne
    · have hd1 : (1 : ℝ) ≤ (((k' - k : Fin 5) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have p1 : π * 1 ≤ π * (((k' - k : Fin 5) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hd1 pi_pos.le
      refine ⟨-m, ?_⟩
      fin_cases i <;> fin_cases i' <;> simp <;> constructor <;> linarith [pi_pos]
  rw [ℓ, Pθ, P_eq_convexHull hA, hint]
  simp only [proj]
  rw [NyushiMath.hausdorffMeasure_frontier_circumscribedPolygon O _ _ _ hr ha hb hnext hprev
    hother]
  have hterm (j : Fin 5 × Fin 2) :
      ENNReal.ofReal ((1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5)) *
        (tan (![2 * π / 5 - θ, θ] j.2 / 2) + tan (![θ, 2 * π / 5 - θ] j.2 / 2))) =
      ENNReal.ofReal ((1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5)) *
        (tan (π / 5 - θ / 2) + tan (θ / 2))) := by
    obtain ⟨k, i⟩ := j
    have e : (2 * π / 5 - θ) / 2 = π / 5 - θ / 2 := by ring
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, e, add_comm]
  have hnn : 0 ≤ (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5)) *
      (tan (π / 5 - θ / 2) + tan (θ / 2)) := by
    have t1 : 0 < tan (π / 5 - θ / 2) :=
      tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [pi_pos])
    have t2 : 0 < tan (θ / 2) :=
      tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [pi_pos])
    positivity
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, ENNReal.toReal_nsmul,
    ENNReal.toReal_ofReal hnn, ← perimeter_eq ⟨hθ0, hθ1⟩]
  simp

/-- 0 < θ < 2π/5 のとき，cos(θ - π/5) ≤ 1 より
10 cos(π/5)/(cos(π/5) + cos(θ - π/5)) ≥ 10 cos(π/5)/(cos(π/5) + 1)（等号は θ = π/5）。 -/
theorem ℓ_formula_ge {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π / 5)) :
    10 * cos (π / 5) / (cos (π / 5) + 1) ≤
      10 * cos (π / 5) / (cos (π / 5) + cos (θ - π / 5)) := by
  obtain ⟨h₀, h₁⟩ := hθ
  have hc : 0 < cos (π / 5) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hu : 0 < cos (θ - π / 5) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [cos_le_one (θ - π / 5)])

/-- 最小値の計算：cos(π/5) = (1 + √5)/4 より 10 cos(π/5)/(cos(π/5) + 1) = 2√5。 -/
theorem ℓ_min_value : 10 * cos (π / 5) / (cos (π / 5) + 1) = 2 * √5 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [cos_pi_div_five, div_eq_iff (by positivity)]
  linear_combination (-1 / 2) * h5

/-- (2) θ が 0 < θ < 2π/5（0° < θ < 72°）の範囲を動くとき，ℓ_θ の最小値は 2√5。 -/
theorem part2 (A : Fin 5 → Plane) (hA : IsRegularPentagon A) (O : Plane)
    (hO : IsCircumcenter A O) :
    IsLeast (ℓ A O '' Set.Ioo 0 (2 * π / 5)) (2 * √5) := by
  refine ⟨⟨π / 5, ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩, ?_⟩
  · rw [ℓ_eq hA hO ⟨by positivity, by linarith [pi_pos]⟩, sub_self, cos_zero, ℓ_min_value]
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [ℓ_eq hA hO hθ, ← ℓ_min_value]
    exact ℓ_formula_ge hθ

namespace Alt.Ptolemy

/-! ### (1) 別解（トレミーの定理） -/

/-- 四角形 PQRS で，R，S が直線 PQ の，P，S が直線 QR の，P，Q が直線 RS のそれぞれ同じ側にあれば，
対角線 PR，QS はそれぞれの内部の点 X で交わる（∠PXR = ∠QXS = π）。
符号つき面積の2倍を a = [PQR]，b = [PQS]，c = [QRS]，d = [RSP] とおくと，これらは同符号で
a + d = b + c，X = (cP + bR)/(b + c) = (dQ + aS)/(a + d)。 -/
theorem exists_diagonals_inter {P Q R S : Plane} (hPQ : dist P Q = 1) (hQR : dist Q R = 1)
    (hRS : dist R S = 1) (h₁ : line[ℝ, P, Q].SSameSide R S) (h₂ : line[ℝ, Q, R].SSameSide P S)
    (h₃ : line[ℝ, R, S].SSameSide P Q) : ∃ X, ∠ P X R = π ∧ ∠ Q X S = π := by
  have k₁ := cross_mul_cross_pos hPQ h₁
  have k₂ := cross_mul_cross_pos hQR h₂
  have k₃ := cross_mul_cross_pos hRS h₃
  set a := (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) with ha
  set b := (Q 0 - P 0) * (S 1 - P 1) - (Q 1 - P 1) * (S 0 - P 0) with hb
  set c := (R 0 - Q 0) * (S 1 - Q 1) - (R 1 - Q 1) * (S 0 - Q 0) with hc
  set d := (S 0 - R 0) * (P 1 - R 1) - (S 1 - R 1) * (P 0 - R 0) with hd
  have ea : (R 0 - Q 0) * (P 1 - Q 1) - (R 1 - Q 1) * (P 0 - Q 0) = a := by rw [ha]; ring
  have ec : (S 0 - R 0) * (Q 1 - R 1) - (S 1 - R 1) * (Q 0 - R 0) = c := by rw [hc]; ring
  rw [ea] at k₂
  rw [ec] at k₃
  -- 同符号の数 x，y について 0 < x/(x + y) < 1
  have hmem {x y : ℝ} (h : 0 < x * y) : x / (x + y) ∈ Set.Ioo 0 1 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg hx (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  have hbc : 0 < b * c := by
    have ha2 : 0 < a ^ 2 := by have := left_ne_zero_of_mul k₁.ne'; positivity
    exact (mul_pos_iff_of_pos_left ha2).1 (by linarith [mul_pos k₁ k₂])
  have had : 0 < a * d := by
    have hc2 : 0 < c ^ 2 := by have := right_ne_zero_of_mul k₂.ne'; positivity
    exact (mul_pos_iff_of_pos_left hc2).1 (by linarith [mul_pos k₂ k₃])
  have hsum : b + c = a + d := by rw [ha, hb, hc, hd]; ring
  have hne : b + c ≠ 0 := fun h ↦ by
    rw [eq_neg_of_add_eq_zero_right h] at hbc
    nlinarith [sq_nonneg b]
  have hPR : P ≠ R := by
    rintro rfl
    exact left_ne_zero_of_mul k₁.ne' (by rw [ha]; ring)
  have hQS : Q ≠ S := by
    rintro rfl
    exact right_ne_zero_of_mul k₂.ne' (by rw [hc]; ring)
  have hX : AffineMap.lineMap P R (b / (b + c)) =
      (AffineMap.lineMap Q S (a / (a + d)) : Plane) := by
    rw [← hsum]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply] <;> field_simp <;>
      rw [ha, hb, hc] <;> ring
  refine ⟨AffineMap.lineMap P R (b / (b + c)),
    (sbtw_lineMap_iff.2 ⟨hPR, hmem hbc⟩).angle₁₂₃_eq_pi, ?_⟩
  rw [hX]
  exact (sbtw_lineMap_iff.2 ⟨hQS, hmem had⟩).angle₁₂₃_eq_pi

/-- 対角線の長さはすべて等しい：△A_iA_{i+1}A_{i+2} ≡ △A_jA_{j+1}A_{j+2}（2辺とその間の角）。 -/
theorem diagonal_eq {A : Fin 5 → Plane} (hA : IsRegularPentagon A) (i j : Fin 5) :
    dist (A i) (A (i + 2)) = dist (A j) (A (j + 2)) := by
  have h2 (k : Fin 5) : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
  have hang := hA.2.2 (i + 1) (j + 1)
  rw [add_sub_cancel_right, add_sub_cancel_right, h2, h2] at hang
  have hside (k : Fin 5) : dist (A (k + 1)) (A (k + 2)) = 1 := by rw [← h2]; exact hA.2.1 (k + 1)
  have hcong := side_angle_side hang (by rw [hA.2.1 i, hA.2.1 j]) (by rw [hside i, hside j])
  simpa using hcong.dist_eq 0 2

/-- 四角形 A_iA_{i+1}A_{i+2}A_{i+3} は円に内接するので，トレミーの定理より
A_iA_{i+2} · A_{i+1}A_{i+3} = A_iA_{i+1} · A_{i+2}A_{i+3} + A_{i+1}A_{i+2} · A_{i+3}A_i。 -/
theorem ptolemy {A : Fin 5 → Plane} (hA : IsRegularPentagon A) (i : Fin 5) :
    dist (A i) (A (i + 1)) * dist (A (i + 2)) (A (i + 3)) +
        dist (A (i + 1)) (A (i + 2)) * dist (A (i + 3)) (A i) =
      dist (A i) (A (i + 2)) * dist (A (i + 1)) (A (i + 3)) := by
  have e₁ : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
  have e₂ : ∀ i : Fin 5, i + 2 + 1 = i + 3 := by decide
  have n₁ : ∀ i : Fin 5, i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 3 ≠ i ∧ i + 3 ≠ i + 1 := by decide
  have n₂ : ∀ i : Fin 5, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 3 ≠ i + 2 ∧ i + 1 ≠ i + 3 := by decide
  obtain ⟨n20, n21, n30, n31⟩ := n₁ i
  obtain ⟨n01, n02, n32, n13⟩ := n₂ i
  -- へこみがないので対角線 A_iA_{i+2}，A_{i+1}A_{i+3} は交わる
  obtain ⟨X, hX₁, hX₂⟩ := exists_diagonals_inter (hA.2.1 i)
    (by have := hA.2.1 (i + 1); rwa [e₁] at this) (by have := hA.2.1 (i + 2); rwa [e₂] at this)
    (hA.1 i (i + 2) (i + 3) n20 n21 n30 n31)
    (by
      have := hA.1 (i + 1) i (i + 3) n01 (by rwa [e₁]) n31 (by rwa [e₁])
      rwa [e₁] at this)
    (by
      have := hA.1 (i + 2) i (i + 1) n02 (by rw [e₂]; exact n30.symm) n21.symm (by rwa [e₂])
      rwa [e₂] at this)
  -- 5頂点は同一円周上にある
  obtain ⟨O, hO⟩ := exists_circumcenter hA
  refine mul_dist_add_mul_dist_eq_mul_dist_of_cospherical ⟨O, dist (A 0) O, ?_⟩ hX₁ hX₂
  rintro p (rfl | rfl | rfl | rfl) <;> exact hO _

/-- (1) 別解（トレミーの定理）：対角線の長さを x とすると x² = 1 + x なので，K の対角線の長さは
(1 + √5)/2。 -/
theorem part1 (A : Fin 5 → Plane) (hA : IsRegularPentagon A) (i : Fin 5) :
    dist (A i) (A (i + 2)) = (1 + √5) / 2 := by
  have e₁ : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
  have e₂ : ∀ i : Fin 5, i + 2 + 1 = i + 3 := by decide
  have e₃ : ∀ i : Fin 5, i + 1 + 2 = i + 3 := by decide
  have e₄ : ∀ i : Fin 5, i + 3 + 2 = i := by decide
  have h := ptolemy hA i
  have s₁ := hA.2.1 (i + 1)
  have s₂ := hA.2.1 (i + 2)
  have d₁ := diagonal_eq hA (i + 1) i
  have d₃ := diagonal_eq hA (i + 3) i
  rw [e₁] at s₁
  rw [e₂] at s₂
  rw [e₃] at d₁
  rw [e₄] at d₃
  rw [hA.2.1 i, s₁, s₂, d₁, d₃] at h
  have h0 := dist_nonneg (x := A i) (y := A (i + 2))
  exact eq_of_mul_sub_one (by nlinarith) (by linarith)

end Alt.Ptolemy

end NyushiMath.Tohoku.Y2025.Science.Problem06
