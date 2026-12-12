module

public import Mathlib
import NyushiMath.Lib.Volume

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

/-- O は K の外接円の中心：5つの頂点から等距離にある点。 -/
def IsCircumcenter (A : Fin 5 → Plane) (O : Plane) : Prop :=
  ∀ i, dist (A i) O = dist (A 0) O

/-- P：K の周で囲まれた図形（へこみのない五角形の周とその内部，すなわち5頂点の凸包）。 -/
def P (A : Fin 5 → Plane) : Set Plane := convexHull ℝ (Set.range A)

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
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- 余弦定理：PQ = QR = 1 のとき，ベクトル PQ と QR の内積は -cos∠PQR。 -/
theorem dot_eq_neg_cos {P Q R : Plane} (h₁ : dist P Q = 1) (h₂ : dist Q R = 1) :
    (Q 0 - P 0) * (R 0 - Q 0) + (Q 1 - P 1) * (R 1 - Q 1) = -cos (∠ P Q R) := by
  have h := law_cos P Q R
  rw [h₁, dist_comm R Q, h₂] at h
  have hPR := dist_sq_coord P R
  have hPQ := dist_sq_coord P Q
  have hQR := dist_sq_coord Q R
  rw [h₁] at hPQ
  rw [h₂] at hQR
  linear_combination (-hPR + hPQ + hQR + h) / 2

/-- cos(3π/5) = -(√5 - 1)/4（cos 108° の値）。 -/
theorem cos_three_pi_div_five : cos (3 * π / 5) = -(√5 - 1) / 4 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [show 3 * π / 5 = π - 2 * (π / 5) by ring, cos_pi_sub, cos_two_mul, cos_pi_div_five]
  linear_combination -h5 / 8

/-- PQ = 1 のとき，ベクトル PQ と PX の外積が 0 ならば X は直線 PQ 上にある。 -/
theorem mem_line_of_cross_eq_zero {P Q X : Plane} (hPQ : dist P Q = 1)
    (h : (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0) = 0) : X ∈ line[ℝ, P, Q] := by
  have hd := dist_sq_coord P Q
  rw [hPQ] at hd
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2
    ⟨(Q 0 - P 0) * (X 0 - P 0) + (Q 1 - P 1) * (X 1 - P 1), ?_⟩
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply]
    linear_combination -(X 0 - P 0) * hd + (Q 1 - P 1) * h
  · simp [AffineMap.lineMap_apply]
    linear_combination -(X 1 - P 1) * hd - (Q 0 - P 0) * h

/-- PQ = 1 のとき，X，Y が直線 PQ に関して同じ側にある（直線上にない）ならば，ベクトル PQ と
PX，PY の外積は同符号（積が正）。 -/
theorem cross_mul_cross_pos {P Q X Y : Plane} (hPQ : dist P Q = 1)
    (h : line[ℝ, P, Q].SSameSide X Y) :
    0 < ((Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)) *
      ((Q 0 - P 0) * (Y 1 - P 1) - (Q 1 - P 1) * (Y 0 - P 0)) := by
  obtain ⟨⟨p₁, hp₁, p₂, hp₂, hray⟩, hX, hY⟩ := h
  obtain ⟨r₁, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp₁
  obtain ⟨r₂, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp₂
  have hXc : (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0) ≠ 0 :=
    fun h ↦ hX (mem_line_of_cross_eq_zero hPQ h)
  have hYc : (Q 0 - P 0) * (Y 1 - P 1) - (Q 1 - P 1) * (Y 0 - P 0) ≠ 0 :=
    fun h ↦ hY (mem_line_of_cross_eq_zero hPQ h)
  rcases hray with h0 | h0 | ⟨a, b, ha, hb, hab⟩
  · exact absurd (by
      rw [vsub_eq_zero_iff_eq.1 h0]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _) hX
  · exact absurd (by
      rw [vsub_eq_zero_iff_eq.1 h0]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _) hY
  · have h0 := congrArg (· 0) hab
    have h1 := congrArg (· 1) hab
    simp only [Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.add_apply, smul_eq_mul] at h0 h1
    have key : a * ((Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)) =
        b * ((Q 0 - P 0) * (Y 1 - P 1) - (Q 1 - P 1) * (Y 0 - P 0)) := by
      linear_combination (Q 0 - P 0) * h1 - (Q 1 - P 1) * h0
    set u := (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)
    set v := (Q 0 - P 0) * (Y 1 - P 1) - (Q 1 - P 1) * (Y 0 - P 0)
    have : b * (u * v) = a * u ^ 2 := by linear_combination (-u) * key
    have : 0 < b * (u * v) := by rw [this]; positivity
    exact pos_of_mul_pos_right this hb.le

/-- 単位ベクトル (x, y)，(x', y') の内積が c ならば，外積の2乗は 1 - c²。 -/
theorem cross_sq_eq {x y x' y' c : ℝ} (hu : x ^ 2 + y ^ 2 = 1) (hu' : x' ^ 2 + y' ^ 2 = 1)
    (hc : x * x' + y * y' = c) : (x * y' - y * x') ^ 2 = 1 - c ^ 2 := by
  linear_combination (x' ^ 2 + y' ^ 2) * hu + hu' - (c + x * x' + y * y') * hc

/-- 単位ベクトル (x, y) と (x', y') の内積が c，外積が s ならば，(x', y') は (x, y) を
回転行列 ((c, -s), (s, c)) で移したもの。 -/
theorem edge_rotate {x y x' y' c s : ℝ} (hu : x ^ 2 + y ^ 2 = 1) (hc : x * x' + y * y' = c)
    (hs : x * y' - y * x' = s) : x' = c * x - s * y ∧ y' = s * x + c * y := by
  constructor
  · linear_combination (-x') * hu + x * hc - y * hs
  · linear_combination (-y') * hu + y * hc + x * hs

/-- s² = t² = 1 - c² で st > 0 ならば t = s。 -/
theorem cross_eq_of_mul_pos {s t c : ℝ} (hs : s ^ 2 = 1 - c ^ 2) (ht : t ^ 2 = 1 - c ^ 2)
    (h : 0 < s * t) : t = s := by
  have : (t - s) * (t + s) = 0 := by linear_combination ht - hs
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · nlinarith

/-- 辺ベクトル (x_k, y_k)（k = 0, …, 4）が単位ベクトルで和が 0，隣り合う辺ベクトルの内積が
すべて c，隣り合う辺ベクトルの外積が同符号，さらに頂点 A₂，A₃ が直線 A₀A₁ に関して同じ側にある
ならば，c = (√5 - 1)/4（外角 72° の余弦）。 -/
theorem cos_ext_eq {x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 c : ℝ}
    (hu0 : x0 ^ 2 + y0 ^ 2 = 1) (hu1 : x1 ^ 2 + y1 ^ 2 = 1) (hu2 : x2 ^ 2 + y2 ^ 2 = 1)
    (hu3 : x3 ^ 2 + y3 ^ 2 = 1) (hu4 : x4 ^ 2 + y4 ^ 2 = 1)
    (hx : x0 + x1 + x2 + x3 + x4 = 0) (hy : y0 + y1 + y2 + y3 + y4 = 0)
    (hc1 : x0 * x1 + y0 * y1 = c) (hc2 : x1 * x2 + y1 * y2 = c) (hc3 : x2 * x3 + y2 * y3 = c)
    (hc4 : x3 * x4 + y3 * y4 = c)
    (hs1 : 0 < (x0 * y1 - y0 * x1) * (x1 * y2 - y1 * x2))
    (hs2 : 0 < (x1 * y2 - y1 * x2) * (x2 * y3 - y2 * x3))
    (hs3 : 0 < (x2 * y3 - y2 * x3) * (x3 * y4 - y3 * x4))
    (hconv : 0 < (x0 * y1 - y0 * x1) * ((x0 * y1 - y0 * x1) + (x0 * y2 - y0 * x2))) :
    c = (√5 - 1) / 4 := by
  obtain ⟨s, hs0⟩ : ∃ s, x0 * y1 - y0 * x1 = s := ⟨_, rfl⟩
  have hl : s ^ 2 = 1 - c ^ 2 := hs0 ▸ cross_sq_eq hu0 hu1 hc1
  rw [hs0] at hs1 hconv
  have hs1' := cross_eq_of_mul_pos hl (cross_sq_eq hu1 hu2 hc2) hs1
  rw [hs1'] at hs2
  have hs2' := cross_eq_of_mul_pos hl (cross_sq_eq hu2 hu3 hc3) hs2
  rw [hs2'] at hs3
  have hs3' := cross_eq_of_mul_pos hl (cross_sq_eq hu3 hu4 hc4) hs3
  have hspos : 0 < s ^ 2 := by rw [hs1'] at hs1; nlinarith
  have h02 : x0 * y2 - y0 * x2 = 2 * c * s := by
    obtain ⟨rfl, rfl⟩ := edge_rotate hu1 hc2 hs1'
    linear_combination s * hc1 + c * hs0
  rw [h02] at hconv
  have hpos : 0 < 1 + 2 * c := by
    have : 0 < s ^ 2 * (1 + 2 * c) := by linear_combination hconv
    exact pos_of_mul_pos_right this hspos.le
  obtain ⟨rfl, rfl⟩ := edge_rotate hu3 hc4 hs3'
  obtain ⟨rfl, rfl⟩ := edge_rotate hu2 hc3 hs2'
  obtain ⟨rfl, rfl⟩ := edge_rotate hu1 hc2 hs1'
  obtain ⟨rfl, rfl⟩ := edge_rotate hu0 hc1 hs0
  have hRe : 1 + c + (c ^ 2 - s ^ 2) + (c ^ 3 - 3 * c * s ^ 2) + (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4)
      = 0 := by
    linear_combination x0 * hx + y0 * hy - (1 + c + (c ^ 2 - s ^ 2) + (c ^ 3 - 3 * c * s ^ 2) +
      (c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4)) * hu0
  have hIm : s + 2 * c * s + (3 * c ^ 2 * s - s ^ 3) + (4 * c ^ 3 * s - 4 * c * s ^ 3) = 0 := by
    linear_combination x0 * hy - y0 * hx - (s + 2 * c * s + (3 * c ^ 2 * s - s ^ 3) +
      (4 * c ^ 3 * s - 4 * c * s ^ 3)) * hu0
  have hq : 2 * c * s * (4 * c ^ 2 + 2 * c - 1) = 0 := by
    linear_combination hIm + (1 + 4 * c) * s * hl
  have hs : s ≠ 0 := by rintro rfl; simp at hspos
  have hc : c ≠ 0 := by
    rintro rfl
    have : (1 : ℝ) = 0 := by linear_combination hRe - (s ^ 2) * hl
    simp at this
  have hq' : 4 * c ^ 2 + 2 * c - 1 = 0 := by
    simpa [hs, hc] using hq
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h51 : 1 < √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfac : (c - (√5 - 1) / 4) * (c + (1 + √5) / 4) = 0 := by
    linear_combination hq' / 4 - h5 / 16
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · linarith

/-- 正五角形の内角は 3π/5（108°）。受験では証明なしに使われる事実で，ここでは座標で示す：
内角がすべて等しいことから隣り合う辺ベクトルの内積がすべて等しく，へこみがないことから辺ベクトルは
一定の角だけ同じ向きに回っていく。5回回ってもとに戻ることと，星形五角形にならないことから，
内角が決まる。 -/
theorem interior_angle {A : Fin 5 → Plane} (hA : IsRegularPentagon A) (i : Fin 5) :
    ∠ (A (i - 1)) (A i) (A (i + 1)) = 3 * π / 5 := by
  obtain ⟨hconv, hside, hang⟩ := hA
  have hu (k : Fin 5) : (A (k + 1) 0 - A k 0) ^ 2 + (A (k + 1) 1 - A k 1) ^ 2 = 1 := by
    have h := dist_sq_coord (A (k + 1)) (A k)
    rw [dist_comm, hside k] at h
    linarith
  have hc (k : Fin 5) : (A k 0 - A (k - 1) 0) * (A (k + 1) 0 - A k 0) +
      (A k 1 - A (k - 1) 1) * (A (k + 1) 1 - A k 1) = -cos (∠ (A 4) (A 0) (A 1)) := by
    rw [dot_eq_neg_cos (by simpa using hside (k - 1)) (hside k), hang k 0]
    rfl
  have hs1 : 0 < ((A 2 0 - A 1 0) * (A 3 1 - A 1 1) - (A 2 1 - A 1 1) * (A 3 0 - A 1 0)) *
      ((A 2 0 - A 1 0) * (A 0 1 - A 1 1) - (A 2 1 - A 1 1) * (A 0 0 - A 1 0)) :=
    cross_mul_cross_pos (hside 1) (hconv 1 3 0 (by decide) (by decide) (by decide) (by decide))
  have hs2 : 0 < ((A 3 0 - A 2 0) * (A 4 1 - A 2 1) - (A 3 1 - A 2 1) * (A 4 0 - A 2 0)) *
      ((A 3 0 - A 2 0) * (A 1 1 - A 2 1) - (A 3 1 - A 2 1) * (A 1 0 - A 2 0)) :=
    cross_mul_cross_pos (hside 2) (hconv 2 4 1 (by decide) (by decide) (by decide) (by decide))
  have hs3 : 0 < ((A 4 0 - A 3 0) * (A 0 1 - A 3 1) - (A 4 1 - A 3 1) * (A 0 0 - A 3 0)) *
      ((A 4 0 - A 3 0) * (A 2 1 - A 3 1) - (A 4 1 - A 3 1) * (A 2 0 - A 3 0)) :=
    cross_mul_cross_pos (hside 3) (hconv 3 0 2 (by decide) (by decide) (by decide) (by decide))
  have hs0 : 0 < ((A 1 0 - A 0 0) * (A 2 1 - A 0 1) - (A 1 1 - A 0 1) * (A 2 0 - A 0 0)) *
      ((A 1 0 - A 0 0) * (A 3 1 - A 0 1) - (A 1 1 - A 0 1) * (A 3 0 - A 0 0)) :=
    cross_mul_cross_pos (hside 0) (hconv 0 2 3 (by decide) (by decide) (by decide) (by decide))
  have hcos := cos_ext_eq (x0 := A 1 0 - A 0 0) (y0 := A 1 1 - A 0 1)
    (x1 := A 2 0 - A 1 0) (y1 := A 2 1 - A 1 1) (x2 := A 3 0 - A 2 0) (y2 := A 3 1 - A 2 1)
    (x3 := A 4 0 - A 3 0) (y3 := A 4 1 - A 3 1) (x4 := A 0 0 - A 4 0) (y4 := A 0 1 - A 4 1)
    (hu 0) (hu 1) (hu 2) (hu 3) (hu 4) (by ring) (by ring) (hc 1) (hc 2) (hc 3) (hc 4)
    (hs1.trans_eq (by ring)) (hs2.trans_eq (by ring)) (hs3.trans_eq (by ring))
    (hs0.trans_eq (by ring))
  rw [hang i 0]
  change ∠ (A 4) (A 0) (A 1) = 3 * π / 5
  refine injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [pi_pos]⟩ ?_
  rw [cos_three_pi_div_five]
  linarith

/-- 二等辺三角形の底角：BA = BC のとき，∠BAC = (π - ∠ABC)/2。 -/
theorem base_angle {A B C : Plane} (h : dist B A = dist B C) (hAB : A ≠ B) :
    ∠ B A C = (π - ∠ A B C) / 2 := by
  have h₁ := angle_eq_angle_of_dist_eq h
  have h₂ := angle_add_angle_add_angle_eq_pi C hAB.symm
  rw [angle_comm C A B] at h₂
  linarith

/-- ∠ABC = 3π/5 は鈍角なので，AB = BC = 1 のとき AC > 1（余弦定理で AC² > AB² + BC²）。 -/
theorem one_lt_dist_of_obtuse {A B C : Plane} (hAB : dist A B = 1) (hBC : dist B C = 1)
    (hB : ∠ A B C = 3 * π / 5) : 1 < dist A C := by
  have h := law_cos A B C
  have hcos : cos (∠ A B C) < 0 := by
    rw [hB]
    exact cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [hAB, dist_comm C B, hBC] at h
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
  have hbase := base_angle (A := D) (B := B₀) (C := B₁) (by rw [h₁, h₂]) hD.ne_left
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
    rw [base_angle (by rw [dist_comm, h₁, h₂]) hne₀, hθ]; ring
  have hb₂ : ∠ (A (i + 1)) (A (i + 2)) (A i) = π / 5 := by
    rw [base_angle (by rw [h₂, dist_comm, h₁]) hne₂, angle_comm, hθ]; ring
  -- 対角線 A_iA_{i+2} 上に A_iD = 1 となる点 D をとり，△A_iA_{i+1}A_{i+2} ∽ △A_{i+1}DA_{i+2} を示す
  have hgt := one_lt_dist_of_obtuse h₁ h₂ hθ
  obtain ⟨D, hD, hD₁, hD₂⟩ := exists_point_on_diagonal hgt
  have hθD := angle_at_point hD (by rw [h₁]) hD₁ hb₀
  have hb₂D : ∠ D (A (i + 2)) (A (i + 1)) = π / 5 := by
    rw [hD.symm.angle_eq_left, angle_comm, hb₂]
  have hcol : ¬ Collinear ℝ {A i, A (i + 1), A (i + 2)} := by
    rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, hθ]
    rintro (h | h | h | h)
    · exact hne₀ h
    · exact hne₂ h
    · linarith [pi_pos]
    · linarith [pi_pos]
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

/-! ### 外接する多角形（半平面の共通部分）の周の長さ -/

/-- 点 x の，O から見た (cos α, sin α) 方向の成分（ベクトル Ox と単位ベクトルの内積）。 -/
noncomputable def proj (O : Plane) (α : ℝ) (x : Plane) : ℝ :=
  (x 0 - O 0) * cos α + (x 1 - O 1) * sin α

/-- 単位法線 (cos β, sin β) の直線 proj O β x = r 上の点を，接点 O + r(cos β, sin β) からの
符号つき距離 t で表したもの。 -/
noncomputable def edgePt (O : Plane) (r β t : ℝ) : Plane :=
  !₂[O 0 + r * cos β - t * sin β, O 1 + r * sin β + t * cos β]

/-- 直線上の点の (cos γ, sin γ) 方向の成分は r cos(γ - β) + t sin(γ - β)。 -/
theorem proj_edgePt (O : Plane) (r β γ t : ℝ) :
    proj O γ (edgePt O r β t) = r * cos (γ - β) + t * sin (γ - β) := by
  simp only [proj, edgePt, cos_sub, sin_sub]
  simp
  ring

/-- proj O β x = r ならば，x は直線上の点 edgePt O r β t（t は接線方向の成分）。 -/
theorem eq_edgePt {O : Plane} {r β : ℝ} {x : Plane} (h : proj O β x = r) :
    x = edgePt O r β (proj O (β + π / 2) x) := by
  have hs := sin_sq_add_cos_sq β
  simp only [proj, cos_add_pi_div_two, sin_add_pi_div_two] at h ⊢
  ext i
  fin_cases i
  · simp [edgePt, ← h]
    linear_combination (-(x 0 - O 0)) * hs
  · simp [edgePt, ← h]
    linear_combination (-(x 1 - O 1)) * hs

/-- t ↦ edgePt O r β t は等長写像。 -/
theorem isometry_edgePt (O : Plane) (r β : ℝ) : Isometry (edgePt O r β) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [Real.dist_eq, ← pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero, sq_abs,
    dist_sq_coord]
  simp [edgePt]
  linear_combination (s - t) ^ 2 * sin_sq_add_cos_sq β

/-- 0 ≤ h，h ≤ y ≤ 2π - h ならば cos y ≤ cos h。 -/
theorem cos_le_cos_of_mem_Icc {h y : ℝ} (h0 : 0 ≤ h)
    (hy : y ∈ Set.Icc h (2 * π - h)) : cos y ≤ cos h := by
  rcases le_total y π with hyπ | hyπ
  · exact cos_le_cos_of_nonneg_of_le_pi h0 hyπ hy.1
  · rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith [hy.2])

/-- 0 < b < π のとき，r cos b + t sin b ≤ r ならば t ≤ r tan(b/2)
（隣の辺の直線による制限）。 -/
theorem le_mul_tan {r b t : ℝ} (hb : b ∈ Set.Ioo 0 π) (h : r * cos b + t * sin b ≤ r) :
    t ≤ r * tan (b / 2) := by
  have hs : 0 < sin (b / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2, pi_pos])
  have hc : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2]⟩
  have h2 : b = 2 * (b / 2) := by ring
  rw [h2, sin_two_mul, cos_two_mul] at h
  rw [tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hc]
  have : sin (b / 2) * (t * cos (b / 2)) ≤ sin (b / 2) * (r * sin (b / 2)) := by
    have e : r * sin (b / 2) ^ 2 = r - r * cos (b / 2) ^ 2 := by
      linear_combination r * sin_sq_add_cos_sq (b / 2)
    nlinarith [e]
  exact le_of_mul_le_mul_left this hs

/-- b ≤ δ ≤ 2π - a のとき r cos δ + r tan(b/2) sin δ ≤ r（辺の一端が他の半平面に含まれる）。 -/
theorem upper_le {r a b δ : ℝ} (hr : 0 < r) (ha : a ∈ Set.Ioo 0 π) (hb : b ∈ Set.Ioo 0 π)
    (hδ : δ ∈ Set.Icc b (2 * π - a)) : r * cos δ + r * tan (b / 2) * sin δ ≤ r := by
  have hc : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2]⟩
  have key : cos (δ - b / 2) ≤ cos (b / 2) := cos_le_cos_of_mem_Icc (by linarith [hb.1])
    ⟨by linarith [hδ.1], by linarith [hδ.2, ha.1]⟩
  rw [cos_sub] at key
  have : r * cos δ + r * tan (b / 2) * sin δ =
      r * (cos δ * cos (b / 2) + sin δ * sin (b / 2)) / cos (b / 2) := by
    rw [tan_eq_sin_div_cos]; field_simp
  rw [this, div_le_iff₀ hc]
  nlinarith

/-- b ≤ δ ≤ 2π - a のとき r cos δ - r tan(a/2) sin δ ≤ r（辺の他端が他の半平面に含まれる）。 -/
theorem lower_le {r a b δ : ℝ} (hr : 0 < r) (ha : a ∈ Set.Ioo 0 π) (hb : b ∈ Set.Ioo 0 π)
    (hδ : δ ∈ Set.Icc b (2 * π - a)) : r * cos δ + -(r * tan (a / 2)) * sin δ ≤ r := by
  have hc : 0 < cos (a / 2) := cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], by linarith [ha.2]⟩
  have key : cos (δ + a / 2) ≤ cos (a / 2) := cos_le_cos_of_mem_Icc (by linarith [ha.1])
    ⟨by linarith [hδ.1, hb.1], by linarith [hδ.2]⟩
  rw [cos_add] at key
  have : r * cos δ + -(r * tan (a / 2)) * sin δ =
      r * (cos δ * cos (a / 2) - sin δ * sin (a / 2)) / cos (a / 2) := by
    rw [tan_eq_sin_div_cos]; field_simp; ring
  rw [this, div_le_iff₀ hc]
  nlinarith

/-- t の1次式 r cos δ + t sin δ が区間の両端で r 以下なら，区間全体で r 以下。 -/
theorem affine_le {r δ L R t : ℝ} (ht : t ∈ Set.Icc L R) (hL : r * cos δ + L * sin δ ≤ r)
    (hR : r * cos δ + R * sin δ ≤ r) : r * cos δ + t * sin δ ≤ r := by
  rcases le_total 0 (sin δ) with h | h
  · nlinarith [mul_le_mul_of_nonneg_right ht.2 h]
  · nlinarith [mul_le_mul_of_nonpos_right ht.1 h]

/-- 外接する多角形の1辺：単位法線の角が β_k（k ∈ ι）で O からの距離がすべて r の半平面の
共通部分を考える。第 j の直線の隣の直線の法線の角が β_j + b と β_j - a（0 < a, b < π）で，
他の法線の角は β_j + b から β_j + 2π - a の間にあるならば，第 j の直線上の部分（辺）は
接点からの符号つき距離が -r tan(a/2) 以上 r tan(b/2) 以下の点全体。 -/
theorem face_eq {ι : Type*} (O : Plane) (β : ι → ℝ) {r : ℝ} (hr : 0 < r) (j : ι) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 π) (hb : b ∈ Set.Ioo 0 π)
    (hnext : ∃ k, ∃ m : ℤ, β k = β j + b + m * (2 * π))
    (hprev : ∃ k, ∃ m : ℤ, β k = β j - a + m * (2 * π))
    (hother : ∀ k, k ≠ j → ∃ m : ℤ, β k - β j + m * (2 * π) ∈ Set.Icc b (2 * π - a)) :
    {x | (∀ k, proj O (β k) x ≤ r) ∧ proj O (β j) x = r} =
      edgePt O r (β j) '' Set.Icc (-(r * tan (a / 2))) (r * tan (b / 2)) := by
  ext x
  constructor
  · rintro ⟨hx, hxj⟩
    obtain ⟨t, rfl⟩ : ∃ t, x = edgePt O r (β j) t := ⟨_, eq_edgePt hxj⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨k, m, hk⟩ := hprev
      have h := hx k
      rw [proj_edgePt, hk, show β j - a + m * (2 * π) - β j = -a + m * (2 * π) by ring,
        cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_neg, sin_neg] at h
      have := le_mul_tan ha (r := r) (t := -t) (by linarith)
      linarith
    · obtain ⟨k, m, hk⟩ := hnext
      have h := hx k
      rw [proj_edgePt, hk, show β j + b + m * (2 * π) - β j = b + m * (2 * π) by ring,
        cos_add_int_mul_two_pi, sin_add_int_mul_two_pi] at h
      exact le_mul_tan hb h
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun k ↦ ?_, by rw [proj_edgePt, sub_self, cos_zero, sin_zero]; ring⟩
    rw [proj_edgePt]
    by_cases hk : k = j
    · subst hk; rw [sub_self, cos_zero, sin_zero]; ring_nf; rfl
    obtain ⟨m, hm⟩ := hother k hk
    rw [← cos_add_int_mul_two_pi _ m, ← sin_add_int_mul_two_pi _ m]
    exact affine_le ht (lower_le hr ha hb hm) (upper_le hr ha hb hm)

/-- 半平面の共通部分 {x | ∀ k, proj O (β k) x ≤ r} の境界は，各直線上の部分（辺）の和集合。 -/
theorem frontier_eq {ι : Type*} [Finite ι] (O : Plane) (β : ι → ℝ) (r : ℝ) :
    frontier {x | ∀ k, proj O (β k) x ≤ r} =
      ⋃ j, {x | (∀ k, proj O (β k) x ≤ r) ∧ proj O (β j) x = r} := by
  have hcont (α : ℝ) : Continuous (proj O α) := by unfold proj; fun_prop
  have hclosed : IsClosed {x | ∀ k, proj O (β k) x ≤ r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le (hcont _) continuous_const
  rw [hclosed.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hint⟩
    by_contra hne
    push Not at hne
    have hopen : IsOpen {x | ∀ k, proj O (β k) x < r} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (hcont _) continuous_const
    have hsub : {x | ∀ k, proj O (β k) x < r} ⊆ {x | ∀ k, proj O (β k) x ≤ r} :=
      fun y hy k ↦ (hy k).le
    exact hint (interior_maximal hsub hopen fun k ↦ lt_of_le_of_ne (hx k) (hne k hx))
  · rintro ⟨j, hx, hxj⟩
    refine ⟨hx, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hy : !₂[x 0 + ε / 2 * cos (β j), x 1 + ε / 2 * sin (β j)] ∈ Metric.ball x ε := by
      have hd : dist !₂[x 0 + ε / 2 * cos (β j), x 1 + ε / 2 * sin (β j)] x ^ 2 = (ε / 2) ^ 2 := by
        rw [dist_sq_coord]
        simp
        linear_combination (ε / 2) ^ 2 * cos_sq_add_sin_sq (β j)
      rw [Metric.mem_ball, (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 hd]
      linarith
    have h := hball hy j
    simp only [proj] at h hxj
    simp at h
    nlinarith [sin_sq_add_cos_sq (β j)]

/-- 閉集合の族で，どの2つの共通部分も高々1点ならば，和集合の μH[1] は各集合の μH[1] の和。 -/
theorem hausdorffMeasure_iUnion {ι : Type*} [Fintype ι] (F : ι → Set Plane)
    (hF : ∀ i, IsClosed (F i)) (hdisj : ∀ i j, i ≠ j → (F i ∩ F j).Subsingleton) :
    μH[1] (⋃ i, F i) = ∑ i, μH[1] (F i) := by
  rw [measure_iUnion₀ ?_ fun i ↦ (hF i).measurableSet.nullMeasurableSet, tsum_fintype]
  intro i j hij
  rcases (hdisj i j hij).eq_empty_or_singleton with h | ⟨z, h⟩
  · exact (by rw [h, measure_empty] : μH[1] (F i ∩ F j) = 0)
  · exact (by rw [h, ← segment_same ℝ z, hausdorffMeasure_segment, edist_self] :
      μH[1] (F i ∩ F j) = 0)

/-- 外接する多角形の周の長さ：単位法線の角が β_j，O からの距離がすべて r の半平面の共通部分で，
各直線 j の隣の直線の法線の角が β_j + b_j と β_j - a_j（0 < a_j, b_j < π）で，他の法線の角は
その間にない（β_j + b_j から β_j + 2π - a_j の間にある）とき，境界の μH[1] は
Σ_j r(tan(a_j/2) + tan(b_j/2))。 -/
theorem hausdorffMeasure_frontier {ι : Type*} [Fintype ι] (O : Plane) (β a b : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (ha : ∀ j, a j ∈ Set.Ioo 0 π) (hb : ∀ j, b j ∈ Set.Ioo 0 π)
    (hnext : ∀ j, ∃ k, ∃ m : ℤ, β k = β j + b j + m * (2 * π))
    (hprev : ∀ j, ∃ k, ∃ m : ℤ, β k = β j - a j + m * (2 * π))
    (hother : ∀ j k, k ≠ j → ∃ m : ℤ, β k - β j + m * (2 * π) ∈ Set.Icc (b j) (2 * π - a j)) :
    μH[1] (frontier {x | ∀ k, proj O (β k) x ≤ r}) =
      ∑ j, ENNReal.ofReal (r * (tan (a j / 2) + tan (b j / 2))) := by
  have hface (j : ι) := face_eq O β hr j (ha j) (hb j) (hnext j) (hprev j) (hother j)
  rw [frontier_eq, hausdorffMeasure_iUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hface, (isometry_edgePt O r (β j)).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    ring_nf
  · intro j
    rw [hface]
    exact (isCompact_Icc.image (isometry_edgePt O r (β j)).continuous).isClosed
  · rintro j k hjk x ⟨⟨-, hxj⟩, ⟨-, hxk⟩⟩ y ⟨⟨-, hyj⟩, ⟨-, hyk⟩⟩
    obtain ⟨m, hm⟩ := hother j k (Ne.symm hjk)
    obtain ⟨s, rfl⟩ : ∃ s, x = edgePt O r (β j) s := ⟨_, eq_edgePt hxj⟩
    obtain ⟨t, rfl⟩ : ∃ t, y = edgePt O r (β j) t := ⟨_, eq_edgePt hyj⟩
    rw [proj_edgePt, ← cos_add_int_mul_two_pi _ m, ← sin_add_int_mul_two_pi _ m] at hxk hyk
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = β k - β j + m * (2 * π) := ⟨_, rfl⟩
    rw [← hδ] at hm hxk hyk
    have hmin : min (a j) (b j) ∈ Set.Ioo 0 π :=
      ⟨lt_min (ha j).1 (hb j).1, (min_le_left _ _).trans_lt (ha j).2⟩
    have hcos : cos δ < 1 := by
      calc cos δ ≤ cos (min (a j) (b j)) := cos_le_cos_of_mem_Icc hmin.1.le
            ⟨(min_le_right _ _).trans hm.1, by linarith [hm.2, min_le_left (a j) (b j)]⟩
        _ < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hmin.2.le hmin.1
        _ = 1 := cos_zero
    have hsin : sin δ ≠ 0 := by
      intro h0
      rw [h0] at hxk
      nlinarith
    have : s = t := mul_right_cancel₀ hsin (by linarith)
    rw [this]

/-! ### 回転 -/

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

/-- cos(2π/5) = (√5 - 1)/4（cos 72° の値）。 -/
theorem cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  linear_combination h5 / 8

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
  have hu := edge_unit hA
  have hc (k : Fin 5) : (A (k + 1) 0 - A k 0) * (A (k + 1 + 1) 0 - A (k + 1) 0) +
      (A (k + 1) 1 - A k 1) * (A (k + 1 + 1) 1 - A (k + 1) 1) = cos (2 * π / 5) := by
    have h' := interior_angle hA (k + 1)
    rw [add_sub_cancel_right] at h'
    rw [dot_eq_neg_cos (hA.2.1 k) (hA.2.1 (k + 1)), h', cos_three_pi_div_five,
      cos_two_pi_div_five]
    ring
  set S : Fin 5 → ℝ := fun k ↦ (A (k + 1) 0 - A k 0) * (A (k + 1 + 1) 1 - A (k + 1) 1) -
    (A (k + 1) 1 - A k 1) * (A (k + 1 + 1) 0 - A (k + 1) 0) with hSdef
  have hS2 (k : Fin 5) : S k ^ 2 = 1 - cos (2 * π / 5) ^ 2 := cross_sq_eq (hu k) (hu (k + 1)) (hc k)
  have n1 : ∀ k : Fin 5, k + 1 + 1 + 1 ≠ k + 1 := by decide
  have n2 : ∀ k : Fin 5, k + 1 + 1 + 1 ≠ k + 1 + 1 := by decide
  have n3 : ∀ k : Fin 5, k ≠ k + 1 := by decide
  have n4 : ∀ k : Fin 5, k ≠ k + 1 + 1 := by decide
  have hpos (k : Fin 5) : 0 < S k * S (k + 1) := by
    have h := cross_mul_cross_pos (hA.2.1 (k + 1))
      (hA.1 (k + 1) (k + 1 + 1 + 1) k (n1 k) (n2 k) (n3 k) (n4 k))
    exact h.trans_eq (by simp only [hSdef]; ring)
  have hstep (k : Fin 5) : S (k + 1) = S k := cross_eq_of_mul_pos (hS2 k) (hS2 (k + 1)) (hpos k)
  have hall (k : Fin 5) : S k = S 0 := by
    fin_cases k
    · rfl
    · exact hstep 0
    · exact (hstep 1).trans (hstep 0)
    · exact (hstep 2).trans ((hstep 1).trans (hstep 0))
    · exact (hstep 3).trans ((hstep 2).trans ((hstep 1).trans (hstep 0)))
  refine ⟨S 0, by rw [hS2, sin_sq], fun k ↦ edge_rotate (hu k) (hc k) (hall k)⟩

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

/-- 三角形 O A_k A_{k+1} の点は P に含まれる（O ∈ P と凸性）。 -/
theorem mem_P_of_combo {A : Fin 5 → Plane} {O x : Plane} (hO : O ∈ P A) (k : Fin 5) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hx : x = (1 - α - β) • O + α • A k + β • A (k + 1)) : x ∈ P A := by
  have h := (convex_convexHull ℝ (Set.range A)).sum_mem (t := Finset.univ)
    (w := ![1 - α - β, α, β]) (z := ![O, A k, A (k + 1)])
    (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (fun i _ ↦ by
      fin_cases i
      · exact hO
      · exact subset_convexHull ℝ _ (Set.mem_range_self _)
      · exact subset_convexHull ℝ _ (Set.mem_range_self _))
  unfold P
  simpa [Fin.sum_univ_three, ← hx] using h

/-- 外接円の中心は5頂点の重心なので P に含まれる。 -/
theorem center_mem_P {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) {s : ℝ} (hs2 : s ^ 2 = sin (2 * π / 5) ^ 2) (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) : O ∈ P A := by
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

/-- 各辺の直線に関して頂点と同じ側（s × 外積 ≥ 0 の側）にある点は P に含まれる：辺 k の直線への
距離が最小になる k をとると，点は三角形 O A_k A_{k+1} に入る。 -/
theorem mem_P_of_inside {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) {s : ℝ} (hs2 : s ^ 2 = sin (2 * π / 5) ^ 2) (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) {x : Plane}
    (hx : ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0))) : x ∈ P A := by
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
  refine mem_P_of_combo (center_mem_P hA hO hs2 hs) k hα hβ hαβ ?_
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

/-- P は，各辺の直線に関して頂点と同じ側（s × 外積 ≥ 0 の側）にある点全体。 -/
theorem P_eq_inside {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) {s : ℝ} (hs2 : s ^ 2 = sin (2 * π / 5) ^ 2) (hs : ∀ k : Fin 5,
      A (k + 1 + 1) 0 - A (k + 1) 0 =
          cos (2 * π / 5) * (A (k + 1) 0 - A k 0) - s * (A (k + 1) 1 - A k 1) ∧
        A (k + 1 + 1) 1 - A (k + 1) 1 =
          s * (A (k + 1) 0 - A k 0) + cos (2 * π / 5) * (A (k + 1) 1 - A k 1)) :
    P A = {x | ∀ k : Fin 5, 0 ≤ s * ((A (k + 1) 0 - A k 0) * (x 1 - A k 1) -
      (A (k + 1) 1 - A k 1) * (x 0 - A k 0))} :=
  Set.Subset.antisymm
    (convexHull_min (Set.range_subset_iff.2 fun j k ↦ vertex_inside hA hs j k) (convex_inside A s))
    fun _ hx ↦ mem_P_of_inside hA hO hs2 hs hx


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

/-- P は，O からの距離が (1 + cos(2π/5))/(2 sin(2π/5))（内接円の半径）で，単位法線の角が
φ + 2πk/5（k = 0, …, 4）の5本の直線で区切られる半平面の共通部分。 -/
theorem P_eq_proj {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane}
    (hO : IsCircumcenter A O) : ∃ φ, P A = {x | ∀ k : Fin 5,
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
  have hset : P A = {x | ∀ k : Fin 5, proj O (φ + σ * (2 * π * (k : ℕ) / 5)) x ≤
      (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5))} := by
    rw [P_eq_inside hA hO hs2 hs]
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

/-- 0 < θ < 2π/5 のとき，P と P_θ の共通部分は，K の内接円（半径 r）に外接する十角形で，各辺は
接点で長さ r tan(θ/2) と r tan(π/5 - θ/2) に分かれる。よって
ℓ_θ = 10r(tan(θ/2) + tan(π/5 - θ/2)) = 10 cos(π/5)/(cos(π/5) + cos(θ - π/5))
（= 10 sin 54°/(sin 54° + sin(126° - θ))）。 -/
theorem ℓ_eq {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane} (hO : IsCircumcenter A O)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π / 5)) :
    ℓ A O θ = 10 * cos (π / 5) / (cos (π / 5) + cos (θ - π / 5)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨φ, hP⟩ := P_eq_proj hA hO
  have hsin : 0 < sin (2 * π / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hcos : 0 < cos (2 * π / 5) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hr : 0 < (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5)) := by positivity
  -- P ∩ P_θ は，法線の角が φ + 2πk/5 と φ + 2πk/5 + θ の10本の直線で区切られる半平面の共通部分
  have hint : P A ∩ Pθ A O θ = {x | ∀ j : Fin 5 × Fin 2,
      proj O (φ + 2 * π * (j.1 : ℕ) / 5 + (j.2 : ℕ) * θ) x ≤
        (1 + cos (2 * π / 5)) / (2 * sin (2 * π / 5))} := by
    rw [Pθ, hP, rotate_image]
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
  unfold ℓ
  rw [hint, hausdorffMeasure_frontier O _ _ _ hr ha hb hnext hprev hother]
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

end NyushiMath.Tohoku.Y2025.Science.Problem06
