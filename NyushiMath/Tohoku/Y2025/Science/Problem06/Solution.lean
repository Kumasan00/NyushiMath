module

public import Mathlib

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

/-- 0 < θ < 2π/5 のとき，P と P_θ の共通部分は合同な辺 10 本からなる十角形で，その1辺を
三角形の正弦定理で求めると ℓ_θ = 10 cos(π/5)/(cos(π/5) + cos(θ - π/5))
（= 10 sin 54°/(sin 54° + sin(126° - θ))）。 -/
theorem ℓ_eq {A : Fin 5 → Plane} (hA : IsRegularPentagon A) {O : Plane} (hO : IsCircumcenter A O)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π / 5)) :
    ℓ A O θ = 10 * cos (π / 5) / (cos (π / 5) + cos (θ - π / 5)) := by
  sorry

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
