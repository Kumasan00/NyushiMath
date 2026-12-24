module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.MeanInequality

/-!
# 慶應義塾大学 2025年度入試 理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem02

open RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 P(1, 1)。 -/
noncomputable def P : Plane := !₂[1, 1]

/-- 点 Q(1, -1)。 -/
noncomputable def Q : Plane := !₂[1, -1]

/-- 曲線 C を表す関数 f(x) = 1/(x - 4)（x > 4 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / (x - 4)

/-- 曲線 C: y = 1/(x - 4)（x > 4）。 -/
def C : Set Plane := {X | 4 < X 0 ∧ X 1 = f (X 0)}

/-- 直線 l は点 A を接点とする曲線 C の接線：A は C 上の点で，l は A を通り，傾きが微分係数 f'(x)
（x は A の x 座標）の直線。 -/
def IsTangentAt (l : Set Plane) (A : Plane) : Prop :=
  A ∈ C ∧ l = {X | X 1 = deriv f (A 0) * (X 0 - A 0) + A 1}

/-- (2) の条件：点 B は曲線 C 上にあり，PB→・PA→ + PA→・AQ→ + AB→・AQ→ = -2/3 を満たす。 -/
def IsB (A B : Plane) : Prop :=
  B ∈ C ∧ ⟪B - P, A - P⟫ + ⟪A - P, Q - A⟫ + ⟪B - A, Q - A⟫ = -2 / 3

/-- (3) の点 A(7, 1/3)（(2) の答えを代入）。 -/
noncomputable def ansA : Plane := !₂[7, 1 / 3]

/-- (3) の点 B(19/4, 4/3)（(2) の答えを代入）。 -/
noncomputable def ansB : Plane := !₂[19 / 4, 4 / 3]

/-- 点 R(t + 4, 1/t)。 -/
noncomputable def R (t : ℝ) : Plane := !₂[t + 4, 1 / t]

/-- 点 S は線分 AR を 2 : 1 に内分する点。 -/
noncomputable def S (t : ℝ) : Plane := AffineMap.lineMap ansA (R t) (2 / 3 : ℝ)

/-- 点 T(u, v) は線分 BS を 3 : 2 に内分する点（u は `T t 0`，v は `T t 1`）。 -/
noncomputable def T (t : ℝ) : Plane := AffineMap.lineMap ansB (S t) (3 / 5 : ℝ)

/-- (3) の t の範囲：t は正の数で，点 R は点 A と異なる。 -/
def D : Set ℝ := {t | 0 < t ∧ R t ≠ ansA}

/-- (3) (サ) の対象：t が `D` を動くとき，uv の値を最小にする t 全体。 -/
def minimizers : Set ℝ := {t | t ∈ D ∧ IsMinOn (fun s ↦ T s 0 * T s 1) D t}

/-- x > 4 のとき，f'(x) = -1/(x - 4)²。 -/
theorem deriv_f {x : ℝ} (hx : 4 < x) : deriv f x = -1 / (x - 4) ^ 2 := by
  have hx' : x - 4 ≠ 0 := (sub_pos.2 hx).ne'
  have h := ((hasDerivAt_id x).sub_const 4).inv hx'
  have hf : f = (fun y ↦ id y - 4)⁻¹ := by
    ext y
    simp [f]
  rw [hf, h.deriv, id]

/-- C 上の x 座標が a の点における接線が点 (1, q) を通るとき，q(a - 4)² = (a - 1) + (a - 4)。 -/
theorem eq_of_mem_tangent {l : Set Plane} {A X : Plane} (h : IsTangentAt l A) (hX : X ∈ l)
    (hX₀ : X 0 = 1) : X 1 * (A 0 - 4) ^ 2 = (A 0 - 1) + (A 0 - 4) := by
  obtain ⟨⟨hA, hA₁⟩, rfl⟩ := h
  have hX : X 1 = deriv f (A 0) * (X 0 - A 0) + A 1 := hX
  have hA' : A 0 - 4 ≠ 0 := (sub_pos.2 hA).ne'
  rw [hX, hX₀, deriv_f hA, hA₁, f]
  field_simp
  ring

/-- (1) 曲線 C の接線で点 Q を通るものは存在しない。 -/
theorem part1 : ¬∃ l A, IsTangentAt l A ∧ Q ∈ l := by
  rintro ⟨l, A, h, hQ⟩
  have h₁ := eq_of_mem_tangent h hQ (by simp [Q])
  have hq : Q 1 = -1 := by simp [Q]
  rw [hq] at h₁
  nlinarith [sq_nonneg (A 0 - 3)]

/-- 点 (7, 1/3) における C の接線は y = -x/9 + 10/9。 -/
theorem isTangentAt_seven :
    IsTangentAt {X | X 1 = -(1 / 9) * X 0 + 10 / 9} !₂[7, 1 / 3] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero]
    norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f]
    norm_num
  · ext X
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      deriv_f (show (4 : ℝ) < 7 by norm_num)]
    change X 1 = _ ↔ X 1 = _
    ring_nf

/-- C の接線が点 P を通るとき，接点 A の x 座標 a は (a - 3)(a - 7) = 0 と a > 4 を満たすから，
A = (7, 1/3)。 -/
theorem eq_A_of_P_mem {l : Set Plane} {A : Plane} (h : IsTangentAt l A) (hP : P ∈ l) :
    A = !₂[7, 1 / 3] := by
  have h₁ := eq_of_mem_tangent h hP (by simp [P])
  have hp : P 1 = 1 := by simp [P]
  rw [hp] at h₁
  obtain ⟨⟨hA, hA₁⟩, -⟩ := h
  have h₂ : (A 0 - 3) * (A 0 - 7) = 0 := by linarith
  have h₃ : A 0 = 7 := by
    rcases mul_eq_zero.1 h₂ with h | h <;> linarith
  refine NyushiMath.eq_vec_iff_fin_two.2 ⟨h₃, ?_⟩
  rw [hA₁, h₃, f]
  norm_num

/-- PB→・PA→ + PA→・AQ→ + AB→・AQ→ = PB→・PQ→。 -/
theorem inner_sum_eq (A B : Plane) :
    ⟪B - P, A - P⟫ + ⟪A - P, Q - A⟫ + ⟪B - A, Q - A⟫ = ⟪B - P, Q - P⟫ := by
  rw [add_assoc, ← inner_add_left, sub_add_sub_cancel', ← inner_add_right, sub_add_sub_cancel']

/-- PQ→ = (0, -2) より，B についての条件は B = (19/4, 4/3) と同値（A によらない）。 -/
theorem isB_iff (A B : Plane) : IsB A B ↔ B = !₂[19 / 4, 4 / 3] := by
  have h : ⟪B - P, Q - P⟫ = -2 * (B 1 - 1) := by
    rw [NyushiMath.inner_eq_fin_two]
    simp [P, Q]
    ring
  rw [IsB, inner_sum_eq, h, NyushiMath.eq_vec_iff_fin_two]
  constructor
  · rintro ⟨⟨hB, hB₁⟩, h₁⟩
    have h₂ : B 1 = 4 / 3 := by linarith
    have hB' : B 0 - 4 ≠ 0 := (sub_pos.2 hB).ne'
    rw [h₂, f, eq_div_iff hB'] at hB₁
    exact ⟨by linarith, h₂⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h₀]
      norm_num
    · rw [h₀, h₁, f]
      norm_num
    · rw [h₁]
      norm_num

/-- (2) 曲線 C の接線で点 P を通るもの l と接点 A はただ1組で，(キ) l の方程式は y = -x/9 + 10/9，
(ク) A の座標は (7, 1/3)。(ケ) この A に対して，条件を満たす C 上の点 B はただ1つで，その座標は
(19/4, 4/3)。 -/
theorem part2 :
    (∀ l A, IsTangentAt l A ∧ P ∈ l ↔
      l = {X | X 1 = -(1 / 9) * X 0 + 10 / 9} ∧ A = !₂[7, 1 / 3]) ∧
    ∀ l A, IsTangentAt l A → P ∈ l → ∀ B, IsB A B ↔ B = !₂[19 / 4, 4 / 3] := by
  refine ⟨fun l A ↦ ⟨fun ⟨h, hP⟩ ↦ ?_, ?_⟩, fun l A _ _ B ↦ isB_iff A B⟩
  · obtain rfl := eq_A_of_P_mem h hP
    exact ⟨h.2.trans isTangentAt_seven.2.symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨isTangentAt_seven, ?_⟩
    change P 1 = -(1 / 9) * P 0 + 10 / 9
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- u = (2/5)t + 49/10，v = 2/(5t) + 3/5。 -/
theorem T_coord (t : ℝ) : T t 0 = 2 / 5 * t + 49 / 10 ∧ T t 1 = 2 / 5 * (1 / t) + 3 / 5 := by
  constructor <;> simp [T, S, R, ansA, ansB, AffineMap.lineMap_apply] <;> ring

/-- t > 0 のとき，uv = (6t + 49/t)/25 + 31/10。 -/
theorem uv_eq {t : ℝ} (ht : 0 < t) : T t 0 * T t 1 = (6 * t + 49 / t) / 25 + 31 / 10 := by
  rw [(T_coord t).1, (T_coord t).2]
  field_simp
  ring

/-- R(t + 4, 1/t) が A(7, 1/3) と異なるのは t ≠ 3 のとき。 -/
theorem mem_D_iff {t : ℝ} : t ∈ D ↔ 0 < t ∧ t ≠ 3 := by
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [R, ansA, NyushiMath.vec_eq_iff_fin_two]
  constructor
  · rintro ⟨h, -⟩
    linarith
  · rintro rfl
    norm_num

/-- 2√(6・49) = 14√6。 -/
theorem two_mul_sqrt_eq : 2 * √(6 * 49) = 14 * √6 := by
  rw [show (6 * 49 : ℝ) = 6 * 7 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- 相加平均と相乗平均の大小関係：t > 0 のとき 6t + 49/t ≧ 14√6。 -/
theorem le_add_div {t : ℝ} (ht : 0 < t) : 14 * √6 ≤ 6 * t + 49 / t := by
  have h := NyushiMath.two_mul_sqrt_mul_le_mul_add_div (a := 6) (b := 49) (by norm_num)
    (by norm_num) ht
  rwa [two_mul_sqrt_eq] at h

/-- 等号成立の条件：t > 0 のとき，6t + 49/t = 14√6 となるのは t = 7√6/6 のとき。 -/
theorem add_div_eq_iff {t : ℝ} (ht : 0 < t) : 6 * t + 49 / t = 14 * √6 ↔ t = 7 * √6 / 6 := by
  have h : √(49 / 6) = 7 * √6 / 6 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    linear_combination -(49 / 36) * Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  rw [← two_mul_sqrt_eq, NyushiMath.mul_add_div_eq_two_mul_sqrt_mul_iff (by norm_num)
    (by norm_num) ht, h]

/-- t = 7√6/6 は t の範囲に入る（0 < 7√6/6 かつ 7√6/6 ≠ 3）。 -/
theorem mem_D : 7 * √6 / 6 ∈ D := by
  refine mem_D_iff.2 ⟨by positivity, fun h ↦ ?_⟩
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [show √6 = 18 / 7 by linarith] at h6
  norm_num at h6

/-- (3) (コ) u = (2/5)t + 49/10，(サ) uv の値が最小となるのは t = 7√6/6 のとき（かつそのときだけ）。 -/
theorem part3 :
    (∀ t ∈ D, T t 0 = 2 / 5 * t + 49 / 10) ∧ minimizers = {7 * √6 / 6} := by
  refine ⟨fun t _ ↦ (T_coord t).1, Set.ext fun t ↦ ?_⟩
  have hm := (add_div_eq_iff mem_D.1).2 rfl
  constructor
  · rintro ⟨ht, hmin⟩
    have h : T t 0 * T t 1 ≤ T (7 * √6 / 6) 0 * T (7 * √6 / 6) 1 := hmin mem_D
    rw [uv_eq ht.1, uv_eq mem_D.1, hm] at h
    exact (add_div_eq_iff ht.1).1 (le_antisymm (by linarith) (le_add_div ht.1))
  · rintro rfl
    refine ⟨mem_D, fun s hs ↦ ?_⟩
    change T (7 * √6 / 6) 0 * T (7 * √6 / 6) 1 ≤ T s 0 * T s 1
    rw [uv_eq hs.1, uv_eq mem_D.1, hm]
    linarith [le_add_div hs.1]

namespace Alt.Slope

/-- C の接線は傾きが負だから，接点 A より左側では y 座標が A の y 座標より大きく，正である。 -/
theorem pos_of_mem_tangent {l : Set Plane} {A X : Plane} (h : IsTangentAt l A) (hX : X ∈ l)
    (hXA : X 0 < A 0) : 0 < X 1 := by
  obtain ⟨⟨hA, hA₁⟩, rfl⟩ := h
  have hX : X 1 = deriv f (A 0) * (X 0 - A 0) + A 1 := hX
  have hA' : 0 < A 0 - 4 := sub_pos.2 hA
  have h₁ : 0 < A 1 := by
    rw [hA₁, f]
    positivity
  have h₂ : deriv f (A 0) < 0 := by
    rw [deriv_f hA]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  rw [hX]
  linarith [mul_pos_of_neg_of_neg h₂ (sub_neg.2 hXA)]

/-- (1) 別解（接線の傾きの符号）：曲線 C の接線で点 Q を通るものは存在しない。 -/
theorem part1 : ¬∃ l A, IsTangentAt l A ∧ Q ∈ l := by
  rintro ⟨l, A, h, hQ⟩
  have hA : 4 < A 0 := h.1.1
  have hq : Q 0 = 1 := by simp [Q]
  have h₁ := pos_of_mem_tangent h hQ (by linarith)
  simp only [Q, Matrix.cons_val_one] at h₁
  norm_num at h₁

end Alt.Slope

namespace Alt.Discriminant

/-- C と直線 y = m(x - 1) + q の式から y を消去した2次方程式
mx² + (q - 5m)x + 4m - 4q - 1 = 0 は，直線が C の接線のとき接点の x 座標 a を重解にもつ。
m は接線の傾きで，m < 0。 -/
theorem exists_slope {l : Set Plane} {A X : Plane} (h : IsTangentAt l A) (hX : X ∈ l)
    (hX₀ : X 0 = 1) : ∃ m < 0, ∀ x, m * (x * x) + (X 1 - 5 * m) * x + (4 * m - 4 * X 1 - 1) =
      m * (x - A 0) ^ 2 := by
  obtain ⟨⟨hA, hA₁⟩, rfl⟩ := h
  have hX : X 1 = deriv f (A 0) * (X 0 - A 0) + A 1 := hX
  have hA' : 0 < A 0 - 4 := sub_pos.2 hA
  refine ⟨-1 / (A 0 - 4) ^ 2, div_neg_of_neg_of_pos (by norm_num) (by positivity), fun x ↦ ?_⟩
  rw [hX, hX₀, deriv_f hA, hA₁, f]
  field_simp
  ring

/-- 点 (1, q) を通る C の接線の傾き m は，重解条件 (q - 5m)² - 4m(4m - 4q - 1) = 0 を満たし，
接点の x 座標 a は重解 2ma = -(q - 5m) である。 -/
theorem exists_discrim_eq_zero {l : Set Plane} {A X : Plane} (h : IsTangentAt l A) (hX : X ∈ l)
    (hX₀ : X 0 = 1) : ∃ m < 0, discrim m (X 1 - 5 * m) (4 * m - 4 * X 1 - 1) = 0 ∧
      2 * m * A 0 = -(X 1 - 5 * m) := by
  obtain ⟨m, hm, h⟩ := exists_slope h hX hX₀
  have h₀ := h 0
  have h₁ := h 1
  have hb : 2 * m * A 0 = -(X 1 - 5 * m) := by linarith
  refine ⟨m, hm, ?_, hb⟩
  have hc : 4 * m - 4 * X 1 - 1 = m * A 0 ^ 2 := by linarith
  rw [discrim, hc, show X 1 - 5 * m = -(2 * m * A 0) by linarith]
  ring

/-- (1) 別解（重解条件）：曲線 C の接線で点 Q を通るものは存在しない。 -/
theorem part1 : ¬∃ l A, IsTangentAt l A ∧ Q ∈ l := by
  rintro ⟨l, A, h, hQ⟩
  obtain ⟨m, -, hd, -⟩ := exists_discrim_eq_zero h hQ (by simp [Q])
  have hq : Q 1 = -1 := by simp [Q]
  rw [hq, discrim] at hd
  nlinarith [sq_nonneg (9 * m - 1)]

/-- 点 P を通る C の接線の傾き m は (9m + 1)(m + 1) = 0 を満たす。m = -1 のとき重解は 3 で
x > 4 に反するから，m = -1/9 で，接点は A = (7, 1/3)。 -/
theorem eq_A_of_P_mem {l : Set Plane} {A : Plane} (h : IsTangentAt l A) (hP : P ∈ l) :
    A = !₂[7, 1 / 3] := by
  obtain ⟨m, -, hd, ha⟩ := exists_discrim_eq_zero h hP (by simp [P])
  have hp : P 1 = 1 := by simp [P]
  rw [hp] at hd ha
  obtain ⟨⟨hA, hA₁⟩, -⟩ := h
  have hm : (9 * m + 1) * (m + 1) = 0 := by
    rw [discrim] at hd
    linarith
  have h₃ : A 0 = 7 := by
    rcases mul_eq_zero.1 hm with h | h
    · rw [show m = -1 / 9 by linarith] at ha
      linarith
    · rw [show m = -1 by linarith] at ha
      linarith
  refine NyushiMath.eq_vec_iff_fin_two.2 ⟨h₃, ?_⟩
  rw [hA₁, h₃, f]
  norm_num

/-- (2) 別解（重解条件）：曲線 C の接線で点 P を通るもの l と接点 A はただ1組で，(キ) l の方程式は
y = -x/9 + 10/9，(ク) A の座標は (7, 1/3)。(ケ) この A に対して，条件を満たす C 上の点 B は
ただ1つで，その座標は (19/4, 4/3)。 -/
theorem part2 :
    (∀ l A, IsTangentAt l A ∧ P ∈ l ↔
      l = {X | X 1 = -(1 / 9) * X 0 + 10 / 9} ∧ A = !₂[7, 1 / 3]) ∧
    ∀ l A, IsTangentAt l A → P ∈ l → ∀ B, IsB A B ↔ B = !₂[19 / 4, 4 / 3] := by
  refine ⟨fun l A ↦ ⟨fun ⟨h, hP⟩ ↦ ?_, ?_⟩, fun l A _ _ B ↦ isB_iff A B⟩
  · obtain rfl := eq_A_of_P_mem h hP
    exact ⟨h.2.trans isTangentAt_seven.2.symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨isTangentAt_seven, ?_⟩
    change P 1 = -(1 / 9) * P 0 + 10 / 9
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Alt.Discriminant

namespace Alt.Derivative

/-- uv を t で表した関数 g(t) = (6t + 49/t)/25 + 31/10 の導関数は，t > 0 で
g'(t) = (6 - 49/t²)/25。 -/
theorem hasDerivAt_uv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ (6 * t + 49 / t) / 25 + 31 / 10) ((6 - 49 / t ^ 2) / 25) t := by
  have h := ((((hasDerivAt_id' t).const_mul 6).fun_add
    ((hasDerivAt_inv ht.ne').const_mul 49)).div_const 25).add_const (31 / 10)
  simp only [← div_eq_mul_inv] at h
  exact h.congr_deriv (by ring)

/-- g は 0 < t ≦ 7√6/6 で減少する。 -/
theorem strictAntiOn_uv :
    StrictAntiOn (fun t : ℝ ↦ (6 * t + 49 / t) / 25 + 31 / 10) (Set.Ioc 0 (7 * √6 / 6)) := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun t ht ↦ (hasDerivAt_uv ht.1).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  have h : t ^ 2 < (7 * √6 / 6) ^ 2 := pow_lt_pow_left₀ ht.2 ht.1.le two_ne_zero
  have h' : 6 < 49 / t ^ 2 := by
    rw [lt_div_iff₀ (pow_pos ht.1 2)]
    linarith
  rw [(hasDerivAt_uv ht.1).deriv]
  linarith

/-- g は t ≧ 7√6/6 で増加する。 -/
theorem strictMonoOn_uv :
    StrictMonoOn (fun t : ℝ ↦ (6 * t + 49 / t) / 25 + 31 / 10) (Set.Ici (7 * √6 / 6)) := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h₀ : 0 < 7 * √6 / 6 := by positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t ht ↦ (hasDerivAt_uv (h₀.trans_le ht)).continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht₀ : 0 < t := h₀.trans ht
  have h : (7 * √6 / 6) ^ 2 < t ^ 2 := pow_lt_pow_left₀ ht h₀.le two_ne_zero
  have h' : 49 / t ^ 2 < 6 := by
    rw [div_lt_iff₀ (pow_pos ht₀ 2)]
    linarith
  rw [(hasDerivAt_uv ht₀).deriv]
  linarith

/-- t > 0，t ≠ 7√6/6 のとき，uv の値は t = 7√6/6 のときの値より大きい。 -/
theorem uv_lt {t : ℝ} (ht : 0 < t) (hne : t ≠ 7 * √6 / 6) :
    T (7 * √6 / 6) 0 * T (7 * √6 / 6) 1 < T t 0 * T t 1 := by
  have h₀ : 0 < 7 * √6 / 6 := by positivity
  rw [uv_eq ht, uv_eq h₀]
  rcases lt_or_gt_of_ne hne with h | h
  · exact strictAntiOn_uv ⟨ht, h.le⟩ ⟨h₀, le_rfl⟩ h
  · exact strictMonoOn_uv Set.self_mem_Ici h.le h

/-- (3) 別解（微分法）：(コ) u = (2/5)t + 49/10，(サ) uv の値が最小となるのは t = 7√6/6 のとき
（かつそのときだけ）。 -/
theorem part3 :
    (∀ t ∈ D, T t 0 = 2 / 5 * t + 49 / 10) ∧ minimizers = {7 * √6 / 6} := by
  refine ⟨fun t _ ↦ (T_coord t).1, Set.ext fun t ↦ ?_⟩
  constructor
  · rintro ⟨ht, hmin⟩
    by_contra hne
    exact (uv_lt ht.1 hne).not_ge (hmin mem_D)
  · rintro rfl
    refine ⟨mem_D, fun s hs ↦ ?_⟩
    rcases eq_or_ne s (7 * √6 / 6) with rfl | hne
    · exact le_refl (T (7 * √6 / 6) 0 * T (7 * √6 / 6) 1)
    · exact (uv_lt hs.1 hne).le

end Alt.Derivative

end NyushiMath.Keio.Y2025.SciEng.Problem02
