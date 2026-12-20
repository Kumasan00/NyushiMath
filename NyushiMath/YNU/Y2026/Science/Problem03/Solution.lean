module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Vector

/-!
# 横浜国立大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem03

open EuclideanGeometry Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(3, 0, 5)。 -/
def A : Space := !₂[3, 0, 5]

/-- 点 B(2, √2, 4)。 -/
noncomputable def B : Space := !₂[2, √2, 4]

/-- 点 C(3, 2√2, 1)。 -/
noncomputable def C : Space := !₂[3, 2 * √2, 1]

/-- 点 P(3, 0, 3)。 -/
def P : Space := !₂[3, 0, 3]

/-- 3 点 A，B，C を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 球面 S の条件：中心が P であり，α に点 D で接する（α と S の共有点は D だけ）。 -/
def IsS (S : Sphere Space) (D : Space) : Prop :=
  S.center = P ∧ (α : Set Space) ∩ S = {D}

/-- 点 Q(0, 0, 5)。 -/
def Q : Space := !₂[0, 0, 5]

/-- 平面 z = 0 上の点 R(X, Y, 0)。 -/
def R (X Y : ℝ) : Space := !₂[X, Y, 0]

/-- AB→ = (-1, √2, -1)。 -/
theorem B_sub_A : B - A = !₂[-1, √2, -1] := by
  simp only [B, A]
  rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_eq_iff_fin_three]
  norm_num

/-- AC→ = (0, 2√2, -4)。 -/
theorem C_sub_A : C - A = !₂[0, 2 * √2, -4] := by
  simp only [C, A]
  rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_eq_iff_fin_three]
  norm_num

/-- 平面 α 上の点：X が α 上にあることは，実数 s，t を用いて AX→ = s AB→ + t AC→，
すなわち X = A + s AB→ + t AC→ と表せることと同値。 -/
theorem mem_α_iff {X : Space} : X ∈ α ↔ ∃ s t : ℝ, X = A + s • (B - A) + t • (C - A) := by
  rw [α, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  refine exists₂_congr fun s t ↦ ?_
  rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, sub_eq_iff_eq_add', add_assoc]

/-- 座標で書くと，α 上の点 X は実数 s，t を用いて X = (3 - s, √2 s + 2√2 t, 5 - s - 4t)。 -/
theorem A_add_smul (s t : ℝ) :
    A + s • (B - A) + t • (C - A) = !₂[3 - s, √2 * s + 2 * √2 * t, 5 - s - 4 * t] := by
  rw [B_sub_A, C_sub_A]
  simp only [A]
  rw [NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
  refine ⟨by ring, by ring, by ring⟩

/-- 接点 D は α 上にあり，PD→ は α 上のベクトル AB→，AC→ に垂直（PD→·AB→ = 0，PD→·AC→ = 0）。
S の半径は PD。 -/
theorem isS_spec {S : Sphere Space} {D : Space} (hS : IsS S D) :
    D ∈ α ∧ inner ℝ (D - P) (B - A) = 0 ∧ inner ℝ (D - P) (C - A) = 0 ∧
      dist D P = S.radius := by
  obtain ⟨hc, h⟩ := hS
  have ht := (NyushiMath.inter_sphere_eq_singleton_iff S α D).1 h
  have hmem : ∀ X ∈ ({A, B, C} : Set Space), X ∈ α := fun X hX ↦ mem_affineSpan ℝ hX
  have hA := ht.inner_left_eq_zero_of_mem (hmem A (by simp))
  have hB := ht.inner_left_eq_zero_of_mem (hmem B (by simp))
  have hC := ht.inner_left_eq_zero_of_mem (hmem C (by simp))
  rw [vsub_eq_sub, vsub_eq_sub, hc] at hA hB hC
  refine ⟨ht.mem_space, ?_, ?_, ?_⟩
  · rw [real_inner_comm, show B - A = (B - D) - (A - D) by abel, inner_sub_left, hA, hB, sub_zero]
  · rw [real_inner_comm, show C - A = (C - D) - (A - D) by abel, inner_sub_left, hA, hC, sub_zero]
  · rw [← hc]
    exact EuclideanGeometry.mem_sphere.1 ht.mem_sphere

/-- AD→ = s AB→ + t AC→ とおくと，PD→·AB→ = 0 から s + 2t = 1/2，PD→·AC→ = 0 から s + 3t = 1。
これを解いて s = -1/2，t = 1/2，すなわち D = (7/2, √2/2, 7/2)。 -/
theorem D_eq {D : Space} (hα : D ∈ α) (hB : inner ℝ (D - P) (B - A) = 0)
    (hC : inner ℝ (D - P) (C - A) = 0) : D = !₂[7 / 2, √2 / 2, 7 / 2] := by
  obtain ⟨s, t, rfl⟩ := mem_α_iff.1 hα
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [A_add_smul, B_sub_A] at hB
  rw [A_add_smul, C_sub_A] at hC
  simp only [P] at hB hC
  rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three] at hB hC
  have e1 : s + 2 * t = 1 / 2 := by linear_combination hB / 4 - (s + 2 * t) / 4 * h2
  have e2 : s + 3 * t = 1 := by linear_combination hC / 8 - (s + 2 * t) / 4 * h2
  have hs : s = -1 / 2 := by linarith
  have ht : t = 1 / 2 := by linarith
  subst hs ht
  rw [A_add_smul, NyushiMath.vec_eq_iff_fin_three]
  refine ⟨by ring, by ring, by ring⟩

/-- PD = √((1/2)² + (√2/2)² + (1/2)²) = 1（D = (7/2, √2/2, 7/2)）。 -/
theorem dist_D_P : dist (!₂[7 / 2, √2 / 2, 7 / 2] : Space) P = 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [P]
  rw [NyushiMath.vec_dist_fin_three,
    show (7 / 2 - 3 : ℝ) ^ 2 + (√2 / 2 - 0) ^ 2 + (7 / 2 - 3) ^ 2 = 1 by
      linear_combination h2 / 4,
    Real.sqrt_one]

/-- 条件を満たす球面 S と接点 D が存在する（中心 P，半径 1 の球面と D(7/2, √2/2, 7/2)）。 -/
theorem exists_isS : ∃ S D, IsS S D := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨P, 1⟩, !₂[7 / 2, √2 / 2, 7 / 2], rfl, ?_⟩
  rw [NyushiMath.inter_sphere_eq_singleton_iff]
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · rw [EuclideanGeometry.mem_sphere, dist_D_P]
  · refine mem_α_iff.2 ⟨-1 / 2, 1 / 2, ?_⟩
    rw [A_add_smul, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨by ring, by ring, by ring⟩
  · obtain ⟨s, t, rfl⟩ := mem_α_iff.1 hx
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub,
      A_add_smul]
    simp only [P]
    rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three,
      NyushiMath.vec_inner_fin_three]
    linear_combination (s / 2 + t - 1 / 4) * h2

/-- Q と R は異なる点である（z 座標が 5 と 0）ので，直線 QR が定まる。 -/
theorem Q_ne_R (X Y : ℝ) : Q ≠ R X Y := by
  intro h
  have := congrArg (· 2) h
  simp [Q, R] at this

/-- (1) 内積 AB→ · AC→ は 8。 -/
theorem part1 : inner ℝ (B - A) (C - A) = 8 := by
  rw [B_sub_A, C_sub_A, NyushiMath.vec_inner_fin_three]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 2 * h2

/-- (2) 接点は D(7/2, √2/2, 7/2)，S の半径は r = 1。 -/
theorem part2 (S : Sphere Space) (D : Space) (hS : IsS S D) :
    D = !₂[7 / 2, √2 / 2, 7 / 2] ∧ S.radius = 1 := by
  obtain ⟨hα, hB, hC, hr⟩ := isS_spec hS
  have hD := D_eq hα hB hC
  refine ⟨hD, ?_⟩
  rw [← hr, hD, dist_D_P]

/-- 直線 QR 上の点は，実数 k を用いて OQ→ + k QR→ = (kX, kY, 5 - 5k) と表せる。 -/
theorem mem_line_QR_iff {X Y : ℝ} {p : Space} :
    p ∈ line[ℝ, Q, R X Y] ↔ ∃ k : ℝ, p = !₂[k * X, k * Y, 5 - 5 * k] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun k ↦ ?_
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, eq_comm]
  have e : k • (R X Y - Q) + Q = !₂[k * X, k * Y, 5 - 5 * k] := by
    simp only [Q, R]
    rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
      NyushiMath.vec_eq_iff_fin_three]
    refine ⟨by ring, by ring, by ring⟩
  rw [e]

/-- 点 (kX, kY, 5 - 5k) が S（中心 P(3, 0, 3)，半径 1：(x - 3)² + y² + (z - 3)² = 1）上にあることは，
(X² + Y² + 25)k² - 2(3X + 10)k + 12 = 0 と同値。 -/
theorem mem_S_iff (X Y k : ℝ) :
    (!₂[k * X, k * Y, 5 - 5 * k] : Space) ∈ Metric.sphere P 1 ↔
      (X ^ 2 + Y ^ 2 + 25) * k ^ 2 - 2 * (3 * X + 10) * k + 12 = 0 := by
  rw [NyushiMath.mem_sphere_iff_fin_three zero_le_one]
  simp only [P, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow]
  constructor <;> intro h <;> linear_combination h

/-- k の2次方程式 (X² + Y² + 25)k² - 2(3X + 10)k + 12 = 0 が実数解をもつ条件は，
判別式 D について D/4 = (3X + 10)² - 12(X² + Y² + 25) ≥ 0。 -/
theorem exists_root_iff (X Y : ℝ) :
    (∃ k : ℝ, (X ^ 2 + Y ^ 2 + 25) * k ^ 2 - 2 * (3 * X + 10) * k + 12 = 0) ↔
      0 ≤ (3 * X + 10) ^ 2 - 12 * (X ^ 2 + Y ^ 2 + 25) := by
  have h := NyushiMath.exists_quadratic_eq_zero_iff_two_mul (a := X ^ 2 + Y ^ 2 + 25)
    (b' := -(3 * X + 10)) (c := 12) (by positivity)
  simp only [neg_sq, mul_neg, neg_mul, ← sub_eq_add_neg] at h
  rwa [mul_comm _ (12 : ℝ)] at h

/-- (3) 直線 QR が S（(2) の答えを代入：中心 P，半径 1 の球面）と共有点をもつのは，
(X - 10)² + 4Y² ≤ 100/3 のとき。 -/
theorem part3 (X Y : ℝ) :
    ((line[ℝ, Q, R X Y] : Set Space) ∩ Metric.sphere P 1).Nonempty ↔
      (X - 10) ^ 2 + 4 * Y ^ 2 ≤ 100 / 3 := by
  have h : ((line[ℝ, Q, R X Y] : Set Space) ∩ Metric.sphere P 1).Nonempty ↔
      ∃ k : ℝ, (X ^ 2 + Y ^ 2 + 25) * k ^ 2 - 2 * (3 * X + 10) * k + 12 = 0 := by
    constructor
    · rintro ⟨p, hp, hpS⟩
      obtain ⟨k, rfl⟩ := mem_line_QR_iff.1 hp
      exact ⟨k, (mem_S_iff X Y k).1 hpS⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, mem_line_QR_iff.2 ⟨k, rfl⟩, (mem_S_iff X Y k).2 hk⟩
  rw [h, exists_root_iff]
  constructor <;> intro h' <;> linarith

namespace Alt.Normal

/-- A，B，C は一直線上にない：AB→ = (-1, √2, -1)，AC→ = (0, 2√2, -4) の外積の y 成分は -4。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_three, B_sub_A, C_sub_A]
  intro h
  have := congrFun h 1
  simp [cross_apply] at this

/-- α の方程式：AB→，AC→ に垂直な法線ベクトル n = (1, √2, 1) をとると，α は
x + √2 y + z - 8 = 0（A，B，C はこの平面上にある）。 -/
theorem coe_α : (α : Set Space) = {X | 1 * X 0 + √2 * X 1 + 1 * X 2 + (-8) = 0} := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine NyushiMath.affineSpan_eq_setOf_fin_three (Or.inl one_ne_zero) affineIndependent_ABC
    ?_ ?_ ?_
  · norm_num [A]
  · norm_num [B]
  · simp [C]
    linear_combination 2 * h2

/-- 中心 P と α の距離：|3 + √2·0 + 3 - 8|/√(1² + (√2)² + 1²) = 2/2 = 1 で，これが半径 r。 -/
theorem radius_eq {S : Sphere Space} {D : Space} (hS : IsS S D) : S.radius = 1 := by
  obtain ⟨hc, h⟩ := hS
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : ((α : Set Space) ∩ S).encard = 1 := by rw [h, Set.encard_singleton]
  rw [NyushiMath.encard_inter_plane_eq_one_iff S (Or.inl one_ne_zero) (-8) α coe_α, hc] at he
  rw [← he, show (1 : ℝ) ^ 2 + √2 ^ 2 + 1 ^ 2 = 2 ^ 2 by rw [h2]; norm_num,
    Real.sqrt_sq (by norm_num)]
  simp [P]
  norm_num

/-- PD→ は AB→，AC→ に垂直なので，法線ベクトルの実数倍：PD→ = k (1, √2, 1)
（k は D の z 座標 - 3）。 -/
theorem D_sub_P {D : Space} (hB : inner ℝ (D - P) (B - A) = 0)
    (hC : inner ℝ (D - P) (C - A) = 0) :
    D 0 - 3 = D 2 - 3 ∧ D 1 = √2 * (D 2 - 3) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [B_sub_A] at hB
  rw [C_sub_A] at hC
  simp only [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, WithLp.ofLp_sub,
    Matrix.sub_cons, Matrix.vecHead, Fin.isValue, Matrix.vecTail, Nat.succ_eq_add_one,
    Nat.reduceAdd, Function.comp_apply, Fin.succ_zero_eq_one, sub_zero, Fin.succ_one_eq_two,
    Matrix.empty_sub_empty, Pi.star_apply, star_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
    neg_mul, one_mul, neg_sub, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add] at hB hC
  have e1 : D 1 = √2 * (D 2 - 3) := by linear_combination (√2 / 4) * hC - D 1 / 2 * h2
  refine ⟨?_, e1⟩
  linear_combination (-1) * hB + √2 * e1 + (D 2 - 3) * h2

/-- (2) 別解（法線ベクトル）：接点は D(7/2, √2/2, 7/2)，S の半径は r = 1。 -/
theorem part2 (S : Sphere Space) (D : Space) (hS : IsS S D) :
    D = !₂[7 / 2, √2 / 2, 7 / 2] ∧ S.radius = 1 := by
  obtain ⟨hα, hB, hC, -⟩ := isS_spec hS
  refine ⟨?_, radius_eq hS⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨e0, e1⟩ := D_sub_P hB hC
  rw [← SetLike.mem_coe, coe_α] at hα
  simp only [Set.mem_ofPred_eq] at hα
  -- D = P + k n が α 上にあることから 4k = 2，k = 1/2。
  have hk : D 2 - 3 = 1 / 2 := by
    linear_combination hα / 4 - e0 / 4 - √2 / 4 * e1 - (D 2 - 3) / 4 * h2
  ext i
  fin_cases i
  · simp
    linarith
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [e1, hk]
    ring
  · simp
    linarith

end Alt.Normal

namespace Alt.Distance

/-- P から直線 QR に下ろした垂線の足 H：k = (3X + 10)/(X² + Y² + 25) とおくと，
H = OQ→ + k QR→ = (kX, kY, 5 - 5k) は直線 QR 上にあり，PH→·QR→ = (3X + 10) - k(X² + Y² + 25) = 0。
よって中心 P と直線 QR の距離は PH。 -/
theorem infDist_P_line_QR (X Y : ℝ) :
    Metric.infDist P (line[ℝ, Q, R X Y] : Set Space) =
      dist P !₂[(3 * X + 10) / (X ^ 2 + Y ^ 2 + 25) * X, (3 * X + 10) / (X ^ 2 + Y ^ 2 + 25) * Y,
        5 - 5 * ((3 * X + 10) / (X ^ 2 + Y ^ 2 + 25))] := by
  -- |QR→|² = X² + Y² + 25 ≠ 0。
  have hN : X ^ 2 + Y ^ 2 + 25 ≠ 0 := by positivity
  refine NyushiMath.infDist_line_eq_dist (mem_line_QR_iff.2 ⟨_, rfl⟩) ?_
  simp only [P, Q, R]
  rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
  field_simp
  ring

/-- PH² = |QP→ - k QR→|² = 13 - 2k(3X + 10) + k²(X² + Y² + 25) = 13 - (3X + 10)²/(X² + Y² + 25)
（QP→ = (3, 0, -2)，QP→·QR→ = 3X + 10）。 -/
theorem dist_P_foot_sq (X Y : ℝ) :
    dist P (!₂[(3 * X + 10) / (X ^ 2 + Y ^ 2 + 25) * X, (3 * X + 10) / (X ^ 2 + Y ^ 2 + 25) * Y,
        5 - 5 * ((3 * X + 10) / (X ^ 2 + Y ^ 2 + 25))] : Space) ^ 2 =
      13 - (3 * X + 10) ^ 2 / (X ^ 2 + Y ^ 2 + 25) := by
  -- |QR→|² = X² + Y² + 25 ≠ 0。
  have hN : X ^ 2 + Y ^ 2 + 25 ≠ 0 := by positivity
  simp only [P]
  rw [NyushiMath.vec_dist_fin_three, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- (3) 別解（中心と直線の距離）：直線 QR が S（(2) の答えを代入：中心 P，半径 1 の球面）と
共有点をもつのは，(X - 10)² + 4Y² ≤ 100/3 のとき。 -/
theorem part3 (X Y : ℝ) :
    ((line[ℝ, Q, R X Y] : Set Space) ∩ Metric.sphere P 1).Nonempty ↔
      (X - 10) ^ 2 + 4 * Y ^ 2 ≤ 100 / 3 := by
  have hN : 0 < X ^ 2 + Y ^ 2 + 25 := by positivity
  -- 共有点をもつ ⟺ 中心 P と直線 QR の距離 PH が半径 1 以下 ⟺ PH² ≤ 1。
  rw [NyushiMath.nonempty_affineSpan_pair_inter_sphere_iff (Q_ne_R X Y), infDist_P_line_QR,
    ← sq_le_one_iff₀ dist_nonneg, dist_P_foot_sq]
  -- 13 - (3X + 10)²/(X² + Y² + 25) ≤ 1 ⟺ 12(X² + Y² + 25) ≤ (3X + 10)²。
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', show (13 : ℝ) - 1 = 12 by norm_num,
    le_div_iff₀ hN]
  constructor <;> intro h <;> linarith

end Alt.Distance

end NyushiMath.YNU.Y2026.Science.Problem03
