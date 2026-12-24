module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle

/-!
# 慶應義塾大学 2025年度入試 経済学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem01

open MeasureTheory Real

/-! ### (1) -/

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 点 A(5, 0)。 -/
noncomputable def A : Plane := !₂[5, 0]

/-- 点 B(5 cos α, 5 sin α)。 -/
noncomputable def B (α : ℝ) : Plane := !₂[5 * cos α, 5 * sin α]

/-- 点 C(5 cos 3α, 5 sin 3α)。 -/
noncomputable def C (α : ℝ) : Plane := !₂[5 * cos (3 * α), 5 * sin (3 * α)]

/-- 三角形 PQR の面積。 -/
noncomputable def area (P Q R : Plane) : ℝ := (volume (convexHull ℝ {P, Q, R})).toReal

/-- A は B で角を 0 とした点：A = (5 cos 0, 5 sin 0)。 -/
theorem A_eq : A = B 0 := by simp [A, B]

/-- C は B で角を 3α とした点。 -/
theorem C_eq (α : ℝ) : C α = B (3 * α) := rfl

/-- 半径 5 の円周上の2点 P(5 cos s, 5 sin s)，Q(5 cos t, 5 sin t) について，
△OPQ = ½・5・5・|sin(t - s)|。 -/
theorem area_circle (s t : ℝ) : area O (B s) (B t) = 25 / 2 * |sin (t - s)| := by
  have h : 5 * cos s * (5 * sin t) - 5 * cos t * (5 * sin s) = 25 * sin (t - s) := by
    rw [sin_sub]
    ring
  rw [area, NyushiMath.area_triangle_fin_two]
  simp only [O, B, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
  ring

/-- 半径 5 の円周上の2点 P(5 cos s, 5 sin s)，Q(5 cos t, 5 sin t) について，
PQ² = 50 - 50 cos(t - s)。 -/
theorem dist_sq_circle (s t : ℝ) : dist (B s) (B t) ^ 2 = 50 - 50 * cos (t - s) := by
  rw [NyushiMath.dist_sq_eq_fin_two, cos_sub]
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination 25 * sin_sq_add_cos_sq s + 25 * sin_sq_add_cos_sq t

/-- (1) (a) △OAB の面積は (1)(2)/(3) = 15/2，辺 AB の長さは √((4)(5)) = √10。 -/
theorem part1_1 {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    area O A (B α) = 15 / 2 ∧ dist A (B α) = √10 := by
  rw [A_eq]
  constructor
  · rw [area_circle, sub_zero, hs, abs_of_pos (by norm_num)]
    norm_num
  · rw [← sqrt_sq (dist_nonneg (x := B 0) (y := B α)), dist_sq_circle, sub_zero, hc]
    norm_num

/-- (1) (b) △OBC の面積は (6)(7) = 12，辺 BC の長さは (8) = 6。 -/
theorem part1_2 {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    area O (B α) (C α) = 12 ∧ dist (B α) (C α) = 6 := by
  have h : 3 * α - α = 2 * α := by ring
  rw [C_eq]
  constructor
  · rw [area_circle, h, sin_two_mul, hs, hc, abs_of_pos (by norm_num)]
    norm_num
  · rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_circle, h, cos_two_mul, hc]
    norm_num

/-- (1) (c) 線分 AC の長さは ((9)(10)/(11))√((12)(13)) = (13/5)√10。 -/
theorem part1_3 {α : ℝ} (_hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    dist A (C α) = 13 / 5 * √10 := by
  rw [A_eq, C_eq, ← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_circle, sub_zero,
    cos_three_mul, hc, mul_pow, sq_sqrt (by norm_num)]
  norm_num

namespace Alt.Coordinate

/-- 3倍角の公式から cos 3α = -44/125，sin 3α = 117/125。 -/
theorem cos_sin_three_mul {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    cos (3 * α) = -44 / 125 ∧ sin (3 * α) = 117 / 125 := by
  rw [cos_three_mul, sin_three_mul, hs, hc]
  norm_num

/-- 点 B の座標は (4, 3)。 -/
theorem B_eq {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) : B α = !₂[4, 3] := by
  rw [B, hs, hc]
  norm_num

/-- 点 C の座標は (-44/25, 117/25)。 -/
theorem C_eq {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    C α = !₂[-44 / 25, 117 / 25] := by
  rw [C, (cos_sin_three_mul hs hc).1, (cos_sin_three_mul hs hc).2]
  norm_num

/-- (1) (b) 別解（座標の計算）：B(4, 3)，C(-44/25, 117/25) から △OBC の面積は 12，辺 BC の長さは 6。 -/
theorem part1_2 {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    area O (B α) (C α) = 12 ∧ dist (B α) (C α) = 6 := by
  rw [B_eq hs hc, C_eq hs hc]
  constructor
  · rw [area, NyushiMath.area_triangle_fin_two]
    simp only [O, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- (1) (c) 別解（座標の計算）：A(5, 0)，C(-44/25, 117/25) から線分 AC の長さは (13/5)√10。 -/
theorem part1_3 {α : ℝ} (hs : sin α = 3 / 5) (hc : cos α = 4 / 5) :
    dist A (C α) = 13 / 5 * √10 := by
  rw [C_eq hs hc, ← sq_eq_sq₀ dist_nonneg (by positivity), NyushiMath.dist_sq_eq_fin_two,
    mul_pow, sq_sqrt (by norm_num)]
  simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Alt.Coordinate

/-! ### (2) -/

/-- 不等式 (1)：|m + n - 6| + |m - n - 2| ≤ 6。 -/
def Ineq (m n : ℤ) : Prop := |m + n - 6| + |m - n - 2| ≤ 6

/-- (m + n - 6)(m - n - 2) ≥ 0 のとき，左辺は |2m - 8| に等しく，(1) は 1 ≤ m ≤ 7 と同値。 -/
theorem ineq_iff_of_nonneg {m n : ℤ} (h : 0 ≤ (m + n - 6) * (m - n - 2)) :
    Ineq m n ↔ 1 ≤ m ∧ m ≤ 7 := by
  have e : m + n - 6 + (m - n - 2) = 2 * m - 8 := by ring
  rw [Ineq, ← (abs_add_eq_add_abs_iff _ _).2 (mul_nonneg_iff.1 h), e, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- (m + n - 6)(m - n - 2) ≤ 0 のとき，左辺は |2n - 4| に等しく，(1) は -1 ≤ n ≤ 5 と同値。 -/
theorem ineq_iff_of_nonpos {m n : ℤ} (h : (m + n - 6) * (m - n - 2) ≤ 0) :
    Ineq m n ↔ -1 ≤ n ∧ n ≤ 5 := by
  have h' : 0 ≤ (m + n - 6) * -(m - n - 2) := by linarith
  have e : m + n - 6 + -(m - n - 2) = 2 * n - 4 := by ring
  rw [Ineq, ← abs_neg (m - n - 2), ← (abs_add_eq_add_abs_iff _ _).2 (mul_nonneg_iff.1 h'), e,
    abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- (m + n - 6)(m - n - 2) の符号によらず，(1) を満たすなら 1 ≤ m ≤ 7
（|2m - 8| ≤ |m + n - 6| + |m - n - 2|）。 -/
theorem Ineq.bounds {m n : ℤ} (h : Ineq m n) : 1 ≤ m ∧ m ≤ 7 := by
  have h' := abs_le.1 ((abs_add_le (m + n - 6) (m - n - 2)).trans h)
  constructor <;> linarith [h'.1, h'.2]

/-- 平方の差への変形：(m - n)(m + n - 6) = (m - 3)² - (n - 3)²。 -/
theorem mul_eq_sq_sub_sq (m n : ℤ) :
    (m - n) * (m + n - 6) = (m - 3) ^ 2 - (n - 3) ^ 2 := by
  ring

/-- (m, n) = (7, 3) は (1) を満たし，(m - n)(m + n - 6) = 16 となる。 -/
theorem exists_eq_sixteen : ∃ m n : ℤ, Ineq m n ∧ 16 = (m - n) * (m + n - 6) :=
  ⟨7, 3, by norm_num [Ineq], by norm_num⟩

/-- (2) (m + n - 6)(m - n - 2) ≥ 0 のとき，不等式 (1) を満たすための必要十分条件は
(14) = 1 ≤ m ≤ (15) = 7。(m + n - 6)(m - n - 2) ≤ 0 のとき，必要十分条件は (16)(17) = -1 ≤ n ≤ (18) = 5。
(m - n)(m + n - 6) = (m - (19))² - (n - (20))² で，(19) = 3，(20) = 3。m と n が (1) を満たすとき，
(m - n)(m + n - 6) の最大値は (21)(22) = 16。 -/
theorem part2 :
    (∀ m n : ℤ, 0 ≤ (m + n - 6) * (m - n - 2) → (Ineq m n ↔ 1 ≤ m ∧ m ≤ 7)) ∧
    (∀ m n : ℤ, (m + n - 6) * (m - n - 2) ≤ 0 → (Ineq m n ↔ -1 ≤ n ∧ n ≤ 5)) ∧
    (∀ m n : ℤ, (m - n) * (m + n - 6) = (m - 3) ^ 2 - (n - 3) ^ 2) ∧
    IsGreatest {k : ℤ | ∃ m n : ℤ, Ineq m n ∧ k = (m - n) * (m + n - 6)} 16 := by
  refine ⟨fun m n ↦ ineq_iff_of_nonneg, fun m n ↦ ineq_iff_of_nonpos, mul_eq_sq_sub_sq,
    exists_eq_sixteen, ?_⟩
  rintro k ⟨m, n, h, rfl⟩
  obtain ⟨h₁, h₂⟩ := h.bounds
  have hm : (m - 3) ^ 2 ≤ 4 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [mul_eq_sq_sub_sq]
  linarith [sq_nonneg (n - 3)]

namespace Alt.Substitution

/-- X = m + n - 6，Y = m - n - 2 とおくと，|X| + |Y| ≤ 6 のとき
(m - n)(m + n - 6) = (Y + 2)X ≤ (8 - |X|)|X| = 16 - (|X| - 4)² ≤ 16。 -/
theorem mul_le_sixteen {X Y : ℤ} (h : |X| + |Y| ≤ 6) : (Y + 2) * X ≤ 16 := by
  have hY : |Y + 2| ≤ 8 - |X| := by
    have := abs_add_le Y 2
    rw [abs_two] at this
    linarith
  calc (Y + 2) * X ≤ |Y + 2| * |X| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ (8 - |X|) * |X| := mul_le_mul_of_nonneg_right hY (abs_nonneg X)
    _ = 16 - (|X| - 4) ^ 2 := by ring
    _ ≤ 16 := by linarith [sq_nonneg (|X| - 4)]

/-- (2) 別解（置き換え）：最大値は，X = m + n - 6，Y = m - n - 2 とおいて
(m - n)(m + n - 6) = (Y + 2)X を |X| の2次関数で上から評価して求める。 -/
theorem part2 :
    (∀ m n : ℤ, 0 ≤ (m + n - 6) * (m - n - 2) → (Ineq m n ↔ 1 ≤ m ∧ m ≤ 7)) ∧
    (∀ m n : ℤ, (m + n - 6) * (m - n - 2) ≤ 0 → (Ineq m n ↔ -1 ≤ n ∧ n ≤ 5)) ∧
    (∀ m n : ℤ, (m - n) * (m + n - 6) = (m - 3) ^ 2 - (n - 3) ^ 2) ∧
    IsGreatest {k : ℤ | ∃ m n : ℤ, Ineq m n ∧ k = (m - n) * (m + n - 6)} 16 := by
  refine ⟨fun m n ↦ ineq_iff_of_nonneg, fun m n ↦ ineq_iff_of_nonpos, mul_eq_sq_sub_sq,
    exists_eq_sixteen, ?_⟩
  rintro k ⟨m, n, h, rfl⟩
  have := mul_le_sixteen h
  rwa [sub_add_cancel] at this

end Alt.Substitution

end NyushiMath.Keio.Y2025.Economics.Problem01
