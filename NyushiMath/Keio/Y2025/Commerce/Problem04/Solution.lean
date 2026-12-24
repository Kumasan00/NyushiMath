module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle

/-!
# 慶應義塾大学 2025年度入試 商学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem04/README.md)

点列 A₁，A₂，A₃，… と B₁，B₂，B₃，… を `A B : ℕ → Plane` で表し，添字が 1 以上の項だけを使う
（`A 0`，`B 0` には条件を課さない）。点 P の x 座標は `P 0`，y 座標は `P 1` である。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem04

open EuclideanGeometry MeasureTheory Real

/-- xy 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 三角形 Tₙ：3点 Aₙ，Bₙ，Aₙ₊₁ を頂点とする三角形。 -/
def T (A B : ℕ → Plane) (n : ℕ) : Set Plane := convexHull ℝ {A n, B n, A (n + 1)}

/-- 三角形 Tₙ の面積。 -/
noncomputable def area (A B : ℕ → Plane) (n : ℕ) : ℝ := (volume (T A B n)).toReal

/-- 規則 1：T₁ の頂点は A₁(0, 0)，B₁(1/2, 1)，A₂(1, 0)。 -/
def Rule1 (A B : ℕ → Plane) : Prop :=
  A 1 = !₂[0, 0] ∧ B 1 = !₂[1 / 2, 1] ∧ A 2 = !₂[1, 0]

/-- 規則 2 の，2 以上の自然数 n についての5つの条件 (a)〜(e)。 -/
structure Rule2 (A B : ℕ → Plane) (n : ℕ) : Prop where
  /-- (a) 点 Aₙ と点 Aₙ₊₁ は x 軸上に，点 Bₙ は第1象限に存在する。 -/
  a : A n 1 = 0 ∧ A (n + 1) 1 = 0 ∧ 0 < B n 0 ∧ 0 < B n 1
  /-- (b) 点 Aₙ₊₁ の x 座標は点 Aₙ の x 座標より大きい。 -/
  b : A n 0 < A (n + 1) 0
  /-- (c) AₙBₙ の長さと BₙAₙ₊₁ の長さは等しい。 -/
  c : dist (A n) (B n) = dist (B n) (A (n + 1))
  /-- (d) AₙAₙ₊₁ の長さは Aₙ₋₁Aₙ の長さの 1/2 倍である。 -/
  d : dist (A n) (A (n + 1)) = 1 / 2 * dist (A (n - 1)) (A n)
  /-- (e) Tₙ の面積は Tₙ₋₁ の面積の 1/8 倍である。 -/
  e : area A B n = 1 / 8 * area A B (n - 1)

/-- 問題の設定：点列 A₁，A₂，… と B₁，B₂，… は規則 1，規則 2 で並べられている。 -/
def Setting (A B : ℕ → Plane) : Prop :=
  Rule1 A B ∧ ∀ n ≥ 2, Rule2 A B n

/-- x 軸上の2点 P，Q（P が Q より左）の距離は x 座標の差。 -/
theorem dist_of_xAxis {P Q : Plane} (hP : P 1 = 0) (hQ : Q 1 = 0) (h : P 0 < Q 0) :
    dist P Q = Q 0 - P 0 := by
  rw [← abs_of_pos (sub_pos.2 h), ← abs_of_nonneg (dist_nonneg (x := P)), ← sq_eq_sq_iff_abs_eq_abs,
    NyushiMath.dist_sq_eq_fin_two, hP, hQ]
  ring

/-- Aₙ，Aₙ₊₁ が x 軸上にあり，Bₙ が x 軸より上にあれば，Tₙ の面積は
½ · AₙAₙ₊₁ · (Bₙ の y 座標)。 -/
theorem area_eq {A B : ℕ → Plane} {n : ℕ} (h₁ : A n 1 = 0) (h₂ : A (n + 1) 1 = 0)
    (hA : A n 0 < A (n + 1) 0) (hB : 0 < B n 1) :
    area A B n = (A (n + 1) 0 - A n 0) * B n 1 / 2 := by
  have h := mul_pos (sub_pos.2 hA) hB
  rw [area, T, NyushiMath.area_triangle_fin_two, h₁, h₂, sub_zero, sub_zero, mul_zero, zero_sub,
    abs_neg, abs_of_pos h]

/-- 規則 1，規則 2 を満たす点列は存在する。 -/
theorem exists_setting : ∃ A B, Setting A B := by
  -- Aₙ = (2 - 4(1/2)ⁿ, 0)，Bₙ = (2 - 3(1/2)ⁿ, 4(1/4)ⁿ) が条件を満たす。
  let A : ℕ → Plane := fun n ↦ !₂[2 - 4 * (1 / 2) ^ n, 0]
  let B : ℕ → Plane := fun n ↦ !₂[2 - 3 * (1 / 2) ^ n, 4 * (1 / 4) ^ n]
  have hA0 (n : ℕ) : A n 0 = 2 - 4 * (1 / 2) ^ n := rfl
  have hA1 (n : ℕ) : A n 1 = 0 := rfl
  have hB0 (n : ℕ) : B n 0 = 2 - 3 * (1 / 2) ^ n := rfl
  have hB1 (n : ℕ) : B n 1 = 4 * (1 / 4) ^ n := rfl
  have hlt (n : ℕ) : A n 0 < A (n + 1) 0 := by
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    rw [hA0, hA0, pow_succ]
    linarith
  have hpos (n : ℕ) : 0 < B n 1 := by
    rw [hB1]
    positivity
  refine ⟨A, B, ⟨?_, ?_, ?_⟩, fun n hn ↦ ?_⟩
  · rw [NyushiMath.eq_vec_iff_fin_two, hA0, hA1]
    norm_num
  · rw [NyushiMath.eq_vec_iff_fin_two, hB0, hB1]
    norm_num
  · rw [NyushiMath.eq_vec_iff_fin_two, hA0, hA1]
    norm_num
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨⟨hA1 _, hA1 _, ?_, hpos _⟩, hlt _, ?_, ?_, ?_⟩
  · have : ((1 : ℝ) / 2) ^ (m + 1) ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [hB0]
    linarith
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, NyushiMath.dist_sq_eq_fin_two,
      NyushiMath.dist_sq_eq_fin_two]
    simp only [hA0, hA1, hB0, hB1]
    ring
  · rw [add_tsub_cancel_right, dist_of_xAxis (hA1 _) (hA1 _) (hlt _),
      dist_of_xAxis (hA1 _) (hA1 _) (hlt _)]
    simp only [hA0]
    ring
  · rw [add_tsub_cancel_right, area_eq (hA1 _) (hA1 _) (hlt _) (hpos _),
      area_eq (hA1 _) (hA1 _) (hlt _) (hpos _)]
    simp only [hA0, hB1]
    ring

/-- 規則 1 と条件 (a) より，n ≧ 1 のとき Aₙ は x 軸上にある（n = k + 1 とおく）。 -/
theorem A_snd {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) : A (k + 1) 1 = 0 := by
  rcases k with - | k
  · simp [h.1.1]
  · exact (h.2 (k + 2) (by omega)).a.1

/-- 規則 1 と条件 (b) より，n ≧ 1 のとき Aₙ₊₁ は Aₙ の右にある。 -/
theorem A_lt {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) : A (k + 1) 0 < A (k + 2) 0 := by
  rcases k with - | k
  · simp [h.1.1, h.1.2.2]
  · exact (h.2 (k + 2) (by omega)).b

/-- 規則 1 と条件 (a) より，n ≧ 1 のとき Bₙ は x 軸より上にある。 -/
theorem B_snd_pos {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) : 0 < B (k + 1) 1 := by
  rcases k with - | k
  · simp [h.1.2.1]
  · exact (h.2 (k + 2) (by omega)).a.2.2.2

/-- 条件 (d) より，n ≧ 1 のとき Aₙ₊₁Aₙ₊₂ = ½ AₙAₙ₊₁。 -/
theorem length_succ {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    A (k + 3) 0 - A (k + 2) 0 = 1 / 2 * (A (k + 2) 0 - A (k + 1) 0) := by
  rw [← dist_of_xAxis (A_snd h (k + 1)) (A_snd h (k + 2)) (A_lt h (k + 1)),
    ← dist_of_xAxis (A_snd h k) (A_snd h (k + 1)) (A_lt h k)]
  exact (h.2 (k + 2) (by omega)).d

/-- A₁A₂ = 1 より AₙAₙ₊₁ = (1/2)ⁿ⁻¹。 -/
theorem length_eq {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    A (k + 2) 0 - A (k + 1) 0 = (1 / 2) ^ k := by
  induction k with
  | zero => simp [h.1.1, h.1.2.2]
  | succ k ih => rw [length_succ h, ih, pow_succ']

/-- Aₙ の x 座標は A₁A₂ + A₂A₃ + ⋯ + Aₙ₋₁Aₙ = 2 - 2(1/2)ⁿ⁻¹。 -/
theorem A_fst {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    A (k + 1) 0 = 2 - 2 * (1 / 2) ^ k := by
  have h1 : A 1 0 = 0 := by simp [h.1.1]
  have hsum := Finset.sum_range_sub (fun i ↦ A (i + 1) 0) k
  simp only [add_assoc, one_add_one_eq_two, length_eq h, zero_add, h1, sub_zero] at hsum
  rw [← hsum, geom_sum_eq (by norm_num)]
  ring

/-- 条件 (e) と T₁ の面積 1/2 より，Tₙ の面積は ½(1/8)ⁿ⁻¹。 -/
theorem area_T {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    area A B (k + 1) = 1 / 2 * (1 / 8) ^ k := by
  induction k with
  | zero =>
    rw [area_eq (A_snd h 0) (A_snd h 1) (A_lt h 0) (B_snd_pos h 0), length_eq h 0]
    simp [h.1.2.1]
  | succ k ih =>
    have he : area A B (k + 2) = 1 / 8 * area A B (k + 1) := (h.2 (k + 2) (by omega)).e
    rw [he, ih]
    ring

/-- 底辺の長さと面積より，Bₙ の y 座標は (1/4)ⁿ⁻¹。 -/
theorem B_snd {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) : B (k + 1) 1 = (1 / 4) ^ k := by
  have hS := area_T h k
  rw [area_eq (A_snd h k) (A_snd h (k + 1)) (A_lt h k) (B_snd_pos h k), length_eq h,
    show (1 / 8 : ℝ) = 1 / 2 * (1 / 4) by norm_num, mul_pow] at hS
  have h2 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  apply mul_left_cancel₀ h2.ne'
  linarith

/-- 条件 (c) より Bₙ は AₙAₙ₊₁ の垂直二等分線上にあり，その x 座標は AₙAₙ₊₁ の中点の x 座標
2 - (3/2)(1/2)ⁿ⁻¹。 -/
theorem B_fst {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    B (k + 1) 0 = 2 - 3 / 2 * (1 / 2) ^ k := by
  rcases k with - | k
  · rw [h.1.2.1]
    norm_num
  have hc : dist (A (k + 2)) (B (k + 2)) ^ 2 = dist (B (k + 2)) (A (k + 3)) ^ 2 :=
    congrArg (· ^ 2) (h.2 (k + 2) (by omega)).c
  rw [NyushiMath.dist_sq_eq_fin_two, NyushiMath.dist_sq_eq_fin_two, A_snd h (k + 1),
    A_snd h (k + 2)] at hc
  have hmid : B (k + 2) 0 = (A (k + 2) 0 + A (k + 3) 0) / 2 := by
    apply mul_left_cancel₀ (sub_pos.2 (A_lt h (k + 1))).ne'
    linear_combination hc / 2
  rw [hmid, A_fst h (k + 1), A_fst h (k + 2)]
  ring

/-- A₂ を始点とするベクトルの成分は，A₂B₁→ = (-1/2, 1)，A₂B₂→ = (1/4, 1/4)，A₂A₃→ = (1/2, 0)。 -/
theorem vectors_eq {A B : ℕ → Plane} (h : Setting A B) :
    B 1 - A 2 = !₂[-1 / 2, 1] ∧ B 2 - A 2 = !₂[1 / 4, 1 / 4] ∧ A 3 - A 2 = !₂[1 / 2, 0] := by
  have hB2 : B 2 = !₂[5 / 4, 1 / 4] := by
    rw [NyushiMath.eq_vec_iff_fin_two, B_fst h 1, B_snd h 1]
    norm_num
  have hA3 : A 3 = !₂[3 / 2, 0] := by
    rw [NyushiMath.eq_vec_iff_fin_two, A_fst h 2, A_snd h 2]
    norm_num
  rw [h.1.2.1, h.1.2.2, hB2, hA3]
  simp only [NyushiMath.vec_sub_fin_two]
  norm_num

/-- なす角の余弦の成分表示：PX→ = (a, b)，PY→ = (c, d) のとき
cos∠XPY = (ac + bd) / (√(a² + b²) √(c² + d²))。 -/
theorem cos_angle_eq {X P Y : Plane} {a b c d : ℝ} (hX : X - P = !₂[a, b])
    (hY : Y - P = !₂[c, d]) :
    cos (∠ X P Y) = (a * c + b * d) / (√(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2)) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hX, hY, InnerProductGeometry.cos_angle,
    NyushiMath.vec_inner_fin_two, NyushiMath.norm_eq_fin_two, NyushiMath.norm_eq_fin_two]
  simp

/-- |A₂B₂→| = √2/4。 -/
theorem sqrt_A₂B₂ : √((1 / 4 : ℝ) ^ 2 + (1 / 4) ^ 2) = √2 / 4 := by
  rw [show (1 / 4 : ℝ) ^ 2 + (1 / 4) ^ 2 = 2 / 4 ^ 2 by norm_num, sqrt_div (by norm_num),
    sqrt_sq (by norm_num)]

/-- |A₂B₁→| = √5/2。 -/
theorem sqrt_A₂B₁ : √((-1 / 2 : ℝ) ^ 2 + 1 ^ 2) = √5 / 2 := by
  rw [show (-1 / 2 : ℝ) ^ 2 + 1 ^ 2 = 5 / 2 ^ 2 by norm_num, sqrt_div (by norm_num),
    sqrt_sq (by norm_num)]

/-- (i) (37)(38) cos∠B₂A₂A₃ = √2/2，(39)〜(42) cos∠B₁A₂B₂ = √10/10。 -/
theorem part1 {A B : ℕ → Plane} (h : Setting A B) :
    cos (∠ (B 2) (A 2) (A 3)) = √2 / 2 ∧ cos (∠ (B 1) (A 2) (B 2)) = √10 / 10 := by
  obtain ⟨h1, h2, h3⟩ := vectors_eq h
  have hs2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hs5 : √5 ^ 2 = (5 : ℝ) := sq_sqrt (by norm_num)
  have hs10 : √10 = √5 * √2 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have hp2 : 0 < √2 := by positivity
  have hp5 : 0 < √5 := by positivity
  constructor
  · rw [cos_angle_eq h2 h3, sqrt_A₂B₂,
      show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num),
      div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-1 / 8) * hs2
  · rw [cos_angle_eq h1 h2, sqrt_A₂B₂, sqrt_A₂B₁, hs10,
      div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-1 / 8 * √2 ^ 2) * hs5 - 5 / 8 * hs2

/-- (ii) (43)〜(46) 自然数 n に対し，点 Aₙ の座標は (2 - (1/2)ⁿ⁻², 0)（n = 1 のとき指数は -1）。 -/
theorem part2 {A B : ℕ → Plane} (h : Setting A B) {n : ℕ} (hn : 1 ≤ n) :
    A n = !₂[2 - (1 / 2) ^ ((n : ℤ) - 2), 0] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hz : (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2) = 2 * (1 / 2) ^ k := by
    rw [show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num),
      zpow_natCast, zpow_one]
    ring
  rw [NyushiMath.eq_vec_iff_fin_two, hz]
  exact ⟨A_fst h k, A_snd h k⟩

/-- (iii) (47)〜(53) 自然数 n に対し，点 Bₙ の座標は (2 - 3/2 · (1/2)ⁿ⁻¹, (1/4)ⁿ⁻¹)。 -/
theorem part3 {A B : ℕ → Plane} (h : Setting A B) {n : ℕ} (hn : 1 ≤ n) :
    B n = !₂[2 - 3 / 2 * (1 / 2) ^ ((n : ℤ) - 1), (1 / 4) ^ ((n : ℤ) - 1)] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [NyushiMath.eq_vec_iff_fin_two, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
    zpow_natCast, zpow_natCast]
  exact ⟨B_fst h k, B_snd h k⟩

/-- (iv) (54)〜(61) 点 B₁，B₂，B₃，… をすべて通る放物線 y = px² + qx + r はただ1つあり，
その方程式は y = 4/9 x² - 16/9 x + 16/9。 -/
theorem part4 {A B : ℕ → Plane} (h : Setting A B) (p q r : ℝ) :
    (p ≠ 0 ∧ ∀ n ≥ 1, B n 1 = p * B n 0 ^ 2 + q * B n 0 + r) ↔
      p = 4 / 9 ∧ q = -16 / 9 ∧ r = 16 / 9 := by
  constructor
  · -- B₁(1/2, 1)，B₂(5/4, 1/4)，B₃(13/8, 1/16) を通ることから p，q，r を求める。
    rintro ⟨-, hB⟩
    have h1 := hB 1 le_rfl
    have h2 := hB 2 (by norm_num)
    have h3 := hB 3 (by norm_num)
    rw [B_fst h 0, B_snd h 0] at h1
    rw [B_fst h 1, B_snd h 1] at h2
    rw [B_fst h 2, B_snd h 2] at h3
    norm_num at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · -- 逆に，すべての Bₙ がこの放物線上にある。
    rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [B_fst h, B_snd h, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    ring

namespace Alt.AngleAddition

/-- 直角三角形 A₂MB₂（M は A₂A₃ の中点，A₂M = MB₂ = 1/4）と A₂NB₁（N は A₁A₂ の中点，
A₂N = 1/2，NB₁ = 1）に使う形：∠XMP = π/2，PM = a，XM = b のとき，
cos∠MPX = a/√(a² + b²)，sin∠MPX = b/√(a² + b²)。 -/
theorem cos_sin_of_right {X M P : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hM : ∠ X M P = π / 2) (hPM : dist P M = a) (hXM : dist X M = b) :
    cos (∠ M P X) = a / √(a ^ 2 + b ^ 2) ∧ sin (∠ M P X) = b / √(a ^ 2 + b ^ 2) := by
  have hXP : dist X P = √(a ^ 2 + b ^ 2) := by
    rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) dist_nonneg,
      (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two X M P).2 hM, hPM, hXM]
    ring
  have hne : X ≠ M := dist_pos.1 (hXM ▸ hb)
  rw [cos_angle_of_angle_eq_pi_div_two hM, sin_angle_of_angle_eq_pi_div_two hM (Or.inl hne),
    hPM, hXM, hXP]
  exact ⟨rfl, rfl⟩

/-- 線分 A₂A₃ の中点を M(5/4, 0) とすると，△A₂MB₂ は A₂M = MB₂ = 1/4 の直角二等辺三角形だから，
β = ∠B₂A₂A₃ について cos β = sin β = √2/2。 -/
theorem cos_sin_beta {A B : ℕ → Plane} (h : Setting A B) :
    cos (∠ (B 2) (A 2) (A 3)) = √2 / 2 ∧ sin (∠ (B 2) (A 2) (A 3)) = √2 / 2 := by
  have hA2 : A 2 = !₂[1, 0] := h.1.2.2
  have hA3 : A 3 = !₂[3 / 2, 0] := by
    rw [NyushiMath.eq_vec_iff_fin_two, A_fst h 2, A_snd h 2]
    norm_num
  have hB2 : B 2 = !₂[5 / 4, 1 / 4] := by
    rw [NyushiMath.eq_vec_iff_fin_two, B_fst h 1, B_snd h 1]
    norm_num
  have hne : A 2 ≠ A 3 := by
    rw [hA2, hA3, Ne, NyushiMath.vec_eq_iff_fin_two]
    norm_num
  have hM : midpoint ℝ (A 2) (A 3) = !₂[5 / 4, 0] := by
    rw [midpoint_eq_smul_add, hA2, hA3, NyushiMath.vec_add_fin_two, NyushiMath.vec_smul_fin_two]
    norm_num
  have hr := angle_left_midpoint_eq_pi_div_two_of_dist_eq
    ((dist_comm _ _).trans (h.2 2 le_rfl).c)
  have hs : √((1 / 4 : ℝ) ^ 2 + (1 / 4) ^ 2) = √2 / 4 := sqrt_A₂B₂
  have hs2 : √2 * √2 = (2 : ℝ) := mul_self_sqrt (by norm_num)
  have hp2 : 0 < √2 := by positivity
  have hv : 1 / 4 / (√2 / 4) = √2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-1 / 4) * hs2
  have key := cos_sin_of_right (a := 1 / 4) (b := 1 / 4) (by norm_num) (by norm_num) hr
    (by rw [hM, hA2, NyushiMath.vec_dist_fin_two,
      show ((1 : ℝ) - 5 / 4) ^ 2 + (0 - 0) ^ 2 = (1 / 4) ^ 2 by
      norm_num, sqrt_sq (by norm_num)])
    (by rw [hM, hB2, NyushiMath.vec_dist_fin_two]; norm_num)
  rwa [hs, hv, (sbtw_midpoint_of_ne ℝ hne).angle_eq_left, angle_comm] at key

/-- 線分 A₁A₂ の中点を N(1/2, 0) とすると，直角三角形 A₂NB₁ は A₂N = 1/2，NB₁ = 1，A₂B₁ = √5/2
だから，α = ∠B₁A₂A₁ について cos α = 1/√5，sin α = 2/√5。 -/
theorem cos_sin_alpha {A B : ℕ → Plane} (h : Setting A B) :
    cos (∠ (A 1) (A 2) (B 1)) = 1 / √5 ∧ sin (∠ (A 1) (A 2) (B 1)) = 2 / √5 := by
  obtain ⟨hA1, hB1, hA2⟩ := h.1
  have hne : A 2 ≠ A 1 := by
    rw [hA2, hA1, Ne, NyushiMath.vec_eq_iff_fin_two]
    norm_num
  have hN : midpoint ℝ (A 2) (A 1) = !₂[1 / 2, 0] := by
    rw [midpoint_eq_smul_add, hA2, hA1, NyushiMath.vec_add_fin_two, NyushiMath.vec_smul_fin_two]
    norm_num
  have hd : dist (B 1) (A 2) = dist (B 1) (A 1) := by
    rw [hB1, hA2, hA1, NyushiMath.vec_dist_fin_two, NyushiMath.vec_dist_fin_two]
    norm_num
  have hr := angle_left_midpoint_eq_pi_div_two_of_dist_eq hd
  have hs : √((1 / 2 : ℝ) ^ 2 + 1 ^ 2) = √5 / 2 := by
    rw [← sqrt_A₂B₁]
    norm_num
  have hp5 : √5 ≠ 0 := by positivity
  have key := cos_sin_of_right (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) hr
    (by rw [hN, hA2, NyushiMath.vec_dist_fin_two,
      show ((1 : ℝ) - 1 / 2) ^ 2 + (0 - 0) ^ 2 = (1 / 2) ^ 2 by
      norm_num, sqrt_sq (by norm_num)])
    (by rw [hN, hB1, NyushiMath.vec_dist_fin_two]; norm_num)
  rw [hs, (sbtw_midpoint_of_ne ℝ hne).angle_eq_left] at key
  refine ⟨key.1.trans ?_, key.2.trans ?_⟩ <;> field_simp

/-- A₂ のまわりの角は，A₁，A₂，A₃ がこの順に一直線上にあり，半直線 A₂B₁ が ∠A₁A₂B₂ の内部を通る
ことから ∠B₁A₂B₂ = π - β - α（α = ∠A₁A₂B₁，β = ∠B₂A₂A₃）。 -/
theorem angle_eq {A B : ℕ → Plane} (h : Setting A B) :
    ∠ (B 1) (A 2) (B 2) = π - ∠ (B 2) (A 2) (A 3) - ∠ (A 1) (A 2) (B 1) := by
  obtain ⟨hv1, hv2, hv3⟩ := vectors_eq h
  have hv0 : A 1 - A 2 = !₂[-1, 0] := by
    rw [h.1.1, h.1.2.2, NyushiMath.vec_sub_fin_two]
    norm_num
  -- ∠A₁A₂A₃ = π（A₂A₁→ = -2 A₂A₃→）。
  have hpi : ∠ (A 1) (A 2) (A 3) = π := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle_eq_pi_iff, vsub_eq_sub, vsub_eq_sub,
      hv0, hv3]
    refine ⟨fun h0 ↦ ?_, -1 / 2, by norm_num, ?_⟩
    · have := congrArg (· 0) h0
      norm_num at this
    · rw [NyushiMath.vec_smul_fin_two]
      norm_num
  have h1 := angle_add_angle_eq_pi_of_angle_eq_pi (B 2) hpi
  -- 半直線 A₂B₁ は線分 A₁B₂ と点 X で交わり，A₂X→ = (2/11) A₂B₁→。
  have hX : AffineMap.lineMap (A 1) (B 2) (8 / 11 : ℝ) - A 2 = (2 / 11 : ℝ) • (B 1 - A 2) := by
    rw [AffineMap.lineMap_apply_module',
      show (8 / 11 : ℝ) • (B 2 - A 1) + A 1 - A 2 =
        (8 / 11 : ℝ) • (B 2 - A 2) + (3 / 11 : ℝ) • (A 1 - A 2) by module, hv0, hv1, hv2]
    simp only [NyushiMath.vec_smul_fin_two, NyushiMath.vec_add_fin_two]
    norm_num
  have hne : A 1 ≠ B 2 := by
    intro h0
    have h2 := A_snd h 0
    rw [h0] at h2
    exact (B_snd_pos h 1).ne' h2
  have hb : B 1 ≠ A 2 := by
    intro h0
    have h2 := A_snd h 1
    rw [← h0] at h2
    exact (B_snd_pos h 0).ne' h2
  have h2 : ∠ (A 1) (A 2) (B 1) + ∠ (B 1) (A 2) (B 2) = ∠ (A 1) (A 2) (B 2) := by
    refine angle_add_angle_eq_of_sbtw_of_sameRay (x := AffineMap.lineMap (A 1) (B 2) (8 / 11 : ℝ))
      (sbtw_lineMap_iff.2 ⟨hne, by norm_num, by norm_num⟩) ?_ hb
    rw [vsub_eq_sub, vsub_eq_sub, hX]
    exact SameRay.sameRay_pos_smul_left _ (by norm_num)
  rw [angle_comm (B 2) (A 2) (A 1)] at h1
  linarith

/-- (i) 別解（加法定理）：β = ∠B₂A₂A₃，α = ∠A₁A₂B₁ とおき，cos∠B₁A₂B₂ = cos(π - β - α) を加法定理で
求める。 -/
theorem part1 {A B : ℕ → Plane} (h : Setting A B) :
    cos (∠ (B 2) (A 2) (A 3)) = √2 / 2 ∧ cos (∠ (B 1) (A 2) (B 2)) = √10 / 10 := by
  obtain ⟨hcb, hsb⟩ := cos_sin_beta h
  obtain ⟨hca, hsa⟩ := cos_sin_alpha h
  refine ⟨hcb, ?_⟩
  have hs5 : √5 ^ 2 = (5 : ℝ) := sq_sqrt (by norm_num)
  have hp5 : 0 < √5 := by positivity
  rw [angle_eq h, cos_sub, cos_pi_sub, sin_pi_sub, hcb, hsb, hca, hsa,
    show √10 = √5 * √2 by rw [← sqrt_mul (by norm_num)]; norm_num]
  field_simp
  linear_combination (-2) * hs5

end Alt.AngleAddition

namespace Alt.Recurrence

/-- Aₙ₊₂ - ½Aₙ₊₁ = Aₙ₊₁ - ½Aₙ（x 座標）より，Aₙ の x 座標 xₙ は xₙ₊₁ = ½xₙ + 1 を満たす。 -/
theorem A_fst_succ {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    A (k + 2) 0 = 1 / 2 * A (k + 1) 0 + 1 := by
  induction k with
  | zero => simp [h.1.1, h.1.2.2]
  | succ k ih => linear_combination length_succ h k + ih

/-- 漸化式を xₙ₊₁ - 2 = ½(xₙ - 2) と変形して，xₙ - 2 = -2(1/2)ⁿ⁻¹。 -/
theorem A_fst_sub_two {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    A (k + 1) 0 - 2 = -2 * (1 / 2) ^ k := by
  induction k with
  | zero => simp [h.1.1]
  | succ k ih =>
    rw [A_fst_succ h, pow_succ]
    linear_combination 1 / 2 * ih

/-- (ii) 別解（漸化式）：Aₙ の x 座標の2項間漸化式 xₙ₊₁ = ½xₙ + 1 を解く。 -/
theorem part2 {A B : ℕ → Plane} (h : Setting A B) {n : ℕ} (hn : 1 ≤ n) :
    A n = !₂[2 - (1 / 2) ^ ((n : ℤ) - 2), 0] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hz : (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2) = 2 * (1 / 2) ^ k := by
    rw [show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num),
      zpow_natCast, zpow_one]
    ring
  rw [NyushiMath.eq_vec_iff_fin_two, hz]
  exact ⟨by linear_combination A_fst_sub_two h k, A_snd h k⟩

end Alt.Recurrence

namespace Alt.Elimination

/-- s = (1/2)ⁿ⁻¹ とおくと Bₙ(2 - (3/2)s, s²) である。 -/
theorem B_param {A B : ℕ → Plane} (h : Setting A B) (k : ℕ) :
    B (k + 1) 0 = 2 - 3 / 2 * (1 / 2) ^ k ∧ B (k + 1) 1 = ((1 / 2) ^ k) ^ 2 := by
  refine ⟨B_fst h k, ?_⟩
  rw [B_snd h, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]

/-- 2次以下の多項式 as² + bs + c が無限個の値 s = 1，1/2，(1/2)²，… で 0 になれば，
恒等的に 0 で a = b = c = 0。 -/
theorem coeff_eq_zero {a b c : ℝ} (h : ∀ k : ℕ, a * ((1 / 2) ^ k) ^ 2 + b * (1 / 2) ^ k + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hinj : Function.Injective fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
    pow_right_injective₀ (by norm_num) (by norm_num)
  have hP : Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective hinj).mono ?_)
    rintro _ ⟨k, rfl⟩
    simpa [Polynomial.IsRoot] using h k
  refine ⟨?_, ?_, ?_⟩
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun P ↦ P.coeff 2) hP
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun P ↦ P.coeff 1) hP
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using congrArg (fun P ↦ P.coeff 0) hP

/-- (iv) 別解（媒介変数の消去）：s = (1/2)ⁿ⁻¹ とおくと Bₙ は x = 2 - (3/2)s，y = s² と表され，s を消去
すると y = (4/9)(x - 2)²。ただ1つであることは，s についての恒等式の係数比較による。 -/
theorem part4 {A B : ℕ → Plane} (h : Setting A B) (p q r : ℝ) :
    (p ≠ 0 ∧ ∀ n ≥ 1, B n 1 = p * B n 0 ^ 2 + q * B n 0 + r) ↔
      p = 4 / 9 ∧ q = -16 / 9 ∧ r = 16 / 9 := by
  constructor
  · rintro ⟨-, hB⟩
    obtain ⟨h2, h1, h0⟩ := coeff_eq_zero (a := 9 / 4 * p - 1) (b := -6 * p - 3 / 2 * q)
      (c := 4 * p + 2 * q + r) fun k ↦ by
        have hk := hB (k + 1) (by omega)
        rw [(B_param h k).1, (B_param h k).2] at hk
        linear_combination -hk
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    -- s = (2/3)(2 - x) を y = s² に代入する。
    have hs : (1 / 2 : ℝ) ^ k = 2 / 3 * (2 - B (k + 1) 0) := by
      linear_combination 2 / 3 * (B_param h k).1
    rw [(B_param h k).2, hs]
    ring

end Alt.Elimination

end NyushiMath.Keio.Y2025.Commerce.Problem04
