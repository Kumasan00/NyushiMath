module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.RegularPolygon
import NyushiMath.Lib.Triangle

/-!
# 神戸大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem01

open EuclideanGeometry MeasureTheory Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- V₀V₁…V_{N-1} が正 N 角形：へこみのない N 角形（各辺を通る直線に関して，残りの頂点がすべて
同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod N で考え，
Vᵢ の両隣の頂点は Vᵢ₋₁，Vᵢ₊₁。 -/
def IsRegularPolygon {N : ℕ} [NeZero N] (V : Fin N → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
    (∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) ∧
    ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))

/-- 設定：X は点 O を中心とする半径 1 の円に内接する（すべての頂点が円周上にある）
正 3·2ⁿ 角形で，P₂ は X の頂点，P₁，P₃ は P₂ の両隣の頂点。 -/
def Setting (n : ℕ) (O P₁ P₂ P₃ : Plane) : Prop :=
  ∃ V : Fin (3 * 2 ^ n) → Plane, IsRegularPolygon V ∧ (∀ i, dist (V i) O = 1) ∧
    ∃ i, P₂ = V i ∧ P₁ = V (i - 1) ∧ P₃ = V (i + 1)

/-- 設定をみたす正 3·2ⁿ 角形と頂点 P₁，P₂，P₃ が存在する：
O を原点，Vₖ = (cos(2πk/(3·2ⁿ)), sin(2πk/(3·2ⁿ))) とする。 -/
theorem exists_setting (n : ℕ) (_hn : 0 < n) : ∃ O P₁ P₂ P₃ : Plane, Setting n O P₁ P₂ P₃ := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hN : 3 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  obtain ⟨V, -, hO, hconv, hside, hangle⟩ :=
    NyushiMath.exists_regularPolygon (E := Plane) (3 * 2 ^ n) hN 0 (EuclideanSpace.single 0 1)
      one_pos (by simp)
  exact ⟨0, V (0 - 1), V 0, V (0 + 1), V,
    ⟨hconv, fun i j ↦ by rw [hside, hside], hangle⟩, hO, 0, rfl, rfl, rfl⟩

/-- θₙ = 2π/(3·2ⁿ)。 -/
theorem angle_eq {n : ℕ} {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    ∠ P₁ O P₂ = 2 * π / (3 * 2 ^ n) := by
  obtain ⟨V, ⟨hconv, hside, -⟩, hO, i, rfl, rfl, -⟩ := h
  have hN : 3 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  rw [NyushiMath.angle_center_regularPolygon hN one_pos hO hconv hside i]
  push_cast
  ring

/-- 正 3·2ⁿ 角形の1辺の長さ：P₂P₁ = P₂P₃ = 2 sin(π/(3·2ⁿ))。 -/
theorem dist_eq {n : ℕ} {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    dist P₂ P₁ = 2 * sin (π / (3 * 2 ^ n)) ∧ dist P₂ P₃ = 2 * sin (π / (3 * 2 ^ n)) := by
  obtain ⟨V, ⟨hconv, hside, -⟩, hO, i, rfl, rfl, rfl⟩ := h
  have hN : 3 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  have hd : ∀ j, dist (V j) (V (j + 1)) = 2 * sin (π / (3 * 2 ^ n)) := fun j ↦ by
    rw [NyushiMath.dist_regularPolygon hN one_pos hO hconv hside j]
    push_cast
    ring
  refine ⟨?_, hd i⟩
  have := hd (i - 1)
  rwa [sub_add_cancel, dist_comm] at this

/-- 正 3·2ⁿ 角形の内角：∠P₁P₂P₃ = (3·2ⁿ - 2)π/(3·2ⁿ)。 -/
theorem angle_P₂_eq {n : ℕ} {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    ∠ P₁ P₂ P₃ = (3 * 2 ^ n - 2) * π / (3 * 2 ^ n) := by
  obtain ⟨V, ⟨hconv, hside, hangle⟩, -, i, rfl, rfl, rfl⟩ := h
  have hN : 3 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  rw [NyushiMath.angle_regularPolygon hN hconv hside hangle i]
  push_cast
  ring

/-- △P₁P₂P₃ の面積：3頂点の凸包の面積。 -/
noncomputable def area (P₁ P₂ P₃ : Plane) : ℝ := (volume (convexHull ℝ {P₁, P₂, P₃})).toReal

/-- (1) θₙ = ∠P₁OP₂ として，Sₙ = (1 - cos θₙ) sin θₙ。 -/
theorem part1 {n : ℕ} (_hn : 0 < n) {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    area P₁ P₂ P₃ = (1 - cos (∠ P₁ O P₂)) * sin (∠ P₁ O P₂) := by
  -- θₙ = 2x，Sₙ = ½ P₂P₁ · P₂P₃ sin∠P₁P₂P₃（x = π/(3·2ⁿ)）
  obtain ⟨h₁, h₃⟩ := dist_eq h
  rw [angle_eq h, area, Set.insert_comm, NyushiMath.area_triangle_sin, h₁, h₃, angle_P₂_eq h]
  have h2x : 2 * π / (3 * 2 ^ n) = 2 * (π / (3 * 2 ^ n)) := by ring
  have hpx : (3 * 2 ^ n - 2) * π / (3 * 2 ^ n) = π - 2 * (π / (3 * 2 ^ n)) := by
    field_simp
  -- sin∠P₁P₂P₃ = sin(π - 2x) = sin 2x，4 sin²x = 2(1 - cos 2x)
  rw [h2x, hpx, sin_pi_sub, cos_two_mul]
  linear_combination 2 * sin (2 * (π / (3 * 2 ^ n))) * sin_sq_add_cos_sq (π / (3 * 2 ^ n))

/-- Sₙ = (1 - cos θₙ) sin θₙ，θₙ = 2π/(3·2ⁿ)。 -/
theorem area_eq {n : ℕ} (hn : 0 < n) {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    area P₁ P₂ P₃ = (1 - cos (2 * π / (3 * 2 ^ n))) * sin (2 * π / (3 * 2 ^ n)) := by
  rw [part1 hn h, angle_eq h]

/-- 0 < θₙ₊₁。 -/
theorem t_pos (n : ℕ) : 0 < 2 * π / (3 * 2 ^ (n + 1)) := by positivity

/-- θₙ₊₁ < π/2。 -/
theorem t_lt (n : ℕ) : 2 * π / (3 * 2 ^ (n + 1)) < π / 2 := by
  have : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

/-- θₙ₊₁ = t（0 < t < π/2）とおくと θₙ = 2t で，
Sₙ₊₁/Sₙ = (1 - cos t) sin t/((1 - cos 2t) sin 2t) = 1/(4(cos t + 1) cos t)。 -/
theorem ratio_eq {t : ℝ} (h0 : 0 < t) (h1 : t < π / 2) :
    (1 - cos t) * sin t / ((1 - cos (2 * t)) * sin (2 * t)) = 1 / (4 * (cos t + 1) * cos t) := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hc1 : cos t < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  rw [cos_two_mul, sin_two_mul,
    div_eq_div_iff (mul_pos (by nlinarith) (by positivity)).ne' (by positivity)]
  ring

/-- n ≥ 1 のとき 0 < θₙ₊₁ ≤ θ₂ = π/6 なので，cos θₙ₊₁ ≥ √3/2。 -/
theorem cos_t_ge {n : ℕ} (hn : 0 < n) : √3 / 2 ≤ cos (2 * π / (3 * 2 ^ (n + 1))) := by
  have : (4 : ℝ) ≤ 2 ^ (n + 1) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← cos_pi_div_six]
  apply cos_le_cos_of_nonneg_of_le_pi (t_pos n).le (by linarith [pi_pos])
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_pos]

/-- (2) すべての正の整数 n に対して，Sₙ₊₁/Sₙ < 1/4：正 3·2ⁿ 角形での Sₙ と正 3·2ⁿ⁺¹ 角形での
Sₙ₊₁ を，それぞれ任意の配置でとる。 -/
theorem part2 {n : ℕ} (hn : 0 < n) {O P₁ P₂ P₃ O' Q₁ Q₂ Q₃ : Plane}
    (h : Setting n O P₁ P₂ P₃) (h' : Setting (n + 1) O' Q₁ Q₂ Q₃) :
    area Q₁ Q₂ Q₃ / area P₁ P₂ P₃ < 1 / 4 := by
  set t := 2 * π / (3 * 2 ^ (n + 1)) with ht
  have h2t : 2 * π / (3 * 2 ^ n) = 2 * t := by rw [ht, pow_succ]; field_simp
  rw [area_eq hn h, area_eq n.succ_pos h', h2t, ← ht, ratio_eq (t_pos n) (t_lt n)]
  have hc := cos_t_ge hn
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
  -- f(c) = (c + 1)c は √3/2 ≤ c で増加し，f(√3/2) = 3/4 + √3/2 > 1
  have hc2 := mul_le_mul hc hc (by positivity) (by linarith)
  rw [div_lt_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

namespace Alt.Vector

open Fin.CommRing in
/-- 0 ≤ a, b < N，a ≠ b のとき，`Fin N` で a ≠ b。 -/
theorem natCast_ne_natCast {N a b : ℕ} [NeZero N] (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    (a : Fin N) ≠ b := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- 座標平面の2点の距離の2乗を成分で書く。 -/
theorem dist_sq_eq_coord (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [NyushiMath.dist_sq_eq_fin_two]

open Fin.CommRing in
/-- 設定から読みとれること：P₁，P₂，P₃ は O からの距離が 1，P₁P₂ = P₂P₃（正多角形の辺），
P₁ ≠ P₃（P₃ は辺 P₁P₂ を通る直線上にない）。 -/
theorem setting_facts {n : ℕ} {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    dist P₁ O = 1 ∧ dist P₂ O = 1 ∧ dist P₃ O = 1 ∧ dist P₁ P₂ = dist P₂ P₃ ∧ P₁ ≠ P₃ := by
  obtain ⟨V, ⟨hconv, hside, -⟩, hO, i, rfl, rfl, rfl⟩ := h
  refine ⟨hO _, hO _, hO _, by simpa using hside (i - 1) i, fun h ↦ ?_⟩
  have hN : 3 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  have h2 : (2 : Fin (3 * 2 ^ n)) ≠ 0 := by
    simpa using natCast_ne_natCast (N := 3 * 2 ^ n) (a := 2) (b := 0) (by omega) (by omega)
      (by omega)
  have h1 : (1 : Fin (3 * 2 ^ n)) ≠ 0 := by simp
  -- 辺 P₁P₂ を通る直線に関して，P₃ はこの直線上にない
  have hs := hconv (i - 1) (i + 1) (i + 1)
    (fun h' ↦ h2 (by linear_combination h'))
    (fun h' ↦ h1 (by linear_combination h'))
    (fun h' ↦ h2 (by linear_combination h'))
    (fun h' ↦ h1 (by linear_combination h'))
  exact hs.left_notMem (h ▸ left_mem_affineSpan_pair ℝ _ _)

open RealInnerProductSpace in
/-- 線分 P₁P₃ の中点 Q は直線 OP₂ 上にあり，OQ = cos θ：OP₁ = OP₂ = OP₃ = 1，P₁P₂ = P₂P₃，
P₁ ≠ P₃ のとき，(P₁ - O) + (P₃ - O) = 2k(P₂ - O)（k = (P₁ - O)·(P₂ - O) = cos θ）。 -/
theorem add_eq_smul {O P₁ P₂ P₃ : Plane} (h₁ : dist P₁ O = 1) (h₂ : dist P₂ O = 1)
    (h₃ : dist P₃ O = 1) (h₁₂ : dist P₁ P₂ = dist P₂ P₃) (h₁₃ : P₁ ≠ P₃) :
    (P₁ - O) + (P₃ - O) = (2 * ⟪P₁ - O, P₂ - O⟫) • (P₂ - O) := by
  have e₁ := dist_sq_eq_coord P₁ O
  have e₂ := dist_sq_eq_coord P₂ O
  have e₃ := dist_sq_eq_coord P₃ O
  have e₁₂ := dist_sq_eq_coord P₁ P₂
  have e₂₃ := dist_sq_eq_coord P₂ P₃
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃] at e₃
  rw [h₁₂, e₂₃] at e₁₂
  rw [NyushiMath.inner_eq_fin_two]
  -- d = P₁ - P₃ は OP₂ にも (P₁ - O) + (P₃ - O) にも垂直なので，後者は OP₂ に平行
  have hdet : ((P₁ 0 - O 0) + (P₃ 0 - O 0)) * (P₂ 1 - O 1) -
      ((P₁ 1 - O 1) + (P₃ 1 - O 1)) * (P₂ 0 - O 0) = 0 := by
    have hne : P₁ 0 - P₃ 0 ≠ 0 ∨ P₁ 1 - P₃ 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h₁₃ (by ext i; fin_cases i <;> simp <;> linarith [hc.1, hc.2])
    rcases hne with hne | hne
    · refine (mul_right_inj' hne).1 ?_
      linear_combination (P₂ 1 - O 1) * (-e₁ + e₃) -
        ((P₁ 1 - O 1) + (P₃ 1 - O 1)) * (-e₁ + e₃ + e₁₂) / 2
    · refine (mul_right_inj' hne).1 ?_
      linear_combination ((P₁ 0 - O 0) + (P₃ 0 - O 0)) * (-e₁ + e₃ + e₁₂) / 2 -
        (P₂ 0 - O 0) * (-e₁ + e₃)
  ext i
  fin_cases i
  · simp
    linear_combination ((P₁ 0 - O 0) + (P₃ 0 - O 0)) * e₂ + (P₂ 1 - O 1) * hdet -
      (P₂ 0 - O 0) * (-e₁ + e₃ + e₁₂) / 2
  · simp
    linear_combination ((P₁ 1 - O 1) + (P₃ 1 - O 1)) * e₂ - (P₂ 0 - O 0) * hdet -
      (P₂ 1 - O 1) * (-e₁ + e₃ + e₁₂) / 2

open RealInnerProductSpace in
/-- (1) 別解（座標とベクトル）：θₙ = ∠P₁OP₂ として，Sₙ = (1 - cos θₙ) sin θₙ。 -/
theorem part1 {n : ℕ} (_hn : 0 < n) {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    area P₁ P₂ P₃ = (1 - cos (∠ P₁ O P₂)) * sin (∠ P₁ O P₂) := by
  obtain ⟨h₁, h₂, h₃, h₁₂, h₁₃⟩ := setting_facts h
  have hadd := add_eq_smul h₁ h₂ h₃ h₁₂ h₁₃
  have hu : ⟪P₁ - O, P₁ - O⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, h₁]; norm_num
  have hv : ⟪P₂ - O, P₂ - O⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, h₂]; norm_num
  -- cos θ = k，sin θ = √(1 - k²)
  have hcos : cos (∠ P₁ O P₂) = ⟪P₁ - O, P₂ - O⟫ := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      ← dist_eq_norm, ← dist_eq_norm, h₁, h₂, mul_one, div_one]
  have hsin : sin (∠ P₁ O P₂) = √(1 - ⟪P₁ - O, P₂ - O⟫ ^ 2) := by
    rw [sin_eq_sqrt_one_sub_cos_sq (angle_nonneg _ _ _) (angle_le_pi _ _ _), hcos]
  -- P₃ - P₂ = (2k - 1)(P₂ - O) - (P₁ - O)
  have hw : P₃ - P₂ = (2 * ⟪P₁ - O, P₂ - O⟫ - 1) • (P₂ - O) - (P₁ - O) := by
    rw [show (2 * ⟪P₁ - O, P₂ - O⟫ - 1) • (P₂ - O) - (P₁ - O) =
      ((2 * ⟪P₁ - O, P₂ - O⟫) • (P₂ - O) - (P₁ - O)) - (P₂ - O) by module, ← hadd]
    abel
  have hu' : P₁ - P₂ = (P₁ - O) - (P₂ - O) := by abel
  rw [area, show ({P₁, P₂, P₃} : Set Plane) = {P₂, P₁, P₃} from Set.insert_comm _ _ _,
    NyushiMath.area_triangle_inner, hcos, hsin, hu', hw, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  generalize P₁ - O = u at *
  generalize P₂ - O = v at *
  generalize hk : ⟪u, v⟫ = k
  have hk1 : k ≤ 1 := by
    have := real_inner_self_nonneg (x := u - v)
    simp only [inner_sub_left, inner_sub_right, hu, hv, real_inner_comm u, hk] at this
    linarith
  have hrad : ⟪u - v, u - v⟫ * ⟪(2 * k - 1) • v - u, (2 * k - 1) • v - u⟫ -
      ⟪u - v, (2 * k - 1) • v - u⟫ ^ 2 = (2 * (1 - k)) ^ 2 * (1 - k ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hu, hv,
      real_inner_comm u, hk, RCLike.conj_to_real]
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  ring

end Alt.Vector

end NyushiMath.Kobe.Y2026.LateScience.Problem01
