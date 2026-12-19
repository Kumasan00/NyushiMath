module

public import Mathlib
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
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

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
/-- 座標平面の内積を成分で書く。 -/
theorem inner_eq_coord (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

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
  rw [inner_eq_coord]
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

/-- △P₁P₂P₃ の面積：3頂点の凸包の面積。 -/
noncomputable def area (P₁ P₂ P₃ : Plane) : ℝ := (volume (convexHull ℝ {P₁, P₂, P₃})).toReal

open RealInnerProductSpace in
/-- (1) θₙ = ∠P₁OP₂ として，Sₙ = (1 - cos θₙ) sin θₙ。 -/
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

/-- 直線 AB（A ≠ B）に関して2点 X，Y が同じ側にある（どちらも直線上にない）なら，
外積 (B - A) × (X - A) と (B - A) × (Y - A) は同符号（積が正）。 -/
theorem cross_mul_cross_pos {A B X Y : Plane} (hAB : A ≠ B) (h : line[ℝ, A, B].SSameSide X Y) :
    0 < ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) *
      ((B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0)) := by
  -- 直線上の点 p では外積は 0
  have hline : ∀ p ∈ line[ℝ, A, B],
      (B 0 - A 0) * (p 1 - A 1) - (B 1 - A 1) * (p 0 - A 0) = 0 := by
    intro p hp
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp
    simp [AffineMap.lineMap_apply]
    ring
  -- 外積が 0 の点は直線上にある
  have hoff : ∀ p, p ∉ line[ℝ, A, B] →
      (B 0 - A 0) * (p 1 - A 1) - (B 1 - A 1) * (p 0 - A 0) ≠ 0 := by
    intro p hp hc
    apply hp
    have hn : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      by_contra hc'
      apply hAB
      have h0 : B 0 - A 0 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      have h1 : B 1 - A 1 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      ext i
      fin_cases i <;> simp <;> linarith
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2
      ⟨((p 0 - A 0) * (B 0 - A 0) + (p 1 - A 1) * (B 1 - A 1)) /
        ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
      field_simp
      linear_combination (B 1 - A 1) * hc
    · simp [AffineMap.lineMap_apply]
      field_simp
      linear_combination -(B 0 - A 0) * hc
  have hX := hoff X h.left_notMem
  have hY := hoff Y h.right_notMem
  obtain ⟨p₁, hp₁, p₂, hp₂, hray⟩ := h.wSameSide
  have hl₁ := hline p₁ hp₁
  have hl₂ := hline p₂ hp₂
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
  · rw [vsub_eq_zero_iff_eq] at h0
    exact absurd (h0 ▸ hp₁) h.left_notMem
  · rw [vsub_eq_zero_iff_eq] at h0
    exact absurd (h0 ▸ hp₂) h.right_notMem
  · have e0 := congrArg (· 0) hr
    have e1 := congrArg (· 1) hr
    simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
    have heq : r₁ * ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) =
        r₂ * ((B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0)) := by
      linear_combination (B 0 - A 0) * e1 - (B 1 - A 1) * e0 + r₁ * hl₁ - r₂ * hl₂
    have : 0 < r₁ * (((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) *
        ((B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0))) := by
      rw [← mul_assoc, heq, mul_assoc, ← sq]
      exact mul_pos hr₂ (by positivity)
    exact pos_of_mul_pos_right this hr₁.le

/-- 辺 V₀V₁ と頂点 V_k の外積の式：γ = 2a，x = 2c（x = kγ）として
(cos γ - 1) sin x - sin γ (cos x - 1) = 4 sin a sin c sin(c - a)。 -/
theorem cross_eq (a c : ℝ) :
    (cos (2 * a) - 1) * sin (2 * c) - sin (2 * a) * (cos (2 * c) - 1) =
      4 * sin a * sin c * sin (c - a) := by
  rw [cos_two_mul, cos_two_mul, sin_two_mul, sin_two_mul, sin_sub]
  linear_combination (4 * sin c * cos c) * sin_sq_add_cos_sq a -
    (4 * sin a * cos a) * sin_sq_add_cos_sq c

/-- 星形の正多角形は凸でない：0 ≤ γ ≤ π，Nγ = 2πm（m は自然数）とし，
h(k) = (cos γ - 1) sin kγ - sin γ (cos kγ - 1)（|V₀| = 1，Vₖ = V₀ を角 kγ 回転した点のとき，
辺 V₀V₁ と頂点 Vₖ の外積）とする。
2 ≤ k < N のすべての k で h(2)h(k) > 0（頂点 V₂，…，V_{N-1} が辺 V₀V₁ に関して同じ側）なら m = 1。 -/
theorem eq_one_of_cross_pos {N m : ℕ} (hN : 3 ≤ N) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγπ : γ ≤ π)
    (hm : N * γ = 2 * π * m)
    (h : ∀ k : ℕ, 2 ≤ k → k < N →
      0 < ((cos γ - 1) * sin (2 * γ) - sin γ * (cos (2 * γ) - 1)) *
        ((cos γ - 1) * sin (k * γ) - sin γ * (cos (k * γ) - 1))) : m = 1 := by
  have hcr : ∀ x, (cos γ - 1) * sin x - sin γ * (cos x - 1) =
      4 * sin (γ / 2) * sin (x / 2) * sin (x / 2 - γ / 2) := fun x ↦ by
    have := cross_eq (γ / 2) (x / 2)
    rwa [show 2 * (γ / 2) = γ by ring, show 2 * (x / 2) = x by ring] at this
  have hs2 : 0 ≤ sin (γ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- h(2) = 4 sin²(γ/2) sin γ ≥ 0 なので h(2) > 0，よってすべての k で h(k) > 0
  have h2nn : 0 ≤ (cos γ - 1) * sin (2 * γ) - sin γ * (cos (2 * γ) - 1) := by
    rw [hcr, show 2 * γ / 2 = γ by ring, show γ - γ / 2 = γ / 2 by ring]
    have := sin_nonneg_of_nonneg_of_le_pi hγ0 hγπ
    positivity
  have h22 := h 2 le_rfl (by omega)
  push_cast at h22
  have h2pos : 0 < (cos γ - 1) * sin (2 * γ) - sin γ * (cos (2 * γ) - 1) :=
    lt_of_le_of_ne h2nn fun h0 ↦ by rw [← h0, zero_mul] at h22; exact lt_irrefl _ h22
  have hpos : ∀ k : ℕ, 2 ≤ k → k < N →
      0 < (cos γ - 1) * sin (k * γ) - sin γ * (cos (k * γ) - 1) :=
    fun k hk hkN ↦ pos_of_mul_pos_right (h k hk hkN) h2pos.le
  -- m ≠ 0：m = 0 なら γ = 0 で h(2) = 0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : γ = 0 := by
      have := hm
      push_cast at this
      rcases mul_eq_zero.1 (this.trans (mul_zero _)) with h' | h'
      · linarith
      · exact h'
    rw [this] at h2pos
    simp at h2pos
  have hγ : 0 < γ := by
    rcases hγ0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hm
      have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      nlinarith [pi_pos]
  -- 2m ≤ N（γ ≤ π より）
  have h2m : 2 * m ≤ N := by
    have : (2 * m : ℝ) ≤ N := by nlinarith [pi_pos]
    exact_mod_cast this
  by_contra hm1
  have hm2 : 2 ≤ m := by omega
  -- q = ⌊N/m⌋，k = q + 1 とすると qγ ≤ 2π < (q + 1)γ
  set q := N / m
  have hq1 : q * m ≤ N := Nat.div_mul_le_self N m
  have hq2 : N < q * m + m := Nat.lt_div_mul_add (by omega)
  have hq0 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hq3 : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hqr1 : (q : ℝ) * γ ≤ 2 * π := by
    have : (q : ℝ) * m ≤ N := by exact_mod_cast hq1
    nlinarith
  have hqr2 : 2 * π < ((q : ℝ) + 1) * γ := by
    have : (N : ℝ) < q * m + m := by exact_mod_cast hq2
    nlinarith
  have hk := hpos (q + 1) (by omega) (by omega)
  push_cast at hk
  rw [hcr, show ((q : ℝ) + 1) * γ / 2 - γ / 2 = q * γ / 2 by ring] at hk
  -- sin((q + 1)γ/2) < 0，sin(qγ/2) ≥ 0 なので h(q + 1) ≤ 0
  have hsa : sin (((q : ℝ) + 1) * γ / 2) < 0 := by
    have := sin_pos_of_pos_of_lt_pi (x := ((q : ℝ) + 1) * γ / 2 - π) (by linarith)
      (by nlinarith [pi_pos])
    rw [sin_sub_pi] at this
    linarith
  have hsb : 0 ≤ sin (q * γ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have := mul_nonneg (mul_nonneg hs2 (neg_nonneg.2 hsa.le)) hsb
  nlinarith

open ComplexConjugate Fin.CommRing in
/-- 円に内接する正 N 角形の頂点を複素数 z₀，…，z_{N-1}（|zᵢ| = 1，中心が原点）で表す。
辺の長さが等しく，各辺を通る直線に関して残りの頂点が同じ側にある（外積の積が正）なら，
z_{i+1} \overline{zᵢ} の実部（∠zᵢOz_{i+1} の余弦）は cos(2π/N)。 -/
theorem re_mul_conj_eq_cos {N : ℕ} [NeZero N] (hN : 3 ≤ N) (z : Fin N → ℂ)
    (hz : ∀ i, Complex.normSq (z i) = 1)
    (hs : ∀ i j, Complex.normSq (z (i + 1) - z i) = Complex.normSq (z (j + 1) - z j))
    (hc : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      0 < (conj (z (i + 1) - z i) * (z j - z i)).im * (conj (z (i + 1) - z i) * (z k - z i)).im)
    (i : Fin N) : (z (i + 1) * conj (z i)).re = cos (2 * π / N) := by
  have hne : ∀ a b : ℕ, a < N → b < N → a ≠ b → (a : Fin N) ≠ b :=
    fun a b ha hb hab ↦ natCast_ne_natCast ha hb hab
  have hN1 : (1 : Fin N) ≠ 0 := by
    simpa using hne 1 0 (by omega) (by omega) (by omega)
  have hN2 : (2 : Fin N) ≠ 0 := by
    simpa using hne 2 0 (by omega) (by omega) (by omega)
  have hzz : ∀ j, conj (z j) * z j = 1 := fun j ↦ by
    rw [← Complex.normSq_eq_conj_mul_self, hz]
    simp
  -- 隣り合う頂点は回転 w_j = z_{j+1} \overline{z_j} でうつりあう
  set w : Fin N → ℂ := fun j ↦ z (j + 1) * conj (z j)
  have hzw : ∀ j, z (j + 1) = w j * z j := fun j ↦ by
    simp only [w]
    rw [mul_assoc, hzz, mul_one]
  have hwn : ∀ j, Complex.normSq (w j) = 1 := fun j ↦ by
    simp [w, hz]
  have hwre : ∀ j, (w j).re = (w 0).re := fun j ↦ by
    have h1 := hs j 0
    rw [Complex.normSq_sub, Complex.normSq_sub, hz, hz, hz, hz] at h1
    simp only [w]
    linarith
  -- z_{j+2} ≠ z_j
  have hne2 : ∀ j, z (j + 1 + 1) ≠ z j := fun j h ↦ by
    have := hc (j + 1) j j (fun h' ↦ hN1 (by linear_combination -h'))
      (fun h' ↦ hN2 (by linear_combination -h')) (fun h' ↦ hN1 (by linear_combination -h'))
      (fun h' ↦ hN2 (by linear_combination -h'))
    rw [h, ← Complex.normSq_eq_conj_mul_self] at this
    simp at this
  -- w_{j+1} = w_j：そうでなければ w_{j+1} = \overline{w_j} で z_{j+2} = z_j となる
  have hsucc : ∀ j, w (j + 1) = w j := fun j ↦ by
    have hre : (w (j + 1)).re = (w j).re := by rw [hwre, hwre j]
    have him : (w (j + 1)).im ^ 2 = (w j).im ^ 2 := by
      have h1 := hwn (j + 1)
      have h2 := hwn j
      rw [Complex.normSq_apply] at h1 h2
      rw [hre] at h1
      linear_combination h1 - h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
    · exact Complex.ext hre h
    · exfalso
      apply hne2 j
      have hconj : w (j + 1) = conj (w j) := Complex.ext (by simp [hre]) (by simp [h])
      rw [hzw (j + 1), hzw j, hconj, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, hwn]
      simp
  have hconst : ∀ k : ℕ, w (k : Fin N) = w 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hsucc, ih]
  have hpow : ∀ k : ℕ, z (k : Fin N) = w 0 ^ k * z 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hzw, hconst, ih, pow_succ]; ring
  -- w₀ᴺ = 1
  have hz0 : z 0 ≠ 0 := fun h0 ↦ by simpa [h0] using hz 0
  have hwN : w 0 ^ N = 1 := by
    have := hpow N
    rw [Fin.natCast_self] at this
    exact mul_right_cancel₀ hz0 (this.symm.trans (one_mul _).symm)
  -- w₀ = e^{iβ}，Nβ = 2πn
  set β := Complex.arg (w 0)
  have hw0 : w 0 = Complex.exp (β * Complex.I) := by
    have h1 : ‖w 0‖ = 1 := by
      have := hwn 0
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (w 0)]
    have := Complex.norm_mul_exp_arg_mul_I (w 0)
    rw [h1] at this
    simpa using this.symm
  have hwk : ∀ k : ℕ, w 0 ^ k = Complex.exp ((k * β : ℝ) * Complex.I) := fun k ↦ by
    rw [hw0, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (N : ℝ) * β = 2 * π * n := by
    have := hwk N
    rw [hwN, eq_comm, Complex.exp_eq_one_iff] at this
    obtain ⟨n, hn⟩ := this
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  -- 辺 z₀z₁ と頂点 z_k の外積は h(β, k)
  have hcrossk : ∀ k : ℕ, (conj (z (0 + 1) - z 0) * (z k - z 0)).im =
      (cos β - 1) * sin (k * β) - sin β * (cos (k * β) - 1) := fun k ↦ by
    have h1 : z (0 + 1) = w 0 ^ 1 * z 0 := by rw [zero_add, ← Nat.cast_one, hpow]
    rw [h1, hpow, hwk, hwk, show conj (Complex.exp (((1 : ℕ) * β : ℝ) * Complex.I) * z 0 - z 0) *
        (Complex.exp ((k * β : ℝ) * Complex.I) * z 0 - z 0) =
      conj (Complex.exp (((1 : ℕ) * β : ℝ) * Complex.I) - 1) *
        (Complex.exp ((k * β : ℝ) * Complex.I) - 1) * (conj (z 0) * z 0) by
        simp only [map_sub, map_mul, map_one]; ring, hzz, mul_one]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    push_cast
    rw [one_mul]
    ring
  -- γ = |β| として，星形でないことから Nγ = 2π
  have hγm : (N : ℝ) * |β| = 2 * π * (n.natAbs : ℕ) := by
    have : (N : ℝ) * |β| = |N * β| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega))]
    rw [this, hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), Nat.cast_natAbs,
      Int.cast_abs]
  have hcross : ∀ k : ℕ, 2 ≤ k → k < N →
      0 < ((cos |β| - 1) * sin (2 * |β|) - sin |β| * (cos (2 * |β|) - 1)) *
        ((cos |β| - 1) * sin (k * |β|) - sin |β| * (cos (k * |β|) - 1)) := by
    intro k hk hkN
    have := hc 0 (2 : ℕ) k (by simpa using hne 2 0 (by omega) (by omega) (by omega))
      (by rw [zero_add]; simpa using hne 2 1 (by omega) (by omega) (by omega))
      (by simpa using hne k 0 hkN (by omega) (by omega))
      (by rw [zero_add]; simpa using hne k 1 hkN (by omega) (by omega))
    rw [hcrossk, hcrossk] at this
    push_cast at this
    rcases le_total 0 β with hβ0 | hβ0
    · rwa [abs_of_nonneg hβ0]
    · rw [abs_of_nonpos hβ0]
      simp only [mul_neg, cos_neg, sin_neg]
      linarith
  have h1 := eq_one_of_cross_pos hN (abs_nonneg β) (Complex.abs_arg_le_pi _) hγm hcross
  rw [h1] at hγm
  have hγ : |β| = 2 * π / N := by
    field_simp
    push_cast at hγm
    linarith
  change (w i).re = _
  rw [← hγ, hwre, hw0, Complex.exp_ofReal_mul_I_re, Real.cos_abs]

open ComplexConjugate Fin.CommRing in
/-- 正 N 角形の中心角：中心 O，半径 1 の円に内接する正 N 角形（N ≥ 3）で，隣り合う2頂点
Vᵢ₋₁，Vᵢ と O のなす角 ∠Vᵢ₋₁OVᵢ は 2π/N。 -/
theorem angle_eq_of_isRegularPolygon {N : ℕ} [NeZero N] (hN : 3 ≤ N) {V : Fin N → Plane}
    (hV : IsRegularPolygon V) {O : Plane} (hO : ∀ i, dist (V i) O = 1) (i : Fin N) :
    ∠ (V (i - 1)) O (V i) = 2 * π / N := by
  obtain ⟨hconv, hside, -⟩ := hV
  have hne : ∀ a b : ℕ, a < N → b < N → a ≠ b → (a : Fin N) ≠ b :=
    fun a b ha hb hab ↦ natCast_ne_natCast ha hb hab
  -- 頂点 Vⱼ を複素数 zⱼ = (Vⱼ - O の x 成分) + (y 成分) i で表す
  set z : Fin N → ℂ := fun j ↦ ⟨V j 0 - O 0, V j 1 - O 1⟩
  have hz : ∀ j, Complex.normSq (z j) = 1 := fun j ↦ by
    have := dist_sq_eq_coord (V j) O
    rw [hO] at this
    simp only [z, Complex.normSq_mk]
    linear_combination -this
  have hzs : ∀ a b, Complex.normSq (z (a + 1) - z a) = Complex.normSq (z (b + 1) - z b) :=
    fun a b ↦ by
      have h1 := dist_sq_eq_coord (V a) (V (a + 1))
      have h2 := dist_sq_eq_coord (V b) (V (b + 1))
      rw [hside a b] at h1
      simp only [z, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      linear_combination h2 - h1
  -- 辺の長さは 0 でない（0 なら V₁ = V₂ が辺 V₀V₁ を通る直線上にある）
  have hV01 : ∀ a, V a ≠ V (a + 1) := fun a h ↦ by
    have h2 : (2 : Fin N) ≠ 0 := by simpa using hne 2 0 (by omega) (by omega) (by omega)
    have h21 : (2 : Fin N) ≠ 0 + 1 := by
      rw [zero_add]; simpa using hne 2 1 (by omega) (by omega) (by omega)
    have hs := hconv 0 2 2 h2 h21 h2 h21
    have h12 : dist (V 1) (V 2) = 0 := by
      rw [show (2 : Fin N) = 1 + 1 by norm_num, hside 1 a, h, dist_self]
    rw [dist_eq_zero] at h12
    apply hs.left_notMem
    rw [← h12, zero_add]
    exact right_mem_affineSpan_pair ℝ _ _
  have hc : ∀ a b c, b ≠ a → b ≠ a + 1 → c ≠ a → c ≠ a + 1 →
      0 < (conj (z (a + 1) - z a) * (z b - z a)).im * (conj (z (a + 1) - z a) * (z c - z a)).im :=
    fun a b c h1 h2 h3 h4 ↦ by
      have := cross_mul_cross_pos (hV01 a) (hconv a b c h1 h2 h3 h4)
      simp only [z, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im]
      convert this using 2 <;> ring
  have hre := re_mul_conj_eq_cos hN z hz hzs hc (i - 1)
  rw [sub_add_cancel] at hre
  -- cos ∠Vᵢ₋₁OVᵢ = (Vᵢ₋₁ - O)·(Vᵢ - O) = cos(2π/N)
  have hcos : cos (∠ (V (i - 1)) O (V i)) = cos (2 * π / N) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      ← dist_eq_norm, ← dist_eq_norm, hO, hO, mul_one, div_one, inner_eq_coord, ← hre]
    simp only [z, Complex.mul_re, Complex.conj_re, Complex.conj_im, PiLp.sub_apply]
    ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  refine injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨by positivity, ?_⟩ hcos
  rw [div_le_iff₀ hN0]
  nlinarith [pi_pos]

/-- θₙ = 2π/(3·2ⁿ)。 -/
theorem angle_eq {n : ℕ} {O P₁ P₂ P₃ : Plane} (h : Setting n O P₁ P₂ P₃) :
    ∠ P₁ O P₂ = 2 * π / (3 * 2 ^ n) := by
  obtain ⟨V, hV, hO, i, rfl, rfl, -⟩ := h
  have hN : 3 ≤ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  rw [angle_eq_of_isRegularPolygon hN hV hO i]
  push_cast
  ring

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

end NyushiMath.Kobe.Y2026.LateScience.Problem01
