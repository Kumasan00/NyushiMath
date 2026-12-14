module

public import Mathlib
import NyushiMath.Lib.Triangle

/-!
# 東京大学 2025年度入試 理科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Science.Problem03

open EuclideanGeometry MeasureTheory Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- ABCD は ∠ABC = π/6, AB = a, BC = b の平行四辺形。 -/
def IsParallelogram (A B C D : Plane) (a b : ℝ) : Prop :=
  A - B = D - C ∧ ∠ A B C = π / 6 ∧ dist A B = a ∧ dist B C = b

/-- EFGH は長方形で，A, B, C, D はそれぞれ辺 EF, FG, GH, HE（両端を含む）上にある。 -/
def Inscribed (A B C D E F G H : Plane) : Prop :=
  E ≠ F ∧ F ≠ G ∧ F - E = G - H ∧ inner ℝ (F - E) (G - F) = 0 ∧
    A ∈ segment ℝ E F ∧ B ∈ segment ℝ F G ∧ C ∈ segment ℝ G H ∧ D ∈ segment ℝ H E

/-- 長方形 EFGH の面積（4頂点の凸包の面積）。 -/
noncomputable def area (E F G H : Plane) : ℝ := (volume (convexHull ℝ {E, F, G, H})).toReal

/-- ∠BCG = θ のときの面積 S(θ) = (b cos θ + a cos(π/6 - θ))(b sin θ + a sin(π/6 - θ))。 -/
noncomputable def S (a b θ : ℝ) : ℝ :=
  (b * cos θ + a * cos (π / 6 - θ)) * (b * sin θ + a * sin (π / 6 - θ))

/-- a, b > 0 ならば，∠ABC = π/6，AB = a，BC = b の平行四辺形 ABCD が存在する：
B(0, 0)，C(b, 0)，A(√3a/2, a/2)，D = A + C。 -/
theorem exists_isParallelogram {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A B C D : Plane, IsParallelogram A B C D a b := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA : ‖!₂[√3 * a / 2, a / 2]‖ = a := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos ha]
    simp [Fin.sum_univ_two]
    linear_combination (-a ^ 2 / 4) * h3
  have hC : ‖!₂[b, 0]‖ = b := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hb.le]
  refine ⟨!₂[√3 * a / 2, a / 2], 0, !₂[b, 0], !₂[√3 * a / 2, a / 2] + !₂[b, 0], ?_, ?_, ?_, ?_⟩
  · simp
  · rw [EuclideanGeometry.angle, InnerProductGeometry.angle]
    simp only [vsub_eq_sub, sub_zero, hA, hC]
    have : inner ℝ !₂[√3 * a / 2, a / 2] !₂[b, 0] / (a * b) = cos (π / 6) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct,
        cos_pi_div_six]
      field_simp
    rw [this, arccos_cos (by positivity) (by linarith [pi_pos])]
  · rw [dist_zero_right, hA]
  · rw [dist_comm, dist_zero_right, hC]

/-- 長方形 EFGH（F - E = G - H，EF ⊥ FG）の面積は EF · FG。 -/
theorem area_rect {E F G H : Plane} (hpar : F - E = G - H)
    (horth : inner ℝ (F - E) (G - F) = 0) : area E F G H = dist E F * dist F G :=
  NyushiMath.area_rectangle E F G H hpar horth

/-- (√3)² = 3。 -/
theorem sqrt_three_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ### 直交する2本のベクトルによる座標 -/

/-- 直交するベクトル p, q の1次結合どうしの内積。 -/
theorem inner_comb (p q : Plane) (hpq : inner ℝ p q = 0) (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (x₁ • p + y₁ • q) (x₂ • p + y₂ • q) = x₁ * x₂ * ‖p‖ ^ 2 + y₁ * y₂ * ‖q‖ ^ 2 := by
  have hqp : inner ℝ q p = 0 := by rw [real_inner_comm]; exact hpq
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hpq, hqp,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

/-- 直交するベクトル p, q の1次結合の長さの2乗。 -/
theorem norm_comb_sq (p q : Plane) (hpq : inner ℝ p q = 0) (x y : ℝ) :
    ‖x • p + y • q‖ ^ 2 = x ^ 2 * ‖p‖ ^ 2 + y ^ 2 * ‖q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_comb p q hpq]
  ring

/-! ### (1) 面積の式 -/

/-- 長方形に内接する平行四辺形の頂点を，辺の向き p = G - F, q = E - F の1次結合で表す。
A = F + s_A q, B = F + t_B p, C = G + t_C q とおくと，A - B = D - C から s_A = 1 - t_C。 -/
theorem inscribed_repr (A B C D E F G H : Plane) (hABDC : A - B = D - C)
    (hR : Inscribed A B C D E F G H) :
    ∃ sA tB tC : ℝ, 0 ≤ sA ∧ 0 ≤ tB ∧ tB ≤ 1 ∧ 0 ≤ tC ∧ sA = 1 - tC ∧
      inner ℝ (G - F) (E - F) = 0 ∧ 0 < ‖G - F‖ ∧ 0 < ‖E - F‖ ∧
      A - B = (-tB) • (G - F) + sA • (E - F) ∧ C - B = (1 - tB) • (G - F) + tC • (E - F) ∧
      B - C = (tB - 1) • (G - F) + (-tC) • (E - F) ∧
      G - C = (0 : ℝ) • (G - F) + (-tC) • (E - F) := by
  obtain ⟨hEF, hFG, hpar, horth, ⟨sA, tA, hsA, htA, hstA, hA⟩, ⟨sB, tB, hsB, htB, hstB, hB⟩,
    ⟨sC, tC, hsC, htC, hstC, hC⟩, ⟨sD, tD, hsD, htD, hstD, hD⟩⟩ := hR
  have hH : H = G + (E - F) := by linear_combination (norm := module) hpar
  have hpq : inner ℝ (G - F) (E - F) = 0 := by
    have h : inner ℝ (F - E) (G - F) = -inner ℝ (G - F) (E - F) := by
      rw [← neg_sub E F, inner_neg_left, real_inner_comm (E - F)]
    rw [h] at horth
    linarith
  have hAB : A - B = (-tB) • (G - F) + sA • (E - F) := by
    rw [← hA, ← hB, show tA = 1 - sA by linarith, show sB = 1 - tB by linarith]; module
  have hDC : D - C = (sD - 1) • (G - F) + (1 - tC) • (E - F) := by
    rw [← hD, ← hC, hH, show sC = 1 - tC by linarith, show tD = 1 - sD by linarith]; module
  -- A - B = D - C の q 成分を比べて sA = 1 - tC。
  have hsAtC : sA = 1 - tC := by
    have h := congrArg (fun x ↦ inner ℝ x ((0 : ℝ) • (G - F) + (1 : ℝ) • (E - F))) hABDC
    rw [hAB, hDC, inner_comb _ _ hpq, inner_comb _ _ hpq] at h
    have hQ : ‖E - F‖ ^ 2 ≠ 0 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hEF)
      positivity
    have h' : (sA - (1 - tC)) * ‖E - F‖ ^ 2 = 0 := by linarith
    linarith [(mul_eq_zero.1 h').resolve_right hQ]
  refine ⟨sA, tB, tC, hsA, htB, by linarith, htC, hsAtC, hpq,
    norm_pos_iff.2 (sub_ne_zero.2 hFG.symm), norm_pos_iff.2 (sub_ne_zero.2 hEF), hAB, ?_, ?_, ?_⟩
  · rw [← hC, ← hB, hH, show sC = 1 - tC by linarith, show sB = 1 - tB by linarith]; module
  · rw [← hC, ← hB, hH, show sC = 1 - tC by linarith, show sB = 1 - tB by linarith]; module
  · rw [← hC, hH, show sC = 1 - tC by linarith]; module

/-- 長方形の辺に沿った座標で，BG = X, CG = Y, BF = u, AF = v とおいたときに成り立つ関係式。 -/
theorem coords (a b : ℝ) (A B C D E F G H : Plane) (hP : IsParallelogram A B C D a b)
    (hR : Inscribed A B C D E F G H) :
    ∃ X Y u v : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ u ∧ 0 ≤ v ∧ X ^ 2 + Y ^ 2 = b ^ 2 ∧
      u ^ 2 + v ^ 2 = a ^ 2 ∧ v * Y - u * X = a * b * (√3 / 2) ∧
      dist E F * dist F G = (X + u) * (Y + v) ∧ ‖G - C‖ = Y ∧ inner ℝ (B - C) (G - C) = Y ^ 2 := by
  obtain ⟨hABDC, hang, hdAB, hdBC⟩ := hP
  obtain ⟨sA, tB, tC, hsA, htB, htB1, htC, hsAtC, hpq, hP0, hQ0, hAB, hCB, hBC, hGC⟩ :=
    inscribed_repr A B C D E F G H hABDC hR
  set P := ‖G - F‖
  set Q := ‖E - F‖
  have htB1' : 0 ≤ 1 - tB := by linarith
  refine ⟨(1 - tB) * P, tC * Q, tB * P, sA * Q, by positivity, by positivity, by positivity,
    by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- BC = b
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by linarith [norm_nonneg (B - C)]), hBC,
      norm_comb_sq _ _ hpq] at hdBC
    linear_combination hdBC
  · -- AB = a
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by linarith [norm_nonneg (A - B)]), hAB,
      norm_comb_sq _ _ hpq] at hdAB
    linear_combination hdAB
  · -- ∠ABC = π/6
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - B) (C - B)
    rw [show InnerProductGeometry.angle (A - B) (C - B) = π / 6 from hang, cos_pi_div_six,
      ← dist_eq_norm, hdAB, norm_sub_rev, ← dist_eq_norm, hdBC, hAB, hCB,
      inner_comb _ _ hpq] at h
    linear_combination -h
  · -- 面積 = PQ
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev F G, hsAtC]
    ring
  · rw [hGC, zero_smul, zero_add, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg htC]
  · rw [hBC, hGC, inner_comb _ _ hpq]
    ring

/-- ‖x‖ = b, ‖y‖ = Y > 0, ⟨x, y⟩ = Y², X² + Y² = b²（X ≥ 0）なら，x, y のなす角 θ について
b cos θ = Y, b sin θ = X。 -/
theorem cos_sin_angle (x y : Plane) (b X Y : ℝ) (hx : ‖x‖ = b) (hy : ‖y‖ = Y)
    (hxy : inner ℝ x y = Y ^ 2) (hX : 0 ≤ X) (hY : 0 < Y) (hXY : X ^ 2 + Y ^ 2 = b ^ 2) :
    b * cos (InnerProductGeometry.angle x y) = Y ∧
      b * sin (InnerProductGeometry.angle x y) = X := by
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  have hs := InnerProductGeometry.sin_angle_mul_norm_mul_norm x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hxy, hx, hy,
    show b ^ 2 * Y ^ 2 - Y ^ 2 * Y ^ 2 = (Y * X) ^ 2 by rw [← hXY]; ring,
    Real.sqrt_sq (by positivity)] at hs
  rw [hxy, hx, hy] at hc
  constructor
  · have : (b * cos (InnerProductGeometry.angle x y) - Y) * Y = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 this).resolve_right hY.ne']
  · have : (b * sin (InnerProductGeometry.angle x y) - X) * Y = 0 := by linear_combination hs
    linarith [(mul_eq_zero.1 this).resolve_right hY.ne']

/-- ラグランジュの恒等式 (vX + uY)² + (vY - uX)² = (u² + v²)(X² + Y²) より vX + uY = ab/2。 -/
theorem cross_eq (a b X Y u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hXY : X ^ 2 + Y ^ 2 = b ^ 2) (huv : u ^ 2 + v ^ 2 = a ^ 2)
    (hdot : v * Y - u * X = a * b * (√3 / 2)) : v * X + u * Y = a * b / 2 := by
  have h2 : (v * X + u * Y) ^ 2 = (a * b / 2) ^ 2 := by
    have : (v * X + u * Y) ^ 2 + (v * Y - u * X) ^ 2 = (u ^ 2 + v ^ 2) * (X ^ 2 + Y ^ 2) := by
      ring
    rw [hdot, huv, hXY] at this
    nlinarith [this, sqrt_three_sq]
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h2

/-- 座標の関係式から u = a sin(π/6 - θ), v = a cos(π/6 - θ) が従う。 -/
theorem uv_eq (a b θ X Y u v : ℝ) (hb : 0 < b) (hXY : X ^ 2 + Y ^ 2 = b ^ 2)
    (hdot : v * Y - u * X = a * b * (√3 / 2)) (ht : v * X + u * Y = a * b / 2)
    (hc : b * cos θ = Y) (hs : b * sin θ = X) :
    u = a * sin (π / 6 - θ) ∧ v = a * cos (π / 6 - θ) := by
  have hcos : cos θ = Y / b := by field_simp; linarith
  have hsin : sin θ = X / b := by field_simp; linarith
  rw [sin_sub, cos_sub, sin_pi_div_six, cos_pi_div_six, hcos, hsin]
  constructor
  · have : b ^ 2 * u = a * b / 2 * Y - a * b * (√3 / 2) * X := by
      rw [← hXY]; linear_combination Y * ht - X * hdot
    field_simp
    nlinarith [this]
  · have : b ^ 2 * v = a * b / 2 * X + a * b * (√3 / 2) * Y := by
      rw [← hXY]; linear_combination X * ht + Y * hdot
    field_simp
    nlinarith [this]

/-- 面積は S(θ) で表され，θ = ∠BCG は π/6 以下。 -/
theorem area_eq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (A B C D E F G H : Plane)
    (hP : IsParallelogram A B C D a b) (hR : Inscribed A B C D E F G H) :
    area E F G H = S a b (∠ B C G) ∧ ∠ B C G ≤ π / 6 := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨X, Y, u, v, hX, hY, hu, hv, hXY, huv, hdot, harea, hGC, hinner⟩ :=
    coords a b A B C D E F G H hP hR
  -- Y = CG > 0（Y = 0 だと vY - uX ≤ 0 となり矛盾）。
  have hY0 : 0 < Y := by
    rcases hY.lt_or_eq with h | h
    · exact h
    · rw [← h] at hdot
      have : 0 < √3 := by positivity
      nlinarith [mul_nonneg hu hX, mul_pos (mul_pos ha hb) this]
  have hBC : ‖B - C‖ = b := by rw [← dist_eq_norm, hP.2.2.2]
  obtain ⟨hc, hs⟩ := cos_sin_angle (B - C) (G - C) b X Y hBC hGC hinner hX hY0 hXY
  obtain ⟨hu', hv'⟩ := uv_eq a b _ X Y u v hb hXY hdot
    (cross_eq a b X Y u v ha hb hX hY hu hv hXY huv hdot) hc hs
  constructor
  · rw [area_rect hR.2.2.1 hR.2.2.2.1, harea, S,
      show ∠ B C G = InnerProductGeometry.angle (B - C) (G - C) from rfl, hc, hs, ← hu', ← hv']
    ring
  · -- u = a sin(π/6 - θ) ≥ 0 より θ ≤ π/6。
    by_contra! h
    have : sin (π / 6 - ∠ B C G) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [angle_le_pi B C G])
    have hu'' : u = a * sin (π / 6 - ∠ B C G) := hu'
    have : a * sin (π / 6 - ∠ B C G) < 0 := mul_neg_of_pos_of_neg ha this
    linarith

/-- 辺の長さ a = AB は正（A = B なら ∠ABC = π/2 となり ∠ABC = π/6 に反する）。 -/
theorem pos_of_isParallelogram {A B C D : Plane} {a b : ℝ} (hP : IsParallelogram A B C D a b) :
    0 < a := by
  obtain ⟨-, hang, hAB, -⟩ := hP
  rw [← hAB]
  refine dist_pos.2 fun h ↦ ?_
  rw [h, angle_self_left] at hang
  linarith [pi_pos]

/-- (1) ∠BCG = θ のとき S = (b cos θ + a cos(π/6 - θ))(b sin θ + a sin(π/6 - θ))。 -/
theorem part1 (a b : ℝ) (hab : a ≤ b) (A B C D E F G H : Plane)
    (hP : IsParallelogram A B C D a b) (hR : Inscribed A B C D E F G H) :
    area E F G H =
      (b * cos (∠ B C G) + a * cos (π / 6 - ∠ B C G)) *
        (b * sin (∠ B C G) + a * sin (π / 6 - ∠ B C G)) :=
  (area_eq a b (pos_of_isParallelogram hP) hab A B C D E F G H hP hR).1

/-! ### (2) 面積の最大値 -/

/-- S(θ) = ab/2 + ((2b² - a²) sin 2θ + √3 a² cos 2θ)/4。 -/
theorem S_eq (a b θ : ℝ) :
    S a b θ = a * b / 2 + ((2 * b ^ 2 - a ^ 2) * sin (2 * θ) + √3 * a ^ 2 * cos (2 * θ)) / 4 := by
  rw [S, cos_sub, sin_sub, cos_pi_div_six, sin_pi_div_six, sin_two_mul, cos_two_mul]
  linear_combination (a * b / 2 - a ^ 2 * √3 / 4) * sin_sq_add_cos_sq θ -
    (a ^ 2 * cos θ * sin θ / 4) * sqrt_three_sq

/-- 常に S(θ) ≤ ab/2 + √(a⁴ - a²b² + b⁴)/2（コーシー・シュワルツの不等式）。 -/
theorem S_le_sqrt (a b θ : ℝ) :
    S a b θ ≤ a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2 := by
  rw [S_eq]
  set K := 2 * b ^ 2 - a ^ 2
  set L := √3 * a ^ 2
  have hΔ : 4 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) = K ^ 2 + L ^ 2 := by
    simp only [K, L, mul_pow, sqrt_three_sq]; ring
  have hsq : (K * sin (2 * θ) + L * cos (2 * θ)) ^ 2 ≤ 4 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) := by
    rw [hΔ]
    nlinarith [sq_nonneg (K * cos (2 * θ) - L * sin (2 * θ)), sin_sq_add_cos_sq (2 * θ)]
  have h4 : √(4 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4)) = 2 * √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq))
  rw [h4] at this
  linarith

/-- b > √2 a かつ 0 ≤ θ ≤ π/6 なら S(θ) ≤ ab/2 + √3 b²/4。 -/
theorem S_le_of_lt (a b θ : ℝ) (ha : 0 < a) (hb : √2 * a < b) (h₀ : 0 ≤ θ) (h₁ : θ ≤ π / 6) :
    S a b θ ≤ a * b / 2 + √3 * b ^ 2 / 4 := by
  have h2 : 2 * a ^ 2 < b ^ 2 := by
    have := mul_self_lt_mul_self (by positivity) hb
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)] at this
    nlinarith
  rw [S_eq]
  -- 2θ = π/3 - δ（0 ≤ δ ≤ π/3）とおく。
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = π / 3 - 2 * θ := ⟨_, rfl⟩
  have hδ₀ : 0 ≤ δ := by rw [hδ]; linarith
  have hδ₁ : δ ≤ π := by rw [hδ]; linarith [pi_pos]
  rw [show 2 * θ = π / 3 - δ by rw [hδ]; ring, sin_sub (π / 3) δ, cos_sub (π / 3) δ,
    sin_pi_div_three, cos_pi_div_three]
  have hsin := sin_nonneg_of_nonneg_of_le_pi hδ₀ hδ₁
  have hcos := cos_le_one δ
  have h3 := sqrt_three_sq
  have key : (2 * b ^ 2 - a ^ 2) * (√3 / 2 * cos δ - 1 / 2 * sin δ) +
      √3 * a ^ 2 * (1 / 2 * cos δ + √3 / 2 * sin δ) =
      √3 * b ^ 2 * cos δ + (2 * a ^ 2 - b ^ 2) * sin δ := by
    linear_combination (a ^ 2 * sin δ / 2) * h3
  rw [key]
  nlinarith [mul_nonneg (by positivity : 0 ≤ √3 * b ^ 2) (by linarith : 0 ≤ 1 - cos δ),
    mul_nonneg (by linarith : 0 ≤ b ^ 2 - 2 * a ^ 2) hsin]

/-- K ≥ 0, R = √(K² + L²) > 0, L/R ≥ 1/2 なら，sin φ = K/R, cos φ = L/R となる
φ ∈ [0, π/3] がある。 -/
theorem exists_angle (K L R : ℝ) (hK : 0 ≤ K) (hR : 0 < R) (hR2 : R ^ 2 = K ^ 2 + L ^ 2)
    (hLR : 1 / 2 ≤ L / R) : ∃ φ, 0 ≤ φ ∧ φ ≤ π / 3 ∧ sin φ = K / R ∧ cos φ = L / R := by
  have hLR1 : L / R ≤ 1 := by
    rw [div_le_one hR]
    nlinarith [sq_nonneg K]
  refine ⟨arccos (L / R), arccos_nonneg _, ?_, ?_, cos_arccos (by linarith) hLR1⟩
  · calc arccos (L / R) ≤ arccos (1 / 2) := arccos_le_arccos hLR
      _ = π / 3 := by
        rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
  · rw [sin_arccos, show 1 - (L / R) ^ 2 = (K / R) ^ 2 by field_simp; linarith,
      Real.sqrt_sq (by positivity)]

/-- b ≤ √2 a なら，S(θ) = ab/2 + √(a⁴ - a²b² + b⁴)/2 となる θ ∈ [0, π/6] が存在する。 -/
theorem exists_S_eq_sqrt (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ √2 * a) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ π / 6 ∧ S a b θ = a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2 := by
  set K := 2 * b ^ 2 - a ^ 2
  set L := √3 * a ^ 2
  set R := 2 * √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4)
  have h3 := sqrt_three_sq
  have hΔ : 0 < a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4 := by
    nlinarith [sq_nonneg (b ^ 2 - a ^ 2), pow_pos ha 4]
  have hR : 0 < R := mul_pos two_pos (Real.sqrt_pos.2 hΔ)
  have hR2 : R ^ 2 = K ^ 2 + L ^ 2 := by
    simp only [R, K, L, mul_pow, Real.sq_sqrt hΔ.le, h3]; ring
  have hb2 : b ^ 2 ≤ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (ha.le.trans hab) hb
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)] at this
    nlinarith
  -- R² = K² + L² ≤ 4L²（K ≤ 3a² ⟸ b² ≤ 2a²）より L/R ≥ 1/2。
  have hLR : 1 / 2 ≤ L / R := by
    rw [div_le_div_iff₀ (by norm_num) hR]
    have : K ^ 2 ≤ 3 * L ^ 2 := by
      simp only [K, L, mul_pow, h3]
      nlinarith
    nlinarith [show 0 ≤ L by simp only [L]; positivity]
  -- 2θ = φ（sin φ = K/R, cos φ = L/R）とおく。
  obtain ⟨φ, hφ₀, hφ₁, hs, hc⟩ := exists_angle K L R (by simp only [K]; nlinarith) hR hR2 hLR
  refine ⟨φ / 2, by linarith, by linarith, ?_⟩
  rw [S_eq, show 2 * (φ / 2) = φ by ring, hs, hc]
  have : K * (K / R) + L * (L / R) = R := by
    field_simp
    linarith
  rw [this]
  simp only [R]
  ring

/-- S(π/6) = ab/2 + √3 b²/4。 -/
theorem S_pi_div_six (a b : ℝ) : S a b (π / 6) = a * b / 2 + √3 * b ^ 2 / 4 := by
  rw [S_eq, show 2 * (π / 6) = π / 3 by ring, sin_pi_div_three, cos_pi_div_three]
  ring

/-! ### 最大値を与える長方形の構成 -/

/-- ‖w‖ = b, ‖z‖ = a, ⟨z, w⟩ = ab√3/2（なす角 π/6）のとき，n = (2b/a) z - √3 w は
w に直交する長さ b のベクトルで，z = (a√3/(2b)) w + (a/(2b)) n。 -/
theorem normal_vector (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (w z : Plane) (hwn : ‖w‖ = b)
    (hzn : ‖z‖ = a) (hzw : inner ℝ z w = a * b * (√3 / 2)) :
    ∃ n : Plane, inner ℝ w n = 0 ∧ ‖n‖ = b ∧
      z = (a * √3 / (2 * b)) • w + (a / (2 * b)) • n := by
  have h3 := sqrt_three_sq
  refine ⟨(2 * b / a) • z - √3 • w, ?_, ?_, ?_⟩
  · rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm, hzw,
      real_inner_self_eq_norm_sq, hwn]
    field_simp
    ring
  · have : ‖(2 * b / a) • z - √3 • w‖ ^ 2 = b ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hzn, hwn, RCLike.conj_to_real]
      rw [real_inner_comm z w, hzw]
      field_simp
      linear_combination (-1 : ℝ) * h3
    exact (pow_left_inj₀ (norm_nonneg _) hb.le two_ne_zero).1 this
  · have : (a / (2 * b)) * (2 * b / a) = 1 := by field_simp
    calc z = ((a / (2 * b)) * (2 * b / a)) • z := by rw [this, one_smul]
      _ = _ := by module

/-- 0 ≤ θ ≤ π/6 のとき，X = b sin θ, Y = b cos θ, u = a sin(π/6 - θ), v = a cos(π/6 - θ) の
満たす関係。 -/
theorem trig_coords (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b) (h₀ : 0 ≤ θ) (h₁ : θ ≤ π / 6) :
    0 ≤ b * sin θ ∧ 0 < b * cos θ ∧ 0 ≤ a * sin (π / 6 - θ) ∧ 0 < a * cos (π / 6 - θ) ∧
      0 < b * sin θ + a * sin (π / 6 - θ) ∧ (b * sin θ) ^ 2 + (b * cos θ) ^ 2 = b ^ 2 ∧
      -(a * sin (π / 6 - θ)) * (b * sin θ) + a * cos (π / 6 - θ) * (b * cos θ) =
        a * b * (√3 / 2) ∧
      a * sin (π / 6 - θ) * (b * cos θ) + a * cos (π / 6 - θ) * (b * sin θ) = a * b / 2 := by
  have hpi := pi_pos
  have hu := mul_nonneg ha.le (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ π / 6 - θ)
    (by linarith))
  refine ⟨mul_nonneg hb.le (sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith)),
    mul_pos hb (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩), hu,
    mul_pos ha (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩), ?_, ?_, ?_, ?_⟩
  · rcases h₀.lt_or_eq with h | h
    · have := mul_pos hb (sin_pos_of_pos_of_lt_pi h (by linarith))
      linarith
    · rw [← h, sin_zero, sub_zero, sin_pi_div_six]
      linarith
  · linear_combination b ^ 2 * sin_sq_add_cos_sq θ
  · rw [sin_sub, cos_sub, sin_pi_div_six, cos_pi_div_six]
    linear_combination (a * b * √3 / 2) * sin_sq_add_cos_sq θ
  · rw [sin_sub, cos_sub, sin_pi_div_six, cos_pi_div_six]
    linear_combination (a * b / 2) * sin_sq_add_cos_sq θ

/-- 直交する長さ b のベクトル w, n と X² + Y² = b² から，直交する単位ベクトル e₁, e₂ で
w = X e₁ + Y e₂ となるものを作る。e₁, e₂ の1次結合は w, n の1次結合で書ける。 -/
theorem frame (b : ℝ) (hb : 0 < b) (w n : Plane) (hwn : inner ℝ w n = 0) (hw : ‖w‖ = b)
    (hn : ‖n‖ = b) (X Y : ℝ) (hXY : X ^ 2 + Y ^ 2 = b ^ 2) :
    ∃ e₁ e₂ : Plane, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₂ e₁ = 0 ∧ w = X • e₁ + Y • e₂ ∧
      ∀ u v : ℝ, (-u) • e₁ + v • e₂ =
        ((-u * X + v * Y) / b ^ 2) • w + ((u * Y + v * X) / b ^ 2) • n := by
  have hnorm (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = b ^ 2) :
      ‖(x / b ^ 2) • w + (y / b ^ 2) • n‖ = 1 := by
    have : ‖(x / b ^ 2) • w + (y / b ^ 2) • n‖ ^ 2 = 1 := by
      rw [norm_comb_sq _ _ hwn, hw, hn]
      field_simp
      linear_combination hxy
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨(X / b ^ 2) • w + (-Y / b ^ 2) • n, (Y / b ^ 2) • w + (X / b ^ 2) • n,
    hnorm X (-Y) (by rw [neg_sq]; exact hXY), hnorm Y X (by rw [add_comm]; exact hXY), ?_, ?_,
    fun u v ↦ by module⟩
  · rw [inner_comb _ _ hwn, hw, hn]; ring
  · have : X • ((X / b ^ 2) • w + (-Y / b ^ 2) • n) + Y • ((Y / b ^ 2) • w + (X / b ^ 2) • n) =
        ((X ^ 2 + Y ^ 2) / b ^ 2) • w + (0 : ℝ) • n := by module
    rw [this, hXY, div_self (by positivity), one_smul, zero_smul, add_zero]

/-- 直交する単位ベクトル e₁, e₂ と X, Y, u, v ≥ 0 について，
A = B - u e₁ + v e₂, C = B + X e₁ + Y e₂, D = B + (X - u) e₁ + (Y + v) e₂ ならば，
F = B - u e₁ を頂点とし，辺が (X + u) e₁, (Y + v) e₂ の長方形に内接する。 -/
theorem rect_inscribed (A B C D e₁ e₂ : Plane) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he : inner ℝ e₂ e₁ = 0) (X Y u v : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hP : 0 < X + u) (hQ : 0 < Y + v) (hA : A = B + (-u) • e₁ + v • e₂)
    (hC : C = B + X • e₁ + Y • e₂) (hD : D = B + (X - u) • e₁ + (Y + v) • e₂) :
    Inscribed A B C D (B - u • e₁ + (Y + v) • e₂) (B - u • e₁) (B - u • e₁ + (X + u) • e₁)
      (B - u • e₁ + (X + u) • e₁ + (Y + v) • e₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, by module, ?_, ?_, ?_, ?_, ?_⟩
  · have : (Y + v) • e₂ = 0 := by linear_combination (norm := module) h
    rcases smul_eq_zero.1 this with h | h
    · exact hQ.ne' h
    · rw [h, norm_zero] at he₂; exact zero_ne_one he₂
  · have : (X + u) • e₁ = 0 := by linear_combination (norm := module) h.symm
    rcases smul_eq_zero.1 this with h | h
    · exact hP.ne' h
    · rw [h, norm_zero] at he₁; exact zero_ne_one he₁
  · rw [show B - u • e₁ - (B - u • e₁ + (Y + v) • e₂) = (-(Y + v)) • e₂ by module,
      show B - u • e₁ + (X + u) • e₁ - (B - u • e₁) = (X + u) • e₁ by module, inner_smul_left,
      inner_smul_right, he]
    simp
  · refine ⟨v / (Y + v), 1 - v / (Y + v), by positivity, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hQ]; linarith
    · rw [hA]; match_scalars <;> field_simp <;> ring
  · refine ⟨1 - u / (X + u), u / (X + u), ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hP]; linarith
    · match_scalars <;> field_simp <;> ring
  · refine ⟨1 - Y / (Y + v), Y / (Y + v), ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hQ]; linarith
    · rw [hC]; match_scalars <;> field_simp <;> ring
  · refine ⟨X / (X + u), 1 - X / (X + u), by positivity, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one hP]; linarith
    · rw [hD]; match_scalars <;> field_simp <;> ring

/-- 上の長方形の2辺の長さの積は (X + u)(Y + v)。 -/
theorem rect_area (B e₁ e₂ : Plane) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (P Q u : ℝ)
    (hP : 0 < P) (hQ : 0 < Q) :
    dist (B - u • e₁ + Q • e₂) (B - u • e₁) * dist (B - u • e₁) (B - u • e₁ + P • e₁) =
      Q * P := by
  rw [dist_eq_norm, dist_eq_norm,
    show B - u • e₁ + Q • e₂ - (B - u • e₁) = Q • e₂ by module,
    show B - u • e₁ - (B - u • e₁ + P • e₁) = (-P) • e₁ by module, norm_smul, norm_smul, he₁,
    he₂, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hQ, abs_neg, abs_of_pos hP]
  ring

/-- 0 ≤ θ ≤ π/6 に対し，∠BCG = θ となるように A, B, C, D を通る長方形を作れる。 -/
theorem exists_inscribed (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (A B C D : Plane)
    (hP : IsParallelogram A B C D a b) (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ π / 6) :
    ∃ E F G H, Inscribed A B C D E F G H ∧ area E F G H = S a b θ := by
  obtain ⟨hABDC, hang, hdAB, hdBC⟩ := hP
  have hb : 0 < b := ha.trans_le hab
  have hwn : ‖C - B‖ = b := by rw [norm_sub_rev, ← dist_eq_norm, hdBC]
  have hzn : ‖A - B‖ = a := by rw [← dist_eq_norm, hdAB]
  have hzw : inner ℝ (A - B) (C - B) = a * b * (√3 / 2) := by
    have := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - B) (C - B)
    rw [show InnerProductGeometry.angle (A - B) (C - B) = π / 6 from hang, cos_pi_div_six, hzn,
      hwn] at this
    linarith
  obtain ⟨n, hwn', hnn, hzrep⟩ := normal_vector a b ha hb _ _ hwn hzn hzw
  obtain ⟨hX, hY, hu, hv, hXu, hXY, hdot, hcross⟩ := trig_coords a b θ ha hb h₀ h₁
  set X := b * sin θ
  set Y := b * cos θ
  set u := a * sin (π / 6 - θ)
  set v := a * cos (π / 6 - θ)
  obtain ⟨e₁, e₂, he₁, he₂, he, hwrep, hcomb⟩ := frame b hb (C - B) n hwn' hwn hnn X Y hXY
  -- A - B = -u e₁ + v e₂。
  have hzrep' : A - B = (-u) • e₁ + v • e₂ := by
    rw [hcomb, hdot, hcross, hzrep]
    congr 2 <;> field_simp
  have hA : A = B + (-u) • e₁ + v • e₂ := by rw [add_assoc, ← hzrep']; abel
  have hC : C = B + X • e₁ + Y • e₂ := by rw [add_assoc, ← hwrep]; abel
  have hD : D = B + (X - u) • e₁ + (Y + v) • e₂ := by
    rw [show D = C + (A - B) by rw [hABDC]; abel, hC, hzrep']; module
  have hR := rect_inscribed A B C D e₁ e₂ he₁ he₂ he X Y u v hX hY.le hu hv.le hXu
    (by positivity) hA hC hD
  refine ⟨_, _, _, _, hR, ?_⟩
  rw [area_rect hR.2.2.1 hR.2.2.2.1,
    rect_area B e₁ e₂ he₁ he₂ (X + u) (Y + v) u hXu (by positivity), S]

/-- (2) S の最大値は，b ≤ √2 a なら ab/2 + √(a⁴ - a²b² + b⁴)/2，b > √2 a なら ab/2 + √3 b²/4。 -/
theorem part2 (a b : ℝ) (hab : a ≤ b) (A B C D : Plane)
    (hP : IsParallelogram A B C D a b) :
    IsGreatest {S | ∃ E F G H, Inscribed A B C D E F G H ∧ area E F G H = S}
      (if b ≤ √2 * a then a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2
        else a * b / 2 + √3 * b ^ 2 / 4) := by
  have ha := pos_of_isParallelogram hP
  constructor
  · split_ifs with h
    · obtain ⟨θ, h₀, h₁, hS⟩ := exists_S_eq_sqrt a b ha hab h
      obtain ⟨E, F, G, H, hR, harea⟩ := exists_inscribed a b ha hab A B C D hP θ h₀ h₁
      exact ⟨E, F, G, H, hR, harea.trans hS⟩
    · obtain ⟨E, F, G, H, hR, harea⟩ :=
        exists_inscribed a b ha hab A B C D hP (π / 6) (by positivity) le_rfl
      exact ⟨E, F, G, H, hR, harea.trans (S_pi_div_six a b)⟩
  · rintro _ ⟨E, F, G, H, hR, rfl⟩
    obtain ⟨harea, hθ⟩ := area_eq a b ha hab A B C D E F G H hP hR
    rw [harea]
    split_ifs with h
    · exact S_le_sqrt a b _
    · exact S_le_of_lt a b _ ha (not_le.1 h) (angle_nonneg B C G) hθ

end NyushiMath.Tokyo.Y2025.Science.Problem03
