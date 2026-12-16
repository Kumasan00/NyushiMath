module

public import Mathlib
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Trigonometric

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

/-- 三角関数の合成：(2b² - a²) sin 2θ + √3a² cos 2θ を合成すると，鋭角 α で
S(θ) = ab/2 + (√(a⁴ - a²b² + b⁴)/2) sin(2θ + α) となる。
α は sin α = √3a²/(2√(a⁴ - a²b² + b⁴)) で定まる（2b² - a² > 0，√3a² > 0 より鋭角）。 -/
theorem exists_S_eq_sin (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ α, 0 < α ∧ α < π / 2 ∧ sin α = √3 * a ^ 2 / (2 * √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4)) ∧
      ∀ θ, S a b θ = a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2 * sin (2 * θ + α) := by
  set K := 2 * b ^ 2 - a ^ 2
  set L := √3 * a ^ 2
  have hK : 0 < K := by simp only [K]; nlinarith
  have hL : 0 < L := by simp only [L]; positivity
  obtain ⟨α, hα₀, hα₁, hc, hs, h⟩ := NyushiMath.exists_sin_add K L (Or.inr hL.ne')
  -- √(K² + L²) = 2√(a⁴ - a²b² + b⁴)。
  have hR : √(K ^ 2 + L ^ 2) = 2 * √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) := by
    rw [show K ^ 2 + L ^ 2 = 2 ^ 2 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) by
        simp only [K, L, mul_pow, sqrt_three_sq]; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hRpos : 0 < √(K ^ 2 + L ^ 2) := Real.sqrt_pos.2 (by positivity)
  -- sin α > 0，cos α > 0 より α は鋭角。
  have hsin : 0 < sin α := by rw [hs]; positivity
  have hcos : 0 < cos α := by rw [hc]; positivity
  have hα0 : 0 < α := by
    by_contra! h'
    linarith [sin_nonpos_of_nonpos_of_neg_pi_le h' hα₀.le]
  have hαπ : α < π / 2 := by
    by_contra! h'
    linarith [cos_nonpos_of_pi_div_two_le_of_le h' (by linarith)]
  refine ⟨α, hα0, hαπ, by rw [hs, hR], fun θ ↦ ?_⟩
  rw [S_eq, h, hR]
  ring

/-- 合成の角 α が π/6 以上であること（sin α ≥ 1/2）は，b ≤ √2 a と同値。 -/
theorem pi_div_six_le_iff (a b α : ℝ) (ha : 0 < a) (hab : a ≤ b) (hα₀ : 0 < α)
    (hα₁ : α < π / 2) (hs : sin α = √3 * a ^ 2 / (2 * √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4))) :
    π / 6 ≤ α ↔ b ≤ √2 * a := by
  have hb : 0 < b := ha.trans_le hab
  have hΔ : 0 < a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4 := by
    nlinarith [sq_nonneg (b ^ 2 - a ^ 2), pow_pos ha 4]
  have hR := Real.sqrt_pos.2 hΔ
  have h3 := sqrt_three_sq
  calc π / 6 ≤ α ↔ sin (π / 6) ≤ sin α :=
        (strictMonoOn_sin.le_iff_le ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
          ⟨by linarith [pi_pos], hα₁.le⟩).symm
    _ ↔ √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) ≤ √3 * a ^ 2 := by
        rw [sin_pi_div_six, hs, le_div_iff₀ (by positivity)]
        constructor <;> intro h <;> linarith
    _ ↔ a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4 ≤ 3 * a ^ 4 := by
        rw [← pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero,
          Real.sq_sqrt hΔ.le, mul_pow, h3]
        ring_nf
    _ ↔ b ^ 2 ≤ (√2 * a) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        -- a⁴ - a²b² + b⁴ - 3a⁴ = (b² - 2a²)(b² + a²)。
        constructor <;> intro h <;> nlinarith [mul_pos ha ha]
    _ ↔ b ≤ √2 * a := pow_le_pow_iff_left₀ hb.le (by positivity) two_ne_zero

/-- α < π/6 のとき，0 ≤ θ ≤ π/6 では α ≤ 2θ + α ≤ π/3 + α < π/2 で sin は増加するから，
S(θ) ≤ S(π/6)。 -/
theorem S_le_S_pi_div_six (a b α : ℝ) (hα₀ : 0 < α) (hα : α < π / 6)
    (hS : ∀ θ, S a b θ = a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2 * sin (2 * θ + α))
    (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ π / 6) : S a b θ ≤ S a b (π / 6) := by
  rw [hS, hS]
  have := sin_le_sin_of_le_of_le_pi_div_two (x := 2 * θ + α) (y := 2 * (π / 6) + α)
    (by linarith [pi_pos]) (by linarith) (by linarith)
  have := Real.sqrt_nonneg (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4)
  nlinarith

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
  -- S = ab/2 + (√(a⁴ - a²b² + b⁴)/2) sin(2θ + α) と合成する。
  obtain ⟨α, hα₀, hα₁, hs, hS⟩ := exists_S_eq_sin a b ha hab
  have hiff := pi_div_six_le_iff a b α ha hab hα₀ hα₁ hs
  constructor
  · split_ifs with h
    · -- α ≥ π/6 なら，2θ + α = π/2 となる θ = (π/2 - α)/2 は 0 ≤ θ ≤ π/6 を満たす。
      have h6 := hiff.2 h
      obtain ⟨E, F, G, H, hR, harea⟩ :=
        exists_inscribed a b ha hab A B C D hP ((π / 2 - α) / 2) (by linarith) (by linarith)
      refine ⟨E, F, G, H, hR, ?_⟩
      rw [harea, hS, show 2 * ((π / 2 - α) / 2) + α = π / 2 by ring, sin_pi_div_two, mul_one]
    · obtain ⟨E, F, G, H, hR, harea⟩ :=
        exists_inscribed a b ha hab A B C D hP (π / 6) (by positivity) le_rfl
      exact ⟨E, F, G, H, hR, harea.trans (S_pi_div_six a b)⟩
  · rintro _ ⟨E, F, G, H, hR, rfl⟩
    obtain ⟨harea, hθ⟩ := area_eq a b ha hab A B C D E F G H hP hR
    rw [harea]
    split_ifs with h
    · -- sin(2θ + α) ≤ 1。
      rw [hS]
      nlinarith [sin_le_one (2 * ∠ B C G + α), Real.sqrt_nonneg (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4)]
    · -- α < π/6 なら θ = π/6 で最大。
      rw [← S_pi_div_six a b]
      exact S_le_S_pi_div_six a b α hα₀ (not_le.1 (mt hiff.1 h)) hS _ (angle_nonneg B C G) hθ


/-! ### 別解：コーシー・シュワルツの不等式 -/

namespace Alt.CauchySchwarz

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

/-- (2) 別解（コーシー・シュワルツの不等式）：S の最大値は，b ≤ √2 a なら ab/2 + √(a⁴ - a²b² + b⁴)/2，
b > √2 a なら ab/2 + √3 b²/4。 -/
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

end Alt.CauchySchwarz

/-! ### 別解：微分による増減 -/

namespace Alt.Derivative

/-- S の導関数は S'(θ) = ((2b² - a²) cos 2θ - √3a² sin 2θ)/2。 -/
theorem hasDerivAt_S (a b θ : ℝ) :
    HasDerivAt (S a b)
      (((2 * b ^ 2 - a ^ 2) * cos (2 * θ) - √3 * a ^ 2 * sin (2 * θ)) / 2) θ := by
  have hfun : S a b = fun θ ↦
      a * b / 2 + ((2 * b ^ 2 - a ^ 2) * sin (2 * θ) + √3 * a ^ 2 * cos (2 * θ)) / 4 :=
    funext (S_eq a b)
  rw [hfun]
  have h2 : HasDerivAt (fun θ : ℝ ↦ 2 * θ) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have := ((((h2.sin).const_mul (2 * b ^ 2 - a ^ 2)).add
    ((h2.cos).const_mul (√3 * a ^ 2))).div_const 4).const_add (a * b / 2)
  convert this using 1
  ring

/-- 導関数の符号：-π/2 < x < π/2，L > 0 のとき K cos x - L sin x = L cos x (K/L - tan x) で，
x ≤ arctan(K/L) なら 0 以上，x ≥ arctan(K/L) なら 0 以下。 -/
theorem deriv_sign (K L x : ℝ) (hL : 0 < L) (hx₀ : -(π / 2) < x) (hx₁ : x < π / 2) :
    (x ≤ arctan (K / L) → 0 ≤ K * cos x - L * sin x) ∧
      (arctan (K / L) ≤ x → K * cos x - L * sin x ≤ 0) := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨hx₀, hx₁⟩
  have heq : K * cos x - L * sin x = L * cos x * (K / L - tan x) := by
    rw [tan_eq_sin_div_cos]
    field_simp
  -- x = arctan(tan x) で，arctan は増加。
  have harc : arctan (tan x) = x := arctan_tan hx₀ hx₁
  rw [heq]
  constructor
  · intro h
    have : tan x ≤ K / L := by
      rw [← harc] at h
      exact arctan_strictMono.le_iff_le.1 h
    have := mul_pos hL hc
    nlinarith
  · intro h
    have : K / L ≤ tan x := by
      rw [← harc] at h
      exact arctan_strictMono.le_iff_le.1 h
    have := mul_pos hL hc
    nlinarith

/-- 2c ≤ arctan((2b² - a²)/(√3a²)) なら，0 ≤ θ ≤ c で S は増加する。 -/
theorem monotoneOn_S (a b c : ℝ) (ha : 0 < a)
    (hc : 2 * c ≤ arctan ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2))) :
    MonotoneOn (S a b) (Set.Icc 0 c) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c)
    (fun x _ ↦ (hasDerivAt_S a b x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_S a b x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have := arctan_lt_pi_div_two ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2))
  have h := (deriv_sign (2 * b ^ 2 - a ^ 2) (√3 * a ^ 2) (2 * x) (by positivity)
    (by linarith [pi_pos, hx.1]) (by linarith [hx.2])).1 (by linarith [hx.2])
  linarith

/-- arctan((2b² - a²)/(√3a²)) ≤ 2c なら，c ≤ θ ≤ π/6 で S は減少する。 -/
theorem antitoneOn_S (a b c : ℝ) (ha : 0 < a) (hc₀ : 0 ≤ c)
    (hc : arctan ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2)) ≤ 2 * c) :
    AntitoneOn (S a b) (Set.Icc c (π / 6)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c (π / 6))
    (fun x _ ↦ (hasDerivAt_S a b x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_S a b x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have h := (deriv_sign (2 * b ^ 2 - a ^ 2) (√3 * a ^ 2) (2 * x) (by positivity)
    (by linarith [pi_pos, hx.1]) (by linarith [pi_pos, hx.2])).2 (by linarith [hx.1])
  linarith

/-- 極大を与える角 2θ₀ = arctan((2b² - a²)/(√3a²)) が π/3 以下であることは，b ≤ √2 a と同値。 -/
theorem arctan_le_iff (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    arctan ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2)) ≤ π / 3 ↔ b ≤ √2 * a := by
  have hb : 0 < b := ha.trans_le hab
  have h3 := sqrt_three_sq
  rw [← arctan_sqrt_three, arctan_strictMono.le_iff_le, div_le_iff₀ (by positivity),
    ← pow_le_pow_iff_left₀ hb.le (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> nlinarith

/-- 2θ₀ = arctan((2b² - a²)/(√3a²)) のとき S(θ₀) = ab/2 + √(a⁴ - a²b² + b⁴)/2。 -/
theorem S_arctan (a b : ℝ) (ha : 0 < a) :
    S a b (arctan ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2)) / 2) =
      a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2 := by
  set K := 2 * b ^ 2 - a ^ 2
  set L := √3 * a ^ 2
  set Δ := a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4
  have hL : 0 < L := by simp only [L]; positivity
  have h3 := sqrt_three_sq
  have hΔ : 0 < Δ := by nlinarith [sq_nonneg (b ^ 2 - a ^ 2), pow_pos ha 4]
  have hs : 0 < √Δ := Real.sqrt_pos.2 hΔ
  have hKL : K ^ 2 + L ^ 2 = 4 * √Δ ^ 2 := by
    rw [Real.sq_sqrt hΔ.le]
    simp only [K, L, Δ, mul_pow, h3]
    ring
  -- √(1 + (K/L)²) = 2√Δ/L。
  have hR : √(1 + (K / L) ^ 2) = 2 * √Δ / L := by
    rw [show 1 + (K / L) ^ 2 = (2 * √Δ / L) ^ 2 by field_simp; linear_combination hKL,
      Real.sqrt_sq (by positivity)]
  have key : K * (K / L / (2 * √Δ / L)) + L * (1 / (2 * √Δ / L)) = 2 * √Δ := by
    field_simp
    linear_combination hKL
  rw [S_eq, show 2 * (arctan (K / L) / 2) = arctan (K / L) by ring, sin_arctan, cos_arctan, hR,
    key]
  ring

/-- (2) 別解（微分）：S の最大値は，b ≤ √2 a なら ab/2 + √(a⁴ - a²b² + b⁴)/2，
b > √2 a なら ab/2 + √3 b²/4。 -/
theorem part2 (a b : ℝ) (hab : a ≤ b) (A B C D : Plane)
    (hP : IsParallelogram A B C D a b) :
    IsGreatest {S | ∃ E F G H, Inscribed A B C D E F G H ∧ area E F G H = S}
      (if b ≤ √2 * a then a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2
        else a * b / 2 + √3 * b ^ 2 / 4) := by
  have ha := pos_of_isParallelogram hP
  have hb : 0 < b := ha.trans_le hab
  set θ₀ := arctan ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2)) / 2 with hθ₀
  have hiff := arctan_le_iff a b ha hab
  have hθ₀pos : 0 < θ₀ := by
    have : 0 < arctan ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2)) :=
      arctan_pos.2 (div_pos (by nlinarith) (by positivity))
    simp only [θ₀]
    linarith
  constructor
  · split_ifs with h
    · -- 0 < θ₀ ≤ π/6 で，θ = θ₀ のとき最大。
      obtain ⟨E, F, G, H, hR, harea⟩ :=
        exists_inscribed a b ha hab A B C D hP θ₀ hθ₀pos.le (by simp only [θ₀]; linarith [hiff.2 h])
      exact ⟨E, F, G, H, hR, harea.trans (S_arctan a b ha)⟩
    · obtain ⟨E, F, G, H, hR, harea⟩ :=
        exists_inscribed a b ha hab A B C D hP (π / 6) (by positivity) le_rfl
      exact ⟨E, F, G, H, hR, harea.trans (S_pi_div_six a b)⟩
  · rintro _ ⟨E, F, G, H, hR, rfl⟩
    obtain ⟨harea, hθ⟩ := area_eq a b ha hab A B C D E F G H hP hR
    have hθ0 := angle_nonneg B C G
    rw [harea]
    split_ifs with h
    · -- 増減表：0 ≤ θ ≤ θ₀ で増加，θ₀ ≤ θ ≤ π/6 で減少。
      rw [← S_arctan a b ha]
      have h6 : θ₀ ≤ π / 6 := by simp only [θ₀]; linarith [hiff.2 h]
      rcases le_total (∠ B C G) θ₀ with h' | h'
      · exact monotoneOn_S a b θ₀ ha (by simp only [θ₀]; linarith) ⟨hθ0, h'⟩
          ⟨hθ₀pos.le, le_rfl⟩ h'
      · exact antitoneOn_S a b θ₀ ha hθ₀pos.le (by simp only [θ₀]; linarith) ⟨le_rfl, h6⟩
          ⟨h', hθ⟩ h'
    · -- arctan(...) > π/3 なので 0 ≤ θ ≤ π/6 で増加。
      rw [← S_pi_div_six a b]
      have h3 : π / 3 < arctan ((2 * b ^ 2 - a ^ 2) / (√3 * a ^ 2)) := not_le.1 (mt hiff.1 h)
      exact monotoneOn_S a b (π / 6) ha (by linarith) ⟨hθ0, hθ⟩ ⟨by positivity, le_rfl⟩ hθ

end Alt.Derivative

/-! ### 別解：面積の分割 -/

namespace Alt.AreaDecomposition

/-- 長方形の辺の向き p = G - F，q = E - F による各点の位置：B - F = t_B p，A - F = s_A q，
B - G = (t_B - 1) p，C - G = t_C q，A - B = -t_B p + s_A q，C - B = (1 - t_B) p + t_C q
（s_A = 1 - t_C）。 -/
theorem vec_repr (A B C D E F G H : Plane) (hABDC : A - B = D - C)
    (hR : Inscribed A B C D E F G H) :
    ∃ sA tB tC : ℝ, 0 ≤ sA ∧ 0 ≤ tB ∧ tB ≤ 1 ∧ 0 ≤ tC ∧ sA = 1 - tC ∧
      inner ℝ (G - F) (E - F) = 0 ∧
      B - F = tB • (G - F) + (0 : ℝ) • (E - F) ∧ A - F = (0 : ℝ) • (G - F) + sA • (E - F) ∧
      B - G = (tB - 1) • (G - F) + (0 : ℝ) • (E - F) ∧
      C - G = (0 : ℝ) • (G - F) + tC • (E - F) ∧
      A - B = (-tB) • (G - F) + sA • (E - F) ∧ C - B = (1 - tB) • (G - F) + tC • (E - F) := by
  obtain ⟨sA, tB, tC, hsA, htB, htB1, htC, hsAtC, hpq, -, -, hAB, hCB, hBC, hGC⟩ :=
    inscribed_repr A B C D E F G H hABDC hR
  have hBG : B - G = (tB - 1) • (G - F) + (0 : ℝ) • (E - F) := by
    rw [show B - G = (B - C) - (G - C) by abel, hBC, hGC]; module
  have hBF : B - F = tB • (G - F) + (0 : ℝ) • (E - F) := by
    rw [show B - F = (B - G) + (G - F) by abel, hBG]; module
  refine ⟨sA, tB, tC, hsA, htB, htB1, htC, hsAtC, hpq, hBF, ?_, hBG, ?_, hAB, hCB⟩
  · rw [show A - F = (A - B) + (B - F) by abel, hAB, hBF]; module
  · rw [show C - G = -(G - C) by abel, hGC]; module

/-- 直交する p, q による座標で P - O = x₁ p + y₁ q，Q - O = x₂ p + y₂ q
（x₂y₁ - x₁y₂ ≥ 0）のとき，△OPQ の面積は (x₂y₁ - x₁y₂)‖p‖‖q‖/2。 -/
theorem area_triangle_coord (O P Q p q : Plane) (hpq : inner ℝ p q = 0) (x₁ y₁ x₂ y₂ : ℝ)
    (hP : P - O = x₁ • p + y₁ • q) (hQ : Q - O = x₂ • p + y₂ • q)
    (h : 0 ≤ x₂ * y₁ - x₁ * y₂) :
    (volume (convexHull ℝ {O, P, Q})).toReal = (x₂ * y₁ - x₁ * y₂) * ‖p‖ * ‖q‖ / 2 := by
  rw [NyushiMath.area_triangle_inner, hP, hQ, norm_comb_sq _ _ hpq, norm_comb_sq _ _ hpq,
    inner_comb _ _ hpq]
  congr 1
  rw [← Real.sqrt_sq (show 0 ≤ (x₂ * y₁ - x₁ * y₂) * ‖p‖ * ‖q‖ by positivity)]
  congr 1
  ring

/-- 長方形 EFGH は △ABF，△BCG，△CDH，△DAE と平行四辺形 ABCD に分けられ，
△ABF ≡ △CDH，△BCG ≡ △DAE，平行四辺形 ABCD = 2△ABC だから，S = 2△ABF + 2△BCG + 2△ABC。 -/
theorem area_eq_sum (A B C D E F G H : Plane) (hABDC : A - B = D - C)
    (hR : Inscribed A B C D E F G H) :
    area E F G H = 2 * (volume (convexHull ℝ {F, A, B})).toReal +
      2 * (volume (convexHull ℝ {G, B, C})).toReal +
      2 * (volume (convexHull ℝ {B, A, C})).toReal := by
  obtain ⟨sA, tB, tC, hsA, htB, htB1, htC, hsAtC, hpq, hBF, hAF, hBG, hCG, hAB, hCB⟩ :=
    vec_repr A B C D E F G H hABDC hR
  rw [area_rect hR.2.2.1 hR.2.2.2.1, dist_eq_norm, dist_eq_norm, norm_sub_rev F G,
    area_triangle_coord F A B _ _ hpq _ _ _ _ hAF hBF
      (by simp only [mul_zero, sub_zero]; positivity),
    area_triangle_coord G B C _ _ hpq _ _ _ _ hBG hCG (by nlinarith),
    area_triangle_coord B A C _ _ hpq _ _ _ _ hAB hCB (by nlinarith), hsAtC]
  ring

/-- F，G での角は直角：∠BFA = π/2，∠BGC = π/2。 -/
theorem right_angles (A B C D E F G H : Plane) (hABDC : A - B = D - C)
    (hR : Inscribed A B C D E F G H) : ∠ B F A = π / 2 ∧ ∠ B G C = π / 2 := by
  obtain ⟨sA, tB, tC, -, -, -, -, -, hpq, hBF, hAF, hBG, hCG, -, -⟩ :=
    vec_repr A B C D E F G H hABDC hR
  constructor
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub, hBF, hAF, inner_comb _ _ hpq]
    ring
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub, hBG, hCG, inner_comb _ _ hpq]
    ring

/-- △ABC = ½ ab sin(π/6) = ab/4。 -/
theorem area_ABC (a b : ℝ) (A B C D : Plane) (hP : IsParallelogram A B C D a b) :
    (volume (convexHull ℝ {B, A, C})).toReal = a * b / 4 := by
  obtain ⟨-, hang, hAB, hBC⟩ := hP
  rw [NyushiMath.area_triangle_sin, hang, sin_pi_div_six, dist_comm, hAB, hBC]
  ring

/-- 直角三角形 BCG（∠G = π/2，BC = b，∠BCG = θ）で CG = b cos θ だから，
△BCG = ½ · BC · CG · sin θ = ½ (b cos θ)(b sin θ)。 -/
theorem area_BCG (b : ℝ) (B C G : Plane) (hBC : dist B C = b) (hG : ∠ B G C = π / 2) :
    (volume (convexHull ℝ {G, B, C})).toReal = b * cos (∠ B C G) * (b * sin (∠ B C G)) / 2 := by
  have hCG := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two hG
  rw [angle_comm, hBC] at hCG
  rw [show ({G, B, C} : Set Plane) = {C, B, G} by
      rw [Set.insert_comm, Set.pair_comm, Set.insert_comm], NyushiMath.area_triangle_sin,
    dist_comm C B, hBC, ← hCG]
  ring

/-- 直角三角形 ABF（∠F = π/2，AB = a）で AF = a cos ∠FAB だから，
△ABF = ½ · AF · AB · sin ∠FAB = ½ (a cos ∠FAB)(a sin ∠FAB)。 -/
theorem area_ABF (a : ℝ) (A B F : Plane) (hAB : dist A B = a) (hF : ∠ B F A = π / 2) :
    (volume (convexHull ℝ {F, A, B})).toReal = a * cos (∠ F A B) * (a * sin (∠ F A B)) / 2 := by
  have hAF := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two hF
  rw [dist_comm B A, hAB] at hAF
  rw [Set.insert_comm, NyushiMath.area_triangle_sin, hAB, ← hAF]
  ring

/-- ∠FAB = π/6 - θ（θ = ∠BCG）。BF = u，AF = v，BG = X，CG = Y とおくと，
2△ABC = vX + uY = ab sin(π/6) と AB→·BC→ から u，v が θ で表され，cos ∠FAB = v/a = cos(π/6 - θ)。 -/
theorem angle_FAB (a b : ℝ) (hab : a ≤ b) (A B C D E F G H : Plane)
    (hP : IsParallelogram A B C D a b) (hR : Inscribed A B C D E F G H) :
    ∠ F A B = π / 6 - ∠ B C G := by
  have ha := pos_of_isParallelogram hP
  have hb : 0 < b := ha.trans_le hab
  have hABC := area_ABC a b A B C D hP
  obtain ⟨hF, hG⟩ := right_angles A B C D E F G H hP.1 hR
  obtain ⟨hABDC, hang, hdAB, hdBC⟩ := hP
  obtain ⟨sA, tB, tC, hsA, htB, htB1, htC, hsAtC, hpq, hBF, hAF, hBG, hCG, hAB, hCB⟩ :=
    vec_repr A B C D E F G H hABDC hR
  have htB1' : 0 ≤ 1 - tB := by linarith
  -- 2△ABC を座標で表すと vX + uY。
  rw [area_triangle_coord B A C _ _ hpq _ _ _ _ hAB hCB (by nlinarith)] at hABC
  -- AB = a，BC = b，∠ABC = π/6。
  -- BC = b，AB→·BC→ = ab cos(π/6)。
  have hXY : ((1 - tB) * ‖G - F‖) ^ 2 + (tC * ‖E - F‖) ^ 2 = b ^ 2 := by
    rw [← hdBC, dist_comm, dist_eq_norm, hCB, norm_comb_sq _ _ hpq]
    ring
  have hdot : sA * ‖E - F‖ * (tC * ‖E - F‖) - tB * ‖G - F‖ * ((1 - tB) * ‖G - F‖) =
      a * b * (√3 / 2) := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - B) (C - B)
    rw [show InnerProductGeometry.angle (A - B) (C - B) = π / 6 from hang, cos_pi_div_six,
      ← dist_eq_norm, hdAB, norm_sub_rev, ← dist_eq_norm, hdBC, hAB, hCB,
      inner_comb _ _ hpq] at h
    linear_combination -h
  have hcross : sA * ‖E - F‖ * ((1 - tB) * ‖G - F‖) + tB * ‖G - F‖ * (tC * ‖E - F‖) =
      a * b / 2 := by
    linear_combination 2 * hABC
  -- 直角三角形 BCG で CG = b cos θ，BG = b sin θ。
  have hdCG : dist C G = tC * ‖E - F‖ := by
    rw [dist_eq_norm, hCG, zero_smul, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg htC]
  have hdBG : dist B G = (1 - tB) * ‖G - F‖ := by
    rw [dist_eq_norm, hBG, zero_smul, add_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), neg_sub]
  have hc := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two hG
  have hs := EuclideanGeometry.sin_angle_mul_dist_of_angle_eq_pi_div_two hG
  rw [angle_comm, hdBC, hdCG, mul_comm] at hc
  rw [angle_comm, hdBC, hdBG, mul_comm] at hs
  obtain ⟨hu, hv⟩ := uv_eq a b (∠ B C G) _ _ _ _ hb hXY hdot hcross hc hs
  -- u = a sin(π/6 - θ) ≥ 0 より θ ≤ π/6。
  have hθ : ∠ B C G ≤ π / 6 := by
    by_contra! h
    have : sin (π / 6 - ∠ B C G) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [angle_le_pi B C G])
    have : a * sin (π / 6 - ∠ B C G) < 0 := mul_neg_of_pos_of_neg ha this
    nlinarith [norm_nonneg (G - F)]
  -- 直角三角形 ABF で a cos ∠FAB = AF = v = a cos(π/6 - θ)。
  have hF' := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two hF
  rw [dist_comm B A, hdAB, dist_eq_norm, hAF, zero_smul, zero_add, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hsA, hv] at hF'
  have hcos : cos (∠ F A B) = cos (π / 6 - ∠ B C G) := by
    have : (cos (∠ F A B) - cos (π / 6 - ∠ B C G)) * a = 0 := by linear_combination hF'
    linarith [(mul_eq_zero.1 this).resolve_right ha.ne']
  exact injOn_cos ⟨angle_nonneg F A B, angle_le_pi F A B⟩
    ⟨by linarith, by linarith [angle_nonneg B C G, pi_pos]⟩ hcos

/-- (1) 別解（面積の分割）：∠BCG = θ のとき S = (b cos θ + a cos(π/6 - θ))(b sin θ + a sin(π/6 - θ))。 -/
theorem part1 (a b : ℝ) (hab : a ≤ b) (A B C D E F G H : Plane)
    (hP : IsParallelogram A B C D a b) (hR : Inscribed A B C D E F G H) :
    area E F G H =
      (b * cos (∠ B C G) + a * cos (π / 6 - ∠ B C G)) *
        (b * sin (∠ B C G) + a * sin (π / 6 - ∠ B C G)) := by
  obtain ⟨hF, hG⟩ := right_angles A B C D E F G H hP.1 hR
  rw [area_eq_sum A B C D E F G H hP.1 hR, area_ABF a A B F hP.2.2.1 hF,
    area_BCG b B C G hP.2.2.2 hG, area_ABC a b A B C D hP,
    angle_FAB a b hab A B C D E F G H hP hR]
  -- sin(π/6) = sin(π/6 - θ) cos θ + cos(π/6 - θ) sin θ。
  have h := sin_add (π / 6 - ∠ B C G) (∠ B C G)
  rw [sub_add_cancel, sin_pi_div_six] at h
  linear_combination (a * b) * h

end Alt.AreaDecomposition


end NyushiMath.Tokyo.Y2025.Science.Problem03
