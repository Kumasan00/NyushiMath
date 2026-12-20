module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Trigonometric

/-!
# 横浜国立大学 2025年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateHumanities.Problem04

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 四角形 ABCD が長方形：隣り合う頂点は相異なり，4つの角がすべて直角。 -/
def IsRectangle (A B C D : Plane) : Prop :=
  A ≠ B ∧ B ≠ C ∧ C ≠ D ∧ D ≠ A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- 問題の設定：長方形 ABCD で，辺 AB，辺 BC の長さはそれぞれ 4，3。 -/
def Setting (A B C D : Plane) : Prop :=
  IsRectangle A B C D ∧ dist A B = 4 ∧ dist B C = 3

/-- 設定をみたす長方形 ABCD が存在する。 -/
theorem exists_setting : ∃ A B C D : Plane, Setting A B C D := by
  have hne : ∀ a b c d : ℝ, (a ≠ c ∨ b ≠ d) → (!₂[a, b] : Plane) ≠ !₂[c, d] := by
    rintro a b c d (h | h) he
    · exact h (by simpa using congrArg (· 0) he)
    · exact h (by simpa using congrArg (· 1) he)
  have hang : ∀ X Y Z : Plane,
      (X 0 - Y 0) * (Z 0 - Y 0) + (X 1 - Y 1) * (Z 1 - Y 1) = 0 → ∠ X Y Z = π / 2 := by
    intro X Y Z h
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using h
  refine ⟨!₂[0, 0], !₂[4, 0], !₂[4, 3], !₂[0, 3], ⟨hne _ _ _ _ (by norm_num),
    hne _ _ _ _ (by norm_num), hne _ _ _ _ (by norm_num), hne _ _ _ _ (by norm_num),
    hang _ _ _ (by simp), hang _ _ _ (by simp), hang _ _ _ (by simp), hang _ _ _ (by simp)⟩, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two]

/-- 2点 X, Y の距離の2乗は成分で (X₀ - Y₀)² + (X₁ - Y₁)²。 -/
theorem dist_sq_eq (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- ∠XYZ が直角ならば YX→ ⋅ YZ→ = 0。 -/
theorem inner_eq_zero_of_angle {X Y Z : Plane} (h : ∠ X Y Z = π / 2) :
    (X 0 - Y 0) * (Z 0 - Y 0) + (X 1 - Y 1) * (Z 1 - Y 1) = 0 := by
  rw [← NyushiMath.cos_angle_mul_dist_mul_dist_fin_two, h, cos_pi_div_two, zero_mul]

/-- 長方形 ABCD を成分で表す：AB→ ⋅ AD→ = 0，|AB→|² = 16，|AD→|² = 9，BC→ = AD→。 -/
theorem coords_of_setting {A B C D : Plane} (h : Setting A B C D) :
    (B 0 - A 0) * (D 0 - A 0) + (B 1 - A 1) * (D 1 - A 1) = 0 ∧
      (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = 16 ∧ (D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2 = 9 ∧
      C 0 = B 0 + D 0 - A 0 ∧ C 1 = B 1 + D 1 - A 1 := by
  obtain ⟨⟨-, -, -, -, hA, hB, hC, hD⟩, hAB, hBC⟩ := h
  have e1 := inner_eq_zero_of_angle hA
  have e2 := inner_eq_zero_of_angle hB
  have e3 := inner_eq_zero_of_angle hC
  have e4 := inner_eq_zero_of_angle hD
  -- 4つの角が直角であることから |BC→ - AD→|² = 0
  have hw : (C 0 - B 0 - (D 0 - A 0)) ^ 2 + (C 1 - B 1 - (D 1 - A 1)) ^ 2 = 0 := by
    linear_combination e1 + e2 + e3 + e4
  have h0 : C 0 - B 0 - (D 0 - A 0) = 0 := by nlinarith
  have h1 : C 1 - B 1 - (D 1 - A 1) = 0 := by nlinarith
  have hAB' := dist_sq_eq A B
  have hBC' := dist_sq_eq B C
  rw [hAB] at hAB'
  rw [hBC] at hBC'
  refine ⟨by linear_combination e1, by linear_combination -hAB', ?_, by linarith, by linarith⟩
  linear_combination -(C 0 - B 0 + (D 0 - A 0)) * h0 - (C 1 - B 1 + (D 1 - A 1)) * h1 - hBC'

/-- 辺 CD 上の点 P は，0 ≤ s ≤ 1 として DP→ = s AB→ と表せる。 -/
theorem coords_of_mem_segment {A B C D : Plane} (h : Setting A B C D) {P : Plane}
    (hP : P ∈ segment ℝ C D) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, P 0 = D 0 + s * (B 0 - A 0) ∧ P 1 = D 1 + s * (B 1 - A 1) := by
  obtain ⟨-, -, -, hC0, hC1⟩ := coords_of_setting h
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hP
  refine ⟨a, ⟨ha, by linarith⟩, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC0]
    linear_combination D 0 * hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC1]
    linear_combination D 1 * hab

/-- DP→ = s AB→ のとき AP² = 9 + 16s²，BP² = 9 + 16(1 - s)²。 -/
theorem dist_sq_AP_BP {A B C D : Plane} (h : Setting A B C D) {P : Plane} {s : ℝ}
    (h0 : P 0 = D 0 + s * (B 0 - A 0)) (h1 : P 1 = D 1 + s * (B 1 - A 1)) :
    dist A P ^ 2 = 9 + 16 * s ^ 2 ∧ dist B P ^ 2 = 9 + 16 * (1 - s) ^ 2 := by
  obtain ⟨huv, hu, hv, -, -⟩ := coords_of_setting h
  rw [dist_sq_eq, dist_sq_eq, h0, h1]
  constructor
  · linear_combination hv + s ^ 2 * hu + 2 * s * huv
  · linear_combination hv + (1 - s) ^ 2 * hu - 2 * (1 - s) * huv

/-- 三角形 PAB の面積の2倍：AP ⋅ BP sin θ = AB ⋅ BC = 12。 -/
theorem sin_mul_dist_mul_dist {A B C D : Plane} (h : Setting A B C D) {P : Plane}
    (hP : P ∈ segment ℝ C D) : sin (∠ A P B) * (dist P A * dist P B) = 12 := by
  obtain ⟨huv, hu, hv, -, -⟩ := coords_of_setting h
  obtain ⟨s, -, h0, h1⟩ := coords_of_mem_segment h hP
  rw [NyushiMath.sin_angle_mul_dist_mul_dist, h0, h1]
  -- AB→ と AD→ の外積の2乗は |AB→|²|AD→|² - (AB→ ⋅ AD→)² = 144
  have hc : ((B 0 - A 0) * (D 1 - A 1) - (D 0 - A 0) * (B 1 - A 1)) ^ 2 = 144 := by
    linear_combination ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) * hu + 16 * hv -
      ((B 0 - A 0) * (D 0 - A 0) + (B 1 - A 1) * (D 1 - A 1)) * huv
  have hc' : (A 0 - (D 0 + s * (B 0 - A 0))) * (B 1 - (D 1 + s * (B 1 - A 1))) -
      (B 0 - (D 0 + s * (B 0 - A 0))) * (A 1 - (D 1 + s * (B 1 - A 1))) =
      (B 0 - A 0) * (D 1 - A 1) - (D 0 - A 0) * (B 1 - A 1) := by ring
  rw [hc', ← sqrt_sq_eq_abs, hc, show (144 : ℝ) = 12 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- (1) P が D に一致するときの θ = ∠APB を θ₁，P が辺 CD の中点に一致するときの θ を θ₂ と
すると，sin θ₁ = 4/5，sin θ₂ = 12/13。 -/
theorem part1 {A B C D : Plane} (h : Setting A B C D) :
    sin (∠ A D B) = 4 / 5 ∧ sin (∠ A (midpoint ℝ C D) B) = 12 / 13 := by
  obtain ⟨huv, hu, hv, hC0, hC1⟩ := coords_of_setting h
  have hAB := h.2.1
  constructor
  · -- ∠DAB は直角で AD = 3 だから BD = 5，sin θ₁ = AB/BD
    have hA : ∠ B A D = π / 2 := by rw [angle_comm]; exact h.1.2.2.2.2.1
    have hDA : dist D A ^ 2 = 9 := by rw [dist_sq_eq]; linear_combination hv
    have hBD := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A D).mpr hA
    rw [dist_comm B A, hAB] at hBD
    have hBD5 : dist B D = 5 := by nlinarith [dist_nonneg (x := B) (y := D)]
    rw [sin_angle_of_angle_eq_pi_div_two hA (Or.inl h.1.1.symm), dist_comm B A, hAB, hBD5]
  · -- 中点 M は DM→ = (1/2) AB→ で，AM² = BM² = 13
    set M := midpoint ℝ C D
    have hM0 : M 0 = D 0 + 1 / 2 * (B 0 - A 0) := by
      simp only [M, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hC0]
      norm_num
      ring
    have hM1 : M 1 = D 1 + 1 / 2 * (B 1 - A 1) := by
      simp only [M, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hC1]
      norm_num
      ring
    obtain ⟨hAM, hBM⟩ := dist_sq_AP_BP h hM0 hM1
    norm_num at hAM hBM
    have hMAB : dist M A * dist M B = 13 := by
      rw [dist_comm M A, dist_comm M B]
      have hAM' : dist A M = √13 := by
        rw [← hAM, sqrt_sq dist_nonneg]
      have hBM' : dist B M = √13 := by
        rw [← hBM, sqrt_sq dist_nonneg]
      rw [hAM', hBM', mul_self_sqrt (by norm_num)]
    have hs := sin_mul_dist_mul_dist h (midpoint_mem_segment C D)
    rw [hMAB] at hs
    linear_combination hs / 13

/-- (2) 辺 CD 上の点 P に対し，θ = ∠APB とすると AP² + BP² = 16 + 24 cos θ / sin θ。 -/
theorem part2 {A B C D : Plane} (h : Setting A B C D) {P : Plane} (hP : P ∈ segment ℝ C D) :
    dist A P ^ 2 + dist B P ^ 2 = 16 + 24 * cos (∠ A P B) / sin (∠ A P B) := by
  have hs := sin_mul_dist_mul_dist h hP
  rw [dist_comm P A, dist_comm P B] at hs
  have hsin : sin (∠ A P B) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    norm_num at hs
  -- 余弦定理 AB² = AP² + BP² - 2AP ⋅ BP cos θ
  have hcos := law_cos A P B
  rw [h.2.1] at hcos
  -- AP ⋅ BP = 12/sin θ を代入
  have h24 : 24 * cos (∠ A P B) / sin (∠ A P B) =
      2 * dist A P * dist B P * cos (∠ A P B) := by
    rw [div_eq_iff hsin]
    linear_combination (-2 * cos (∠ A P B)) * hs
  rw [h24]
  linear_combination -hcos

/-- (3) の準備：(2) と AP ⋅ BP = 12/sin θ より 1/AP² + 1/BP² = sin²θ/9 + sin θ cos θ/6。 -/
theorem inv_add_inv_eq {A B C D : Plane} (h : Setting A B C D) {P : Plane}
    (hP : P ∈ segment ℝ C D) :
    1 / dist A P ^ 2 + 1 / dist B P ^ 2 =
      sin (∠ A P B) ^ 2 / 9 + sin (∠ A P B) * cos (∠ A P B) / 6 := by
  have hs := sin_mul_dist_mul_dist h hP
  rw [dist_comm P A, dist_comm P B] at hs
  have hsin : sin (∠ A P B) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    norm_num at hs
  have hA : dist A P ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hs
    norm_num at hs
  have hB : dist B P ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero] at hs
    norm_num at hs
  -- 1/AP² + 1/BP² = (AP² + BP²)/(AP ⋅ BP)²
  rw [div_add_div _ _ (pow_ne_zero 2 hA) (pow_ne_zero 2 hB), one_mul, mul_one, add_comm,
    part2 h hP, div_eq_iff (by positivity)]
  field_simp
  linear_combination -(6 * sin (∠ A P B) + 9 * cos (∠ A P B)) *
    (sin (∠ A P B) * (dist A P * dist B P) + 12) * hs

/-- 三角関数の合成：cos γ = 3/√13，sin γ = 2/√13，0 < γ < π/2 とすると，すべての θ で
sin²θ/9 + sin θ cos θ/6 = 1/18 + (1/12) sin 2θ - (1/18) cos 2θ = 1/18 + (√13/36) sin(2θ - γ)。 -/
theorem exists_sin_sub : ∃ γ, cos γ = 3 / √13 ∧ sin γ = 2 / √13 ∧ 0 < γ ∧ γ < π / 2 ∧
    ∀ θ : ℝ, sin θ ^ 2 / 9 + sin θ * cos θ / 6 = 1 / 18 + √13 / 36 * sin (2 * θ - γ) := by
  obtain ⟨α, hα1, hα2, hcα, hsα, hα⟩ :=
    NyushiMath.exists_sin_add (1 / 12) (-1 / 18) (Or.inl (by norm_num))
  have h13 : 0 < √13 := sqrt_pos.mpr (by norm_num)
  have hr : √((1 / 12) ^ 2 + (-1 / 18) ^ 2) = √13 / 36 := by
    rw [show (1 / 12 : ℝ) ^ 2 + (-1 / 18) ^ 2 = 13 / 36 ^ 2 by norm_num, sqrt_div' _ (by norm_num),
      sqrt_sq (by norm_num)]
  rw [hr] at hcα hsα hα
  have hc : cos (-α) = 3 / √13 := by
    rw [cos_neg, hcα]
    field_simp
    norm_num
  have hs : sin (-α) = 2 / √13 := by
    rw [sin_neg, hsα]
    field_simp
    norm_num
  have hs0 : 0 < sin (-α) := by rw [hs]; positivity
  have hc0 : 0 < cos (-α) := by rw [hc]; positivity
  -- sin γ > 0，cos γ > 0 と -π ≤ γ < π から 0 < γ < π/2
  have hγ0 : 0 < -α := by
    by_contra hle
    exact absurd (sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) (by linarith)) (not_le.mpr hs0)
  have hγ1 : -α < π / 2 := by
    by_contra hle
    exact absurd (cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle) (by linarith))
      (not_le.mpr hc0)
  refine ⟨-α, hc, hs, hγ0, hγ1, fun θ ↦ ?_⟩
  rw [sub_neg_eq_add, ← hα, sin_two_mul, cos_two_mul]
  linear_combination (1 / 9) * sin_sq_add_cos_sq θ

/-- 1/AP² + 1/BP² ≤ 1/18 + √13/36（sin(2θ - γ) ≤ 1）。 -/
theorem le_max {A B C D : Plane} (h : Setting A B C D) {P : Plane} (hP : P ∈ segment ℝ C D) :
    1 / dist A P ^ 2 + 1 / dist B P ^ 2 ≤ 1 / 18 + √13 / 36 := by
  obtain ⟨γ, -, -, -, -, hγ⟩ := exists_sin_sub
  rw [inv_add_inv_eq h hP, hγ]
  have := sin_le_one (2 * ∠ A P B - γ)
  have := sqrt_nonneg 13
  nlinarith

/-- DP→ = s AB→ のとき，θ = ∠APB について PA ⋅ PB cos θ = PA→ ⋅ PB→ = 9 - 16s(1 - s)。 -/
theorem cos_mul_dist_mul_dist {A B C D : Plane} (h : Setting A B C D) {P : Plane} {s : ℝ}
    (h0 : P 0 = D 0 + s * (B 0 - A 0)) (h1 : P 1 = D 1 + s * (B 1 - A 1)) :
    cos (∠ A P B) * (dist P A * dist P B) = 9 - 16 * s * (1 - s) := by
  obtain ⟨huv, hu, hv, -, -⟩ := coords_of_setting h
  rw [NyushiMath.cos_angle_mul_dist_mul_dist_fin_two, h0, h1]
  linear_combination hv - s * (1 - s) * hu - (1 - 2 * s) * huv

/-- cos θ₁ = 3/5，cos θ₂ = 5/13。 -/
theorem cos_theta₁_theta₂ {A B C D : Plane} (h : Setting A B C D) :
    cos (∠ A D B) = 3 / 5 ∧ cos (∠ A (midpoint ℝ C D) B) = 5 / 13 := by
  obtain ⟨-, -, -, hC0, hC1⟩ := coords_of_setting h
  constructor
  · -- P = D（s = 0）のとき DA = 3，DB = 5，DA→ ⋅ DB→ = 9
    have h0 : D 0 = D 0 + 0 * (B 0 - A 0) := by ring
    have h1 : D 1 = D 1 + 0 * (B 1 - A 1) := by ring
    obtain ⟨hA, hB⟩ := dist_sq_AP_BP h h0 h1
    have hc := cos_mul_dist_mul_dist h h0 h1
    have hA3 : dist D A = 3 := by rw [dist_comm]; nlinarith [dist_nonneg (x := A) (y := D)]
    have hB5 : dist D B = 5 := by rw [dist_comm]; nlinarith [dist_nonneg (x := B) (y := D)]
    rw [hA3, hB5] at hc
    linear_combination hc / 15
  · -- P が中点（s = 1/2）のとき MA = MB = √13，MA→ ⋅ MB→ = 5
    set M := midpoint ℝ C D
    have hM0 : M 0 = D 0 + 1 / 2 * (B 0 - A 0) := by
      simp only [M, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hC0]
      norm_num
      ring
    have hM1 : M 1 = D 1 + 1 / 2 * (B 1 - A 1) := by
      simp only [M, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hC1]
      norm_num
      ring
    obtain ⟨hA, hB⟩ := dist_sq_AP_BP h hM0 hM1
    have hc := cos_mul_dist_mul_dist h hM0 hM1
    norm_num at hA hB
    have hAB : dist M A * dist M B = 13 := by
      rw [dist_comm M A, dist_comm M B, ← sqrt_sq (dist_nonneg (x := A) (y := M)),
        ← sqrt_sq (dist_nonneg (x := B) (y := M)), hA, hB, mul_self_sqrt (by norm_num)]
    rw [hAB] at hc
    linear_combination hc / 13

/-- 2θ₁ - γ < π/2 < 2θ₂ - γ：0 < γ < π/2，0 ≤ θ₁, θ₂ < π/2 で
cos(2θ₁ - γ) = 27/(25√13) > 0，cos(2θ₂ - γ) = -9/(13√13) < 0 だから。 -/
theorem two_theta_sub_lt {A B C D : Plane} (h : Setting A B C D) {γ : ℝ}
    (hcγ : cos γ = 3 / √13) (hsγ : sin γ = 2 / √13) (hγ0 : 0 < γ) (hγ1 : γ < π / 2) :
    2 * ∠ A D B - γ < π / 2 ∧ π / 2 < 2 * ∠ A (midpoint ℝ C D) B - γ := by
  obtain ⟨hs₁, hs₂⟩ := part1 h
  obtain ⟨hc₁, hc₂⟩ := cos_theta₁_theta₂ h
  have h13 : 0 < √13 := sqrt_pos.mpr (by norm_num)
  -- cos θ > 0 だから θ < π/2
  have hlt : ∀ θ, cos θ > 0 → 0 ≤ θ → θ ≤ π → θ < π / 2 := by
    intro θ hc h0 hπ
    by_contra hle
    exact absurd (cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle) (by linarith)) (not_le.mpr hc)
  have ht₁ := hlt _ (by rw [hc₁]; norm_num) (angle_nonneg _ _ _) (angle_le_pi _ _ _)
  have ht₂ := hlt _ (by rw [hc₂]; norm_num) (angle_nonneg _ _ _) (angle_le_pi _ _ _)
  have h₁0 := angle_nonneg A D B
  have h₂0 := angle_nonneg A (midpoint ℝ C D) B
  have hcos : ∀ θ, cos (2 * θ - γ) =
      (2 * cos θ ^ 2 - 1) * cos γ + 2 * sin θ * cos θ * sin γ := by
    intro θ
    rw [cos_sub, cos_two_mul, sin_two_mul]
  constructor
  · -- cos(2θ₁ - γ) > 0
    have hpos : 0 < cos (2 * ∠ A D B - γ) := by
      rw [hcos, hc₁, hs₁, hcγ, hsγ]
      field_simp
      norm_num
    by_contra hle
    exact absurd (cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle) (by linarith))
      (not_le.mpr hpos)
  · -- cos(2θ₂ - γ) < 0
    have hneg : cos (2 * ∠ A (midpoint ℝ C D) B - γ) < 0 := by
      rw [hcos, hc₂, hs₂, hcγ, hsγ]
      field_simp
      norm_num
    by_contra hle
    exact absurd (cos_nonneg_of_mem_Icc ⟨by linarith, not_lt.mp hle⟩) (not_le.mpr hneg)

/-- 2θ - γ = π/2 となる P が辺 CD 上にある（P を D から CD の中点まで動かすと，
2θ - γ は 2θ₁ - γ < π/2 から 2θ₂ - γ > π/2 まで連続に変わる）。 -/
theorem exists_two_angle_sub_eq {A B C D : Plane} (h : Setting A B C D) {γ : ℝ}
    (h₁ : 2 * ∠ A D B - γ < π / 2) (h₂ : π / 2 < 2 * ∠ A (midpoint ℝ C D) B - γ) :
    ∃ P ∈ segment ℝ C D, 2 * ∠ A P B - γ = π / 2 := by
  obtain ⟨-, -, -, hC0, hC1⟩ := coords_of_setting h
  set Q : ℝ → Plane := fun t ↦ D + t • (C - D) with hQ
  have hQseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q t ∈ segment ℝ C D := by
    intro t ht
    rw [segment_symm, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hne : ∀ t, A ≠ Q t ∧ B ≠ Q t := by
    intro t
    obtain ⟨hA, hB⟩ := dist_sq_AP_BP h (P := Q t) (s := t)
      (by simp only [Q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hC0]; ring)
      (by simp only [Q, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hC1]; ring)
    constructor
    · intro he
      rw [← he, dist_self] at hA
      nlinarith
    · intro he
      rw [← he, dist_self] at hB
      nlinarith
  have hcont : ContinuousOn (fun t ↦ 2 * ∠ A (Q t) B - γ) (Set.Icc 0 (1 / 2)) := by
    intro t _
    apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun t ↦ ∠ A (Q t) B) t :=
      (EuclideanGeometry.continuousAt_angle (x := (A, Q t, B)) (hne t).1 (hne t).2).comp
        (f := fun t ↦ (A, Q t, B)) (by fun_prop)
    exact (hc.const_mul 2).sub continuousAt_const
  have hQ0 : Q 0 = D := by simp [Q]
  have hQ1 : Q (1 / 2) = midpoint ℝ C D := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [Q]
    module
  have hmem : π / 2 ∈ Set.Icc ((fun t ↦ 2 * ∠ A (Q t) B - γ) 0)
      ((fun t ↦ 2 * ∠ A (Q t) B - γ) (1 / 2)) := by
    simp only [hQ0, hQ1]
    exact ⟨h₁.le, h₂.le⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  exact ⟨Q t, hQseg t ⟨ht.1, by linarith [ht.2]⟩, hteq⟩

/-- 等号が成り立つ P がある：2θ - γ = π/2 となる P で 1/AP² + 1/BP² = 1/18 + √13/36。 -/
theorem exists_eq_max {A B C D : Plane} (h : Setting A B C D) :
    ∃ P ∈ segment ℝ C D, 1 / dist A P ^ 2 + 1 / dist B P ^ 2 = 1 / 18 + √13 / 36 := by
  obtain ⟨γ, hcγ, hsγ, hγ0, hγ1, hγ⟩ := exists_sin_sub
  obtain ⟨h₁, h₂⟩ := two_theta_sub_lt h hcγ hsγ hγ0 hγ1
  obtain ⟨P, hP, hθ⟩ := exists_two_angle_sub_eq h h₁ h₂
  refine ⟨P, hP, ?_⟩
  rw [inv_add_inv_eq h hP, hγ, hθ, sin_pi_div_two, mul_one]

/-- (3) P が辺 CD 上を動くとき，1/AP² + 1/BP² の最大値は 1/18 + √13/36。 -/
theorem part3 {A B C D : Plane} (h : Setting A B C D) :
    IsGreatest ((fun P ↦ 1 / dist A P ^ 2 + 1 / dist B P ^ 2) '' segment ℝ C D)
      (1 / 18 + √13 / 36) := by
  obtain ⟨P, hP, hmax⟩ := exists_eq_max h
  exact ⟨⟨P, hP, hmax⟩, by rintro _ ⟨Q, hQ, rfl⟩; exact le_max h hQ⟩

namespace Alt.AMGM

/-- DP→ = s AB→ のとき，z = 16s² - 16s + 17（AP² と BP² の平均）とおくと
AP² ⋅ BP² = z² - 16z + 208 だから 1/AP² + 1/BP² = 2z/(z² - 16z + 208) = 2/(z + 208/z - 16)。 -/
theorem inv_add_inv_eq (s : ℝ) {z : ℝ} (hz : z = 16 * s ^ 2 - 16 * s + 17) :
    1 / (9 + 16 * s ^ 2) + 1 / (9 + 16 * (1 - s) ^ 2) = 2 / (z + 208 / z - 16) := by
  have hz0 : 0 < z := by nlinarith [sq_nonneg (2 * s - 1)]
  have hd : 0 < z + 208 / z - 16 := by
    rw [add_div' _ _ _ hz0.ne', sub_pos, lt_div_iff₀ hz0]
    nlinarith [sq_nonneg (z - 8)]
  rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) hd.ne',
    add_div' _ _ _ hz0.ne', div_sub' hz0.ne', mul_div_assoc', div_eq_iff hz0.ne', hz]
  ring

/-- 相加平均と相乗平均の関係：z > 0 のとき z + 208/z ≥ 2√208 = 8√13。 -/
theorem le_add_div {z : ℝ} (hz : 0 < z) : 8 * √13 ≤ z + 208 / z := by
  have h208 : √208 = 4 * √13 := by
    rw [show (208 : ℝ) = 4 ^ 2 * 13 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  linarith [NyushiMath.two_mul_sqrt_le_add_div (c := 208) (by norm_num) hz]

/-- 相加平均と相乗平均の関係で等号が成り立つ（z = 4√13 となる）P がある：DP→ = s₀ AB→，
s₀ = (2 + √(4√13 - 13))/4 とすると AP² = 9 + (2 + √(4√13 - 13))²，BP² = 9 + (2 - √(4√13 - 13))²
で 1/AP² + 1/BP² = 1/18 + √13/36。 -/
theorem exists_eq_max {A B C D : Plane} (h : Setting A B C D) :
    ∃ P ∈ segment ℝ C D, 1 / dist A P ^ 2 + 1 / dist B P ^ 2 = 1 / 18 + √13 / 36 := by
  obtain ⟨-, -, -, hC0, hC1⟩ := coords_of_setting h
  set r := √13 with hr_def
  have hr : r ^ 2 = 13 := sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := sqrt_nonneg 13
  have hr1 : 13 / 4 ≤ r := by nlinarith
  have hr2 : r ≤ 17 / 4 := by nlinarith
  set x := √(4 * r - 13) with hx_def
  have hx : x ^ 2 = 4 * r - 13 := sq_sqrt (by linarith)
  have hx0 : 0 ≤ x := sqrt_nonneg _
  have hx2 : x ≤ 2 := by nlinarith
  set s₀ := (2 + x) / 4 with hs₀
  refine ⟨s₀ • C + (1 - s₀) • D, ⟨s₀, 1 - s₀, by positivity, by linarith, by ring, rfl⟩, ?_⟩
  obtain ⟨hAP, hBP⟩ := dist_sq_AP_BP h (P := s₀ • C + (1 - s₀) • D) (s := s₀)
    (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC0]; ring)
    (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hC1]; ring)
  rw [hAP, hBP, div_add_div _ _ (by positivity) (by positivity), div_eq_iff (by positivity)]
  linear_combination (2 - (2 + r) * (4 * r - 3 + x ^ 2) / 36) * hx + (8 - 4 * r) / 9 * hr

/-- (3) 別解（相加平均と相乗平均の関係）：P が辺 CD 上を動くとき，1/AP² + 1/BP² の最大値は
1/18 + √13/36。 -/
theorem part3 {A B C D : Plane} (h : Setting A B C D) :
    IsGreatest ((fun P ↦ 1 / dist A P ^ 2 + 1 / dist B P ^ 2) '' segment ℝ C D)
      (1 / 18 + √13 / 36) := by
  obtain ⟨P, hP, hmax⟩ := exists_eq_max h
  refine ⟨⟨P, hP, hmax⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨s, -, h0, h1⟩ := coords_of_mem_segment h hQ
  obtain ⟨hA, hB⟩ := dist_sq_AP_BP h h0 h1
  set z := 16 * s ^ 2 - 16 * s + 17 with hz
  have hz0 : 0 < z := by nlinarith [sq_nonneg (2 * s - 1)]
  have h13 : 2 < √13 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only
  rw [hA, hB, inv_add_inv_eq s hz]
  -- z + 208/z - 16 ≥ 8√13 - 16 > 0
  calc 2 / (z + 208 / z - 16) ≤ 2 / (8 * √13 - 16) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [le_add_div hz0])
    _ = 1 / 18 + √13 / 36 := by
        rw [div_eq_iff (by linarith)]
        linear_combination (-2 / 9) * sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)

end Alt.AMGM

end NyushiMath.YNU.Y2025.LateHumanities.Problem04
