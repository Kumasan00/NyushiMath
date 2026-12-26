module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Circle
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 神戸大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem03

open EuclideanGeometry MeasureTheory Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 三角形 ABC の条件：AB = AC = 1，∠CAB = 2θ。 -/
def IsTriangle (θ : ℝ) (A B C : Plane) : Prop :=
  dist A B = 1 ∧ dist A C = 1 ∧ ∠ C A B = 2 * θ

/-- 円 ω は三角形 ABC の内接円：3辺 AB，BC，CA のそれぞれに，その辺上の点で接する（辺を含む
直線との共有点がただ1つで，それが辺上にある）。 -/
def IsIncircle (A B C : Plane) (ω : Sphere Plane) : Prop :=
  (∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Plane) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Plane) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Plane) ∩ ω = {Q})

/-- 三角形 ABC の面積 S₁。 -/
noncomputable def S₁ (A B C : Plane) : ℝ := (volume (convexHull ℝ {A, B, C})).toReal

/-- 円 ω の面積 S₂（ω で囲まれた円板の面積）。 -/
noncomputable def S₂ (ω : Sphere Plane) : ℝ :=
  (volume (Metric.closedBall ω.center ω.radius)).toReal

/-- 0 < θ < π/2 の各 θ に対して，AB = AC = 1，∠CAB = 2θ である三角形 ABC が存在する。 -/
theorem exists_isTriangle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    ∃ A B C : Plane, IsTriangle θ A B C := by
  -- 2辺の長さが 1，その間の角が 2θ（0 < 2θ < π）の三角形
  obtain ⟨A, B, C, hB, hC, hA⟩ := NyushiMath.exists_dist_dist_angle (E := Plane) (by simp)
    one_pos one_pos (θ := 2 * θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  exact ⟨A, B, C, hB, hC, by rw [EuclideanGeometry.angle_comm, hA]⟩

open RealInnerProductSpace

/-- 0 < θ < π/2 のとき sin θ > 0，cos θ > 0。 -/
theorem sin_pos_cos_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) : 0 < sin θ ∧ 0 < cos θ :=
  ⟨sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩⟩

/-- 0 < θ < π/2 のとき，AB = AC = 1，∠CAB = 2θ（0 < 2θ < π）の3点 A，B，C は一直線上にない。 -/
theorem affineIndependent_of_isTriangle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) : AffineIndependent ℝ ![A, B, C] := by
  have hs : ({A, B, C} : Set Plane) = {C, A, B} := by
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [affineIndependent_iff_not_collinear_set, hs,
    NyushiMath.collinear_iff_angle (dist_pos.1 (by rw [dist_comm, h.2.1]; exact one_pos))
      (dist_pos.1 (by rw [dist_comm, h.1]; exact one_pos)), h.2.2]
  rintro (h | h)
  · linarith [hθ.1]
  · linarith [hθ.2]

/-- 0 < θ < π/2 のとき，AB = AC = 1，∠CAB = 2θ である三角形 ABC には内接円が存在する。 -/
theorem exists_isIncircle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) : ∃ ω, IsIncircle A B C ω :=
  NyushiMath.exists_incircle (affineIndependent_of_isTriangle hθ h)

/-- 内接円の半径は 0 以上（中心と接点の距離）。 -/
theorem radius_nonneg_of_isIncircle {A B C : Plane} {ω : Sphere Plane}
    (hω : IsIncircle A B C ω) : 0 ≤ ω.radius := by
  obtain ⟨t, -, hd, -⟩ :=
    (NyushiMath.exists_mem_segment_inter_eq_singleton_iff _).1 hω.1
  exact hd ▸ dist_nonneg

/-- 余弦定理より BC² = 1² + 1² - 2 cos 2θ = 4 sin² θ だから，BC = 2 sin θ。 -/
theorem dist_BC {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane} (h : IsTriangle θ A B C) :
    dist B C = 2 * sin θ := by
  have hl := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B A C
  rw [dist_comm B A, h.1, dist_comm C A, h.2.1, angle_comm, h.2.2, cos_two_mul] at hl
  obtain ⟨hs, -⟩ := sin_pos_cos_pos hθ
  refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  linear_combination hl - 4 * sin_sq_add_cos_sq θ

/-- S₁ = (1/2) AB・AC sin ∠CAB = (1/2) sin 2θ = sin θ cos θ。 -/
theorem S₁_eq {θ : ℝ} {A B C : Plane} (h : IsTriangle θ A B C) : S₁ A B C = sin θ * cos θ := by
  rw [S₁, NyushiMath.area_triangle_sin, h.1, h.2.1, angle_comm, h.2.2, sin_two_mul]
  ring

/-- 内接円の半径は r = 2S₁/(AB + BC + CA) = 2 sin θ cos θ/(2 + 2 sin θ) = sin θ cos θ/(1 + sin θ)。 -/
theorem radius_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) {ω : Sphere Plane} (hω : IsIncircle A B C ω) :
    ω.radius = sin θ * cos θ / (1 + sin θ) := by
  obtain ⟨hs, -⟩ := sin_pos_cos_pos hθ
  rw [NyushiMath.inradius_eq_area (affineIndependent_of_isTriangle hθ h) ω hω.1 hω.2.1 hω.2.2,
    ← S₁, S₁_eq h, h.1, dist_BC hθ h, dist_comm C A, h.2.1]
  field_simp
  ring

/-- (1) S₁ = sin θ cos θ，S₂ = π(sin θ cos θ/(1 + sin θ))²。 -/
theorem part1 {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane} (h : IsTriangle θ A B C) :
    S₁ A B C = sin θ * cos θ ∧
      ∀ ω, IsIncircle A B C ω → S₂ ω = π * (sin θ * cos θ / (1 + sin θ)) ^ 2 := by
  refine ⟨S₁_eq h, fun ω hω ↦ ?_⟩
  rw [S₂, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (radius_nonneg_of_isIncircle hω), ENNReal.toReal_ofReal pi_pos.le,
    radius_eq hθ h hω]
  ring

/-- (2) の対象：0 < θ < π/2 の範囲で θ を動かしたときの S₂/S₁ の値全体。 -/
def ratios : Set ℝ :=
  {x | ∃ θ ∈ Set.Ioo 0 (π / 2), ∃ A B C ω,
    IsTriangle θ A B C ∧ IsIncircle A B C ω ∧ x = S₂ ω / S₁ A B C}

/-- (2) の対象：S₂/S₁ が最大となる θ 全体（0 < θ < π/2 で，その θ に対する三角形 ABC と内接円 ω
での S₂/S₁ の値が (2) の値全体の最大値になる θ）。 -/
def maximizers : Set ℝ :=
  {θ | θ ∈ Set.Ioo 0 (π / 2) ∧ ∃ A B C ω,
    IsTriangle θ A B C ∧ IsIncircle A B C ω ∧ IsGreatest ratios (S₂ ω / S₁ A B C)}

/-- (1) より S₂/S₁ = π sin θ cos θ/(1 + sin θ)²。 -/
theorem ratio_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane} (h : IsTriangle θ A B C)
    {ω : Sphere Plane} (hω : IsIncircle A B C ω) :
    S₂ ω / S₁ A B C = π * (sin θ * cos θ / (1 + sin θ) ^ 2) := by
  obtain ⟨hS₁, hS₂⟩ := part1 hθ h
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  have hsk : sin θ * cos θ ≠ 0 := by positivity
  have hs1 : 1 + sin θ ≠ 0 := by positivity
  rw [hS₁, hS₂ ω hω, div_eq_iff hsk]
  field_simp

/-- S₂/S₁ の値全体は，0 < θ < π/2 での π sin θ cos θ/(1 + sin θ)² の値全体。 -/
theorem mem_ratios_iff (x : ℝ) :
    x ∈ ratios ↔ ∃ θ ∈ Set.Ioo 0 (π / 2), x = π * (sin θ * cos θ / (1 + sin θ) ^ 2) := by
  constructor
  · rintro ⟨θ, hθ, A, B, C, ω, h, hω, rfl⟩
    exact ⟨θ, hθ, ratio_eq hθ h hω⟩
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨A, B, C, h⟩ := exists_isTriangle hθ
    obtain ⟨ω, hω⟩ := exists_isIncircle hθ h
    exact ⟨θ, hθ, A, B, C, ω, h, hω, (ratio_eq hθ h hω).symm⟩

/-- θ = π/6 のとき sin θ cos θ/(1 + sin θ)² = √3/9。 -/
theorem ratio_pi_div_six : sin (π / 6) * cos (π / 6) / (1 + sin (π / 6)) ^ 2 = √3 / 9 := by
  rw [sin_pi_div_six, cos_pi_div_six]
  ring

/-- f(θ) = sin θ cos θ/(1 + sin θ)² の導関数は，t = sin θ として f'(θ) = (1 - 2t)/(1 + t)²
（1 + sin θ ≠ 0 のとき）。 -/
theorem hasDerivAt_ratio {θ : ℝ} (hθ : 1 + sin θ ≠ 0) :
    HasDerivAt (fun θ ↦ sin θ * cos θ / (1 + sin θ) ^ 2)
      ((1 - 2 * sin θ) / (1 + sin θ) ^ 2) θ := by
  have h := ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).div
    (((hasDerivAt_sin θ).const_add 1).pow 2) (pow_ne_zero 2 hθ)
  convert h using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
  field_simp
  -- 分子は (cos² θ - sin² θ)(1 + t)² - 2 sin θ cos² θ (1 + t) = (1 + t)²(1 - 2t)
  linear_combination (sin θ ^ 2 - 1) * sin_sq_add_cos_sq θ

/-- 0 ≤ θ ≤ π/2 のとき 1 + sin θ > 0。 -/
theorem one_add_sin_pos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) : 0 < 1 + sin θ := by
  have := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  linarith

/-- 0 < θ < π/6 では t = sin θ < 1/2 なので f'(θ) > 0：f は 0 ≤ θ ≤ π/6 で増加。 -/
theorem strictMonoOn_ratio :
    StrictMonoOn (fun θ ↦ sin θ * cos θ / (1 + sin θ) ^ 2) (Set.Icc 0 (π / 6)) := by
  have hsub {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 6)) : θ ∈ Set.Icc 0 (π / 2) :=
    ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun θ hθ ↦ (hasDerivAt_ratio (one_add_sin_pos (hsub hθ)).ne').continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hasDerivAt_ratio (one_add_sin_pos
      (hsub (interior_subset hθ))).ne').hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hs : sin θ < 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, pi_pos]) (by linarith [pi_pos])
      hθ.2
  have := one_add_sin_pos (hsub (Set.Ioo_subset_Icc_self hθ))
  exact div_pos (by linarith) (by positivity)

/-- π/6 < θ < π/2 では t = sin θ > 1/2 なので f'(θ) < 0：f は π/6 ≤ θ ≤ π/2 で減少。 -/
theorem strictAntiOn_ratio :
    StrictAntiOn (fun θ ↦ sin θ * cos θ / (1 + sin θ) ^ 2) (Set.Icc (π / 6) (π / 2)) := by
  have hsub {θ : ℝ} (hθ : θ ∈ Set.Icc (π / 6) (π / 2)) : θ ∈ Set.Icc 0 (π / 2) :=
    ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (fun θ hθ ↦ (hasDerivAt_ratio (one_add_sin_pos (hsub hθ)).ne').continuousAt.continuousWithinAt)
    (fun θ hθ ↦ (hasDerivAt_ratio (one_add_sin_pos
      (hsub (interior_subset hθ))).ne').hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hs : 1 / 2 < sin θ := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hθ.2.le hθ.1
  have := one_add_sin_pos (hsub (Set.Ioo_subset_Icc_self hθ))
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- 増減表より，0 < θ < π/2，θ ≠ π/6 のとき sin θ cos θ/(1 + sin θ)² < √3/9（θ = π/6 での値）。 -/
theorem ratio_lt {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) (hne : θ ≠ π / 6) :
    sin θ * cos θ / (1 + sin θ) ^ 2 < √3 / 9 := by
  rw [← ratio_pi_div_six]
  exact NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc strictMonoOn_ratio strictAntiOn_ratio
    ⟨by positivity, by linarith [pi_pos]⟩ (Set.Ioo_subset_Icc_self hθ) hne

/-- 0 < θ < π/2 のとき sin θ cos θ/(1 + sin θ)² ≤ √3/9。 -/
theorem ratio_le {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    sin θ * cos θ / (1 + sin θ) ^ 2 ≤ √3 / 9 := by
  rcases eq_or_ne θ (π / 6) with rfl | hne
  · exact ratio_pi_div_six.le
  · exact (ratio_lt hθ hne).le

/-- (2) S₂/S₁ の最大値は √3π/9 で，最大となる θ はただ1つで θ = π/6。 -/
theorem part2 : IsGreatest ratios (√3 * π / 9) ∧ maximizers = {π / 6} := by
  have h6 : π / 6 ∈ Set.Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have hmax : IsGreatest ratios (√3 * π / 9) := by
    refine ⟨(mem_ratios_iff _).2 ⟨π / 6, h6, ?_⟩, fun x hx ↦ ?_⟩
    · rw [ratio_pi_div_six]
      ring
    · obtain ⟨θ, hθ, rfl⟩ := (mem_ratios_iff _).1 hx
      have := mul_le_mul_of_nonneg_left (ratio_le hθ) pi_pos.le
      linarith
  refine ⟨hmax, Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨A, B, C, h⟩ := exists_isTriangle h6
    obtain ⟨ω, hω⟩ := exists_isIncircle h6 h
    refine ⟨h6, A, B, C, ω, h, hω, ?_⟩
    rw [ratio_eq h6 h hω, ratio_pi_div_six, show π * (√3 / 9) = √3 * π / 9 by ring]
    exact hmax
  · rintro θ ⟨hθ, A, B, C, ω, h, hω, hg⟩
    have he := hg.unique hmax
    rw [ratio_eq hθ h hω] at he
    by_contra hne
    have := mul_lt_mul_of_pos_left (ratio_lt hθ hne) pi_pos
    linarith

namespace Alt.Factorization

/-- t = sin θ として，3(1 + t)⁴ - 81t²(1 - t²) = 3(1 + t)(2t - 1)²(7t + 1)。 -/
theorem factor (t : ℝ) :
    3 * (1 + t) ^ 4 - 81 * t ^ 2 * (1 - t ^ 2) = 3 * (1 + t) * (2 * t - 1) ^ 2 * (7 * t + 1) := by
  ring

/-- cos² θ = 1 - sin² θ より，(√3(1 + sin θ)²)² - (9 sin θ cos θ)² = 3(1 + t)(2t - 1)²(7t + 1)
（t = sin θ）。 -/
theorem sq_sub_sq {θ : ℝ} :
    (√3 * (1 + sin θ) ^ 2) ^ 2 - (sin θ * cos θ * 9) ^ 2 =
      3 * (1 + sin θ) * (2 * sin θ - 1) ^ 2 * (7 * sin θ + 1) := by
  rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linear_combination (-81 * sin θ ^ 2) * sin_sq_add_cos_sq θ + factor (sin θ)

/-- 0 < θ < π/2 のとき sin θ cos θ/(1 + sin θ)² ≤ √3/9：両辺は正で，2乗の差が
3(1 + t)(2t - 1)²(7t + 1) ≥ 0 となる。 -/
theorem ratio_le {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    sin θ * cos θ / (1 + sin θ) ^ 2 ≤ √3 / 9 := by
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  rw [div_le_div_iff₀ (by positivity) (by norm_num),
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, ← sub_nonneg, sq_sub_sq]
  positivity

/-- 0 < θ < π/2 で sin θ cos θ/(1 + sin θ)² = √3/9 となるのは，(2t - 1)² = 0 すなわち
sin θ = 1/2 のときで，θ = π/6。 -/
theorem eq_pi_div_six {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    (h : sin θ * cos θ / (1 + sin θ) ^ 2 = √3 / 9) : θ = π / 6 := by
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  rw [div_eq_div_iff (by positivity) (by norm_num)] at h
  have h0 : 3 * (1 + sin θ) * (2 * sin θ - 1) ^ 2 * (7 * sin θ + 1) = 0 := by
    rw [← sq_sub_sq, h]
    ring
  have h1 : 3 * (1 + sin θ) * (7 * sin θ + 1) ≠ 0 := by positivity
  have h2 : (2 * sin θ - 1) ^ 2 = 0 := by
    have : 3 * (1 + sin θ) * (7 * sin θ + 1) * (2 * sin θ - 1) ^ 2 = 0 := by
      linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left h1
  have hs2 : sin θ = sin (π / 6) := by
    rw [sin_pi_div_six]
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h2]
  exact injOn_sin ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hs2

/-- (2) 別解（因数分解）：S₂/S₁ の最大値は √3π/9 で，最大となる θ はただ1つで θ = π/6。 -/
theorem part2 : IsGreatest ratios (√3 * π / 9) ∧ maximizers = {π / 6} := by
  have h6 : π / 6 ∈ Set.Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have hmax : IsGreatest ratios (√3 * π / 9) := by
    refine ⟨(mem_ratios_iff _).2 ⟨π / 6, h6, ?_⟩, fun x hx ↦ ?_⟩
    · rw [ratio_pi_div_six]
      ring
    · obtain ⟨θ, hθ, rfl⟩ := (mem_ratios_iff _).1 hx
      have := mul_le_mul_of_nonneg_left (ratio_le hθ) pi_pos.le
      linarith
  refine ⟨hmax, Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨A, B, C, h⟩ := exists_isTriangle h6
    obtain ⟨ω, hω⟩ := exists_isIncircle h6 h
    refine ⟨h6, A, B, C, ω, h, hω, ?_⟩
    rw [ratio_eq h6 h hω, ratio_pi_div_six, show π * (√3 / 9) = √3 * π / 9 by ring]
    exact hmax
  · rintro θ ⟨hθ, A, B, C, ω, h, hω, hg⟩
    have he := hg.unique hmax
    rw [ratio_eq hθ h hω] at he
    exact eq_pi_div_six hθ (mul_left_cancel₀ pi_pos.ne' (he.trans (by ring)))

end Alt.Factorization

namespace Alt.Vector

/-- 三角形 ABC で |AB→| = |AC→| = 1，AB→・AC→ = cos 2θ。 -/
theorem norm_inner_of_isTriangle {θ : ℝ} {A B C : Plane} (h : IsTriangle θ A B C) :
    ‖B - A‖ = 1 ∧ ‖C - A‖ = 1 ∧ ⟪B - A, C - A⟫ = cos (2 * θ) := by
  obtain ⟨hB, hC, hθ⟩ := h
  have hB' : ‖B - A‖ = 1 := by rw [← dist_eq_norm, dist_comm, hB]
  have hC' : ‖C - A‖ = 1 := by rw [← dist_eq_norm, dist_comm, hC]
  refine ⟨hB', hC', ?_⟩
  rw [NyushiMath.inner_sub_sub_eq_dist_mul_cos, hB, hC, angle_comm, hθ, one_mul, one_mul]

/-- |u→| = |v→| = 1，u→・v→ = c のとき，u→・(au→ + bv→) = a + bc。 -/
theorem inner_left_smul_add_smul {u v : Plane} {c : ℝ} (hu : ‖u‖ = 1)
    (huv : ⟪u, v⟫ = c) (a b : ℝ) : ⟪u, a • u + b • v⟫ = a + b * c := by
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, huv]
  ring

/-- |u→| = |v→| = 1，u→・v→ = c のとき，v→・(au→ + bv→) = ac + b。 -/
theorem inner_right_smul_add_smul {u v : Plane} {c : ℝ} (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = c) (a b : ℝ) : ⟪v, a • u + b • v⟫ = a * c + b := by
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
    real_inner_comm u v, huv]
  ring

/-- |u→| = |v→| = 1，u→・v→ = c のとき，|au→ + bv→|² = a² + 2abc + b²。 -/
theorem norm_smul_add_smul_sq {u v : Plane} {c : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = c) (a b : ℝ) : ‖a • u + b • v‖ ^ 2 = a ^ 2 + 2 * a * b * c + b ^ 2 := by
  rw [NyushiMath.norm_smul_add_smul_sq, hu, hv, huv]
  ring

/-- AB→，AC→ は1次独立なので，平面上の任意の点 O について AO→ = xAB→ + yAC→ と書ける。 -/
theorem exists_vsub_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) (O : Plane) : ∃ x y : ℝ, O - A = x • (B - A) + y • (C - A) := by
  have hi := NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub.1
    (affineIndependent_of_isTriangle hθ h)
  obtain ⟨x, y, hxy⟩ := NyushiMath.exists_eq_add_of_coplanar
    (coplanar_of_finrank_eq_two {A, B, C, O} finrank_euclideanSpace_fin) hi
  exact ⟨x, y, hxy⟩

/-- 辺 AB との接点 I：AO→ = xAB→ + yAC→ のとき，OI ⊥ AB から AI→ = (x + y cos 2θ)AB→ で，
I は辺 AB 上なので 0 ≤ x + y cos 2θ ≤ 1。また r² = OI² = y²(1 - cos² 2θ)。 -/
theorem tangent_AB {θ : ℝ} {A B C : Plane} (h : IsTriangle θ A B C) {ω : Sphere Plane}
    {x y : ℝ} (hO : ω.center - A = x • (B - A) + y • (C - A))
    (hAB : ∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Plane) ∩ ω = {Q}) :
    x + y * cos (2 * θ) ∈ Set.Icc 0 1 ∧ ω.radius ^ 2 = y ^ 2 * (1 - cos (2 * θ) ^ 2) := by
  obtain ⟨hu, hv, huv⟩ := norm_inner_of_isTriangle h
  obtain ⟨t, ht, hd, hp⟩ :=
    (NyushiMath.exists_mem_segment_inter_eq_singleton_iff _).1 hAB
  have hQ : AffineMap.lineMap A B t - ω.center = (t - x) • (B - A) + (-y) • (C - A) := by
    have : ω.center = A + (x • (B - A) + y • (C - A)) := by rw [← hO]; abel
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, this]
    module
  rw [hQ, inner_left_smul_add_smul hu huv] at hp
  rw [dist_eq_norm, hQ] at hd
  have ht' : t = x + y * cos (2 * θ) := by linarith
  subst ht'
  refine ⟨ht, ?_⟩
  rw [← hd, norm_smul_add_smul_sq hu hv huv]
  ring

/-- 辺 CA との接点 J：AO→ = xAB→ + yAC→ のとき，OJ ⊥ CA から AJ→ = (y + x cos 2θ)AC→ で，
J は辺 CA 上なので 0 ≤ y + x cos 2θ ≤ 1。また r² = OJ² = x²(1 - cos² 2θ)。 -/
theorem tangent_CA {θ : ℝ} {A B C : Plane} (h : IsTriangle θ A B C) {ω : Sphere Plane}
    {x y : ℝ} (hO : ω.center - A = x • (B - A) + y • (C - A))
    (hCA : ∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Plane) ∩ ω = {Q}) :
    y + x * cos (2 * θ) ∈ Set.Icc 0 1 ∧ ω.radius ^ 2 = x ^ 2 * (1 - cos (2 * θ) ^ 2) := by
  obtain ⟨hu, hv, huv⟩ := norm_inner_of_isTriangle h
  obtain ⟨t, ht, hd, hp⟩ :=
    (NyushiMath.exists_mem_segment_inter_eq_singleton_iff _).1 hCA
  have hQ : AffineMap.lineMap C A t - ω.center = (-x) • (B - A) + (1 - t - y) • (C - A) := by
    have : ω.center = A + (x • (B - A) + y • (C - A)) := by rw [← hO]; abel
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, this]
    module
  rw [← neg_sub C A, inner_neg_left, hQ, inner_right_smul_add_smul hv huv] at hp
  rw [dist_eq_norm, hQ] at hd
  have ht' : 1 - t = y + x * cos (2 * θ) := by linarith
  refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  rw [← hd, norm_smul_add_smul_sq hu hv huv]
  rw [show 1 - t - y = x * cos (2 * θ) by linarith]
  ring

/-- 辺 BC との接点：AO→ = xAB→ + yAC→ のとき，接点を P とすると OP ⊥ BC から
r² = OP² = (1 - x - y)²(1 + cos 2θ)/2。 -/
theorem tangent_BC {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane} (h : IsTriangle θ A B C)
    {ω : Sphere Plane} {x y : ℝ} (hO : ω.center - A = x • (B - A) + y • (C - A))
    (hBC : ∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Plane) ∩ ω = {Q}) :
    ω.radius ^ 2 = (1 - x - y) ^ 2 * (1 + cos (2 * θ)) / 2 := by
  obtain ⟨hu, hv, huv⟩ := norm_inner_of_isTriangle h
  obtain ⟨hs, -⟩ := sin_pos_cos_pos hθ
  obtain ⟨t, -, hd, hp⟩ :=
    (NyushiMath.exists_mem_segment_inter_eq_singleton_iff _).1 hBC
  have hQ : AffineMap.lineMap B C t - ω.center = (1 - t - x) • (B - A) + (t - y) • (C - A) := by
    have : ω.center = A + (x • (B - A) + y • (C - A)) := by rw [← hO]; abel
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, this]
    module
  rw [hQ, ← sub_sub_sub_cancel_right C B A, inner_sub_left,
    inner_left_smul_add_smul hu huv, inner_right_smul_add_smul hv huv] at hp
  rw [dist_eq_norm, hQ] at hd
  -- 1 - cos 2θ = 2 sin² θ > 0 で割って，2t = 1 - x + y
  have hc : 0 < 1 - cos (2 * θ) := by rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq θ]
  have ht : (2 * t - 1 + x - y) * (1 - cos (2 * θ)) = 0 := by linear_combination hp
  have ht' := (mul_eq_zero.1 ht).resolve_right hc.ne'
  rw [← hd, norm_smul_add_smul_sq hu hv huv, show t = (1 - x + y) / 2 by linarith]
  ring

/-- 内接円の中心 O は A と辺 BC の中点 H を結ぶ直線上にある（AB = AC による）：
AO→ = x(AB→ + AC→) で，接点 I が辺 AB 上にあることから 0 ≤ x，x(1 + cos 2θ) ≤ 1。 -/
theorem center_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane} (h : IsTriangle θ A B C)
    {ω : Sphere Plane} (hω : IsIncircle A B C ω) {x y : ℝ}
    (hO : ω.center - A = x • (B - A) + y • (C - A)) :
    y = x ∧ 0 ≤ x ∧ x * (1 + cos (2 * θ)) ≤ 1 := by
  obtain ⟨hAB, hBC, hCA⟩ := hω
  obtain ⟨⟨h₁l, h₁u⟩, h₁⟩ := tangent_AB h hO hAB
  obtain ⟨⟨h₂l, h₂u⟩, h₂⟩ := tangent_CA h hO hCA
  have h₃ := tangent_BC hθ h hO hBC
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  have hsk := sin_sq_add_cos_sq θ
  rw [cos_two_mul] at h₁l h₁u h₁ h₂l h₂u h₂ h₃ ⊢
  -- AB，CA への距離が等しいことから x² = y²
  have hxy : (y - x) * (y + x) = 0 := by
    have hpos : 0 < 1 - (2 * cos θ ^ 2 - 1) ^ 2 := by
      nlinarith [mul_pos (mul_pos hs hs) (mul_pos hk hk)]
    have : (y ^ 2 - x ^ 2) * (1 - (2 * cos θ ^ 2 - 1) ^ 2) = 0 := by linear_combination h₂ - h₁
    linear_combination (mul_eq_zero.1 this).resolve_right hpos.ne'
  rcases mul_eq_zero.1 hxy with hxy | hxy
  · have hy : y = x := by linarith
    subst hy
    refine ⟨rfl, ?_, by nlinarith⟩
    nlinarith
  · -- y = -x とすると，接点が辺上にあることから x = y = 0 となり，BC への距離と矛盾する
    exfalso
    have hy : y = -x := by linarith
    subst hy
    have hx₁ : 0 ≤ x * (2 * sin θ ^ 2) := by linear_combination h₁l - 2 * x * hsk
    have hx₂ : x * (2 * sin θ ^ 2) ≤ 0 := by linear_combination h₂l + 2 * x * hsk
    have hx : x = 0 := by
      have := le_antisymm hx₂ hx₁
      have hs2 : 2 * sin θ ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.1 this).resolve_right hs2
    subst hx
    nlinarith

/-- AO = 2x cos θ として OI = AO sin θ：内接円の半径は r = 2x sin θ cos θ。 -/
theorem radius_eq_AO_mul_sin {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) {ω : Sphere Plane} (hω : IsIncircle A B C ω) {x : ℝ}
    (hO : ω.center - A = x • (B - A) + x • (C - A)) :
    ω.radius = 2 * x * cos θ * sin θ := by
  obtain ⟨-, hx, -⟩ := center_eq hθ h hω hO
  obtain ⟨-, h₁⟩ := tangent_AB h hO hω.1
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  rw [← pow_left_inj₀ (radius_nonneg_of_isIncircle hω) (by positivity) two_ne_zero, h₁,
    cos_two_mul]
  linear_combination (-4 * x ^ 2 * cos θ ^ 2) * sin_sq_add_cos_sq θ

/-- AH = cos θ，AO = 2x cos θ として r = OH = AH - AO = cos θ - 2x cos θ（O は線分 AH 上にある）。 -/
theorem radius_eq_AH_sub_AO {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) {ω : Sphere Plane} (hω : IsIncircle A B C ω) {x : ℝ}
    (hO : ω.center - A = x • (B - A) + x • (C - A)) :
    ω.radius = cos θ - 2 * x * cos θ := by
  obtain ⟨-, hx, hx₁⟩ := center_eq hθ h hω hO
  have h₃ := tangent_BC hθ h hO hω.2.1
  have hr := radius_eq_AO_mul_sin hθ h hω hO
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  have hsk := sin_sq_add_cos_sq θ
  rw [cos_two_mul] at h₃ hx₁
  -- r² = (1 - 2x)² cos² θ
  have hsq : ω.radius ^ 2 = ((1 - 2 * x) * cos θ) ^ 2 := by rw [h₃]; ring
  rcases le_or_gt (2 * x) 1 with h2 | h2
  · rw [pow_left_inj₀ (radius_nonneg_of_isIncircle hω)
      (mul_nonneg (by linarith) hk.le) two_ne_zero] at hsq
    rw [hsq]
    ring
  · -- O が線分 AH の延長上にあるとすると，2x sin θ = 2x - 1 で，接点 I が辺 AB 上にないことになる
    exfalso
    rw [hr] at hsq
    have h' : (2 * x * sin θ - (2 * x - 1)) * (2 * x * sin θ + (2 * x - 1)) = 0 := by
      have hk2 : cos θ ^ 2 ≠ 0 := by positivity
      have : (2 * x * sin θ - (2 * x - 1)) * (2 * x * sin θ + (2 * x - 1)) * cos θ ^ 2 = 0 := by
        linear_combination hsq
      exact (mul_eq_zero.1 this).resolve_right hk2
    have hpos : 0 < 2 * x * sin θ + (2 * x - 1) := by
      have : 0 < 2 * x * sin θ := by positivity
      linarith
    have he := (mul_eq_zero.1 h').resolve_right hpos.ne'
    -- x(1 + cos 2θ) = 2x cos² θ = 2x(1 - sin θ)(1 + sin θ) = 1 + sin θ > 1
    nlinarith

/-- r = (cos θ - r) sin θ を解いて，内接円の半径は r = sin θ cos θ/(1 + sin θ)。 -/
theorem radius_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane}
    (h : IsTriangle θ A B C) {ω : Sphere Plane} (hω : IsIncircle A B C ω) :
    ω.radius = sin θ * cos θ / (1 + sin θ) := by
  obtain ⟨x, y, hO⟩ := exists_vsub_eq hθ h ω.center
  obtain ⟨rfl, -, -⟩ := center_eq hθ h hω hO
  have h₁ := radius_eq_AO_mul_sin hθ h hω hO
  have h₂ := radius_eq_AH_sub_AO hθ h hω hO
  obtain ⟨hs, -⟩ := sin_pos_cos_pos hθ
  -- r = (cos θ - r) sin θ
  have hr : ω.radius = (cos θ - ω.radius) * sin θ := by linear_combination h₁ + sin θ * h₂
  rw [eq_div_iff (by positivity)]
  linear_combination hr

/-- (1) 別解（ベクトル）：S₁ = sin θ cos θ，S₂ = π(sin θ cos θ/(1 + sin θ))²。内接円の中心を
AO→ = xAB→ + yAC→ とおき，3辺との接点の条件から x，y と半径を求める。 -/
theorem part1 {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) {A B C : Plane} (h : IsTriangle θ A B C) :
    S₁ A B C = sin θ * cos θ ∧
      ∀ ω, IsIncircle A B C ω → S₂ ω = π * (sin θ * cos θ / (1 + sin θ)) ^ 2 := by
  refine ⟨S₁_eq h, fun ω hω ↦ ?_⟩
  rw [S₂, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (radius_nonneg_of_isIncircle hω), ENNReal.toReal_ofReal pi_pos.le,
    radius_eq hθ h hω]
  ring

end Alt.Vector

namespace Alt.AMGM

/-- u = sin θ/(1 + sin θ) とおくと，0 < θ < π/2 で u > 0，1 - 2u = (1 - sin θ)/(1 + sin θ) > 0
であり，(sin θ cos θ/(1 + sin θ)²)² = u · u · (1 - 2u)。 -/
theorem sq_ratio_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    0 < sin θ / (1 + sin θ) ∧ 0 < 1 - 2 * (sin θ / (1 + sin θ)) ∧
      (sin θ * cos θ / (1 + sin θ) ^ 2) ^ 2 =
        sin θ / (1 + sin θ) * (sin θ / (1 + sin θ)) * (1 - 2 * (sin θ / (1 + sin θ))) := by
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  have hs1 : 1 + sin θ ≠ 0 := by positivity
  have hs2 : sin θ < 1 := by nlinarith [sin_sq_add_cos_sq θ]
  have hu : 1 - 2 * (sin θ / (1 + sin θ)) = (1 - sin θ) / (1 + sin θ) := by
    field_simp
    ring
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hu]
    exact div_pos (by linarith) (by positivity)
  · rw [hu]
    field_simp
    linear_combination sin_sq_add_cos_sq θ

/-- 3数 u，u，1 - 2u の相加平均と相乗平均の関係：u > 0，1 - 2u > 0 のとき
u · u · (1 - 2u) ≤ ((u + u + (1 - 2u))/3)³ = 1/27。 -/
theorem mul_mul_le {u : ℝ} (hu : 0 < u) (hu' : 0 < 1 - 2 * u) : u * u * (1 - 2 * u) ≤ 1 / 27 := by
  have h := NyushiMath.mul_mul_le_add_add_div_three_pow hu.le hu.le hu'.le
  rwa [show ((u + u + (1 - 2 * u)) / 3) ^ 3 = 1 / 27 by ring] at h

/-- 3数 u，u，1 - 2u の相加平均と相乗平均の関係の等号は u = 1 - 2u のときに限るので，
u · u · (1 - 2u) = 1/27 なら u = 1/3。 -/
theorem eq_one_third {u : ℝ} (hu : 0 < u) (hu' : 0 < 1 - 2 * u)
    (h : u * u * (1 - 2 * u) = 1 / 27) : u = 1 / 3 := by
  have h₁ := (NyushiMath.prod_eq_sum_div_card_pow_iff Finset.univ_nonempty
    (x := ![u, u, 1 - 2 * u]) (by simp [Fin.forall_fin_succ, hu.le, hu'.le])).1 (by
      simp only [Fin.prod_univ_three, Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [h]
      push_cast
      ring)
  have h₂ : u = 1 - 2 * u := h₁ 0 (Finset.mem_univ _) 2 (Finset.mem_univ _)
  linarith

/-- (√3/9)² = 1/27。 -/
theorem sq_sqrt_three_div_nine : (√3 / 9) ^ 2 = 1 / 27 := by
  rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- 0 < θ < π/2 のとき，(sin θ cos θ/(1 + sin θ)²)² ≤ 1/27 = (√3/9)² より
sin θ cos θ/(1 + sin θ)² ≤ √3/9。 -/
theorem ratio_le {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    sin θ * cos θ / (1 + sin θ) ^ 2 ≤ √3 / 9 := by
  obtain ⟨hs, hk⟩ := sin_pos_cos_pos hθ
  obtain ⟨hu, hu', h⟩ := sq_ratio_eq hθ
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, h, sq_sqrt_three_div_nine]
  exact mul_mul_le hu hu'

/-- 0 < θ < π/2 で sin θ cos θ/(1 + sin θ)² = √3/9 となるのは，u = sin θ/(1 + sin θ) = 1/3
すなわち sin θ = 1/2 のときで，θ = π/6。 -/
theorem eq_pi_div_six {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2))
    (h : sin θ * cos θ / (1 + sin θ) ^ 2 = √3 / 9) : θ = π / 6 := by
  obtain ⟨hs, -⟩ := sin_pos_cos_pos hθ
  obtain ⟨hu, hu', h'⟩ := sq_ratio_eq hθ
  rw [h, sq_sqrt_three_div_nine] at h'
  have h3 := eq_one_third hu hu' h'.symm
  rw [div_eq_div_iff (by positivity) (by norm_num)] at h3
  have hs2 : sin θ = sin (π / 6) := by
    rw [sin_pi_div_six]
    linarith
  exact injOn_sin ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hs2

/-- (2) 別解（相加・相乗平均）：S₂/S₁ の最大値は √3π/9 で，最大となる θ はただ1つで θ = π/6。 -/
theorem part2 : IsGreatest ratios (√3 * π / 9) ∧ maximizers = {π / 6} := by
  have h6 : π / 6 ∈ Set.Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have hmax : IsGreatest ratios (√3 * π / 9) := by
    refine ⟨(mem_ratios_iff _).2 ⟨π / 6, h6, ?_⟩, fun x hx ↦ ?_⟩
    · rw [ratio_pi_div_six]
      ring
    · obtain ⟨θ, hθ, rfl⟩ := (mem_ratios_iff _).1 hx
      have := mul_le_mul_of_nonneg_left (ratio_le hθ) pi_pos.le
      linarith
  refine ⟨hmax, Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨A, B, C, h⟩ := exists_isTriangle h6
    obtain ⟨ω, hω⟩ := exists_isIncircle h6 h
    refine ⟨h6, A, B, C, ω, h, hω, ?_⟩
    rw [ratio_eq h6 h hω, ratio_pi_div_six, show π * (√3 / 9) = √3 * π / 9 by ring]
    exact hmax
  · rintro θ ⟨hθ, A, B, C, ω, h, hω, hg⟩
    have he := hg.unique hmax
    rw [ratio_eq hθ h hω] at he
    exact eq_pi_div_six hθ (mul_left_cancel₀ pi_pos.ne' (he.trans (by ring)))

end Alt.AMGM

end NyushiMath.Kobe.Y2025.LateScience.Problem03
