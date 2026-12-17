module

public import Mathlib

/-!
# 大阪大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem03

open EuclideanGeometry Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(0, 1, 1)。 -/
def A : Space := !₂[0, 1, 1]

/-- 点 P(x, y, 0)。 -/
def P (x y : ℝ) : Space := !₂[x, y, 0]

/-- 点 P の条件：∠OAP = 30° かつ y ≥ 0。 -/
def Cond (x y : ℝ) : Prop := ∠ O A (P x y) = π / 6 ∧ 0 ≤ y

/-- ベクトル AO と AP の内積は 2 - y。 -/
theorem inner_AO_AP (x y : ℝ) : inner ℝ (O -ᵥ A) (P x y -ᵥ A) = 2 - y := by
  simp [O, A, P, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  ring

/-- |AO| = √2。 -/
theorem norm_AO : ‖O -ᵥ A‖ = √2 := by
  simp [O, A, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  norm_num

/-- |AP| = √(x² + (y - 1)² + 1)。 -/
theorem norm_AP (x y : ℝ) : ‖P x y -ᵥ A‖ = √(x ^ 2 + (y - 1) ^ 2 + 1) := by
  simp [P, A, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- cos∠OAP = (2 - y) / (√2 √(x² + (y - 1)² + 1))。 -/
theorem cos_OAP (x y : ℝ) :
    cos (∠ O A (P x y)) = (2 - y) / (√2 * √(x ^ 2 + (y - 1) ^ 2 + 1)) := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, inner_AO_AP, norm_AO, norm_AP]

/-- ∠OAP = 30° かつ y ≥ 0 は，P が楕円 3x² + (y + 1)² = 3 上にあり y ≥ 0 であることと同値。 -/
theorem cond_iff (x y : ℝ) : Cond x y ↔ 3 * x ^ 2 + (y + 1) ^ 2 = 3 ∧ 0 ≤ y := by
  have hD : 0 < x ^ 2 + (y - 1) ^ 2 + 1 := by positivity
  have hs : 0 < √2 * √(x ^ 2 + (y - 1) ^ 2 + 1) := by positivity
  have hs2 : (√2 * √(x ^ 2 + (y - 1) ^ 2 + 1)) ^ 2 = 2 * (x ^ 2 + (y - 1) ^ 2 + 1) := by
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt hD.le]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3pos : 0 < √3 := by positivity
  have hangle : ∠ O A (P x y) = π / 6 ↔ cos (∠ O A (P x y)) = √3 / 2 := by
    rw [← cos_pi_div_six]
    refine ⟨fun h ↦ by rw [h], fun h ↦ injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [pi_pos]⟩ h⟩
  rw [Cond, hangle, cos_OAP, div_eq_iff hs.ne']
  constructor
  · rintro ⟨h, hy⟩
    refine ⟨?_, hy⟩
    have h2 : (2 - y) ^ 2 = (√3 / 2) ^ 2 * (√2 * √(x ^ 2 + (y - 1) ^ 2 + 1)) ^ 2 := by
      rw [h]; ring
    rw [hs2, div_pow, h3] at h2
    linarith
  · rintro ⟨h, hy⟩
    refine ⟨?_, hy⟩
    have hy1 : y ≤ 1 := by nlinarith
    have hr : 0 ≤ √3 / 2 * (√2 * √(x ^ 2 + (y - 1) ^ 2 + 1)) := by positivity
    refine (pow_left_inj₀ (by linarith) hr two_ne_zero).1 ?_
    rw [mul_pow, hs2, div_pow, h3]
    linarith

/-- sin α = 1/√3，0 < α < π/2 のとき cos α = √6/3。 -/
theorem cos_alpha {α : ℝ} (hα : sin α = 1 / √3) (hα0 : 0 < α) (hα1 : α < π / 2) :
    cos α = √6 / 3 := by
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have hs : sin α ^ 2 = 1 / 3 := by rw [hα, div_pow, h3]; norm_num
  have h : cos α ^ 2 = (√6 / 3) ^ 2 := by rw [div_pow, h6]; nlinarith [sin_sq_add_cos_sq α]
  exact (pow_left_inj₀ hc.le (by positivity) two_ne_zero).1 h

/-- sin α = 1/√3 < √3/2 = sin(π/3) より α < π/3。 -/
theorem alpha_lt_pi_div_three {α : ℝ} (hα : sin α = 1 / √3) (hα0 : 0 < α) (hα1 : α < π / 2) :
    α < π / 3 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3pos : 0 < √3 := by positivity
  have h : sin α < sin (π / 3) := by
    rw [hα, sin_pi_div_three, div_lt_div_iff₀ h3pos (by norm_num)]
    nlinarith
  exact (strictMonoOn_sin.lt_iff_lt ⟨by linarith, hα1.le⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).1 h

/-- y ≥ 0 の楕円 3x² + (y + 1)² = 3 上の点は x = cos θ，y = √3 sin θ - 1（α ≤ θ ≤ π - α）と表せる。 -/
theorem exists_theta {α x y : ℝ} (hα : sin α = 1 / √3) (hα0 : 0 < α) (hα1 : α < π / 2)
    (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) (hy : 0 ≤ y) :
    ∃ θ ∈ Set.Icc α (π - α), x = cos θ ∧ y = √3 * sin θ - 1 := by
  have hcα := cos_alpha hα hα0 hα1
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 ≤ √6 := sqrt_nonneg _
  have h6lt : √6 < 3 := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx1 : -(√6 / 3) ≤ x := by nlinarith
  have hx2 : x ≤ √6 / 3 := by nlinarith
  refine ⟨arccos x, ⟨?_, ?_⟩, (cos_arccos (by linarith) (by linarith)).symm, ?_⟩
  · calc α = arccos (√6 / 3) := by rw [← hcα, arccos_cos hα0.le (by linarith [pi_pos])]
      _ ≤ arccos x := arccos_le_arccos hx2
  · calc arccos x ≤ arccos (-(√6 / 3)) := arccos_le_arccos hx1
      _ = π - α := by
        rw [← hcα, ← cos_pi_sub, arccos_cos (by linarith [pi_pos]) (by linarith)]
  · rw [sin_arccos, ← sqrt_mul (by norm_num), show 3 * (1 - x ^ 2) = (y + 1) ^ 2 by linarith,
      sqrt_sq (by linarith)]
    ring

/-- √3 sin θ (cos θ + 1) の導関数は √3 (2cos θ - 1)(cos θ + 1)。 -/
theorem hasDerivAt_g (θ : ℝ) :
    HasDerivAt (fun θ ↦ √3 * sin θ * (cos θ + 1)) (√3 * (2 * cos θ - 1) * (cos θ + 1)) θ := by
  convert ((hasDerivAt_sin θ).const_mul √3).mul ((hasDerivAt_cos θ).add_const 1) using 1
  linear_combination √3 * sin_sq_add_cos_sq θ

/-- α ≤ θ ≤ π/3 で √3 sin θ (cos θ + 1) は増加。 -/
theorem strictMonoOn_g {α : ℝ} (hα0 : 0 < α) :
    StrictMonoOn (fun θ ↦ √3 * sin θ * (cos θ + 1)) (Set.Icc α (π / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop : Continuous _).continuousOn
    fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  rw [(hasDerivAt_g θ).deriv]
  have hc : 1 / 2 < cos θ := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [pi_pos]) hθ.2
  have h3pos : 0 < √3 := by positivity
  exact mul_pos (mul_pos h3pos (by linarith)) (by linarith)

/-- π/3 ≤ θ ≤ π - α で √3 sin θ (cos θ + 1) は減少。 -/
theorem strictAntiOn_g {α : ℝ} (hα0 : 0 < α) :
    StrictAntiOn (fun θ ↦ √3 * sin θ * (cos θ + 1)) (Set.Icc (π / 3) (π - α)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop : Continuous _).continuousOn
    fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  obtain ⟨h1, h2⟩ := hθ
  rw [(hasDerivAt_g θ).deriv]
  have hπ := pi_pos
  have hc : cos θ < 1 / 2 := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  have hc' : -1 < cos θ := by
    rw [← cos_pi]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
  have h3pos : 0 < √3 := by positivity
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h3pos (by linarith)) (by linarith)

/-- θ = π/3 での値は 9/4。 -/
theorem g_pi_div_three : √3 * sin (π / 3) * (cos (π / 3) + 1) = 9 / 4 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [sin_pi_div_three, cos_pi_div_three]
  linear_combination 3 / 4 * h3

/-- θ = α での値は 1 + √6/3。 -/
theorem g_alpha {α : ℝ} (hα : sin α = 1 / √3) (hα0 : 0 < α) (hα1 : α < π / 2) :
    √3 * sin α * (cos α + 1) = 1 + √6 / 3 := by
  have h3pos : 0 < √3 := by positivity
  rw [hα, cos_alpha hα hα0 hα1]
  field_simp
  ring

/-- θ = π - α での値は 1 - √6/3。 -/
theorem g_pi_sub_alpha {α : ℝ} (hα : sin α = 1 / √3) (hα0 : 0 < α) (hα1 : α < π / 2) :
    √3 * sin (π - α) * (cos (π - α) + 1) = 1 - √6 / 3 := by
  have h3pos : 0 < √3 := by positivity
  rw [sin_pi_sub, cos_pi_sub, hα, cos_alpha hα hα0 hα1]
  field_simp
  ring

/-- α ≤ θ ≤ π - α で √3 sin θ (cos θ + 1) ≤ 9/4（増減表から，θ = π/3 で最大）。 -/
theorem g_le_nine_div_four {α θ : ℝ} (hα : sin α = 1 / √3) (hα0 : 0 < α) (hα1 : α < π / 2)
    (hθ : θ ∈ Set.Icc α (π - α)) : √3 * sin θ * (cos θ + 1) ≤ 9 / 4 := by
  have hπ3 := alpha_lt_pi_div_three hα hα0 hα1
  rw [← g_pi_div_three]
  rcases le_total θ (π / 3) with hle | hle
  · exact (strictMonoOn_g hα0).monotoneOn ⟨hθ.1, hle⟩ ⟨hπ3.le, le_rfl⟩ hle
  · exact (strictAntiOn_g hα0).antitoneOn ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hle, hθ.2⟩ hle

/-- α ≤ θ ≤ π - α で √3 sin θ (cos θ + 1) ≥ 1 - √6/3（増減表から，最小は端点の小さい方 θ = π - α）。 -/
theorem one_sub_le_g {α θ : ℝ} (hα : sin α = 1 / √3) (hα0 : 0 < α) (hα1 : α < π / 2)
    (hθ : θ ∈ Set.Icc α (π - α)) : 1 - √6 / 3 ≤ √3 * sin θ * (cos θ + 1) := by
  have hπ3 := alpha_lt_pi_div_three hα hα0 hα1
  rcases le_total θ (π / 3) with hle | hle
  · have h6 : 0 ≤ √6 := sqrt_nonneg _
    calc 1 - √6 / 3 ≤ 1 + √6 / 3 := by linarith
      _ = √3 * sin α * (cos α + 1) := (g_alpha hα hα0 hα1).symm
      _ ≤ √3 * sin θ * (cos θ + 1) :=
        (strictMonoOn_g hα0).monotoneOn ⟨le_rfl, hπ3.le⟩ ⟨hθ.1, hle⟩ hθ.1
  · calc 1 - √6 / 3 = √3 * sin (π - α) * (cos (π - α) + 1) := (g_pi_sub_alpha hα hα0 hα1).symm
      _ ≤ √3 * sin θ * (cos θ + 1) :=
        (strictAntiOn_g hα0).antitoneOn ⟨hle, hθ.2⟩ ⟨by linarith [pi_pos], le_rfl⟩ hθ.2

/-- (x + 1)(y + 1) の最大値は 9/4，最小値は 1 - √6/3。 -/
theorem main :
    IsGreatest ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2}) (9 / 4) ∧
      IsLeast ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2})
        (1 - √6 / 3) := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  obtain ⟨α, hα, hα0, hα1⟩ : ∃ α, sin α = 1 / √3 ∧ 0 < α ∧ α < π / 2 := by
    have h3 : 1 < √3 := by
      rw [show (1 : ℝ) = √1 by rw [sqrt_one]]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h3pos : 0 < √3 := by positivity
    have hlt : 1 / √3 < 1 := (div_lt_one h3pos).2 h3
    exact ⟨arcsin (1 / √3), sin_arcsin (by linarith [one_div_pos.2 h3pos]) hlt.le,
      arcsin_pos.2 (by positivity), arcsin_lt_pi_div_two.2 hlt⟩
  refine ⟨⟨⟨(1 / 2, 1 / 2), (cond_iff _ _).2 ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩,
    ⟨⟨(-(√6 / 3), 0), (cond_iff _ _).2 ⟨by nlinarith, le_rfl⟩, by ring⟩, ?_⟩⟩
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    obtain ⟨h, hy⟩ := (cond_iff x y).1 hc
    obtain ⟨θ, hθ, rfl, rfl⟩ := exists_theta hα hα0 hα1 h hy
    have := g_le_nine_div_four hα hα0 hα1 hθ
    simp only
    linarith
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    obtain ⟨h, hy⟩ := (cond_iff x y).1 hc
    obtain ⟨θ, hθ, rfl, rfl⟩ := exists_theta hα hα0 hα1 h hy
    have := one_sub_le_g hα hα0 hα1 hθ
    simp only
    linarith

namespace Alt.SumOfSquares

/-- 楕円上で (x + 1)(y + 1) ≤ 9/4（等号は (x, y) = (1/2, 1/2)）。 -/
theorem le_nine_div_four {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) :
    (x + 1) * (y + 1) ≤ 9 / 4 := by
  nlinarith [sq_nonneg (x - (y + 1) / 3), sq_nonneg (y + 1 - 3 / 2)]

/-- y ≥ 0 のとき楕円上の点は x ≥ -√6/3 を満たす。 -/
theorem neg_le_x {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) (hy : 0 ≤ y) : -(√6 / 3) ≤ x := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 ≤ √6 := sqrt_nonneg _
  nlinarith

/-- y ≥ 0 のとき楕円上で (x + 1)(y + 1) ≥ 1 - √6/3（等号は (x, y) = (-√6/3, 0)）。 -/
theorem ge_one_sub {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) (hy : 0 ≤ y) :
    1 - √6 / 3 ≤ (x + 1) * (y + 1) := by
  have hx := neg_le_x h hy
  have h6 : √6 < 3 := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- 別解（平方和）：(x + 1)(y + 1) の最大値は 9/4，最小値は 1 - √6/3。 -/
theorem main :
    IsGreatest ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2}) (9 / 4) ∧
      IsLeast ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2})
        (1 - √6 / 3) := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  refine ⟨⟨⟨(1 / 2, 1 / 2), (cond_iff _ _).2 ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩,
    ⟨⟨(-(√6 / 3), 0), (cond_iff _ _).2 ⟨by nlinarith, le_rfl⟩, by ring⟩, ?_⟩⟩
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    exact le_nine_div_four ((cond_iff x y).1 hc).1
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    obtain ⟨h, hy⟩ := (cond_iff x y).1 hc
    exact ge_one_sub h hy

end Alt.SumOfSquares

namespace Alt.OneVariable

/-- √6/3 < 1。 -/
theorem sqrt_six_div_three_lt_one : √6 / 3 < 1 := by
  have h6 : √6 < 3 := by
    rw [show (3 : ℝ) = √(3 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- y ≥ 0 の楕円 3x² + (y + 1)² = 3 上の点では y + 1 = √(3(1 - x²))（y + 1 > 0 から）。 -/
theorem y_add_one_eq {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) (hy : 0 ≤ y) :
    y + 1 = √(3 * (1 - x ^ 2)) := by
  rw [show 3 * (1 - x ^ 2) = (y + 1) ^ 2 by linarith, sqrt_sq (by linarith)]

/-- y ≥ 0 の楕円 3x² + (y + 1)² = 3 上の点の x の範囲は -√6/3 ≤ x ≤ √6/3。 -/
theorem x_mem_Icc {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) (hy : 0 ≤ y) :
    x ∈ Set.Icc (-(√6 / 3)) (√6 / 3) := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 ≤ √6 := sqrt_nonneg _
  constructor <;> nlinarith

/-- (x + 1)(y + 1) を x の関数で表すと f(x) = √3 (x + 1) √(1 - x²)。 -/
theorem mul_eq {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) (hy : 0 ≤ y) :
    (x + 1) * (y + 1) = √3 * (x + 1) * √(1 - x ^ 2) := by
  rw [y_add_one_eq h hy, sqrt_mul (by norm_num)]
  ring

/-- -1 < x < 1 で f(x) = √3 (x + 1) √(1 - x²) の導関数は -√3 (2x - 1)(x + 1)/√(1 - x²)。 -/
theorem hasDerivAt_f {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (fun x ↦ √3 * (x + 1) * √(1 - x ^ 2))
      (-√3 * (2 * x - 1) * (x + 1) / √(1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < √(1 - x ^ 2) := sqrt_pos.2 hpos
  have hs2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt hpos.le
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1)
  refine ((((hasDerivAt_id' x).add_const 1).const_mul √3).mul (h1.sqrt hpos.ne')).congr_deriv ?_
  field_simp
  linear_combination hs2

/-- -√6/3 ≤ x ≤ 1/2 で f は増加（f'(x) > 0）。 -/
theorem strictMonoOn_f :
    StrictMonoOn (fun x ↦ √3 * (x + 1) * √(1 - x ^ 2)) (Set.Icc (-(√6 / 3)) (1 / 2)) := by
  have h1 := sqrt_six_div_three_lt_one
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop : Continuous _).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  obtain ⟨hx1, hx2⟩ := hx
  rw [(hasDerivAt_f ⟨by linarith, by linarith⟩).deriv]
  have hs : 0 < √(1 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  have h3pos : 0 < √3 := by positivity
  refine div_pos ?_ hs
  have : 0 < √3 * (1 - 2 * x) * (x + 1) := mul_pos (mul_pos h3pos (by linarith)) (by linarith)
  linarith

/-- 1/2 ≤ x ≤ √6/3 で f は減少（f'(x) < 0）。 -/
theorem strictAntiOn_f :
    StrictAntiOn (fun x ↦ √3 * (x + 1) * √(1 - x ^ 2)) (Set.Icc (1 / 2) (√6 / 3)) := by
  have h1 := sqrt_six_div_three_lt_one
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop : Continuous _).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  obtain ⟨hx1, hx2⟩ := hx
  rw [(hasDerivAt_f ⟨by linarith, by linarith⟩).deriv]
  have hs : 0 < √(1 - x ^ 2) := sqrt_pos.2 (by nlinarith)
  have h3pos : 0 < √3 := by positivity
  refine div_neg_of_neg_of_pos ?_ hs
  have : 0 < √3 * (2 * x - 1) * (x + 1) := mul_pos (mul_pos h3pos (by linarith)) (by linarith)
  linarith

/-- f(1/2) = 9/4。 -/
theorem f_half : √3 * (1 / 2 + 1) * √(1 - (1 / 2) ^ 2) = 9 / 4 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 2 ^ 2 by norm_num, sqrt_div' _ (by norm_num),
    sqrt_sq (by norm_num)]
  linear_combination 3 / 4 * h3

/-- 1 - (√6/3)² = 1/3。 -/
theorem one_sub_sq : 1 - (√6 / 3) ^ 2 = 1 / 3 := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  rw [div_pow, h6]
  norm_num

/-- f(-√6/3) = 1 - √6/3。 -/
theorem f_neg : √3 * (-(√6 / 3) + 1) * √(1 - (-(√6 / 3)) ^ 2) = 1 - √6 / 3 := by
  have h3pos : 0 < √3 := by positivity
  rw [neg_sq, one_sub_sq, sqrt_div' _ (by norm_num), sqrt_one]
  field_simp
  ring

/-- f(√6/3) = 1 + √6/3。 -/
theorem f_pos : √3 * (√6 / 3 + 1) * √(1 - (√6 / 3) ^ 2) = 1 + √6 / 3 := by
  have h3pos : 0 < √3 := by positivity
  rw [one_sub_sq, sqrt_div' _ (by norm_num), sqrt_one]
  field_simp
  ring

/-- -√6/3 ≤ x ≤ √6/3 で f(x) ≤ 9/4（増減表から，x = 1/2 で最大）。 -/
theorem f_le {x : ℝ} (hx : x ∈ Set.Icc (-(√6 / 3)) (√6 / 3)) :
    √3 * (x + 1) * √(1 - x ^ 2) ≤ 9 / 4 := by
  have h1 := sqrt_six_div_three_lt_one
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 ≤ √6 := sqrt_nonneg _
  have hhalf : 1 / 2 ≤ √6 / 3 := by nlinarith
  rw [← f_half]
  rcases le_total x (1 / 2) with hle | hle
  · exact strictMonoOn_f.monotoneOn ⟨hx.1, hle⟩ ⟨by linarith, le_rfl⟩ hle
  · exact strictAntiOn_f.antitoneOn ⟨le_rfl, hhalf⟩ ⟨hle, hx.2⟩ hle

/-- -√6/3 ≤ x ≤ √6/3 で f(x) ≥ 1 - √6/3（増減表から，最小は端点の小さい方 x = -√6/3）。 -/
theorem le_f {x : ℝ} (hx : x ∈ Set.Icc (-(√6 / 3)) (√6 / 3)) :
    1 - √6 / 3 ≤ √3 * (x + 1) * √(1 - x ^ 2) := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 ≤ √6 := sqrt_nonneg _
  have hhalf : 1 / 2 ≤ √6 / 3 := by nlinarith
  rcases le_total x (1 / 2) with hle | hle
  · rw [← f_neg]
    exact strictMonoOn_f.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, hle⟩ hx.1
  · calc 1 - √6 / 3 ≤ 1 + √6 / 3 := by linarith
      _ = √3 * (√6 / 3 + 1) * √(1 - (√6 / 3) ^ 2) := f_pos.symm
      _ ≤ √3 * (x + 1) * √(1 - x ^ 2) :=
        strictAntiOn_f.antitoneOn ⟨hle, hx.2⟩ ⟨hhalf, le_rfl⟩ hx.2

/-- 別解（x の1変数関数の微分）：(x + 1)(y + 1) の最大値は 9/4，最小値は 1 - √6/3。 -/
theorem main :
    IsGreatest ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2}) (9 / 4) ∧
      IsLeast ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2})
        (1 - √6 / 3) := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  refine ⟨⟨⟨(1 / 2, 1 / 2), (cond_iff _ _).2 ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩,
    ⟨⟨(-(√6 / 3), 0), (cond_iff _ _).2 ⟨by nlinarith, le_rfl⟩, by ring⟩, ?_⟩⟩
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    obtain ⟨h, hy⟩ := (cond_iff x y).1 hc
    simp only
    rw [mul_eq h hy]
    exact f_le (x_mem_Icc h hy)
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    obtain ⟨h, hy⟩ := (cond_iff x y).1 hc
    simp only
    rw [mul_eq h hy]
    exact le_f (x_mem_Icc h hy)

end Alt.OneVariable

namespace Alt.Squaring

/-- y ≥ 0 の楕円 3x² + (y + 1)² = 3 上の点では (x + 1)(y + 1) > 0（x ≥ -√6/3 > -1 から）。 -/
theorem add_one_mul_add_one_pos {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) (hy : 0 ≤ y) :
    0 < (x + 1) * (y + 1) := by
  have hx := (Alt.OneVariable.x_mem_Icc h hy).1
  have h1 := Alt.OneVariable.sqrt_six_div_three_lt_one
  exact mul_pos (by linarith) (by linarith)

/-- 楕円 3x² + (y + 1)² = 3 上では {(x + 1)(y + 1)}² = g(x) = 3(x + 1)³(1 - x)。 -/
theorem sq_mul_eq {x y : ℝ} (h : 3 * x ^ 2 + (y + 1) ^ 2 = 3) :
    ((x + 1) * (y + 1)) ^ 2 = 3 * (x + 1) ^ 3 * (1 - x) := by
  linear_combination (x + 1) ^ 2 * h

/-- g(x) = 3(x + 1)³(1 - x) の導関数は 3(x + 1)²(2 - 4x)。 -/
theorem hasDerivAt_g (x : ℝ) :
    HasDerivAt (fun x ↦ 3 * (x + 1) ^ 3 * (1 - x)) (3 * (x + 1) ^ 2 * (2 - 4 * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3) (3 * (x + 1) ^ 2) x := by
    simpa using ((hasDerivAt_id' x).add_const 1).fun_pow 3
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  convert (h1.const_mul 3).mul h2 using 1
  ring

/-- -√6/3 ≤ x ≤ 1/2 で g は増加（g'(x) > 0）。 -/
theorem strictMonoOn_g :
    StrictMonoOn (fun x ↦ 3 * (x + 1) ^ 3 * (1 - x)) (Set.Icc (-(√6 / 3)) (1 / 2)) := by
  have h1 := Alt.OneVariable.sqrt_six_div_three_lt_one
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop : Continuous _).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  obtain ⟨hx1, hx2⟩ := hx
  rw [(hasDerivAt_g x).deriv]
  have hpos : 0 < (x + 1) ^ 2 := by
    have : 0 < x + 1 := by linarith
    positivity
  exact mul_pos (mul_pos (by norm_num) hpos) (by linarith)

/-- 1/2 ≤ x ≤ √6/3 で g は減少（g'(x) < 0）。 -/
theorem strictAntiOn_g :
    StrictAntiOn (fun x ↦ 3 * (x + 1) ^ 3 * (1 - x)) (Set.Icc (1 / 2) (√6 / 3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop : Continuous _).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  obtain ⟨hx1, hx2⟩ := hx
  rw [(hasDerivAt_g x).deriv]
  have hpos : 0 < (x + 1) ^ 2 := by
    have : 0 < x + 1 := by linarith
    positivity
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hpos) (by linarith)

/-- g(1/2) = 81/16。 -/
theorem g_half : 3 * (1 / 2 + 1) ^ 3 * (1 - 1 / 2) = (81 / 16 : ℝ) := by
  norm_num

/-- g(-√6/3) = (1 - √6/3)²。 -/
theorem g_neg : 3 * (-(√6 / 3) + 1) ^ 3 * (1 - -(√6 / 3)) = (1 - √6 / 3) ^ 2 := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  linear_combination (-(1 / 3) * (1 - √6 / 3) ^ 2) * h6

/-- g(√6/3) = (1 + √6/3)²。 -/
theorem g_pos : 3 * (√6 / 3 + 1) ^ 3 * (1 - √6 / 3) = (1 + √6 / 3) ^ 2 := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  linear_combination (-(1 / 3) * (1 + √6 / 3) ^ 2) * h6

/-- -√6/3 ≤ x ≤ √6/3 で g(x) ≤ 81/16（増減表から，x = 1/2 で最大）。 -/
theorem g_le {x : ℝ} (hx : x ∈ Set.Icc (-(√6 / 3)) (√6 / 3)) :
    3 * (x + 1) ^ 3 * (1 - x) ≤ 81 / 16 := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 ≤ √6 := sqrt_nonneg _
  have hhalf : 1 / 2 ≤ √6 / 3 := by nlinarith
  rw [← g_half]
  rcases le_total x (1 / 2) with hle | hle
  · exact strictMonoOn_g.monotoneOn ⟨hx.1, hle⟩ ⟨by linarith, le_rfl⟩ hle
  · exact strictAntiOn_g.antitoneOn ⟨le_rfl, hhalf⟩ ⟨hle, hx.2⟩ hle

/-- -√6/3 ≤ x ≤ √6/3 で g(x) ≥ (1 - √6/3)²（増減表から，最小は端点の小さい方 x = -√6/3）。 -/
theorem le_g {x : ℝ} (hx : x ∈ Set.Icc (-(√6 / 3)) (√6 / 3)) :
    (1 - √6 / 3) ^ 2 ≤ 3 * (x + 1) ^ 3 * (1 - x) := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  have h6pos : 0 ≤ √6 := sqrt_nonneg _
  have hhalf : 1 / 2 ≤ √6 / 3 := by nlinarith
  rcases le_total x (1 / 2) with hle | hle
  · rw [← g_neg]
    exact strictMonoOn_g.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hx.1, hle⟩ hx.1
  · have hsq : (1 - √6 / 3) ^ 2 ≤ (1 + √6 / 3) ^ 2 := by nlinarith
    calc (1 - √6 / 3) ^ 2 ≤ (1 + √6 / 3) ^ 2 := hsq
      _ = 3 * (√6 / 3 + 1) ^ 3 * (1 - √6 / 3) := g_pos.symm
      _ ≤ 3 * (x + 1) ^ 3 * (1 - x) :=
        strictAntiOn_g.antitoneOn ⟨hle, hx.2⟩ ⟨hhalf, le_rfl⟩ hx.2

/-- 別解（2乗した多項式の増減）：(x + 1)(y + 1) の最大値は 9/4，最小値は 1 - √6/3。 -/
theorem main :
    IsGreatest ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2}) (9 / 4) ∧
      IsLeast ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2})
        (1 - √6 / 3) := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  refine ⟨⟨⟨(1 / 2, 1 / 2), (cond_iff _ _).2 ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩,
    ⟨⟨(-(√6 / 3), 0), (cond_iff _ _).2 ⟨by nlinarith, le_rfl⟩, by ring⟩, ?_⟩⟩
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    obtain ⟨h, hy⟩ := (cond_iff x y).1 hc
    have hsq : ((x + 1) * (y + 1)) ^ 2 ≤ (9 / 4) ^ 2 := by
      rw [sq_mul_eq h]
      linarith [g_le (Alt.OneVariable.x_mem_Icc h hy)]
    exact (pow_le_pow_iff_left₀ (add_one_mul_add_one_pos h hy).le (by norm_num)
      two_ne_zero).1 hsq
  · rintro _ ⟨⟨x, y⟩, hc, rfl⟩
    obtain ⟨h, hy⟩ := (cond_iff x y).1 hc
    have hsq : (1 - √6 / 3) ^ 2 ≤ ((x + 1) * (y + 1)) ^ 2 := by
      rw [sq_mul_eq h]
      exact le_g (Alt.OneVariable.x_mem_Icc h hy)
    have h1 := Alt.OneVariable.sqrt_six_div_three_lt_one
    exact (pow_le_pow_iff_left₀ (by linarith) (add_one_mul_add_one_pos h hy).le
      two_ne_zero).1 hsq

end Alt.Squaring

end NyushiMath.Osaka.Y2025.Science.Problem03
