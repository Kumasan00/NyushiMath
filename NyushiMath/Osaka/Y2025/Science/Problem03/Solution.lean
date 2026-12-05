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

/-- (x + 1)(y + 1) の最大値は 9/4，最小値は 1 - √6/3。 -/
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

end NyushiMath.Osaka.Y2025.Science.Problem03
