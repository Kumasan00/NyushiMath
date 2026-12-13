module

public import Mathlib

/-!
# 東京大学 2025年度入試 文科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Humanities.Problem01

open scoped InnerProductSpace

/-- 放物線 C: y = x²。 -/
def C (x : ℝ) : ℝ := x ^ 2

/-- C 上の点 (x, x²) が，点 (p, p²) における C の接線と直交し (p, p²) を通る直線上にある：
ベクトル (x - p, x² - p²) が接線の方向ベクトル (1, C'(p)) と直交する。 -/
def OnNormal (p x : ℝ) : Prop :=
  ⟪(!₂[x, C x] : EuclideanSpace ℝ (Fin 2)) - !₂[p, C p], !₂[1, deriv C p]⟫_ℝ = 0

/-- (2) の対象：a がすべての正の実数を動くときの R の x 座標 r 全体。Q の x 座標を q とし，
Q は P(a, a²) での法線と C の P 以外の交点，R は Q での法線と C の Q 以外の交点。 -/
def rValues : Set ℝ := {r | ∃ a > 0, ∃ q, (q ≠ a ∧ OnNormal a q) ∧ (r ≠ q ∧ OnNormal q r)}

/-- C の点 (p, p²) における接線の傾きは 2p。 -/
theorem deriv_C (p : ℝ) : deriv C p = 2 * p := by
  have : C = fun x ↦ x ^ 2 := rfl
  rw [this]
  simp

/-- 内積を成分で書くと，法線上にある条件は (x - p)·1 + (x² - p²)·C'(p) = 0。 -/
theorem onNormal_iff_coord (p x : ℝ) :
    OnNormal p x ↔ (x - p) * 1 + (C x - C p) * deriv C p = 0 := by
  rw [OnNormal, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- 法線上にある条件を因数分解すると (x - p)(1 + 2p(x + p)) = 0。 -/
theorem onNormal_iff (p x : ℝ) : OnNormal p x ↔ (x - p) * (1 + 2 * p * (x + p)) = 0 := by
  rw [onNormal_iff_coord, deriv_C, C, C]
  constructor <;> intro h <;> linear_combination h

/-- p ≠ 0 のとき，点 (p, p²) での法線と C の (p, p²) 以外の交点の x 座標は -p - 1/(2p)。 -/
theorem normal_point {p : ℝ} (hp : p ≠ 0) (x : ℝ) :
    x ≠ p ∧ OnNormal p x ↔ x = -p - 1 / (2 * p) := by
  rw [onNormal_iff]
  constructor
  · rintro ⟨hx, h⟩
    have h' := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hx)
    field_simp
    linear_combination h'
  · rintro rfl
    refine ⟨fun h ↦ ?_, ?_⟩
    · have : 4 * p ^ 2 + 1 = 0 := by field_simp at h; linear_combination -h
      nlinarith [sq_nonneg p]
    · field_simp
      ring

/-- (1) Q の x 座標は -a - 1/(2a)。 -/
theorem part1 (a : ℝ) (ha : 0 < a) (x : ℝ) :
    x ≠ a ∧ OnNormal a x ↔ x = -a - 1 / (2 * a) :=
  normal_point ha.ne' x

/-- a > 0 のとき，c = a + 1/(2a)（Q の x 座標の -1 倍）は c ≥ √2 を満たす。 -/
theorem sqrt_two_le (a : ℝ) (ha : 0 < a) : Real.sqrt 2 ≤ a + 1 / (2 * a) := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← sub_nonneg]
  have : a + 1 / (2 * a) - Real.sqrt 2 = (Real.sqrt 2 * a - 1) ^ 2 / (2 * a) := by
    field_simp
    linear_combination (-a ^ 2) * h2
  rw [this]
  positivity

/-- c ≥ √2 のとき，c + 1/(2c) ≥ 5√2/4。 -/
theorem le_of_sqrt_two_le (c : ℝ) (hc : Real.sqrt 2 ≤ c) :
    5 * Real.sqrt 2 / 4 ≤ c + 1 / (2 * c) := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hc0 : 0 < c := lt_of_lt_of_le hs hc
  rw [← sub_nonneg]
  have : c + 1 / (2 * c) - 5 * Real.sqrt 2 / 4 =
      (c - Real.sqrt 2) * (4 * c - Real.sqrt 2) / (4 * c) := by
    field_simp
    linear_combination (-2) * h2
  rw [this]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (by linarith) (by linarith)

/-- (2) R の x 座標の最小値は 5√2/4。 -/
theorem part2 :
    IsLeast rValues (5 * Real.sqrt 2 / 4) := by
  unfold rValues
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  constructor
  · -- a = √2/2 のとき Q の x 座標は -√2，R の x 座標は 5√2/4
    refine ⟨Real.sqrt 2 / 2, by positivity, -Real.sqrt 2, (normal_point (by positivity) _).2 ?_,
      (normal_point (neg_ne_zero.2 hs.ne') _).2 ?_⟩
    · field_simp
      linear_combination (-1) * h2
    · field_simp
      linear_combination 2 * h2
  · rintro r ⟨a, ha, q, hq, hr⟩
    rw [normal_point ha.ne'] at hq
    have hq0 : q < 0 := by
      have : 0 < 1 / (2 * a) := by positivity
      linarith
    rw [normal_point hq0.ne] at hr
    have hc := sqrt_two_le a ha
    have := le_of_sqrt_two_le (-q) (by rw [hq]; linarith)
    rw [hr]
    have : -q + 1 / (2 * -q) = -q - 1 / (2 * q) := by ring
    linarith

end NyushiMath.Tokyo.Y2025.Humanities.Problem01
