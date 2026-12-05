module

public import Mathlib
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Vieta

/-!
# 名古屋大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Humanities.Problem01

open MeasureTheory Set

/-- 放物線 y = f(x) = x² + bx + c。 -/
def f (b c x : ℝ) : ℝ := x ^ 2 + b * x + c

/-- r = (1 + t)/2 · p + (1 - t)/2 · q。 -/
noncomputable def r (p q t : ℝ) : ℝ := (1 + t) / 2 * p + (1 - t) / 2 * q

/-- s = (1 - t)/2 · p + (1 + t)/2 · q。 -/
noncomputable def s (p q t : ℝ) : ℝ := (1 - t) / 2 * p + (1 + t) / 2 * q

/-- 仮定：放物線 y = f(x) が 2 点 (p, 0)，(q, 0) を通り（p < q），t は 0 < t ≤ 1 をみたす。 -/
def Cond (b c p q t : ℝ) : Prop :=
  f b c p = 0 ∧ f b c q = 0 ∧ p < q ∧ 0 < t ∧ t ≤ 1

/-- 放物線 y = f(x)，直線 x = r，x = s，および x 軸が囲む領域：x 座標が r と s の間にあり，
x 軸（y = 0）と y = f(x) の間にある点全体。 -/
def region (b c p q t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.1 ∈ uIcc (r p q t) (s p q t) ∧ X.2 ∈ uIcc 0 (f b c X.1)}

/-- 解と係数の関係：p，q は x² + bx + c = 0 の相異なる2解なので p + q = -b，pq = c。 -/
theorem add_eq_and_mul_eq {b c p q t : ℝ} (h : Cond b c p q t) : p + q = -b ∧ p * q = c := by
  obtain ⟨hp, hq, hpq, -, -⟩ := h
  have := NyushiMath.vieta_quadratic (a := (1 : ℝ)) (b := b) (c := c) one_ne_zero hpq.ne
    (by unfold f at hp; linear_combination hp) (by unfold f at hq; linear_combination hq)
  simpa using this

/-- q - p = √(b² - 4c)（(q - p)² = (p + q)² - 4pq = b² - 4c かつ q - p > 0）。 -/
theorem sub_eq_sqrt {b c p q t : ℝ} (h : Cond b c p q t) : q - p = √(b ^ 2 - 4 * c) := by
  obtain ⟨hs, hm⟩ := add_eq_and_mul_eq h
  have hpq := h.2.2.1
  rw [show b ^ 2 - 4 * c = (q - p) ^ 2 by rw [← hm, show b = -(p + q) by linarith]; ring,
    Real.sqrt_sq (by linarith)]

/-- p，q で表すと q - s = r - p = (1 - t)(q - p)/2，s + r = p + q，s - r = t(q - p)。 -/
theorem r_s_eq (p q t : ℝ) :
    q - s p q t = (1 - t) * (q - p) / 2 ∧ r p q t - p = (1 - t) * (q - p) / 2 ∧
      s p q t + r p q t = p + q ∧ s p q t - r p q t = t * (q - p) := by
  unfold r s
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- (1) q - s = r - p = (1 - t)√(b² - 4c)/2，s + r = -b，s - r = t√(b² - 4c)。 -/
theorem part1 :
    ∀ b c p q t : ℝ, Cond b c p q t →
      q - s p q t = (1 - t) * √(b ^ 2 - 4 * c) / 2 ∧
        r p q t - p = (1 - t) * √(b ^ 2 - 4 * c) / 2 ∧
        s p q t + r p q t = -b ∧
        s p q t - r p q t = t * √(b ^ 2 - 4 * c) := by
  intro b c p q t h
  rw [← sub_eq_sqrt h, ← (add_eq_and_mul_eq h).1]
  exact r_s_eq p q t

/-- (2) sr = (b² - t²(b² - 4c))/4，s² + r² = (b² + t²(b² - 4c))/2。 -/
theorem part2 :
    ∀ b c p q t : ℝ, Cond b c p q t →
      s p q t * r p q t = (b ^ 2 - t ^ 2 * (b ^ 2 - 4 * c)) / 4 ∧
        s p q t ^ 2 + r p q t ^ 2 = (b ^ 2 + t ^ 2 * (b ^ 2 - 4 * c)) / 2 := by
  intro b c p q t h
  obtain ⟨-, -, hsum, hdiff⟩ := part1 b c p q t h
  have hD : √(b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := by
    rw [← sub_eq_sqrt h]
    obtain ⟨hs, hm⟩ := add_eq_and_mul_eq h
    rw [← hm, show b = -(p + q) by linarith]
    ring
  -- sr = ((s + r)² - (s - r)²)/4，s² + r² = ((s + r)² + (s - r)²)/2。
  constructor
  · rw [show s p q t * r p q t = ((s p q t + r p q t) ^ 2 - (s p q t - r p q t) ^ 2) / 4 by ring,
      hsum, hdiff, mul_pow, hD]
    ring
  · rw [show s p q t ^ 2 + r p q t ^ 2 = ((s p q t + r p q t) ^ 2 + (s p q t - r p q t) ^ 2) / 2 by
      ring, hsum, hdiff, mul_pow, hD]
    ring

/-- f(x) = (x - p)(x - q)。 -/
theorem f_eq {b c p q t : ℝ} (h : Cond b c p q t) (x : ℝ) : f b c x = (x - p) * (x - q) := by
  obtain ⟨hs, hm⟩ := add_eq_and_mul_eq h
  unfold f
  rw [← hm, show b = -(p + q) by linarith]
  ring

/-- p ≤ r ≤ s ≤ q。 -/
theorem p_le_r_le_s_le_q {b c p q t : ℝ} (h : Cond b c p q t) :
    p ≤ r p q t ∧ r p q t ≤ s p q t ∧ s p q t ≤ q := by
  obtain ⟨-, -, hpq, ht₀, ht₁⟩ := h
  obtain ⟨h₁, h₂, -, h₄⟩ := r_s_eq p q t
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- r ≤ x ≤ s では f(x) ≤ 0（放物線は x 軸より下）。 -/
theorem f_nonpos {b c p q t x : ℝ} (h : Cond b c p q t) (hx : x ∈ Icc (r p q t) (s p q t)) :
    f b c x ≤ 0 := by
  obtain ⟨hpr, -, hsq⟩ := p_le_r_le_s_le_q h
  rw [f_eq h]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])

/-- 領域は r ≤ x ≤ s で f(x) ≤ y ≤ 0 の部分。 -/
theorem region_eq {b c p q t : ℝ} (h : Cond b c p q t) :
    region b c p q t = {X | X.1 ∈ Icc (r p q t) (s p q t) ∧ X.2 ∈ Icc (f b c X.1) 0} := by
  have hrs := (p_le_r_le_s_le_q h).2.1
  ext X
  simp only [region, mem_ofPred_eq, uIcc_of_le hrs]
  constructor
  · rintro ⟨hx, hy⟩
    rw [uIcc_of_ge (f_nonpos h hx)] at hy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    rw [uIcc_of_ge (f_nonpos h hx)]
    exact ⟨hx, hy⟩

/-- ∫_r^s (0 - f(x)) dx = (3t - t³)(q - p)³/12。 -/
theorem integral_eq {b c p q t : ℝ} (h : Cond b c p q t) :
    ∫ x in r p q t..s p q t, (0 - f b c x) = (3 * t - t ^ 3) * (q - p) ^ 3 / 12 := by
  have hF : ∀ x ∈ uIcc (r p q t) (s p q t), HasDerivAt
      (fun x ↦ -(x ^ 3 / 3) + (p + q) * x ^ 2 / 2 - p * q * x) (0 - f b c x) x := by
    intro x _
    rw [f_eq h]
    have := (((hasDerivAt_pow 3 x).div_const 3).neg.add
      (((hasDerivAt_pow 2 x).const_mul (p + q)).div_const 2)).sub
      ((hasDerivAt_id x).const_mul (p * q))
    convert this using 1
    · funext y
      rfl
    · norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by rw [show f b c = fun x ↦ (x - p) * (x - q) from funext (f_eq h)]; fun_prop :
      Continuous fun x ↦ 0 - f b c x).intervalIntegrable _ _)]
  unfold r s
  ring

/-- (3) 領域の面積は (3t - t³)(b² - 4c)^{3/2}/12。 -/
theorem part3 :
    ∀ b c p q t : ℝ, Cond b c p q t →
      volume (region b c p q t) = ENNReal.ofReal ((3 * t - t ^ 3) * √(b ^ 2 - 4 * c) ^ 3 / 12) := by
  intro b c p q t h
  have hc : Continuous (f b c) := by unfold f; fun_prop
  have hrs := (p_le_r_le_s_le_q h).2.1
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (r p q t) (s p q t))] fun x ↦ 0 - f b c x :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ sub_nonneg.2 (f_nonpos h hx)
  rw [region_eq h, NyushiMath.volume_between_cc hc.measurable measurable_const measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ 0 - f b c x)
      ((continuous_const.sub hc).integrableOn_Icc) hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrs, integral_eq h,
    sub_eq_sqrt h]

end NyushiMath.Nagoya.Y2025.Humanities.Problem01
