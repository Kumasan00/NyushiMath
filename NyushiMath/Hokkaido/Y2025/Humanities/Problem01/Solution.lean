module

public import Mathlib
import NyushiMath.Lib.LocalExtremum

/-!
# 北海道大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem01

/-- 関数 f(x) = x³ - 6x² - 15x + 30。 -/
def f (x : ℝ) : ℝ := x ^ 3 - 6 * x ^ 2 - 15 * x + 30

/-- f'(x) = 3x² - 12x - 15。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (3 * x ^ 2 - 12 * x - 15) x := by
  have h := ((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 6)).sub
    ((hasDerivAt_id x).const_mul 15)).add_const 30)
  convert h using 1
  · ext y
    simp [f]
  · simp
    ring

/-- f'(x) = 3(x + 1)(x - 5)。 -/
theorem deriv_f (x : ℝ) : deriv f x = 3 * (x + 1) * (x - 5) := by
  rw [(hasDerivAt_f x).deriv]
  ring

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- f'(x) = 0 となるのは x = -1, 5。 -/
theorem deriv_f_eq_zero_iff (x : ℝ) : deriv f x = 0 ↔ x = -1 ∨ x = 5 := by
  rw [deriv_f]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- x < -1 で f'(x) > 0 だから，f は x ≤ -1 で増加する。 -/
theorem strictMonoOn_Iic : StrictMonoOn f (Set.Iic (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_f.continuousOn
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv_f]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- -1 < x < 5 で f'(x) < 0 だから，f は -1 ≤ x ≤ 5 で減少する。 -/
theorem strictAntiOn_Icc : StrictAntiOn f (Set.Icc (-1) 5) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- x > 5 で f'(x) > 0 だから，f は x ≥ 5 で増加する。 -/
theorem strictMonoOn_Ici : StrictMonoOn f (Set.Ici 5) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f.continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f]
  exact mul_pos (by linarith) (by linarith)

/-- f は x = -1 で極大（x ≤ -1 で増加，-1 ≤ x ≤ 5 で減少）。 -/
theorem isLocalMax_neg_one : IsLocalMax f (-1) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < -1) (by norm_num : (-1 : ℝ) < 5)]
    with y hy
  rcases le_total y (-1) with h | h
  · exact strictMonoOn_Iic.monotoneOn h (Set.mem_Iic.2 le_rfl) h
  · exact strictAntiOn_Icc.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨h, hy.2.le⟩ h

/-- f は x = 5 で極小（-1 ≤ x ≤ 5 で減少，x ≥ 5 で増加）。 -/
theorem isLocalMin_five : IsLocalMin f 5 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 5) (by norm_num : (5 : ℝ) < 6)]
    with y hy
  rcases le_total y 5 with h | h
  · exact strictAntiOn_Icc.antitoneOn ⟨hy.1.le, h⟩ ⟨by norm_num, le_rfl⟩ h
  · exact strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 le_rfl) h h

/-- f は x = 5 で極大でない（x > 5 で f(x) > f(5)）。 -/
theorem not_isLocalMax_five : ¬IsLocalMax f 5 :=
  NyushiMath.not_isLocalMax_of_right (eventually_nhdsWithin_of_forall fun y (hy : 5 < y) ↦
    strictMonoOn_Ici (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy)

/-- f は x = -1 で極小でない（-1 < x < 5 で f(x) < f(-1)）。 -/
theorem not_isLocalMin_neg_one : ¬IsLocalMin f (-1) :=
  NyushiMath.not_isLocalMin_of_right (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 5)] with y hy
    exact strictAntiOn_Icc ⟨le_rfl, by norm_num⟩ ⟨hy.1.le, hy.2.le⟩ hy.1)

/-- (1) f が極大値をとるのは x = -1 のときだけで極大値は 38，極小値をとるのは x = 5 のときだけで
極小値は -70。 -/
theorem part1 :
    {x | IsLocalMax f x} = {-1} ∧ {x | IsLocalMin f x} = {5} ∧ f (-1) = 38 ∧ f 5 = -70 := by
  refine ⟨?_, ?_, by norm_num [f], by norm_num [f]⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases (deriv_f_eq_zero_iff x).1 h.deriv_eq_zero with rfl | rfl
      · rfl
      · exact absurd h not_isLocalMax_five
    · rintro rfl
      exact isLocalMax_neg_one
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases (deriv_f_eq_zero_iff x).1 h.deriv_eq_zero with rfl | rfl
      · exact absurd h not_isLocalMin_neg_one
      · rfl
    · rintro rfl
      exact isLocalMin_five

/-- C: y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 l の条件：点 (-3, -6) を通り，C に接する（C のある点における接線である）。 -/
def IsTangentThrough (l : Set (ℝ × ℝ)) : Prop :=
  (∃ t, l = tangent t) ∧ ((-3, -6) : ℝ × ℝ) ∈ l

/-- x = t における接線は y = (3t² - 12t - 15)x - 2t³ + 6t² + 30。 -/
theorem tangent_eq (t : ℝ) :
    tangent t = {X | X.2 = (3 * t ^ 2 - 12 * t - 15) * X.1 - 2 * t ^ 3 + 6 * t ^ 2 + 30} := by
  ext X
  simp only [tangent, Set.mem_ofPred_eq, (hasDerivAt_f t).deriv, f]
  constructor <;> intro h <;> rw [h] <;> ring

/-- x = t における接線が点 (-3, -6) を通る条件は (t + 3)²(2t - 9) = 0，すなわち t = -3 または
t = 9/2。 -/
theorem mem_tangent_iff (t : ℝ) : ((-3, -6) : ℝ × ℝ) ∈ tangent t ↔ t = -3 ∨ t = 9 / 2 := by
  rw [tangent_eq, Set.mem_ofPred_eq]
  have key : ((-3, -6) : ℝ × ℝ).2 =
      (3 * t ^ 2 - 12 * t - 15) * ((-3, -6) : ℝ × ℝ).1 - 2 * t ^ 3 + 6 * t ^ 2 + 30 ↔
      (t + 3) ^ 2 * (2 * t - 9) = 0 := by
    constructor <;> intro h <;> simp only at h ⊢ <;> linarith
  rw [key]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h])
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- x = -3 における接線（傾き 48）は y = 48x + 138。 -/
theorem tangent_neg_three : tangent (-3) = {X | X.2 = 48 * X.1 + 138} := by
  rw [tangent_eq]
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- x = 9/2 における接線（傾き -33/4）は y = -(33/4)x - 123/4。 -/
theorem tangent_nine_half : tangent (9 / 2) = {X | X.2 = -(33 / 4) * X.1 - 123 / 4} := by
  rw [tangent_eq]
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- (2) C 上の点 (-3, -6) を通り C に接する直線は，y = 48x + 138 と y = -(33/4)x - 123/4 の
2本である。 -/
theorem part2 (l : Set (ℝ × ℝ)) :
    IsTangentThrough l ↔
      l = {X | X.2 = 48 * X.1 + 138} ∨ l = {X | X.2 = -(33 / 4) * X.1 - 123 / 4} := by
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    rcases (mem_tangent_iff t).1 h with rfl | rfl
    · exact Or.inl tangent_neg_three
    · exact Or.inr tangent_nine_half
  · rintro (rfl | rfl)
    · exact ⟨⟨-3, tangent_neg_three.symm⟩, by norm_num⟩
    · exact ⟨⟨9 / 2, tangent_nine_half.symm⟩, by norm_num⟩

end NyushiMath.Hokkaido.Y2025.Humanities.Problem01
