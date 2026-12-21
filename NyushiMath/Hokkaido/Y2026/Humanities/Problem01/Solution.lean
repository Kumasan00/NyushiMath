module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Integral
import NyushiMath.Lib.LocalExtremum

/-!
# 北海道大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem01

/-- 関数 f(x) = x³ - 2x²。 -/
def f (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2

/-- f'(x) = 3x² - 4x。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (3 * x ^ 2 - 4 * x) x := by
  have h := (hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 2)
  convert h using 1
  · ext y
    simp [f]
  · simp
    ring

/-- f'(x) = x(3x - 4)。 -/
theorem deriv_f (x : ℝ) : deriv f x = x * (3 * x - 4) := by
  rw [(hasDerivAt_f x).deriv]
  ring

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- f'(x) = 0 となるのは x = 0, 4/3。 -/
theorem deriv_f_eq_zero_iff (x : ℝ) : deriv f x = 0 ↔ x = 0 ∨ x = 4 / 3 := by
  rw [deriv_f]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- x < 0 で f'(x) > 0 だから，f は x ≤ 0 で増加する。 -/
theorem strictMonoOn_Iic : StrictMonoOn f (Set.Iic 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) continuous_f.continuousOn
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv_f]
  exact mul_pos_of_neg_of_neg hx (by linarith)

/-- 0 < x < 4/3 で f'(x) < 0 だから，f は 0 ≤ x ≤ 4/3 で減少する。 -/
theorem strictAntiOn_Icc : StrictAntiOn f (Set.Icc 0 (4 / 3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f]
  exact mul_neg_of_pos_of_neg hx.1 (by linarith)

/-- x > 4/3 で f'(x) > 0 だから，f は x ≥ 4/3 で増加する。 -/
theorem strictMonoOn_Ici : StrictMonoOn f (Set.Ici (4 / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f.continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f]
  exact mul_pos (by linarith) (by linarith)

/-- f は x = 0 で極大（x ≤ 0 で増加，0 ≤ x ≤ 4/3 で減少）。 -/
theorem isLocalMax_zero : IsLocalMax f 0 :=
  isLocalMax_of_mono_anti (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 4 / 3)
    (strictMonoOn_Iic.monotoneOn.mono Set.Ioc_subset_Iic_self)
    (strictAntiOn_Icc.antitoneOn.mono Set.Ico_subset_Icc_self)

/-- f は x = 4/3 で極小（0 ≤ x ≤ 4/3 で減少，x ≥ 4/3 で増加）。 -/
theorem isLocalMin_four_thirds : IsLocalMin f (4 / 3) :=
  isLocalMin_of_anti_mono (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (4 / 3 : ℝ) < 2)
    (strictAntiOn_Icc.antitoneOn.mono Set.Ioc_subset_Icc_self)
    (strictMonoOn_Ici.monotoneOn.mono Set.Ico_subset_Ici_self)

/-- f は x = 4/3 で極大でない（x > 4/3 で f(x) > f(4/3)）。 -/
theorem not_isLocalMax_four_thirds : ¬IsLocalMax f (4 / 3) :=
  NyushiMath.not_isLocalMax_of_right (eventually_nhdsWithin_of_forall fun y (hy : 4 / 3 < y) ↦
    strictMonoOn_Ici (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy)

/-- f は x = 0 で極小でない（0 < x < 4/3 で f(x) < f(0)）。 -/
theorem not_isLocalMin_zero : ¬IsLocalMin f 0 :=
  NyushiMath.not_isLocalMin_of_strictAntiOn ⟨le_rfl, by norm_num⟩ strictAntiOn_Icc

/-- f が極大となるのは x = 0 のときだけ。 -/
theorem setOf_isLocalMax : {x | IsLocalMax f x} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases (deriv_f_eq_zero_iff x).1 h.deriv_eq_zero with rfl | rfl
    · rfl
    · exact absurd h not_isLocalMax_four_thirds
  · rintro rfl
    exact isLocalMax_zero

/-- f が極小となるのは x = 4/3 のときだけ。 -/
theorem setOf_isLocalMin : {x | IsLocalMin f x} = {4 / 3} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases (deriv_f_eq_zero_iff x).1 h.deriv_eq_zero with rfl | rfl
    · exact absurd h not_isLocalMin_zero
    · rfl
  · rintro rfl
    exact isLocalMin_four_thirds

/-- (1) f の極大値は 0 だけ，極小値は -32/27 だけである。 -/
theorem part1 :
    f '' {x | IsLocalMax f x} = {0} ∧ f '' {x | IsLocalMin f x} = {-32 / 27} := by
  rw [setOf_isLocalMax, setOf_isLocalMin, Set.image_singleton, Set.image_singleton]
  constructor <;> norm_num [f]

/-- f(x) = x²(x - 2)。 -/
theorem f_eq (x : ℝ) : f x = x ^ 2 * (x - 2) := by
  unfold f
  ring

/-- a > 2 のとき f(a) = a²(a - 2) > 0 = f(0)。 -/
theorem f_pos {a : ℝ} (ha : 2 < a) : 0 < f a := by
  rw [f_eq]
  exact mul_pos (by positivity) (by linarith)

/-- (2) a > 2 のとき，0 ≤ x ≤ a における f(x) の最大値は a³ - 2a²。 -/
theorem part2 (a : ℝ) (ha : 2 < a) : IsGreatest (f '' Set.Icc 0 a) (a ^ 3 - 2 * a ^ 2) := by
  refine ⟨⟨a, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, ⟨hx₀, hxa⟩, rfl⟩
  change f x ≤ f a
  -- 0 ≤ x ≤ 4/3 で減少，4/3 ≤ x ≤ a で増加するから，f(x) ≤ max(f(0), f(a)) で，f(0) = 0 < f(a)
  have := NyushiMath.le_max_of_antitoneOn_of_monotoneOn strictAntiOn_Icc.antitoneOn
    (strictMonoOn_Ici.monotoneOn.mono Set.Icc_subset_Ici_self) ⟨hx₀, hxa⟩
  have h0 : f 0 = 0 := by norm_num [f]
  rwa [h0, max_eq_right (f_pos ha).le] at this

/-- f の原始関数 F(x) = x⁴/4 - 2x³/3 による定積分：∫_b^c f(x) dx = F(c) - F(b)。 -/
theorem integral_f (b c : ℝ) :
    ∫ x in b..c, f x = (c ^ 4 / 4 - 2 * c ^ 3 / 3) - (b ^ 4 / 4 - 2 * b ^ 3 / 3) := by
  simp only [f]
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_pow 3)
      ((intervalIntegral.intervalIntegrable_pow 2).const_mul 2),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  ring

/-- 0 ≤ x ≤ 2 では f(x) = x²(x - 2) ≤ 0。 -/
theorem f_nonpos {x : ℝ} (hx : x ∈ Set.Icc 0 2) : f x ≤ 0 := by
  rw [f_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.2])

/-- x ≥ 2 では f(x) = x²(x - 2) ≥ 0。 -/
theorem f_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ f x := by
  rw [f_eq]
  exact mul_nonneg (by positivity) (by linarith)

/-- (3) a > 2 のとき，∫₀^a |f(x)| dx = a⁴/4 - 2a³/3 + 8/3。 -/
theorem part3 (a : ℝ) (ha : 2 < a) :
    ∫ x in (0 : ℝ)..a, |f x| = a ^ 4 / 4 - 2 * a ^ 3 / 3 + 8 / 3 := by
  -- f(x) の符号が変わる x = 2 で区間を分けて，∫₀^a |f(x)| dx = -∫₀² f(x) dx + ∫₂^a f(x) dx
  rw [NyushiMath.integral_abs_of_nonpos_of_nonneg (by norm_num) ha.le
    (continuous_f.intervalIntegrable _ _) (fun x hx ↦ f_nonpos hx) (fun x hx ↦ f_nonneg hx.1),
    integral_f, integral_f]
  ring

namespace Alt.Factorization

/-- f(a) - f(x) = (a - x){(a - 2)(a + x) + x²}。 -/
theorem f_sub_f (a x : ℝ) : f a - f x = (a - x) * ((a - 2) * (a + x) + x ^ 2) := by
  unfold f
  ring

/-- (2) 別解（因数分解）：a > 2 のとき，0 ≤ x ≤ a における f(x) の最大値は a³ - 2a²。 -/
theorem part2 (a : ℝ) (ha : 2 < a) : IsGreatest (f '' Set.Icc 0 a) (a ^ 3 - 2 * a ^ 2) := by
  refine ⟨⟨a, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, ⟨hx₀, hxa⟩, rfl⟩
  change f x ≤ f a
  have h : 0 ≤ (a - x) * ((a - 2) * (a + x) + x ^ 2) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg x))
  linarith [f_sub_f a x]

end Alt.Factorization

end NyushiMath.Hokkaido.Y2026.Humanities.Problem01
