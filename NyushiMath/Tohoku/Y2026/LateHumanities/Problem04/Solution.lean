module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 東北大学 2026年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateHumanities.Problem04

open MeasureTheory

/-- f(x) = 6x³ - 15x² + 8x - 15。 -/
def f (x : ℝ) : ℝ := 6 * x ^ 3 - 15 * x ^ 2 + 8 * x - 15

/-- g(x) = -16x²。 -/
def g (x : ℝ) : ℝ := -16 * x ^ 2

/-- 曲線 C: y = f(x)。 -/
def C : Set (ℝ × ℝ) := {X | X.2 = f X.1}

/-- 放物線 C': y = g(x)。 -/
def C' : Set (ℝ × ℝ) := {X | X.2 = g X.1}

/-- 点 (t, f(t)) における曲線 C の接線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 ℓ：点 (0, f(0)) における曲線 C の接線。 -/
noncomputable def ℓ : Set (ℝ × ℝ) := tangent 0

/-- ℓ の方程式が y = ax + b である。 -/
def IsEqOfℓ (a b : ℝ) : Prop := {X : ℝ × ℝ | X.2 = a * X.1 + b} = ℓ

/-- 点 P(p, f(p)) は直線 ℓ と曲線 C の共有点のうち，点 (0, f(0)) と異なるもの。 -/
def IsP (p : ℝ) : Prop := (p, f p) ∈ ℓ ∩ C ∧ (p, f p) ≠ (0, f 0)

/-- 点 Q(q, g(q)) は直線 ℓ と放物線 C' の共有点のうち，x 座標が正のもの。 -/
def IsQ (q : ℝ) : Prop := (q, g q) ∈ ℓ ∩ C' ∧ 0 < q

open Set

/-- f'(x) = 18x² - 30x + 8。 -/
theorem deriv_f (x : ℝ) : deriv f x = 18 * x ^ 2 - 30 * x + 8 := by
  have : HasDerivAt f (6 * (3 * x ^ 2) - 15 * (2 * x) + 8) x := by
    rw [show f = fun x ↦ 6 * x ^ 3 - 15 * x ^ 2 + 8 * x - 15 from rfl]
    have := (((hasDerivAt_pow 3 x).const_mul 6).sub ((hasDerivAt_pow 2 x).const_mul 15)).add
      ((hasDerivAt_id x).const_mul 8)
    simpa using this.sub_const 15
  rw [this.deriv]
  ring

/-- f'(0) = 8，f(0) = -15 より，接線 ℓ は y = 8x - 15。 -/
theorem ℓ_eq : ℓ = {X : ℝ × ℝ | X.2 = 8 * X.1 - 15} := by
  ext X
  simp only [ℓ, tangent, deriv_f, f, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- f(x) - (8x - 15) = 3x²(2x - 5)。 -/
theorem f_sub_ℓ (x : ℝ) : f x - (8 * x - 15) = 3 * x ^ 2 * (2 * x - 5) := by
  unfold f
  ring

/-- g(x) - (8x - 15) = -(4x - 3)(4x + 5)。 -/
theorem g_sub_ℓ (x : ℝ) : g x - (8 * x - 15) = -((4 * x - 3) * (4 * x + 5)) := by
  unfold g
  ring

/-- (1) a = 8，b = -15，p = 5/2，q = 3/4。 -/
theorem part1 :
    (∀ a b, IsEqOfℓ a b ↔ a = 8 ∧ b = -15) ∧ (∀ p, IsP p ↔ p = 5 / 2) ∧
      ∀ q, IsQ q ↔ q = 3 / 4 := by
  refine ⟨fun a b ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · rw [IsEqOfℓ, ℓ_eq]
    constructor
    · intro h
      have h0 := (Set.ext_iff.1 h (0, b)).1 (by simp)
      have h1 := (Set.ext_iff.1 h (1, a + b)).1 (by simp)
      simp only [mem_ofPred_eq] at h0 h1
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      ext X
      simp only [mem_ofPred_eq]
      constructor <;> intro h <;> linarith
  · simp only [IsP, ℓ_eq, C, mem_inter_iff, mem_ofPred_eq, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h, -⟩, hp⟩
      have h' : 3 * p ^ 2 * (2 * p - 5) = 0 := by rw [← f_sub_ℓ]; linarith
      rcases mul_eq_zero.1 h' with h' | h'
      · have hp0 : p = 0 := by simpa using h'
        exact absurd ⟨hp0, by rw [hp0]⟩ hp
      · linarith
    · rintro rfl
      norm_num [f]
  · simp only [IsQ, ℓ_eq, C', mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h, -⟩, hq⟩
      have h' : (4 * q - 3) * (4 * q + 5) = 0 := by linarith [g_sub_ℓ q]
      rcases mul_eq_zero.1 h' with h' | h'
      · linarith
      · linarith
    · rintro rfl
      norm_num [g]

/-- f(x) - g(x) = (x - 1)(6x² + 7x + 15)。 -/
theorem f_sub_g (x : ℝ) : f x - g x = (x - 1) * (6 * x ^ 2 + 7 * x + 15) := by
  unfold f g
  ring

/-- 6x² + 7x + 15 は最高次係数が正で判別式 7² - 4·6·15 = -311 < 0 だから，常に正。 -/
theorem quadratic_pos (x : ℝ) : 0 < 6 * x ^ 2 + 7 * x + 15 := by
  nlinarith [sq_nonneg (12 * x + 7)]

/-- f(x) = g(x) となるのは x = 1 のときに限る。 -/
theorem f_eq_g_iff (x : ℝ) : f x = g x ↔ x = 1 := by
  constructor
  · intro h
    have h' : (x - 1) * (6 * x ^ 2 + 7 * x + 15) = 0 := by rw [← f_sub_g, h, sub_self]
    have := (mul_eq_zero.1 h').resolve_right (quadratic_pos x).ne'
    linarith
  · rintro rfl
    norm_num [f, g]

/-- (2) 曲線 C と曲線 C' の共有点は点 (1, -16) のみ。 -/
theorem part2 : C ∩ C' = {(1, -16)} := by
  ext ⟨x, y⟩
  simp only [C, C', mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : x = 1 := (f_eq_g_iff x).1 (h₁.symm.trans h₂)
    subst hx
    refine ⟨rfl, ?_⟩
    rw [h₂]
    norm_num [g]
  · rintro ⟨rfl, rfl⟩
    norm_num [f, g]

/-- 連立不等式 x ≥ 0，y ≤ ax + b，y ≥ f(x)，y ≤ g(x) の表す領域。 -/
def region (a b : ℝ) : Set (ℝ × ℝ) :=
  {X | 0 ≤ X.1 ∧ X.2 ≤ a * X.1 + b ∧ f X.1 ≤ X.2 ∧ X.2 ≤ g X.1}

/-- f(x) ≤ g(x) ならば x ≤ 1（(2) の因数分解から）。 -/
theorem le_one_of_f_le_g {x : ℝ} (h : f x ≤ g x) : x ≤ 1 := by
  have h' : (x - 1) * (6 * x ^ 2 + 7 * x + 15) ≤ 0 := by rw [← f_sub_g]; linarith
  by_contra hx
  push Not at hx
  nlinarith [mul_pos (sub_pos.2 hx) (quadratic_pos x)]

/-- x ≤ 1 ならば f(x) ≤ g(x)。 -/
theorem f_le_g {x : ℝ} (hx : x ≤ 1) : f x ≤ g x := by
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (quadratic_pos x).le
  linarith [f_sub_g x]

/-- x ≤ 5/2 ならば f(x) ≤ 8x - 15。 -/
theorem f_le_ℓ {x : ℝ} (hx : x ≤ 5 / 2) : f x ≤ 8 * x - 15 := by
  have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 3 * x ^ 2)
    (by linarith : 2 * x - 5 ≤ 0)
  linarith [f_sub_ℓ x]

/-- 領域は 0 ≤ x ≤ 1 で f(x) ≤ y ≤ min(8x - 15, g(x)) の部分。 -/
theorem region_eq : region 8 (-15) =
    {X : ℝ × ℝ | X.1 ∈ Icc 0 1 ∧ X.2 ∈ Icc (f X.1) (min (8 * X.1 - 15) (g X.1))} := by
  ext ⟨x, y⟩
  simp only [region, mem_ofPred_eq, mem_Icc, le_min_iff]
  constructor
  · rintro ⟨h₀, hℓ, hf, hg⟩
    exact ⟨⟨h₀, le_one_of_f_le_g (hf.trans hg)⟩, hf, by linarith, hg⟩
  · rintro ⟨⟨h₀, -⟩, hf, hℓ, hg⟩
    exact ⟨h₀, by linarith, hf, hg⟩

/-- 0 ≤ x ≤ 3/4 では 8x - 15 ≤ g(x) だから，上端は接線 y = 8x - 15。 -/
theorem min_eq_ℓ {x : ℝ} (hx : x ∈ Icc 0 (3 / 4)) : min (8 * x - 15) (g x) = 8 * x - 15 := by
  refine min_eq_left ?_
  have := mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2] : 4 * x - 3 ≤ 0)
    (by linarith [hx.1] : 0 ≤ 4 * x + 5)
  linarith [g_sub_ℓ x]

/-- 3/4 ≤ x ≤ 1 では g(x) ≤ 8x - 15 だから，上端は放物線 y = g(x)。 -/
theorem min_eq_g {x : ℝ} (hx : x ∈ Icc (3 / 4) 1) : min (8 * x - 15) (g x) = g x := by
  refine min_eq_right ?_
  have := mul_nonneg (by linarith [hx.1] : 0 ≤ 4 * x - 3) (by linarith [hx.1] : 0 ≤ 4 * x + 5)
  linarith [g_sub_ℓ x]

/-- ∫_0^{3/4} ((8x - 15) - f(x)) dx = ∫_0^{3/4} (15x² - 6x³) dx = 837/512。 -/
theorem integral_ℓ_sub_f : ∫ x in (0 : ℝ)..3 / 4, ((8 * x - 15) - f x) = 837 / 512 := by
  have : (fun x ↦ (8 * x - 15) - f x) = fun x : ℝ ↦ 15 * x ^ 2 - 6 * x ^ 3 := by
    funext x
    unfold f
    ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- ∫_{3/4}^1 (g(x) - f(x)) dx = ∫_{3/4}^1 (-6x³ - x² - 8x + 15) dx = 1201/1536。 -/
theorem integral_g_sub_f : ∫ x in (3 / 4 : ℝ)..1, (g x - f x) = 1201 / 1536 := by
  have : (fun x ↦ g x - f x) = fun x : ℝ ↦ 15 - 8 * x - x ^ 2 - 6 * x ^ 3 := by
    funext x
    unfold f g
    ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- x = 3/4 で積分を分けて，∫_0^1 (min(8x - 15, g(x)) - f(x)) dx = 837/512 + 1201/1536 = 29/12。 -/
theorem integral_min_sub_f : ∫ x in (0 : ℝ)..1, (min (8 * x - 15) (g x) - f x) = 29 / 12 := by
  have hc : Continuous fun x ↦ min (8 * x - 15) (g x) - f x := by unfold f g; fun_prop
  have h₁ : ∫ x in (0 : ℝ)..3 / 4, (min (8 * x - 15) (g x) - f x) = 837 / 512 := by
    rw [← integral_ℓ_sub_f]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [min_eq_ℓ hx]
  have h₂ : ∫ x in (3 / 4 : ℝ)..1, (min (8 * x - 15) (g x) - f x) = 1201 / 1536 := by
    rw [← integral_g_sub_f]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [min_eq_g hx]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h₁, h₂]
  norm_num

/-- (3) ℓ の方程式が y = ax + b のとき，連立不等式の表す領域の面積 S は 29/12。 -/
theorem part3 (a b : ℝ) (hab : IsEqOfℓ a b) : (volume (region a b)).toReal = 29 / 12 := by
  obtain ⟨rfl, rfl⟩ := (part1.1 a b).1 hab
  have hf : Continuous f := by unfold f; fun_prop
  have hc : Continuous fun x ↦ min (8 * x - 15) (g x) := by unfold g; fun_prop
  rw [region_eq]
  exact (NyushiMath.area_between hf.measurable hc.measurable zero_le_one hf.integrableOn_Icc
    hc.integrableOn_Icc fun x hx ↦ le_min (f_le_ℓ (by linarith [hx.2])) (f_le_g hx.2)).trans
    integral_min_sub_f

namespace Alt.Subtraction

/-- ∫_0^1 ((8x - 15) - f(x)) dx = ∫_0^1 (15x² - 6x³) dx = 7/2（接線と曲線 C の間の面積）。 -/
theorem integral_ℓ_sub_f_zero_one : ∫ x in (0 : ℝ)..1, ((8 * x - 15) - f x) = 7 / 2 := by
  have : (fun x ↦ (8 * x - 15) - f x) = fun x : ℝ ↦ 15 * x ^ 2 - 6 * x ^ 3 := by
    funext x
    unfold f
    ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- ∫_{3/4}^1 ((8x - 15) - g(x)) dx = ∫_{3/4}^1 (16x² + 8x - 15) dx = 13/12（接線が放物線
C' より上に出る部分の面積）。 -/
theorem integral_ℓ_sub_g : ∫ x in (3 / 4 : ℝ)..1, ((8 * x - 15) - g x) = 13 / 12 := by
  have : (fun x ↦ (8 * x - 15) - g x) = fun x : ℝ ↦ 16 * x ^ 2 + 8 * x - 15 := by
    funext x
    unfold g
    ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- 接線と上端 min(8x - 15, g(x)) の差は 0 ≤ x ≤ 3/4 で 0，3/4 ≤ x ≤ 1 で (8x - 15) - g(x)
だから，∫_0^1 ((8x - 15) - min(8x - 15, g(x))) dx = ∫_{3/4}^1 ((8x - 15) - g(x)) dx。 -/
theorem integral_ℓ_sub_min :
    ∫ x in (0 : ℝ)..1, ((8 * x - 15) - min (8 * x - 15) (g x)) =
      ∫ x in (3 / 4 : ℝ)..1, ((8 * x - 15) - g x) := by
  have hc : Continuous fun x ↦ (8 * x - 15) - min (8 * x - 15) (g x) := by unfold g; fun_prop
  have h₁ : ∫ x in (0 : ℝ)..3 / 4, ((8 * x - 15) - min (8 * x - 15) (g x)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [min_eq_ℓ hx, sub_self]
  have h₂ : ∫ x in (3 / 4 : ℝ)..1, ((8 * x - 15) - min (8 * x - 15) (g x)) =
      ∫ x in (3 / 4 : ℝ)..1, ((8 * x - 15) - g x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [min_eq_g hx]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h₁, h₂, zero_add]

/-- 接線と曲線 C の間の面積から，接線が放物線より上に出る部分を引いて，
∫_0^1 (min(8x - 15, g(x)) - f(x)) dx = 7/2 - 13/12 = 29/12。 -/
theorem integral_min_sub_f_eq_sub :
    ∫ x in (0 : ℝ)..1, (min (8 * x - 15) (g x) - f x) = 29 / 12 := by
  have h : (fun x ↦ min (8 * x - 15) (g x) - f x) =
      fun x ↦ ((8 * x - 15) - f x) - ((8 * x - 15) - min (8 * x - 15) (g x)) := by
    funext x
    ring
  have hf : Continuous fun x ↦ (8 * x - 15) - f x := by unfold f; fun_prop
  have hc : Continuous fun x ↦ (8 * x - 15) - min (8 * x - 15) (g x) := by unfold g; fun_prop
  rw [h, intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_ℓ_sub_f_zero_one, integral_ℓ_sub_min, integral_ℓ_sub_g]
  norm_num

/-- (3) 別解（接線との間の面積から余分な部分を引く）：ℓ の方程式が y = ax + b のとき，
連立不等式の表す領域の面積 S は 29/12。 -/
theorem part3 (a b : ℝ) (hab : IsEqOfℓ a b) : (volume (region a b)).toReal = 29 / 12 := by
  obtain ⟨rfl, rfl⟩ := (Problem04.part1.1 a b).1 hab
  have hf : Continuous f := by unfold f; fun_prop
  have hc : Continuous fun x ↦ min (8 * x - 15) (g x) := by unfold g; fun_prop
  rw [region_eq]
  exact (NyushiMath.area_between hf.measurable hc.measurable zero_le_one hf.integrableOn_Icc
    hc.integrableOn_Icc fun x hx ↦ le_min (f_le_ℓ (by linarith [hx.2])) (f_le_g hx.2)).trans
    integral_min_sub_f_eq_sub

end Alt.Subtraction

end NyushiMath.Tohoku.Y2026.LateHumanities.Problem04
