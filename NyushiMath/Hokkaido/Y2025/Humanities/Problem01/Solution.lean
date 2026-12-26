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

/-- (1) f が極大値をとるのは x = -1 のときだけで極大値は 38，極小値をとるのは x = 5 のときだけで
極小値は -70。 -/
theorem part1 :
    {x | IsLocalMax f x} = {-1} ∧ {x | IsLocalMin f x} = {5} ∧ f (-1) = 38 ∧ f 5 = -70 := by
  obtain ⟨hmax, hmin⟩ := NyushiMath.setOf_isLocalExtr_eq_of_mono_anti_mono (by norm_num)
    strictMonoOn_Iic strictAntiOn_Icc strictMonoOn_Ici
  exact ⟨hmax, hmin, by norm_num [f], by norm_num [f]⟩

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

namespace Alt.DoubleRoot

/-- 点 (-3, -6) は C 上にあるので，C と直線 y = m(x + 3) - 6 の交点の x 座標の方程式は
(x + 3)(x² - 9x + 12 - m) = 0 と因数分解できる。 -/
theorem f_sub_line (m x : ℝ) :
    f x - (m * (x + 3) - 6) = (x + 3) * (x ^ 2 - 9 * x + 12 - m) := by
  rw [f]
  ring

/-- 直線 y = m(x + 3) - 6 が C と x = t の点で接する ⟺ 交点の x 座標の方程式
f(x) - {m(x + 3) - 6} = 0 が t を重解にもつ。 -/
theorem line_eq_tangent_iff (m t : ℝ) :
    {X : ℝ × ℝ | X.2 = m * (X.1 + 3) - 6} = tangent t ↔
      ∃ u, ∀ x, f x - (m * (x + 3) - 6) = (x - t) ^ 2 * (x - u) := by
  constructor
  · -- f(x) と接線の式の差は (x - t)²(x + 2t - 6)
    intro h
    refine ⟨6 - 2 * t, fun x ↦ ?_⟩
    have hx : ((x, m * (x + 3) - 6) : ℝ × ℝ) ∈ tangent t := h ▸ rfl
    simp only [tangent, Set.mem_ofPred_eq, (hasDerivAt_f t).deriv] at hx
    rw [hx, f, f]
    ring
  · -- 両辺の x²，x の係数と定数項を比べると，u = 6 - 2t，m = f'(t) で，直線は接線に一致する
    rintro ⟨u, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h (-1)
    simp only [f] at h0 h1 h2
    have hu : u = 6 - 2 * t := by linear_combination (h1 + h2) / 2 - h0
    subst hu
    have hm : m = 3 * t ^ 2 - 12 * t - 15 := by linear_combination (h2 - h1) / 2
    ext X
    simp only [tangent, Set.mem_ofPred_eq, (hasDerivAt_f t).deriv, f]
    subst hm
    constructor <;> intro hX <;> rw [hX]
    · linear_combination -h0
    · linear_combination h0

/-- (x + 3)(x² - 9x + 12 - m) = 0 が重解をもつ ⟺ m = 48（x² - 9x + 12 - m が x = -3 を解にもつ）
または m = -33/4（x² - 9x + 12 - m = 0 が重解をもつ）。 -/
theorem exists_double_root_iff (m : ℝ) :
    (∃ t u, ∀ x : ℝ, (x + 3) * (x ^ 2 - 9 * x + 12 - m) = (x - t) ^ 2 * (x - u)) ↔
      m = 48 ∨ m = -(33 / 4) := by
  constructor
  · rintro ⟨t, u, h⟩
    -- x = -3 は解なので，重解 t か残りの解 u のどちらかが -3
    have h3 := h (-3)
    rw [neg_add_cancel, zero_mul, eq_comm, mul_eq_zero, sq_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · -- t = -3：x² - 9x + 12 - m = (x + 3)(x - u) となり，x = -3 も解
      left
      obtain rfl : t = -3 := by linarith
      have hq (x : ℝ) (hx : x + 3 ≠ 0) : x ^ 2 - 9 * x + 12 - m = (x + 3) * (x - u) :=
        mul_left_cancel₀ hx (by linear_combination h x)
      linarith [hq 0 (by norm_num), hq 1 (by norm_num)]
    · -- u = -3：x² - 9x + 12 - m = (x - t)² となり，判別式 81 - 4(12 - m) が 0
      right
      obtain rfl : u = -3 := by linarith
      have hq (x : ℝ) (hx : x + 3 ≠ 0) : x ^ 2 - 9 * x + 12 - m = (x - t) ^ 2 :=
        mul_left_cancel₀ hx (by linear_combination h x)
      have h0 := hq 0 (by norm_num)
      have ht : t = 9 / 2 := by linarith [hq 1 (by norm_num)]
      subst ht
      linarith
  · rintro (rfl | rfl)
    · exact ⟨-3, 12, fun x ↦ by ring⟩
    · exact ⟨9 / 2, -3, fun x ↦ by ring⟩

/-- 点 (-3, -6) を通り C に接する直線は，傾き m が，方程式 (x + 3)(x² - 9x + 12 - m) = 0 が重解をもつ
値である直線 y = m(x + 3) - 6（C の接線は x 軸に垂直でない）。 -/
theorem isTangentThrough_iff (l : Set (ℝ × ℝ)) :
    IsTangentThrough l ↔ ∃ m : ℝ, l = {X | X.2 = m * (X.1 + 3) - 6} ∧
      ∃ t u, ∀ x : ℝ, (x + 3) * (x ^ 2 - 9 * x + 12 - m) = (x - t) ^ 2 * (x - u) := by
  simp only [← f_sub_line, ← line_eq_tangent_iff]
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    have hl : tangent t = {X | X.2 = deriv f t * (X.1 + 3) - 6} := by
      simp only [tangent, Set.mem_ofPred_eq] at h
      ext X
      simp only [tangent, Set.mem_ofPred_eq]
      constructor <;> intro hX <;> linarith
    exact ⟨deriv f t, hl, t, hl.symm⟩
  · rintro ⟨m, rfl, t, h⟩
    exact ⟨⟨t, h⟩, by norm_num⟩

/-- (2) 別解（重解条件）：C 上の点 (-3, -6) を通り C に接する直線は，y = 48x + 138 と
y = -(33/4)x - 123/4 の2本である。 -/
theorem part2 (l : Set (ℝ × ℝ)) :
    IsTangentThrough l ↔
      l = {X | X.2 = 48 * X.1 + 138} ∨ l = {X | X.2 = -(33 / 4) * X.1 - 123 / 4} := by
  have h1 : {X : ℝ × ℝ | X.2 = 48 * (X.1 + 3) - 6} = {X | X.2 = 48 * X.1 + 138} := by
    simp only [show ∀ x : ℝ, 48 * (x + 3) - 6 = 48 * x + 138 from fun x ↦ by ring]
  have h2 : {X : ℝ × ℝ | X.2 = -(33 / 4) * (X.1 + 3) - 6} =
      {X | X.2 = -(33 / 4) * X.1 - 123 / 4} := by
    simp only [show ∀ x : ℝ, -(33 / 4) * (x + 3) - 6 = -(33 / 4) * x - 123 / 4 from
      fun x ↦ by ring]
  simp only [isTangentThrough_iff, exists_double_root_iff, and_or_left, exists_or,
    exists_eq_right, h1, h2]

end Alt.DoubleRoot

end NyushiMath.Hokkaido.Y2025.Humanities.Problem01
