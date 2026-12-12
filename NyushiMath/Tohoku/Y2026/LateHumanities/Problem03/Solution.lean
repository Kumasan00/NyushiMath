module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateHumanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateHumanities.Problem03

/-- 4次方程式の左辺 x⁴ + ax³ + bx² + cx + d。 -/
def f (a b c d x : ℝ) : ℝ := x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d

/-- 条件 (i)：方程式 f(x) = 0 は 1 と -1 を解にもち，かつこれら以外の実数を解にもたない。 -/
def Cond1 (a b c d : ℝ) : Prop :=
  f a b c d 1 = 0 ∧ f a b c d (-1) = 0 ∧ ∀ x : ℝ, f a b c d x = 0 → x = 1 ∨ x = -1

/-- 条件 (ii)：a² + b² - c² = 2d + 2。 -/
def Cond2 (a b c d : ℝ) : Prop := a ^ 2 + b ^ 2 - c ^ 2 = 2 * d + 2

/-- 条件 (iii)：a² = 3(bc + cd + bd)。 -/
def Cond3 (a b c d : ℝ) : Prop := a ^ 2 = 3 * (b * c + c * d + b * d)

/-- f(1) = 0，f(-1) = 0 ならば c = -a，d = -1 - b。 -/
theorem c_eq_and_d_eq {a b c d : ℝ} (h₁ : f a b c d 1 = 0) (h₂ : f a b c d (-1) = 0) :
    c = -a ∧ d = -1 - b := by
  unfold f at h₁ h₂
  constructor <;> linarith

/-- c = -a，d = -1 - b のとき，f(x) = (x² - 1)(x² + ax + b + 1) と因数分解できる。 -/
theorem f_eq_mul (a b x : ℝ) :
    f a b (-a) (-1 - b) x = (x ^ 2 - 1) * (x ^ 2 + a * x + (b + 1)) := by
  unfold f
  ring

/-- c = -a，d = -1 - b のとき，条件 (ii) から b = 0 または b = -2。 -/
theorem b_eq_of_cond2 {a b : ℝ} (h : Cond2 a b (-a) (-1 - b)) : b = 0 ∨ b = -2 := by
  unfold Cond2 at h
  have : b * (b + 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- c = -a，d = -1 - b のとき，条件 (iii) は a² = 3(a - b - b²)。 -/
theorem cond3_iff (a b : ℝ) : Cond3 a b (-a) (-1 - b) ↔ a ^ 2 = 3 * (a - b - b ^ 2) := by
  unfold Cond3
  constructor <;> intro h <;> linarith

/-- (a, b) = (3, 0) のとき，x² + 3x + 1 = 0 の解 (-3 + √5)/2 は ±1 と異なる解なので，
条件 (i) を満たさない。 -/
theorem not_cond1_three_zero : ¬ Cond1 3 0 (-3) (-1 - 0) := by
  rintro ⟨-, -, h⟩
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hroot : f 3 0 (-3) (-1 - 0) ((-3 + √5) / 2) = 0 := by
    rw [f_eq_mul]
    apply mul_eq_zero_of_right
    nlinarith
  rcases h _ hroot with h | h
  · have : √5 = 5 := by linarith
    nlinarith
  · have : √5 = 1 := by linarith
    nlinarith

/-- (0, 0, 0, -1) は条件 (i) を満たす：x⁴ - 1 = 0 の実数解は ±1 だけ。 -/
theorem cond1_zero : Cond1 0 0 0 (-1) := by
  refine ⟨by norm_num [f], by norm_num [f], fun x hx ↦ ?_⟩
  have : (x - 1) * ((x + 1) * (x ^ 2 + 1)) = 0 := by unfold f at hx; linarith
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inr (by linarith)
  · nlinarith [sq_nonneg x]

/-- 条件 (i)，(ii)，(iii) を同時に満たす組 (a, b, c, d) は (0, 0, 0, -1) だけである。 -/
theorem main :
    {t : ℝ × ℝ × ℝ × ℝ | Cond1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ Cond2 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
        Cond3 t.1 t.2.1 t.2.2.1 t.2.2.2} =
      {(0, 0, 0, -1)} := by
  ext ⟨a, b, c, d⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := c_eq_and_d_eq h1.1 h1.2.1
    rw [cond3_iff] at h3
    rcases b_eq_of_cond2 h2 with rfl | rfl
    · have : a * (a - 3) = 0 := by linarith
      rcases mul_eq_zero.1 this with rfl | ha
      · norm_num
      · obtain rfl : a = 3 := by linarith
        exact absurd h1 not_cond1_three_zero
    · nlinarith [sq_nonneg (2 * a - 3)]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨cond1_zero, by norm_num [Cond2], by norm_num [Cond3]⟩

end NyushiMath.Tohoku.Y2026.LateHumanities.Problem03
