module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem02

open Real

/-- 数列 {xₙ}，{yₙ} の定義：x₁ = 0，y₁ = 1，x_{n+1} = a xₙ + b yₙ，y_{n+1} = c xₙ + d yₙ
(n = 1, 2, 3, …)。 -/
def Seq (a b c d : ℝ) (x y : ℕ → ℝ) : Prop :=
  x 1 = 0 ∧ y 1 = 1 ∧
    ∀ n ≥ 1, x (n + 1) = a * x n + b * y n ∧ y (n + 1) = c * x n + d * y n

/-- 条件：x₂ = -2 sin θ，y₂ = 2 cos θ，x₃ = -4 sin 2θ，y₃ = 4 cos 2θ。 -/
def Cond (θ : ℝ) (x y : ℕ → ℝ) : Prop :=
  x 2 = -2 * sin θ ∧ y 2 = 2 * cos θ ∧ x 3 = -4 * sin (2 * θ) ∧ y 3 = 4 * cos (2 * θ)

/-- θ = π/2 のとき，条件を満たす a, b, c, d と数列 {xₙ}，{yₙ} が存在する。 -/
theorem exists_of_eq_pi_div_two :
    ∃ (a b c d : ℝ) (x y : ℕ → ℝ), Seq a b c d x y ∧ Cond (π / 2) x y := by
  sorry

/-- 0 < θ < π のとき，条件を満たす a, b, c, d と数列 {xₙ}，{yₙ} が存在する。 -/
theorem exists_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    ∃ (a b c d : ℝ) (x y : ℕ → ℝ), Seq a b c d x y ∧ Cond θ x y := by
  sorry

/-- (1) θ = π/2 のとき，a = 0，b = -2，c = 2，d = 0。 -/
theorem part1 {a b c d : ℝ} {x y : ℕ → ℝ} (hs : Seq a b c d x y) (hc : Cond (π / 2) x y) :
    a = 0 ∧ b = -2 ∧ c = 2 ∧ d = 0 := by
  sorry

/-- (2) 0 < θ < π のとき，a = 2 cos θ，b = -2 sin θ，c = 2 sin θ，d = 2 cos θ。 -/
theorem part2 {θ a b c d : ℝ} {x y : ℕ → ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hs : Seq a b c d x y)
    (hc : Cond θ x y) :
    a = 2 * cos θ ∧ b = -2 * sin θ ∧ c = 2 * sin θ ∧ d = 2 * cos θ := by
  sorry

/-- (3) 0 < θ < π のとき，一般項は xₙ = -2ⁿ⁻¹ sin (n - 1)θ，yₙ = 2ⁿ⁻¹ cos (n - 1)θ
(n = 1, 2, 3, …)。 -/
theorem part3 {θ a b c d : ℝ} {x y : ℕ → ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hs : Seq a b c d x y)
    (hc : Cond θ x y) :
    ∀ n ≥ 1, x n = -2 ^ (n - 1) * sin (((n : ℝ) - 1) * θ) ∧
      y n = 2 ^ (n - 1) * cos (((n : ℝ) - 1) * θ) := by
  sorry

/-- (4) の対象：0 < θ < π で，条件を満たす a, b, c, d と数列 {xₙ}，{yₙ} について
xₙ = 256，yₙ = 0 となる自然数 n と θ の組 (n, θ) 全体。 -/
def pairs : Set (ℕ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.2 ∈ Set.Ioo 0 π ∧
    ∃ (a b c d : ℝ) (x y : ℕ → ℝ), Seq a b c d x y ∧ Cond p.2 x y ∧
      x p.1 = 256 ∧ y p.1 = 0}

/-- (4) xₙ = 256，yₙ = 0 を満たす組は (n, θ) = (9, 3π/16)，(9, 7π/16)，(9, 11π/16)，
(9, 15π/16)。 -/
theorem part4 :
    pairs = {(9, 3 * π / 16), (9, 7 * π / 16), (9, 11 * π / 16), (9, 15 * π / 16)} := by
  sorry

end NyushiMath.Tsukuba.Y2026.General.Problem02
