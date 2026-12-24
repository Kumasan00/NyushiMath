module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem03/README.md)

(2) の多項式 f(x) は `f : ℝ[X]` で表し，x についての恒等式はすべての実数 x で成り立つ等式として書く。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem03

open Polynomial

/-! ### (1) -/

/-- 3次式 P(x) = 3x³ - 9x² + 7x。 -/
def P (x : ℝ) : ℝ := 3 * x ^ 3 - 9 * x ^ 2 + 7 * x

/-- 2次式 Q(x) = 2x² + 1。 -/
def Q (x : ℝ) : ℝ := 2 * x ^ 2 + 1

/-- (1)(i) (あ) 合成関数 P(Q(x)) は多項式 24x⁶ - 4x² + 1 で表される。 -/
theorem part1_1 (x : ℝ) : P (Q x) = 24 * x ^ 6 - 4 * x ^ 2 + 1 := by
  sorry

/-- (1)(ii) G(x) = aₘxᵐ + … + a₁x + a₀，H(x) = bₙxⁿ + … + b₁x + b₀ について，n が自然数で bₙ ≠ 0 の
とき，G(H(x)) = 0 が x についての恒等式ならば，aₘ = … = a₀ = 0 となる。 -/
theorem part1_2 {m n : ℕ} (hn : 1 ≤ n) {a b : ℕ → ℝ} (hb : b n ≠ 0)
    (h : ∀ x : ℝ, ∑ i ∈ Finset.range (m + 1),
      a i * (∑ j ∈ Finset.range (n + 1), b j * x ^ j) ^ i = 0) :
    ∀ i ≤ m, a i = 0 := by
  sorry

/-! ### (2) -/

/-- g(x) = ∫₀ˣ f(t) dt。 -/
noncomputable def g (f : ℝ[X]) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f.eval t

/-- h(x) = ∫ₓ¹ f(t) dt。 -/
noncomputable def h (f : ℝ[X]) (x : ℝ) : ℝ := ∫ t in x..(1 : ℝ), f.eval t

/-- 1つ目の条件の恒等式：g(h(x)) - ({h(x)}³ + b{g(x)}² + ch(x) + d) = 0 が x についての恒等式で
ある。 -/
def IsIdentity (f : ℝ[X]) (b c d : ℝ) : Prop :=
  ∀ x : ℝ, g f (h f x) - (h f x ^ 3 + b * g f x ^ 2 + c * h f x + d) = 0

/-- (2) の設定：f(x) は 0 でない多項式で，g(1) = a とし，2条件「ある定数 b，c，d が存在して恒等式が
成り立つ」「f(1) = 2(1 - a)」が成り立つ。 -/
def Setting (f : ℝ[X]) (a : ℝ) : Prop :=
  f ≠ 0 ∧ g f 1 = a ∧ (∃ b c d, IsIdentity f b c d) ∧ f.eval 1 = 2 * (1 - a)

/-- どの実数 a に対しても，(2) の設定を満たす f(x) が存在する。 -/
theorem exists_setting (a : ℝ) : ∃ f, Setting f a := by
  sorry

/-- (2)(i) (い) g(x) + h(x) = a，(う) g(x) は 3 次式，恒等式が成り立つような定数は
(え) b = -3a，(お) c = -6a² + 4a - 1，(か) d = 3a³ に限る。 -/
theorem part2_1 {f : ℝ[X]} {a : ℝ} (hf : Setting f a) :
    (∀ x, g f x + h f x = a) ∧
      (∃ p : ℝ[X], p.natDegree = 3 ∧ ∀ x, g f x = p.eval x) ∧
      ∀ b c d, IsIdentity f b c d ↔ b = -3 * a ∧ c = -6 * a ^ 2 + 4 * a - 1 ∧ d = 3 * a ^ 3 := by
  sorry

/-- (2)(ii) (き)(く) g(x) が極値をもつための必要十分条件は a < 1/3 または a > 1。このとき，
(け) g(x) が極大値 M をとる x は a - √(3(3a² - 4a + 1))/3 だけで，(こ) 方程式 g(x) = M の解は
この x と x = a + 2√(3(3a² - 4a + 1))/3 である。 -/
theorem part2_2 {f : ℝ[X]} {a : ℝ} (hf : Setting f a) :
    ((∃ x, IsLocalExtr (g f) x) ↔ a < 1 / 3 ∨ 1 < a) ∧
      (a < 1 / 3 ∨ 1 < a →
        {x | IsLocalMax (g f) x} = {a - √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3} ∧
          {x | g f x = g f (a - √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3)} =
            {a - √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3,
              a + 2 * √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3}) := by
  sorry

/-- 曲線 y = g(x) 上の点 (t, g(t)) における接線：点 (t, g(t)) を通り，傾きが微分係数 g'(t) の直線。 -/
noncomputable def tangent (f : ℝ[X]) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv (g f) t * (p.1 - t) + g f t}

/-- F(a) = ∫₀ᵃ {g(x) - (さ)x - (し) - 2(x - a)} e^(-(x - a)²/2) dx
（(さ)(し) の値 -3a² + 4a - 1，a³ を代入）。 -/
noncomputable def F (f : ℝ[X]) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, (g f x - (-3 * a ^ 2 + 4 * a - 1) * x - a ^ 3 - 2 * (x - a)) *
    Real.exp (-(x - a) ^ 2 / 2)

/-- (2)(iii) の対象：a（と (2) の設定を満たす f(x)）を動かしたときの F(a) の値全体。 -/
def FValues : Set ℝ := {y | ∃ f a, Setting f a ∧ F f a = y}

/-- (2)(iii) (さ)(し) 点 (a, g(a)) における接線の方程式は y = (-3a² + 4a - 1)x + a³，
(す) F(a) = a²e^(-a²/2)，(せ) F(a) の最大値は 2/e。 -/
theorem part2_3 :
    (∀ f a, Setting f a →
      tangent f a = {p | p.2 = (-3 * a ^ 2 + 4 * a - 1) * p.1 + a ^ 3} ∧
        F f a = a ^ 2 * Real.exp (-a ^ 2 / 2)) ∧
      IsGreatest FValues (2 / Real.exp 1) := by
  sorry

end NyushiMath.Keio.Y2025.Medicine.Problem03
