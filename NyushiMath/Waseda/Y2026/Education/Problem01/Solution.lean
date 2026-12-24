module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 教育学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem01/README.md)

(1) のさいころを4回投げた結果は `ω : Fin 4 → Fin 6` で表す（`ω 0`，`ω 1`，`ω 2`，`ω 3` が順に
A，B，C，D の目）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem01

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ :=
  (Finset.univ.filter E).card / 6 ^ n

/-- 十の位が p，一の位が q の2桁の整数（p = 2，q = 3 なら 23）。 -/
def twoDigit (p q : ℕ) : ℕ := 10 * p + q

/-- 1回目，2回目の目 A，B を順に並べた2桁の整数 AB。 -/
def AB (ω : Fin 4 → Fin 6) : ℕ := twoDigit (face (ω 0)) (face (ω 1))

/-- 3回目，4回目の目 C，D を順に並べた2桁の整数 CD。 -/
def CD (ω : Fin 4 → Fin 6) : ℕ := twoDigit (face (ω 2)) (face (ω 3))

/-- (2) の対象：不等式 ab + bc + ca + a + b + c + 1 ≦ kabc が，a ≧ √2 - 1 かつ b ≧ √2 かつ
c ≧ √2 + 1 を満たすすべての実数 a，b，c で成立するような実数 k 全体。 -/
def validK : Set ℝ :=
  {k | ∀ a b c : ℝ, √2 - 1 ≤ a → √2 ≤ b → √2 + 1 ≤ c →
    a * b + b * c + c * a + a + b + c + 1 ≤ k * a * b * c}

/-- (3) の関数 f(x) = ∑_{n=1}^{N+1} (3x - n)/(x² - n²)（整数ではない実数 x に対して考える）。 -/
noncomputable def f₃ (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (N + 1), (3 * x - n) / (x ^ 2 - (n : ℝ) ^ 2)

/-- (3) の対象：整数ではない実数 x で f(x) = 0 を満たすもの全体。 -/
def zeros (N : ℕ) : Set ℝ := {x | (∀ m : ℤ, x ≠ m) ∧ f₃ N x = 0}

/-- (4) の関数 f(x) = x⁴ + 2ax³ - 2a²x²。 -/
def f₄ (a x : ℝ) : ℝ := x ^ 4 + 2 * a * x ^ 3 - 2 * a ^ 2 * x ^ 2

/-- (4) の関数 g(x) = x² - a²。 -/
def g (a x : ℝ) : ℝ := x ^ 2 - a ^ 2

/-- (4) の対象：合成関数 f(g(x)) が（実数全体での）最小値をとる x 全体。 -/
def minimizers (a : ℝ) : Set ℝ := {x | IsMinOn (fun y ↦ f₄ a (g a y)) Set.univ x}

/-- (1) AB と CD の最大公約数が 4 である確率は 23/648。 -/
theorem part1 : prob 4 (fun ω ↦ Nat.gcd (AB ω) (CD ω) = 4) = 23 / 648 := by
  sorry

/-- (2) 実数 k の最小値は 3√2 + 3。 -/
theorem part2 : IsLeast validK (3 * √2 + 3) := by
  sorry

/-- (3) 整数ではない実数 x で f(x) = 0 を満たすものは 2N + 1 個ある。 -/
theorem part3 (N : ℕ) (hN : 0 < N) : (zeros N).encard = 2 * N + 1 := by
  sorry

/-- (4) f(g(x)) がちょうど3つの x で最小値をとるような a の値は (3 - √6)/2。 -/
theorem part4 (a : ℝ) (ha : 0 < a) : (minimizers a).encard = 3 ↔ a = (3 - √6) / 2 := by
  sorry

end NyushiMath.Waseda.Y2026.Education.Problem01
