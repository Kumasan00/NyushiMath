module

public import Mathlib

/-!
# 浜松医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2026/Medicine/Problem02/README.md)

素数 p₁，p₂，…，pₙ を `p : Fin n → ℕ`，整数を係数とする多項式 f(x) を `f : ℤ[X]` で表す。
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2026.Medicine.Problem02

open Polynomial

/-- 整数 a が，条件 S を満たす素数のみを用いて素因数分解できる：a は S を満たす1個以上の素数の積
（同じ素数をくり返し用いてよい），またはその (-1) 倍として表せる。 -/
def IsFactorableBy (S : ℕ → Prop) (a : ℤ) : Prop :=
  ∃ s : Multiset ℕ, s ≠ 0 ∧ (∀ q ∈ s, q.Prime ∧ S q) ∧ (a = s.prod ∨ a = -s.prod)

/-- 整数 a は素因数分解が可能である（用いる素数に制限をつけない）。 -/
def IsFactorable (a : ℤ) : Prop := IsFactorableBy (fun _ ↦ True) a

/-- 答案 A で選ぶ整数 k = p₁p₂⋯pₙf(0)。 -/
def answerK {n : ℕ} (p : Fin n → ℕ) (f : ℤ[X]) : ℤ := (∏ i, (p i : ℤ)) * f.eval 0

/-- 答案 A の誤り（「f(k) は整数であるから素因数分解が可能」）：f(x) = x のとき，答案 A の k では
f(k) の素因数分解は可能でない。 -/
theorem answerA_not_isFactorable {n : ℕ} (p : Fin n → ℕ) :
    ¬ IsFactorable ((X : ℤ[X]).eval (answerK p X)) := by
  sorry

/-- 答案 A の誤り（「p₁，…，pₙ のみを用いて素因数分解することはできない」）：n = 1，p₁ = 2，
f(x) = x² - 4x + 2 のとき，答案 A の k では f(k) は p₁ のみを用いて素因数分解できる。 -/
theorem answerA_isFactorableBy :
    IsFactorableBy (fun q ↦ ∃ i, q = ![2] i)
      ((X ^ 2 - 4 * X + 2 : ℤ[X]).eval (answerK ![2] (X ^ 2 - 4 * X + 2))) := by
  sorry

/-- 枠内の問題（修正した答案で証明する命題）：n 個の素数 p₁，…，pₙ と，整数を係数とする次数が
1 以上の多項式 f(x) に対して，整数 k が存在して，f(k) は素因数分解が可能であるが，p₁，…，pₙ
のみを用いて素因数分解することはできない。 -/
theorem main {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (f : ℤ[X]) (hf : 1 ≤ f.natDegree) :
    ∃ k : ℤ, IsFactorable (f.eval k) ∧ ¬ IsFactorableBy (fun q ↦ ∃ i, q = p i) (f.eval k) := by
  sorry

end NyushiMath.HamamatsuMed.Y2026.Medicine.Problem02
