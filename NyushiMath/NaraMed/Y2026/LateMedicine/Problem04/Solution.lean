module

public import Mathlib

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem04

open MeasureTheory Set

/-- f の条件：実数全体で定義された連続関数で，x₁ < x₂ ならば f(x₁) ≦ f(x₂)，
すべての実数 x に対して f(x) + f(10) = f(x + 10) + f(0)。 -/
structure IsF (f : ℝ → ℝ) : Prop where
  /-- f は実数全体で連続。 -/
  continuous : Continuous f
  /-- x₁ < x₂ ならば f(x₁) ≦ f(x₂)。 -/
  le_of_lt : ∀ x₁ x₂, x₁ < x₂ → f x₁ ≤ f x₂
  /-- すべての実数 x に対して f(x) + f(10) = f(x + 10) + f(0)。 -/
  add_eq : ∀ x, f x + f 10 = f (x + 10) + f 0

/-- (1) の条件：0 ≦ x < 10 の範囲で f(x) = log(x + 1)。 -/
def IsLogOn (f : ℝ → ℝ) : Prop := ∀ x ∈ Ico (0 : ℝ) 10, f x = Real.log (x + 1)

/-- (2) の対象：f(0) = a，f(10) = b のとき，f(10k + 5) がとり得る値全体。 -/
def values (a b : ℝ) (k : ℤ) : Set ℝ :=
  {y | ∃ f, IsF f ∧ f 0 = a ∧ f 10 = b ∧ f (10 * k + 5) = y}

/-- y = f(x) のグラフと2直線 x = 10k，y = a の和集合。 -/
def boundary (f : ℝ → ℝ) (a : ℝ) (k : ℤ) : Set (ℝ × ℝ) :=
  {p | p.2 = f p.1} ∪ {p | p.1 = 10 * k} ∪ {p | p.2 = a}

/-- y = f(x) のグラフと2直線 x = 10k，y = a で囲まれた図形：グラフ上にも2直線上にもない点のうち，
グラフと2直線を横切らずに行ける範囲（グラフと2直線の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた図形は境界を含む）。 -/
def region (f : ℝ → ℝ) (a : ℝ) (k : ℤ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary f a k ∧
    Bornology.IsBounded (connectedComponentIn (boundary f a k)ᶜ p)}

/-- (3) の対象：f(0) = a，f(10) = b，f(5) = (a + 3b)/4 のとき，y = f(x) のグラフと
2直線 x = 10k，y = a で囲まれた図形の面積 A がとり得る値全体。 -/
def areas (a b : ℝ) (k : ℤ) : Set ℝ :=
  {A | ∃ f, IsF f ∧ f 0 = a ∧ f 10 = b ∧ f 5 = (a + 3 * b) / 4 ∧
    (volume (region f a k)).toReal = A}

/-- (1) の条件を満たす f が存在する。 -/
theorem exists_isF_isLogOn : ∃ f, IsF f ∧ IsLogOn f := by
  sorry

/-- (1) 10k ≦ x < 10k + 10 の範囲では f(x) = log(11ᵏ(x - 10k + 1))。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) (hlog : IsLogOn f) (k : ℤ) :
    ∀ x ∈ Ico (10 * k : ℝ) (10 * k + 10), f x = Real.log (11 ^ k * (x - 10 * k + 1)) := by
  sorry

/-- (2) f(10k + 5) がとり得る値の範囲は a + k(b - a) ≦ f(10k + 5) ≦ b + k(b - a)。 -/
theorem part2 (a b : ℝ) (k : ℤ) :
    values a b k = Icc (a + k * (b - a)) (b + k * (b - a)) := by
  sorry

/-- (3) A がとり得る値の範囲は，a = b のとき A = 0，a < b のとき
(5k² + (5/4)k - (5/2)|k|)(b - a) < A < (5k² + (5/4)k + (5/2)|k|)(b - a)。 -/
theorem part3 (a b : ℝ) {k : ℤ} (hk : k ≠ 0) :
    (a = b → areas a b k = {0}) ∧
      (a < b → areas a b k =
        Ioo ((5 * k ^ 2 + 5 / 4 * k - 5 / 2 * |(k : ℝ)|) * (b - a))
          ((5 * k ^ 2 + 5 / 4 * k + 5 / 2 * |(k : ℝ)|) * (b - a))) := by
  sorry

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem04
