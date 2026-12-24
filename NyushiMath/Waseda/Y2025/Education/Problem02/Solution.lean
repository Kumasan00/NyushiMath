module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 教育学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem02/README.md)

カードは色と数字の組 `(色, 数字) : Bool × ℕ`（赤色が `true`，白色が `false`）で表し，同時に2枚を
取り出す取り出し方はカードの2元部分集合で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem02

/-- 2n 枚のカード：赤色と白色のそれぞれに，1 から n までの数字が一つずつ記入されたカードがある。 -/
def cards (n : ℕ) : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 n

/-- 1回の試行での取り出し方：カードの2元部分集合（どれも同様に確からしい）。 -/
def draws (n : ℕ) : Finset (Finset (Bool × ℕ)) := (cards n).powersetCard 2

/-- 2回の試行での取り出し方：1回目と2回目の取り出し方の組（取り出したカードはもとに戻す）。 -/
def trials (n : ℕ) : Finset (Finset (Bool × ℕ) × Finset (Bool × ℕ)) := draws n ×ˢ draws n

/-- 取り出した2枚のカード s に記入された数字が同じ。 -/
def SameNumber (s : Finset (Bool × ℕ)) : Prop := ∀ c ∈ s, ∀ d ∈ s, c.2 = d.2

/-- 取り出した2枚のカード s に記入された数字が異なる。 -/
def DifferentNumbers (s : Finset (Bool × ℕ)) : Prop := ∀ c ∈ s, ∀ d ∈ s, c ≠ d → c.2 ≠ d.2

/-- カード s に記入された数字とカード t に記入された数字の間に共通の数字が存在する。 -/
def HasCommon (s t : Finset (Bool × ℕ)) : Prop := ∃ c ∈ s, ∃ d ∈ t, c.2 = d.2

open scoped Classical in
/-- 2回の試行での取り出し方のうち，事象 E が起こるものの総数。 -/
noncomputable def count (n : ℕ) (E : Finset (Bool × ℕ) → Finset (Bool × ℕ) → Prop) : ℕ :=
  ((trials n).filter fun ω ↦ E ω.1 ω.2).card

/-- 事象 E の確率：2回の試行での取り出し方（どれも同様に確からしい）のうち E が起こるものの割合。 -/
noncomputable def prob (n : ℕ) (E : Finset (Bool × ℕ) → Finset (Bool × ℕ) → Prop) : ℚ :=
  count n E / (trials n).card

/-- (1) 1回目の2枚の数字が同じで，1回目と2回目の数字に共通の数字が存在しない取り出し方は
n(n - 1)(2n - 3) 通り。 -/
theorem part1 (n : ℕ) (hn : 0 < n) :
    (count n fun s t ↦ SameNumber s ∧ ¬ HasCommon s t : ℤ) = n * (n - 1) * (2 * n - 3) := by
  sorry

/-- (2) 1回目の2枚の数字が異なり，1回目と2回目の数字に共通の数字が存在しない取り出し方は
2n(n - 1)(n - 2)(2n - 5) 通り。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    (count n fun s t ↦ DifferentNumbers s ∧ ¬ HasCommon s t : ℤ) =
      2 * n * (n - 1) * (n - 2) * (2 * n - 5) := by
  sorry

/-- (3) 1回目と2回目の数字に共通の数字が存在する確率は (16n² - 32n + 17)/(n(2n - 1)²)。 -/
theorem part3 (n : ℕ) (hn : 0 < n) :
    prob n HasCommon = (16 * (n : ℚ) ^ 2 - 32 * n + 17) / (n * (2 * n - 1) ^ 2) := by
  sorry

end NyushiMath.Waseda.Y2025.Education.Problem02
