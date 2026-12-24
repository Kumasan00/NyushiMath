module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 商学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Commerce/Problem04/README.md)

カードは書かれた数（差をとるので整数 ℤ とする）で表し，4 人の引いた結果を，A，B，C，D が引いた
カードの数の組 `(a, b, c, d)` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Commerce.Problem04

open Finset

/-- 1 から 8 までの整数を 1 つずつ書いた 8 枚のカード。 -/
def cards : Finset ℤ := Icc 1 8

/-- 箱 X に入っているカード：8 枚のうち奇数が書かれたもの。 -/
def boxX : Finset ℤ := {n ∈ cards | Odd n}

/-- 箱 Y に入っているカード：8 枚のうち偶数が書かれたもの。 -/
def boxY : Finset ℤ := {n ∈ cards | Even n}

/-- 起こりうる結果 (a, b, c, d) の全体：A，B がこの順に箱 X から，C，D がこの順に箱 Y からカードを
1 枚ずつ引く。引いたカードは箱に戻さないので，a ≠ b，c ≠ d。 -/
def outcomes : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (boxX ×ˢ boxX ×ˢ boxY ×ˢ boxY).filter fun (a, b, c, d) ↦ a ≠ b ∧ c ≠ d

/-- 事象 E の確率：起こりうる結果 (a, b, c, d)（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
def prob (E : ℤ → ℤ → ℤ → ℤ → Prop) [∀ a b c d, Decidable (E a b c d)] : ℚ :=
  #(outcomes.filter fun (a, b, c, d) ↦ E a b c d) / #outcomes

/-- (a, b, c, d) で定まる値 f の期待値：起こりうる結果（どれも同様に確からしい）すべてにわたる f の
平均。 -/
def expectation (f : ℤ → ℤ → ℤ → ℤ → ℤ) : ℚ :=
  (∑ ω ∈ outcomes, match ω with | (a, b, c, d) => (f a b c d : ℚ)) / #outcomes

/-- (iv) の事象 S：|a - c| = 1 である。 -/
def S (a _b c _d : ℤ) : Prop := |a - c| = 1

/-- (iv) の事象 T：|b - d| = 1 である。 -/
def T (_a b _c d : ℤ) : Prop := |b - d| = 1

instance (a b c d : ℤ) : Decidable (S a b c d) := inferInstanceAs (Decidable (|a - c| = 1))

instance (a b c d : ℤ) : Decidable (T a b c d) := inferInstanceAs (Decidable (|b - d| = 1))

/-- (iv) の対象：S が起こったときの T が起こる条件付き確率 P(S ∩ T) / P(S)。 -/
def condProb : ℚ := prob (fun a b c d ↦ S a b c d ∧ T a b c d) / prob S

/-- (i) (57)/(58) a - b = 2 である確率は 1/4，(59)/(60) |a - b| = 2 である確率は 1/2。 -/
theorem part1 :
    prob (fun a b _ _ ↦ a - b = 2) = 1 / 4 ∧ prob (fun a b _ _ ↦ |a - b| = 2) = 1 / 2 := by
  sorry

/-- (ii) (61)/(62)(63) |a - c| = 1 である確率は 7/16，(64)/(65)(66) c - a = d - b = 1 である確率は
1/12。 -/
theorem part2 :
    prob (fun a _ c _ ↦ |a - c| = 1) = 7 / 16 ∧
      prob (fun a b c d ↦ c - a = d - b ∧ d - b = 1) = 1 / 12 := by
  sorry

/-- (iii) (67)(68)/(69) |a - c| の期待値は 11/4。 -/
theorem part3 : expectation (fun a _ c _ ↦ |a - c|) = 11 / 4 := by
  sorry

/-- (iv) (70)(71)/(72)(73) S が起こったときの T が起こる条件付き確率は 10/21。 -/
theorem part4 : condProb = 10 / 21 := by
  sorry

end NyushiMath.Keio.Y2026.Commerce.Problem04
