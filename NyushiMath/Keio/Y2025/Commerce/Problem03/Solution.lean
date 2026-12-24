module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem03/README.md)

サイコロ 1 回の結果は `d : Fin 6` で表す（出た目は d + 1）。太郎と花子がそれぞれ n 回サイコロを
振った結果は，`ω : (Fin n → Fin 6) × (Fin n → Fin 6)` で表す（`ω.1 i` は太郎の赤いサイコロの，
`ω.2 i` は花子の青いサイコロの i + 1 回目の結果）。6ⁿ × 6ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem03

open Finset

/-- 4 つのマス A，B，C，D。 -/
inductive Square
  | A
  | B
  | C
  | D
  deriving DecidableEq, Fintype

/-- 矢印の向きに 1 マス進んだ先のマス：A → B → C → D → A。 -/
def next : Square → Square
  | .A => .B
  | .B => .C
  | .C => .D
  | .D => .A

/-- サイコロの出た目（1 から 6 までの整数）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- (b) 出た目に応じて進むマスの数：1 か 2 の目なら 1 マス，3 か 4 の目なら 2 マス，5 か 6 の目なら
3 マス。 -/
def steps (d : Fin 6) : ℕ :=
  if face d = 1 ∨ face d = 2 then 1 else if face d = 3 ∨ face d = 4 then 2 else 3

/-- (b) の 1 回の移動：マス s から，サイコロの結果 d に応じた数だけ矢印の向きに 1 マスずつ進む。 -/
def move (s : Square) (d : Fin 6) : Square := next^[steps d] s

/-- (b)(c) マス s を出発し，サイコロの結果の列 l（先頭が 1 回目）の順に移動を繰り返したあとの位置。
l の長さが n なら n 回目の位置。 -/
def position (s : Square) (l : List (Fin 6)) : Square := l.foldl move s

/-- (a) 太郎の n 回目の位置：A を出発し，赤いサイコロの結果に従って進む。 -/
def taro {n : ℕ} (ω : (Fin n → Fin 6) × (Fin n → Fin 6)) : Square :=
  position .A (List.ofFn ω.1)

/-- (a) 花子の n 回目の位置：B を出発し，青いサイコロの結果に従って進む。 -/
def hanako {n : ℕ} (ω : (Fin n → Fin 6) × (Fin n → Fin 6)) : Square :=
  position .B (List.ofFn ω.2)

/-- 事象 E の確率：太郎と花子がそれぞれ n 回サイコロを振った結果の 6ⁿ × 6ⁿ 通りの組 ω
（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) × (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ :=
  #{ω | E ω} / (6 ^ n * 6 ^ n)

/-- 太郎と花子の n 回目の位置が同じである確率 pₙ。 -/
def p (n : ℕ) : ℚ := prob n fun ω ↦ taro ω = hanako ω

/-- (i) (23)(24) 太郎と花子の 1 回目の位置が同じである確率は 2/9，(25)〜(28) 2 回目の位置が同じである
確率は 20/81。 -/
theorem part1 : p 1 = 2 / 9 ∧ p 2 = 20 / 81 := by
  sorry

/-- (ii) 自然数 n に対し，(29)〜(32) pₙ₊₁ = (1/9)pₙ + 2/9，(33)〜(36) pₙ = (1/4){1 - (1/9)ⁿ}。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    p (n + 1) = 1 / 9 * p n + 2 / 9 ∧ p n = 1 / 4 * (1 - (1 / 9) ^ n) := by
  sorry

end NyushiMath.Keio.Y2025.Commerce.Problem03
