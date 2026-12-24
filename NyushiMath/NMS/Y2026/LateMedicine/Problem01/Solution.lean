module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem01/README.md)

さいころを n 回投げた結果を `ω : Fin n → Fin 4` で表す（`ω i` は i + 1 回目の結果で，
出た目は `face (ω i)`）。4ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem01

open Finset

/-- 円周上の相異なる 3 定点 A，B，C。 -/
inductive Pt
  | A | B | C
  deriving DecidableEq, Fintype

/-- 時計回りに隣の定点：A，B，C はこの順序で時計回りに並んでいる。 -/
def cw : Pt → Pt
  | .A => .B
  | .B => .C
  | .C => .A

/-- 反時計回りに隣の定点。 -/
def ccw : Pt → Pt
  | .A => .C
  | .B => .A
  | .C => .B

/-- 正四面体のさいころの目：`d : Fin 4` に対応する目は d + 1（1 から 4）。 -/
def face (d : Fin 4) : ℕ := (d : ℕ) + 1

/-- 定点 p にある P の，さいころを 1 回投げた後の位置。［規則 1］1 の目なら時計回りに隣の定点，
［規則 2］2，3 の目なら反時計回りに隣の定点に移動し，［規則 3］4 の目なら移動しない。 -/
def move (p : Pt) (d : Fin 4) : Pt :=
  if face d = 1 then cw p
  else if face d = 2 ∨ face d = 3 then ccw p
  else p

/-- 初めに A にある P の，さいころを n 回投げた結果が ω のときの位置。 -/
def position {n : ℕ} (ω : Fin n → Fin 4) : Pt := (List.ofFn ω).foldl move .A

/-- さいころを n 回投げた後に P が定点 p にある確率：4ⁿ 通りの結果 ω のうち，P が p にあるものの
割合（n = 0 なら初めに p にある確率）。 -/
def prob (n : ℕ) (p : Pt) : ℚ := #{ω : Fin n → Fin 4 | position ω = p} / 4 ^ n

/-- aₙ：さいころを n 回投げた後に P が A にある確率。 -/
def a (n : ℕ) : ℚ := prob n .A

/-- bₙ：さいころを n 回投げた後に P が B にある確率。 -/
def b (n : ℕ) : ℚ := prob n .B

/-- cₙ：さいころを n 回投げた後に P が C にある確率。 -/
def c (n : ℕ) : ℚ := prob n .C

/-- 問1 (ア)〜(カ) aₙ₊₁ = (1/4)aₙ + (1/2)bₙ + (1/4)cₙ，
(キ)〜(シ) bₙ₊₁ = (1/4)aₙ + (1/4)bₙ + (1/2)cₙ，
(ス)〜(ツ) cₙ₊₁ = (1/2)aₙ + (1/4)bₙ + (1/4)cₙ。 -/
theorem part1 (n : ℕ) :
    a (n + 1) = 1 / 4 * a n + 1 / 2 * b n + 1 / 4 * c n ∧
    b (n + 1) = 1 / 4 * a n + 1 / 4 * b n + 1 / 2 * c n ∧
    c (n + 1) = 1 / 2 * a n + 1 / 4 * b n + 1 / 4 * c n := by
  sorry

/-- 問2 aₙ₊₃ = (1/64)aₙ + 21/64。 -/
theorem part2 (n : ℕ) : a (n + 3) = 1 / 64 * a n + 21 / 64 := by
  sorry

/-- 問3 a₃ₙ = 1/3 + (2/3)(1/64)ⁿ。 -/
theorem part3 (n : ℕ) : a (3 * n) = 1 / 3 + 2 / 3 * (1 / 64) ^ n := by
  sorry

/-- 問4 |a₃ₙ - b₃ₙ₊₁| < (1/3)⁹⁹ を満たす最小の n は 27。（問題文の log₁₀2 = 0.3010，
log₁₀3 = 0.4771 は近似値で，等式としては偽なので仮定にしない。） -/
theorem part4 : IsLeast {n : ℕ | |a (3 * n) - b (3 * n + 1)| < (1 / 3) ^ 99} 27 := by
  sorry

end NyushiMath.NMS.Y2026.LateMedicine.Problem01
