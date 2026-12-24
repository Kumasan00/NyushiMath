module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem01/README.md)

さいころを 3 回続けて投げた結果を `ω : Fin 3 → Fin 6` で表す（`ω i` は i + 1 回目の結果で，
出た目は `face (ω i)`）。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem01

open Finset

/-- さいころの目：`d : Fin 6` に対応する目は d + 1（1 から 6）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 出た目が n のときの操作で箱 k に入れる球の個数。［操作 1］n = 1, 2, 3, 4 なら箱 n に 1 個，
［操作 2］n = 5 なら箱 1 と箱 2 に 1 個ずつ，［操作 3］n = 6 なら箱 1 と箱 3 に 1 個ずつ。 -/
def put (n k : ℕ) : ℕ :=
  if n ∈ ({1, 2, 3, 4} : Finset ℕ) then (if k = n then 1 else 0)
  else if n = 5 then (if k = 1 ∨ k = 2 then 1 else 0)
  else if n = 6 then (if k = 1 ∨ k = 3 then 1 else 0)
  else 0

/-- さいころを 3 回続けて投げたとき，箱 k に入っている球の個数 N_k：箱に入れた球はもとに戻さない
ので，各回の操作で入れた球の個数の和。 -/
def N (k : ℕ) (ω : Fin 3 → Fin 6) : ℕ := ∑ i, put (face (ω i)) k

/-- 事象 E の確率：6³ 通りの結果 ω（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ 3

/-- 問4 の対象：N₁ = 1 という条件のもとで，N₂ = 1 である条件付き確率
P(N₁ = 1 かつ N₂ = 1) / P(N₁ = 1)。 -/
def condProb : ℚ := prob (fun ω ↦ N 1 ω = 1 ∧ N 2 ω = 1) / prob (fun ω ↦ N 1 ω = 1)

/-- 問1 (ア)(イ) N₁ = 1 である確率は 3/8。 -/
theorem part1 : prob (fun ω ↦ N 1 ω = 1) = 3 / 8 := by
  sorry

/-- 問2 (ウ)(エ) N₂ = 1 である確率は 4/9。 -/
theorem part2 : prob (fun ω ↦ N 2 ω = 1) = 4 / 9 := by
  sorry

/-- 問3 (オ)(カ) N₄ = 1 である確率は 25/72。 -/
theorem part3 : prob (fun ω ↦ N 4 ω = 1) = 25 / 72 := by
  sorry

/-- 問4 (キ)(ク) N₁ = 1 という条件のもとで，N₂ = 1 である確率は 4/9。 -/
theorem part4 : condProb = 4 / 9 := by
  sorry

end NyushiMath.NMS.Y2026.Medicine.Problem01
