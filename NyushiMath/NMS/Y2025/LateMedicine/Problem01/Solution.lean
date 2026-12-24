module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem01/README.md)

さいころを n 回投げた結果を目の列 `ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果で，
出た目は `ω i + 1`）。6ⁿ 通りの列はどれも同様に確からしい。箱は `Fin 3` で番号付けし，`b : Fin 3` は
箱 b + 1 を表す（箱 1，箱 2，箱 3 が順に `0`，`1`，`2`）。3 つの箱の中の球を `s : Fin 3 → Ball` で表す
（`s b` は箱 b + 1 の中の球）。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem01

open Finset

/-- 球の色：白，黒。 -/
inductive Ball
  | white
  | black
  deriving DecidableEq

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 出た目 n に応じた 1 回の操作：操作の前の箱の中の球が s のときの，操作の後の箱の中の球。
(i) n = 1，2，3 の場合，箱 n の中の球が白球なら黒球と入れかえる（ほかの箱はそのまま）。
(ii) n = 4，5 の場合，黒球が入っているすべての箱の球を白球と入れかえる。
(iii) n = 6 の場合，白球が入っているすべての箱の球を黒球と入れかえる。
どの場合も，入れかえる球がなければ何も操作をしない（s のまま）。 -/
def operate (d : Fin 6) (s : Fin 3 → Ball) : Fin 3 → Ball := fun b ↦
  if face d ≤ 3 then
    if face d = (b : ℕ) + 1 ∧ s b = .white then .black else s b
  else if face d ≤ 5 then
    if s b = .black then .white else s b
  else
    if s b = .white then .black else s b

/-- さいころを n 回投げた目の列が ω のときの箱の中の球：どの箱にも白球が入った状態から出発し，
n - 1 回目までの目（`Fin.init ω`）で決まる状態に，n 回目の目（`ω (Fin.last _)`）に応じた操作を
行う。 -/
def boxes : {n : ℕ} → (Fin n → Fin 6) → Fin 3 → Ball
  | 0, _ => fun _ ↦ .white
  | n + 1, ω => operate (ω (Fin.last n)) (boxes (Fin.init ω))

/-- 事象 E の確率：さいころを 3 回投げた結果の 6³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ 3

/-- 問4 の対象：箱 1 の中の球が黒球であるという条件のもとで，箱 3 の中の球が白球である
条件付き確率。 -/
def condProb : ℚ :=
  prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 2 = .white) / prob (fun ω ↦ boxes ω 0 = .black)

/-- 問1 (ア)/(イ) 箱 1，箱 2，箱 3 の中の球がすべて白球である確率は 1/3。 -/
theorem part1 : prob (fun ω ↦ ∀ b, boxes ω b = .white) = 1 / 3 := by
  sorry

/-- 問2 (ウ)/(エ) 箱 1，箱 2 の中の球が共に黒球で，箱 3 の中の球が白球である確率は 5/108。 -/
theorem part2 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white) = 5 / 108 := by
  sorry

/-- 問3 (オ)/(カ) 箱 1 の中の球が黒球で，箱 2，箱 3 の中の球が共に白球である確率は 5/72。 -/
theorem part3 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white) = 5 / 72 := by
  sorry

/-- 問4 (キ)/(ク) 箱 1 の中の球が黒球であるという条件のもとで，箱 3 の中の球が白球である確率は
25/104。 -/
theorem part4 : condProb = 25 / 104 := by
  sorry

end NyushiMath.NMS.Y2025.LateMedicine.Problem01
