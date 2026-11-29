module

public import Mathlib

/-!
# 2025年度入試 文科 第3問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Humanities/Problem03/README.md)

白玉を `true`，黒玉を `false` で表す。コインの表を `true`（白玉をおく），裏を `false` とする。
玉の並びは **右から順に** 並べたリストで持つ（先頭が一番右の玉）。
-/

@[expose] public section

namespace TodaiMath.Y2025.Humanities.Problem03

/-- 手順 (∗)：色 c の玉を右端におき，それが1つ左の玉 a と異なり2つ左の玉 b と一致するなら
a を c にとりかえる。 -/
def step : List Bool → Bool → List Bool
  | a :: b :: l, c => if c ≠ a ∧ c = b then c :: c :: b :: l else c :: a :: b :: l
  | l, c => c :: l

/-- 白玉2個から始めて，コインの出方 `coins` の順に手順 (∗) を行った後の玉の並び（右から順）。 -/
def balls (coins : List Bool) : List Bool := coins.foldl step [true, true]

/-- 手順 (∗) を n 回行った時点で玉の並びが性質 P を満たす確率。 -/
def prob (n : ℕ) (P : List Bool → Prop) [DecidablePred P] : ℚ :=
  ((Finset.univ.filter fun s : Fin n → Bool ↦ P (balls (List.ofFn s))).card : ℚ) / 2 ^ n

/-- (1) n = 3 のとき，右から2番目の玉が白玉である確率は 5/8。 -/
theorem part1 : prob 3 (fun l ↦ l[1]? = some true) = 5 / 8 := by
  sorry

/-- (2) 右から2番目の玉が白玉である確率は 1/2 + 1/2ⁿ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob n (fun l ↦ l[1]? = some true) = 1 / 2 + 1 / 2 ^ n := by
  sorry

/-- (3) 右から1番目と2番目の玉がともに白玉である確率は 1/3 + 1/2ⁿ⁺¹ + (-1)ⁿ/(6·2ⁿ)。 -/
theorem part3 (n : ℕ) (hn : 0 < n) :
    prob n (fun l ↦ l.take 2 = [true, true]) =
      1 / 3 + 1 / 2 ^ (n + 1) + (-1) ^ n / (6 * 2 ^ n) := by
  sorry

end TodaiMath.Y2025.Humanities.Problem03
