module

public import Mathlib

/-!
# 名古屋大学 2025年度入試 マス目のコインの裏返し（理系 第4問・文系 第3問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Common/CoinFlips/README.md)

コインはそれが置かれたマス目 (i, j) : `Fin 2 × Fin 3`（i 行 j 列，上段が i = 0，左端が j = 0）で
表す。
コインの向きは表を `true`，裏を `false` とする。

n 回の操作で選ぶコインの列を `ω : Fin n → Coin` で表す（`ω k` は k + 1 回目に選ぶコイン）。
6ⁿ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Common.CoinFlips

open Finset

/-- コイン（が置かれたマス目）：i 行 j 列のマス目 (i, j)。 -/
abbrev Coin := Fin 2 × Fin 3

/-- コイン ①：上段の左。 -/
def c₁ : Coin := (0, 0)

/-- コイン ②：上段の中央。 -/
def c₂ : Coin := (0, 1)

/-- コイン ③：上段の右。 -/
def c₃ : Coin := (0, 2)

/-- コイン ④：下段の左。 -/
def c₄ : Coin := (1, 0)

/-- コイン ⑤：下段の中央。 -/
def c₅ : Coin := (1, 1)

/-- コイン ⑥：下段の右。 -/
def c₆ : Coin := (1, 2)

/-- マス目 c と d は辺を共有して隣接する：行の差と列の差の絶対値の和が 1。 -/
def Adj (c d : Coin) : Prop :=
  |((c.1 : ℕ) : ℤ) - (d.1 : ℕ)| + |((c.2 : ℕ) : ℤ) - (d.2 : ℕ)| = 1

instance : DecidableRel Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

/-- コイン c を選ぶ操作：c のあるマス目と隣接するマス目のコインを裏返し，ほかのコインは
そのままにする。 -/
def operate (c : Coin) (s : Coin → Bool) : Coin → Bool :=
  fun d ↦ if Adj c d then !s d else s d

/-- 最初はすべてのコインが表向きで，コインの列 cs の順に操作を行った後の向き。 -/
def state (cs : List Coin) : Coin → Bool :=
  cs.foldl (fun s c ↦ operate c s) fun _ ↦ true

/-- 選び方 ω で n 回目の操作終了時点ですべてのコインが裏向きである。 -/
def AllTails {n : ℕ} (ω : Fin n → Coin) : Prop :=
  ∀ d, state (List.ofFn ω) d = false

instance {n : ℕ} : DecidablePred (AllTails (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- p_n：n 回の選び方 ω（6ⁿ 通り，同様に確からしい）のうち，n 回目の操作終了時点ですべての
コインが裏向きであるものの割合。 -/
def p (n : ℕ) : ℚ := (#{ω : Fin n → Coin | AllTails ω} : ℚ) / 6 ^ n

/-- 選び方 ω で n 回目の操作終了時点までにコイン c が選ばれた回数。 -/
def timesChosen {n : ℕ} (ω : Fin n → Coin) (c : Coin) : ℕ := #{k | ω k = c}

/-- (2) の対象：コインをグループ A, B に分ける分け方 (A, B) のうち，すべての正の整数 n と
選び方 ω について「n 回目の操作終了時点ですべてのコインが裏向き」であるための必要十分条件が
「A に属する各コインはそれぞれ奇数回選ばれ，B に属する各コインはそれぞれ偶数回選ばれる」
であるもの。 -/
def groupings : Set (Finset Coin × Finset Coin) :=
  {G | Disjoint G.1 G.2 ∧ G.1 ∪ G.2 = univ ∧
    ∀ n, 1 ≤ n → ∀ ω : Fin n → Coin, AllTails ω ↔
      (∀ c ∈ G.1, Odd (timesChosen ω c)) ∧ ∀ c ∈ G.2, Even (timesChosen ω c)}

/-- 問題文の例：① を選べば ②，④ を裏返す。 -/
theorem adj_one : univ.filter (Adj c₁) = {c₂, c₄} := by decide

/-- 問題文の例：② を選べば ①，③，⑤ を裏返す。 -/
theorem adj_two : univ.filter (Adj c₂) = {c₁, c₃, c₅} := by decide

/-- 選んだコインはそのままにする（自分自身とは隣接しない）。 -/
theorem not_adj_self (c : Coin) : ¬Adj c c := by decide +revert

/-- (1) p₂ = 1/18。 -/
theorem part1 : p 2 = 1 / 18 := by
  sorry

/-- (2) A = {②, ⑤}，B = {①, ③, ④, ⑥} と分ければよい。 -/
theorem part2 : groupings = {({c₂, c₅}, {c₁, c₃, c₄, c₆})} := by
  sorry

/-- (3) p₄ = 7/162。 -/
theorem part3 : p 4 = 7 / 162 := by
  sorry

end NyushiMath.Nagoya.Y2025.Common.CoinFlips
