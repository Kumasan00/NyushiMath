module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Humanities/Problem01/README.md)

7 枚のカードを区別して `Fin 7` で表し，カード 0, 1, 2, 3 を白，カード 4, 5, 6 を黒とする。
操作 I, II, III, IV で取り出したカードを順に c₁, c₂, c₃, c₄ とし，取り出し方を組
(c₁, c₂, c₃, c₄) で表す。取り出し方 (c₁, c₂, c₃, c₄) の確率は，各操作でそのときの箱の中から
そのカードを取り出す確率を掛け合わせたもの。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Humanities.Problem01

/-- 白いカード 4 枚：カード 0, 1, 2, 3。 -/
def white : Finset (Fin 7) := {0, 1, 2, 3}

/-- 黒いカード 3 枚：カード 4, 5, 6。 -/
def black : Finset (Fin 7) := {4, 5, 6}

/-- 操作 I の前の箱の中：7 枚のカードすべて。 -/
def box₀ : Finset (Fin 7) := Finset.univ

/-- 操作 I の後の箱の中：箱から c₁ を取り出す。 -/
def box₁ (c₁ : Fin 7) : Finset (Fin 7) := box₀.erase c₁

/-- 操作 II の後の箱の中：箱から c₂ を取り出す。 -/
def box₂ (c₁ c₂ : Fin 7) : Finset (Fin 7) := (box₁ c₁).erase c₂

/-- 操作 III の後の箱の中：箱から c₃ を取り出し，操作 I で取り出した c₁ を箱に戻す。 -/
def box₃ (c₁ c₂ c₃ : Fin 7) : Finset (Fin 7) := insert c₁ ((box₂ c₁ c₂).erase c₃)

/-- 操作 IV の後の箱の中：箱から c₄ を取り出し，操作 II で取り出した c₂ を箱に戻す。 -/
def box₄ (c₁ c₂ c₃ c₄ : Fin 7) : Finset (Fin 7) := insert c₂ ((box₃ c₁ c₂ c₃).erase c₄)

/-- 箱の中が X のときに，箱からカード c を取り出す確率：X の中から無作為に 1 枚取り出したものが
c である確率（c が X の中になければ 0）。 -/
def draw (X : Finset (Fin 7)) (c : Fin 7) : ℚ :=
  if c ∈ X then 1 / X.card else 0

/-- 操作 I, II, III, IV で c₁, c₂, c₃, c₄ を順に取り出す確率：各操作でそのときの箱の中から
そのカードを取り出す確率の積。 -/
def weight : Fin 7 × Fin 7 × Fin 7 × Fin 7 → ℚ
  | (c₁, c₂, c₃, c₄) =>
    draw box₀ c₁ * draw (box₁ c₁) c₂ * draw (box₂ c₁ c₂) c₃ * draw (box₃ c₁ c₂ c₃) c₄

/-- 事象 E の確率：E を満たす取り出し方 (c₁, c₂, c₃, c₄) の確率の和。 -/
def prob (E : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Prop) [DecidablePred E] : ℚ :=
  ∑ ω with E ω, weight ω

/-- 操作 III を終えたときに箱の中に入っている白いカードの枚数が 3。 -/
def White3After3 : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Prop
  | (c₁, c₂, c₃, _) => (box₃ c₁ c₂ c₃ ∩ white).card = 3

/-- 「操作 III を終えたときに白が 3 枚」は判定できる。 -/
instance : DecidablePred White3After3 := fun (c₁, c₂, c₃, _) ↦
  inferInstanceAs (Decidable ((box₃ c₁ c₂ c₃ ∩ white).card = 3))

/-- 操作 IV を終えたときに箱の中に入っている白いカードの枚数が 4。 -/
def White4After4 : Fin 7 × Fin 7 × Fin 7 × Fin 7 → Prop
  | (c₁, c₂, c₃, c₄) => (box₄ c₁ c₂ c₃ c₄ ∩ white).card = 4

/-- 「操作 IV を終えたときに白が 4 枚」は判定できる。 -/
instance : DecidablePred White4After4 := fun (c₁, c₂, c₃, c₄) ↦
  inferInstanceAs (Decidable ((box₄ c₁ c₂ c₃ c₄ ∩ white).card = 4))

/-- (3) の対象：操作 IV を終えたときに箱の中の白いカードの枚数が 4 であったという条件のもとで，
操作 III を終えたときに箱の中の白いカードの枚数が 3 である条件付き確率。 -/
def condProb : ℚ :=
  prob (fun ω ↦ White4After4 ω ∧ White3After3 ω) / prob White4After4

/-- (1) 操作 III を終えたときに箱の中に入っている白いカードの枚数が 3 である確率は 4/7。 -/
theorem part1 : prob White3After3 = 4 / 7 := by
  sorry

/-- (2) 操作 III を終えたときに箱の中に入っている白いカードの枚数と，操作 IV を終えたときに
箱の中に入っている黒いカードの枚数が同じである確率は 12/35。 -/
theorem part2 :
    prob (fun (c₁, c₂, c₃, c₄) ↦
      (box₃ c₁ c₂ c₃ ∩ white).card = (box₄ c₁ c₂ c₃ c₄ ∩ black).card) = 12 / 35 := by
  sorry

/-- (3) 操作 IV を終えたときに箱の中に入っている白いカードの枚数が 4 であったという条件のもとで，
操作 III を終えたときに箱の中に入っている白いカードの枚数が 3 である条件付き確率は 4/5。 -/
theorem part3 : condProb = 4 / 5 := by
  sorry

end NyushiMath.YNU.Y2025.Humanities.Problem01
