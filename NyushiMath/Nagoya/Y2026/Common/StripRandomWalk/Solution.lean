module

public import Mathlib

/-!
# 帯状領域内の点の移動（名古屋大学 2026年度入試 理系 第4問・文系 第3問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Common/StripRandomWalk/README.md)

点 A の位置は `ℤ × ℤ`（第1成分が x 座標，第2成分が y 座標）で表す。

時刻 0 から時刻 n までの移動の仕方を `s : Fin n → Move` で表す（`s i` は時刻 i から時刻 i + 1
への移動）。3ⁿ 通りの移動の仕方はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Common.StripRandomWalk

open Finset

/-- 規則 (ii) の 3 通りの移動：(x, y) から (x + 1, y) へ（`right`），(x + 1, y + 1) へ（`diag`），
(x, y + 1) へ（`up`）。 -/
inductive Move
  | right | diag | up
  deriving DecidableEq

instance : Fintype Move := ⟨{.right, .diag, .up}, by intro m; cases m <;> decide⟩

/-- 規則 (ii)：移動による点 A の座標の変化。 -/
def Move.vec : Move → ℤ × ℤ
  | .right => (1, 0)
  | .diag => (1, 1)
  | .up => (0, 1)

/-- 規則 (i)(ii)：時刻 0 で原点にあり，移動の仕方 s で動くときの時刻 k の点 A の位置
（時刻 0 から時刻 k までの移動による変化の和）。 -/
def pos {n : ℕ} (s : Fin n → Move) (k : ℕ) : ℤ × ℤ := ∑ i : Fin n with i.val < k, (s i).vec

/-- -1 ≤ y - x ≤ 1 で定まる領域。 -/
def strip : Set (ℤ × ℤ) := {p | -1 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 1}

instance : DecidablePred (· ∈ strip) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- 条件 (∗)：時刻 0 から時刻 n まで点 A はつねに -1 ≤ y - x ≤ 1 で定まる領域にある。 -/
def Cond {n : ℕ} (s : Fin n → Move) : Prop := ∀ k ≤ n, pos s k ∈ strip

instance {n : ℕ} : DecidablePred (Cond (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ k ≤ n, _))

/-- 事象 E の確率：3ⁿ 通りの移動の仕方 s（同様に確からしい）のうち E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Move) → Prop) [DecidablePred E] : ℚ := #{s | E s} / 3 ^ n

/-- P_n：条件 (∗) が成り立つ確率。 -/
def P (n : ℕ) : ℚ := prob n Cond

/-- (2) a_n：条件 (∗) が成り立ち，かつ時刻 n で点 A が直線 y - x = 0 上にある確率。 -/
def a (n : ℕ) : ℚ := prob n fun s ↦ Cond s ∧ (pos s n).2 - (pos s n).1 = 0

/-- (2) b_n：条件 (∗) が成り立ち，かつ時刻 n で点 A が直線 y - x = 1 上または直線 y - x = -1 上に
ある確率。 -/
def b (n : ℕ) : ℚ :=
  prob n fun s ↦ Cond s ∧ ((pos s n).2 - (pos s n).1 = 1 ∨ (pos s n).2 - (pos s n).1 = -1)

/-- (1) P₁ = 1，P₂ = 7/9，P₃ = 17/27。 -/
theorem part1 : P 1 = 1 ∧ P 2 = 7 / 9 ∧ P 3 = 17 / 27 := by
  sorry

/-- (2) a_{n+1} = (a_n + b_n)/3，b_{n+1} = (2a_n + b_n)/3。 -/
theorem part2 : ∀ n ≥ 1, a (n + 1) = (a n + b n) / 3 ∧ b (n + 1) = (2 * a n + b n) / 3 := by
  sorry

/-- (3) P_{n+2} = (2/3)P_{n+1} + (1/9)P_n。 -/
theorem part3 : ∀ n ≥ 1, P (n + 2) = 2 / 3 * P (n + 1) + 1 / 9 * P n := by
  sorry

/-- (4) α = (1 + √2)/3 とおくと，1 以上のすべての整数 n に対して P_n ≤ α^(n-1)。 -/
theorem part4 : ∀ n ≥ 1, (P n : ℝ) ≤ ((1 + √2) / 3) ^ (n - 1) := by
  sorry

end NyushiMath.Nagoya.Y2026.Common.StripRandomWalk
