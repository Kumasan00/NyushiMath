module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem04/README.md)

点 P の位置は `ℤ × ℤ`（第1成分が x 座標，第2成分が y 座標）で表す。

時刻 0 から時刻 n までの移動の仕方を `s : Fin n → Move` で表す（`s i` は時刻 i から時刻 i + 1
への移動）。4ⁿ 通りの移動の仕方はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem04

open Finset

/-- 1 回の移動の 4 通り：(m, n) から (m + 1, n) へ（`right`），(m - 1, n) へ（`left`），
(m, n + 1) へ（`up`），(m, n - 1) へ（`down`）。 -/
inductive Move
  | right | left | up | down
  deriving DecidableEq

instance : Fintype Move :=
  ⟨{.right, .left, .up, .down}, by intro m; cases m <;> decide⟩

/-- 移動による点 P の座標の変化。 -/
def Move.vec : Move → ℤ × ℤ
  | .right => (1, 0)
  | .left => (-1, 0)
  | .up => (0, 1)
  | .down => (0, -1)

/-- 時刻 0 で原点 O にあり，移動の仕方 s で動くときの時刻 t の点 P の位置
（時刻 0 から時刻 t までの移動による変化の和）。 -/
def pos {n : ℕ} (s : Fin n → Move) (t : ℕ) : ℤ × ℤ := ∑ i : Fin n with i.val < t, (s i).vec

/-- 事象 E の確率：時刻 n までの 4ⁿ 通りの移動の仕方 s（どれも同様に確からしい）のうち E を
満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Move) → Prop) [DecidablePred E] : ℚ := #{s | E s} / 4 ^ n

/-- 双曲線 x² - y² = 16。 -/
def hyperbola : Set (ℤ × ℤ) := {p | p.1 ^ 2 - p.2 ^ 2 = 16}

instance : DecidablePred (· ∈ hyperbola) := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- (3) の対象：時刻 8 に点 P が双曲線 x² - y² = 16 上にあるとき，時刻 1，2，…，7 のいずれかに
点 P が点 (4, 2) にある条件付き確率。 -/
def condProb : ℚ :=
  prob 8 (fun s ↦ pos s 8 ∈ hyperbola ∧ ∃ t ∈ Icc (1 : ℕ) 7, pos s t = (4, 2)) /
    prob 8 (fun s ↦ pos s 8 ∈ hyperbola)

/-- (1) 時刻 8 に点 P が点 (4, 0) にある確率は 49/4096。 -/
theorem part1 : prob 8 (fun s ↦ pos s 8 = (4, 0)) = 49 / 4096 := by
  sorry

/-- (2) 時刻 8 に点 P が双曲線 x² - y² = 16 上にある確率は 7/256。 -/
theorem part2 : prob 8 (fun s ↦ pos s 8 ∈ hyperbola) = 7 / 256 := by
  sorry

/-- (3) 時刻 8 に点 P が双曲線 x² - y² = 16 上にあるとき，時刻 1，2，…，7 のいずれかに点 P が
点 (4, 2) にある条件付き確率は 45/1792。 -/
theorem part3 : condProb = 45 / 1792 := by
  sorry

end NyushiMath.Tohoku.Y2026.Science.Problem04
