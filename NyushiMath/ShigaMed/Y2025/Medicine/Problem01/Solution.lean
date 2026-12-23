module

public import Mathlib

/-!
# 滋賀医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem01/README.md)

同じ色の玉も区別し，玉に 0 から番号を付ける。はじめに袋に入っている 20 個の玉を番号 0, 1, …, 19 で
表し，そのうち番号が n より小さい n 個を赤玉，残りを白玉とする。3 回の試行の結果は，k + 1 回目
（k = 0, 1, 2）に取り出した玉の番号 `ω k` の列で表す。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem01

open Finset

/-! ### 問題の設定 -/

/-- 番号 b の玉が赤玉である：赤玉は番号 0, 1, …, n - 1 の n 個。 -/
def IsRed (n b : ℕ) : Prop := b < n

instance (n b : ℕ) : Decidable (IsRed n b) := inferInstanceAs (Decidable (b < n))

/-- ちょうど 2 回赤玉が出る：3 回の試行で順に番号 b 0，b 1，b 2 の玉を取り出したとき，赤玉の回が
ちょうど 2 回ある。 -/
def TwoReds (n : ℕ) (b : Fin 3 → ℕ) : Prop := #{k | IsRed n (b k)} = 2

instance (n : ℕ) (b : Fin 3 → ℕ) : Decidable (TwoReds n b) :=
  inferInstanceAs (Decidable (_ = _))

/-- 事象 E の確率：起こりうる結果 ω の全体 Ω（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
def prob {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] : ℚ :=
  #{ω | E ω} / Fintype.card Ω

/-- (1) の試行の結果：取り出した玉をもとに戻すので，各回とも 20 個の玉のどれか 1 個を取り出す。 -/
abbrev DrawsWithReplacement := Fin 3 → Fin 20

/-- (2) の試行の結果：取り出した玉をもとに戻さないので，20 個の玉から異なる 3 個を順に取り出す。 -/
abbrev DrawsWithoutReplacement := Fin 3 ↪ Fin 20

/-- (3) の試行の結果：取り出した玉をもとに戻した上で，1 回ごとに新たに白玉を 1 個入れるので，
k + 1 回目（k = 0, 1, 2）は 20 + k 個の玉のどれか 1 個を取り出す。1 回目，2 回目の後に入れる白玉の
番号を順に 20，21 とする。 -/
abbrev DrawsAddingWhite := (k : Fin 3) → Fin (20 + k)

/-- P_n：玉をもとに戻す試行を 3 回続けて行うとき，ちょうど 2 回赤玉が出る確率。 -/
def P (n : ℕ) : ℚ := prob fun ω : DrawsWithReplacement ↦ TwoReds n fun k ↦ ω k

/-- Q_n：玉をもとに戻さない試行を 3 回続けて行うとき，ちょうど 2 回赤玉が出る確率。 -/
noncomputable def Q (n : ℕ) : ℚ := prob fun ω : DrawsWithoutReplacement ↦ TwoReds n fun k ↦ ω k

/-- R_n：玉をもとに戻した上で新たに白玉を 1 個入れる試行を 3 回続けて行うとき，ちょうど 2 回赤玉が
出る確率。 -/
def R (n : ℕ) : ℚ := prob fun ω : DrawsAddingWhite ↦ TwoReds n fun k ↦ ω k

/-- 問いの対象：赤玉の個数 n（20 個のうちの個数なので 0 ≦ n ≦ 20）のうち，f n を最大にするもの
全体。 -/
def maximizers (f : ℕ → ℚ) : Set ℕ := {n ∈ Set.Icc 0 20 | IsMaxOn f (Set.Icc 0 20) n}

/-! ### 主定理 -/

/-- (1) P_n を最大にする n は n = 13。 -/
theorem part1 : maximizers P = {13} := by
  sorry

/-- (2) Q_n を最大にする n は n = 13，14。 -/
theorem part2 : maximizers Q = {13, 14} := by
  sorry

/-- (3) R_n を最大にする n は n = 14。 -/
theorem part3 : maximizers R = {14} := by
  sorry

end NyushiMath.ShigaMed.Y2025.Medicine.Problem01
