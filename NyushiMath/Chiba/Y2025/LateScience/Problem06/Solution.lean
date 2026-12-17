module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem06/README.md)

カードは左から順に `Fin n` で番号付けする（`k : Fin n` は左から k + 1 枚目）。
手順1でさいころを n 回投げた結果を `d : Fin n → Fin 6` で表す。`d k` は k + 1 回目の結果で，
出た目は `d k + 1`（`face`）。6ⁿ 通りの列はどれも同様に確からしい。
手順2で試行を n 回行った結果を `a : Fin n → Bool` で表す。`a k` は k + 1 回目の試行で
事象 A が起きた（`true`）か起きなかった（`false`）か。各回の試行は独立で，A が起きる確率は p。
手順1と手順2は独立。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem06

open Finset

/-- さいころの出た目（1 から 6 までの整数）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 見える面の数が x のカードを裏返したときに見える面の数：0 が見えていれば 1，1 が見えていれば 0
（表に 0，裏に 1 と書かれている）。 -/
def turnOver (x : ℕ) : ℕ := if x = 0 then 1 else 0

/-- 手順1の結果の b_{k+1}：0 が見えるように置いた左から k + 1 枚目のカードを，k + 1 回目に出た目が
奇数であれば裏返したときに見える面の数。 -/
def b {n : ℕ} (d : Fin n → Fin 6) (k : Fin n) : ℕ := if Odd (face (d k)) then turnOver 0 else 0

/-- 手順2の後の左から k + 1 枚目のカードの見える面の数：手順1の後の b_{k+1} から，k + 1 回目の試行で
A が起きたときに裏返す。 -/
def shown {n : ℕ} (d : Fin n → Fin 6) (a : Fin n → Bool) (k : Fin n) : ℕ :=
  if a k then turnOver (b d k) else b d k

/-- 手順2の後の n 枚のカードの見える面の数の合計 S。 -/
def S {n : ℕ} (d : Fin n → Fin 6) (a : Fin n → Bool) : ℕ := ∑ k, shown d a k

/-- 手順2の n 回の試行の結果が a となる確率：各回の確率（A が起きた回は p，起きなかった回は
1 - p）の積。 -/
def weight (p : ℝ) {n : ℕ} (a : Fin n → Bool) : ℝ := ∏ k, if a k then p else 1 - p

open Classical in
/-- 手順1，2の結果が事象 E を満たす確率：さいころの目の列 d と試行の結果の列 a の組で E を満たす
もの（d, a）それぞれの確率（d となる確率 1/6ⁿ と a となる確率の積。手順1と手順2は独立）の和。 -/
noncomputable def prob (p : ℝ) (n : ℕ) (E : (Fin n → Fin 6) → (Fin n → Bool) → Prop) : ℝ :=
  ∑ ω : (Fin n → Fin 6) × (Fin n → Bool) with E ω.1 ω.2, weight p ω.2 / 6 ^ n

/-- (1) n = 1 のとき，S が奇数である確率は 1/2。 -/
theorem part1 (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    prob p 1 (fun d a ↦ Odd (S d a)) = 1 / 2 := by
  sorry

/-- (2) n が奇数のとき，手順1により b₁ ≤ b₂ ≤ ⋯ ≤ bₙ となり，手順2の結果 S が奇数となる確率は
(n + 1)/2ⁿ⁺¹。 -/
theorem part2 (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) (hn : Odd n) :
    prob p n (fun d a ↦ Monotone (b d) ∧ Odd (S d a)) = (n + 1) / 2 ^ (n + 1) := by
  sorry

/-- (3) n が偶数（n ≥ 2）のとき，手順2による S が奇数であったときに手順1の結果が
b₁ ≤ b₂ ≤ ⋯ ≤ bₙ を満たしていた条件付き確率（S が奇数かつ b₁ ≤ ⋯ ≤ bₙ である確率を，S が奇数である
確率で割ったもの）は (n + 1 - (2p - 1)ⁿ)/2ⁿ。 -/
theorem part3 (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) (hn : Even n) (hn₂ : 2 ≤ n) :
    prob p n (fun d a ↦ Odd (S d a) ∧ Monotone (b d)) / prob p n (fun d a ↦ Odd (S d a)) =
      (n + 1 - (2 * p - 1) ^ n) / 2 ^ n := by
  sorry

end NyushiMath.Chiba.Y2025.LateScience.Problem06
