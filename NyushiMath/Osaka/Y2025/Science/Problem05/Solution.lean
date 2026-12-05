module

public import Mathlib

/-!
# 大阪大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem05/README.md)

文字列は文字のリスト `List Char` で表す（例：BAC は `['B', 'A', 'C']`）。コインの表を `true`，
裏を `false` とし，コインを n 回投げた結果を `s : Fin n → Bool`（`s i` は i + 1 回目の結果）で
表す。確率は 2^n 通りの結果の列のうち条件を満たすものの個数を 2^n で割ったもの。
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem05

open Finset

/-- 操作：コインの結果 c が表（`true`）なら文字列の左から1文字目と2文字目を，
裏（`false`）なら2文字目と3文字目を入れかえる（3文字未満の文字列は使われない）。 -/
def op : List Char → Bool → List Char
  | a :: b :: l, true => b :: a :: l
  | a :: b :: c :: l, false => a :: c :: b :: l
  | l, _ => l

/-- 最初の文字列 ABC から，コインの出方 `coins` の順に操作を行ったあとの文字列。 -/
def after (coins : List Bool) : List Char := coins.foldl op ['A', 'B', 'C']

/-- コインを n 回続けて投げたあとの文字列が w である確率。 -/
def prob (n : ℕ) (w : List Char) : ℚ :=
  (#{s : Fin n → Bool | after (List.ofFn s) = w} : ℚ) / 2 ^ n

/-- p_n：コインを n 回続けて投げたあとの文字列が ABC である確率。 -/
def p (n : ℕ) : ℚ := prob n ['A', 'B', 'C']

/-- q_n：コインを n 回続けて投げたあとの文字列が BCA である確率。 -/
def q (n : ℕ) : ℚ := prob n ['B', 'C', 'A']

/-- 各操作は2回行うと元に戻る（同じ2文字を入れかえ直す）。 -/
theorem op_op (w : List Char) (c : Bool) : op (op w c) c = w := by
  cases c <;> rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> rfl

/-- 最後の1回の操作：コインの列の末尾に c を足すと，最後に c による操作を行う。 -/
theorem after_concat (l : List Bool) (c : Bool) : after (l ++ [c]) = op (after l) c := by
  simp [after, List.foldl_append]

/-- n + 1 回目の操作で文字列が w になるのは，n 回後の文字列が w に同じ操作をしたものであるとき。
したがって n + 1 回後に w である確率は，n 回後に op w 表，op w 裏 である確率の平均。 -/
theorem prob_succ (n : ℕ) (w : List Char) :
    prob (n + 1) w = (prob n (op w true) + prob n (op w false)) / 2 := by
  have hcard : #{s : Fin (n + 1) → Bool | after (List.ofFn s) = w} =
      #{s : Fin n → Bool | after (List.ofFn s) = op w true} +
        #{s : Fin n → Bool | after (List.ofFn s) = op w false} := by
    simp only [card_filter]
    rw [← (Fin.snocEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
      simp only [Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
        List.concat_eq_append, after_concat] <;>
      congr 1 <;> apply propext <;>
      exact ⟨fun h ↦ h ▸ (op_op _ _).symm, fun h ↦ h ▸ op_op _ _⟩
  simp only [prob, hcard, pow_succ]
  push_cast
  ring

/-- 最初（0 回）の文字列は ABC。 -/
theorem prob_zero (w : List Char) : prob 0 w = if w = ['A', 'B', 'C'] then 1 else 0 := by
  rw [prob]
  split_ifs with h
  · subst h
    simp [after]
  · simp only [pow_zero, div_one, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro s _
    rwa [List.ofFn_zero, after, List.foldl_nil, eq_comm]

/-- 2回の操作による推移（ABC へ）：p_{n+2} = (1/2)p_n + (1/4)(q_n + r_n)。ここで r_n は CAB である確率。 -/
theorem prob_add_two_ABC (n : ℕ) :
    prob (n + 2) ['A', 'B', 'C'] = prob n ['A', 'B', 'C'] / 2 +
      (prob n ['B', 'C', 'A'] + prob n ['C', 'A', 'B']) / 4 := by
  simp only [prob_succ, op]
  ring

/-- 2回の操作による推移（BCA へ）：q_{n+2} = (1/2)q_n + (1/4)(p_n + r_n)。 -/
theorem prob_add_two_BCA (n : ℕ) :
    prob (n + 2) ['B', 'C', 'A'] = prob n ['B', 'C', 'A'] / 2 +
      (prob n ['A', 'B', 'C'] + prob n ['C', 'A', 'B']) / 4 := by
  simp only [prob_succ, op]
  ring

/-- 2回の操作による推移（CAB へ）：r_{n+2} = (1/2)r_n + (1/4)(p_n + q_n)。 -/
theorem prob_add_two_CAB (n : ℕ) :
    prob (n + 2) ['C', 'A', 'B'] = prob n ['C', 'A', 'B'] / 2 +
      (prob n ['A', 'B', 'C'] + prob n ['B', 'C', 'A']) / 4 := by
  simp only [prob_succ, op]
  ring

/-- コインを偶数回投げたあとの文字列は ABC，BCA，CAB のいずれかで，BAC，ACB，CBA にはならない。 -/
theorem prob_even (k : ℕ) :
    prob (2 * k) ['B', 'A', 'C'] = 0 ∧ prob (2 * k) ['A', 'C', 'B'] = 0 ∧
      prob (2 * k) ['C', 'B', 'A'] = 0 := by
  induction k with
  | zero => simp [prob_zero]
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    simp only [prob_succ, op, h₁, h₂, h₃]
    norm_num

/-- コインを奇数回投げたあとの文字列は BAC，ACB，CBA のいずれかで，ABC，BCA，CAB にはならない。 -/
theorem prob_odd (k : ℕ) :
    prob (2 * k + 1) ['A', 'B', 'C'] = 0 ∧ prob (2 * k + 1) ['B', 'C', 'A'] = 0 ∧
      prob (2 * k + 1) ['C', 'A', 'B'] = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := prob_even k
  simp only [prob_succ, op, h₁, h₂, h₃]
  norm_num

/-- 偶数回後の文字列は ABC，BCA，CAB のいずれかなので，p_{2k} + q_{2k} + r_{2k} = 1。 -/
theorem prob_even_sum (k : ℕ) :
    prob (2 * k) ['A', 'B', 'C'] + prob (2 * k) ['B', 'C', 'A'] +
      prob (2 * k) ['C', 'A', 'B'] = 1 := by
  induction k with
  | zero => simp [prob_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, prob_add_two_ABC, prob_add_two_BCA,
      prob_add_two_CAB]
    linear_combination ih

/-- p_{n+2} - q_{n+2} = (1/4)(p_n - q_n)。 -/
theorem p_sub_q_add_two (n : ℕ) : p (n + 2) - q (n + 2) = (p n - q n) / 4 := by
  rw [p, q, p, q, prob_add_two_ABC, prob_add_two_BCA]
  ring

/-- p_{2k+2} = (1/4)p_{2k} + 1/4（p_{2k} + q_{2k} + r_{2k} = 1 を使う）。 -/
theorem p_even_add_two (k : ℕ) : p (2 * k + 2) = p (2 * k) / 4 + 1 / 4 := by
  rw [p, p, prob_add_two_ABC]
  linear_combination prob_even_sum k / 4

/-- (1) 正の整数 k に対し，p_{2k} - q_{2k} = (1/4)^k。 -/
theorem part1 (k : ℕ) (_hk : 0 < k) : p (2 * k) - q (2 * k) = (1 / 4) ^ k := by
  clear _hk
  induction k with
  | zero => simp [p, q, prob_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, p_sub_q_add_two, ih, pow_succ]
    ring

/-- (2) 正の整数 n に対し，p_n は n が奇数なら 0，偶数なら 1/3 + (2/3)(1/2)^n。 -/
theorem part2 (n : ℕ) (_hn : 0 < n) :
    (Odd n → p n = 0) ∧ (Even n → p n = 1 / 3 + 2 / 3 * (1 / 2) ^ n) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [hk]
    exact (prob_odd k).1
  · rw [hk, ← two_mul, pow_mul]
    clear hk _hn
    induction k with
    | zero => simp [p, prob_zero]; norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, p_even_add_two, ih, pow_succ]
      ring

end NyushiMath.Osaka.Y2025.Science.Problem05
