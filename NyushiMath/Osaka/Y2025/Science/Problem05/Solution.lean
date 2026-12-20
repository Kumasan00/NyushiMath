module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence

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
    rw [NyushiMath.card_filter_snoc, Fintype.sum_bool]
    congr 1 <;> refine congrArg card (Finset.filter_congr fun s _ ↦ ?_) <;>
      simp only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
        after_concat] <;>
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
  rw [NyushiMath.eq_mul_pow_of_succ (a := fun k ↦ p (2 * k) - q (2 * k)) (r := 1 / 4) (fun k ↦ by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, p_sub_q_add_two]; ring) k]
  simp [p, q, prob_zero]

/-- (2) 正の整数 n に対し，p_n は n が奇数なら 0，偶数なら 1/3 + (2/3)(1/2)^n。 -/
theorem part2 (n : ℕ) (_hn : 0 < n) :
    (Odd n → p n = 0) ∧ (Even n → p n = 1 / 3 + 2 / 3 * (1 / 2) ^ n) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [hk]
    exact (prob_odd k).1
  · rw [hk, ← two_mul, pow_mul, NyushiMath.eq_of_succ_eq_mul_add (a := fun k ↦ p (2 * k))
      (p := 1 / 4) (q := 1 / 4) (by norm_num) (fun k ↦ by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, p_even_add_two]; ring) k]
    norm_num [p, prob_zero]
    ring

namespace Alt.Permutation

open Equiv Complex

/-- 文字列を 3 文字の置換とみる（橋渡し）：表の操作は互換 (0 1)，裏の操作は互換 (1 2) を右から
掛けることにあたる。コインの列 c₁，…，cₙ に対する操作後の文字列は，各位置 i に ABC の σ(i)
文字目を置いたもの（σ = τ_{c₁} τ_{c₂} ⋯ τ_{cₙ}，τ_表 = (0 1)，τ_裏 = (1 2)）。 -/
theorem after_eq_ofFn (l : List Bool) :
    after l = List.ofFn fun i ↦ !['A', 'B', 'C']
      ((l.map fun c ↦ if c then swap (0 : Fin 3) 1 else swap 1 2).prod i) := by
  induction l using List.reverseRecOn with
  | nil => simp [after, List.ofFn_succ]
  | append_singleton l c ih =>
    rw [after_concat, ih, List.map_append, List.prod_append]
    cases c <;> simp [op, List.ofFn_succ, Perm.mul_apply, swap_apply_of_ne_of_ne]

/-- 2つの操作はどちらも互換なので，n 回後の置換の符号は (-1)ⁿ（`sign` は準同型）。 -/
theorem sign_prod (l : List Bool) :
    Perm.sign (l.map fun c ↦ if c then swap (0 : Fin 3) 1 else swap 1 2).prod =
      (-1) ^ l.length := by
  rw [map_list_prod, List.map_map]
  have h (c : Bool) : (Perm.sign ∘ fun c ↦ if c then swap (0 : Fin 3) 1 else swap 1 2) c = -1 := by
    cases c <;> simp
  rw [List.map_congr_left fun c _ ↦ h c, List.map_const', List.prod_replicate]

/-- 文字列が ABC になるのは，置換が恒等置換（偶置換）のときだけ（3! = 6 通りの置換を調べる）。 -/
theorem sign_eq_one_of_ABC (σ : Perm (Fin 3))
    (h : (List.ofFn fun i ↦ !['A', 'B', 'C'] (σ i)) = ['A', 'B', 'C']) : Perm.sign σ = 1 := by
  revert σ
  decide

/-- 偶置換は恒等置換と2つの3-サイクル（交代群 A₃）なので，置換が偶置換なら文字列は
ABC，BCA，CAB のいずれか（3! = 6 通りの置換を調べる）。 -/
theorem ofFn_mem_of_sign_eq_one (σ : Perm (Fin 3)) (h : Perm.sign σ = 1) :
    (List.ofFn fun i ↦ !['A', 'B', 'C'] (σ i)) = ['A', 'B', 'C'] ∨
      (List.ofFn fun i ↦ !['A', 'B', 'C'] (σ i)) = ['B', 'C', 'A'] ∨
      (List.ofFn fun i ↦ !['A', 'B', 'C'] (σ i)) = ['C', 'A', 'B'] := by
  revert σ
  decide

/-- 奇数回の操作のあとの置換は奇置換なので，文字列は ABC でない。 -/
theorem after_ne_ABC (l : List Bool) (hl : Odd l.length) : after l ≠ ['A', 'B', 'C'] := by
  rw [after_eq_ofFn]
  intro h
  have h₁ := sign_eq_one_of_ABC _ h
  rw [sign_prod, hl.neg_one_pow] at h₁
  exact absurd h₁ (by decide)

/-- 偶数回の操作のあとの置換は偶置換なので，文字列は ABC，BCA，CAB のいずれか。 -/
theorem after_mem (l : List Bool) (hl : Even l.length) :
    after l = ['A', 'B', 'C'] ∨ after l = ['B', 'C', 'A'] ∨ after l = ['C', 'A', 'B'] := by
  rw [after_eq_ofFn]
  exact ofFn_mem_of_sign_eq_one _ (by rw [sign_prod, hl.neg_one_pow])

/-- n が奇数なら p_n = 0（n 回後の文字列は ABC にならない）。 -/
theorem p_of_odd (n : ℕ) (hn : Odd n) : p n = 0 := by
  rw [p, prob, div_eq_zero_iff]
  left
  simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro s _
  exact after_ne_ABC _ (by rwa [List.length_ofFn])

/-- n が偶数なら p_n + q_n + r_n = 1（n 回後の文字列は ABC，BCA，CAB のいずれか）。
ここで r_n は CAB である確率。 -/
theorem p_add_q_add_r_of_even (n : ℕ) (hn : Even n) :
    p n + q n + prob n ['C', 'A', 'B'] = 1 := by
  have hcard : #{s : Fin n → Bool | after (List.ofFn s) = ['A', 'B', 'C']} +
      #{s : Fin n → Bool | after (List.ofFn s) = ['B', 'C', 'A']} +
      #{s : Fin n → Bool | after (List.ofFn s) = ['C', 'A', 'B']} = 2 ^ n := by
    simp only [card_filter, ← sum_add_distrib]
    have h : ∀ s : Fin n → Bool,
        ((if after (List.ofFn s) = ['A', 'B', 'C'] then 1 else 0) +
          (if after (List.ofFn s) = ['B', 'C', 'A'] then 1 else 0) +
          (if after (List.ofFn s) = ['C', 'A', 'B'] then 1 else 0) : ℕ) = 1 := by
      intro s
      rcases after_mem (List.ofFn s) (by rwa [List.length_ofFn]) with h | h | h <;> simp [h]
    simp [h]
  simp only [p, q, prob]
  rw [← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
  exact_mod_cast hcard

/-- ℤ/3 の指標による分解：ω² + ω + 1 = 0（ω は 1 の虚数 3 乗根）に対し，
x_n = p_n + ω q_n + ω² r_n は2回の操作で 1/4 倍になる（固有値 1/2 + (1/4)(ω + ω²) = 1/4）。 -/
theorem char_add_two (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    (p (n + 2) : ℂ) + ω * q (n + 2) + ω ^ 2 * prob (n + 2) ['C', 'A', 'B'] =
      (p n + ω * q n + ω ^ 2 * prob n ['C', 'A', 'B']) / 4 := by
  simp only [p, q, prob_add_two_ABC, prob_add_two_BCA, prob_add_two_CAB]
  push_cast
  linear_combination ((prob n ['A', 'B', 'C'] : ℂ) + prob n ['B', 'C', 'A'] +
    prob n ['C', 'A', 'B']) / 4 * hω

/-- 指標の成分：p_{2k} + ω q_{2k} + ω² r_{2k} = (1/4)^k。 -/
theorem char_even (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (k : ℕ) :
    (p (2 * k) : ℂ) + ω * q (2 * k) + ω ^ 2 * prob (2 * k) ['C', 'A', 'B'] = (1 / 4) ^ k := by
  rw [NyushiMath.eq_mul_pow_of_succ (a := fun k ↦
      (p (2 * k) : ℂ) + ω * q (2 * k) + ω ^ 2 * prob (2 * k) ['C', 'A', 'B']) (r := 1 / 4)
    (fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by ring, char_add_two ω hω]; ring) k]
  simp [p, q, prob_zero]

/-- 2つの非自明な指標（ω と，もう一方の根 -1 - ω）の成分を比べると，q_{2k} = r_{2k}，
p_{2k} - q_{2k} = (1/4)^k。 -/
theorem q_eq_r_and_p_sub_q (k : ℕ) :
    q (2 * k) = prob (2 * k) ['C', 'A', 'B'] ∧ p (2 * k) - q (2 * k) = (1 / 4) ^ k := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 :=
    ⟨(-1 + √3 * I) / 2, by linear_combination (I ^ 2 * h3 + 3 * I_sq) / 4⟩
  have h₁ := char_even ω hω k
  have h₂ := char_even (-1 - ω) (by linear_combination hω) k
  have hω' : 2 * ω + 1 ≠ 0 := by
    intro h
    have h' : (2 * ω + 1) ^ 2 = -3 := by linear_combination 4 * hω
    rw [h] at h'
    norm_num at h'
  have hqr : (q (2 * k) : ℂ) = prob (2 * k) ['C', 'A', 'B'] := by
    have h : (2 * ω + 1) * (q (2 * k) - prob (2 * k) ['C', 'A', 'B']) = 0 := by
      linear_combination h₁ - h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hω')
  refine ⟨by exact_mod_cast hqr, ?_⟩
  refine Rat.cast_injective (α := ℂ) ?_
  push_cast
  linear_combination h₁ - (q (2 * k) : ℂ) * hω + ω ^ 2 * hqr

/-- (1) 別解（置換と指標）：正の整数 k に対し，p_{2k} - q_{2k} = (1/4)^k。 -/
theorem part1 (k : ℕ) (_hk : 0 < k) : p (2 * k) - q (2 * k) = (1 / 4) ^ k :=
  (q_eq_r_and_p_sub_q k).2

/-- (2) 別解（置換の符号と指標）：正の整数 n に対し，p_n は n が奇数なら 0，
偶数なら 1/3 + (2/3)(1/2)^n。 -/
theorem part2 (n : ℕ) (_hn : 0 < n) :
    (Odd n → p n = 0) ∧ (Even n → p n = 1 / 3 + 2 / 3 * (1 / 2) ^ n) := by
  refine ⟨p_of_odd n, fun hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, pow_mul]
  obtain ⟨hqr, hpq⟩ := q_eq_r_and_p_sub_q k
  have hsum := p_add_q_add_r_of_even (2 * k) (even_two_mul k)
  norm_num
  linear_combination hsum / 3 + 2 / 3 * hpq + hqr / 3

end Alt.Permutation

namespace Alt.SumAndDifference

/-- p_{n+2} + q_{n+2} の漸化式：偶数回後は p + q + r = 1 なので，
p_{2k+2} + q_{2k+2} = (1/4)(p_{2k} + q_{2k}) + 1/2。 -/
theorem p_add_q_add_two (k : ℕ) :
    p (2 * k + 2) + q (2 * k + 2) = (p (2 * k) + q (2 * k)) / 4 + 1 / 2 := by
  rw [p, q, p, q, prob_add_two_ABC, prob_add_two_BCA]
  linear_combination prob_even_sum k / 2

/-- p_{2k} + q_{2k} = (1/3)(1/4)^k + 2/3（p_{2k} + q_{2k} - 2/3 は公比 1/4 の等比数列）。 -/
theorem p_add_q_even (k : ℕ) : p (2 * k) + q (2 * k) = 1 / 3 * (1 / 4) ^ k + 2 / 3 := by
  rw [NyushiMath.eq_of_succ_eq_mul_add (a := fun k ↦ p (2 * k) + q (2 * k)) (p := 1 / 4)
    (q := 1 / 2) (by norm_num) (fun k ↦ by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, p_add_q_add_two]; ring) k]
  simp [p, q, prob_zero]
  norm_num

/-- (2) 別解（和と差の漸化式）：正の整数 n に対し，p_n は n が奇数なら 0，
偶数なら 1/3 + (2/3)(1/2)^n。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    (Odd n → p n = 0) ∧ (Even n → p n = 1 / 3 + 2 / 3 * (1 / 2) ^ n) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [hk]
    exact (prob_odd k).1
  · have hk' : 0 < k := by omega
    rw [hk, ← two_mul, pow_mul]
    linear_combination (p_add_q_even k + Problem05.part1 k hk') / 2

end Alt.SumAndDifference

namespace Alt.Symmetry

/-- 操作後の文字列はいつも3文字。 -/
theorem after_length_three (l : List Bool) : ∃ x y z, after l = [x, y, z] := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨'A', 'B', 'C', rfl⟩
  | append_singleton l c ih =>
    obtain ⟨x, y, z, h⟩ := ih
    rw [after_concat, h]
    cases c
    · exact ⟨x, z, y, rfl⟩
    · exact ⟨y, x, z, rfl⟩

/-- 左右を反転して A と C を入れかえる対称性：コインの表裏をすべて入れかえると，操作後の
文字列は，元の操作後の文字列を左右反転し A と C を入れかえたものになる
（表の操作（1，2文字目）と裏の操作（2，3文字目）が左右反転で入れかわり，ABC は ABC に戻る）。 -/
theorem after_map_not (l : List Bool) :
    after (l.map (!·)) =
      ((after l).map fun c ↦ if c = 'A' then 'C' else if c = 'C' then 'A' else c).reverse := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l c ih =>
    obtain ⟨x, y, z, h⟩ := after_length_three l
    rw [List.map_append, List.map_singleton, after_concat, after_concat, ih, h]
    cases c <;> rfl

/-- コインの列 s の表裏をすべて入れかえた列に対する操作後の文字列（`after_map_not` を
`Fin n → Bool` で書いたもの）。 -/
theorem after_ofFn_not {n : ℕ} (s : Fin n → Bool) :
    after (List.ofFn fun i ↦ !s i) =
      ((after (List.ofFn s)).map
        fun c ↦ if c = 'A' then 'C' else if c = 'C' then 'A' else c).reverse := by
  rw [← after_map_not, List.map_ofFn]
  rfl

/-- 対称性により q_n = r_n：表裏をすべて入れかえる対応で，BCA になる結果の列と CAB になる
結果の列が1対1に対応する（BCA を左右反転し A と C を入れかえると CAB，その逆も）。 -/
theorem q_eq_r (n : ℕ) : q n = prob n ['C', 'A', 'B'] := by
  rw [q, prob, prob]
  congr 2
  refine Finset.card_nbij' (fun s i ↦ !s i) (fun s i ↦ !s i) ?_ ?_ ?_ ?_ <;> intro s hs <;>
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hs ⊢
  · rw [after_ofFn_not, hs]
    rfl
  · rw [after_ofFn_not, hs]
    rfl
  · simp
  · simp

/-- (2) 別解（対称性）：正の整数 n に対し，p_n は n が奇数なら 0，
偶数なら 1/3 + (2/3)(1/2)^n。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    (Odd n → p n = 0) ∧ (Even n → p n = 1 / 3 + 2 / 3 * (1 / 2) ^ n) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [hk]
    exact (prob_odd k).1
  · have hk' : 0 < k := by omega
    rw [hk, ← two_mul, pow_mul]
    have hsum := prob_even_sum k
    rw [← p, ← q, ← q_eq_r] at hsum
    linear_combination (hsum + 2 * Problem05.part1 k hk') / 3

end Alt.Symmetry

end NyushiMath.Osaka.Y2025.Science.Problem05
