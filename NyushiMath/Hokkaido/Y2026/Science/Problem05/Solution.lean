module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.DiceScore.Solution

/-!
# 北海道大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem05/README.md)

文系 第4問 (1) は (1) で試行回数を n = 3 とした場合。(2) は理系のみの設問。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.DiceScore` にある。

(2) では，ちょうど k 回目で試行を終了する確率を，k 回の目の列 `ω : Fin k → Fin 6`（6ᵏ 通り，
同様に確からしい）で数える。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem05

open NyushiMath.Hokkaido.Y2026.Common.DiceScore

/-- (1) n ≥ 2 のとき，n 回試行して最後の持ち点が 4 の倍数となる確率は 1 - (2n + 1)/3ⁿ。 -/
theorem part1 (n : ℕ) (hn : 2 ≤ n) :
    prob n (fun ω ↦ 4 ∣ score (List.ofFn ω)) = 1 - (2 * n + 1) / 3 ^ n :=
  Common.DiceScore.part1 n hn

/-- 出た目の列 l（先頭が 1 回目）の最後の回で試行を終了する：l のとおりに試行したあとの持ち点が
はじめて 15 以上となる。すなわち，最後の回のあとの持ち点は 15 以上で，それより前の各時点
（最初の j 回（j < l の長さ）のあと）の持ち点は 15 未満。 -/
def EndsAtLast (l : List (Fin 6)) : Prop :=
  15 ≤ score l ∧ ∀ j < l.length, score (l.take j) < 15

instance : DecidablePred EndsAtLast := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- ちょうど k 回目で試行を終了する確率：k 回の目の列 ω のうち，k 回目で終了するものの割合。 -/
def probEnd (k : ℕ) : ℚ := prob k fun ω ↦ EndsAtLast (List.ofFn ω)

/-! ### 持ち点の性質 -/

open Finset

/-- 続けて試行したときの持ち点：列 l₁ のあとに列 l₂ のとおりに試行したあとの持ち点は，
それぞれの持ち点の積。 -/
theorem score_append (l₁ l₂ : List (Fin 6)) : score (l₁ ++ l₂) = score l₁ * score l₂ := by
  simp [score_eq_prod]

/-- 掛ける数は 2 以上。 -/
theorem two_le_mult (d : Fin 6) : 2 ≤ mult d := by
  rcases mult_eq d with h | h | h <;> omega

/-- 掛ける数は 5 以下。 -/
theorem mult_le_five (d : Fin 6) : mult d ≤ 5 := by
  rcases mult_eq d with h | h | h <;> omega

/-- 持ち点は毎回 2 倍以上になるので，列 l のあとの持ち点は 2^(l の長さ) 以上。 -/
theorem pow_length_le_score (l : List (Fin 6)) : 2 ^ l.length ≤ score l := by
  induction l with
  | nil => simp [score_nil]
  | cons d l ih =>
    rw [score_cons, List.length_cons, pow_succ, mul_comm]
    exact Nat.mul_le_mul (two_le_mult d) ih

/-- 持ち点は試行のたびに増えるので，途中（最初の j 回のあと）の持ち点は最後の持ち点以下。 -/
theorem score_take_le (l : List (Fin 6)) (j : ℕ) : score (l.take j) ≤ score l := by
  conv_rhs => rw [← List.take_append_drop j l, score_append]
  have := pow_length_le_score (l.drop j)
  have := Nat.one_le_two_pow (n := (l.drop j).length)
  exact Nat.le_mul_of_pos_right _ (by omega)

/-! ### 終了する回の言い換え -/

/-- 列 l のあとにもう 1 回試行して目 d が出たとき，その回で試行を終了するのは，l のあとの持ち点が
15 未満で，それを mult d 倍すると 15 以上になるとき（持ち点は増えていくので，l の途中の持ち点も
15 未満になる）。 -/
theorem endsAtLast_append_singleton_iff (l : List (Fin 6)) (d : Fin 6) :
    EndsAtLast (l ++ [d]) ↔ score l < 15 ∧ 15 ≤ mult d * score l := by
  rw [EndsAtLast, score_append_singleton, mul_comm (score l)]
  constructor
  · rintro ⟨h, hj⟩
    refine ⟨?_, h⟩
    have := hj l.length (by simp)
    rwa [List.take_left] at this
  · rintro ⟨hl, h⟩
    refine ⟨h, fun j hj ↦ ?_⟩
    rw [List.length_append, List.length_singleton] at hj
    rw [List.take_append_of_le_length (by omega)]
    exact (score_take_le l j).trans_lt hl

/-- 試行前（0 回目）に終了することはない：最初の持ち点 1 は 15 未満。 -/
theorem probEnd_zero : probEnd 0 = 0 := by
  simp [probEnd, prob, EndsAtLast, score_nil]

/-- 5 回目以降に終了することはない：4 回試行したあとの持ち点は 2⁴ = 16 以上なので，
4 回目までに必ず終了する。 -/
theorem probEnd_eq_zero_of_five_le (k : ℕ) (hk : 5 ≤ k) : probEnd k = 0 := by
  rw [probEnd, prob, div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ω - ⟨-, h⟩
  have h4 := h 4 (by simp; omega)
  have := pow_length_le_score ((List.ofFn ω).take 4)
  rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)] at this
  omega

/-! ### 最後の回の目で分けて数える -/

/-- 最後の回の目 d とそれまでの n 回の目の列 τ に分けて数える：n + 1 回の目の列のうち Q を満たすもの
の数は，最後の回の目 d ごとの，Q (τ, d) を満たす τ の数の和。 -/
theorem card_filter_snoc {n : ℕ} (Q : (Fin (n + 1) → Fin 6) → Prop) [DecidablePred Q] :
    #{ω | Q ω} = ∑ d : Fin 6, #{τ : Fin n → Fin 6 | Q (Fin.snoc τ d)} := by
  simp only [Finset.card_filter]
  rw [← (Fin.snocEquiv (fun _ ↦ Fin 6)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- n 回の目の列 τ のあと目 d が出たときの n + 1 回の目の列は，τ の後ろに d を付けたもの。 -/
theorem ofFn_snoc {n : ℕ} (τ : Fin n → Fin 6) (d : Fin 6) :
    List.ofFn (Fin.snoc τ d : Fin (n + 1) → Fin 6) = List.ofFn τ ++ [d] := by
  rw [List.ofFn_succ_last]
  simp

/-- n 回のあとまだ終了していない（持ち点が 15 未満の）とき，n + 1 回目の目ごとに，n + 1 回目で
終了するか，n + 1 回のあとも持ち点が 15 未満かのどちらか一方になる：n + 1 回目で終了する列の数と，
n + 1 回のあとの持ち点が 15 未満の列の数の和は，n 回のあとの持ち点が 15 未満の列の数の 6 倍。 -/
theorem card_endsAtLast_add_card_lt (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | EndsAtLast (List.ofFn ω)} +
        #{ω : Fin (n + 1) → Fin 6 | score (List.ofFn ω) < 15} =
      6 * #{τ : Fin n → Fin 6 | score (List.ofFn τ) < 15} := by
  rw [card_filter_snoc, card_filter_snoc, ← Finset.sum_add_distrib]
  simp only [ofFn_snoc, endsAtLast_append_singleton_iff, score_append_singleton]
  rw [show 6 * #{τ : Fin n → Fin 6 | score (List.ofFn τ) < 15} =
      ∑ _d : Fin 6, #{τ : Fin n → Fin 6 | score (List.ofFn τ) < 15} by simp]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.card_filter_add_card_filter_not
    (s := ({τ : Fin n → Fin 6 | score (List.ofFn τ) < 15} : Finset _))
    (fun τ ↦ 15 ≤ mult d * score (List.ofFn τ)), Finset.filter_filter, Finset.filter_filter]
  congr 2
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := two_le_mult d
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> nlinarith
  · rintro ⟨_, h⟩
    linarith

/-- ちょうど n + 1 回目で終了する確率は，n 回のあとまだ終了していない（持ち点が 15 未満の）確率から，
n + 1 回のあともまだ終了していない確率を引いたもの。 -/
theorem probEnd_succ (n : ℕ) :
    probEnd (n + 1) = prob n (fun ω ↦ score (List.ofFn ω) < 15) -
      prob (n + 1) (fun ω ↦ score (List.ofFn ω) < 15) := by
  have h := card_endsAtLast_add_card_lt n
  have hq : (#{ω : Fin (n + 1) → Fin 6 | EndsAtLast (List.ofFn ω)} : ℚ) =
      6 * #{τ : Fin n → Fin 6 | score (List.ofFn τ) < 15} -
        #{ω : Fin (n + 1) → Fin 6 | score (List.ofFn ω) < 15} := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [probEnd, prob, prob, prob, hq, pow_succ]
  field_simp

/-- 試行前（0 回のあと）の持ち点 1 は 15 未満。 -/
theorem prob_lt_zero : prob 0 (fun ω ↦ score (List.ofFn ω) < 15) = 1 := by
  simp [prob, score_nil]

/-- 4 回以上試行したあとの持ち点は 2⁴ = 16 以上なので，15 未満となることはない。 -/
theorem prob_lt_eq_zero_of_four_le (k : ℕ) (hk : 4 ≤ k) :
    prob k (fun ω ↦ score (List.ofFn ω) < 15) = 0 := by
  rw [prob, div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ h
  have := pow_length_le_score (List.ofFn ω)
  rw [List.length_ofFn] at this
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
  omega

/-- 4 回目までに終了する確率の和は 1：ちょうど k + 1 回目で終了する確率は
（k 回のあとまだ終了していない確率）-（k + 1 回のあともまだ終了していない確率）なので，
k = 0, 1, 2, 3 について足すと（0 回のあとまだ終了していない確率 1）-（4 回のあともまだ終了して
いない確率 0）= 1。 -/
theorem sum_range_five_probEnd : ∑ k ∈ range 5, probEnd k = 1 := by
  rw [Finset.sum_range_succ', probEnd_zero, add_zero]
  simp only [probEnd_succ]
  rw [Finset.sum_range_sub', prob_lt_zero, prob_lt_eq_zero_of_four_le 4 le_rfl, sub_zero]

/-- 試行は確率 1 で終了する：ちょうど k 回目で終了する確率の，k = 0, 1, 2, … についての和は 1。 -/
theorem hasSum_probEnd : HasSum (fun k ↦ (probEnd k : ℝ)) 1 := by
  have h : HasSum (fun k ↦ (probEnd k : ℝ)) (∑ k ∈ range 5, (probEnd k : ℝ)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [probEnd_eq_zero_of_five_le k hk]
  rwa [← Rat.cast_sum, sum_range_five_probEnd, Rat.cast_one] at h

/-! ### 掛ける数の列で数える

目の列を，各回の掛ける数（2 になる目が 4 通り，3，5 になる目が 1 通りずつ）の列で分類して数える。
1 回目の掛ける数で分ける漸化式（樹形図の枝分かれ）を，持ち点が 15 以上になった枝は打ち切って
たどる。 -/

/-- 1 回目に掛ける数で分けて数える：持ち点 s から n + 1 回試行したあとの持ち点が 15 未満となる列の数は，
1 回目に 2 倍（4 通りの目），3 倍，5 倍したあとの持ち点から n 回試行したあとの持ち点が 15 未満となる
列の数の和。 -/
theorem card_mul_lt_succ (n s : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | s * score (List.ofFn ω) < 15} =
      4 * #{τ : Fin n → Fin 6 | s * 2 * score (List.ofFn τ) < 15} +
        #{τ : Fin n → Fin 6 | s * 3 * score (List.ofFn τ) < 15} +
        #{τ : Fin n → Fin 6 | s * 5 * score (List.ofFn τ) < 15} := by
  rw [card_filter_cons, Fin.sum_univ_six]
  simp only [score_ofFn_cons, ← mul_assoc, show mult 0 = 2 from rfl, show mult 1 = 2 from rfl,
    show mult 2 = 3 from rfl, show mult 3 = 2 from rfl, show mult 4 = 5 from rfl,
    show mult 5 = 2 from rfl]
  ring

/-- 持ち点 1 から始める場合の `card_mul_lt_succ`。 -/
theorem card_lt_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | score (List.ofFn ω) < 15} =
      4 * #{τ : Fin n → Fin 6 | 2 * score (List.ofFn τ) < 15} +
        #{τ : Fin n → Fin 6 | 3 * score (List.ofFn τ) < 15} +
        #{τ : Fin n → Fin 6 | 5 * score (List.ofFn τ) < 15} := by
  simpa only [one_mul] using card_mul_lt_succ n 1

/-- 持ち点 s から 0 回試行した（試行しない）あとの持ち点が 15 未満となる列（空の列 1 通り）が
あるのは s < 15 のとき。 -/
theorem card_mul_lt_zero (s : ℕ) :
    #{ω : Fin 0 → Fin 6 | s * score (List.ofFn ω) < 15} = if s < 15 then 1 else 0 := by
  split_ifs with h <;> simp [score_nil, h]

/-- 持ち点 s がすでに 15 以上なら，その後の持ち点が 15 未満となる列はない（枝の打ち切り）。 -/
theorem card_mul_lt_eq_zero (n s : ℕ) (hs : 15 ≤ s) :
    #{ω : Fin n → Fin 6 | s * score (List.ofFn ω) < 15} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ h
  have := pow_length_le_score (List.ofFn ω)
  have := Nat.one_le_two_pow (n := (List.ofFn ω).length)
  nlinarith

/-- 1 回目に掛ける数で分けて数える：持ち点 s から n + 1 回試行したあとの持ち点が 15 未満で，
持ち点 t から同じ列のとおりに試行したあとの持ち点が 15 以上となる列の数は，1 回目に 2 倍（4 通りの
目），3 倍，5 倍したあとの持ち点 s，t から n 回試行して数えたものの和（`card_endsAtLast_succ` のあと，
t は s に最後の回の掛ける数を掛けたものとして使う）。 -/
theorem card_mul_between_succ (n s t : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | s * score (List.ofFn ω) < 15 ∧ 15 ≤ t * score (List.ofFn ω)} =
      4 * #{τ : Fin n → Fin 6 |
          s * 2 * score (List.ofFn τ) < 15 ∧ 15 ≤ t * 2 * score (List.ofFn τ)} +
        #{τ : Fin n → Fin 6 |
          s * 3 * score (List.ofFn τ) < 15 ∧ 15 ≤ t * 3 * score (List.ofFn τ)} +
        #{τ : Fin n → Fin 6 |
          s * 5 * score (List.ofFn τ) < 15 ∧ 15 ≤ t * 5 * score (List.ofFn τ)} := by
  rw [card_filter_cons, Fin.sum_univ_six]
  simp only [score_ofFn_cons, ← mul_assoc, show mult 0 = 2 from rfl, show mult 1 = 2 from rfl,
    show mult 2 = 3 from rfl, show mult 3 = 2 from rfl, show mult 4 = 5 from rfl,
    show mult 5 = 2 from rfl]
  ring

/-- 持ち点 1 から始める場合の `card_mul_between_succ`。 -/
theorem card_between_succ (n t : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | score (List.ofFn ω) < 15 ∧ 15 ≤ t * score (List.ofFn ω)} =
      4 * #{τ : Fin n → Fin 6 |
          2 * score (List.ofFn τ) < 15 ∧ 15 ≤ t * 2 * score (List.ofFn τ)} +
        #{τ : Fin n → Fin 6 |
          3 * score (List.ofFn τ) < 15 ∧ 15 ≤ t * 3 * score (List.ofFn τ)} +
        #{τ : Fin n → Fin 6 |
          5 * score (List.ofFn τ) < 15 ∧ 15 ≤ t * 5 * score (List.ofFn τ)} := by
  simpa only [one_mul] using card_mul_between_succ n 1 t

/-- 0 回試行した（試行しない）ときに数える列（空の列 1 通り）があるのは s < 15 ≤ t のとき。 -/
theorem card_mul_between_zero (s t : ℕ) :
    #{ω : Fin 0 → Fin 6 | s * score (List.ofFn ω) < 15 ∧ 15 ≤ t * score (List.ofFn ω)} =
      if s < 15 ∧ 15 ≤ t then 1 else 0 := by
  split_ifs with h <;> simp [score_nil, h]

/-- 最後の回に掛ける数で分けて数える：ちょうど n + 1 回目で終了する列の数は，n 回のあとの持ち点が
15 未満で，それを 2 倍（4 通りの目），3 倍，5 倍すると 15 以上になる列の数の和。 -/
theorem card_endsAtLast_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | EndsAtLast (List.ofFn ω)} =
      4 * #{τ : Fin n → Fin 6 | score (List.ofFn τ) < 15 ∧ 15 ≤ 2 * score (List.ofFn τ)} +
        #{τ : Fin n → Fin 6 | score (List.ofFn τ) < 15 ∧ 15 ≤ 3 * score (List.ofFn τ)} +
        #{τ : Fin n → Fin 6 | score (List.ofFn τ) < 15 ∧ 15 ≤ 5 * score (List.ofFn τ)} := by
  rw [card_filter_snoc, Fin.sum_univ_six]
  simp only [ofFn_snoc, endsAtLast_append_singleton_iff, show mult 0 = 2 from rfl,
    show mult 1 = 2 from rfl, show mult 2 = 3 from rfl, show mult 3 = 2 from rfl,
    show mult 4 = 5 from rfl, show mult 5 = 2 from rfl]
  ring

/-! ### 各回で終了する確率 -/

/-- 1 回で終了することはない：1 回試行したあとの持ち点は 5 以下。 -/
theorem probEnd_one : probEnd 1 = 0 := by
  rw [probEnd, prob, div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ω - ⟨h, -⟩
  rw [score_ofFn, Fin.prod_univ_one] at h
  have := mult_le_five (ω 0)
  omega

/-- ちょうど 2 回目で終了する確率は 1/12：掛ける数の列が (3, 5)，(5, 3)，(5, 5) のときで，
3 通り。 -/
theorem probEnd_two : probEnd 2 = 1 / 12 := by
  have h : #{ω : Fin 2 → Fin 6 | EndsAtLast (List.ofFn ω)} = 3 := by
    simp only [card_endsAtLast_succ, card_between_succ, card_mul_between_zero, Nat.reduceMul]
    decide
  rw [probEnd, prob, h]
  norm_num

/-- 3 回試行したあとまだ終了していない（持ち点が 15 未満の）確率は 14/27：掛ける数の列が
(2, 2, 2)（4³ 通り）か，2 が 2 回と 3 が 1 回（3 × 4² 通り）のときで，112 通り。 -/
theorem prob_lt_three : prob 3 (fun ω ↦ score (List.ofFn ω) < 15) = 14 / 27 := by
  have h : #{ω : Fin 3 → Fin 6 | score (List.ofFn ω) < 15} = 112 := by
    simp only [card_lt_succ, card_mul_lt_succ, card_mul_lt_zero, Nat.reduceMul, card_mul_lt_eq_zero,
      Nat.reduceLeDiff]
    decide
  rw [prob, h]
  norm_num

/-- ちょうど 4 回目で終了する確率は 14/27：3 回のあとまだ終了していなければ，4 回目で必ず
終了する（4 回のあとの持ち点は 16 以上）。 -/
theorem probEnd_four : probEnd 4 = 14 / 27 := by
  rw [show probEnd 4 = _ from probEnd_succ 3, prob_lt_three,
    prob_lt_eq_zero_of_four_le 4 le_rfl, sub_zero]

/-- ちょうど 3 回目で終了する確率は 43/108：試行は 2，3，4 回目のどれかで終了するので，
余事象の確率 1 - 1/12 - 14/27。 -/
theorem probEnd_three : probEnd 3 = 43 / 108 := by
  have h := sum_range_five_probEnd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, probEnd_zero, probEnd_one, probEnd_two,
    probEnd_four] at h
  linarith

/-- (2) 終了するまでに試行した回数の期待値（ちょうど k 回目で終了する確率を重みとする k の和）は
371/108。 -/
theorem part2 : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (371 / 108) := by
  -- 5 回目以降に終了する確率は 0 なので，期待値は k = 0, 1, 2, 3, 4 の有限和
  have h : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (∑ k ∈ range 5, (k : ℝ) * probEnd k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [probEnd_eq_zero_of_five_le k hk]
  convert h using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, probEnd_zero, probEnd_one, probEnd_two,
    probEnd_three, probEnd_four]
  norm_num

namespace Alt.Direct

/-- ちょうど 3 回目で終了する確率は 43/108：2 回のあとの持ち点が 15 未満で，3 回目の掛ける数を
掛けると 15 以上になる列を，掛ける数の列で直接数えると 86 通り。 -/
theorem probEnd_three : probEnd 3 = 43 / 108 := by
  have h : #{ω : Fin 3 → Fin 6 | EndsAtLast (List.ofFn ω)} = 86 := by
    simp only [card_endsAtLast_succ, card_between_succ, card_mul_between_succ,
      card_mul_between_zero, Nat.reduceMul]
    decide
  rw [probEnd, prob, h]
  norm_num

/-- (2) 別解（各回で終了する確率の直接計算）：終了するまでに試行した回数の期待値は 371/108。 -/
theorem part2 : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (371 / 108) := by
  have h : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (∑ k ∈ range 5, (k : ℝ) * probEnd k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [probEnd_eq_zero_of_five_le k hk]
  convert h using 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, probEnd_zero, probEnd_one, probEnd_two,
    Alt.Direct.probEnd_three, probEnd_four]
  norm_num

end Alt.Direct

namespace Alt.TailSum

/-- 1 回試行したあとの持ち点は 5 以下なので，まだ終了していない確率は 1。 -/
theorem prob_lt_one : prob 1 (fun ω ↦ score (List.ofFn ω) < 15) = 1 := by
  have h : #{ω : Fin 1 → Fin 6 | score (List.ofFn ω) < 15} = 6 := by
    simp only [card_lt_succ, card_mul_lt_zero]
    decide
  rw [prob, h]
  norm_num

/-- 2 回試行したあとまだ終了していない（持ち点が 15 未満の）確率は 11/12：持ち点が 15 以上になるのは
掛ける数の列が (3, 5)，(5, 3)，(5, 5) のときだけで，15 未満は 36 - 3 = 33 通り。 -/
theorem prob_lt_two : prob 2 (fun ω ↦ score (List.ofFn ω) < 15) = 11 / 12 := by
  have h : #{ω : Fin 2 → Fin 6 | score (List.ofFn ω) < 15} = 33 := by
    simp only [card_lt_succ, card_mul_lt_succ, card_mul_lt_zero, Nat.reduceMul]
    decide
  rw [prob, h]
  norm_num

/-- 期待値は，k 回のあとまだ終了していない確率の和：終了するまでに試行した回数を T とすると，
P(T = k + 1) = P(T > k) - P(T > k + 1) より
1 P(T = 1) + 2 P(T = 2) + 3 P(T = 3) + 4 P(T = 4) = P(T > 0) + P(T > 1) + P(T > 2) + P(T > 3)
（P(T > 4) = 0）。 -/
theorem sum_range_five_mul_probEnd :
    ∑ k ∈ range 5, (k : ℚ) * probEnd k =
      ∑ k ∈ range 4, prob k (fun ω ↦ score (List.ofFn ω) < 15) := by
  have h1 : probEnd 1 = _ := probEnd_succ 0
  have h2 : probEnd 2 = _ := probEnd_succ 1
  have h3 : probEnd 3 = _ := probEnd_succ 2
  have h4 : probEnd 4 = _ := probEnd_succ 3
  rw [prob_lt_eq_zero_of_four_le 4 le_rfl] at h4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, probEnd_zero, h1, h2, h3, h4]
  push_cast
  ring

/-- (2) 別解（まだ終了していない確率の和）：終了するまでに試行した回数を T とすると，
E[T] = P(T > 0) + P(T > 1) + P(T > 2) + P(T > 3) = 1 + 1 + 11/12 + 14/27 = 371/108。 -/
theorem part2 : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (371 / 108) := by
  have h : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (∑ k ∈ range 5, (k : ℝ) * probEnd k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [probEnd_eq_zero_of_five_le k hk]
  convert h using 1
  rw [show (∑ k ∈ range 5, (k : ℝ) * probEnd k) = ((∑ k ∈ range 5, (k : ℚ) * probEnd k : ℚ) : ℝ) by
    push_cast; rfl, sum_range_five_mul_probEnd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, prob_lt_zero, prob_lt_one, prob_lt_two,
    prob_lt_three]
  norm_num

end Alt.TailSum

namespace Alt.FirstStep

/-- 持ち点 s ≥ 2 から 3 回試行したあとの持ち点は 8s ≥ 16 以上なので，15 未満となる列はない。 -/
theorem card_mul_lt_three_eq_zero (s : ℕ) (hs : 2 ≤ s) :
    #{ω : Fin 3 → Fin 6 | s * score (List.ofFn ω) < 15} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ h
  have := pow_length_le_score (List.ofFn ω)
  rw [List.length_ofFn] at this
  nlinarith

/-- 持ち点 s から始めたとき，終了するまでに試行する回数の期待値 Eₛ（k 回のあとまだ終了していない
確率の k = 0, 1, 2, 3 についての和）の漸化式：1 ≤ s < 15 なら，1 回目に 2 倍（確率 2/3），3 倍，
5 倍（確率 1/6 ずつ）したあとの持ち点からの期待値を使って Eₛ = 1 + (4 E₂ₛ + E₃ₛ + E₅ₛ)/6。 -/
theorem expect_rec (s : ℕ) (hs₁ : 1 ≤ s) (hs₁₅ : s < 15) :
    ∑ k ∈ range 4, (#{ω : Fin k → Fin 6 | s * score (List.ofFn ω) < 15} : ℚ) / 6 ^ k =
      1 + (4 * ∑ k ∈ range 4, (#{ω : Fin k → Fin 6 | s * 2 * score (List.ofFn ω) < 15} : ℚ) / 6 ^ k
        + ∑ k ∈ range 4, (#{ω : Fin k → Fin 6 | s * 3 * score (List.ofFn ω) < 15} : ℚ) / 6 ^ k
        + ∑ k ∈ range 4, (#{ω : Fin k → Fin 6 | s * 5 * score (List.ofFn ω) < 15} : ℚ) / 6 ^ k)
        / 6 := by
  conv_lhs => rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, card_mul_lt_succ 0 s, card_mul_lt_succ 1 s, card_mul_lt_succ 2 s,
    card_mul_lt_zero s]
  simp only [hs₁₅, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    card_mul_lt_three_eq_zero (s * 2) (by omega), card_mul_lt_three_eq_zero (s * 3) (by omega),
    card_mul_lt_three_eq_zero (s * 5) (by omega)]
  push_cast
  ring

/-- 持ち点 s がすでに 15 以上なら，それ以上試行しないので期待値 Eₛ は 0。 -/
theorem expect_eq_zero (s : ℕ) (hs : 15 ≤ s) :
    ∑ k ∈ range 4, (#{ω : Fin k → Fin 6 | s * score (List.ofFn ω) < 15} : ℚ) / 6 ^ k = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [card_mul_lt_eq_zero k s hs]
  simp

/-- (2) 別解（持ち点ごとの期待値の漸化式）：持ち点 s から終了までに試行する回数の期待値を Eₛ とすると，
s ≥ 15 なら Eₛ = 0，1 ≤ s < 15 なら Eₛ = 1 + (4 E₂ₛ + E₃ₛ + E₅ₛ)/6。終了に近い持ち点から順に
E₈ = E₉ = E₁₀ = E₁₂ = 1，E₆ = E₅ = 5/3，E₄ = 11/6，E₃ = 41/18，E₂ = 8/3，E₁ = 371/108。 -/
theorem part2 : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (371 / 108) := by
  have h : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (∑ k ∈ range 5, (k : ℝ) * probEnd k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [probEnd_eq_zero_of_five_le k hk]
  convert h using 1
  set E : ℕ → ℚ := fun s ↦
    ∑ k ∈ range 4, (#{ω : Fin k → Fin 6 | s * score (List.ofFn ω) < 15} : ℚ) / 6 ^ k with hE
  have hrec (s : ℕ) (hs₁ : 1 ≤ s) (hs₁₅ : s < 15) :
      E s = 1 + (4 * E (s * 2) + E (s * 3) + E (s * 5)) / 6 :=
    expect_rec s hs₁ hs₁₅
  have h0 (s : ℕ) (hs : 15 ≤ s) : E s = 0 := expect_eq_zero s hs
  -- 期待値は持ち点 1 からの E₁
  have h1 : ∑ k ∈ range 5, (k : ℚ) * probEnd k = E 1 := by
    rw [Alt.TailSum.sum_range_five_mul_probEnd, hE]
    simp only [prob, one_mul]
  -- 終了に近い持ち点から順に求める
  have e8 : E 8 = 1 := by
    rw [hrec 8 (by norm_num) (by norm_num), h0 (8 * 2) (by norm_num), h0 (8 * 3) (by norm_num),
      h0 (8 * 5) (by norm_num)]
    norm_num
  have e9 : E 9 = 1 := by
    rw [hrec 9 (by norm_num) (by norm_num), h0 (9 * 2) (by norm_num), h0 (9 * 3) (by norm_num),
      h0 (9 * 5) (by norm_num)]
    norm_num
  have e10 : E 10 = 1 := by
    rw [hrec 10 (by norm_num) (by norm_num), h0 (10 * 2) (by norm_num), h0 (10 * 3) (by norm_num),
      h0 (10 * 5) (by norm_num)]
    norm_num
  have e12 : E 12 = 1 := by
    rw [hrec 12 (by norm_num) (by norm_num), h0 (12 * 2) (by norm_num), h0 (12 * 3) (by norm_num),
      h0 (12 * 5) (by norm_num)]
    norm_num
  have e6 : E 6 = 5 / 3 := by
    rw [hrec 6 (by norm_num) (by norm_num), show 6 * 2 = 12 from rfl, e12,
      h0 (6 * 3) (by norm_num), h0 (6 * 5) (by norm_num)]
    norm_num
  have e5 : E 5 = 5 / 3 := by
    rw [hrec 5 (by norm_num) (by norm_num), show 5 * 2 = 10 from rfl, e10,
      h0 (5 * 3) (by norm_num), h0 (5 * 5) (by norm_num)]
    norm_num
  have e4 : E 4 = 11 / 6 := by
    rw [hrec 4 (by norm_num) (by norm_num), show 4 * 2 = 8 from rfl, e8,
      show 4 * 3 = 12 from rfl, e12, h0 (4 * 5) (by norm_num)]
    norm_num
  have e3 : E 3 = 41 / 18 := by
    rw [hrec 3 (by norm_num) (by norm_num), show 3 * 2 = 6 from rfl, e6,
      show 3 * 3 = 9 from rfl, e9, h0 (3 * 5) (by norm_num)]
    norm_num
  have e2 : E 2 = 8 / 3 := by
    rw [hrec 2 (by norm_num) (by norm_num), show 2 * 2 = 4 from rfl, e4,
      show 2 * 3 = 6 from rfl, e6, show 2 * 5 = 10 from rfl, e10]
    norm_num
  have e1 : E 1 = 371 / 108 := by
    rw [hrec 1 (by norm_num) (by norm_num), show 1 * 2 = 2 from rfl, e2,
      show 1 * 3 = 3 from rfl, e3, show 1 * 5 = 5 from rfl, e5]
    norm_num
  rw [show (∑ k ∈ range 5, (k : ℝ) * probEnd k) = ((∑ k ∈ range 5, (k : ℚ) * probEnd k : ℚ) : ℝ) by
    push_cast; rfl, h1, e1]
  norm_num

end Alt.FirstStep

end NyushiMath.Hokkaido.Y2026.Science.Problem05
