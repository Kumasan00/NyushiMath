module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence

/-!
# 慶應義塾大学 2025年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem03/README.md)

サイコロ 1 回の結果は `d : Fin 6` で表す（出た目は d + 1）。太郎と花子がそれぞれ n 回サイコロを
振った結果は，`ω : (Fin n → Fin 6) × (Fin n → Fin 6)` で表す（`ω.1 i` は太郎の赤いサイコロの，
`ω.2 i` は花子の青いサイコロの i + 1 回目の結果）。6ⁿ × 6ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem03

open Finset

/-- 4 つのマス A，B，C，D。 -/
inductive Square
  | A
  | B
  | C
  | D
  deriving DecidableEq, Fintype

/-- 矢印の向きに 1 マス進んだ先のマス：A → B → C → D → A。 -/
def next : Square → Square
  | .A => .B
  | .B => .C
  | .C => .D
  | .D => .A

/-- サイコロの出た目（1 から 6 までの整数）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- (b) 出た目に応じて進むマスの数：1 か 2 の目なら 1 マス，3 か 4 の目なら 2 マス，5 か 6 の目なら
3 マス。 -/
def steps (d : Fin 6) : ℕ :=
  if face d = 1 ∨ face d = 2 then 1 else if face d = 3 ∨ face d = 4 then 2 else 3

/-- (b) の 1 回の移動：マス s から，サイコロの結果 d に応じた数だけ矢印の向きに 1 マスずつ進む。 -/
def move (s : Square) (d : Fin 6) : Square := next^[steps d] s

/-- (b)(c) マス s を出発し，サイコロの結果の列 l（先頭が 1 回目）の順に移動を繰り返したあとの位置。
l の長さが n なら n 回目の位置。 -/
def position (s : Square) (l : List (Fin 6)) : Square := l.foldl move s

/-- (a) 太郎の n 回目の位置：A を出発し，赤いサイコロの結果に従って進む。 -/
def taro {n : ℕ} (ω : (Fin n → Fin 6) × (Fin n → Fin 6)) : Square :=
  position .A (List.ofFn ω.1)

/-- (a) 花子の n 回目の位置：B を出発し，青いサイコロの結果に従って進む。 -/
def hanako {n : ℕ} (ω : (Fin n → Fin 6) × (Fin n → Fin 6)) : Square :=
  position .B (List.ofFn ω.2)

/-- 事象 E の確率：太郎と花子がそれぞれ n 回サイコロを振った結果の 6ⁿ × 6ⁿ 通りの組 ω
（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) × (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ :=
  #{ω | E ω} / (6 ^ n * 6 ^ n)

/-- 太郎と花子の n 回目の位置が同じである確率 pₙ。 -/
def p (n : ℕ) : ℚ := prob n fun ω ↦ taro ω = hanako ω

/-- 1 回の移動では，元のマス以外の 3 マスに，それぞれ 2 通りの目で移る（元のマスには移らない）。 -/
theorem card_move (s u : Square) : #{d | move s d = u} = if s = u then 0 else 2 := by
  cases s <;> cases u <;> decide

/-- 列 τ のあとにもう 1 回サイコロを振って結果が d のとき，位置は τ のあとの位置から 1 回移動した
マスになる。 -/
theorem position_ofFn_snoc (s : Square) {n : ℕ} (τ : Fin n → Fin 6) (d : Fin 6) :
    position s (List.ofFn (Fin.snoc τ d : Fin (n + 1) → Fin 6)) =
      move (position s (List.ofFn τ)) d := by
  rw [List.ofFn_succ']
  simp [position]

/-- 太郎と花子が独立に動くとき，行き先が同じになる場合の数は，行き先のマス u ごとの
（太郎が u に着く場合の数）×（花子が u に着く場合の数）の和。 -/
theorem card_eq_sum_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → Square) (g : β → Square) :
    #{ω : α × β | f ω.1 = g ω.2} = ∑ u, #{a | f a = u} * #{b | g b = u} := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun ω ↦ f ω.1) (t := univ) fun _ _ ↦ by simp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← card_product]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h.symm⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.trans h₂.symm, h₁⟩

/-- n + 1 回目にマス u に着くのは，n 回目に u 以外のマスにいて，2 通りの目で u に移るとき。n 回目に u に
着く場合の数を Tₙ とすると Tₙ₊₁ = 2(6ⁿ - Tₙ)。 -/
theorem card_position_succ (s u : Square) (n : ℕ) :
    (#{a : Fin (n + 1) → Fin 6 | position s (List.ofFn a) = u} : ℚ) =
      2 * (6 ^ n - #{a : Fin n → Fin 6 | position s (List.ofFn a) = u}) := by
  have h : #{a : Fin (n + 1) → Fin 6 | position s (List.ofFn a) = u} =
      ∑ τ : Fin n → Fin 6, if position s (List.ofFn τ) = u then 0 else 2 := by
    simp only [← card_move, NyushiMath.card_filter_snoc, position_ofFn_snoc]
    simp only [card_filter]
    exact sum_comm
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin 6)))
    fun τ ↦ position s (List.ofFn τ) = u
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  have hc' := congrArg (Nat.cast (R := ℚ)) hc
  push_cast at hc'
  rw [h, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, ← hc']
  push_cast
  ring

/-- 1 回目の位置は，出発点以外の 3 マスのそれぞれが 2 通り。 -/
theorem card_position_one (s u : Square) :
    (#{a : Fin 1 → Fin 6 | position s (List.ofFn a) = u} : ℚ) = if s = u then 0 else 2 := by
  rw [card_position_succ]
  by_cases h : s = u <;> simp [position, h]

/-- 2 回目の位置は，出発点が 12 通り（確率 3/9），ほかの 3 マスのそれぞれが 8 通り（確率 2/9）。 -/
theorem card_position_two (s u : Square) :
    (#{a : Fin 2 → Fin 6 | position s (List.ofFn a) = u} : ℚ) = if s = u then 12 else 8 := by
  rw [card_position_succ, card_position_one]
  split_ifs <;> norm_num

/-- pₙ は，マス u ごとの（太郎が n 回目に u にいる場合の数）×（花子が n 回目に u にいる場合の数）の和を
6ⁿ × 6ⁿ で割ったもの。 -/
theorem p_eq_sum (n : ℕ) :
    p n = (∑ u, (#{a : Fin n → Fin 6 | position .A (List.ofFn a) = u} : ℚ) *
      #{b : Fin n → Fin 6 | position .B (List.ofFn b) = u}) / (6 ^ n * 6 ^ n) := by
  have h := card_eq_sum_mul (fun a : Fin n → Fin 6 ↦ position .A (List.ofFn a))
    fun b : Fin n → Fin 6 ↦ position .B (List.ofFn b)
  unfold p prob taro hanako
  rw [h]
  push_cast
  rfl

/-- 4 つのマスについての和。 -/
theorem sum_square (f : Square → ℚ) : ∑ u, f u = f .A + f .B + f .C + f .D := by
  have h : (univ : Finset Square) = {.A, .B, .C, .D} := by decide
  rw [h]
  simp [add_assoc]

/-- (i) (23)(24) 太郎と花子の 1 回目の位置が同じである確率は 2/9，(25)〜(28) 2 回目の位置が同じである
確率は 20/81。 -/
theorem part1 : p 1 = 2 / 9 ∧ p 2 = 20 / 81 := by
  constructor
  · -- C，D で同じ位置：2 × 2 + 2 × 2 通り
    simp only [p_eq_sum, card_position_one, sum_square, reduceCtorEq, ite_true, ite_false]
    norm_num
  · -- A，B，C，D で同じ位置：12 × 8 + 8 × 12 + 8 × 8 + 8 × 8 通り
    simp only [p_eq_sum, card_position_two, sum_square, reduceCtorEq, ite_true, ite_false]
    norm_num

/-- 2 人がマス s，t から 1 回ずつ移動して同じマスに着く目の組は，s = t なら 3 マス × 2 × 2 = 12 通り
（確率 1/3），s ≠ t なら（隣り合うマスでも対角線上のマスでも）s，t 以外の 2 マス × 2 × 2 = 8 通り
（確率 2/9）。 -/
theorem card_move_eq_move (s t : Square) :
    #{d : Fin 6 × Fin 6 | move s d.1 = move t d.2} = if s = t then 12 else 8 := by
  rw [card_eq_sum_mul (move s) (move t)]
  simp only [card_move]
  cases s <;> cases t <;> rfl

/-- n + 1 回目に位置が同じである場合の数は，n 回目までの結果 τ ごとに，n + 1 回目の移動で同じマスに着く
目の組を数えた和。 -/
theorem card_same_succ (n : ℕ) :
    #{ω : (Fin (n + 1) → Fin 6) × (Fin (n + 1) → Fin 6) | taro ω = hanako ω} =
      ∑ τ : (Fin n → Fin 6) × (Fin n → Fin 6),
        #{d : Fin 6 × Fin 6 | move (taro τ) d.1 = move (hanako τ) d.2} := by
  simp only [card_filter, Fintype.sum_prod_type]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin 6).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ ↦ Eq.trans (sum_congr rfl fun d _ ↦ ?_) sum_comm
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Fin 6).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun e _ ↦ if_congr ?_ rfl rfl
  simp only [taro, hanako, Fin.snocEquiv_apply, position_ofFn_snoc]

/-- 漸化式：n 回目の位置が同じなら確率 1/3，異なれば確率 2/9 で n + 1 回目の位置が同じになるので，
pₙ₊₁ = (1/3)pₙ + (2/9)(1 - pₙ) = (1/9)pₙ + 2/9。 -/
theorem p_succ (n : ℕ) : p (n + 1) = 1 / 9 * p n + 2 / 9 := by
  have hc := card_filter_add_card_filter_not
    (s := (univ : Finset ((Fin n → Fin 6) × (Fin n → Fin 6)))) fun τ ↦ taro τ = hanako τ
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  have hc' := congrArg (Nat.cast (R := ℚ)) hc
  push_cast at hc'
  have h6 : (6 : ℚ) ^ n ≠ 0 := by positivity
  have h : p (n + 1) = 1 / 3 * p n + 2 / 9 * (1 - p n) := by
    unfold p prob
    rw [card_same_succ]
    simp only [card_move_eq_move]
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    push_cast
    rw [← eq_sub_iff_add_eq'] at hc'
    rw [hc']
    field_simp
    ring
  rw [h]
  ring

/-- (ii) 自然数 n に対し，(29)〜(32) pₙ₊₁ = (1/9)pₙ + 2/9，(33)〜(36) pₙ = (1/4){1 - (1/9)ⁿ}。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    p (n + 1) = 1 / 9 * p n + 2 / 9 ∧ p n = 1 / 4 * (1 - (1 / 9) ^ n) := by
  refine ⟨p_succ n, ?_⟩
  -- pₙ - 1/4 は公比 1/9 の等比数列
  rw [NyushiMath.eq_of_succ_eq_mul_add_of_one_le (by norm_num) (fun n _ ↦ p_succ n) hn, part1.1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, pow_succ]
  ring

namespace Alt.Recurrence

/-- (i) 別解（漸化式）：(23)(24) 太郎と花子の 1 回目の位置が同じである確率は 2/9，
(25)〜(28) 2 回目の位置が同じである確率は 20/81。 -/
theorem part1 : p 1 = 2 / 9 ∧ p 2 = 20 / 81 := by
  -- 0 回目（出発点）の位置は異なるので p₀ = 0。(ii) の漸化式を 2 回使う。
  have h0 : p 0 = 0 := by simp [p, prob, taro, hanako, position]
  have h1 : p 1 = 2 / 9 := by rw [p_succ, h0]; norm_num
  exact ⟨h1, by rw [p_succ, h1]; norm_num⟩

end Alt.Recurrence

namespace Alt.PositionDistribution

/-- s を出発して n 回目にマス u にいる確率は，u = s なら 1/4 + (3/4)(-1/3)ⁿ，u ≠ s なら
1/4 - (1/4)(-1/3)ⁿ（確率 xₙ の漸化式 xₙ₊₁ = (1/3)(1 - xₙ) を解いたもの）。 -/
theorem card_position_div (s u : Square) (n : ℕ) :
    (#{a : Fin n → Fin 6 | position s (List.ofFn a) = u} : ℚ) / 6 ^ n =
      if s = u then 1 / 4 + 3 / 4 * (-1 / 3) ^ n else 1 / 4 - 1 / 4 * (-1 / 3) ^ n := by
  have h := NyushiMath.eq_of_succ_eq_mul_add (p := (-1 / 3 : ℚ)) (q := 1 / 3)
    (a := fun n ↦ (#{a : Fin n → Fin 6 | position s (List.ofFn a) = u} : ℚ) / 6 ^ n)
    (by norm_num) (fun n ↦ by
      have h6 : (6 : ℚ) ^ n ≠ 0 := by positivity
      simp only [card_position_succ]
      field_simp
      ring) n
  rw [h]
  by_cases hs : s = u <;> simp [position, hs] <;> ring

/-- 各マスでの確率の積の和をとって，pₙ = (1/4){1 - (1/9)ⁿ}。 -/
theorem p_eq (n : ℕ) : p n = 1 / 4 * (1 - (1 / 9) ^ n) := by
  have h9 : ((1 : ℚ) / 9) ^ n = (-1 / 3) ^ n * (-1 / 3) ^ n := by
    rw [← mul_pow]
    norm_num
  rw [p_eq_sum, sum_div]
  simp only [mul_div_mul_comm, card_position_div, sum_square, reduceCtorEq, ite_true, ite_false]
  rw [h9]
  ring

/-- (ii) 別解（各マスにいる確率）：自然数 n に対し，(29)〜(32) pₙ₊₁ = (1/9)pₙ + 2/9，
(33)〜(36) pₙ = (1/4){1 - (1/9)ⁿ}。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) :
    p (n + 1) = 1 / 9 * p n + 2 / 9 ∧ p n = 1 / 4 * (1 - (1 / 9) ^ n) := by
  refine ⟨?_, p_eq n⟩
  rw [p_eq, p_eq, pow_succ]
  ring

end Alt.PositionDistribution

end NyushiMath.Keio.Y2025.Commerce.Problem03
