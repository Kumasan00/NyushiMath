module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence

/-!
# 東京大学 2025年度入試 文科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Humanities/Problem03/README.md)

白玉を `true`，黒玉を `false` で表す。コインの表を `true`（白玉をおく），裏を `false` とする。
玉の並びは **右から順に** 並べたリストで持つ（先頭が一番右の玉）。

解答は右端2つの玉の色の組 (右から1番目, 右から2番目) の推移を追う。
手順 (∗) を n 回行った時点で右端2つが (白, 白)，(白, 黒)，(黒, 白)，(黒, 黒) である確率を
それぞれ aₙ, bₙ, cₙ, dₙ とおくと，
aₙ₊₁ = (aₙ + bₙ + cₙ)/2，bₙ₊₁ = dₙ/2，cₙ₊₁ = aₙ/2，dₙ₊₁ = (bₙ + cₙ + dₙ)/2 が成り立つ。
差 aₙ - dₙ と和 aₙ + dₙ の漸化式を解いて aₙ を求める。
`count_tt` などは，同じ漸化式をコインの出方の数（確率の 2ⁿ 倍）について述べたもので，
その docstring の aₙ, bₙ, cₙ, dₙ は出方の数を表す。`stateProb_succ_tt` などはそれを 2ⁿ⁺¹ で割る。
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Humanities.Problem03

open Finset

/-- 手順 (∗)：色 c の玉を右端におき，それが1つ左の玉 a と異なり2つ左の玉 b と一致するなら
a を c にとりかえる。 -/
def step : List Bool → Bool → List Bool
  | a :: b :: l, c => if c ≠ a ∧ c = b then c :: c :: b :: l else c :: a :: b :: l
  | l, c => c :: l

/-- 白玉2個から始めて，コインの出方 `coins` の順に手順 (∗) を行った後の玉の並び（右から順）。 -/
def balls (coins : List Bool) : List Bool := coins.foldl step [true, true]

/-- 手順 (∗) を n 回行った時点で玉の並びが性質 P を満たす確率。 -/
def prob (n : ℕ) (P : List Bool → Prop) [DecidablePred P] : ℚ :=
  ((Finset.univ.filter fun s : Fin n → Bool ↦ P (balls (List.ofFn s))).card : ℚ) / 2 ^ n

/-- 玉の並びの右端2つの色の組 (右から1番目, 右から2番目)。 -/
def top2 : List Bool → Bool × Bool
  | x :: y :: _ => (x, y)
  | _ => (false, false)

/-- 右端2つが v のとき，色 c の玉をおいて手順 (∗) を行った後の右端2つ。 -/
def next (v : Bool × Bool) (c : Bool) : Bool × Bool :=
  (c, if c ≠ v.1 ∧ c = v.2 then c else v.1)

/-- 手順 (∗) は右端に c をおき，1つ左の玉を必要ならとりかえる。 -/
theorem step_cons (x y : Bool) (l : List Bool) (c : Bool) :
    step (x :: y :: l) c = c :: (if c ≠ x ∧ c = y then c else x) :: y :: l := by
  change (if c ≠ x ∧ c = y then _ else _) = _
  split_ifs <;> rfl

/-- 手順 (∗) を何回行っても，玉は2個以上並んでいる。 -/
theorem balls_shape (coins : List Bool) : ∃ x y l, balls coins = x :: y :: l := by
  suffices ∀ (x y : Bool) (l : List Bool), ∃ x' y' l', coins.foldl step (x :: y :: l) =
      x' :: y' :: l' from this true true []
  induction coins with
  | nil => exact fun x y l ↦ ⟨x, y, l, rfl⟩
  | cons c coins ih =>
    intro x y l
    rw [List.foldl_cons, step_cons]
    exact ih _ _ _

/-- 右端2つの組の推移：手順 (∗) の後の右端2つは，前の右端2つと新しい玉の色だけで決まる。 -/
theorem top2_step (coins : List Bool) (c : Bool) :
    top2 (step (balls coins) c) = next (top2 (balls coins)) c := by
  obtain ⟨x, y, l, h⟩ := balls_shape coins
  rw [h, step_cons]
  rfl

/-- n + 1 回目の手順は，n 回目までの並びに最後のコインで手順 (∗) を行うことである。 -/
theorem balls_snoc {n : ℕ} (s : Fin n → Bool) (c : Bool) :
    balls (List.ofFn (Fin.snoc (α := fun _ ↦ Bool) s c)) = step (balls (List.ofFn s)) c := by
  rw [List.ofFn_succ', List.concat_eq_append, balls, List.foldl_concat]
  simp [balls]

/-- n + 1 回のコインの出方は，n 回までの出方と最後の出方に分けて数えられる。 -/
theorem card_succ (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    (univ.filter fun s : Fin (n + 1) → Bool ↦ P (balls (List.ofFn s))).card =
      (univ.filter fun s : Fin n → Bool ↦ P (step (balls (List.ofFn s)) true)).card +
        (univ.filter fun s : Fin n → Bool ↦ P (step (balls (List.ofFn s)) false)).card := by
  rw [NyushiMath.card_filter_snoc, Fintype.sum_bool]
  simp only [balls_snoc]

/-- 手順 (∗) を n 回行った時点で右端2つが v となるコインの出方の数。 -/
def count (n : ℕ) (v : Bool × Bool) : ℕ :=
  (univ.filter fun s : Fin n → Bool ↦ top2 (balls (List.ofFn s)) = v).card

/-- 右端2つについての条件 Q を満たす出方の数は，Q を満たす組 v についての count n v の和。 -/
theorem card_filter_top2 (n : ℕ) (Q : Bool × Bool → Prop) [DecidablePred Q] :
    (univ.filter fun s : Fin n → Bool ↦ Q (top2 (balls (List.ofFn s)))).card =
      ∑ v, if Q v then count n v else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun s ↦ top2 (balls (List.ofFn s)))
    (t := univ) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [filter_filter, count]
  split_ifs with hv
  · congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl; exact ⟨hv, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro s - ⟨hQ, rfl⟩
    exact hv hQ

/-- 状態遷移：count (n + 1) w は，next v c = w となる (v, c) についての count n v の和。 -/
theorem count_succ (n : ℕ) (w : Bool × Bool) :
    count (n + 1) w = ∑ c : Bool, ∑ v, if next v c = w then count n v else 0 := by
  rw [count, card_succ (P := fun l ↦ top2 l = w), Fintype.sum_bool]
  simp only [top2_step]
  rw [card_filter_top2 n (fun v ↦ next v true = w), card_filter_top2 n (fun v ↦ next v false = w)]

/-- aₙ₊₁ = aₙ + bₙ + cₙ（右端2つが (白, 白)）。 -/
theorem count_tt (n : ℕ) : count (n + 1) (true, true) =
    count n (true, true) + count n (true, false) + count n (false, true) := by
  simp [count_succ, Fintype.sum_prod_type, next]

/-- bₙ₊₁ = dₙ（右端2つが (白, 黒)）。 -/
theorem count_tf (n : ℕ) : count (n + 1) (true, false) = count n (false, false) := by
  simp [count_succ, Fintype.sum_prod_type, next]

/-- cₙ₊₁ = aₙ（右端2つが (黒, 白)）。 -/
theorem count_ft (n : ℕ) : count (n + 1) (false, true) = count n (true, true) := by
  simp [count_succ, Fintype.sum_prod_type, next]

/-- dₙ₊₁ = dₙ + bₙ + cₙ（右端2つが (黒, 黒)）。 -/
theorem count_ff (n : ℕ) : count (n + 1) (false, false) =
    count n (false, false) + count n (true, false) + count n (false, true) := by
  simp [count_succ, Fintype.sum_prod_type, next]
  ring

/-- 初期状態：0 回の時点では右端2つは (白, 白)。 -/
theorem count_zero (v : Bool × Bool) : count 0 v = if v = (true, true) then 1 else 0 := by
  revert v
  decide

/-- 手順 (∗) を n 回行った時点で右端2つが v である確率。
v = (白, 白)，(白, 黒)，(黒, 白)，(黒, 黒) のものが aₙ, bₙ, cₙ, dₙ。 -/
def stateProb (n : ℕ) (v : Bool × Bool) : ℚ := prob n (fun l ↦ top2 l = v)

/-- 右端2つが v である確率は，そうなるコインの出方の数を 2ⁿ で割ったもの。 -/
theorem stateProb_eq (n : ℕ) (v : Bool × Bool) : stateProb n v = count n v / 2 ^ n := rfl

/-- 初期状態：a₀ = 1，b₀ = c₀ = d₀ = 0。 -/
theorem stateProb_zero (v : Bool × Bool) : stateProb 0 v = if v = (true, true) then 1 else 0 := by
  rw [stateProb_eq, count_zero]
  split_ifs <;> norm_num

/-- 確率の和：aₙ + bₙ + cₙ + dₙ = 1。 -/
theorem stateProb_sum (n : ℕ) :
    stateProb n (true, true) + stateProb n (true, false) + stateProb n (false, true) +
      stateProb n (false, false) = 1 := by
  have h := card_filter_top2 n (fun _ ↦ True)
  have h2 : (univ.filter fun _ : Fin n → Bool ↦ True).card = 2 ^ n := by simp
  simp only [ite_true, Fintype.sum_prod_type, Fintype.sum_bool, h2] at h
  simp only [stateProb_eq, ← add_div]
  rw [div_eq_one_iff_eq (by positivity)]
  exact_mod_cast (by rw [h]; ring : count n (true, true) + count n (true, false) +
    count n (false, true) + count n (false, false) = 2 ^ n)

/-- aₙ₊₁ = (aₙ + bₙ + cₙ)/2。 -/
theorem stateProb_succ_tt (n : ℕ) : stateProb (n + 1) (true, true) =
    (stateProb n (true, true) + stateProb n (true, false) + stateProb n (false, true)) / 2 := by
  simp only [stateProb_eq, count_tt]
  push_cast
  rw [pow_succ]
  ring

/-- bₙ₊₁ = dₙ/2。 -/
theorem stateProb_succ_tf (n : ℕ) :
    stateProb (n + 1) (true, false) = stateProb n (false, false) / 2 := by
  simp only [stateProb_eq, count_tf]
  rw [pow_succ]
  ring

/-- cₙ₊₁ = aₙ/2。 -/
theorem stateProb_succ_ft (n : ℕ) :
    stateProb (n + 1) (false, true) = stateProb n (true, true) / 2 := by
  simp only [stateProb_eq, count_ft]
  rw [pow_succ]
  ring

/-- dₙ₊₁ = (bₙ + cₙ + dₙ)/2。 -/
theorem stateProb_succ_ff (n : ℕ) : stateProb (n + 1) (false, false) =
    (stateProb n (true, false) + stateProb n (false, true) + stateProb n (false, false)) / 2 := by
  simp only [stateProb_eq, count_ff]
  push_cast
  rw [pow_succ]
  ring

/-- 差の漸化式：aₙ₊₁ - dₙ₊₁ = (aₙ - dₙ)/2。 -/
theorem stateProb_sub_succ (n : ℕ) :
    stateProb (n + 1) (true, true) - stateProb (n + 1) (false, false) =
      (stateProb n (true, true) - stateProb n (false, false)) / 2 := by
  rw [stateProb_succ_tt, stateProb_succ_ff]
  ring

/-- aₙ - dₙ = (1/2)ⁿ。 -/
theorem stateProb_sub (n : ℕ) :
    stateProb n (true, true) - stateProb n (false, false) = (1 / 2) ^ n := by
  have := NyushiMath.eq_mul_pow_of_succ
    (a := fun n ↦ stateProb n (true, true) - stateProb n (false, false)) (r := 1 / 2)
    (fun n ↦ by rw [stateProb_sub_succ]; ring) n
  simpa [stateProb_zero] using this

/-- 和の漸化式：aₙ₊₁ + dₙ₊₁ = 1 - (aₙ + dₙ)/2（bₙ + cₙ = 1 - (aₙ + dₙ) を代入）。 -/
theorem stateProb_add_succ (n : ℕ) :
    stateProb (n + 1) (true, true) + stateProb (n + 1) (false, false) =
      1 - (stateProb n (true, true) + stateProb n (false, false)) / 2 := by
  rw [stateProb_succ_tt, stateProb_succ_ff]
  linear_combination stateProb_sum n

/-- aₙ + dₙ = 2/3 + (1/3)(-1/2)ⁿ。 -/
theorem stateProb_add (n : ℕ) :
    stateProb n (true, true) + stateProb n (false, false) = 2 / 3 + 1 / 3 * (-1 / 2) ^ n := by
  have := NyushiMath.eq_of_succ_eq_mul_add
    (a := fun n ↦ stateProb n (true, true) + stateProb n (false, false)) (p := -1 / 2) (q := 1)
    (by norm_num) (fun n ↦ by rw [stateProb_add_succ]; ring) n
  simp only [stateProb_zero] at this
  norm_num at this ⊢
  linear_combination this

/-- aₙ = 1/3 + (1/2)ⁿ⁺¹ - (1/3)(-1/2)ⁿ⁺¹（差と和を足して2で割る）。 -/
theorem stateProb_tt (n : ℕ) :
    stateProb n (true, true) = 1 / 3 + (1 / 2) ^ (n + 1) - 1 / 3 * (-1 / 2) ^ (n + 1) := by
  linear_combination (stateProb_sub n + stateProb_add n) / 2

/-- aₙ₊₁ + cₙ₊₁ = 1/2 + (aₙ - dₙ)/2（bₙ + cₙ = 1 - aₙ - dₙ を代入）。 -/
theorem stateProb_second_white_succ (n : ℕ) :
    stateProb (n + 1) (true, true) + stateProb (n + 1) (false, true) =
      1 / 2 + (stateProb n (true, true) - stateProb n (false, false)) / 2 := by
  rw [stateProb_succ_tt, stateProb_succ_ft]
  linear_combination stateProb_sum n / 2

/-- 右から2番目の玉が白玉であるのは，右端2つが (白, 白) か (黒, 白) のとき。
その確率は aₙ + cₙ。 -/
theorem prob_second_white (n : ℕ) : prob n (fun l ↦ l[1]? = some true) =
    stateProb n (true, true) + stateProb n (false, true) := by
  have : (univ.filter fun s : Fin n → Bool ↦ (balls (List.ofFn s))[1]? = some true) =
      univ.filter fun s ↦ (top2 (balls (List.ofFn s))).2 = true := by
    refine filter_congr fun s _ ↦ ?_
    obtain ⟨x, y, l, h⟩ := balls_shape (List.ofFn s)
    rw [h]
    simp [top2]
  rw [prob, this, card_filter_top2 n (fun v ↦ v.2 = true), stateProb_eq, stateProb_eq, ← add_div]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  push_cast
  ring

/-- 右から1番目と2番目の玉がともに白玉である確率は aₙ。 -/
theorem prob_top_two_white (n : ℕ) :
    prob n (fun l ↦ l.take 2 = [true, true]) = stateProb n (true, true) := by
  have : (univ.filter fun s : Fin n → Bool ↦ (balls (List.ofFn s)).take 2 = [true, true]) =
      univ.filter fun s ↦ top2 (balls (List.ofFn s)) = (true, true) := by
    refine filter_congr fun s _ ↦ ?_
    obtain ⟨x, y, l, h⟩ := balls_shape (List.ofFn s)
    rw [h]
    simp [top2]
  rw [prob, this, stateProb_eq, ← count]

/-- (1) n = 3 のとき，右から2番目の玉が白玉である確率は 5/8。 -/
theorem part1 : prob 3 (fun l ↦ l[1]? = some true) = 5 / 8 := by
  rw [prob, show (univ.filter fun s : Fin 3 → Bool ↦ (balls (List.ofFn s))[1]? = some true).card
    = 5 by decide]
  norm_num

/-- (2) 右から2番目の玉が白玉である確率は 1/2 + 1/2ⁿ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob n (fun l ↦ l[1]? = some true) = 1 / 2 + 1 / 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, prob_second_white, stateProb_second_white_succ, stateProb_sub, one_div_pow,
    pow_succ]
  ring

/-- (3) 右から1番目と2番目の玉がともに白玉である確率は 1/3 + 1/2ⁿ⁺¹ + (-1)ⁿ/(6·2ⁿ)。 -/
theorem part3 (n : ℕ) (_hn : 0 < n) :
    prob n (fun l ↦ l.take 2 = [true, true]) =
      1 / 3 + 1 / 2 ^ (n + 1) + (-1) ^ n / (6 * 2 ^ n) := by
  rw [prob_top_two_white, stateProb_tt, div_pow, div_pow, one_pow, pow_succ, pow_succ]
  field_simp
  ring

namespace Alt.Induction

/-- aₙ = 2ⁿ/3 + 1/2 + (-1)ⁿ/6，dₙ = 2ⁿ/3 - 1/2 + (-1)ⁿ/6，bₙ + cₙ = 2ⁿ/3 - (-1)ⁿ/3。 -/
theorem count_formula (n : ℕ) :
    (count n (true, true) : ℚ) = 2 ^ n / 3 + 1 / 2 + (-1) ^ n / 6 ∧
      (count n (false, false) : ℚ) = 2 ^ n / 3 - 1 / 2 + (-1) ^ n / 6 ∧
      (count n (true, false) + count n (false, true) : ℚ) = 2 ^ n / 3 - (-1) ^ n / 3 := by
  induction n with
  | zero => simp [count_zero]; norm_num
  | succ n ih =>
    obtain ⟨ha, hd, hbc⟩ := ih
    rw [count_tt, count_ff, count_tf, count_ft]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · linear_combination ha + hbc
    · linear_combination hd + hbc
    · rw [pow_succ, pow_succ]
      linear_combination hd + ha

/-- (2) 別解（一般項の推測と帰納法）：右から2番目の玉が白玉である確率は 1/2 + 1/2ⁿ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob n (fun l ↦ l[1]? = some true) = 1 / 2 + 1 / 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, prob]
  have : (univ.filter fun s : Fin (m + 1) → Bool ↦ (balls (List.ofFn s))[1]? = some true) =
      univ.filter fun s ↦ (top2 (balls (List.ofFn s))).2 = true := by
    refine filter_congr fun s _ ↦ ?_
    obtain ⟨x, y, l, h⟩ := balls_shape (List.ofFn s)
    rw [h]
    simp [top2]
  rw [this, card_filter_top2 (m + 1) (fun v ↦ v.2 = true)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [count_ft]
  push_cast
  rw [(count_formula (m + 1)).1, (count_formula m).1]
  field_simp
  ring

/-- (3) 別解（一般項の推測と帰納法）：右から1番目と2番目の玉がともに白玉である確率は 1/3 + 1/2ⁿ⁺¹ + (-1)ⁿ/(6·2ⁿ)。 -/
theorem part3 (n : ℕ) (_hn : 0 < n) :
    prob n (fun l ↦ l.take 2 = [true, true]) =
      1 / 3 + 1 / 2 ^ (n + 1) + (-1) ^ n / (6 * 2 ^ n) := by
  rw [prob]
  have : (univ.filter fun s : Fin n → Bool ↦ (balls (List.ofFn s)).take 2 = [true, true]) =
      univ.filter fun s ↦ top2 (balls (List.ofFn s)) = (true, true) := by
    refine filter_congr fun s _ ↦ ?_
    obtain ⟨x, y, l, h⟩ := balls_shape (List.ofFn s)
    rw [h]
    simp [top2]
  rw [this, ← count, (count_formula n).1]
  field_simp
  ring

end Alt.Induction

namespace Alt.StateSum

/-- 右端の玉が白である確率：n ≥ 1 のとき aₙ + bₙ = 1/2（aₙ₊₁ + bₙ₊₁ = (aₙ + bₙ + cₙ + dₙ)/2）。 -/
theorem stateProb_first_white (n : ℕ) :
    stateProb (n + 1) (true, true) + stateProb (n + 1) (true, false) = 1 / 2 := by
  rw [stateProb_succ_tt, stateProb_succ_tf]
  linear_combination stateProb_sum n / 2

/-- xₙ = aₙ + cₙ とおくと，n ≥ 1 のとき xₙ₊₁ = xₙ/2 + 1/4（cₙ₊₁ = aₙ/2 と aₙ + bₙ = 1/2 から）。 -/
theorem second_white_succ (n : ℕ) :
    stateProb (n + 2) (true, true) + stateProb (n + 2) (false, true) =
      (stateProb (n + 1) (true, true) + stateProb (n + 1) (false, true)) / 2 + 1 / 4 := by
  rw [stateProb_succ_tt (n + 1), stateProb_succ_ft (n + 1)]
  linear_combination stateProb_first_white n / 2

/-- x₁ = 1。 -/
theorem second_white_one : stateProb 1 (true, true) + stateProb 1 (false, true) = 1 := by
  rw [stateProb_succ_tt, stateProb_succ_ft]
  simp [stateProb_zero]
  norm_num

/-- n ≥ 1 のとき xₙ = 1/2 + (1/2)ⁿ。 -/
theorem second_white (n : ℕ) :
    stateProb (n + 1) (true, true) + stateProb (n + 1) (false, true) =
      1 / 2 + (1 / 2) ^ (n + 1) := by
  have := NyushiMath.eq_of_succ_eq_mul_add
    (a := fun n ↦ stateProb (n + 1) (true, true) + stateProb (n + 1) (false, true))
    (p := 1 / 2) (q := 1 / 4) (by norm_num) (fun n ↦ by rw [second_white_succ]; ring) n
  norm_num [second_white_one] at this
  rw [this, pow_succ]; ring

/-- (2) 別解（右端が白である確率から漸化式を立てる）：右から2番目の玉が白玉である確率は
1/2 + 1/2ⁿ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob n (fun l ↦ l[1]? = some true) = 1 / 2 + 1 / 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, prob_second_white, second_white, one_div_pow]

end Alt.StateSum

namespace Alt.Recurrence

/-- 実現する玉の並びで同値な性質は，同じ確率をもつ。 -/
theorem prob_congr {n : ℕ} {P Q : List Bool → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ s : Fin n → Bool, P (balls (List.ofFn s)) ↔ Q (balls (List.ofFn s))) :
    prob n P = prob n Q := by
  rw [prob, prob, filter_congr fun s _ ↦ h s]

/-- 必ず起こる事象の確率は 1。 -/
theorem prob_true (n : ℕ) : prob n (fun _ ↦ True) = 1 := by
  rw [prob, div_eq_one_iff_eq (by positivity)]
  simp

/-- 起こらない事象の確率は 0。 -/
theorem prob_false (n : ℕ) : prob n (fun _ ↦ False) = 0 := by
  simp [prob]

/-- 和事象と積事象：P(A ∪ B) + P(A ∩ B) = P(A) + P(B)。 -/
theorem prob_or_add_prob_and (n : ℕ) (P Q : List Bool → Prop) [DecidablePred P]
    [DecidablePred Q] :
    prob n (fun l ↦ P l ∨ Q l) + prob n (fun l ↦ P l ∧ Q l) = prob n P + prob n Q := by
  simp only [prob, ← add_div]
  congr 1
  norm_cast
  rw [filter_or, filter_and, card_union_add_card_inter]

/-- n + 1 回目のコインの表裏で場合を分ける：右端2つについての事象 Q の確率は，n 回目の時点の
右端2つ v から，白をおいて Q となる確率と黒をおいて Q となる確率の平均。 -/
theorem prob_succ_top2 (n : ℕ) (Q : Bool × Bool → Prop) [DecidablePred Q] :
    prob (n + 1) (fun l ↦ Q (top2 l)) =
      (prob n (fun l ↦ Q (next (top2 l) true)) + prob n (fun l ↦ Q (next (top2 l) false))) / 2 := by
  simp only [prob]
  rw [card_succ (P := fun l ↦ Q (top2 l))]
  simp only [top2_step]
  push_cast
  rw [pow_succ]
  ring

/-- 右端の玉は最後のコインの色なので，n ≥ 1 のとき右端の玉が白である確率は 1/2。 -/
theorem prob_first_white (n : ℕ) : prob (n + 1) (fun l ↦ (top2 l).1 = true) = 1 / 2 := by
  rw [prob_succ_top2 n (fun v ↦ v.1 = true),
    prob_congr (P := fun l ↦ (next (top2 l) true).1 = true) (Q := fun _ ↦ True)
      (fun _ ↦ by simp [next]),
    prob_congr (P := fun l ↦ (next (top2 l) false).1 = true) (Q := fun _ ↦ False)
      (fun _ ↦ by simp [next]),
    prob_true, prob_false]
  norm_num

/-- 右から2番目が白になるのは，白をおいて右端か2番目が白のとき，黒をおいて右端と2番目がともに
白のとき。よって pₙ₊₁ = (P(右端が白) + pₙ)/2。 -/
theorem prob_second_white_succ (n : ℕ) :
    prob (n + 1) (fun l ↦ (top2 l).2 = true) =
      (prob n (fun l ↦ (top2 l).1 = true) + prob n (fun l ↦ (top2 l).2 = true)) / 2 := by
  rw [prob_succ_top2 n (fun v ↦ v.2 = true),
    prob_congr (P := fun l ↦ (next (top2 l) true).2 = true)
      (Q := fun l ↦ (top2 l).1 = true ∨ (top2 l).2 = true) (fun s ↦ by
      generalize top2 (balls (List.ofFn s)) = v; revert v; decide),
    prob_congr (P := fun l ↦ (next (top2 l) false).2 = true)
      (Q := fun l ↦ (top2 l).1 = true ∧ (top2 l).2 = true) (fun s ↦ by
      generalize top2 (balls (List.ofFn s)) = v; revert v; decide),
    prob_or_add_prob_and]

/-- 右から2番目の玉が白玉である確率の漸化式：n ≥ 1 のとき pₙ₊₁ = 1/4 + pₙ/2。 -/
theorem second_white_succ (n : ℕ) :
    prob (n + 2) (fun l ↦ (top2 l).2 = true) =
      1 / 4 + prob (n + 1) (fun l ↦ (top2 l).2 = true) / 2 := by
  rw [prob_second_white_succ, prob_first_white]
  ring

/-- p₁ = 1。 -/
theorem second_white_one : prob 1 (fun l ↦ (top2 l).2 = true) = 1 := by
  rw [prob, show (univ.filter fun s : Fin 1 → Bool ↦ (top2 (balls (List.ofFn s))).2 = true).card
    = 2 by decide]
  norm_num

/-- n ≥ 1 のとき pₙ = 1/2 + (1/2)ⁿ（pₙ - 1/2 は公比 1/2 の等比数列）。 -/
theorem second_white (n : ℕ) :
    prob (n + 1) (fun l ↦ (top2 l).2 = true) = 1 / 2 + (1 / 2) ^ (n + 1) := by
  have := NyushiMath.eq_of_succ_eq_mul_add (a := fun n ↦ prob (n + 1) (fun l ↦ (top2 l).2 = true))
    (p := 1 / 2) (q := 1 / 4) (by norm_num) (fun n ↦ by rw [second_white_succ]; ring) n
  norm_num [second_white_one] at this
  rw [this, pow_succ]; ring

/-- (2) 別解（右から2番目の確率の漸化式）：右から2番目の玉が白玉である確率は 1/2 + 1/2ⁿ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob n (fun l ↦ l[1]? = some true) = 1 / 2 + 1 / 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, prob_congr (Q := fun l ↦ (top2 l).2 = true) (fun s ↦ by
      obtain ⟨x, y, l, h⟩ := balls_shape (List.ofFn s)
      rw [h]
      simp [top2]),
    second_white, one_div_pow]

/-- 右端2つが (白, 白) となるのは，続く2回で白，白とおくとき（それまでの並びによらない）か，
(白, 白) から黒，白とおくとき。よって qₙ₊₂ = 1/4 + qₙ/4。 -/
theorem top_two_white_add_two (n : ℕ) :
    prob (n + 2) (fun l ↦ top2 l = (true, true)) =
      1 / 4 + prob n (fun l ↦ top2 l = (true, true)) / 4 := by
  rw [prob_succ_top2 (n + 1) (· = (true, true)),
    prob_succ_top2 n (fun v ↦ next v true = (true, true)),
    prob_succ_top2 n (fun v ↦ next v false = (true, true)),
    prob_congr (P := fun l ↦ next (next (top2 l) true) true = (true, true))
      (Q := fun _ ↦ True) (fun s ↦ by
      generalize top2 (balls (List.ofFn s)) = v; revert v; decide),
    prob_congr (P := fun l ↦ next (next (top2 l) false) true = (true, true))
      (Q := fun l ↦ top2 l = (true, true)) (fun s ↦ by
      generalize top2 (balls (List.ofFn s)) = v; revert v; decide),
    prob_congr (P := fun l ↦ next (next (top2 l) true) false = (true, true))
      (Q := fun _ ↦ False) (fun s ↦ by
      generalize top2 (balls (List.ofFn s)) = v; revert v; decide),
    prob_congr (P := fun l ↦ next (next (top2 l) false) false = (true, true))
      (Q := fun _ ↦ False) (fun s ↦ by
      generalize top2 (balls (List.ofFn s)) = v; revert v; decide),
    prob_true, prob_false]
  ring

/-- q₀ = 1。 -/
theorem top_two_white_zero : prob 0 (fun l ↦ top2 l = (true, true)) = 1 := by
  rw [prob, show (univ.filter fun s : Fin 0 → Bool ↦ top2 (balls (List.ofFn s)) = (true, true)).card
    = 1 by decide]
  norm_num

/-- q₁ = 1/2。 -/
theorem top_two_white_one : prob 1 (fun l ↦ top2 l = (true, true)) = 1 / 2 := by
  rw [prob, show (univ.filter fun s : Fin 1 → Bool ↦ top2 (balls (List.ofFn s)) = (true, true)).card
    = 1 by decide]
  norm_num

/-- qₙ = 1/3 + 1/2ⁿ⁺¹ + (-1)ⁿ/(6·2ⁿ)（qₙ - 1/3 は2つおきに公比 1/4 の等比数列）。 -/
theorem top_two_white (n : ℕ) :
    prob n (fun l ↦ top2 l = (true, true)) = 1 / 3 + 1 / 2 ^ (n + 1) + (-1) ^ n / (6 * 2 ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [top_two_white_zero]; norm_num
  | one => rw [top_two_white_one]; norm_num
  | more n ih _ =>
    rw [top_two_white_add_two, ih]
    field_simp
    ring

/-- (3) 別解（2つおきの漸化式）：右から1番目と2番目の玉がともに白玉である確率は
1/3 + 1/2ⁿ⁺¹ + (-1)ⁿ/(6·2ⁿ)。 -/
theorem part3 (n : ℕ) (_hn : 0 < n) :
    prob n (fun l ↦ l.take 2 = [true, true]) =
      1 / 3 + 1 / 2 ^ (n + 1) + (-1) ^ n / (6 * 2 ^ n) := by
  rw [prob_congr (Q := fun l ↦ top2 l = (true, true)) (fun s ↦ by
      obtain ⟨x, y, l, h⟩ := balls_shape (List.ofFn s)
      rw [h]
      simp [top2]),
    top_two_white]

end Alt.Recurrence


end NyushiMath.Tokyo.Y2025.Humanities.Problem03
