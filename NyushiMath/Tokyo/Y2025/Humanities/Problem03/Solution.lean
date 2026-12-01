module

public import Mathlib

/-!
# 東京大学 2025年度入試 文科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Humanities/Problem03/README.md)

白玉を `true`，黒玉を `false` で表す。コインの表を `true`（白玉をおく），裏を `false` とする。
玉の並びは **右から順に** 並べたリストで持つ（先頭が一番右の玉）。

解答は右端2つの玉の色の組 (右から1番目, 右から2番目) の推移を追う（模範解答の別解）。
右端2つが (白, 白)，(白, 黒)，(黒, 白)，(黒, 黒) となるコインの出方の数をそれぞれ
aₙ, bₙ, cₙ, dₙ とおくと，
aₙ₊₁ = aₙ + bₙ + cₙ, bₙ₊₁ = dₙ, cₙ₊₁ = aₙ, dₙ₊₁ = dₙ + bₙ + cₙ が成り立つ。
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
  simp only [card_filter]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ ↦ Bool) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.snocEquiv_apply, balls_snoc]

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

/-- (1) n = 3 のとき，右から2番目の玉が白玉である確率は 5/8。 -/
theorem part1 : prob 3 (fun l ↦ l[1]? = some true) = 5 / 8 := by
  rw [prob, show (univ.filter fun s : Fin 3 → Bool ↦ (balls (List.ofFn s))[1]? = some true).card
    = 5 by decide]
  norm_num

/-- (2) 右から2番目の玉が白玉である確率は 1/2 + 1/2ⁿ。 -/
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

/-- (3) 右から1番目と2番目の玉がともに白玉である確率は 1/3 + 1/2ⁿ⁺¹ + (-1)ⁿ/(6·2ⁿ)。 -/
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

end NyushiMath.Tokyo.Y2025.Humanities.Problem03
