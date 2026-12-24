module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 慶應義塾大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem02/README.md)

同じ色の玉も区別し，6 個の玉を `Ball = Fin 4 ⊕ Fin 2`（赤玉 4 個，白玉 2 個），袋の中の玉の全体を
`B : Finset Ball` で表す。操作 T で同時に取り出した 2 個の玉の組を `s : Finset Ball`，その列を
`l : List (Finset Ball)`（先頭が 1 回目）で表し，列の確率は各回の取り出し方の確率（袋の中の玉から
2 個を選ぶ組はどれも同様に確からしい）の積とする。操作 T を n 回施すときの確率・期待値は，n 回の列
`ω : Fin n → Finset Ball` についての和で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem02

open Finset

/-! ### 操作 T -/

/-- 用意されている 6 個の玉：赤玉 4 個（`.inl`），白玉 2 個（`.inr`）。同じ色の玉も区別する。 -/
abbrev Ball := Fin 4 ⊕ Fin 2

/-- 袋の中に入っている赤玉の個数。 -/
def reds (B : Finset Ball) : ℕ := #{x ∈ B | x.isLeft}

/-- 袋 B から玉を 2 個同時に取り出すとき，それが組 s である確率：s が袋の中の玉 2 個の組であれば
1/（袋の中の玉 2 個の組の総数），そうでなければ 0。 -/
def drawProb (B s : Finset Ball) : ℚ :=
  if s ∈ B.powersetCard 2 then 1 / #(B.powersetCard 2) else 0

/-- 袋 B から組 s を取り出したときの操作 T の後の袋：s が 2 個とも赤玉である場合には袋に戻さない
ので B から s を除いたもの，それ以外の場合には 2 個とも袋に戻すので B のまま。 -/
def after (B s : Finset Ball) : Finset Ball := if ∀ x ∈ s, x.isLeft then B \ s else B

/-- 袋 B から始めて操作 T をくり返し，玉の組を列 l の順に取り出す確率：各回の取り出す確率の積。 -/
def pathProb : Finset Ball → List (Finset Ball) → ℚ
  | _, [] => 1
  | B, s :: l => drawProb B s * pathProb (after B s) l

/-- 赤玉 4 個と白玉 2 個が袋に入った状態（6 個の玉すべて）から始めて，操作 T で玉の組を列 l の順に
取り出し終えたときの袋。 -/
def bag (l : List (Finset Ball)) : Finset Ball := l.foldl after univ

/-- 赤玉 4 個と白玉 2 個が袋に入った状態から始めて操作 T を n 回施すとき，取り出した玉の組の列に
ついての条件 A が成り立つ確率：A を満たす列の確率の和。 -/
def prob (n : ℕ) (A : List (Finset Ball) → Prop) [DecidablePred A] : ℚ :=
  ∑ ω : Fin n → Finset Ball with A (List.ofFn ω), pathProb univ (List.ofFn ω)

/-- 赤玉 4 個と白玉 2 個が袋に入った状態から始めて操作 T を n 回施すとき，取り出した玉の組の列で
定まる値 f の期待値：（値）×（その列の確率）の和。 -/
def expectation (n : ℕ) (f : List (Finset Ball) → ℚ) : ℚ :=
  ∑ ω : Fin n → Finset Ball, f (List.ofFn ω) * pathProb univ (List.ofFn ω)

/-- 値 f の分散：f の期待値を m とするときの (f - m)² の期待値。 -/
def variance (n : ℕ) (f : List (Finset Ball) → ℚ) : ℚ :=
  expectation n fun l ↦ (f l - expectation n f) ^ 2

/-- a_n：玉の組を列 l（長さ n）の順に取り出し終えたときに，袋に入っている赤玉の個数。 -/
def a (l : List (Finset Ball)) : ℕ := reds (bag l)

/-- p_n：a_n = 4 である確率。 -/
def p (n : ℕ) : ℚ := prob n fun l ↦ a l = 4

/-- q_n：a_n = 2 である確率。 -/
def q (n : ℕ) : ℚ := prob n fun l ↦ a l = 2

/-- 玉の組を列 l の順に取り出すとき，操作 T を n 回施し終えたときに初めて袋の中の赤玉が 0 個に
なる：最初の n 回を終えたときに 0 個で，それより前には 0 個でない。 -/
abbrev FirstZero (l : List (Finset Ball)) (n : ℕ) : Prop :=
  a (l.take n) = 0 ∧ ∀ k < n, a (l.take k) ≠ 0

/-! ### 確率変数とゲーム -/

/-- X_n：a_n = 4 のとき 6，a_n = 2 のとき 3.5，a_n = 0 のとき 0（a_n の値は 4，2，0 のどれか）。 -/
def X (l : List (Finset Ball)) : ℚ := if a l = 4 then 6 else if a l = 2 then 3.5 else 0

/-- (3) のゲームで，玉の組を列 l（長さ N）の順に取り出したときの得点：N 回施し終えたときに赤玉が
1 個以上入っている場合は 0 点。そうでない場合は，n 回（1 ≤ n ≤ N）施し終えたときに初めて赤玉が
0 個になったとして 2^(N - n) 点（そのような n はただ 1 つなので，n についての和で書く）。 -/
def score (l : List (Finset Ball)) : ℚ :=
  if 1 ≤ a l then 0
  else ∑ n ∈ Icc 1 l.length with FirstZero l n, 2 ^ (l.length - n)

/-! ### 1 回の操作による推移 -/

/-- n + 1 回の列についての和は，はじめの n 回の列 l と最後に取り出す組 s についての和。 -/
theorem sum_ofFn_succ (n : ℕ) (g : List (Finset Ball) → ℚ) :
    ∑ ω : Fin (n + 1) → Finset Ball, g (List.ofFn ω) =
      ∑ ω : Fin n → Finset Ball, ∑ s, g (List.ofFn ω ++ [s]) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Finset Ball).sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [Fin.snocEquiv_apply, List.ofFn_succ']
  simp [List.concat_eq_append]

/-- 列 l の後に組 s を取り出したときの袋。 -/
theorem bag_append (l : List (Finset Ball)) (s : Finset Ball) :
    bag (l ++ [s]) = after (bag l) s := by
  simp [bag]

/-- 玉の組を列 l，組 s の順に取り出す確率は，l の順に取り出す確率と，そのときの袋から s を取り出す
確率の積。 -/
theorem pathProb_append (B : Finset Ball) (l : List (Finset Ball)) (s : Finset Ball) :
    pathProb B (l ++ [s]) = pathProb B l * drawProb (l.foldl after B) s := by
  induction l generalizing B with
  | nil => simp [pathProb]
  | cons t l ih => simp [pathProb, ih, mul_assoc]

/-- n + 1 回の期待値：n 回の列 l ごとに，(n + 1) 回目の組 s について平均する。 -/
theorem expectation_succ (n : ℕ) (f : List (Finset Ball) → ℚ) :
    expectation (n + 1) f =
      expectation n fun l ↦ ∑ s, f (l ++ [s]) * drawProb (bag l) s := by
  rw [expectation, sum_ofFn_succ n fun l ↦ f l * pathProb univ l, expectation]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [pathProb_append, bag]
  ring

/-- 条件 A が成り立つ確率は，「A が成り立てば 1，そうでなければ 0」という値の期待値。 -/
theorem prob_eq_expectation (n : ℕ) (A : List (Finset Ball) → Prop) [DecidablePred A] :
    prob n A = expectation n fun l ↦ if A l then 1 else 0 := by
  simp [prob, expectation, sum_filter]

/-- 白玉は袋に戻すので，2 個とも袋の中にある。 -/
theorem inr_mem_bag (l : List (Finset Ball)) (w : Fin 2) : .inr w ∈ bag l := by
  induction l using List.reverseRecOn with
  | nil => simp [bag]
  | append_singleton l s ih =>
    rw [bag_append, after]
    split_ifs with h
    · exact mem_sdiff.2 ⟨ih, fun hw ↦ by simpa using h _ hw⟩
    · exact ih

/-- 袋の中の玉の個数は，赤玉の個数と白玉 2 個の和。 -/
theorem card_bag (l : List (Finset Ball)) : #(bag l) = a l + 2 := by
  have h : #{x ∈ bag l | ¬x.isLeft} = 2 := by
    have : ({x ∈ bag l | ¬x.isLeft} : Finset Ball) = univ.map .inr := by
      ext x
      cases x <;> simp [inr_mem_bag]
    rw [this, card_map, card_univ, Fintype.card_fin]
  rw [← card_filter_add_card_filter_not (s := bag l) fun x ↦ x.isLeft, h, a, reds]

/-- 赤玉が r 個のときの，袋の中の玉 2 個の組の総数 ᵣ₊₂C₂ は正（0 でない）。 -/
theorem choose_pos (r : ℕ) : (0 : ℚ) < (r + 2).choose 2 :=
  Nat.cast_pos.2 (Nat.choose_pos (by omega))

/-- 次に取り出す組の確率の総和は 1。 -/
theorem sum_drawProb (l : List (Finset Ball)) : ∑ s, drawProb (bag l) s = 1 := by
  simp only [drawProb, card_powersetCard, card_bag]
  rw [sum_ite_mem, univ_inter, sum_const, card_powersetCard, card_bag, nsmul_eq_mul,
    mul_one_div_cancel (choose_pos _).ne']

/-- 2 個とも赤玉を取り出す確率は，赤玉が r 個のとき ᵣC₂/ᵣ₊₂C₂。 -/
theorem sum_drawProb_red (l : List (Finset Ball)) :
    ∑ s, (if ∀ x ∈ s, x.isLeft then drawProb (bag l) s else 0) =
      (a l).choose 2 / (a l + 2).choose 2 := by
  have h : ({s ∈ (bag l).powersetCard 2 | ∀ x ∈ s, x.isLeft} : Finset (Finset Ball)) =
      ({x ∈ bag l | x.isLeft} : Finset Ball).powersetCard 2 := by
    ext s
    simp only [mem_filter, mem_powersetCard, subset_iff]
    grind
  have h' (s : Finset Ball) : (if ∀ x ∈ s, x.isLeft then drawProb (bag l) s else 0) =
      if s ∈ ({x ∈ bag l | x.isLeft} : Finset Ball).powersetCard 2 then
        1 / ((a l + 2).choose 2 : ℚ) else 0 := by
    rw [← h, drawProb, card_powersetCard, card_bag, ← ite_and]
    simp only [mem_filter, and_comm]
  simp only [h']
  rw [sum_ite_mem, univ_inter, sum_const, card_powersetCard, nsmul_eq_mul, mul_one_div, a, reds]

/-- 袋の中から 2 個とも赤玉である組を取り出すと，袋の中の赤玉は 2 個減る。 -/
theorem a_append_red {l : List (Finset Ball)} {s : Finset Ball}
    (hs : s ∈ (bag l).powersetCard 2) (hr : ∀ x ∈ s, x.isLeft) : a (l ++ [s]) + 2 = a l := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hs
  have h : ({x ∈ bag l \ s | x.isLeft} : Finset Ball) = {x ∈ bag l | x.isLeft} \ s := by
    ext x
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [a, a, bag_append, after, ite_eq_left hr, reds, reds, h]
  have := card_sdiff_add_card_eq_card (s := s) (t := {x ∈ bag l | x.isLeft})
    fun x hx ↦ mem_filter.2 ⟨hsub hx, hr x hx⟩
  rwa [hcard] at this

/-- 2 個とも赤玉である場合以外は，袋の中の赤玉の個数は変わらない。 -/
theorem a_append_other {l : List (Finset Ball)} {s : Finset Ball}
    (hr : ¬∀ x ∈ s, x.isLeft) : a (l ++ [s]) = a l := by
  rw [a, a, bag_append, after, ite_eq_right hr]

/-- 次の操作の後に赤玉が k 個になる確率：赤玉が k 個なら 2 個とも赤玉ではない確率，k + 2 個なら
2 個とも赤玉である確率で，それ以外は 0。 -/
theorem sum_drawProb_a (l : List (Finset Ball)) (k : ℕ) :
    ∑ s, (if a (l ++ [s]) = k then 1 else 0) * drawProb (bag l) s =
      (if a l = k then 1 else 0) * (1 - k.choose 2 / (k + 2).choose 2 : ℚ) +
        (if a l = k + 2 then 1 else 0) * ((k + 2).choose 2 / (k + 2 + 2).choose 2 : ℚ) := by
  have h (s : Finset Ball) : (if a (l ++ [s]) = k then 1 else 0) * drawProb (bag l) s =
      (if a l = k then 1 else 0) *
          (drawProb (bag l) s - if ∀ x ∈ s, x.isLeft then drawProb (bag l) s else 0) +
        (if a l = k + 2 then 1 else 0) *
          (if ∀ x ∈ s, x.isLeft then drawProb (bag l) s else 0) := by
    by_cases hs : s ∈ (bag l).powersetCard 2
    · by_cases hr : ∀ x ∈ s, x.isLeft
      · simp only [← a_append_red hs hr, ite_eq_left hr, sub_self, mul_zero, zero_add,
          Nat.add_right_cancel_iff]
      · simp only [a_append_other hr, ite_eq_right hr, sub_zero, mul_zero, add_zero]
    · simp [drawProb, hs]
  simp only [h, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_drawProb, sum_drawProb_red]
  congr 1 <;> split_ifs with hk <;> simp [hk]

/-- 赤玉は増えない。 -/
theorem a_append_le (l : List (Finset Ball)) (s : Finset Ball) : a (l ++ [s]) ≤ a l := by
  rw [a, a, bag_append, after]
  refine card_le_card (filter_subset_filter _ ?_)
  split_ifs
  · exact sdiff_subset
  · exact subset_rfl

/-- 赤玉の個数は，途中の個数以下。 -/
theorem a_le_a_take (l : List (Finset Ball)) (k : ℕ) : a l ≤ a (l.take k) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l s ih =>
    rcases le_or_gt k l.length with hk | hk
    · rw [List.take_append_of_le_length hk]
      exact (a_append_le l s).trans ih
    · rw [List.take_of_length_le (by simp; omega)]

/-- はじめ（0 回後）の袋の中の赤玉は 4 個。 -/
theorem a_nil : a [] = 4 := by decide

/-- 袋の中の赤玉は 4 個以下。 -/
theorem a_le_four (l : List (Finset Ball)) : a l ≤ 4 := by
  simpa [a_nil] using a_le_a_take l 0

/-! ### 期待値の計算 -/

/-- 期待値の和。 -/
theorem expectation_add (n : ℕ) (f g : List (Finset Ball) → ℚ) :
    (expectation n fun l ↦ f l + g l) = expectation n f + expectation n g := by
  simp [expectation, add_mul, sum_add_distrib]

/-- 期待値の定数倍。 -/
theorem expectation_mul_const (n : ℕ) (f : List (Finset Ball) → ℚ) (r : ℚ) :
    (expectation n fun l ↦ f l * r) = expectation n f * r := by
  simp only [expectation, sum_mul]
  exact sum_congr rfl fun ω _ ↦ by ring

/-- 長さ n の列での値が等しければ，期待値も等しい。 -/
theorem expectation_congr {n : ℕ} {f g : List (Finset Ball) → ℚ}
    (h : ∀ l, l.length = n → f l = g l) : expectation n f = expectation n g :=
  sum_congr rfl fun ω _ ↦ by rw [h _ (List.length_ofFn)]

/-- はじめの n 回だけで定まる値の期待値は，何回まで施すかによらない（各回の確率の総和が 1）。 -/
theorem expectation_take {n N : ℕ} (h : n ≤ N) (f : List (Finset Ball) → ℚ) :
    (expectation N fun l ↦ f (l.take n)) = expectation n f := by
  induction N, h using Nat.le_induction with
  | base => exact expectation_congr fun l hl ↦ by rw [List.take_of_length_le hl.le]
  | succ N hN ih =>
    rw [← ih, expectation_succ]
    refine expectation_congr fun l hl ↦ ?_
    simp only [List.take_append_of_le_length (hl ▸ hN), ← mul_sum, sum_drawProb, mul_one]

/-- 定数の期待値はその定数（確率の総和が 1）。 -/
theorem expectation_const (n : ℕ) (r : ℚ) : (expectation n fun _ ↦ r) = r :=
  (expectation_take n.zero_le fun _ ↦ r).trans (by simp [expectation, pathProb])

/-- 分散の公式：V = E(f²) - E(f)²。 -/
theorem variance_eq (n : ℕ) (f : List (Finset Ball) → ℚ) :
    variance n f = (expectation n fun l ↦ f l ^ 2) - expectation n f ^ 2 := by
  set m := expectation n f with hm
  have h : (fun l ↦ (f l - m) ^ 2) = fun l ↦ f l ^ 2 + (f l * (-2 * m) + m ^ 2) := by
    ext l
    ring
  rw [variance, ← hm, h, expectation_add, expectation_add n (fun l ↦ f l * (-2 * m)),
    expectation_mul_const, expectation_const, ← hm]
  ring

/-! ### (1) 漸化式と一般項 -/

/-- n + 1 回後に赤玉が k 個であるのは，n 回後に k 個で「2 個とも赤玉」以外を取り出すか，n 回後に
k + 2 個で赤玉を 2 個取り出すとき。 -/
theorem prob_a_succ (n k : ℕ) :
    prob (n + 1) (fun l ↦ a l = k) =
      prob n (fun l ↦ a l = k) * (1 - k.choose 2 / (k + 2).choose 2) +
        prob n (fun l ↦ a l = k + 2) * ((k + 2).choose 2 / (k + 2 + 2).choose 2) := by
  simp only [prob_eq_expectation, expectation_succ, sum_drawProb_a]
  rw [expectation_add, expectation_mul_const, expectation_mul_const]

/-- 0 回後の確率：p_0 = 1，q_0 = 0。 -/
theorem init_eq : p 0 = 1 ∧ q 0 = 0 := by
  simp [p, q, prob, a_nil, pathProb]

/-- p_{n+1} = 3p_n/5（赤玉 4 個のとき，2 個とも赤玉である確率は ₄C₂/₆C₂ = 2/5）。 -/
theorem p_succ (n : ℕ) : p (n + 1) = 3 / 5 * p n := by
  have h6 : prob n (fun l ↦ a l = 4 + 2) = 0 := by
    rw [prob, filter_false_of_mem fun ω _ h ↦ ?_, sum_empty]
    have := a_le_four (List.ofFn ω)
    omega
  rw [p, prob_a_succ, h6, p]
  norm_num [Nat.choose]
  ring

/-- q_{n+1} = 2p_n/5 + 5q_n/6（赤玉 2 個のとき，2 個とも赤玉である確率は ₂C₂/₄C₂ = 1/6）。 -/
theorem q_succ (n : ℕ) : q (n + 1) = 2 / 5 * p n + 5 / 6 * q n := by
  rw [q, prob_a_succ, p, q]
  norm_num [Nat.choose]
  ring

/-- p_n = (3/5)^n。 -/
theorem p_eq (n : ℕ) : p n = (3 / 5) ^ n := by
  rw [NyushiMath.eq_mul_pow_of_succ p_succ, init_eq.1, one_mul]

/-- q_n = (12/7)((5/6)^n - (3/5)^n)：数列 q_n + (12/7)(3/5)^n が公比 5/6 の等比数列になる。 -/
theorem q_eq (n : ℕ) : q n = 12 / 7 * ((5 / 6) ^ n - (3 / 5) ^ n) := by
  have h := NyushiMath.eq_mul_pow_of_succ (a := fun n ↦ q n + 12 / 7 * (3 / 5) ^ n) (r := 5 / 6)
    (fun n ↦ by rw [q_succ, p_eq]; ring) n
  simp only [init_eq.2, pow_zero] at h
  linear_combination h

/-- n + 1 回目に初めて赤玉が 0 個になるのは，n 回後には 0 個でなく，n + 1 回後に 0 個であるとき
（赤玉は増えないので，それより前にも 0 個でない）。 -/
theorem firstZero_append_iff {n : ℕ} {l : List (Finset Ball)} (hl : l.length = n)
    (s : Finset Ball) : FirstZero (l ++ [s]) (n + 1) ↔ a (l ++ [s]) = 0 ∧ a l ≠ 0 := by
  rw [FirstZero, List.take_of_length_le (by simp [hl])]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · simpa [← hl] using h n (by omega)
  · rw [List.take_append_of_le_length (by omega)]
    have := a_le_a_take l k
    omega

/-- n + 1 回目に初めて赤玉が 0 個になる確率は，n 回後に赤玉が 2 個で，次にその 2 個を取り出す確率
q_n × 1/6。 -/
theorem prob_firstZero_succ (n : ℕ) :
    prob (n + 1) (fun l ↦ FirstZero l (n + 1)) = 1 / 6 * q n := by
  rw [prob_eq_expectation, expectation_succ, q, prob_eq_expectation, mul_comm,
    ← expectation_mul_const]
  refine expectation_congr fun l hl ↦ ?_
  simp only [firstZero_append_iff hl]
  by_cases h : a l = 0
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, and_true, sum_drawProb_a]
    norm_num [Nat.choose]

/-- n ≥ 1 のとき，n 回目に初めて赤玉が 0 個になる確率は (2/7)((5/6)^(n - 1) - (3/5)^(n - 1))。 -/
theorem prob_firstZero {n : ℕ} (hn : 1 ≤ n) :
    prob n (fun l ↦ FirstZero l n) = 2 / 7 * ((5 / 6) ^ (n - 1) - (3 / 5) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [prob_firstZero_succ, q_eq, Nat.add_sub_cancel]
  ring

/-! ### (2) 期待値と分散 -/

/-- E(X_n) = 6p_n + 3.5q_n = 6(5/6)^n。 -/
theorem expectation_X (n : ℕ) : expectation n X = 6 * (5 / 6) ^ n := by
  have h : X = fun l ↦ (if a l = 4 then 1 else 0) * 6 + (if a l = 2 then 1 else 0) * 3.5 := by
    ext l
    rw [X]
    split_ifs <;> first | omega | norm_num
  rw [h, expectation_add, expectation_mul_const, expectation_mul_const, ← prob_eq_expectation,
    ← prob_eq_expectation, ← p, ← q, p_eq, q_eq]
  ring

/-- E(X_n²) = 36p_n + (49/4)q_n = 21(5/6)^n + 15(3/5)^n。 -/
theorem expectation_X_sq (n : ℕ) :
    (expectation n fun l ↦ X l ^ 2) = 21 * (5 / 6) ^ n + 15 * (3 / 5) ^ n := by
  have h : (fun l ↦ X l ^ 2) =
      fun l ↦ (if a l = 4 then 1 else 0) * 36 + (if a l = 2 then 1 else 0) * (49 / 4) := by
    ext l
    rw [X]
    split_ifs <;> first | omega | norm_num
  rw [h, expectation_add, expectation_mul_const, expectation_mul_const, ← prob_eq_expectation,
    ← prob_eq_expectation, ← p, ← q, p_eq, q_eq]
  ring

/-! ### (3) 得点の期待値 -/

/-- 最後に赤玉が残っている場合は，途中で 0 個になることもないので，得点はどの場合も，n 回目に初めて
0 個になるような n についての 2^(N - n) の和。 -/
theorem score_eq (l : List (Finset Ball)) :
    score l = ∑ n ∈ Icc 1 l.length, (if FirstZero l n then 1 else 0) * 2 ^ (l.length - n) := by
  have h : ∑ n ∈ Icc 1 l.length, (if FirstZero l n then 1 else 0) * (2 : ℚ) ^ (l.length - n) =
      ∑ n ∈ Icc 1 l.length with FirstZero l n, 2 ^ (l.length - n) := by
    simp [sum_filter]
  rw [h, score]
  split_ifs with ha
  · rw [filter_false_of_mem fun n _ hn ↦ ?_, sum_empty]
    have := a_le_a_take l n
    have := hn.1
    omega
  · rfl

/-- 操作 T を N 回施すとき，n 回目（n ≤ N）に初めて赤玉が 0 個になる確率は，n 回施すときの確率と
等しい。 -/
theorem expectation_firstZero {n N : ℕ} (h : n ≤ N) :
    (expectation N fun l ↦ if FirstZero l n then 1 else 0) = prob n fun l ↦ FirstZero l n := by
  rw [prob_eq_expectation, ← expectation_take h]
  refine expectation_congr fun l _ ↦ ?_
  have hiff : FirstZero (l.take n) n ↔ FirstZero l n := by
    rw [FirstZero, FirstZero, List.take_take, min_self]
    refine and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_
    rw [List.take_take, min_eq_left hk.le]
  simp only [hiff]

/-- 得点の期待値は Σ_{n=1}^{N} 2^(N - n) × (2/7)((5/6)^(n - 1) - (3/5)^(n - 1))。 -/
theorem expectation_score (N : ℕ) :
    expectation N score =
      ∑ n ∈ Icc 1 N, 2 / 7 * ((5 / 6) ^ (n - 1) - (3 / 5) ^ (n - 1)) * 2 ^ (N - n) := by
  have h : expectation N score = ∑ n ∈ Icc 1 N,
      expectation N fun l ↦ (if FirstZero l n then 1 else 0) * 2 ^ (N - n) := by
    simp only [expectation]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [← sum_mul, score_eq, List.length_ofFn]
  rw [h]
  refine sum_congr rfl fun n hn ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_Icc.1 hn
  rw [expectation_mul_const, expectation_firstZero h₂, prob_firstZero h₁]

/-- 等比数列の和：r ≠ 2 のとき Σ_{n=1}^{N} r^(n - 1) 2^(N - n) = (r^N - 2^N)/(r - 2)。 -/
theorem sum_pow_mul_two_pow {r : ℚ} (hr : r ≠ 2) (N : ℕ) :
    ∑ n ∈ Icc 1 N, r ^ (n - 1) * 2 ^ (N - n) = (r ^ N - 2 ^ N) / (r - 2) := by
  rw [← geom₂_sum hr, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left, Nat.sub_sub]

/-! ### 主定理 -/

/-- (1) (あ) 3/5，(い) 2/5，(う) 5/6，(え) (3/5)^n，(お) 12/7，(か) 5/6，(き) 3/5。
n 回施し終えたときに初めて赤玉が 0 個になる確率は (く) (2/7){(5/6)^(n - 1) - (3/5)^(n - 1)}。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    (p (n + 1) = 3 / 5 * p n ∧ q (n + 1) = 2 / 5 * p n + 5 / 6 * q n) ∧
    (p n = (3 / 5) ^ n ∧ q n = 12 / 7 * ((5 / 6) ^ n - (3 / 5) ^ n)) ∧
    prob n (fun l ↦ FirstZero l n) = 2 / 7 * ((5 / 6) ^ (n - 1) - (3 / 5) ^ (n - 1)) := by
  exact ⟨⟨p_succ n, q_succ n⟩, ⟨p_eq n, q_eq n⟩, prob_firstZero hn⟩

/-- (2) X_n の期待値は (け) 6(5/6)^n，分散は 3{7(5/6)^n - 12(25/36)^n + 5(3/5)^n}
（(こ) 7，(さ) 5/6，(し) -12，(す) 25/36，(せ) 5，(そ) 3/5）。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) :
    expectation n X = 6 * (5 / 6) ^ n ∧
      variance n X = 3 * (7 * (5 / 6) ^ n + -12 * (25 / 36) ^ n + 5 * (3 / 5) ^ n) := by
  refine ⟨expectation_X n, ?_⟩
  have h25 : (25 / 36 : ℚ) ^ n = ((5 / 6) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [variance_eq, expectation_X, expectation_X_sq, h25]
  ring

/-- (3) 得点の期待値は (2/49){2^N - 6(5/6)^N + 5(3/5)^N}
（(た) 2/49，(ち) 2，(つ) -6，(て) 5/6，(と) 5，(な) 3/5）。 -/
theorem part3 (N : ℕ) (_hN : 1 ≤ N) :
    expectation N score = 2 / 49 * (2 ^ N + -6 * (5 / 6) ^ N + 5 * (3 / 5) ^ N) := by
  have h (n : ℕ) : 2 / 7 * ((5 / 6) ^ (n - 1) - (3 / 5) ^ (n - 1)) * 2 ^ (N - n) =
      2 / 7 * ((5 / 6 : ℚ) ^ (n - 1) * 2 ^ (N - n)) -
        2 / 7 * ((3 / 5) ^ (n - 1) * 2 ^ (N - n)) := by ring
  rw [expectation_score, sum_congr rfl fun n _ ↦ h n, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_pow_mul_two_pow (by norm_num), sum_pow_mul_two_pow (by norm_num)]
  ring

/-! ### 別解 -/

namespace Alt.LeaveTime

/-- i + 1 回目に初めて赤玉が 4 個でなくなる（赤玉を初めて 2 個取り出す）。 -/
abbrev LeavesAt (l : List (Finset Ball)) (i : ℕ) : Prop :=
  a (l.take i) = 4 ∧ a (l.take (i + 1)) ≠ 4

/-- i + 1 回目に初めて赤玉を 2 個取り出し，そのとき赤玉が 2 個になる確率は (3/5)^i × 2/5。 -/
theorem prob_leavesAt_self (i : ℕ) :
    prob (i + 1) (fun l ↦ LeavesAt l i ∧ a l = 2) = (3 / 5) ^ i * (2 / 5) := by
  rw [← p_eq, p, prob_eq_expectation, prob_eq_expectation, expectation_succ,
    ← expectation_mul_const]
  refine expectation_congr fun l hl ↦ ?_
  have hiff (s : Finset Ball) :
      LeavesAt (l ++ [s]) i ∧ a (l ++ [s]) = 2 ↔ a l = 4 ∧ a (l ++ [s]) = 2 := by
    have h₁ : (l ++ [s]).take i = l := by rw [← hl, List.take_left]
    have h₂ : (l ++ [s]).take (i + 1) = l ++ [s] := List.take_of_length_le (by simp [hl])
    rw [LeavesAt, h₁, h₂]
    omega
  simp only [hiff]
  by_cases h : a l = 4
  · simp only [h, true_and, sum_drawProb_a]
    norm_num [Nat.choose]
  · simp [h]

/-- i + 1 回目に初めて赤玉を 2 個取り出し，その後の j 回は赤玉が 2 個のままである確率は
(3/5)^i × 2/5 × (5/6)^j。 -/
theorem prob_leavesAt (i j : ℕ) :
    prob (i + 1 + j) (fun l ↦ LeavesAt l i ∧ a l = 2) = (3 / 5) ^ i * (2 / 5) * (5 / 6) ^ j := by
  induction j with
  | zero => rw [add_zero, prob_leavesAt_self, pow_zero, mul_one]
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← ih, ← add_assoc, prob_eq_expectation, prob_eq_expectation,
      expectation_succ, ← expectation_mul_const]
    refine expectation_congr fun l hl ↦ ?_
    have hiff (s : Finset Ball) : LeavesAt (l ++ [s]) i ↔ LeavesAt l i := by
      rw [LeavesAt, LeavesAt, List.take_append_of_le_length (by omega),
        List.take_append_of_le_length (by omega)]
    simp only [hiff]
    by_cases h : LeavesAt l i
    · -- 赤玉は増えないので，i + 1 回目に 4 個でなくなれば，その後も 4 個ではない。
      have h4 : a l ≠ 4 := by
        have := a_le_a_take l (i + 1)
        have := a_le_four (l.take (i + 1))
        have := h.2
        omega
      simp only [eq_true h, true_and, sum_drawProb_a]
      norm_num [Nat.choose, h4]
    · simp [h]

/-- 最後に赤玉が 4 個でなければ，初めて 4 個でなくなる回がただ 1 つある。 -/
theorem existsUnique_leavesAt {l : List (Finset Ball)} (h : a l ≠ 4) :
    ∃! i, i ∈ range l.length ∧ LeavesAt l i := by
  have hex : ∃ k, a (l.take k) ≠ 4 := ⟨l.length, by rwa [List.take_length]⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
    have := Nat.find_spec hex
    rw [h0, List.take_zero, a_nil] at this
    exact this rfl
  have hle : i + 1 ≤ l.length := hi ▸ Nat.find_min' hex (by rwa [List.take_length])
  have hmin : a (l.take i) = 4 := not_not.1 (Nat.find_min hex (by omega))
  have hspec : a (l.take (i + 1)) ≠ 4 := hi ▸ Nat.find_spec hex
  refine ⟨i, ⟨mem_range.2 hle, hmin, hspec⟩, fun k ⟨_, h₁, h₂⟩ ↦ ?_⟩
  have hik : i + 1 ≤ k + 1 := hi ▸ Nat.find_min' hex h₂
  refine le_antisymm (not_lt.1 fun hlt ↦ hspec ?_) (by omega)
  -- i < k なら，k 回後に 4 個だから i + 1 回後にも 4 個で，矛盾。
  have hle := a_le_a_take (l.take k) (i + 1)
  rw [List.take_take, min_eq_left (by omega), h₁] at hle
  exact le_antisymm (a_le_four _) hle

/-- q_n = Σ_{i=0}^{n-1} (3/5)^i × 2/5 × (5/6)^(n - 1 - i)（初めて赤玉を 2 個取り出す回 i + 1 で
分ける）。 -/
theorem q_eq_sum (n : ℕ) :
    q n = ∑ i ∈ range n, (3 / 5) ^ i * (2 / 5) * (5 / 6) ^ (n - 1 - i) := by
  have h : q n = ∑ i ∈ range n, prob n fun l ↦ LeavesAt l i ∧ a l = 2 := by
    simp only [q, prob_eq_expectation, expectation]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [← sum_mul]
    congr 1
    by_cases h2 : a (List.ofFn ω) = 2
    · obtain ⟨i, ⟨hi, hL⟩, huniq⟩ := existsUnique_leavesAt (l := List.ofFn ω) (by omega)
      rw [List.length_ofFn] at hi huniq
      rw [sum_eq_single_of_mem i hi fun j hj hji ↦
        ite_eq_right fun hj' ↦ hji (huniq j ⟨hj, hj'.1⟩), ite_eq_left h2,
        ite_eq_left (And.intro hL h2)]
    · simp [h2]
  rw [h]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
  rw [show i + j + 1 = i + 1 + j by omega, prob_leavesAt,
    show i + 1 + j - 1 - i = j by omega]

/-- 等比数列の和をまとめて q_n = (12/7)((5/6)^n - (3/5)^n)。 -/
theorem q_eq (n : ℕ) : q n = 12 / 7 * ((5 / 6) ^ n - (3 / 5) ^ n) := by
  have h : q n = 2 / 5 * ∑ i ∈ range n, (3 / 5) ^ i * (5 / 6) ^ (n - 1 - i) := by
    rw [q_eq_sum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h, geom₂_sum (by norm_num)]
  ring

/-- (1) 別解（初めて赤玉を取り出す回で分ける）：q_n を，赤玉が 4 個から 2 個になる回 i + 1 ごとの
確率 (3/5)^i × 2/5 × (5/6)^(n - 1 - i) の和として求める。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    (p (n + 1) = 3 / 5 * p n ∧ q (n + 1) = 2 / 5 * p n + 5 / 6 * q n) ∧
    (p n = (3 / 5) ^ n ∧ q n = 12 / 7 * ((5 / 6) ^ n - (3 / 5) ^ n)) ∧
    prob n (fun l ↦ FirstZero l n) = 2 / 7 * ((5 / 6) ^ (n - 1) - (3 / 5) ^ (n - 1)) := by
  refine ⟨⟨p_succ n, q_succ n⟩, ⟨p_eq n, q_eq n⟩, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [prob_firstZero_succ, q_eq, Nat.add_sub_cancel]
  ring

end Alt.LeaveTime

namespace Alt.Recurrence

/-- X の値は，次の操作で平均すると 5/6 倍になる：赤玉 4 個なら 6 × 3/5 + 3.5 × 2/5 = 5，
2 個なら 3.5 × 5/6，それ以外なら 0。 -/
theorem sum_X_append (l : List (Finset Ball)) :
    ∑ s, X (l ++ [s]) * drawProb (bag l) s = X l * (5 / 6) := by
  have h (s : Finset Ball) : X (l ++ [s]) * drawProb (bag l) s =
      6 * ((if a (l ++ [s]) = 4 then 1 else 0) * drawProb (bag l) s) +
        3.5 * ((if a (l ++ [s]) = 2 then 1 else 0) * drawProb (bag l) s) := by
    rw [X]
    split_ifs <;> first | omega | ring
  have h6 : a l ≠ 4 + 2 := by
    have := a_le_four l
    omega
  rw [sum_congr rfl fun s _ ↦ h s, sum_add_distrib, ← mul_sum, ← mul_sum, sum_drawProb_a,
    sum_drawProb_a, ite_eq_right h6, X]
  norm_num [Nat.choose]
  split_ifs <;> first | omega | norm_num

/-- E(X_n) は公比 5/6 の等比数列で，E(X_0) = 6 から E(X_n) = 6(5/6)^n（q_n を使わない）。 -/
theorem expectation_X (n : ℕ) : expectation n X = 6 * (5 / 6) ^ n := by
  have h := NyushiMath.eq_mul_pow_of_succ (a := fun n ↦ expectation n X) (r := 5 / 6)
    (fun n ↦ by
      simp only [expectation_succ, sum_X_append]
      rw [expectation_mul_const, mul_comm]) n
  rw [h]
  simp [expectation, pathProb, X, a_nil]

/-- X の値は 6，3.5，0 なので X² = 3.5X + 15 × (a_n = 4 なら 1，そうでなければ 0)。
よって E(X_n²) = 3.5E(X_n) + 15p_n。 -/
theorem expectation_X_sq (n : ℕ) :
    (expectation n fun l ↦ X l ^ 2) = 3.5 * expectation n X + 15 * p n := by
  have h : (fun l ↦ X l ^ 2) = fun l ↦ X l * 3.5 + (if a l = 4 then 1 else 0) * 15 := by
    ext l
    rw [X]
    split_ifs <;> norm_num
  rw [h, expectation_add, expectation_mul_const, expectation_mul_const, ← prob_eq_expectation,
    ← p]
  ring

/-- (2) 別解（期待値の漸化式）：E(X_{n+1}) = (5/6)E(X_n) と X² = 3.5X + 15 × (a_n = 4 なら 1，
そうでなければ 0) から，q_n を使わずに求める。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) :
    expectation n X = 6 * (5 / 6) ^ n ∧
      variance n X = 3 * (7 * (5 / 6) ^ n + -12 * (25 / 36) ^ n + 5 * (3 / 5) ^ n) := by
  refine ⟨expectation_X n, ?_⟩
  have h25 : (25 / 36 : ℚ) ^ n = ((5 / 6) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [variance_eq, expectation_X_sq, expectation_X, p_eq, h25]
  ring

/-- 操作の回数を 1 回増やすと，それまでに得た得点は 2 倍になり，最後の回に初めて赤玉が 0 個に
なれば 1 点が加わる。 -/
theorem score_append (l : List (Finset Ball)) (s : Finset Ball) :
    score (l ++ [s]) =
      score l * 2 + if FirstZero (l ++ [s]) (l.length + 1) then 1 else 0 := by
  rw [score_eq, score_eq, List.length_append, List.length_singleton,
    sum_Icc_succ_top (by omega), sum_mul, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  have hn := (mem_Icc.1 hn).2
  have hiff : FirstZero (l ++ [s]) n ↔ FirstZero l n := by
    rw [FirstZero, FirstZero, List.take_append_of_le_length hn]
    refine and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_
    rw [List.take_append_of_le_length (by omega)]
  simp only [hiff]
  rw [Nat.sub_add_comm hn, pow_succ, mul_assoc]

/-- 得点の期待値 e_N の漸化式：e_{N+1} = 2e_N + q_N/6。 -/
theorem expectation_score_succ (N : ℕ) :
    expectation (N + 1) score = 2 * expectation N score + 1 / 6 * q N := by
  rw [← prob_firstZero_succ, prob_eq_expectation, expectation_succ, expectation_succ,
    mul_comm, ← expectation_mul_const, ← expectation_add]
  refine expectation_congr fun l hl ↦ ?_
  simp only [score_append, hl, add_mul, sum_add_distrib, ← mul_sum, sum_drawProb, mul_one]

/-- (3) 別解（得点の期待値の漸化式）：得点の期待値 e_N は e_{N+1} = 2e_N + q_N/6 を満たし，
数列 e_N + (12/49)(5/6)^N - (10/49)(3/5)^N が公比 2 の等比数列になる。 -/
theorem part3 (N : ℕ) (_hN : 1 ≤ N) :
    expectation N score = 2 / 49 * (2 ^ N + -6 * (5 / 6) ^ N + 5 * (3 / 5) ^ N) := by
  have h := NyushiMath.eq_mul_pow_of_succ (r := 2)
    (a := fun n ↦ expectation n score + 12 / 49 * (5 / 6) ^ n - 10 / 49 * (3 / 5) ^ n)
    (fun n ↦ by rw [expectation_score_succ, q_eq]; ring) N
  have h0 : expectation 0 score = 0 := by simp [expectation, score, a_nil]
  simp only [h0, pow_zero] at h
  linear_combination h

end Alt.Recurrence

end NyushiMath.Keio.Y2026.Medicine.Problem02
