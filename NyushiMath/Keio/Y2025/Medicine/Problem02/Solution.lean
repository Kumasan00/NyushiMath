module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 慶應義塾大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem02/README.md)

同じ色の玉も区別し，6 個の玉を `Ball = Fin 3 ⊕ Fin 3`（赤玉 3 個，白玉 3 個），袋の中の玉の全体を
`B : Finset Ball` で表す。操作 T で取り出した玉の列を `l : List Ball`（先頭が 1 回目）で表し，その
確率は各回の取り出し方の確率（袋の中の玉はどれも同様に確からしい）の積とする。操作 T を n 回施す
ときの確率・期待値は，n 回の列 `ω : Fin n → Ball` についての和で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem02

open Finset

/-! ### 操作 T -/

/-- 用意されている 6 個の玉：赤玉 3 個（`.inl`），白玉 3 個（`.inr`）。同じ色の玉も区別する。 -/
abbrev Ball := Fin 3 ⊕ Fin 3

/-- 袋の中に入っている白玉の個数。 -/
def whites (B : Finset Ball) : ℕ := #{x ∈ B | x.isRight}

/-- 袋 B から玉を 1 個無作為に取り出すとき，それが玉 x である確率：x が袋の中にあれば
1/（袋の中の玉の個数），なければ 0。 -/
def drawProb (B : Finset Ball) (x : Ball) : ℚ := if x ∈ B then 1 / #B else 0

/-- 袋 B から玉 x を取り出したときの操作 T の後の袋：x が赤玉であれば袋に戻すので B のまま，
白玉であれば袋に戻さないので B から x を除いたもの。 -/
def after (B : Finset Ball) : Ball → Finset Ball
  | .inl _ => B
  | .inr w => B.erase (.inr w)

/-- 袋 B から始めて操作 T をくり返し，玉を列 l の順に取り出す確率：各回の取り出す確率の積。 -/
def pathProb : Finset Ball → List Ball → ℚ
  | _, [] => 1
  | B, x :: l => drawProb B x * pathProb (after B x) l

/-- 赤玉 3 個と白玉 3 個が袋に入った状態（6 個の玉すべて）から始めて，操作 T で玉を列 l の順に
取り出し終えたときの袋。 -/
def bag (l : List Ball) : Finset Ball := l.foldl after univ

/-- 赤玉 3 個と白玉 3 個が袋に入った状態から始めて操作 T を n 回施すとき，取り出した玉の列で定まる
値 f の期待値：（値）×（その列の確率）の和。 -/
def expectation (n : ℕ) (f : List Ball → ℚ) : ℚ :=
  ∑ ω : Fin n → Ball, f (List.ofFn ω) * pathProb univ (List.ofFn ω)

/-- 値 f の分散：f の期待値を m とするときの (f - m)² の期待値。 -/
def variance (n : ℕ) (f : List Ball → ℚ) : ℚ :=
  expectation n fun l ↦ (f l - expectation n f) ^ 2

/-- 赤玉 3 個と白玉 3 個が袋に入った状態から始めて操作 T を n 回施し終えたとき，袋の中に入っている
白玉の個数が k 個である確率：そうなる玉の列の確率の和。 -/
def probWhites (n k : ℕ) : ℚ :=
  ∑ ω : Fin n → Ball with whites (bag (List.ofFn ω)) = k, pathProb univ (List.ofFn ω)

/-- a_n：操作 T を n 回施し終えたとき，袋の中の白玉が 3 個である確率。 -/
def a (n : ℕ) : ℚ := probWhites n 3

/-- b_n：操作 T を n 回施し終えたとき，袋の中の白玉が 2 個である確率。 -/
def b (n : ℕ) : ℚ := probWhites n 2

/-- c_n：操作 T を n 回施し終えたとき，袋の中の白玉が 1 個である確率。 -/
def c (n : ℕ) : ℚ := probWhites n 1

/-! ### ゲーム T -/

/-- X_n：玉を列 l（長さ n）の順に取り出したときの，1 回目から n 回目までに得た点の合計。
k 回目のゲーム T では，操作 T を施した結果（最初の k 回を終えたとき），白玉が 3 個袋に入っている
場合に限り 1 点を得る。 -/
def X (l : List Ball) : ℕ := ∑ k ∈ Icc 1 l.length, if whites (bag (l.take k)) = 3 then 1 else 0

/-- Y_n = 2^(X_n)。 -/
def Y (l : List Ball) : ℚ := 2 ^ X l

/-! ### 1 回の操作による推移 -/

/-- n + 1 回の列についての和は，はじめの n 回の列 l と最後の玉 x についての和。 -/
theorem sum_ofFn_succ (n : ℕ) (g : List Ball → ℚ) :
    ∑ ω : Fin (n + 1) → Ball, g (List.ofFn ω) =
      ∑ ω : Fin n → Ball, ∑ x, g (List.ofFn ω ++ [x]) := by
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) ↦ Ball).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [Fin.snocEquiv_apply, List.ofFn_succ']
  simp [List.concat_eq_append]

/-- 列 l の後に玉 x を取り出したときの袋。 -/
theorem bag_append (l : List Ball) (x : Ball) : bag (l ++ [x]) = after (bag l) x := by
  simp [bag]

/-- 玉を列 l，玉 x の順に取り出す確率は，l の順に取り出す確率と，そのときの袋から x を取り出す
確率の積。 -/
theorem pathProb_append (B : Finset Ball) (l : List Ball) (x : Ball) :
    pathProb B (l ++ [x]) = pathProb B l * drawProb (l.foldl after B) x := by
  induction l generalizing B with
  | nil => simp [pathProb]
  | cons y l ih => simp [pathProb, ih, mul_assoc]

/-- n + 1 回の期待値：n 回の列 l ごとに，(n + 1) 回目の玉 x について平均する。 -/
theorem expectation_succ (n : ℕ) (f : List Ball → ℚ) :
    expectation (n + 1) f =
      expectation n fun l ↦ ∑ x, f (l ++ [x]) * drawProb (bag l) x := by
  rw [expectation, sum_ofFn_succ n fun l ↦ f l * pathProb univ l, expectation]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [pathProb_append, bag]
  ring

/-- 白玉が k 個である確率は，「白玉が k 個なら 1，そうでなければ 0」という値の期待値。 -/
theorem probWhites_eq_expectation (n k : ℕ) :
    probWhites n k = expectation n fun l ↦ if whites (bag l) = k then 1 else 0 := by
  simp [probWhites, expectation, sum_filter]

/-- 赤玉は袋に戻すので，3 個とも袋の中にある。 -/
theorem inl_mem_bag (l : List Ball) (r : Fin 3) : .inl r ∈ bag l := by
  induction l using List.reverseRecOn with
  | nil => simp [bag]
  | append_singleton l x ih =>
    rw [bag_append]
    cases x <;> simp [after, ih]

/-- 袋の中の玉の個数は，赤玉 3 個と白玉の個数の和。 -/
theorem card_bag (l : List Ball) : #(bag l) = 3 + whites (bag l) := by
  have h : #{x ∈ bag l | ¬x.isRight} = 3 := by
    have : ({x ∈ bag l | ¬x.isRight} : Finset Ball) = univ.map .inl := by
      ext x
      cases x <;> simp [inl_mem_bag]
    rw [this, card_map, card_univ, Fintype.card_fin]
  rw [← card_filter_add_card_filter_not (s := bag l) fun x ↦ x.isRight, h, whites, add_comm]

/-- 赤玉を取り出す確率は，白玉が w 個のとき 3/(3 + w)。 -/
theorem sum_drawProb_inl (l : List Ball) :
    ∑ r, drawProb (bag l) (.inl r) = 3 / (3 + whites (bag l)) := by
  simp [drawProb, inl_mem_bag, card_bag, div_eq_mul_inv]

/-- 白玉を取り出す確率は，白玉が w 個のとき w/(3 + w)。 -/
theorem sum_drawProb_inr (l : List Ball) :
    ∑ w, drawProb (bag l) (.inr w) = whites (bag l) / (3 + whites (bag l)) := by
  have h : whites (bag l) = #{w : Fin 3 | .inr w ∈ bag l} := by
    rw [whites, ← card_map (.inr : Fin 3 ↪ Ball)]
    congr 1
    ext x
    cases x <;> simp
  simp only [drawProb, card_bag, ← sum_filter, sum_const, nsmul_eq_mul, ← h]
  push_cast
  ring

/-- 袋の中の白玉を取り出すと，袋の中の白玉は 1 個減る。 -/
theorem whites_after_inr {B : Finset Ball} {w : Fin 3} (h : .inr w ∈ B) :
    whites (after B (.inr w)) + 1 = whites B := by
  rw [whites, whites, after, filter_erase]
  exact card_erase_add_one (by simp [h])

/-- 白玉が w 個のとき，次の操作の後に白玉が k 個になる確率：w = k なら赤玉を取り出す確率，
w = k + 1 なら白玉を取り出す確率で，それ以外は 0。 -/
theorem sum_drawProb_whites (l : List Ball) (k : ℕ) :
    ∑ x, (if whites (bag (l ++ [x])) = k then 1 else 0) * drawProb (bag l) x =
      (if whites (bag l) = k then 1 else 0) * (3 / (3 + k) : ℚ) +
        (if whites (bag l) = k + 1 then 1 else 0) * ((k + 1) / (3 + (k + 1)) : ℚ) := by
  have hr (r : Fin 3) : whites (bag (l ++ [.inl r])) = whites (bag l) := by
    rw [bag_append, after]
  have hw (w : Fin 3) : (if whites (bag (l ++ [.inr w])) = k then 1 else 0) *
      drawProb (bag l) (.inr w) =
        (if whites (bag l) = k + 1 then 1 else 0) * drawProb (bag l) (.inr w) := by
    by_cases h : .inr w ∈ bag l
    · rw [bag_append, ← whites_after_inr h]
      simp
    · simp [drawProb, h]
  rw [Fintype.sum_sum_type]
  simp only [hr, hw, ← mul_sum, sum_drawProb_inl, sum_drawProb_inr]
  congr 1 <;> split_ifs with h <;> simp [h]

/-- 次に取り出す玉の確率の総和は 1。 -/
theorem sum_drawProb (l : List Ball) : ∑ x, drawProb (bag l) x = 1 := by
  rw [Fintype.sum_sum_type, sum_drawProb_inl, sum_drawProb_inr, ← add_div]
  exact div_self (by positivity)

/-! ### 期待値の計算 -/

/-- 期待値の和。 -/
theorem expectation_add (n : ℕ) (f g : List Ball → ℚ) :
    (expectation n fun l ↦ f l + g l) = expectation n f + expectation n g := by
  simp [expectation, add_mul, sum_add_distrib]

/-- 期待値の定数倍。 -/
theorem expectation_mul_const (n : ℕ) (f : List Ball → ℚ) (r : ℚ) :
    (expectation n fun l ↦ f l * r) = expectation n f * r := by
  simp only [expectation, sum_mul]
  exact sum_congr rfl fun ω _ ↦ by ring

/-- 長さ n の列での値が等しければ，期待値も等しい。 -/
theorem expectation_congr {n : ℕ} {f g : List Ball → ℚ} (h : ∀ l, l.length = n → f l = g l) :
    expectation n f = expectation n g :=
  sum_congr rfl fun ω _ ↦ by rw [h _ (List.length_ofFn)]

/-- 定数の期待値はその定数（確率の総和が 1）。 -/
theorem expectation_const (n : ℕ) (r : ℚ) : (expectation n fun _ ↦ r) = r := by
  induction n with
  | zero => simp [expectation, pathProb]
  | succ n ih => simp only [expectation_succ, ← mul_sum, sum_drawProb, mul_one, ih]

/-- 分散の公式：V = E(f²) - E(f)²。 -/
theorem variance_eq (n : ℕ) (f : List Ball → ℚ) :
    variance n f = (expectation n fun l ↦ f l ^ 2) - expectation n f ^ 2 := by
  set m := expectation n f with hm
  have h : (fun l ↦ (f l - m) ^ 2) = fun l ↦ f l ^ 2 + (f l * (-2 * m) + m ^ 2) := by
    ext l
    ring
  rw [variance, ← hm, h, expectation_add, expectation_add n (fun l ↦ f l * (-2 * m)),
    expectation_mul_const, expectation_const, ← hm]
  ring

/-! ### (1) 漸化式と一般項 -/

/-- n + 1 回後に白玉が k 個であるのは，n 回後に k 個で赤玉を取り出すか，n 回後に k + 1 個で
白玉を取り出すとき。 -/
theorem probWhites_succ (n k : ℕ) :
    probWhites (n + 1) k =
      probWhites n k * (3 / (3 + k)) + probWhites n (k + 1) * ((k + 1) / (3 + (k + 1))) := by
  simp only [probWhites_eq_expectation, expectation_succ, sum_drawProb_whites]
  rw [expectation_add, expectation_mul_const, expectation_mul_const]

/-- 袋の中の白玉は 3 個以下。 -/
theorem whites_le_three (B : Finset Ball) : whites B ≤ 3 :=
  (card_le_card (filter_subset_filter _ (subset_univ B))).trans (by decide)

/-- はじめ（0 回後）の袋の中の白玉は 3 個。 -/
theorem whites_bag_nil : whites (bag []) = 3 := by decide

/-- 白玉が 4 個になることはない。 -/
theorem probWhites_four (n : ℕ) : probWhites n 4 = 0 := by
  rw [probWhites, filter_false_of_mem fun ω _ h ↦ ?_, sum_empty]
  have := whites_le_three (bag (List.ofFn ω))
  omega

/-- 0 回後の確率：a_0 = 1，b_0 = 0，c_0 = 0。 -/
theorem init_eq : a 0 = 1 ∧ b 0 = 0 ∧ c 0 = 0 := by
  simp [a, b, c, probWhites, whites_bag_nil, pathProb]

/-- a_{n+1} = a_n/2（白玉 3 個から赤玉を取り出す）。 -/
theorem a_succ (n : ℕ) : a (n + 1) = 1 / 2 * a n := by
  rw [a, probWhites_succ, probWhites_four, a]
  norm_num
  ring

/-- b_{n+1} = a_n/2 + 3b_n/5。 -/
theorem b_succ (n : ℕ) : b (n + 1) = 1 / 2 * a n + 3 / 5 * b n := by
  rw [b, probWhites_succ, a, b]
  norm_num
  ring

/-- c_{n+1} = 2b_n/5 + 3c_n/4。 -/
theorem c_succ (n : ℕ) : c (n + 1) = 2 / 5 * b n + 3 / 4 * c n := by
  rw [c, probWhites_succ, b, c]
  norm_num
  ring

/-- a_n = (1/2)^n。 -/
theorem a_eq (n : ℕ) : a n = (1 / 2) ^ n := by
  rw [NyushiMath.eq_mul_pow_of_succ a_succ, init_eq.1, one_mul]

/-- b_n = 5((3/5)^n - (1/2)^n)：数列 b_n + 5(1/2)^n が公比 3/5 の等比数列になる。 -/
theorem b_eq (n : ℕ) : b n = 5 * ((3 / 5) ^ n - (1 / 2) ^ n) := by
  have h := NyushiMath.eq_mul_pow_of_succ (a := fun n ↦ b n + 5 * (1 / 2) ^ n) (r := 3 / 5)
    (fun n ↦ by rw [b_succ, a_eq]; ring) n
  simp only [init_eq.2.1, pow_zero] at h
  linear_combination h

/-- c_n = (16/3)(3/4)^n - (40/3)(3/5)^n + 8(1/2)^n：数列 c_n + (40/3)(3/5)^n - 8(1/2)^n が
公比 3/4 の等比数列になる。 -/
theorem c_eq (n : ℕ) :
    c n = 16 / 3 * (3 / 4) ^ n - 40 / 3 * (3 / 5) ^ n + 8 * (1 / 2) ^ n := by
  have h := NyushiMath.eq_mul_pow_of_succ
    (a := fun n ↦ c n + 40 / 3 * (3 / 5) ^ n - 8 * (1 / 2) ^ n) (r := 3 / 4)
    (fun n ↦ by rw [c_succ, b_eq]; ring) n
  simp only [init_eq.2.2, pow_zero] at h
  linear_combination h

/-! ### (2) 得点の分布 -/

/-- 続けて玉 x を取り出したとき，白玉が 3 個のままなら 1 点を加える。 -/
theorem X_append (l : List Ball) (x : Ball) :
    X (l ++ [x]) = X l + if whites (bag (l ++ [x])) = 3 then 1 else 0 := by
  rw [X, List.length_append, List.length_singleton, sum_Icc_succ_top (by omega),
    List.take_of_length_le (by simp), X]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [List.take_append_of_le_length (mem_Icc.1 hk).2]

/-- 操作の後に白玉が 3 個なら，操作の前も 3 個（白玉は増えない）。 -/
theorem whites_eq_three_of_append {l : List Ball} {x : Ball}
    (h : whites (bag (l ++ [x])) = 3) : whites (bag l) = 3 := by
  refine le_antisymm (whites_le_three _) (h ▸ card_le_card (filter_subset_filter _ ?_))
  rw [bag_append]
  cases x with
  | inl r => exact subset_rfl
  | inr w => exact erase_subset _ _

/-- 得点は回数以下で，毎回得点する（得点が回数に等しい）のは，最後に白玉が 3 個であるとき。 -/
theorem X_le_length_and_eq_iff (l : List Ball) :
    X l ≤ l.length ∧ (X l = l.length ↔ whites (bag l) = 3) := by
  induction l using List.reverseRecOn with
  | nil => simp [X, whites_bag_nil]
  | append_singleton l x ih =>
    rw [X_append, List.length_append, List.length_singleton]
    by_cases h : whites (bag (l ++ [x])) = 3
    · simp [h, ih.2.2 (whites_eq_three_of_append h)]
    · simp only [h, ite_false, iff_false]
      omega

/-- X_n = n となる確率は a_n = (1/2)^n。 -/
theorem prob_X_eq_self (n : ℕ) :
    (expectation n fun l ↦ if X l = n then 1 else 0) = (1 / 2) ^ n := by
  rw [← a_eq, a, probWhites_eq_expectation]
  refine expectation_congr fun l hl ↦ ?_
  have := (X_le_length_and_eq_iff l).2
  rw [hl] at this
  simp only [this]

/-- X_{k+1} = k となる確率は，k 回後に白玉が 3 個で，次に白玉を取り出す確率 a_k × 1/2。 -/
theorem prob_X_succ_eq (k : ℕ) :
    (expectation (k + 1) fun l ↦ if X l = k then 1 else 0) = (1 / 2) ^ (k + 1) := by
  rw [expectation_succ, pow_succ, ← prob_X_eq_self, ← expectation_mul_const]
  refine expectation_congr fun l hl ↦ ?_
  obtain ⟨hle, hiff⟩ := X_le_length_and_eq_iff l
  rw [hl] at hle hiff
  by_cases h : X l = k
  · have hx (x : Ball) : (if X (l ++ [x]) = k then 1 else 0 : ℚ) * drawProb (bag l) x =
        drawProb (bag l) x -
          (if whites (bag (l ++ [x])) = 3 then 1 else 0) * drawProb (bag l) x := by
      rw [X_append, h]
      split_ifs <;> simp_all
    simp only [hx, sum_sub_distrib, sum_drawProb, sum_drawProb_whites, hiff.1 h, h]
    norm_num
  · have hx (x : Ball) : X (l ++ [x]) ≠ k := by
      rw [X_append, ite_eq_right fun h3 ↦ h (hiff.2 (whites_eq_three_of_append h3))]
      exact h
    simp [hx, h]

/-- 0 ≤ k < n のとき，X_n = k となる確率は (1/2)^(k + 1)：1 回目から k 回目まで赤玉，k + 1 回目に
白玉を取り出せばよく，その後は何を取り出しても得点しない。 -/
theorem prob_X_eq {n k : ℕ} (hk : k < n) :
    (expectation n fun l ↦ if X l = k then 1 else 0) = (1 / 2) ^ (k + 1) := by
  induction n, hk using Nat.le_induction with
  | base => exact prob_X_succ_eq k
  | succ n hn ih =>
    rw [← ih, expectation_succ]
    refine expectation_congr fun l hl ↦ ?_
    obtain ⟨hle, hiff⟩ := X_le_length_and_eq_iff l
    have hx (x : Ball) : X (l ++ [x]) = k ↔ X l = k := by
      rw [X_append]
      split_ifs with h
      · have := hiff.2 (whites_eq_three_of_append h)
        omega
      · simp
    simp only [hx, ← mul_sum, sum_drawProb, mul_one]

/-- X_n の値で定まる値の期待値：E(g(X_n)) = Σ_{k=0}^{n-1} g(k) (1/2)^(k+1) + g(n) (1/2)^n。 -/
theorem expectation_comp_X (n : ℕ) (g : ℕ → ℚ) :
    (expectation n fun l ↦ g (X l)) =
      ∑ k ∈ range n, g k * (1 / 2) ^ (k + 1) + g n * (1 / 2) ^ n := by
  have h : (expectation n fun l ↦ g (X l)) =
      ∑ k ∈ range (n + 1), (expectation n fun l ↦ if X l = k then 1 else 0) * g k := by
    simp only [← expectation_mul_const]
    simp only [expectation]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ ↦ ?_
    have := (X_le_length_and_eq_iff (List.ofFn ω)).1
    rw [List.length_ofFn] at this
    rw [← sum_mul]
    simp [Nat.lt_succ_of_le this]
  rw [h, sum_range_succ, prob_X_eq_self, mul_comm]
  congr 1
  exact sum_congr rfl fun k hk ↦ by rw [prob_X_eq (mem_range.1 hk), mul_comm]

/-- E(Y_n) = Σ_{k=0}^{n-1} 1/2 + 1 = n/2 + 1。 -/
theorem expectation_Y (n : ℕ) : expectation n Y = n / 2 + 1 := by
  have h (k : ℕ) : (2 : ℚ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h' (k : ℕ) : (2 : ℚ) ^ k * (1 / 2) ^ (k + 1) = 1 / 2 := by
    rw [pow_succ, ← mul_assoc, h, one_mul]
  refine (expectation_comp_X n fun k ↦ 2 ^ k).trans ?_
  simp only [h, h', sum_const, card_range, nsmul_eq_mul]
  ring

/-- E(Y_n²) = Σ_{k=0}^{n-1} 2^k/2 + 2^n = (3/2)2^n - 1/2。 -/
theorem expectation_Y_sq (n : ℕ) :
    (expectation n fun l ↦ Y l ^ 2) = 3 / 2 * 2 ^ n - 1 / 2 := by
  have h (k : ℕ) : ((2 : ℚ) ^ k) ^ 2 * (1 / 2) ^ k = 2 ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
    norm_num
  have h' (k : ℕ) : ((2 : ℚ) ^ k) ^ 2 * (1 / 2) ^ (k + 1) = 2 ^ k * (1 / 2) := by
    rw [pow_succ (1 / 2), ← mul_assoc, h]
  refine (expectation_comp_X n fun k ↦ (2 ^ k) ^ 2).trans ?_
  simp only [h, h', ← sum_mul]
  rw [geom_sum_eq (by norm_num)]
  ring

/-! ### 主定理 -/

/-- (1) (あ) 1/2，(い) 1/2，(う) 3/5，(え) 2/5，(お) 3/4，(か) (1/2)^n，
(き) 5，(く) 3/5，(け) 1/2，(こ) 4，(さ) 3/4，(し) -2，(す) 3/5，(せ) 1/2。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    (a (n + 1) = 1 / 2 * a n ∧
      b (n + 1) = 1 / 2 * a n + 3 / 5 * b n ∧
      c (n + 1) = 2 / 5 * b n + 3 / 4 * c n) ∧
    a n = (1 / 2) ^ n ∧
      b n = 5 * ((3 / 5) ^ n - (1 / 2) ^ n) ∧
      c n = 4 * ((3 / 4) ^ (n - 1) + -2 * (3 / 5) ^ (n - 1) + (1 / 2) ^ (n - 1)) := by
  refine ⟨⟨a_succ n, b_succ n, c_succ n⟩, a_eq n, b_eq n, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [c_eq, Nat.add_sub_cancel]
  ring

/-- (2) Y_n の期待値は (そ) n/2 + 1，分散は 3・2^(n - 1) - n²/4 - n - 3/2
（(た) 3，(ち) -1/4，(つ) -1，(て) -3/2）。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    expectation n Y = n / 2 + 1 ∧
      variance n Y = 3 * 2 ^ (n - 1) + -1 / 4 * n ^ 2 + -1 * n + -3 / 2 := by
  refine ⟨expectation_Y n, ?_⟩
  rw [variance_eq, expectation_Y, expectation_Y_sq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  ring

/-! ### 別解 -/

namespace Alt.Recurrence

/-- 毎回得点しているときだけ値が変わる：E(g(X_{n+1})) = E(g(X_n)) + (g(n + 1) - g(n)) a_{n+1}。
白玉が 3 個のままなら X は n から n + 1 に増え，そうでなければ X は変わらない。 -/
theorem expectation_comp_X_succ (n : ℕ) (g : ℕ → ℚ) :
    (expectation (n + 1) fun l ↦ g (X l)) =
      (expectation n fun l ↦ g (X l)) + (g (n + 1) - g n) * (1 / 2) ^ (n + 1) := by
  have h : (expectation n fun l ↦ g (X l)) = expectation (n + 1) fun l ↦ g (X l.dropLast) := by
    simp only [expectation_succ, List.dropLast_concat, ← mul_sum, sum_drawProb, mul_one]
  rw [h, ← a_eq, a, probWhites_eq_expectation, mul_comm, ← expectation_mul_const,
    ← expectation_add]
  refine expectation_congr fun l hl ↦ ?_
  obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
  · simp at hl
  rw [List.dropLast_concat, X_append]
  split_ifs with h3
  · have := (X_le_length_and_eq_iff l).2.2 (whites_eq_three_of_append h3)
    rw [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
    rw [this, hl]
    ring
  · simp

/-- E(Y_{n+1}) = E(Y_n) + 1/2 の等差数列なので，E(Y_n) = n/2 + 1。 -/
theorem expectation_Y (n : ℕ) : expectation n Y = n / 2 + 1 := by
  have h := NyushiMath.eq_add_mul_of_succ (a := fun n ↦ expectation n Y) (d := 1 / 2) (fun n ↦ by
    refine (expectation_comp_X_succ n fun k ↦ 2 ^ k).trans ?_
    have h : (2 : ℚ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    refine congrArg _ ?_
    linear_combination 1 / 2 * h) n
  have h0 : expectation 0 Y = 1 := by simp [expectation, Y, X, pathProb]
  simp only [h0] at h
  linear_combination h

/-- E(Y_{n+1}²) = E(Y_n²) + (3/2)2^n なので，E(Y_n²) = (3/2)2^n - 1/2。 -/
theorem expectation_Y_sq (n : ℕ) :
    (expectation n fun l ↦ Y l ^ 2) = 3 / 2 * 2 ^ n - 1 / 2 := by
  induction n with
  | zero => norm_num [expectation, Y, X, pathProb]
  | succ n ih =>
    refine (expectation_comp_X_succ n fun k ↦ (2 ^ k) ^ 2).trans ?_
    have h : ((2 : ℚ) ^ n) ^ 2 * (1 / 2) ^ n = 2 ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
      norm_num
    change (expectation n fun l ↦ Y l ^ 2) + _ = _
    rw [ih]
    linear_combination 3 / 2 * h

/-- (2) 別解（期待値の漸化式）：Y_n の期待値は n/2 + 1，分散は 3・2^(n - 1) - n²/4 - n - 3/2。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    expectation n Y = n / 2 + 1 ∧
      variance n Y = 3 * 2 ^ (n - 1) + -1 / 4 * n ^ 2 + -1 * n + -3 / 2 := by
  refine ⟨expectation_Y n, ?_⟩
  rw [variance_eq, expectation_Y, expectation_Y_sq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  ring

end Alt.Recurrence

end NyushiMath.Keio.Y2025.Medicine.Problem02
