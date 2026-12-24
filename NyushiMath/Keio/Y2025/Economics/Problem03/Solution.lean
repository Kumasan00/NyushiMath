module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 慶應義塾大学 2025年度入試 経済学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem03/README.md)

2 枚の硬貨を区別し，試行を n 回行った結果を `ω : Fin n → Coin × Coin`（`ω i` が i + 1 回目の
試行での 2 枚の表裏）で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem03

open Finset

/-- 硬貨 1 枚を投げた結果：表（`heads`）または裏（`tails`）。 -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- 1 回の試行による点 P の移動：点 (x, y) から，(A) 表が 2 枚出れば (x + 1, y + √3) に，
(B) 裏が 2 枚出れば (x + 1, y - √3) に，(C) 表と裏が 1 枚ずつ出れば (x - 2, y) に移動する。 -/
noncomputable def move : ℝ × ℝ → Coin × Coin → ℝ × ℝ
  | (x, y), (.heads, .heads) => (x + 1, y + √3)
  | (x, y), (.tails, .tails) => (x + 1, y - √3)
  | (x, y), (.heads, .tails) | (x, y), (.tails, .heads) => (x - 2, y)

/-- 問題文の例：点 P が (1, √3) にあるとき，裏が 2 枚出れば，点 P は (2, 0) に移動する。 -/
theorem move_example : move (1, √3) (.tails, .tails) = (2, 0) := by
  simp only [move, sub_self, Prod.mk.injEq, and_true]
  norm_num

/-- 原点。 -/
def O : ℝ × ℝ := (0, 0)

/-- 1 回目の試行前に原点にある点 P の，試行の結果が ω のときの t 回目の試行後の位置（t ≤ n）：
原点から，最初の t 回の結果のとおりに順に移動した点。 -/
noncomputable def pos {n : ℕ} (ω : Fin n → Coin × Coin) (t : ℕ) : ℝ × ℝ :=
  ((List.ofFn ω).take t).foldl move O

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 円 x² + y² = 4。 -/
def circle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 4}

open scoped Classical in
/-- 事象 E の確率：試行を n 回行った 4ⁿ 通りの結果 ω（どれも同様に確からしい）のうち E を満たす
ものの割合。 -/
noncomputable def prob (n : ℕ) (E : (Fin n → Coin × Coin) → Prop) : ℚ := #{ω | E ω} / 4 ^ n

/-- (4) の対象：点 P が 5 回目の試行後に x 軸上にあるとき，8 回目の試行後に円 x² + y² = 4 上にある
条件付き確率。 -/
noncomputable def condProb : ℚ :=
  prob 8 (fun ω ↦ pos ω 5 ∈ xAxis ∧ pos ω 8 ∈ circle) / prob 8 (fun ω ↦ pos ω 5 ∈ xAxis)

/-- 1 回の試行で起こる移動の種類：(A) なら 0，(B) なら 1，(C) なら 2。 -/
def kind : Coin × Coin → Fin 3
  | (.heads, .heads) => 0
  | (.tails, .tails) => 1
  | (.heads, .tails) | (.tails, .heads) => 2

/-- n 回の試行のうち (A)，(B)，(C) が起こった回数 a，b，c の組 `![a, b, c]`。 -/
def count {n : ℕ} (ω : Fin n → Coin × Coin) (k : Fin 3) : ℕ := #{i | kind (ω i) = k}

/-- (A)，(B)，(C) が起こった回数の和は n：a + b + c = n。 -/
theorem count_add {n : ℕ} (ω : Fin n → Coin × Coin) : count ω 0 + count ω 1 + count ω 2 = n := by
  have h : #(univ : Finset (Fin n)) = ∑ k : Fin 3, count ω k :=
    card_eq_sum_card_fiberwise fun i _ ↦ mem_coe.2 (mem_univ (kind (ω i)))
  rw [card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
  exact h.symm

/-- 点 p から結果の列 l のとおりに移動すると，(A)，(B)，(C) が a，b，c 回起こるとき，
(a + b - 2c, √3 (a - b)) だけ動く。 -/
theorem foldl_move (l : List (Coin × Coin)) (p : ℝ × ℝ) :
    l.foldl move p = (p.1 + (l.countP (kind · = 0) + l.countP (kind · = 1)
      - 2 * l.countP (kind · = 2)),
      p.2 + √3 * (l.countP (kind · = 0) - l.countP (kind · = 1))) := by
  induction l generalizing p with
  | nil => simp
  | cons d l ih =>
    obtain ⟨x, y⟩ := p
    rw [List.foldl_cons, ih]
    obtain ⟨_ | _, _ | _⟩ := d <;> ext <;> simp [move, kind] <;> ring

/-- n 回の試行で (A)，(B)，(C) が a，b，c 回起こると，点 p は
(p.1 + (a + b - 2c), p.2 + √3 (a - b)) に移る。 -/
theorem foldl_move_ofFn {n : ℕ} (ω : Fin n → Coin × Coin) (p : ℝ × ℝ) :
    (List.ofFn ω).foldl move p = (p.1 + (count ω 0 + count ω 1 - 2 * count ω 2),
      p.2 + √3 * (count ω 0 - count ω 1)) := by
  simp [foldl_move, List.countP_ofFn, count]

/-- n 回の試行で (A)，(B)，(C) が a，b，c 回起こると，n 回目の試行後の点 P は
(a + b - 2c, √3 (a - b)) にある。 -/
theorem pos_self {n : ℕ} (ω : Fin n → Coin × Coin) :
    pos ω n = ((count ω 0 : ℝ) + count ω 1 - 2 * count ω 2, √3 * (count ω 0 - count ω 1)) := by
  rw [pos, List.take_of_length_le (by simp), foldl_move_ofFn]
  simp [O]

/-- n 回目の試行後に点 P が x 軸上にあるのは，(A) と (B) が同じ回数起こるとき。 -/
theorem pos_mem_xAxis_iff {n : ℕ} (ω : Fin n → Coin × Coin) :
    pos ω n ∈ xAxis ↔ count ω 0 = count ω 1 := by
  have h : (√3 : ℝ) ≠ 0 := by positivity
  rw [pos_self, xAxis, Set.mem_ofPred_eq, mul_eq_zero, or_iff_right h, sub_eq_zero, Nat.cast_inj]

/-- n 回目の試行後に点 P が y 軸上にあるのは，a + b = 2c のとき。 -/
theorem pos_mem_yAxis_iff {n : ℕ} (ω : Fin n → Coin × Coin) :
    pos ω n ∈ yAxis ↔ count ω 0 + count ω 1 = 2 * count ω 2 := by
  rw [pos_self, yAxis, Set.mem_ofPred_eq, sub_eq_zero]
  norm_cast

/-- 事象 E の確率は，E を満たす結果 ω の個数を 4ⁿ で割ったもの（E の真偽の判定の仕方によらない）。 -/
theorem prob_eq_card_div {n : ℕ} (E : (Fin n → Coin × Coin) → Prop) [DecidablePred E] :
    prob n E = #{ω | E ω} / 4 ^ n := by
  rw [prob]
  congr!

/-- (A)，(B) は 1 通り，(C) は 2 通りの表裏の出方で起こる。 -/
theorem card_kind (k : Fin 3) : #{d | kind d = k} = ![1, 1, 2] k := by
  decide +revert

/-- n 回の試行で (A)，(B)，(C) がちょうど a，b，c 回（a + b + c = n）起こる表裏の出方は
n!/(a! b! c!) × 2ᶜ 通り。 -/
theorem card_count_eq {n : ℕ} (c : Fin 3 → ℕ) (hc : ∑ k, c k = n) :
    #{ω : Fin n → Coin × Coin | count ω = c} = Nat.multinomial univ c * 2 ^ c 2 := by
  -- 種類の並べ方 s ごとに分ける
  rw [card_eq_sum_card_fiberwise (f := fun ω i ↦ kind (ω i))
    (t := {s : Fin n → Fin 3 | ∀ k, #{i | s i = k} = c k})
    fun ω hω ↦ by simpa [funext_iff, count] using hω,
    ← NyushiMath.card_eq_multinomial n c hc, ← smul_eq_mul, ← sum_const]
  refine sum_congr (by congr!) fun s hs ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hs
  have h : ({ω ∈ ({ω | count ω = c} : Finset (Fin n → Coin × Coin)) |
      (fun i ↦ kind (ω i)) = s} : Finset _) =
      ({ω | ∀ i, kind (ω i) = s i} : Finset (Fin n → Coin × Coin)) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, ← funext_iff]
    refine ⟨And.right, fun h ↦ ⟨funext fun k ↦ ?_, h⟩⟩
    rw [← hs k, ← h, count]
  rw [h, NyushiMath.card_forall fun i d ↦ kind d = s i]
  simp only [card_kind]
  rw [prod_comp ![1, 1, 2] s, prod_subset (subset_univ _) fun k _ hk ↦ by
    rw [filter_eq_empty_iff.2 fun i _ hi ↦ hk (mem_image.2 ⟨i, mem_univ _, hi⟩), card_empty,
      pow_zero]]
  simp [hs, Fin.prod_univ_three]

/-- 反復試行の確率：n 回の試行で起こる事象 E が「(A)，(B)，(C) の回数の組が S に属する」ことと同値な
とき，E の確率は S の各組 (a, b, c) についての n!/(a! b! c!) (1/4)ᵃ (1/4)ᵇ (1/2)ᶜ の和。 -/
theorem prob_eq_sum {n : ℕ} (E : (Fin n → Coin × Coin) → Prop) (S : Finset (Fin 3 → ℕ))
    (hE : ∀ ω, E ω ↔ count ω ∈ S) (hS : ∀ c ∈ S, ∑ k, c k = n) :
    prob n E = ∑ c ∈ S,
      (Nat.multinomial univ c : ℚ) * (1 / 4) ^ c 0 * (1 / 4) ^ c 1 * (1 / 2) ^ c 2 := by
  classical
  rw [prob_eq_card_div, card_eq_sum_card_fiberwise (f := count) (t := S)
    fun ω hω ↦ (hE ω).1 (by simpa using hω), Nat.cast_sum, sum_div]
  refine sum_congr rfl fun c hc ↦ ?_
  have h : ({ω ∈ ({ω | E ω} : Finset (Fin n → Coin × Coin)) | count ω = c} : Finset _) =
      ({ω | count ω = c} : Finset (Fin n → Coin × Coin)) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h ↦ (hE ω).2 (h ▸ hc)
  have h₂ : (4 : ℚ) ^ c 2 = 2 ^ c 2 * 2 ^ c 2 := by rw [← mul_pow]; norm_num
  rw [h, card_count_eq c (hS c hc), ← hS c hc, Fin.sum_univ_three, pow_add, pow_add, h₂]
  push_cast
  simp only [one_div, inv_pow]
  field_simp

/-- 回数の組が `![a, b, c]` であることは，(A)，(B)，(C) の回数がそれぞれ a，b，c であること。 -/
theorem eq_vec_iff (f : Fin 3 → ℕ) (a b c : ℕ) :
    f = ![a, b, c] ↔ f 0 = a ∧ f 1 = b ∧ f 2 = c := by
  simp [funext_iff, Fin.forall_fin_succ]

/-- (1) (45)/(46)(47) 点 P が 3 回目の試行後に原点にある確率は 3/16。 -/
theorem part1 : prob 3 (fun ω ↦ pos ω 3 = O) = 3 / 16 := by
  -- 原点にあるのは，(A)，(B)，(C) が 1 回ずつ起こるとき
  rw [prob_eq_sum _ {![1, 1, 1]} (fun ω ↦ ?_) (by decide)]
  · rw [sum_singleton, show Nat.multinomial univ ![1, 1, 1] = 6 by decide]
    simp
    norm_num
  · have hn := count_add ω
    have h : pos ω 3 = O ↔ pos ω 3 ∈ yAxis ∧ pos ω 3 ∈ xAxis := Prod.ext_iff
    rw [h, pos_mem_xAxis_iff, pos_mem_yAxis_iff, mem_singleton, eq_vec_iff]
    omega

/-- n 回の試行で (C) がちょうど c 回起こる確率は ₙC_c (1/2)ᶜ (1/2)ⁿ⁻ᶜ。 -/
theorem prob_count_two_eq (n c : ℕ) :
    prob n (fun ω ↦ count ω 2 = c) = n.choose c * (1 / 2) ^ c * (1 / 2) ^ (n - c) := by
  rcases le_or_gt c n with h | h
  · have h₁ := NyushiMath.card_card_filter_eq (n := n) (fun d ↦ kind d = 2) c
    rw [show #{d | kind d = 2} = 2 by decide, show #{d | ¬kind d = 2} = 2 by decide, mul_assoc,
      ← pow_add, Nat.add_sub_cancel' h] at h₁
    have h₂ : (4 : ℚ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [prob_eq_card_div,
      show #{ω : Fin n → Coin × Coin | count ω 2 = c} = n.choose c * 2 ^ n from h₁,
      mul_assoc, ← pow_add, Nat.add_sub_cancel' h, h₂]
    push_cast
    rw [one_div, inv_pow]
    field_simp
  · have h₁ : ({ω | count ω 2 = c} : Finset (Fin n → Coin × Coin)) = ∅ :=
      filter_eq_empty_iff.2 fun ω _ ↦ by have := count_add ω; omega
    simp [prob_eq_card_div, h₁, Nat.choose_eq_zero_of_lt h]

/-- (2) (48)/(49) 点 P が 3 回目の試行後に y 軸上にある確率は 3/8。 -/
theorem part2 : prob 3 (fun ω ↦ pos ω 3 ∈ yAxis) = 3 / 8 := by
  -- y 軸上にあるのは，(C) がちょうど 1 回起こるとき
  have h : (fun ω : Fin 3 → Coin × Coin ↦ pos ω 3 ∈ yAxis) = fun ω ↦ count ω 2 = 1 := by
    ext ω
    have hn := count_add ω
    rw [pos_mem_yAxis_iff]
    omega
  rw [h, prob_count_two_eq, Nat.choose_one_right]
  norm_num

/-- 5 回目の試行後に点 P が x 軸上にあるのは，(A)，(B)，(C) の回数が (0, 0, 5)，(1, 1, 3)，(2, 2, 1)
のいずれかであるとき。 -/
theorem pos_five_mem_xAxis_iff (ω : Fin 5 → Coin × Coin) :
    pos ω 5 ∈ xAxis ↔ count ω = ![0, 0, 5] ∨ count ω = ![1, 1, 3] ∨ count ω = ![2, 2, 1] := by
  have hn := count_add ω
  rw [pos_mem_xAxis_iff, eq_vec_iff, eq_vec_iff, eq_vec_iff]
  omega

/-- (3) (50)(51)/(52)(53)(54) 点 P が 5 回目の試行後に x 軸上にある確率は 63/256。 -/
theorem part3 : prob 5 (fun ω ↦ pos ω 5 ∈ xAxis) = 63 / 256 := by
  rw [prob_eq_sum _ {![0, 0, 5], ![1, 1, 3], ![2, 2, 1]}
    (fun ω ↦ by simpa using pos_five_mem_xAxis_iff ω) (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton,
    show Nat.multinomial univ ![0, 0, 5] = 1 by decide,
    show Nat.multinomial univ ![1, 1, 3] = 20 by decide,
    show Nat.multinomial univ ![2, 2, 1] = 30 by decide]
  simp
  norm_num

/-- m + k 回の試行のうち最初の m 回の結果。 -/
def init {m k : ℕ} (ω : Fin (m + k) → Coin × Coin) : Fin m → Coin × Coin :=
  fun i ↦ ω (Fin.castAdd k i)

/-- m + k 回の試行のうち残りの k 回の結果。 -/
def rest {m k : ℕ} (ω : Fin (m + k) → Coin × Coin) : Fin k → Coin × Coin :=
  fun i ↦ ω (Fin.natAdd m i)

/-- m + k 回の試行の結果の列は，最初の m 回の結果の列に残りの k 回の結果の列を続けたもの。 -/
theorem ofFn_eq_append {m k : ℕ} (ω : Fin (m + k) → Coin × Coin) :
    List.ofFn ω = List.ofFn (init ω) ++ List.ofFn (rest ω) := by
  rw [← List.ofFn_fin_append]
  exact congrArg _ (Fin.append_castAdd_natAdd (f := ω)).symm

/-- m 回目の試行後の点 P の位置は，最初の m 回の結果だけで決まる。 -/
theorem pos_init {m k : ℕ} (ω : Fin (m + k) → Coin × Coin) : pos ω m = pos (init ω) m := by
  rw [pos, pos, ofFn_eq_append, List.take_left' (by simp), List.take_of_length_le (by simp)]

/-- (A)，(B)，(C) の回数は，最初の m 回での回数と残りの k 回での回数の和。 -/
theorem count_init_add_rest {m k : ℕ} (ω : Fin (m + k) → Coin × Coin) (j : Fin 3) :
    count ω j = count (init ω) j + count (rest ω) j := by
  simp only [count, card_filter, Fin.sum_univ_add]
  rfl

/-- 最初の m 回の試行と残りの k 回の試行は独立：それぞれだけで決まる事象 E₁，E₂ がともに起こる確率は，
それぞれの確率の積。 -/
theorem prob_init_and_rest {m k : ℕ} (E₁ : (Fin m → Coin × Coin) → Prop)
    (E₂ : (Fin k → Coin × Coin) → Prop) :
    prob (m + k) (fun ω ↦ E₁ (init ω) ∧ E₂ (rest ω)) = prob m E₁ * prob k E₂ := by
  classical
  have h : #{x : (Fin m → Coin × Coin) × (Fin k → Coin × Coin) | E₁ x.1 ∧ E₂ x.2} =
      #{ω : Fin (m + k) → Coin × Coin | E₁ (init ω) ∧ E₂ (rest ω)} :=
    card_equiv (Fin.appendEquiv m k) fun x ↦ by
      have h₁ : init (Fin.append x.1 x.2) = x.1 := funext (Fin.append_left _ _)
      have h₂ : rest (Fin.append x.1 x.2) = x.2 := funext (Fin.append_right _ _)
      simp [Fin.appendEquiv, h₁, h₂]
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, ← h, ← univ_product_univ,
    filter_product, card_product, pow_add,
    Nat.cast_mul, mul_div_mul_comm]

/-- 互いに排反な事象の少なくとも一方が起こる確率は，確率の和。 -/
theorem prob_or {n : ℕ} (E F : (Fin n → Coin × Coin) → Prop) (h : ∀ ω, E ω → ¬F ω) :
    prob n (fun ω ↦ E ω ∨ F ω) = prob n E + prob n F := by
  classical
  rw [prob_eq_card_div, prob_eq_card_div, prob_eq_card_div, filter_or,
    card_union_of_disjoint (disjoint_filter.2 fun ω _ ↦ h ω),
    Nat.cast_add, add_div]

/-- 必ず起こる事象の確率は 1。 -/
theorem prob_true (n : ℕ) : prob n (fun _ ↦ True) = 1 := by
  simp [prob, Fintype.card_prod, show Fintype.card Coin = 2 from rfl]

/-- n 回目の試行後に点 P が円 x² + y² = 4 上にあるのは，(a + b - 2c)² + 3(a - b)² = 4 のとき。 -/
theorem pos_mem_circle_iff {n : ℕ} (ω : Fin n → Coin × Coin) :
    pos ω n ∈ circle ↔ ((count ω 0 : ℤ) + count ω 1 - 2 * count ω 2) ^ 2 +
      3 * ((count ω 0 : ℤ) - count ω 1) ^ 2 = 4 := by
  simp only [pos_self, circle, Set.mem_ofPred_eq, mul_pow]
  rw [Real.sq_sqrt (by norm_num), ← Int.cast_inj (α := ℝ)]
  push_cast
  rfl

/-- 5 回目の試行後に x 軸上，8 回目の試行後に円 x² + y² = 4 上にあるのは，(A)，(B)，(C) の回数が
次のいずれかになるとき。
- 最初の 5 回で (1, 1, 3)，残りの 3 回で (2, 1, 0) か (1, 2, 0)。
- 最初の 5 回で (2, 2, 1)，残りの 3 回で (1, 1, 1) か (1, 0, 2) か (0, 1, 2)。 -/
theorem xAxis_and_circle_iff (ω : Fin (5 + 3) → Coin × Coin) :
    pos ω 5 ∈ xAxis ∧ pos ω 8 ∈ circle ↔
      (count (init ω) = ![1, 1, 3] ∧
        count (rest ω) ∈ ({![2, 1, 0], ![1, 2, 0]} : Finset (Fin 3 → ℕ))) ∨
      (count (init ω) = ![2, 2, 1] ∧
        count (rest ω) ∈ ({![1, 1, 1], ![1, 0, 2], ![0, 1, 2]} : Finset (Fin 3 → ℕ))) := by
  have hc : pos ω 8 ∈ circle ↔ _ := pos_mem_circle_iff ω
  have hn := count_add (rest ω)
  rw [hc, pos_init, pos_five_mem_xAxis_iff]
  simp only [count_init_add_rest, mem_insert, mem_singleton, eq_vec_iff]
  generalize count (init ω) 0 = a, count (init ω) 1 = b, count (init ω) 2 = c
  generalize count (rest ω) 0 = x, count (rest ω) 1 = y, count (rest ω) 2 = z at *
  obtain rfl : z = 3 - x - y := by omega
  have hx : x ≤ 3 := by omega
  have hy : y ≤ 3 - x := by omega
  constructor
  · rintro ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩, h⟩ <;>
      interval_cases x <;> interval_cases y <;> simp_all
  · rintro (⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩ |
      ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩) <;> simp

/-- 5 回目の試行後に x 軸上，8 回目の試行後に円 x² + y² = 4 上にある確率は 195/2¹²。 -/
theorem prob_xAxis_and_circle :
    prob 8 (fun ω ↦ pos ω 5 ∈ xAxis ∧ pos ω 8 ∈ circle) = 195 / 2 ^ 12 := by
  have h : (fun ω : Fin (5 + 3) → Coin × Coin ↦ pos ω 5 ∈ xAxis ∧ pos ω 8 ∈ circle) = _ :=
    funext fun ω ↦ propext (xAxis_and_circle_iff ω)
  have h₁ : prob 5 (fun ω ↦ count ω = ![1, 1, 3]) = 5 / 32 := by
    rw [prob_eq_sum _ {![1, 1, 3]} (fun ω ↦ by simp) (by decide), sum_singleton,
      show Nat.multinomial univ ![1, 1, 3] = 20 by decide]
    simp
    norm_num
  have h₂ : prob 5 (fun ω ↦ count ω = ![2, 2, 1]) = 15 / 256 := by
    rw [prob_eq_sum _ {![2, 2, 1]} (fun ω ↦ by simp) (by decide), sum_singleton,
      show Nat.multinomial univ ![2, 2, 1] = 30 by decide]
    simp
    norm_num
  have h₃ : prob 3 (fun ω ↦ count ω ∈ ({![2, 1, 0], ![1, 2, 0]} : Finset (Fin 3 → ℕ))) =
      3 / 32 := by
    rw [prob_eq_sum _ _ (fun ω ↦ Iff.rfl) (by decide), sum_insert (by decide), sum_singleton,
      show Nat.multinomial univ ![2, 1, 0] = 3 by decide,
      show Nat.multinomial univ ![1, 2, 0] = 3 by decide]
    simp
    norm_num
  have h₄ : prob 3 (fun ω ↦
      count ω ∈ ({![1, 1, 1], ![1, 0, 2], ![0, 1, 2]} : Finset (Fin 3 → ℕ))) = 9 / 16 := by
    rw [prob_eq_sum _ _ (fun ω ↦ Iff.rfl) (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton,
      show Nat.multinomial univ ![1, 1, 1] = 6 by decide,
      show Nat.multinomial univ ![1, 0, 2] = 3 by decide,
      show Nat.multinomial univ ![0, 1, 2] = 3 by decide]
    simp
    norm_num
  change prob (5 + 3) _ = _
  rw [h, prob_or _ _ fun ω h₁ h₂ ↦ absurd (h₁.1.symm.trans h₂.1) (by decide),
    prob_init_and_rest (fun ω ↦ count ω = ![1, 1, 3]) fun ω ↦ count ω ∈ _,
    prob_init_and_rest (fun ω ↦ count ω = ![2, 2, 1]) fun ω ↦ count ω ∈ _, h₁, h₂, h₃, h₄]
  norm_num

/-- 8 回の試行で，5 回目の試行後に x 軸上にある確率は (3) の 63/256。 -/
theorem prob_eight_xAxis : prob 8 (fun ω ↦ pos ω 5 ∈ xAxis) = 63 / 256 := by
  have h : (fun ω : Fin (5 + 3) → Coin × Coin ↦ pos ω 5 ∈ xAxis) =
      fun ω ↦ pos (init ω) 5 ∈ xAxis ∧ True := by
    ext ω
    rw [pos_init, and_true]
  change prob (5 + 3) _ = _
  rw [h, prob_init_and_rest (fun ω ↦ pos ω 5 ∈ xAxis) fun _ ↦ True, prob_true, part3, mul_one]

/-- (4) (55)(56)/(57)(58)(59) 点 P が 5 回目の試行後に x 軸上にあるとき，8 回目の試行後に円
x² + y² = 4 上にある条件付き確率は 65/336。 -/
theorem part4 : condProb = 65 / 336 := by
  rw [condProb, prob_xAxis_and_circle, prob_eight_xAxis]
  norm_num

namespace Alt.HeadCount

/-- n 回の試行の結果の列を，1 枚目の硬貨の n 回の表裏のあとに 2 枚目の硬貨の n 回の表裏を並べた，
硬貨 2n 枚の表裏の列とみる 1 対 1 対応。 -/
def coinsEquiv (n : ℕ) : (Fin n → Coin × Coin) ≃ (Fin (n + n) → Coin) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Coin) fun _ ↦ Coin).trans (Fin.appendEquiv n n)

/-- 硬貨 2n 枚のうち表の枚数を h とすると，h + b = n + a（(A) では 2 枚，(C) では 1 枚が表だから
h = 2a + c，また n = a + b + c）。 -/
theorem card_heads_add {n : ℕ} (ω : Fin n → Coin × Coin) :
    #{i | coinsEquiv n ω i = .heads} + count ω 1 = n + count ω 0 := by
  have h : #{i | coinsEquiv n ω i = .heads} =
      #{i | (ω i).1 = .heads} + #{i | (ω i).2 = .heads} := by
    have h₁ (i : Fin n) : coinsEquiv n ω (Fin.castAdd n i) = (ω i).1 := Fin.append_left _ _ i
    have h₂ (i : Fin n) : coinsEquiv n ω (Fin.natAdd n i) = (ω i).2 := Fin.append_right _ _ i
    simp only [card_filter, Fin.sum_univ_add, h₁, h₂]
  have hn : ∑ _i : Fin n, 1 = n := by simp
  rw [h]
  refine Eq.trans ?_ (congrArg (· + count ω 0) hn)
  simp only [count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases ω i with ⟨_ | _, _ | _⟩ <;> simp [kind]

/-- (3) 別解（硬貨 10 枚の表の枚数）：点 P が 5 回目の試行後に x 軸上にある確率は 63/256。 -/
theorem part3 : prob 5 (fun ω ↦ pos ω 5 ∈ xAxis) = 63 / 256 := by
  classical
  -- x 軸上にあるのは a = b，すなわち硬貨 10 枚のうちちょうど 5 枚が表のときで，₁₀C₅ = 252 通り
  have h : #{ω : Fin 5 → Coin × Coin | pos ω 5 ∈ xAxis} =
      #{s : Fin (5 + 5) → Coin | #{i | s i = .heads} = 5} :=
    card_equiv (coinsEquiv 5) fun ω ↦ by
      have := card_heads_add ω
      simp only [mem_filter, mem_univ, true_and, pos_mem_xAxis_iff]
      omega
  have h₁ := NyushiMath.card_card_filter_eq (n := 5 + 5) (fun d : Coin ↦ d = .heads) 5
  rw [show #{d : Coin | d = .heads} = 1 by decide, show #{d : Coin | ¬d = .heads} = 1 by decide,
    show Nat.choose (5 + 5) 5 = 252 by decide] at h₁
  rw [prob_eq_card_div, h, h₁]
  norm_num

end Alt.HeadCount

end NyushiMath.Keio.Y2025.Economics.Problem03
