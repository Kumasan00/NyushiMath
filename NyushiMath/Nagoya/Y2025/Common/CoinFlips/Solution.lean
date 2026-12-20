module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# マス目のコインの裏返し（名古屋大学 2025年度入試 理系 第4問・文系 第3問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Common/CoinFlips/README.md)

コインはそれが置かれたマス目 (i, j) : `Fin 2 × Fin 3`（i 行 j 列，上段が i = 0，左端が j = 0）で
表す。
コインの向きは表を `true`，裏を `false` とする。

n 回の操作で選ぶコインの列を `ω : Fin n → Coin` で表す（`ω k` は k + 1 回目に選ぶコイン）。
6ⁿ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Common.CoinFlips

open Finset

/-- コイン（が置かれたマス目）：i 行 j 列のマス目 (i, j)。 -/
abbrev Coin := Fin 2 × Fin 3

/-- コイン ①：上段の左。 -/
def c₁ : Coin := (0, 0)

/-- コイン ②：上段の中央。 -/
def c₂ : Coin := (0, 1)

/-- コイン ③：上段の右。 -/
def c₃ : Coin := (0, 2)

/-- コイン ④：下段の左。 -/
def c₄ : Coin := (1, 0)

/-- コイン ⑤：下段の中央。 -/
def c₅ : Coin := (1, 1)

/-- コイン ⑥：下段の右。 -/
def c₆ : Coin := (1, 2)

/-- マス目 c と d は辺を共有して隣接する：行の差と列の差の絶対値の和が 1。 -/
def Adj (c d : Coin) : Prop :=
  |((c.1 : ℕ) : ℤ) - (d.1 : ℕ)| + |((c.2 : ℕ) : ℤ) - (d.2 : ℕ)| = 1

instance : DecidableRel Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

/-- コイン c を選ぶ操作：c のあるマス目と隣接するマス目のコインを裏返し，ほかのコインは
そのままにする。 -/
def operate (c : Coin) (s : Coin → Bool) : Coin → Bool :=
  fun d ↦ if Adj c d then !s d else s d

/-- 最初はすべてのコインが表向きで，コインの列 cs の順に操作を行った後の向き。 -/
def state (cs : List Coin) : Coin → Bool :=
  cs.foldl (fun s c ↦ operate c s) fun _ ↦ true

/-- 選び方 ω で n 回目の操作終了時点ですべてのコインが裏向きである。 -/
def AllTails {n : ℕ} (ω : Fin n → Coin) : Prop :=
  ∀ d, state (List.ofFn ω) d = false

instance {n : ℕ} : DecidablePred (AllTails (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- p_n：n 回の選び方 ω（6ⁿ 通り，同様に確からしい）のうち，n 回目の操作終了時点ですべての
コインが裏向きであるものの割合。 -/
def p (n : ℕ) : ℚ := (#{ω : Fin n → Coin | AllTails ω} : ℚ) / 6 ^ n

/-- 選び方 ω で n 回目の操作終了時点までにコイン c が選ばれた回数。 -/
def timesChosen {n : ℕ} (ω : Fin n → Coin) (c : Coin) : ℕ := #{k | ω k = c}

/-- (2) の対象：コインをグループ A, B に分ける分け方 (A, B) のうち，すべての正の整数 n と
選び方 ω について「n 回目の操作終了時点ですべてのコインが裏向き」であるための必要十分条件が
「A に属する各コインはそれぞれ奇数回選ばれ，B に属する各コインはそれぞれ偶数回選ばれる」
であるもの。 -/
def groupings : Set (Finset Coin × Finset Coin) :=
  {G | Disjoint G.1 G.2 ∧ G.1 ∪ G.2 = univ ∧
    ∀ n, 1 ≤ n → ∀ ω : Fin n → Coin, AllTails ω ↔
      (∀ c ∈ G.1, Odd (timesChosen ω c)) ∧ ∀ c ∈ G.2, Even (timesChosen ω c)}

/-- 問題文の例：① を選べば ②，④ を裏返す。 -/
theorem adj_one : univ.filter (Adj c₁) = {c₂, c₄} := by decide

/-- 問題文の例：② を選べば ①，③，⑤ を裏返す。 -/
theorem adj_two : univ.filter (Adj c₂) = {c₁, c₃, c₅} := by decide

/-- 選んだコインはそのままにする（自分自身とは隣接しない）。 -/
theorem not_adj_self (c : Coin) : ¬Adj c c := by decide +revert

/-- 操作を続けて行うと，コイン d は，d と隣接するコインが選ばれるたびに裏返る：向き s₀ から
列 cs の順に操作した後の d の向きは，s₀ d を「d と隣接するコインが選ばれた回数が奇数か」だけ
反転したもの。 -/
theorem foldl_operate_apply (cs : List Coin) (s₀ : Coin → Bool) (d : Coin) :
    cs.foldl (fun s c ↦ operate c s) s₀ d = (s₀ d ^^ decide (Odd (cs.countP (Adj · d)))) := by
  induction cs generalizing s₀ with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    by_cases h : Adj c d <;> by_cases ho : Odd (cs.countP (Adj · d)) <;>
      simp [operate, h, ho, Nat.odd_add_one]

/-- 選び方 ω で n 回目の操作終了時点でコイン d が裏向きであるのは，d と隣接するコインが
選ばれた回数の合計が奇数のとき。 -/
theorem state_ofFn_eq_false_iff {n : ℕ} (ω : Fin n → Coin) (d : Coin) :
    state (List.ofFn ω) d = false ↔
      Odd (∑ c ∈ univ.filter (Adj · d), timesChosen ω c) := by
  rw [state, foldl_operate_apply, List.countP_ofFn,
    card_eq_sum_card_fiberwise (f := ω) (t := univ.filter (Adj · d))
      (fun _ h ↦ by simpa using h)]
  simp only [timesChosen, Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq]
  refine Iff.of_eq (congrArg _ (sum_congr rfl fun c hc ↦ congrArg _ ?_))
  ext k
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact ⟨And.right, fun h ↦ ⟨h ▸ hc, h⟩⟩


/-- コインは ①，…，⑥ の6枚。 -/
theorem forall_coin {P : Coin → Prop} :
    (∀ d, P d) ↔ P c₁ ∧ P c₂ ∧ P c₃ ∧ P c₄ ∧ P c₅ ∧ P c₆ := by
  refine ⟨fun h ↦ ⟨h _, h _, h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ⟨i, j⟩
  fin_cases i <;> fin_cases j
  exacts [h₁, h₂, h₃, h₄, h₅, h₆]

/-- 各コインと隣接するコイン：① には ②，④，② には ①，③，⑤，③ には ②，⑥，④ には ①，⑤，
⑤ には ②，④，⑥，⑥ には ③，⑤ が隣接する。 -/
theorem filter_adj :
    univ.filter (Adj · c₁) = {c₂, c₄} ∧ univ.filter (Adj · c₂) = {c₁, c₃, c₅} ∧
      univ.filter (Adj · c₃) = {c₂, c₆} ∧ univ.filter (Adj · c₄) = {c₁, c₅} ∧
      univ.filter (Adj · c₅) = {c₂, c₄, c₆} ∧ univ.filter (Adj · c₆) = {c₃, c₅} := by
  decide

/-- 各コインについて「隣接するコインが選ばれた回数の合計が奇数」という連立条件が成り立つのは，
②，⑤ の回数が奇数で，①，③，④，⑥ の回数が偶数のとき。 -/
theorem forall_odd_sum_adj_iff (x : Coin → ℕ) :
    (∀ d, Odd (∑ c ∈ univ.filter (Adj · d), x c)) ↔
      (∀ c ∈ ({c₂, c₅} : Finset Coin), Odd (x c)) ∧
        ∀ c ∈ ({c₁, c₃, c₄, c₆} : Finset Coin), Even (x c) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := filter_adj
  rw [forall_coin, e₁, e₂, e₃, e₄, e₅, e₆]
  simp (disch := decide) only [sum_insert, sum_singleton, forall_mem_insert, mem_singleton,
    forall_eq, Nat.odd_iff, Nat.even_iff]
  omega


/-- n 回目の操作終了時点ですべてのコインが裏向きであるのは，②，⑤ がそれぞれ奇数回選ばれ，
①，③，④，⑥ がそれぞれ偶数回選ばれるとき。 -/
theorem allTails_iff {n : ℕ} (ω : Fin n → Coin) :
    AllTails ω ↔ (∀ c ∈ ({c₂, c₅} : Finset Coin), Odd (timesChosen ω c)) ∧
      ∀ c ∈ ({c₁, c₃, c₄, c₆} : Finset Coin), Even (timesChosen ω c) := by
  simp only [AllTails, state_ofFn_eq_false_iff]
  exact forall_odd_sum_adj_iff _

/-- 2回の操作ですべてのコインが裏向きになるのは，②，⑤ を1回ずつ選ぶとき。 -/
theorem allTails_two_iff (ω : Fin 2 → Coin) : AllTails ω ↔ ω = ![c₂, c₅] ∨ ω = ![c₅, c₂] := by
  revert ω
  decide +kernel

/-- 2回の選び方のうち，すべてのコインが裏向きになるものは2通り。 -/
theorem card_allTails_two : #{ω : Fin 2 → Coin | AllTails ω} = 2 := by
  rw [filter_congr fun ω _ ↦ allTails_two_iff ω, filter_or, filter_eq', filter_eq']
  simp only [mem_univ, ↓reduceIte, ← insert_eq]
  exact card_pair (by decide)

/-- (1) p₂ = 1/18。 -/
theorem part1 : p 2 = 1 / 18 := by
  rw [p, card_allTails_two]
  norm_num

/-- ②，⑤ を1回ずつ選ぶと，② と ⑤ だけが奇数回選ばれている。 -/
theorem odd_timesChosen_two_five (c : Coin) :
    Odd (timesChosen ![c₂, c₅] c) ↔ c ∈ ({c₂, c₅} : Finset Coin) := by
  revert c
  decide

/-- (2) A = {②, ⑤}，B = {①, ③, ④, ⑥} と分ければよい。 -/
theorem part2 : groupings = {({c₂, c₅}, {c₁, c₃, c₄, c₆})} := by
  ext ⟨A, B⟩
  simp only [groupings, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hAB, hU, h⟩
    obtain ⟨hA, hB⟩ := (h 2 (by norm_num) ![c₂, c₅]).1 ((allTails_two_iff _).2 (.inl rfl))
    have hmem (c : Coin) : c ∈ A ∨ c ∈ B := by
      rw [← mem_union, hU]
      exact mem_univ c
    have hA' (c : Coin) : c ∈ A ↔ c ∈ ({c₂, c₅} : Finset Coin) := by
      rw [← odd_timesChosen_two_five]
      refine ⟨hA c, fun hc ↦ (hmem c).resolve_right fun hcB ↦ ?_⟩
      exact Nat.not_even_iff_odd.2 hc (hB c hcB)
    refine ⟨Finset.ext hA', Finset.ext fun c ↦ ?_⟩
    have : c ∈ B ↔ c ∉ A := ⟨fun hc hcA ↦ disjoint_left.1 hAB hcA hc, (hmem c).resolve_left⟩
    rw [this, hA']
    clear this
    revert c
    decide
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, by decide, fun n _ ω ↦ allTails_iff ω⟩

/-- s に属するコインが選ばれた回数の合計は，s に属するコインを選んだ回の数。 -/
theorem sum_timesChosen_eq_card {n : ℕ} (ω : Fin n → Coin) (s : Finset Coin) :
    ∑ c ∈ s, timesChosen ω c = #{k | ω k ∈ s} :=
  sum_card_fiberwise_eq_card_filter _ _ _

/-- s に属するコインが選ばれた回数の合計が n であるのは，毎回 s に属するコインを選ぶとき。 -/
theorem sum_timesChosen_eq_iff {n : ℕ} (ω : Fin n → Coin) (s : Finset Coin) :
    ∑ c ∈ s, timesChosen ω c = n ↔ ∀ k, ω k ∈ s := by
  rw [sum_timesChosen_eq_card]
  simpa using card_filter_eq_iff (s := univ) (p := fun k ↦ ω k ∈ s)

/-- 各コインが選ばれた回数の合計は n。 -/
theorem sum_timesChosen {n : ℕ} (ω : Fin n → Coin) :
    timesChosen ω c₁ + timesChosen ω c₂ + timesChosen ω c₃ + timesChosen ω c₄ +
      timesChosen ω c₅ + timesChosen ω c₆ = n := by
  have h := (sum_timesChosen_eq_iff ω univ).2 fun k ↦ mem_univ _
  have hu : (univ : Finset Coin) = {c₁, c₂, c₃, c₄, c₅, c₆} := by decide
  rw [hu] at h
  simp (disch := decide) only [sum_insert, sum_singleton] at h
  omega

/-- 4回の操作ですべてのコインが裏向きになるのは，② を3回・⑤ を1回選ぶとき，② を1回・⑤ を
3回選ぶとき，②，⑤ を1回ずつ・①，③，④，⑥ のどれか1つを2回選ぶときのいずれか。 -/
theorem allTails_four_iff (ω : Fin 4 → Coin) :
    AllTails ω ↔ (timesChosen ω c₂ = 3 ∧ timesChosen ω c₅ = 1) ∨
      (timesChosen ω c₂ = 1 ∧ timesChosen ω c₅ = 3) ∨
      ∃ c ∈ ({c₁, c₃, c₄, c₆} : Finset Coin),
        timesChosen ω c₂ = 1 ∧ timesChosen ω c₅ = 1 ∧ timesChosen ω c = 2 := by
  have h := sum_timesChosen ω
  rw [allTails_iff]
  simp only [forall_mem_insert, mem_singleton, forall_eq, exists_mem_insert, exists_eq_left,
    Nat.odd_iff, Nat.even_iff]
  omega

/-- 4回の選び方のうち，各コインを選ぶ回数を k で指定したもの（k の合計は 4）は，同じものを含む
順列の数 4! / ∏ (k c)! 通り。 -/
theorem card_timesChosen_four (k : Coin → ℕ) (hk : ∑ c, k c = 4) (P : (Fin 4 → Coin) → Prop)
    [DecidablePred P] (hP : ∀ ω, P ω ↔ ∀ c, timesChosen ω c = k c) :
    #{ω | P ω} = Nat.multinomial univ k := by
  rw [filter_congr fun ω _ ↦ hP ω]
  exact NyushiMath.card_eq_multinomial 4 k hk

/-- 4回の選び方のうち，すべてのコインが裏向きになるものは56通り：② と ⑤ の一方を3回，他方を
1回選ぶ 2 × 4!/3! = 8 通りと，②，⑤ を1回ずつ，①，③，④，⑥ のどれか1つを2回選ぶ
4 × 4!/2! = 48 通り。 -/
theorem card_allTails_four : #{ω : Fin 4 → Coin | AllTails ω} = 56 := by
  have h₁ : #{ω : Fin 4 → Coin | timesChosen ω c₂ = 3 ∧ timesChosen ω c₅ = 1} = 4 := by
    refine (card_timesChosen_four (fun c ↦ if c = c₂ then 3 else if c = c₅ then 1 else 0)
      (by decide +kernel) _ fun ω ↦ ?_).trans (by decide +kernel)
    have := sum_timesChosen ω
    rw [forall_coin]
    simp +decide only [ite_true, ite_false]
    omega
  have h₂ : #{ω : Fin 4 → Coin | timesChosen ω c₂ = 1 ∧ timesChosen ω c₅ = 3} = 4 := by
    refine (card_timesChosen_four (fun c ↦ if c = c₂ then 1 else if c = c₅ then 3 else 0)
      (by decide +kernel) _ fun ω ↦ ?_).trans (by decide +kernel)
    have := sum_timesChosen ω
    rw [forall_coin]
    simp +decide only [ite_true, ite_false]
    omega
  have h₃ : ∀ c ∈ ({c₁, c₃, c₄, c₆} : Finset Coin), #{ω : Fin 4 → Coin |
      timesChosen ω c₂ = 1 ∧ timesChosen ω c₅ = 1 ∧ timesChosen ω c = 2} = 12 := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    refine (card_timesChosen_four
      (fun d ↦ if d = c₂ ∨ d = c₅ then 1 else if d = c then 2 else 0) ?_ _ fun ω ↦ ?_).trans ?_
    · rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel
    · have := sum_timesChosen ω
      rw [forall_coin]
      rcases hc with rfl | rfl | rfl | rfl <;> simp +decide only [ite_true, ite_false] <;> omega
    · rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel
  have hbiUnion : ({ω : Fin 4 → Coin | ∃ c ∈ ({c₁, c₃, c₄, c₆} : Finset Coin),
      timesChosen ω c₂ = 1 ∧ timesChosen ω c₅ = 1 ∧ timesChosen ω c = 2} : Finset _) =
      ({c₁, c₃, c₄, c₆} : Finset Coin).biUnion fun c ↦
        {ω | timesChosen ω c₂ = 1 ∧ timesChosen ω c₅ = 1 ∧ timesChosen ω c = 2} := by
    ext ω
    simp
  rw [filter_congr fun ω _ ↦ allTails_four_iff ω, filter_or,
    card_union_of_disjoint (disjoint_filter.2 fun ω _ h h' ↦ by
      rcases h' with h' | ⟨c, -, h'⟩ <;> omega),
    filter_or, card_union_of_disjoint (disjoint_filter.2 fun ω _ h h' ↦ by
      obtain ⟨c, -, h'⟩ := h'
      omega),
    h₁, h₂, hbiUnion, card_biUnion, sum_congr rfl h₃]
  · rfl
  · intro c hc d hd hcd
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hd
    refine disjoint_filter.2 fun ω _ h h' ↦ ?_
    have := sum_timesChosen ω
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      first | exact hcd rfl | omega

/-- (3) p₄ = 7/162。 -/
theorem part3 : p 4 = 7 / 162 := by
  rw [p, card_allTails_four]
  norm_num

namespace Alt.FlipCount

/-- 選び方 ω で n 回目の操作終了時点までにコイン d が裏返った回数：d と隣接するコインが
選ばれた回の数。 -/
def flips {n : ℕ} (ω : Fin n → Coin) (d : Coin) : ℕ := #{k | Adj (ω k) d}

/-- n 回目の操作終了時点ですべてのコインが裏向きであるのは，各コインがそれぞれ奇数回
裏返ったとき。 -/
theorem allTails_iff_odd_flips {n : ℕ} (ω : Fin n → Coin) :
    AllTails ω ↔ ∀ d, Odd (flips ω d) := by
  refine forall_congr' fun d ↦ ?_
  rw [state, foldl_operate_apply, List.countP_ofFn, flips]
  simp

/-- 1回の操作で裏返る枚数：①，③，④，⑥ を選ぶと2枚，②，⑤ を選ぶと3枚。 -/
theorem card_filter_adj (c : Coin) :
    #(univ.filter (Adj c)) = if c = c₂ ∨ c = c₅ then 3 else 2 := by
  revert c
  decide

/-- 裏返った回数の合計は，各回の操作で裏返る枚数の合計。 -/
theorem sum_flips {n : ℕ} (ω : Fin n → Coin) :
    ∑ d, flips ω d = ∑ k, #(univ.filter (Adj (ω k))) := by
  simp only [flips, card_filter]
  exact sum_comm

/-- 2回の操作でコイン d が裏返った回数は，1回目，2回目に選んだコインのうち d と隣接するものの
数。 -/
theorem flips_two (ω : Fin 2 → Coin) (d : Coin) :
    flips ω d = (if Adj (ω 0) d then 1 else 0) + if Adj (ω 1) d then 1 else 0 := by
  rw [flips, card_filter, Fin.sum_univ_two]

/-- 2回の操作ですべてのコインが裏向きになるなら，裏返る枚数の合計は 6 以下なので，2回とも
② か ⑤ を選び，各コインはちょうど1回ずつ裏返る。 -/
theorem allTails_two_imp {ω : Fin 2 → Coin} (h : AllTails ω) :
    (∀ k, ω k = c₂ ∨ ω k = c₅) ∧ ∀ d, flips ω d = 1 := by
  rw [allTails_iff_odd_flips] at h
  have hsum := sum_flips ω
  rw [Fin.sum_univ_two, card_filter_adj, card_filter_adj] at hsum
  have h6 : ∑ _d : Coin, 1 = 6 := by simp
  have hle : ∀ d ∈ (univ : Finset Coin), 1 ≤ flips ω d := fun d _ ↦ (h d).pos
  have hge : ∑ d, flips ω d ≤ ∑ _d : Coin, 1 := by
    rw [h6, hsum]
    split_ifs <;> omega
  have heq : ∑ _d : Coin, 1 = ∑ d, flips ω d := le_antisymm (sum_le_sum hle) hge
  refine ⟨fun k ↦ ?_, fun d ↦ ((sum_eq_sum_iff_of_le hle).1 heq d (mem_univ d)).symm⟩
  rw [h6, hsum] at heq
  fin_cases k <;> split_ifs at heq with h₀ h₁ <;> first | omega | assumption

/-- 同じコインを2回選ぶと，そのコインと隣接するコインは2回裏返る。 -/
theorem flips_of_eq {ω : Fin 2 → Coin} (h : ω 0 = ω 1) {d : Coin} (hd : Adj (ω 0) d) :
    flips ω d = 2 := by
  rw [flips_two, ← h]
  simp [hd]

/-- 2回の操作ですべてのコインが裏向きになるのは，②，⑤ を1回ずつ選ぶとき：2回とも ② か ⑤ で，
同じものを2回選ぶと隣接するコインが2回裏返るので不適。 -/
theorem allTails_two_iff (ω : Fin 2 → Coin) : AllTails ω ↔ ω = ![c₂, c₅] ∨ ω = ![c₅, c₂] := by
  constructor
  · intro h
    obtain ⟨hc, h1⟩ := allTails_two_imp h
    have hne : ω 0 ≠ ω 1 := fun he ↦ by
      have hd : ∃ d, Adj (ω 0) d := by
        rcases hc 0 with h0 | h0 <;> rw [h0] <;> decide
      obtain ⟨d, hd⟩ := hd
      have := (h1 d).symm.trans (flips_of_eq he hd)
      omega
    rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1' | h1'
    · exact absurd (h0.trans h1'.symm) hne
    · exact .inl (funext fun k ↦ by fin_cases k <;> simp [h0, h1'])
    · exact .inr (funext fun k ↦ by fin_cases k <;> simp [h0, h1'])
    · exact absurd (h0.trans h1'.symm) hne
  · rintro (rfl | rfl) <;> decide

/-- 2回の選び方のうち，すべてのコインが裏向きになるものは2通り。 -/
theorem card_allTails_two : #{ω : Fin 2 → Coin | AllTails ω} = 2 := by
  rw [filter_congr fun ω _ ↦ allTails_two_iff ω, filter_or, filter_eq', filter_eq']
  simp only [mem_univ, ↓reduceIte, ← insert_eq]
  exact card_pair (by decide)

/-- (1) 別解（裏返る枚数）：p₂ = 1/18。 -/
theorem part1 : p 2 = 1 / 18 := by
  rw [p, card_allTails_two]
  norm_num

end Alt.FlipCount

end NyushiMath.Nagoya.Y2025.Common.CoinFlips
