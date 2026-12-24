module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 商学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Commerce/Problem04/README.md)

カードは書かれた数（差をとるので整数 ℤ とする）で表し，4 人の引いた結果を，A，B，C，D が引いた
カードの数の組 `(a, b, c, d)` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Commerce.Problem04

open Finset

/-- 1 から 8 までの整数を 1 つずつ書いた 8 枚のカード。 -/
def cards : Finset ℤ := Icc 1 8

/-- 箱 X に入っているカード：8 枚のうち奇数が書かれたもの。 -/
def boxX : Finset ℤ := {n ∈ cards | Odd n}

/-- 箱 Y に入っているカード：8 枚のうち偶数が書かれたもの。 -/
def boxY : Finset ℤ := {n ∈ cards | Even n}

/-- 起こりうる結果 (a, b, c, d) の全体：A，B がこの順に箱 X から，C，D がこの順に箱 Y からカードを
1 枚ずつ引く。引いたカードは箱に戻さないので，a ≠ b，c ≠ d。 -/
def outcomes : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (boxX ×ˢ boxX ×ˢ boxY ×ˢ boxY).filter fun (a, b, c, d) ↦ a ≠ b ∧ c ≠ d

/-- 事象 E の確率：起こりうる結果 (a, b, c, d)（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
def prob (E : ℤ → ℤ → ℤ → ℤ → Prop) [∀ a b c d, Decidable (E a b c d)] : ℚ :=
  #(outcomes.filter fun (a, b, c, d) ↦ E a b c d) / #outcomes

/-- (a, b, c, d) で定まる値 f の期待値：起こりうる結果（どれも同様に確からしい）すべてにわたる f の
平均。 -/
def expectation (f : ℤ → ℤ → ℤ → ℤ → ℤ) : ℚ :=
  (∑ ω ∈ outcomes, match ω with | (a, b, c, d) => (f a b c d : ℚ)) / #outcomes

/-- (iv) の事象 S：|a - c| = 1 である。 -/
def S (a _b c _d : ℤ) : Prop := |a - c| = 1

/-- (iv) の事象 T：|b - d| = 1 である。 -/
def T (_a b _c d : ℤ) : Prop := |b - d| = 1

instance (a b c d : ℤ) : Decidable (S a b c d) := inferInstanceAs (Decidable (|a - c| = 1))

instance (a b c d : ℤ) : Decidable (T a b c d) := inferInstanceAs (Decidable (|b - d| = 1))

/-- (iv) の対象：S が起こったときの T が起こる条件付き確率 P(S ∩ T) / P(S)。 -/
def condProb : ℚ := prob (fun a b c d ↦ S a b c d ∧ T a b c d) / prob S

/-- 箱 X のカードは 1，3，5，7。 -/
theorem boxX_eq : boxX = {1, 3, 5, 7} := by decide

/-- 箱 Y のカードは 2，4，6，8。 -/
theorem boxY_eq : boxY = {2, 4, 6, 8} := by decide

/-- 箱 X から異なる 2 枚を順に引く (a, b) は 4·3 = 12 通り。 -/
theorem card_offDiag_boxX : #boxX.offDiag = 12 := by
  rw [offDiag_card, boxX_eq]
  rfl

/-- 箱 Y から異なる 2 枚を順に引く (c, d) は 4·3 = 12 通り。 -/
theorem card_offDiag_boxY : #boxY.offDiag = 12 := by
  rw [offDiag_card, boxY_eq]
  rfl

/-- 結果は，(a, b) を決めてから (c, d) を決めると考えて数え上げられる。 -/
theorem sum_outcomes_ab {M : Type*} [AddCommMonoid M] (g : ℤ × ℤ × ℤ × ℤ → M) :
    ∑ ω ∈ outcomes, g ω =
      ∑ p ∈ boxX.offDiag, ∑ q ∈ boxY.offDiag, g (p.1, p.2, q.1, q.2) := by
  rw [← sum_product']
  refine sum_nbij' (fun ω ↦ ((ω.1, ω.2.1), (ω.2.2.1, ω.2.2.2)))
    (fun x ↦ (x.1.1, x.1.2, x.2.1, x.2.2)) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) <;>
  · intro x
    simp only [outcomes, mem_filter, mem_product, mem_offDiag]
    tauto

/-- 結果は，(a, c) を決めてから，箱 X，Y に残ったカードから (b, d) を決めると考えて数え上げられる。 -/
theorem sum_outcomes_ac {M : Type*} [AddCommMonoid M] (g : ℤ × ℤ × ℤ × ℤ → M) :
    ∑ ω ∈ outcomes, g ω =
      ∑ p ∈ boxX ×ˢ boxY, ∑ q ∈ boxX.erase p.1 ×ˢ boxY.erase p.2, g (p.1, q.1, p.2, q.2) := by
  rw [sum_sigma']
  refine sum_nbij' (fun ω ↦ ⟨(ω.1, ω.2.2.1), (ω.2.1, ω.2.2.2)⟩)
    (fun x ↦ (x.1.1, x.2.1, x.1.2, x.2.2)) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) <;>
  · intro x
    simp only [outcomes, mem_filter, mem_product, mem_sigma, mem_erase, ne_comm (a := x.1)]
    grind

/-- 起こりうる結果 (a, b, c, d) は全部で 4·3·4·3 = 144 通り。 -/
theorem card_outcomes : #outcomes = 144 := by
  rw [card_eq_sum_ones, sum_outcomes_ab]
  simp only [sum_const, card_offDiag_boxX, card_offDiag_boxY, smul_eq_mul]

/-- 箱 X，Y から 1 枚ずつ引いた後，残ったカードから 1 枚ずつ引く引き方は 3·3 = 9 通り。 -/
theorem card_rest {p : ℤ × ℤ} (hp : p ∈ boxX ×ˢ boxY) :
    #(boxX.erase p.1 ×ˢ boxY.erase p.2) = 9 := by
  obtain ⟨h₁, h₂⟩ := mem_product.1 hp
  rw [card_product, card_erase_of_mem h₁, card_erase_of_mem h₂, boxX_eq, boxY_eq]
  rfl

/-- a，b だけで決まる事象の確率は，(a, b) の 12 通りのうちその事象を満たすものの割合。 -/
theorem prob_ab (P : ℤ → ℤ → Prop) [∀ a b, Decidable (P a b)] :
    prob (fun a b _ _ ↦ P a b) = #{p ∈ boxX.offDiag | P p.1 p.2} / 12 := by
  have h : #(outcomes.filter fun (a, b, _, _) ↦ P a b) =
      #{p ∈ boxX.offDiag | P p.1 p.2} * 12 := by
    rw [card_filter, sum_outcomes_ab, card_filter, sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp [card_offDiag_boxY, -offDiag_card]
  rw [prob, h, card_outcomes]
  push_cast
  ring

/-- a，c だけで決まる事象の確率は，(a, c) の 4·4 = 16 通りのうちその事象を満たすものの割合。 -/
theorem prob_ac (P : ℤ → ℤ → Prop) [∀ a c, Decidable (P a c)] :
    prob (fun a _ c _ ↦ P a c) = #{p ∈ boxX ×ˢ boxY | P p.1 p.2} / 16 := by
  have h : #(outcomes.filter fun (a, _, c, _) ↦ P a c) =
      #{p ∈ boxX ×ˢ boxY | P p.1 p.2} * 9 := by
    rw [card_filter, sum_outcomes_ac, card_filter, sum_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    split_ifs <;> simp [card_rest hp, -card_product]
  rw [prob, h, card_outcomes]
  push_cast
  ring

/-- a - b = 2 となる (a, b) は (3, 1)，(5, 3)，(7, 5) の 3 通り。 -/
theorem filter_sub_eq_two :
    {p ∈ boxX.offDiag | p.1 - p.2 = 2} = {(3, 1), (5, 3), (7, 5)} := by
  rw [boxX_eq]
  decide

/-- |a - b| = 2 となる (a, b) は，a - b = 2 となる 3 組とその a，b を入れかえた 3 組の 6 通り。 -/
theorem card_abs_sub_eq_two : #{p ∈ boxX.offDiag | |p.1 - p.2| = 2} = 6 := by
  have hswap : #{p ∈ boxX.offDiag | p.1 - p.2 = -2} = #{p ∈ boxX.offDiag | p.1 - p.2 = 2} := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
    · intro p
      simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
      grind
  simp only [abs_eq (zero_le_two (α := ℤ))]
  rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun p _ ↦ by lia), hswap,
    filter_sub_eq_two]
  rfl

/-- (i) (57)/(58) a - b = 2 である確率は 1/4，(59)/(60) |a - b| = 2 である確率は 1/2。 -/
theorem part1 :
    prob (fun a b _ _ ↦ a - b = 2) = 1 / 4 ∧ prob (fun a b _ _ ↦ |a - b| = 2) = 1 / 2 := by
  constructor
  · rw [prob_ab fun a b ↦ a - b = 2, filter_sub_eq_two]
    norm_num
  · rw [prob_ab fun a b ↦ |a - b| = 2, card_abs_sub_eq_two]
    norm_num

/-- |a - c| = 1 となる (a, c) は (1, 2)，(3, 2)，(3, 4)，(5, 4)，(5, 6)，(7, 6)，(7, 8) の 7 通り。 -/
theorem filter_abs_sub_eq_one : {p ∈ boxX ×ˢ boxY | |p.1 - p.2| = 1} =
    {(1, 2), (3, 2), (3, 4), (5, 4), (5, 6), (7, 6), (7, 8)} := by
  rw [boxX_eq, boxY_eq]
  decide

/-- |a - c| = 1 である確率は 7/16。 -/
theorem prob_S : prob S = 7 / 16 := by
  refine (prob_ac fun a c ↦ |a - c| = 1).trans ?_
  rw [filter_abs_sub_eq_one]
  rfl

/-- c - a = d - b = 1 となるのは，(a, b) を 1 つ決めて c = a + 1，d = b + 1 とするときで，
4·3 = 12 通り。 -/
theorem card_sub_eq_one :
    #(outcomes.filter fun (a, b, c, d) ↦ c - a = d - b ∧ d - b = 1) = 12 := by
  rw [← card_offDiag_boxX]
  refine card_nbij' (fun ω ↦ (ω.1, ω.2.1)) (fun p ↦ (p.1, p.2, p.1 + 1, p.2 + 1)) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · rintro ⟨a, b, c, d⟩ h
    simp only [outcomes, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at h
    simpa using ⟨h.1.1.1, h.1.1.2.1, h.1.2.1⟩
  · rintro ⟨a, b⟩ h
    simp only [coe_offDiag, Set.mem_offDiag, mem_coe] at h
    have hY {n : ℤ} (hn : n ∈ boxX) : n + 1 ∈ boxY := by
      rw [boxX_eq] at hn
      rw [boxY_eq]
      simp only [mem_insert, mem_singleton] at hn ⊢
      lia
    simp only [outcomes, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq]
    exact ⟨⟨⟨h.1, h.2.1, hY h.1, hY h.2.1⟩, h.2.2, by lia⟩, by lia, by lia⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq] at h
    simp only [Prod.mk.injEq, true_and]
    lia

/-- (ii) (61)/(62)(63) |a - c| = 1 である確率は 7/16，(64)/(65)(66) c - a = d - b = 1 である確率は
1/12。 -/
theorem part2 :
    prob (fun a _ c _ ↦ |a - c| = 1) = 7 / 16 ∧
      prob (fun a b c d ↦ c - a = d - b ∧ d - b = 1) = 1 / 12 := by
  refine ⟨prob_S, ?_⟩
  rw [prob, card_sub_eq_one, card_outcomes]
  norm_num

/-- (a, c) の 16 通りのうち，|a - c| の値が 1，3，5，7 であるものはそれぞれ 7，5，3，1 通りなので，
|a - c| の総和は 1·7 + 3·5 + 5·3 + 7·1 = 44。 -/
theorem sum_abs_sub : ∑ p ∈ boxX ×ˢ boxY, |p.1 - p.2| = 44 := by
  have h : ∀ p ∈ boxX ×ˢ boxY, |p.1 - p.2| ∈ ({1, 3, 5, 7} : Finset ℤ) := by
    rw [boxX_eq, boxY_eq]
    decide
  have h₁ : #{p ∈ boxX ×ˢ boxY | |p.1 - p.2| = 1} = 7 := by rw [filter_abs_sub_eq_one]; rfl
  have h₃ : #{p ∈ boxX ×ˢ boxY | |p.1 - p.2| = 3} = 5 := by rw [boxX_eq, boxY_eq]; decide
  have h₅ : #{p ∈ boxX ×ˢ boxY | |p.1 - p.2| = 5} = 3 := by rw [boxX_eq, boxY_eq]; decide
  have h₇ : #{p ∈ boxX ×ˢ boxY | |p.1 - p.2| = 7} = 1 := by rw [boxX_eq, boxY_eq]; decide
  rw [← sum_fiberwise_of_maps_to h]
  simp only [sum_congr rfl fun p hp ↦ (mem_filter.1 hp).2, sum_const]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    h₁, h₃, h₅, h₇]
  norm_num

/-- (iii) (67)(68)/(69) |a - c| の期待値は 11/4。 -/
theorem part3 : expectation (fun a _ c _ ↦ |a - c|) = 11 / 4 := by
  have h : ∑ ω ∈ outcomes, (match ω with | (a, _, c, _) => (|a - c| : ℤ) : ℚ) = 9 * 44 := by
    rw [sum_outcomes_ac, sum_congr rfl fun p hp ↦ by rw [sum_const, card_rest hp],
      show (44 : ℚ) = ((44 : ℤ) : ℚ) by norm_num, ← sum_abs_sub, Int.cast_sum, mul_sum]
    exact sum_congr rfl fun p _ ↦ nsmul_eq_mul _ _
  rw [expectation, h, card_outcomes]
  norm_num

/-- S を満たす (a, c) の 7 通りのうち，(1, 2)，(7, 8) のときは |b - d| = 1 となる残りの (b, d) が
5 通りずつ，それ以外の 5 通りのときは 4 通りずつある。 -/
theorem card_T_rest : ∀ p ∈ ({(1, 2), (3, 2), (3, 4), (5, 4), (5, 6), (7, 6), (7, 8)} :
      Finset (ℤ × ℤ)),
    #{q ∈ boxX.erase p.1 ×ˢ boxY.erase p.2 | |q.1 - q.2| = 1} =
      if p = (1, 2) ∨ p = (7, 8) then 5 else 4 := by
  rw [boxX_eq, boxY_eq]
  decide

/-- S ∩ T が起こるのは 2·5 + 5·4 = 30 通り。 -/
theorem card_S_and_T :
    #(outcomes.filter fun (a, b, c, d) ↦ S a b c d ∧ T a b c d) = 30 := by
  have h : #(outcomes.filter fun (a, b, c, d) ↦ S a b c d ∧ T a b c d) =
      ∑ p ∈ {p ∈ boxX ×ˢ boxY | |p.1 - p.2| = 1},
        #{q ∈ boxX.erase p.1 ×ˢ boxY.erase p.2 | |q.1 - q.2| = 1} := by
    rw [card_filter, sum_outcomes_ac, sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [S, T, card_filter]
    split_ifs with hp <;> simp [hp]
  rw [h, filter_abs_sub_eq_one, sum_congr rfl card_T_rest]
  decide

/-- S が起こったときの T が起こる条件付き確率は，S ∩ T が起こる結果が 30 通りであることから 10/21。 -/
theorem condProb_eq_of_card
    (h : #(outcomes.filter fun (a, b, c, d) ↦ S a b c d ∧ T a b c d) = 30) :
    condProb = 10 / 21 := by
  rw [condProb, prob_S, prob, h, card_outcomes]
  norm_num

/-- (iv) (70)(71)/(72)(73) S が起こったときの T が起こる条件付き確率は 10/21。 -/
theorem part4 : condProb = 10 / 21 :=
  condProb_eq_of_card card_S_and_T

/-! ### (iv) の別解（符号による場合分け） -/

namespace Alt.SignSplit

/-- c - a = 1 となる (a, c) は (1, 2)，(3, 4)，(5, 6)，(7, 8) の 4 通り。 -/
theorem mem_and_sub_eq_one_iff {a c : ℤ} :
    (a ∈ boxX ∧ c ∈ boxY ∧ c - a = 1) ↔ a ∈ ({1, 3, 5, 7} : Finset ℤ) ∧ c = a + 1 := by
  simp only [boxX_eq, boxY_eq, mem_insert, mem_singleton]
  lia

/-- a - c = 1 となる (a, c) は (3, 2)，(5, 4)，(7, 6) の 3 通り。 -/
theorem mem_and_sub_eq_one_iff' {a c : ℤ} :
    (a ∈ boxX ∧ c ∈ boxY ∧ a - c = 1) ↔ a ∈ ({3, 5, 7} : Finset ℤ) ∧ c = a - 1 := by
  simp only [boxX_eq, boxY_eq, mem_insert, mem_singleton]
  lia

/-- a - c = 1，b - d = 1 となるのは，(a, c)，(b, d) が (3, 2)，(5, 4)，(7, 6) から選んだ異なる 2 組の
ときで，₃P₂ = 6 通り。 -/
theorem card_neg_neg : #(outcomes.filter fun (a, b, c, d) ↦ a - c = 1 ∧ b - d = 1) = 6 := by
  have h : (outcomes.filter fun (a, b, c, d) ↦ a - c = 1 ∧ b - d = 1) =
      ({3, 5, 7} : Finset ℤ).offDiag.image fun p ↦ (p.1, p.2, p.1 - 1, p.2 - 1) := by
    ext ⟨a, b, c, d⟩
    have h₁ := mem_and_sub_eq_one_iff' (a := a) (c := c)
    have h₂ := mem_and_sub_eq_one_iff' (a := b) (c := d)
    simp only [outcomes, mem_filter, mem_product, mem_image, mem_offDiag, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hb, hc, hd⟩, hab, -⟩, hac, hbd⟩
      exact ⟨a, b, ⟨(h₁.1 ⟨ha, hc, hac⟩).1, (h₂.1 ⟨hb, hd, hbd⟩).1, hab⟩, rfl, rfl, by lia, by lia⟩
    · rintro ⟨_, _, ⟨ha, hb, hab⟩, rfl, rfl, rfl, rfl⟩
      obtain ⟨ha, hc, hac⟩ := h₁.2 ⟨ha, rfl⟩
      obtain ⟨hb, hd, hbd⟩ := h₂.2 ⟨hb, rfl⟩
      exact ⟨⟨⟨ha, hb, hc, hd⟩, hab, by lia⟩, hac, hbd⟩
  rw [h, card_image_of_injective _ fun p q hpq ↦ by simp only [Prod.mk.injEq] at hpq; grind,
    offDiag_card]
  rfl

/-- a - c = 1，d - b = 1 となるのは，(a, c) が (3, 2)，(5, 4)，(7, 6) の 3 通りのどれかで，そのどれに
対しても，(b, d) は (1, 2)，(3, 4)，(5, 6)，(7, 8) のうち a，c と重複する数のない 2 通りのときなので，
3·2 = 6 通り。 -/
theorem card_neg_pos : #(outcomes.filter fun (a, b, c, d) ↦ a - c = 1 ∧ d - b = 1) = 6 := by
  have h : (outcomes.filter fun (a, b, c, d) ↦ a - c = 1 ∧ d - b = 1) =
      (({3, 5, 7} : Finset ℤ).sigma fun a ↦
        {b ∈ ({1, 3, 5, 7} : Finset ℤ) | b ≠ a ∧ b + 1 ≠ a - 1}).image
        fun p ↦ (p.1, p.2, p.1 - 1, p.2 + 1) := by
    ext ⟨a, b, c, d⟩
    have h₁ := mem_and_sub_eq_one_iff' (a := a) (c := c)
    have h₂ := mem_and_sub_eq_one_iff (a := b) (c := d)
    simp only [outcomes, mem_filter, mem_product, mem_image, mem_sigma, Sigma.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hb, hc, hd⟩, hab, hcd⟩, hac, hbd⟩
      exact ⟨a, b, ⟨(h₁.1 ⟨ha, hc, hac⟩).1, (h₂.1 ⟨hb, hd, hbd⟩).1, by lia, by lia⟩, rfl, rfl,
        by lia, by lia⟩
    · rintro ⟨_, _, ⟨ha, hb, hab, hcd⟩, rfl, rfl, rfl, rfl⟩
      obtain ⟨ha, hc, hac⟩ := h₁.2 ⟨ha, rfl⟩
      obtain ⟨hb, hd, hbd⟩ := h₂.2 ⟨hb, rfl⟩
      exact ⟨⟨⟨ha, hb, hc, hd⟩, hab.symm, hcd.symm⟩, hac, hbd⟩
  have h₂ : ∀ a ∈ ({3, 5, 7} : Finset ℤ),
      #{b ∈ ({1, 3, 5, 7} : Finset ℤ) | b ≠ a ∧ b + 1 ≠ a - 1} = 2 := by decide
  rw [h, card_image_of_injective _ fun p q hpq ↦ by
      simp only [Prod.mk.injEq] at hpq; exact Sigma.ext hpq.1 (heq_of_eq hpq.2.1),
    card_sigma, sum_congr rfl h₂]
  rfl

/-- c - a = 1，b - d = 1 となるのは，A と B，C と D を入れかえると a - c = 1，d - b = 1 となるときで，
同じく 6 通り。 -/
theorem card_pos_neg : #(outcomes.filter fun (a, b, c, d) ↦ c - a = 1 ∧ b - d = 1) = 6 := by
  rw [← card_neg_pos]
  refine card_nbij' (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1))
    (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
  · rintro ⟨a, b, c, d⟩
    simp only [outcomes, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq]
    grind

/-- S ∩ T の確率は，c - a = ±1，d - b = ±1 の符号で場合分けして
1/12 + 1/24 + 1/24 + 1/24 = 5/24。 -/
theorem prob_S_and_T : prob (fun a b c d ↦ S a b c d ∧ T a b c d) = 5 / 24 := by
  have h : (outcomes.filter fun (a, b, c, d) ↦ S a b c d ∧ T a b c d) =
      ((outcomes.filter fun (a, b, c, d) ↦ c - a = d - b ∧ d - b = 1) ∪
        outcomes.filter fun (a, b, c, d) ↦ a - c = 1 ∧ b - d = 1) ∪
      ((outcomes.filter fun (a, b, c, d) ↦ a - c = 1 ∧ d - b = 1) ∪
        outcomes.filter fun (a, b, c, d) ↦ c - a = 1 ∧ b - d = 1) := by
    simp only [← filter_or]
    refine filter_congr fun ⟨a, b, c, d⟩ _ ↦ ?_
    simp only [S, T, abs_eq (zero_le_one (α := ℤ))]
    lia
  rw [prob, h, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_sub_eq_one, card_neg_neg, card_neg_pos, card_pos_neg, card_outcomes]
  · norm_num
  · exact disjoint_filter.2 fun ⟨a, b, c, d⟩ _ ↦ by lia
  · exact disjoint_filter.2 fun ⟨a, b, c, d⟩ _ ↦ by lia
  · simp only [← filter_or]
    exact disjoint_filter.2 fun ⟨a, b, c, d⟩ _ ↦ by lia

/-- (iv) 別解（符号による場合分け）：(70)(71)/(72)(73) S が起こったときの T が起こる条件付き確率は
10/21。 -/
theorem part4 : condProb = 10 / 21 := by
  rw [condProb, prob_S_and_T, prob_S]
  norm_num

end Alt.SignSplit

/-! ### (iv) の別解（隣り合う 2 数の組） -/

namespace Alt.AdjacentPairs

/-- |a - c| = 1 となる (a, c) は，隣り合う 2 数の組 {k, k + 1}（1 ≦ k ≦ 7）と，小さいほうの数 k で
1 対 1 に対応する。(a, c)，(b, d) が数を共有しないのは，対応する k，l が 2 以上離れているとき。 -/
theorem card_S_and_T_eq :
    #(outcomes.filter fun (a, b, c, d) ↦ S a b c d ∧ T a b c d) =
      #{p ∈ Icc (1 : ℤ) 7 ×ˢ Icc (1 : ℤ) 7 | ¬|p.1 - p.2| ≤ 1} := by
  refine card_nbij' (fun ω ↦ (min ω.1 ω.2.2.1, min ω.2.1 ω.2.2.2))
    (fun p ↦ (if Odd p.1 then p.1 else p.1 + 1, if Odd p.2 then p.2 else p.2 + 1,
      if Odd p.1 then p.1 + 1 else p.1, if Odd p.2 then p.2 + 1 else p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ h
    simp only [outcomes, boxX, boxY, cards, S, T, coe_filter, mem_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq, Int.odd_iff, Int.even_iff] at h ⊢
    grind
  · rintro ⟨k, l⟩ h
    simp only [outcomes, boxX, boxY, cards, S, T, coe_filter, mem_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq, Int.odd_iff, Int.even_iff] at h ⊢
    grind
  · rintro ⟨a, b, c, d⟩ h
    simp only [outcomes, boxX, boxY, cards, S, T, coe_filter, mem_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq, Int.odd_iff, Int.even_iff, Prod.mk.injEq] at h ⊢
    grind
  · rintro ⟨k, l⟩ _
    simp only [Prod.mk.injEq]
    grind

/-- 1 以上 7 以下の整数の組 (k, l) のうち |k - l| ≦ 1 となるものは，l = k の 7 通りと，l = k + 1，
k = l + 1 の 6 通りずつで，19 通り。 -/
theorem card_abs_sub_le_one :
    #{p ∈ Icc (1 : ℤ) 7 ×ˢ Icc (1 : ℤ) 7 | |p.1 - p.2| ≤ 1} = 19 := by
  have h : {p ∈ Icc (1 : ℤ) 7 ×ˢ Icc (1 : ℤ) 7 | |p.1 - p.2| ≤ 1} =
      (Icc (1 : ℤ) 7).image (fun k ↦ (k, k)) ∪
        ((Icc (1 : ℤ) 6).image (fun k ↦ (k, k + 1)) ∪
          (Icc (1 : ℤ) 6).image fun k ↦ (k + 1, k)) := by
    ext ⟨k, l⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_image, Prod.mk.injEq, abs_le]
    constructor
    · intro h
      obtain h' | h' | h' : l = k ∨ l = k + 1 ∨ k = l + 1 := by lia
      · exact Or.inl ⟨k, by lia⟩
      · exact Or.inr (Or.inl ⟨k, by lia⟩)
      · exact Or.inr (Or.inr ⟨l, by lia⟩)
    · rintro (⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩) <;> lia
  rw [h, card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective,
    card_image_of_injective, card_image_of_injective]
  · rfl
  · exact fun k l h ↦ (Prod.mk.inj h).2
  · exact fun k l h ↦ (Prod.mk.inj h).1
  · exact fun k l h ↦ (Prod.mk.inj h).1
  · simp only [disjoint_left, mem_image, not_exists, not_and, forall_exists_index, and_imp,
      Prod.forall, Prod.mk.injEq]
    lia
  · simp only [disjoint_left, mem_union, mem_image, Prod.forall, Prod.mk.injEq]
    rintro _ _ ⟨k, _, rfl, rfl⟩ (⟨l, h⟩ | ⟨l, h⟩) <;> lia

/-- S ∩ T が起こるのは，隣り合う 2 数の組を 2 つ選ぶ 7² 通りから，数を共有する 19 通りを除いた
30 通り。 -/
theorem card_S_and_T :
    #(outcomes.filter fun (a, b, c, d) ↦ S a b c d ∧ T a b c d) = 30 := by
  have h := card_filter_add_card_filter_not (s := Icc (1 : ℤ) 7 ×ˢ Icc (1 : ℤ) 7)
    fun p ↦ |p.1 - p.2| ≤ 1
  have h₇ : #(Icc (1 : ℤ) 7) = 7 := rfl
  rw [card_abs_sub_le_one, card_product, h₇] at h
  rw [card_S_and_T_eq]
  lia

/-- (iv) 別解（隣り合う 2 数の組）：(70)(71)/(72)(73) S が起こったときの T が起こる条件付き確率は
10/21。 -/
theorem part4 : condProb = 10 / 21 :=
  condProb_eq_of_card card_S_and_T

end Alt.AdjacentPairs

end NyushiMath.Keio.Y2026.Commerce.Problem04
