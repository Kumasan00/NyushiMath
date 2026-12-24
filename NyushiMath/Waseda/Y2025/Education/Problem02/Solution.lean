module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 教育学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem02/README.md)

カードは色と数字の組 `(色, 数字) : Bool × ℕ`（赤色が `true`，白色が `false`）で表し，同時に2枚を
取り出す取り出し方はカードの2元部分集合で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem02

/-- 2n 枚のカード：赤色と白色のそれぞれに，1 から n までの数字が一つずつ記入されたカードがある。 -/
def cards (n : ℕ) : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 n

/-- 1回の試行での取り出し方：カードの2元部分集合（どれも同様に確からしい）。 -/
def draws (n : ℕ) : Finset (Finset (Bool × ℕ)) := (cards n).powersetCard 2

/-- 2回の試行での取り出し方：1回目と2回目の取り出し方の組（取り出したカードはもとに戻す）。 -/
def trials (n : ℕ) : Finset (Finset (Bool × ℕ) × Finset (Bool × ℕ)) := draws n ×ˢ draws n

/-- 取り出した2枚のカード s に記入された数字が同じ。 -/
def SameNumber (s : Finset (Bool × ℕ)) : Prop := ∀ c ∈ s, ∀ d ∈ s, c.2 = d.2

/-- 取り出した2枚のカード s に記入された数字が異なる。 -/
def DifferentNumbers (s : Finset (Bool × ℕ)) : Prop := ∀ c ∈ s, ∀ d ∈ s, c ≠ d → c.2 ≠ d.2

/-- カード s に記入された数字とカード t に記入された数字の間に共通の数字が存在する。 -/
def HasCommon (s t : Finset (Bool × ℕ)) : Prop := ∃ c ∈ s, ∃ d ∈ t, c.2 = d.2

open scoped Classical in
/-- 2回の試行での取り出し方のうち，事象 E が起こるものの総数。 -/
noncomputable def count (n : ℕ) (E : Finset (Bool × ℕ) → Finset (Bool × ℕ) → Prop) : ℕ :=
  ((trials n).filter fun ω ↦ E ω.1 ω.2).card

/-- 事象 E の確率：2回の試行での取り出し方（どれも同様に確からしい）のうち E が起こるものの割合。 -/
noncomputable def prob (n : ℕ) (E : Finset (Bool × ℕ) → Finset (Bool × ℕ) → Prop) : ℚ :=
  count n E / (trials n).card

/-- 2j 枚から2枚を選ぶ選び方は ₂ⱼC₂ = j(2j - 1) 通り。 -/
theorem choose_two_mul_two (j : ℕ) : ((2 * j).choose 2 : ℤ) = j * (2 * j - 1) := by
  have h : ((2 * j).choose 2 : ℚ) = j * (2 * j - 1) := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  exact_mod_cast h

/-- 1回の試行での取り出し方は全部で ₂ₙC₂ = n(2n - 1) 通り。 -/
theorem card_draws (n : ℕ) : ((draws n).card : ℤ) = n * (2 * n - 1) := by
  rw [draws, Finset.card_powersetCard, ← choose_two_mul_two]
  simp [cards]

/-- 取り出した2枚の数字が異なることは，数字が同じでないことと同じ。 -/
theorem differentNumbers_iff {n : ℕ} {s : Finset (Bool × ℕ)} (hs : s ∈ draws n) :
    DifferentNumbers s ↔ ¬ SameNumber s := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
  simp only [DifferentNumbers, SameNumber, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h h' ↦ h a (.inl rfl) b (.inr rfl) hab (h' a (.inl rfl) b (.inr rfl))
  · rintro h c (rfl | rfl) d (rfl | rfl) hcd he
    · exact hcd rfl
    · exact h (by rintro x (rfl | rfl) y (rfl | rfl) <;> simp [he])
    · exact h (by rintro x (rfl | rfl) y (rfl | rfl) <;> simp [he])
    · exact hcd rfl

open scoped Classical in
/-- 数字が同じ2枚の取り出し方は n 通り（数字 k を決めると，赤と白の k の2枚に決まる）。 -/
theorem card_sameNumber (n : ℕ) : ((draws n).filter SameNumber).card = n := by
  have h : (draws n).filter SameNumber =
      (Finset.Icc 1 n).image fun k ↦ {(true, k), (false, k)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hs
      obtain ⟨⟨c, k⟩, ⟨d, l⟩, hab, rfl⟩ := Finset.card_eq_two.1 hcard
      obtain rfl : k = l := h (c, k) (by simp) (d, l) (by simp)
      have hk : (c, k) ∈ cards n := hsub (by simp)
      refine ⟨k, (Finset.mem_product.1 hk).2, ?_⟩
      cases c <;> cases d <;> simp_all [Finset.pair_comm]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair (by simp)⟩, ?_⟩
      · intro c hc
        have : c.2 = k := by
          rcases Finset.mem_insert.1 hc with rfl | hc
          · rfl
          · rw [Finset.mem_singleton.1 hc]
        exact Finset.mem_product.2 ⟨Finset.mem_univ _, this ▸ hk⟩
      · simp [SameNumber]
  rw [h, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro k _ l _ hkl
  have : (true, k) ∈ ({(true, l), (false, l)} : Finset (Bool × ℕ)) := by
    simp only at hkl
    rw [← hkl]
    exact Finset.mem_insert_self _ _
  simpa using this

open scoped Classical in
/-- 数字が異なる2枚の取り出し方は，全体から数字が同じものを引いて ₂ₙC₂ - n = 2n(n - 1) 通り。 -/
theorem card_differentNumbers (n : ℕ) :
    (((draws n).filter DifferentNumbers).card : ℤ) = 2 * n * (n - 1) := by
  have h := Finset.card_filter_add_card_filter_not (s := draws n) SameNumber
  rw [card_sameNumber, ← Finset.filter_congr fun s hs ↦ differentNumbers_iff hs] at h
  have h' := card_draws n
  rw [← h] at h'
  push_cast at h'
  linear_combination h'

/-- 数字が同じ2枚に記入された数字は1種類。 -/
theorem card_image_of_sameNumber {n : ℕ} {s : Finset (Bool × ℕ)} (hs : s ∈ draws n)
    (h : SameNumber s) : (s.image Prod.snd).card = 1 := by
  obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
  simp [h a (by simp) b (by simp)]

/-- 数字が異なる2枚に記入された数字は2種類。 -/
theorem card_image_of_differentNumbers {n : ℕ} {s : Finset (Bool × ℕ)} (hs : s ∈ draws n)
    (h : DifferentNumbers s) : (s.image Prod.snd).card = 2 := by
  rw [Finset.card_image_of_injOn, (Finset.mem_powersetCard.1 hs).2]
  exact fun c hc d hd hcd ↦ by_contra fun hne ↦ h c hc d hd hne hcd

open scoped Classical in
/-- 1回目の2枚 s に記入された数字が m 種類のとき，s と共通の数字が存在しない2回目の取り出し方は，
s の数字以外の 2(n - m) 枚から2枚を選ぶ (n - m)(2(n - m) - 1) 通り。 -/
theorem card_not_hasCommon {n m : ℕ} {s : Finset (Bool × ℕ)} (hs : s ∈ draws n)
    (hm : (s.image Prod.snd).card = m) :
    (((draws n).filter fun t ↦ ¬ HasCommon s t).card : ℤ) =
      ((n : ℤ) - m) * (2 * ((n : ℤ) - m) - 1) := by
  have h : ((draws n).filter fun t ↦ ¬ HasCommon s t) =
      ((Finset.univ : Finset Bool) ×ˢ (Finset.Icc 1 n \ s.image Prod.snd)).powersetCard 2 := by
    ext t
    rw [Finset.mem_filter]
    simp only [draws, cards, HasCommon, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_product, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨fun d hd ↦ ⟨(h₁ hd).1, (h₁ hd).2, fun ⟨c, hc, hcd⟩ ↦ h₃ ⟨c, hc, d, hd, hcd⟩⟩, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨fun d hd ↦ ⟨(h₁ hd).1, (h₁ hd).2.1⟩, h₂⟩,
        fun ⟨c, hc, d, hd, hcd⟩ ↦ (h₁ hd).2.2 ⟨c, hc, hcd⟩⟩
  have hsub : s.image Prod.snd ⊆ Finset.Icc 1 n := Finset.image_subset_iff.2 fun c hc ↦
    (Finset.mem_product.1 ((Finset.mem_powersetCard.1 hs).1 hc)).2
  have hle : m ≤ n := by simpa [hm] using Finset.card_le_card hsub
  rw [h, Finset.card_powersetCard, Finset.card_product, Finset.card_sdiff_of_subset hsub, hm,
    Nat.card_Icc, Nat.add_sub_cancel, Finset.card_univ, Fintype.card_bool, choose_two_mul_two,
    Nat.cast_sub hle]

open scoped Classical in
/-- 1回目の取り出し方が条件 P を満たすとき，記入された数字がつねに m 種類ならば，1回目が P を満たし
2回目と共通の数字が存在しない取り出し方は，（P を満たす1回目の取り出し方の数）×
(n - m)(2(n - m) - 1) 通り。 -/
theorem count_and_not_hasCommon {n m : ℕ} {P : Finset (Bool × ℕ) → Prop}
    (hP : ∀ s ∈ draws n, P s → (s.image Prod.snd).card = m) :
    (count n fun s t ↦ P s ∧ ¬ HasCommon s t : ℤ) =
      ((draws n).filter P).card * (((n : ℤ) - m) * (2 * ((n : ℤ) - m) - 1)) := by
  rw [count, trials, Finset.card_filter, Finset.sum_product, Nat.cast_sum, ← nsmul_eq_mul,
    ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  split_ifs with h
  · rw [← card_not_hasCommon hs (hP s hs h), Finset.card_filter]
    simp only [h, true_and]
  · simp [h]

/-- (1) 1回目の2枚の数字が同じで，1回目と2回目の数字に共通の数字が存在しない取り出し方は
n(n - 1)(2n - 3) 通り。 -/
theorem part1 (n : ℕ) (_hn : 0 < n) :
    (count n fun s t ↦ SameNumber s ∧ ¬ HasCommon s t : ℤ) = n * (n - 1) * (2 * n - 3) := by
  rw [count_and_not_hasCommon fun _ ↦ card_image_of_sameNumber, card_sameNumber]
  push_cast
  ring

/-- (2) 1回目の2枚の数字が異なり，1回目と2回目の数字に共通の数字が存在しない取り出し方は
2n(n - 1)(n - 2)(2n - 5) 通り。 -/
theorem part2 (n : ℕ) (_hn : 0 < n) :
    (count n fun s t ↦ DifferentNumbers s ∧ ¬ HasCommon s t : ℤ) =
      2 * n * (n - 1) * (n - 2) * (2 * n - 5) := by
  rw [count_and_not_hasCommon fun _ ↦ card_image_of_differentNumbers, card_differentNumbers]
  push_cast
  ring

open scoped Classical in
/-- 共通の数字が存在しない取り出し方は，1回目の2枚の数字が同じ場合 (1) と異なる場合 (2) の和。
全体の n²(2n - 1)² 通りからこれを引くと，共通の数字が存在する取り出し方の総数になる。 -/
theorem count_hasCommon (n : ℕ) (hn : 0 < n) :
    (count n HasCommon : ℤ) = (n * (2 * n - 1)) ^ 2 -
      (n * (n - 1) * (2 * n - 3) + 2 * n * (n - 1) * (n - 2) * (2 * n - 5)) := by
  have h₁ : count n HasCommon + count n (fun s t ↦ ¬ HasCommon s t) = (trials n).card := by
    simp only [count]
    convert Finset.card_filter_add_card_filter_not (s := trials n) fun ω ↦ HasCommon ω.1 ω.2
  have h₂ : count n (fun s t ↦ SameNumber s ∧ ¬ HasCommon s t) +
      count n (fun s t ↦ DifferentNumbers s ∧ ¬ HasCommon s t) =
        count n fun s t ↦ ¬ HasCommon s t := by
    simp only [count]
    rw [← Finset.card_filter_add_card_filter_not
      (s := (trials n).filter fun ω ↦ ¬ HasCommon ω.1 ω.2) fun ω ↦ SameNumber ω.1,
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    · exact Finset.filter_congr fun ω _ ↦ and_comm
    · refine Finset.filter_congr fun ω hω ↦ ?_
      rw [differentNumbers_iff (Finset.mem_product.1 hω).1, and_comm]
  have h₃ : ((trials n).card : ℤ) = (n * (2 * n - 1)) ^ 2 := by
    rw [trials, Finset.card_product, Nat.cast_mul, card_draws, sq]
  rw [← part1 n hn, ← part2 n hn, ← h₃, ← h₁, ← h₂]
  push_cast
  ring

/-- (3) 1回目と2回目の数字に共通の数字が存在する確率は (16n² - 32n + 17)/(n(2n - 1)²)。 -/
theorem part3 (n : ℕ) (hn : 0 < n) :
    prob n HasCommon = (16 * (n : ℚ) ^ 2 - 32 * n + 17) / (n * (2 * n - 1) ^ 2) := by
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h₀ : (n : ℚ) ≠ 0 := by positivity
  have h₁ : 2 * (n : ℚ) - 1 ≠ 0 := by linarith
  have hc : (count n HasCommon : ℚ) = (n * (2 * n - 1)) ^ 2 -
      (n * (n - 1) * (2 * n - 3) + 2 * n * (n - 1) * (n - 2) * (2 * n - 5)) := by
    exact_mod_cast count_hasCommon n hn
  have ht : ((trials n).card : ℚ) = (n * (2 * n - 1)) ^ 2 := by
    have h : ((draws n).card : ℚ) = n * (2 * n - 1) := by exact_mod_cast card_draws n
    rw [trials, Finset.card_product, Nat.cast_mul, h, sq]
  rw [prob, hc, ht, div_eq_div_iff (by positivity) (by positivity)]
  ring

end NyushiMath.Waseda.Y2025.Education.Problem02
