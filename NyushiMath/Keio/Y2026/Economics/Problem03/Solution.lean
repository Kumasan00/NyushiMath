module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 慶應義塾大学 2026年度入試 経済学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem03/README.md)

硬貨を 3 回投げた結果を `ω : Fin 3 → Coin` で表す。`ω 0`，`ω 1`，`ω 2` がそれぞれ規則 A₂，A₃，A₄ で
投げた結果。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem03

open Finset

/-- 硬貨を 1 回投げた結果：表（`heads`）または裏（`tails`）。 -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- 硬貨を 1 回投げたとき，表が出る確率は 1/3，裏が出る確率は 2/3。 -/
def coinProb : Coin → ℚ
  | .heads => 1 / 3
  | .tails => 2 / 3

/-- 規則 Aₙ（n = 2, 3, 4）：aₙ₋₁ = a のとき，硬貨を 1 回投げて表が出て a ≦ 2 ならば aₙ = 2a，
それ以外ならば aₙ = a。 -/
def rule (a : ℕ) (c : Coin) : ℕ := if c = .heads ∧ a ≤ 2 then 2 * a else a

/-- 規則 A₁：a₁ = 1。 -/
def a₁ (_ω : Fin 3 → Coin) : ℕ := 1

/-- 規則 A₂ で定まる a₂。 -/
def a₂ (ω : Fin 3 → Coin) : ℕ := rule (a₁ ω) (ω 0)

/-- 規則 A₃ で定まる a₃。 -/
def a₃ (ω : Fin 3 → Coin) : ℕ := rule (a₂ ω) (ω 1)

/-- 規則 A₄ で定まる a₄。 -/
def a₄ (ω : Fin 3 → Coin) : ℕ := rule (a₃ ω) (ω 2)

/-- X = 10³a₁ + 10²a₂ + 10a₃ + a₄。 -/
def X (ω : Fin 3 → Coin) : ℕ := 10 ^ 3 * a₁ ω + 10 ^ 2 * a₂ ω + 10 * a₃ ω + a₄ ω

/-- X の一の位の自然数 Y。 -/
def Y (ω : Fin 3 → Coin) : ℕ := X ω % 10

/-- 硬貨を 3 回投げた結果が ω となる確率：各回の結果の確率の積（各回の結果は独立）。 -/
def weight (ω : Fin 3 → Coin) : ℚ := ∏ i, coinProb (ω i)

/-- 事象 E の確率：E を満たす結果 ω の確率の和。 -/
def prob (E : (Fin 3 → Coin) → Prop) [DecidablePred E] : ℚ := ∑ ω with E ω, weight ω

/-- 事象 F が起こったときの事象 E の条件付き確率 P(E ∩ F)/P(F)。 -/
def condProb (E F : (Fin 3 → Coin) → Prop) [DecidablePred E] [DecidablePred F] : ℚ :=
  prob (fun ω ↦ E ω ∧ F ω) / prob F

/-- 結果 ω で定まる値 f の期待値：（値）×（その結果の確率）の和。 -/
def expectation (f : (Fin 3 → Coin) → ℚ) : ℚ := ∑ ω, f ω * weight ω

/-- 樹形図：硬貨を 3 回投げた結果は 8 通りで，表が出る確率は 1/3，裏が出る確率は 2/3 だから，
それぞれの確率は，表が 0，1，2，3 回のとき 8/27，4/27，2/27，1/27。 -/
theorem expectation_eq (f : (Fin 3 → Coin) → ℚ) :
    expectation f =
      f ![.tails, .tails, .tails] * (8 / 27) + f ![.tails, .tails, .heads] * (4 / 27) +
      f ![.tails, .heads, .tails] * (4 / 27) + f ![.tails, .heads, .heads] * (2 / 27) +
      f ![.heads, .tails, .tails] * (4 / 27) + f ![.heads, .tails, .heads] * (2 / 27) +
      f ![.heads, .heads, .tails] * (2 / 27) + f ![.heads, .heads, .heads] * (1 / 27) := by
  have h : (univ : Finset (Fin 3 → Coin)) =
      {![.tails, .tails, .tails], ![.tails, .tails, .heads],
        ![.tails, .heads, .tails], ![.tails, .heads, .heads],
        ![.heads, .tails, .tails], ![.heads, .tails, .heads],
        ![.heads, .heads, .tails], ![.heads, .heads, .heads]} := by decide
  rw [expectation, h]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [weight, coinProb, Fin.prod_univ_three, Matrix.cons_val]
  ring

/-- 事象 E の確率は，E が起これば 1，起こらなければ 0 をとる値の期待値。 -/
theorem prob_eq_expectation (E : (Fin 3 → Coin) → Prop) [DecidablePred E] :
    prob E = expectation fun ω ↦ if E ω then 1 else 0 := by
  simp [prob, expectation, sum_filter]

/-- a₃ = 2 となるのは，1，2 回目が裏・表または表・裏のときだから，その確率は 4/9。 -/
theorem prob_a₃_eq_two : prob (fun ω ↦ a₃ ω = 2) = 4 / 9 := by
  rw [prob_eq_expectation, expectation_eq]
  simp [a₃, a₂, a₁, rule]
  norm_num

/-- a₃ = 4 となるのは，1，2 回目がともに表のときだから，その確率は 1/9。 -/
theorem prob_a₃_eq_four : prob (fun ω ↦ a₃ ω = 4) = 1 / 9 := by
  rw [prob_eq_expectation, expectation_eq]
  simp [a₃, a₂, a₁, rule]
  norm_num

/-- a₄ = 4 となるのは，表が 2 回以上出るときだから，その確率は 7/27。 -/
theorem prob_a₄_eq_four : prob (fun ω ↦ a₄ ω = 4) = 7 / 27 := by
  rw [prob_eq_expectation, expectation_eq]
  simp [a₄, a₃, a₂, a₁, rule]
  norm_num

/-- (1) (43)/(44) a₃ = 2 である確率は 4/9，(45)/(46)(47) a₄ = 4 である確率は 7/27。 -/
theorem part1 : prob (fun ω ↦ a₃ ω = 2) = 4 / 9 ∧ prob (fun ω ↦ a₄ ω = 4) = 7 / 27 :=
  ⟨prob_a₃_eq_two, prob_a₄_eq_four⟩

/-- 樹形図の各結果での X の値。1，2 回目がともに表のときは，3 回目によらず X = 1244。 -/
theorem X_table :
    X ![.tails, .tails, .tails] = 1111 ∧ X ![.tails, .tails, .heads] = 1112 ∧
    X ![.tails, .heads, .tails] = 1122 ∧ X ![.tails, .heads, .heads] = 1124 ∧
    X ![.heads, .tails, .tails] = 1222 ∧ X ![.heads, .tails, .heads] = 1224 ∧
    X ![.heads, .heads, .tails] = 1244 ∧ X ![.heads, .heads, .heads] = 1244 := by
  decide

/-- X の取りうる値は 1111，1112，1122，1124，1222，1224，1244。 -/
theorem range_X : Set.range X = {1111, 1112, 1122, 1124, 1222, 1224, 1244} := by
  have h : univ.image X = {1111, 1112, 1122, 1124, 1222, 1224, 1244} := by decide
  rw [← Set.image_univ, ← coe_univ, ← coe_image, h]
  simp

/-- (2) (48) X の取りうる値は 7 通り。 -/
theorem part2 : (Set.range X).encard = 7 := by
  have h : ({1111, 1112, 1122, 1124, 1222, 1224, 1244} : Set ℕ) =
      ({1111, 1112, 1122, 1124, 1222, 1224, 1244} : Finset ℕ) := by simp
  rw [range_X, h, Set.encard_coe_eq_coe_finsetCard]
  rfl

/-- X が 3 の倍数であるのは，各桁の和 a₁ + a₂ + a₃ + a₄ が 3 の倍数のとき。 -/
theorem three_dvd_X_iff_sum (ω : Fin 3 → Coin) :
    3 ∣ X ω ↔ 3 ∣ a₁ ω + a₂ ω + a₃ ω + a₄ ω := by
  unfold X
  omega

/-- X が 3 の倍数であるのは，X = 1122 または X = 1224 のとき。 -/
theorem three_dvd_X_iff (ω : Fin 3 → Coin) : 3 ∣ X ω ↔ X ω = 1122 ∨ X ω = 1224 := by
  rw [three_dvd_X_iff_sum]
  revert ω
  decide

/-- X が 3 の倍数で 4 の倍数でないのは，X = 1122 のとき。 -/
theorem not_four_dvd_and_three_dvd_X_iff (ω : Fin 3 → Coin) :
    ¬4 ∣ X ω ∧ 3 ∣ X ω ↔ X ω = 1122 := by
  rw [three_dvd_X_iff]
  omega

/-- X が 3 の倍数である確率は，X = 1122（裏・表・裏）の 4/27 と X = 1224（表・裏・表）の 2/27 の和で
2/9。 -/
theorem prob_three_dvd_X : prob (fun ω ↦ 3 ∣ X ω) = 2 / 9 := by
  simp only [three_dvd_X_iff]
  rw [prob_eq_expectation, expectation_eq]
  simp [X_table]
  norm_num

/-- X が 3 の倍数で 4 の倍数でない確率は，X = 1122（裏・表・裏）となる確率 4/27。 -/
theorem prob_not_four_dvd_and_three_dvd_X :
    prob (fun ω ↦ ¬4 ∣ X ω ∧ 3 ∣ X ω) = 4 / 27 := by
  simp only [not_four_dvd_and_three_dvd_X_iff]
  rw [prob_eq_expectation, expectation_eq]
  simp [X_table]

/-- (3) (49)/(50) X が 3 の倍数である確率は 2/9，(51)/(52) X が 3 の倍数であるとき，4 の倍数でない
条件付き確率は 2/3。 -/
theorem part3 : prob (fun ω ↦ 3 ∣ X ω) = 2 / 9 ∧
    condProb (fun ω ↦ ¬4 ∣ X ω) (fun ω ↦ 3 ∣ X ω) = 2 / 3 := by
  refine ⟨prob_three_dvd_X, ?_⟩
  rw [condProb, prob_not_four_dvd_and_three_dvd_X, prob_three_dvd_X]
  norm_num

/-- aₙ₋₁ が 1，2，4 のいずれかならば，規則 Aₙ で得られる aₙ も 1，2，4 のいずれか。 -/
theorem rule_mem {a : ℕ} (ha : a ∈ ({1, 2, 4} : Finset ℕ)) (c : Coin) :
    rule a c ∈ ({1, 2, 4} : Finset ℕ) := by
  decide +revert

/-- a₂ は 1，2，4 のいずれか。 -/
theorem a₂_mem (ω : Fin 3 → Coin) : a₂ ω ∈ ({1, 2, 4} : Finset ℕ) :=
  rule_mem (by simp [a₁]) _

/-- a₃ は 1，2，4 のいずれか。 -/
theorem a₃_mem (ω : Fin 3 → Coin) : a₃ ω ∈ ({1, 2, 4} : Finset ℕ) :=
  rule_mem (a₂_mem ω) _

/-- a₄ は 1，2，4 のいずれか。 -/
theorem a₄_mem (ω : Fin 3 → Coin) : a₄ ω ∈ ({1, 2, 4} : Finset ℕ) :=
  rule_mem (a₃_mem ω) _

/-- 値が 1，2，4 のいずれかである f の期待値は，（値）×（その値をとる確率）の和。 -/
theorem expectation_eq_sum_prob {f : (Fin 3 → Coin) → ℕ}
    (hf : ∀ ω, f ω ∈ ({1, 2, 4} : Finset ℕ)) :
    expectation (fun ω ↦ f ω) =
      1 * prob (fun ω ↦ f ω = 1) + 2 * prob (fun ω ↦ f ω = 2) + 4 * prob (fun ω ↦ f ω = 4) := by
  simp only [prob, expectation, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ ↦ ?_
  have h := hf ω
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h <;> simp [h]

/-- X の一の位は a₄。 -/
theorem Y_eq (ω : Fin 3 → Coin) : Y ω = a₄ ω := by
  have h := a₄_mem ω
  simp only [mem_insert, mem_singleton] at h
  unfold Y X
  omega

/-- a₄ が 1，2 である確率はそれぞれ 8/27，12/27 だから，(1) の P(a₄ = 4) = 7/27 と合わせて
E(a₄) = 1・8/27 + 2・12/27 + 4・7/27 = 20/9。 -/
theorem expectation_a₄ : expectation (fun ω ↦ a₄ ω) = 20 / 9 := by
  have h₁ : prob (fun ω ↦ a₄ ω = 1) = 8 / 27 := by
    rw [prob_eq_expectation, expectation_eq]
    simp [a₄, a₃, a₂, a₁, rule]
  have h₂ : prob (fun ω ↦ a₄ ω = 2) = 12 / 27 := by
    rw [prob_eq_expectation, expectation_eq]
    simp [a₄, a₃, a₂, a₁, rule]
    norm_num
  rw [expectation_eq_sum_prob a₄_mem, h₁, h₂, prob_a₄_eq_four]
  norm_num

/-- E(a₃) = 1・4/9 + 2・4/9 + 4・1/9 = 16/9。 -/
theorem expectation_a₃ : expectation (fun ω ↦ a₃ ω) = 16 / 9 := by
  have h₁ : prob (fun ω ↦ a₃ ω = 1) = 4 / 9 := by
    rw [prob_eq_expectation, expectation_eq]
    simp [a₃, a₂, a₁, rule]
    norm_num
  rw [expectation_eq_sum_prob a₃_mem, h₁, prob_a₃_eq_two, prob_a₃_eq_four]
  norm_num

/-- E(a₂) = 1・2/3 + 2・1/3 = 4/3。 -/
theorem expectation_a₂ : expectation (fun ω ↦ a₂ ω) = 4 / 3 := by
  rw [expectation_eq]
  simp [a₂, a₁, rule]
  norm_num

/-- a₁ = 1 だから E(a₁) = 1。 -/
theorem expectation_a₁ : expectation (fun ω ↦ a₁ ω) = 1 := by
  rw [expectation_eq]
  simp [a₁]
  norm_num

/-- 期待値の線形性：E(X) = 10³E(a₁) + 10²E(a₂) + 10E(a₃) + E(a₄)。 -/
theorem expectation_X : expectation (fun ω ↦ X ω) =
    10 ^ 3 * expectation (fun ω ↦ a₁ ω) + 10 ^ 2 * expectation (fun ω ↦ a₂ ω) +
      10 * expectation (fun ω ↦ a₃ ω) + expectation (fun ω ↦ a₄ ω) := by
  simp only [expectation, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ ↦ ?_
  simp only [X]
  push_cast
  ring

/-- (4) (53)(54)/(55) Y の期待値は 20/9，(56)(57)(58)(59)/(60) X の期待値は 3460/3。 -/
theorem part4 : expectation (fun ω ↦ Y ω) = 20 / 9 ∧ expectation (fun ω ↦ X ω) = 3460 / 3 := by
  constructor
  · simp only [Y_eq]
    exact expectation_a₄
  · rw [expectation_X, expectation_a₁, expectation_a₂, expectation_a₃, expectation_a₄]
    norm_num

namespace Alt.HeadCount

/-- 2 倍になるのは表が出た最初の 2 回までだから，aₙ は，それまでに表が出た回数 k（2 回より多いときは
2 回とみなす）を用いて 2ᵏ と書ける。a₃ は 1，2 回目，a₄ は 1，2，3 回目の表の回数で決まる。 -/
theorem a₃_and_a₄_eq (ω : Fin 3 → Coin) :
    a₃ ω = 2 ^ min #{i : Fin 2 | ω i.castSucc = .heads} 2 ∧
      a₄ ω = 2 ^ min #{i | ω i = .heads} 2 := by
  decide +revert

/-- a₃ = 2 となるのは，1，2 回目のうち表がちょうど 1 回出るとき。 -/
theorem a₃_eq_two_iff (ω : Fin 3 → Coin) :
    a₃ ω = 2 ↔ #{i : Fin 2 | ω i.castSucc = .heads} = 1 := by
  rw [(a₃_and_a₄_eq ω).1, Nat.pow_eq_self_iff (by norm_num)]
  omega

/-- a₄ = 4 となるのは，3 回のうち表がちょうど 2 回か 3 回出るとき。 -/
theorem a₄_eq_four_iff (ω : Fin 3 → Coin) :
    a₄ ω = 4 ↔ #{i | ω i = .heads} = 2 ∨ #{i | ω i = .heads} = 3 := by
  have h : #{i | ω i = .heads} ≤ 3 := card_le_univ _
  rw [(a₃_and_a₄_eq ω).2, show 4 = 2 ^ 2 by rfl, Nat.pow_right_inj (le_refl 2)]
  omega

/-- 反復試行の確率：硬貨を n 回投げて表がちょうど k 回出る確率は ₙCₖ (1/3)ᵏ (2/3)ⁿ⁻ᵏ。 -/
theorem sum_prod_coinProb (n k : ℕ) :
    ∑ ω : Fin n → Coin with #{i | ω i = .heads} = k, ∏ i, coinProb (ω i) =
      n.choose k * (1 / 3) ^ k * (2 / 3) ^ (n - k) := by
  have h := NyushiMath.sum_prod_card_filter_eq (n := n) (fun c ↦ c = .heads) coinProb k
  rwa [show ({c | c = .heads} : Finset Coin) = {.heads} by decide,
    show ({c | ¬c = .heads} : Finset Coin) = {.tails} by decide, sum_singleton,
    sum_singleton] at h

/-- (1) 別解（表の回数）：a₃ = 2 である確率は 4/9，a₄ = 4 である確率は 7/27。 -/
theorem part1 : prob (fun ω ↦ a₃ ω = 2) = 4 / 9 ∧ prob (fun ω ↦ a₄ ω = 4) = 7 / 27 := by
  constructor
  · -- 3 回目の結果はどちらでもよく，1，2 回目で表がちょうど 1 回出る
    simp only [a₃_eq_two_iff, prob, weight]
    rw [NyushiMath.sum_filter_prod_snoc]
    simp only [Fin.snoc_castSucc, sum_prod_coinProb]
    rw [← sum_mul, show ∑ c, coinProb c = 1 by decide +kernel, Nat.choose_one_right]
    norm_num
  · -- 表が 2 回の場合と 3 回の場合は排反
    simp only [a₄_eq_four_iff, prob, weight]
    rw [filter_or, sum_union (disjoint_filter.2 fun ω _ h₁ h₂ ↦ by omega), sum_prod_coinProb,
      sum_prod_coinProb, Nat.choose_self, show Nat.choose 3 2 = 3 by rfl]
    norm_num

end Alt.HeadCount

namespace Alt.Recurrence

/-- a が 1，2，4 のいずれかのとき，a から規則 Aₙ で得られる値の期待値は，a ≦ 2 なら
2a・1/3 + a・2/3 = 4a/3，a = 4 なら 4 = 4a/3 - 4/3。 -/
theorem sum_rule {a : ℕ} (ha : a ∈ ({1, 2, 4} : Finset ℕ)) :
    ∑ c, (rule a c : ℚ) * coinProb c = 4 / 3 * a - 4 / 3 * if a = 4 then 1 else 0 := by
  rw [show (univ : Finset Coin) = {.heads, .tails} by decide, sum_pair (by decide)]
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> simp [rule, coinProb] <;> norm_num

/-- 期待値の漸化式：i 回目の結果によらない aₙ₋₁ = f（値は 1，2，4 のいずれか）から，i 回目の結果で
規則 Aₙ により aₙ を定めると，E(aₙ) = 4/3 E(aₙ₋₁) - 4/3 P(aₙ₋₁ = 4)。 -/
theorem expectation_rule {f : (Fin 3 → Coin) → ℕ} (i : Fin 3)
    (hf : ∀ ω, f ω ∈ ({1, 2, 4} : Finset ℕ))
    (hi : ∀ c τ, f (i.insertNth c τ) = f (i.insertNth .heads τ)) :
    expectation (fun ω ↦ rule (f ω) (ω i)) =
      4 / 3 * expectation (fun ω ↦ f ω) - 4 / 3 * prob (fun ω ↦ f ω = 4) := by
  -- i 回目の結果 c と残りの 2 回の結果 τ に分けて和をとる
  have hsum (g : (Fin 3 → Coin) → ℚ) : expectation g =
      ∑ τ : Fin 2 → Coin, (∑ c, g (i.insertNth c τ) * coinProb c) * ∏ j, coinProb (τ j) := by
    rw [expectation, ← (Fin.insertNthEquiv (fun _ ↦ Coin) i).sum_comp, Fintype.sum_prod_type_right]
    simp [weight, Fin.prod_univ_succAbove _ i, sum_mul, mul_assoc]
  have hone : ∑ c, coinProb c = 1 := by decide +kernel
  rw [prob_eq_expectation, hsum, hsum, hsum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [Fin.insertNth_apply_same, hi, ← mul_sum, hone, sum_rule (hf _)]
  ring

/-- (4) 別解（期待値の漸化式）：Y の期待値は 20/9，X の期待値は 3460/3。 -/
theorem part4 : expectation (fun ω ↦ Y ω) = 20 / 9 ∧ expectation (fun ω ↦ X ω) = 3460 / 3 := by
  -- a₁ = 1，a₂ ≦ 2，P(a₃ = 4) = 1/9 から，E(a₂)，E(a₃)，E(a₄) を順に求める
  have h₂ : expectation (fun ω ↦ a₂ ω) = 4 / 3 := by
    have h : prob (fun ω ↦ a₁ ω = 4) = 0 := by simp [prob, a₁]
    refine (expectation_rule 0 (fun ω ↦ by simp [a₁]) fun _ _ ↦ rfl).trans ?_
    rw [expectation_a₁, h]
    norm_num
  have h₃ : expectation (fun ω ↦ a₃ ω) = 16 / 9 := by
    have h : prob (fun ω ↦ a₂ ω = 4) = 0 := by
      have h' : ∀ ω, a₂ ω ≠ 4 := by decide
      simp [prob, h']
    refine (expectation_rule 1 a₂_mem fun _ _ ↦ rfl).trans ?_
    rw [h₂, h]
    norm_num
  have h₄ : expectation (fun ω ↦ a₄ ω) = 20 / 9 := by
    refine (expectation_rule 2 a₃_mem fun _ _ ↦ rfl).trans ?_
    rw [h₃, prob_a₃_eq_four]
    norm_num
  constructor
  · simp only [Y_eq]
    exact h₄
  · rw [expectation_X, expectation_a₁, h₂, h₃, h₄]
    norm_num

end Alt.Recurrence

end NyushiMath.Keio.Y2026.Economics.Problem03
