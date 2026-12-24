module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.InclusionExclusion

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem01/README.md)

さいころを 3 回投げた結果を `ω : Fin 3 → Fin 6` で表す（`ω 0`，`ω 1`，`ω 2` が順に 1，2，3 回目の結果で，
出た目は `ω i + 1`）。問題文の X₁，X₂，X₃ は `X ω 0`，`X ω 1`，`X ω 2` である。
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem01

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- i + 1 回目に出る目 X_{i+1}（i = 0，1，2）。 -/
def X (ω : Fin 3 → Fin 6) (i : Fin 3) : ℕ := face (ω i)

/-- 事象 E の確率：さいころを 3 回投げた結果の 6³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ 3

/-- 積 X₁X₂X₃ が素数 p の倍数でないのは，3 回とも p の倍数でない目が出るとき。 -/
theorem not_prime_dvd_prod_iff {p : ℕ} (hp : p.Prime) (ω : Fin 3 → Fin 6) :
    ¬ p ∣ X ω 0 * X ω 1 * X ω 2 ↔ ∀ i, ¬ p ∣ face (ω i) := by
  simp [hp.dvd_mul, Fin.forall_fin_succ, X, and_assoc]

/-- 積 X₁X₂X₃ が 10 の倍数であるのは，2 の倍数かつ 5 の倍数のとき（10 = 2・5 で，2 と 5 は互いに素）。 -/
theorem ten_dvd_iff (n : ℕ) : 10 ∣ n ↔ 2 ∣ n ∧ 5 ∣ n := by
  omega

/-- 積 X₁X₂X₃ が 2 の倍数でない（3 回とも奇数の目が出る）のは 3³ 通り。 -/
theorem card_not_two_dvd : #{ω | ¬ 2 ∣ X ω 0 * X ω 1 * X ω 2} = 3 ^ 3 := by
  simp only [not_prime_dvd_prod_iff Nat.prime_two]
  rw [NyushiMath.card_forall fun _ d ↦ ¬ 2 ∣ face d,
    show #{d | ¬ 2 ∣ face d} = 3 by decide, prod_const, card_univ, Fintype.card_fin]

/-- 積 X₁X₂X₃ が 5 の倍数でない（3 回とも 5 以外の目が出る）のは 5³ 通り。 -/
theorem card_not_five_dvd : #{ω | ¬ 5 ∣ X ω 0 * X ω 1 * X ω 2} = 5 ^ 3 := by
  simp only [not_prime_dvd_prod_iff Nat.prime_five]
  rw [NyushiMath.card_forall fun _ d ↦ ¬ 5 ∣ face d,
    show #{d | ¬ 5 ∣ face d} = 5 by decide, prod_const, card_univ, Fintype.card_fin]

/-- 積 X₁X₂X₃ が 2 の倍数でも 5 の倍数でもない（3 回とも 1 または 3 の目が出る）のは 2³ 通り。 -/
theorem card_not_two_dvd_and_not_five_dvd :
    #{ω | ¬ 2 ∣ X ω 0 * X ω 1 * X ω 2 ∧ ¬ 5 ∣ X ω 0 * X ω 1 * X ω 2} = 2 ^ 3 := by
  simp only [not_prime_dvd_prod_iff Nat.prime_two, not_prime_dvd_prod_iff Nat.prime_five,
    ← forall_and]
  rw [NyushiMath.card_forall fun _ d ↦ ¬ 2 ∣ face d ∧ ¬ 5 ∣ face d,
    show #{d | ¬ 2 ∣ face d ∧ ¬ 5 ∣ face d} = 2 by decide, prod_const, card_univ, Fintype.card_fin]

/-- さいころを 3 回投げた結果は全部で 6³ 通り。 -/
theorem card_all : #(univ : Finset (Fin 3 → Fin 6)) = 6 ^ 3 := by
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- 積 X₁X₂X₃ が 10 の倍数になるのは 6³ - (3³ + 5³ - 2³) = 72 通り（余事象「2 の倍数でない，または
5 の倍数でない」に包除原理を使う）。 -/
theorem card_ten_dvd : #{ω | 10 ∣ X ω 0 * X ω 1 * X ω 2} = 72 := by
  have h₁ := card_filter_add_card_filter_not (s := univ)
    fun ω : Fin 3 → Fin 6 ↦ 10 ∣ X ω 0 * X ω 1 * X ω 2
  have h₂ := card_union_add_card_inter
    ({ω | ¬ 2 ∣ X ω 0 * X ω 1 * X ω 2} : Finset (Fin 3 → Fin 6))
    {ω | ¬ 5 ∣ X ω 0 * X ω 1 * X ω 2}
  rw [← filter_or, ← filter_and, card_not_two_dvd, card_not_five_dvd,
    card_not_two_dvd_and_not_five_dvd] at h₂
  simp only [ten_dvd_iff, not_and_or, card_all] at h₁ ⊢
  omega

/-- 2 つの目 a + 1，b + 1 の和が 6 の倍数になる組は (1, 5)，(2, 4)，(3, 3)，(4, 2)，(5, 1)，(6, 6)
の 6 通り。つまり一方の目を決めると他方がただ 1 つ決まり，`Fin 6` の（6 を法とする）計算で
b = 4 - a と書ける。 -/
theorem six_dvd_face_add_iff (a b : Fin 6) : 6 ∣ face a + face b ↔ b = 4 - a := by
  revert a b
  decide

/-- 続く 2 回（3 回目の次は 1 回目とみる）の目の和が 6 の倍数になるのは 6・6 通り：その 2 回の目の組が
6 通り，残りの 1 回の目が 6 通り。 -/
theorem card_one_pair (i : Fin 3) : #{ω | 6 ∣ X ω i + X ω (i + 1)} = 6 * 6 := by
  have h : #{ω | 6 ∣ X ω i + X ω (i + 1)} = #(univ : Finset (Fin 6 × Fin 6)) := by
    simp only [X, six_dvd_face_add_iff]
    refine card_nbij' (fun ω ↦ (ω i, ω (i + 2)))
      (fun p k ↦ if k = i then p.1 else if k = i + 1 then 4 - p.1 else p.2) ?_ ?_ ?_ ?_
    · simp
    · intro p _
      simp
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      funext k
      obtain rfl | rfl | rfl : k = i ∨ k = i + 1 ∨ k = i + 2 := by omega
      · simp
      · simp [hω]
      · simp
    · intro p _
      simp
  rw [h, card_univ, Fintype.card_prod, Fintype.card_fin]

/-- 続く 2 組の和がともに 6 の倍数になるのは 6 通り：(1, 5, 1)，(2, 4, 2)，(3, 3, 3)，(4, 2, 4)，
(5, 1, 5)，(6, 6, 6) のように，1 つの目を決めると残りの 2 つの目が決まる。 -/
theorem card_two_pairs (i : Fin 3) :
    #{ω | 6 ∣ X ω i + X ω (i + 1) ∧ 6 ∣ X ω (i + 1) + X ω (i + 2)} = 6 := by
  have h : #{ω | 6 ∣ X ω i + X ω (i + 1) ∧ 6 ∣ X ω (i + 1) + X ω (i + 2)} =
      #(univ : Finset (Fin 6)) := by
    simp only [X, six_dvd_face_add_iff]
    refine card_nbij' (fun ω ↦ ω i) (fun a k ↦ if k = i + 1 then 4 - a else a) ?_ ?_ ?_ ?_
    · simp
    · intro a _
      simp
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      funext k
      obtain rfl | rfl | rfl : k = i ∨ k = i + 1 ∨ k = i + 2 := by omega
      · simp
      · simp [hω.1]
      · simp [hω.2, hω.1]
    · intro a _
      simp
  rw [h, card_univ, Fintype.card_fin]

/-- 3 組の和がすべて 6 の倍数になるのは (3, 3, 3)，(6, 6, 6) の 2 通り。 -/
theorem card_three_pairs :
    #{ω | (6 ∣ X ω 0 + X ω 1 ∧ 6 ∣ X ω 1 + X ω 2) ∧ 6 ∣ X ω 2 + X ω 0} = 2 := by
  have h : ({ω | (6 ∣ X ω 0 + X ω 1 ∧ 6 ∣ X ω 1 + X ω 2) ∧ 6 ∣ X ω 2 + X ω 0} :
      Finset (Fin 3 → Fin 6)) = {fun _ ↦ 2, fun _ ↦ 5} := by
    ext ω
    simp only [X, six_dvd_face_add_iff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      funext_iff, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.forall_iff, and_true]
    omega
  rw [h, card_pair fun h ↦ absurd (congrFun h 0) (by decide)]

/-- 3 組の和の少なくとも 1 つが 6 の倍数になるのは 36・3 - 6・3 + 2 = 92 通り（包除原理）。 -/
theorem card_some_pair :
    #{ω | (6 ∣ X ω 0 + X ω 1 ∨ 6 ∣ X ω 1 + X ω 2) ∨ 6 ∣ X ω 2 + X ω 0} = 92 := by
  have h := NyushiMath.ncard_union_three
    (finite_toSet ({ω | 6 ∣ X ω 0 + X ω 1} : Finset (Fin 3 → Fin 6)))
    (finite_toSet {ω | 6 ∣ X ω 1 + X ω 2}) (finite_toSet {ω | 6 ∣ X ω 2 + X ω 0})
  simp only [← coe_union, ← coe_inter, Set.ncard_coe_finset, ← filter_or, ← filter_and] at h
  have a₀ : #{ω | 6 ∣ X ω 0 + X ω 1} = 6 * 6 := card_one_pair 0
  have a₁ : #{ω | 6 ∣ X ω 1 + X ω 2} = 6 * 6 := card_one_pair 1
  have a₂ : #{ω | 6 ∣ X ω 2 + X ω 0} = 6 * 6 := card_one_pair 2
  have b₀ : #{ω | 6 ∣ X ω 0 + X ω 1 ∧ 6 ∣ X ω 1 + X ω 2} = 6 := card_two_pairs 0
  have b₁ : #{ω | 6 ∣ X ω 1 + X ω 2 ∧ 6 ∣ X ω 2 + X ω 0} = 6 := card_two_pairs 1
  have b₂ : #{ω | 6 ∣ X ω 2 + X ω 0 ∧ 6 ∣ X ω 0 + X ω 1} = 6 := card_two_pairs 2
  rw [a₀, a₁, a₂, b₀, b₁, b₂, card_three_pairs] at h
  omega

/-- 3 組の和がいずれも 6 の倍数にならないのは 6³ - 92 = 124 通り（余事象）。 -/
theorem card_no_pair :
    #{ω | ¬ 6 ∣ X ω 0 + X ω 1 ∧ ¬ 6 ∣ X ω 1 + X ω 2 ∧ ¬ 6 ∣ X ω 2 + X ω 0} = 124 := by
  have h := card_filter_add_card_filter_not (s := univ) fun ω : Fin 3 → Fin 6 ↦
    (6 ∣ X ω 0 + X ω 1 ∨ 6 ∣ X ω 1 + X ω 2) ∨ 6 ∣ X ω 2 + X ω 0
  simp only [not_or, and_assoc, card_some_pair, card_all] at h
  omega

/-- (ア) 積 X₁X₂X₃ が 10 の倍数になる確率は 1/3。(イ) 和 X₁ + X₂，X₂ + X₃，X₃ + X₁ がいずれも
6 の倍数にならない確率は 31/54。 -/
theorem main :
    prob (fun ω ↦ 10 ∣ X ω 0 * X ω 1 * X ω 2) = 1 / 3 ∧
      prob (fun ω ↦ ¬ 6 ∣ X ω 0 + X ω 1 ∧ ¬ 6 ∣ X ω 1 + X ω 2 ∧ ¬ 6 ∣ X ω 2 + X ω 0) =
        31 / 54 := by
  constructor
  · rw [prob, card_ten_dvd]
    norm_num
  · rw [prob, card_no_pair]
    norm_num

namespace Alt.CaseSplit

/-- 5 の目がちょうど k 回出て，積 X₁X₂X₃ が 2 の倍数になる場合の数と，5 の目がちょうど k 回出て
3 回とも奇数の目が出る場合の数 ₃Cₖ・2³⁻ᵏ（残りの 3 - k 回は 1 または 3）の和は，5 の目がちょうど
k 回出る場合の数 ₃Cₖ・5³⁻ᵏ。 -/
theorem card_five_eq_and_two_dvd (k : ℕ) :
    #{ω | #{i | 5 ∣ face (ω i)} = k ∧ 2 ∣ X ω 0 * X ω 1 * X ω 2} +
      Nat.choose 3 k * 2 ^ (3 - k) = Nat.choose 3 k * 5 ^ (3 - k) := by
  have h₁ := NyushiMath.card_card_filter_eq (n := 3) (fun d : Fin 6 ↦ 5 ∣ face d) k
  have h₂ := NyushiMath.card_forall_and_card_filter_eq (n := 3)
    (fun d : Fin 6 ↦ ¬ 2 ∣ face d) (fun d ↦ 5 ∣ face d) k
  rw [show #{d | 5 ∣ face d} = 1 by decide, show #{d | ¬ 5 ∣ face d} = 5 by decide, one_pow,
    mul_one] at h₁
  rw [show #{d | ¬ 2 ∣ face d ∧ 5 ∣ face d} = 1 by decide,
    show #{d | ¬ 2 ∣ face d ∧ ¬ 5 ∣ face d} = 2 by decide, one_pow, mul_one] at h₂
  rw [← h₁, ← h₂, ← card_filter_add_card_filter_not (s := {ω | #{i | 5 ∣ face (ω i)} = k})
    fun ω : Fin 3 → Fin 6 ↦ 2 ∣ X ω 0 * X ω 1 * X ω 2, filter_filter, filter_filter]
  simp only [not_prime_dvd_prod_iff Nat.prime_two, and_comm]

/-- 積 X₁X₂X₃ が 5 の倍数であるのは，5 の目が 1 回，2 回，3 回のいずれかだけ出るとき。 -/
theorem five_dvd_iff (ω : Fin 3 → Fin 6) :
    5 ∣ X ω 0 * X ω 1 * X ω 2 ↔ #{i | 5 ∣ face (ω i)} ∈ ({1, 2, 3} : Finset ℕ) := by
  have hle : #{i | 5 ∣ face (ω i)} ≤ 3 := card_le_univ _
  have h₀ : ¬ 5 ∣ X ω 0 * X ω 1 * X ω 2 ↔ #{i | 5 ∣ face (ω i)} = 0 := by
    rw [not_prime_dvd_prod_iff Nat.prime_five, card_eq_zero, filter_eq_empty_iff]
    simp
  simp only [mem_insert, mem_singleton]
  omega

/-- 積 X₁X₂X₃ が 10 の倍数になるのは，5 の目が 1 回，2 回，3 回出るときの順に 63，9，0 通りで，
合わせて 72 通り。 -/
theorem card_ten_dvd : #{ω | 10 ∣ X ω 0 * X ω 1 * X ω 2} = 63 + 9 + 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun ω : Fin 3 → Fin 6 ↦ #{i | 5 ∣ face (ω i)})
    (t := {1, 2, 3}) fun ω hω ↦ by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ten_dvd_iff] at hω
      exact (five_dvd_iff ω).1 hω.2]
  have h (k : ℕ) (hk : k ∈ ({1, 2, 3} : Finset ℕ)) :
      #{ω ∈ ({ω | 10 ∣ X ω 0 * X ω 1 * X ω 2} : Finset (Fin 3 → Fin 6)) |
        #{i | 5 ∣ face (ω i)} = k} =
      #{ω | #{i | 5 ∣ face (ω i)} = k ∧ 2 ∣ X ω 0 * X ω 1 * X ω 2} := by
    rw [filter_filter]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and, ten_dvd_iff, five_dvd_iff]
    constructor
    · rintro ⟨⟨h₂, _⟩, rfl⟩
      exact ⟨rfl, h₂⟩
    · rintro ⟨rfl, h₂⟩
      exact ⟨⟨h₂, hk⟩, rfl⟩
  rw [sum_congr rfl h, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have h₁ : _ + 3 * 2 ^ 2 = 3 * 5 ^ 2 := card_five_eq_and_two_dvd 1
  have h₂ : _ + 3 * 2 ^ 1 = 3 * 5 ^ 1 := card_five_eq_and_two_dvd 2
  have h₃ : _ + 1 * 2 ^ 0 = 1 * 5 ^ 0 := card_five_eq_and_two_dvd 3
  omega

/-- 1 回目の目を決めたとき，X₁ + X₂，X₁ + X₃ がともに 6 の倍数にならない 5² 通りのうち，X₂ + X₃ が
6 の倍数になるものは，X₁ = 3，6 なら 5 通り，それ以外なら 4 通り（X₂ は，X₁ との和が 6 の倍数になる
目と X₁ に等しい目以外）。 -/
theorem card_pair_of_first (d : Fin 6) :
    #{τ : Fin 2 → Fin 6 | (∀ i, τ i ≠ 4 - d) ∧ τ 1 = 4 - τ 0} =
      if d = 2 ∨ d = 5 then 5 else 4 := by
  have h : #{τ : Fin 2 → Fin 6 | (∀ i, τ i ≠ 4 - d) ∧ τ 1 = 4 - τ 0} =
      #{b : Fin 6 | b ≠ 4 - d ∧ b ≠ d} := by
    refine card_nbij' (fun τ ↦ τ 0) (fun b ↦ ![b, 4 - b]) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.forall_fin_two] at hτ ⊢
      refine ⟨hτ.1.1, fun h ↦ hτ.1.2 ?_⟩
      rw [hτ.2, h]
    · intro b hb
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Fin.forall_fin_two] at hb ⊢
      exact ⟨⟨hb.1, fun h ↦ hb.2 (sub_right_injective h)⟩, rfl⟩
    · intro τ hτ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hτ
      funext i
      fin_cases i
      · rfl
      · exact hτ.2.symm
    · intro b _
      rfl
  rw [h]
  revert d
  decide

/-- 1 回目の目を決めたとき，3 組の和がいずれも 6 の倍数にならない X₂，X₃ の組は，X₁ = 3，6 なら
5² - 5 = 20 通り，それ以外なら 5² - 4 = 21 通り。 -/
theorem card_no_pair_of_first (d : Fin 6) :
    #{τ : Fin 2 → Fin 6 | ¬ 6 ∣ face d + face (τ 0) ∧ ¬ 6 ∣ face (τ 0) + face (τ 1) ∧
      ¬ 6 ∣ face (τ 1) + face d} = if d = 2 ∨ d = 5 then 20 else 21 := by
  have h₁ : #{τ : Fin 2 → Fin 6 | ∀ i, τ i ≠ 4 - d} = 5 ^ 2 := by
    rw [NyushiMath.card_forall fun _ x ↦ x ≠ 4 - d]
    simp [filter_ne']
  have h₂ := card_filter_add_card_filter_not (s := {τ : Fin 2 → Fin 6 | ∀ i, τ i ≠ 4 - d})
    fun τ ↦ τ 1 = 4 - τ 0
  rw [filter_filter, filter_filter, h₁, card_pair_of_first] at h₂
  have h₃ : ({τ | ¬ 6 ∣ face d + face (τ 0) ∧ ¬ 6 ∣ face (τ 0) + face (τ 1) ∧
      ¬ 6 ∣ face (τ 1) + face d} : Finset (Fin 2 → Fin 6)) =
      ({τ | (∀ i, τ i ≠ 4 - d) ∧ ¬ τ 1 = 4 - τ 0} : Finset (Fin 2 → Fin 6)) := by
    ext τ
    have h₄ : d = 4 - τ 1 ↔ τ 1 = 4 - d := by
      rw [← six_dvd_face_add_iff, add_comm, six_dvd_face_add_iff]
    simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_two, six_dvd_face_add_iff, h₄]
    tauto
  rw [h₃]
  split_ifs at h₂ ⊢ <;> omega

/-- 3 組の和がいずれも 6 の倍数にならないのは 21・4 + 20・2 = 124 通り（1 回目の目で場合分け）。 -/
theorem card_no_pair :
    #{ω | ¬ 6 ∣ X ω 0 + X ω 1 ∧ ¬ 6 ∣ X ω 1 + X ω 2 ∧ ¬ 6 ∣ X ω 2 + X ω 0} =
      21 * 4 + 20 * 2 := by
  rw [NyushiMath.card_filter_cons]
  refine (sum_congr rfl fun d _ ↦ card_no_pair_of_first d).trans ?_
  decide

/-- 別解（場合分けによる直接の数え上げ）：(ア) 積 X₁X₂X₃ が 10 の倍数になる確率は，5 の目が出る回数で
場合分けして 1/3。(イ) 和 X₁ + X₂，X₂ + X₃，X₃ + X₁ がいずれも 6 の倍数にならない確率は，X₁ の値で
場合分けして 31/54。 -/
theorem main :
    prob (fun ω ↦ 10 ∣ X ω 0 * X ω 1 * X ω 2) = 1 / 3 ∧
      prob (fun ω ↦ ¬ 6 ∣ X ω 0 + X ω 1 ∧ ¬ 6 ∣ X ω 1 + X ω 2 ∧ ¬ 6 ∣ X ω 2 + X ω 0) =
        31 / 54 := by
  constructor
  · rw [prob, card_ten_dvd]
    norm_num
  · rw [prob, card_no_pair]
    norm_num

end Alt.CaseSplit

end NyushiMath.Jikei.Y2025.Medicine.Problem01
