module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem04/README.md)

コインを 12 回投げた結果を `ω : Fin 12 → Bool` で表す。`ω i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2¹² 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem04

open Finset

/-- コインを1枚投げたときの得点：表が出れば 1 点，裏が出れば -1 点。 -/
def score (c : Bool) : ℤ := if c then 1 else -1

/-- 1 回目から k 回目までの合計得点 S_k（i + 1 回目が k 回目以前，つまり i < k の回の得点の和）。 -/
def S (k : ℕ) (ω : Fin 12 → Bool) : ℤ := ∑ i with i.val < k, score (ω i)

/-- 事象 E の確率：2¹² 通りの結果 ω（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (E : (Fin 12 → Bool) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 2 ^ 12

/-- (2) (ii) の対象：S₁₂ = 0 であったとき，S₁，S₂，…，S₁₁ がすべて負である条件付き確率。 -/
def condProb : ℚ :=
  prob (fun ω ↦ S 12 ω = 0 ∧ ∀ k ∈ Icc (1 : ℕ) 11, S k ω < 0) / prob (fun ω ↦ S 12 ω = 0)

/-- (1) 正の整数 n について ₂ₙCₙ - ₂ₙCₙ₋₁ = ₂ₙCₙ / (n + 1)。 -/
theorem part1 (n : ℕ) (hn : 0 < n) :
    ((2 * n).choose n : ℚ) - (2 * n).choose (n - 1) = (2 * n).choose n / (n + 1) := by
  have h : ((2 * n).choose n : ℚ) * n = (2 * n).choose (n - 1) * (n + 1) := by
    have h := Nat.choose_succ_right_eq (2 * n) (n - 1)
    rw [Nat.sub_add_cancel hn, show 2 * n - (n - 1) = n + 1 by omega] at h
    exact_mod_cast h
  have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hn']
  linear_combination h

/-- n 回投げた結果 τ の，1 回目から k 回目までの合計得点（n = 12 のとき S_k）。 -/
def T {n : ℕ} (k : ℕ) (τ : Fin n → Bool) : ℤ := ∑ i with i.val < k, score (τ i)

/-- n 回の合計得点は，表の回数を u とすると 2u - n（表 u 回で u 点，裏 n - u 回で -(n - u) 点）。 -/
theorem T_eq {n : ℕ} (τ : Fin n → Bool) : T n τ = 2 * #{i | τ i = true} - n := by
  have h (i : Fin n) : score (τ i) = 2 * (if τ i = true then 1 else 0) - 1 := by
    cases τ i <;> rfl
  simp only [T, Fin.is_lt, filter_true, h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- n 回の合計得点が 2u - n となるのは表がちょうど u 回出るときで，ₙCᵤ 通り。 -/
theorem card_T_eq (n u : ℕ) : #{τ : Fin n → Bool | T n τ = 2 * u - n} = n.choose u := by
  have h := NyushiMath.card_card_filter_eq (n := n) (fun b : Bool ↦ b = true) u
  have h₁ : #{a : Bool | a = true} = 1 := rfl
  have h₂ : #{a : Bool | ¬a = true} = 1 := rfl
  rw [h₁, h₂, one_pow, one_pow, mul_one, mul_one] at h
  rw [← h]
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, T_eq]
  omega

/-- S₁₂ = 0 となるのは表と裏が 6 回ずつ出るときで，₁₂C₆ = 924 通り。 -/
theorem card_S_eq_zero : #{ω | S 12 ω = 0} = 924 :=
  card_T_eq 12 6

/-- (2) (i) S₁₂ = 0 となる確率は 231/1024。 -/
theorem part2_1 : prob (fun ω ↦ S 12 ω = 0) = 231 / 1024 := by
  rw [prob, card_S_eq_zero]
  norm_num

/-- n 回投げたあとに d を出したとき，n 回目までの合計得点は変わらない。 -/
theorem T_snoc_of_le {n k : ℕ} (hk : k ≤ n) (τ : Fin n → Bool) (d : Bool) :
    T k (Fin.snoc τ d : Fin (n + 1) → Bool) = T k τ := by
  unfold T
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, hk]

/-- n 回投げたあとに d を出したとき，n + 1 回目までの合計得点は d の得点だけ増える。 -/
theorem T_snoc_succ {n : ℕ} (τ : Fin n → Bool) (d : Bool) :
    T (n + 1) (Fin.snoc τ d : Fin (n + 1) → Bool) = T n τ + score d := by
  unfold T
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- 得点のグラフで，1 回目から n 回目までずっと横軸より下にあって点 (n, x) に至る経路の数。 -/
def pathCount (n : ℕ) (x : ℤ) : ℕ :=
  #{τ : Fin n → Bool | T n τ = x ∧ ∀ k ∈ Icc (1 : ℕ) n, T k τ < 0}

/-- 0 回目には原点にいる。 -/
theorem pathCount_zero (x : ℤ) : pathCount 0 x = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · simp [pathCount, T, h]
  · simp [pathCount, T, h, Ne.symm h]

/-- 横軸より下の点 (n + 1, x) に至る経路の数は，1 つ前の点 (n, x - 1)，(n, x + 1) に至る経路の数の和。
横軸上とその上の点に至る経路はない。 -/
theorem pathCount_succ (n : ℕ) (x : ℤ) :
    pathCount (n + 1) x = if x < 0 then pathCount n (x - 1) + pathCount n (x + 1) else 0 := by
  have h (τ : Fin n → Bool) (d : Bool) :
      (T (n + 1) (Fin.snoc τ d : Fin (n + 1) → Bool) = x ∧
        ∀ k ∈ Icc (1 : ℕ) (n + 1), T k (Fin.snoc τ d : Fin (n + 1) → Bool) < 0) ↔
      x < 0 ∧ T n τ = x - score d ∧ ∀ k ∈ Icc (1 : ℕ) n, T k τ < 0 := by
    have hI : (∀ k ∈ Icc (1 : ℕ) (n + 1), T k (Fin.snoc τ d : Fin (n + 1) → Bool) < 0) ↔
        T n τ + score d < 0 ∧ ∀ k ∈ Icc (1 : ℕ) n, T k τ < 0 := by
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), forall_mem_insert, T_snoc_succ]
      refine and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_
      rw [T_snoc_of_le (mem_Icc.1 hk).2]
    rw [hI, T_snoc_succ, eq_sub_iff_add_eq]
    constructor
    · rintro ⟨rfl, h₁, h₂⟩
      exact ⟨h₁, rfl, h₂⟩
    · rintro ⟨h₁, rfl, h₂⟩
      exact ⟨rfl, h₁, h₂⟩
  rw [pathCount, NyushiMath.card_filter_snoc]
  simp only [h, Fintype.sum_bool]
  split_ifs with hx
  · simp [hx, pathCount, score]
  · simp [hx]

/-- 経路の数を順に書き込んでいくと，点 (11, -1) に至る経路は 42 通り。各回の経路の数は
（得点 -1，-2，-3，… の順。通らない点は省く）
1 回目：1，2 回目：1（-2），3 回目：1，1（-1，-3），4 回目：2，1，5 回目：2，3，1，6 回目：5，4，1，
7 回目：5，9，5，1，8 回目：14，14，6，1，9 回目：14，28，20，7，1，10 回目：42，48，27，8，1，
11 回目：42，…。 -/
theorem pathCount_eleven : pathCount 11 (-1) = 42 := by
  simp [pathCount_succ, pathCount_zero]

/-- n + 1 回の合計得点が 0 で，1 回目から n 回目までの合計得点がすべて負となる結果は，横軸より下を
通って点 (n, -1) に至る経路のあとに n + 1 回目で表を出したもの。 -/
theorem card_T_eq_zero_and_neg {n : ℕ} (hn : 1 ≤ n) :
    #{ω : Fin (n + 1) → Bool | T (n + 1) ω = 0 ∧ ∀ k ∈ Icc (1 : ℕ) n, T k ω < 0} =
      pathCount n (-1) := by
  have h (τ : Fin n → Bool) (d : Bool) :
      (T (n + 1) (Fin.snoc τ d : Fin (n + 1) → Bool) = 0 ∧
        ∀ k ∈ Icc (1 : ℕ) n, T k (Fin.snoc τ d : Fin (n + 1) → Bool) < 0) ↔
      d = true ∧ T n τ = -1 ∧ ∀ k ∈ Icc (1 : ℕ) n, T k τ < 0 := by
    have hI : (∀ k ∈ Icc (1 : ℕ) n, T k (Fin.snoc τ d : Fin (n + 1) → Bool) < 0) ↔
        ∀ k ∈ Icc (1 : ℕ) n, T k τ < 0 :=
      forall₂_congr fun k hk ↦ by rw [T_snoc_of_le (mem_Icc.1 hk).2]
    rw [hI, T_snoc_succ, ← and_assoc]
    refine and_congr_left fun hneg ↦ ?_
    have h' := hneg n (by simp [hn])
    cases d <;> simp [score] <;> omega
  rw [NyushiMath.card_filter_snoc]
  simp only [h, Fintype.sum_bool]
  simp [pathCount]

/-- S₁₂ = 0 で S₁，…，S₁₁ がすべて負となる結果は，横軸より下を通って点 (11, -1) に至る経路のあとに
12 回目で表を出したもの。 -/
theorem card_S_eq_zero_and_neg :
    #{ω | S 12 ω = 0 ∧ ∀ k ∈ Icc (1 : ℕ) 11, S k ω < 0} = pathCount 11 (-1) :=
  card_T_eq_zero_and_neg (by norm_num)

/-- 条件付き確率は，S₁₂ = 0 となる 924 通りのうち S₁，…，S₁₁ がすべて負となるものの割合。 -/
theorem condProb_eq : condProb = pathCount 11 (-1) / 924 := by
  rw [condProb, prob, prob, card_S_eq_zero, card_S_eq_zero_and_neg]
  exact div_div_div_cancel_right₀ (by norm_num) _ _

/-- (2) (ii) S₁₂ = 0 であったとき，S₁，S₂，…，S₁₁ がすべて負である確率は 1/22。 -/
theorem part2_2 : condProb = 1 / 22 := by
  rw [condProb_eq, pathCount_eleven]
  norm_num

namespace Alt.Reflection

/-- 1 回目に d を出したとき，k + 1 回目までの合計得点は，残りの k 回の合計得点に d の得点を足したもの。 -/
theorem T_cons_succ {n : ℕ} (k : ℕ) (d : Bool) (τ : Fin n → Bool) :
    T (k + 1) (Fin.cons d τ : Fin (n + 1) → Bool) = score d + T k τ := by
  unfold T
  rw [sum_filter, sum_filter, Fin.sum_univ_succ]
  simp

/-- 高さ a の点から n 回で高さ b の点に至る経路の数。 -/
def pathCountFrom (n : ℕ) (a b : ℤ) : ℕ := #{τ : Fin n → Bool | a + T n τ = b}

/-- 高さ a の点から n 回で高さ b の点に至る経路のうち，横軸に達するものの数。 -/
def hitCount (n : ℕ) (a b : ℤ) : ℕ :=
  #{τ : Fin n → Bool | a + T n τ = b ∧ ∃ k : ℕ, k ≤ n ∧ 0 ≤ a + T k τ}

/-- 経路の数を 1 歩目で場合分けする。 -/
theorem pathCountFrom_succ (n : ℕ) (a b : ℤ) :
    pathCountFrom (n + 1) a b = ∑ d, pathCountFrom n (a + score d) b := by
  rw [pathCountFrom, NyushiMath.card_filter_cons]
  simp only [T_cons_succ, pathCountFrom, add_assoc]

/-- 横軸上の点から出る経路を横軸に関して折り返すと，高さ b の点に至る経路と高さ -b の点に至る経路が
1 対 1 に対応する。 -/
theorem pathCountFrom_zero_neg (n : ℕ) (b : ℤ) :
    pathCountFrom n 0 b = pathCountFrom n 0 (-b) := by
  have hT (τ : Fin n → Bool) : T n (fun i ↦ !τ i) = -T n τ := by
    unfold T
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by cases h : τ i <;> simp [score, h]
  refine card_nbij' (fun τ i ↦ !τ i) (fun τ i ↦ !τ i) ?_ ?_ ?_ ?_
  · intro τ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hT] at h ⊢
    omega
  · intro τ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hT] at h ⊢
    omega
  · intro τ _
    simp
  · intro τ _
    simp

/-- 横軸上の点から出る経路はすべて「横軸に達する」経路なので，高さ b の点に至るものと高さ -b の点に
至るものは同じ数だけある。 -/
theorem hitCount_zero (n : ℕ) (b : ℤ) : hitCount n 0 b = pathCountFrom n 0 (-b) := by
  rw [← pathCountFrom_zero_neg, hitCount, pathCountFrom]
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  exact fun _ ↦ ⟨0, Nat.zero_le n, by simp [T]⟩

/-- 鏡像の原理：横軸上または横軸より下の点から，横軸に達して高さ b ≦ 0 の点に至る経路は，初めて横軸に
達したあとを横軸に関して折り返すと，高さ -b の点に至る経路と 1 対 1 に対応する。横軸に達するまでは
1 歩ずつ進め（帰納法），達したところで残りの経路全体を折り返す。 -/
theorem hitCount_eq (n : ℕ) {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) :
    hitCount n a b = pathCountFrom n a (-b) := by
  induction n generalizing a with
  | zero =>
    rcases ha.eq_or_lt with rfl | ha'
    · exact hitCount_zero 0 b
    have h₁ : ¬0 ≤ a := by omega
    have h₂ : a ≠ -b := by omega
    simp [hitCount, pathCountFrom, T, h₁, h₂]
  | succ n ih =>
    rcases ha.eq_or_lt with rfl | ha'
    · exact hitCount_zero (n + 1) b
    have hd (d : Bool) : hitCount n (a + score d) b = pathCountFrom n (a + score d) (-b) :=
      ih (by cases d <;> simp [score] <;> omega)
    rw [pathCountFrom_succ, ← sum_congr rfl fun d _ ↦ hd d, hitCount, NyushiMath.card_filter_cons]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [hitCount]
    congr 1
    ext τ
    simp only [mem_filter, mem_univ, true_and, T_cons_succ, add_assoc]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨_ | k, hk, h⟩
      · simp only [T, Nat.not_lt_zero, filter_false, sum_empty] at h
        omega
      · exact ⟨k, by omega, by rwa [T_cons_succ] at h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨k + 1, by omega, by rwa [T_cons_succ]⟩

/-- 横軸より下だけを通って点 (n + 1, -1) に至る経路は，1 回目に裏が出て点 (1, -1) を通るので，
点 (1, -1) から点 (n + 1, -1) に至る経路のうち横軸に達しないもの。 -/
theorem pathCount_add_hitCount (n : ℕ) :
    pathCount (n + 1) (-1) + hitCount n (-1) (-1) = pathCountFrom n (-1) (-1) := by
  have h (d : Bool) (τ : Fin n → Bool) :
      (T (n + 1) (Fin.cons d τ : Fin (n + 1) → Bool) = -1 ∧
        ∀ k ∈ Icc (1 : ℕ) (n + 1), T k (Fin.cons d τ : Fin (n + 1) → Bool) < 0) ↔
      d = false ∧ -1 + T n τ = -1 ∧ ¬∃ k : ℕ, k ≤ n ∧ 0 ≤ -1 + T k τ := by
    have hI : (∀ k ∈ Icc (1 : ℕ) (n + 1), T k (Fin.cons d τ : Fin (n + 1) → Bool) < 0) ↔
        ∀ k ≤ n, score d + T k τ < 0 := by
      constructor
      · intro h k hk
        rw [← T_cons_succ]
        exact h (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      · intro h k hk
        obtain ⟨hk₁, hk₂⟩ := mem_Icc.1 hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk₁
        rw [T_cons_succ]
        exact h j (by omega)
    rw [hI, T_cons_succ]
    push Not
    cases d with
    | false => simp [score]
    | true =>
      simp only [Bool.true_eq_false, false_and, iff_false, not_and]
      intro _ h
      have := h 0 (by omega)
      simp [T, score] at this
  have hc : pathCount (n + 1) (-1) =
      #{τ : Fin n → Bool | -1 + T n τ = -1 ∧ ¬∃ k : ℕ, k ≤ n ∧ 0 ≤ -1 + T k τ} := by
    rw [pathCount, NyushiMath.card_filter_cons]
    simp only [h, Fintype.sum_bool]
    simp
  rw [hc, hitCount, pathCountFrom, add_comm]
  simp only [← filter_filter]
  exact card_filter_add_card_filter_not _

/-- 高さ a の点から n 回で高さ b = a + 2u - n の点に至る経路は，表が u 回出るもので，ₙCᵤ 通り。 -/
theorem pathCountFrom_eq_choose {n u : ℕ} {a b : ℤ} (h : b = a + 2 * u - n) :
    pathCountFrom n a b = n.choose u := by
  rw [← card_T_eq, pathCountFrom]
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- (2) (ii) 別解（鏡像の原理）：S₁₂ = 0 であったとき，S₁，S₂，…，S₁₁ がすべて負である確率は 1/22。 -/
theorem part2_2 : condProb = 1 / 22 := by
  -- 点 (1, -1) から点 (11, -1) に至る ₁₀C₅ 通りのうち，横軸に達するものは ₁₀C₆ = ₁₀C₄ 通り
  have h : (pathCount 11 (-1) : ℚ) + Nat.choose 10 4 = Nat.choose 10 5 := by
    have h₄ : hitCount 10 (-1) (-1) = Nat.choose 10 4 := by
      rw [hitCount_eq 10 (by norm_num) (by norm_num),
        pathCountFrom_eq_choose (u := 6) (by norm_num)]
      exact Nat.choose_symm (by norm_num : 4 ≤ 10)
    rw [← pathCountFrom_eq_choose (n := 10) (u := 5) (a := -1) (b := -1) (by norm_num),
      ← pathCount_add_hitCount, h₄, Nat.cast_add]
  -- (1) の等式で n = 5 とすると ₁₀C₅ - ₁₀C₄ = ₁₀C₅ / 6 = 42
  have h₁ : (Nat.choose 10 5 : ℚ) - Nat.choose 10 4 = Nat.choose 10 5 / (5 + 1) := by
    exact_mod_cast part1 5 (by norm_num)
  have h₂ : Nat.choose 10 5 = 252 := by decide
  rw [condProb_eq, eq_sub_of_add_eq h, h₁, h₂]
  norm_num

end Alt.Reflection

end NyushiMath.OMPU.Y2025.Medicine.Problem04
