module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem06/README.md)

カードは左から順に `Fin n` で番号付けする（`k : Fin n` は左から k + 1 枚目）。
手順1でさいころを n 回投げた結果を `d : Fin n → Fin 6` で表す。`d k` は k + 1 回目の結果で，
出た目は `d k + 1`（`face`）。6ⁿ 通りの列はどれも同様に確からしい。
手順2で試行を n 回行った結果を `a : Fin n → Bool` で表す。`a k` は k + 1 回目の試行で
事象 A が起きた（`true`）か起きなかった（`false`）か。各回の試行は独立で，A が起きる確率は p。
手順1と手順2は独立。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem06

open Finset

/-- さいころの出た目（1 から 6 までの整数）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 見える面の数が x のカードを裏返したときに見える面の数：0 が見えていれば 1，1 が見えていれば 0
（表に 0，裏に 1 と書かれている）。 -/
def turnOver (x : ℕ) : ℕ := if x = 0 then 1 else 0

/-- 手順1の結果の b_{k+1}：0 が見えるように置いた左から k + 1 枚目のカードを，k + 1 回目に出た目が
奇数であれば裏返したときに見える面の数。 -/
def b {n : ℕ} (d : Fin n → Fin 6) (k : Fin n) : ℕ := if Odd (face (d k)) then turnOver 0 else 0

/-- 手順2の後の左から k + 1 枚目のカードの見える面の数：手順1の後の b_{k+1} から，k + 1 回目の試行で
A が起きたときに裏返す。 -/
def shown {n : ℕ} (d : Fin n → Fin 6) (a : Fin n → Bool) (k : Fin n) : ℕ :=
  if a k then turnOver (b d k) else b d k

/-- 手順2の後の n 枚のカードの見える面の数の合計 S。 -/
def S {n : ℕ} (d : Fin n → Fin 6) (a : Fin n → Bool) : ℕ := ∑ k, shown d a k

/-- 手順2の n 回の試行の結果が a となる確率：各回の確率（A が起きた回は p，起きなかった回は
1 - p）の積。 -/
def weight (p : ℝ) {n : ℕ} (a : Fin n → Bool) : ℝ := ∏ k, if a k then p else 1 - p

open Classical in
/-- 手順1，2の結果が事象 E を満たす確率：さいころの目の列 d と試行の結果の列 a の組で E を満たす
もの（d, a）それぞれの確率（d となる確率 1/6ⁿ と a となる確率の積。手順1と手順2は独立）の和。 -/
noncomputable def prob (p : ℝ) (n : ℕ) (E : (Fin n → Fin 6) → (Fin n → Bool) → Prop) : ℝ :=
  ∑ ω : (Fin n → Fin 6) × (Fin n → Bool) with E ω.1 ω.2, weight p ω.2 / 6 ^ n

/-- さいころを1回投げて，奇数の目が出る場合も偶数の目が出る場合も 3 通り。 -/
theorem card_odd_face (x : Bool) : #{e : Fin 6 | decide (Odd (face e)) = x} = 3 := by
  cases x <;> decide

/-- n 回の目の偶奇の並び（奇数なら true）が β となる目の列は 3ⁿ 通り。 -/
theorem card_pattern {n : ℕ} (β : Fin n → Bool) :
    #{d : Fin n → Fin 6 | (fun k ↦ decide (Odd (face (d k)))) = β} = 3 ^ n := by
  have : ({d : Fin n → Fin 6 | (fun k ↦ decide (Odd (face (d k)))) = β} : Finset _) =
      Fintype.piFinset (fun k ↦ ({e : Fin 6 | decide (Odd (face e)) = β k} : Finset _)) := by
    ext d
    simp [funext_iff]
  rw [this, Fintype.card_piFinset]
  simp [card_odd_face]

/-- b_{k+1} は，k + 1 回目に出た目が奇数なら 1，偶数なら 0。 -/
theorem b_eq {n : ℕ} (d : Fin n → Fin 6) :
    b d = fun k ↦ if decide (Odd (face (d k))) then 1 else 0 := by
  funext k
  simp [b, turnOver]

/-- 確率 1/2 の試行を n 回行って結果が β となる確率は (1/2)ⁿ。 -/
theorem weight_half {n : ℕ} (β : Fin n → Bool) : weight (1 / 2) β = (1 / 2) ^ n := by
  rw [weight, prod_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) (fun k _ ↦ by split_ifs <;> norm_num),
    prod_const, card_univ, Fintype.card_fin]

open Classical in
/-- 手順1の結果 b の並びは，1 となる確率が各回 1/2 の独立な試行の結果と同じ：b が 0，1 の並び β
となる確率は (1/2)ⁿ で，手順2と独立。 -/
theorem prob_eq {n : ℕ} (p : ℝ) (F : (Fin n → ℕ) → (Fin n → Bool) → Prop) :
    prob p n (fun d a ↦ F (b d) a) =
      ∑ β : Fin n → Bool, ∑ a : Fin n → Bool,
        if F (fun k ↦ if β k then 1 else 0) a then weight (1 / 2) β * weight p a else 0 := by
  rw [prob, sum_filter, Fintype.sum_prod_type]
  simp only [b_eq]
  rw [← sum_fiberwise univ (fun d : Fin n → Fin 6 ↦ fun k ↦ decide (Odd (face (d k))))]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [sum_congr rfl (g := fun _ ↦ ∑ a : Fin n → Bool,
      if F (fun k ↦ if β k then 1 else 0) a then weight p a / 6 ^ n else 0)
    (fun d hd ↦ by
      have h : ∀ k, decide (Odd (face (d k))) = β k := congrFun (mem_filter.1 hd).2
      simp only [h]), sum_const, card_pattern, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [weight_half, show (6 : ℝ) ^ n = 2 ^ n * 3 ^ n by rw [← mul_pow]; norm_num]
  split_ifs
  · push_cast
    rw [one_div, inv_pow]
    field_simp
  · simp

/-- 手順1の結果が β（true の位置で b = 1），手順2の結果が a のとき，S が奇数であることは，
b の 1 の個数と A の起きた回数の和が奇数であることと同値（両方が 1 の位置は S に寄与しない）。 -/
theorem odd_S_iff {n : ℕ} (β a : Fin n → Bool) :
    Odd (∑ k, if a k then turnOver (if β k then 1 else 0) else if β k then 1 else 0) ↔
      Odd (#{k | β k} + #{k | a k}) := by
  have h : (∑ k, if a k then turnOver (if β k then 1 else 0) else if β k then 1 else 0) +
      2 * #{k | β k && a k} = #{k | β k} + #{k | a k} := by
    rw [card_filter, card_filter, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    cases β k <;> cases a k <;> rfl
  rw [← h, Nat.odd_add]
  simp

/-- 手順2の n 回の試行の結果の確率の和は 1（{p + (1 - p)}ⁿ の展開）。 -/
theorem sum_weight (p : ℝ) (n : ℕ) : ∑ a : Fin n → Bool, weight p a = 1 := by
  simp only [weight]
  rw [← Fintype.prod_sum (fun _ (x : Bool) ↦ if x then p else 1 - p)]
  simp

/-- A の起きた回数を c として，(-1)^c × (結果の確率) の和は (1 - 2p)ⁿ（{(1 - p) - p}ⁿ の展開）。 -/
theorem sum_neg_one_pow_mul_weight (p : ℝ) (n : ℕ) :
    ∑ a : Fin n → Bool, (-1) ^ #{k | a k} * weight p a = (1 - 2 * p) ^ n := by
  have (a : Fin n → Bool) : (-1 : ℝ) ^ #{k | a k} * weight p a =
      ∏ k, if a k then -p else 1 - p := by
    rw [card_filter, ← prod_pow_eq_pow_sum, weight, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    cases a k <;> simp
  simp only [this]
  rw [← Fintype.prod_sum (fun _ (x : Bool) ↦ if x then -p else 1 - p)]
  simp
  ring

/-- A の起きる回数が奇数である確率は {1 - (1 - 2p)ⁿ}/2（{(1 - p) + p}ⁿ と {(1 - p) - p}ⁿ の展開の差）。 -/
theorem sum_odd_weight (p : ℝ) (n : ℕ) :
    ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) =
      (1 - (1 - 2 * p) ^ n) / 2 := by
  rw [show (1 - (1 - 2 * p) ^ n) / 2 = (∑ a : Fin n → Bool, weight p a -
      ∑ a : Fin n → Bool, (-1) ^ #{k | a k} * weight p a) / 2 by
    rw [sum_weight, sum_neg_one_pow_mul_weight], ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases Nat.even_or_odd #{k | a k} with h | h
  · simp only [Nat.not_odd_iff_even.2 h, ↓reduceIte, h.neg_one_pow]; ring
  · simp only [h, ↓reduceIte, h.neg_one_pow]; ring

/-- A の起きる回数が偶数である確率は，1 から奇数である確率を引いたもの。 -/
theorem sum_even_weight (p : ℝ) (n : ℕ) :
    ∑ a : Fin n → Bool, (if Even #{k | a k} then weight p a else 0) =
      1 - ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) := by
  rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← sum_weight p n]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases Nat.even_or_odd #{k | a k} with h | h
  · simp [h, Nat.not_odd_iff_even.2 h]
  · simp [h, Nat.not_even_iff_odd.2 h]

/-- m と A の起きる回数の和が奇数である確率は，m が偶数なら A の起きる回数が奇数である確率 Q，
奇数なら 1 - Q。 -/
theorem sum_odd_add_weight (p : ℝ) (n m : ℕ) :
    ∑ a : Fin n → Bool, (if Odd (m + #{k | a k}) then weight p a else 0) =
      if Even m then ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0)
      else 1 - ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) := by
  split_ifs with hm
  · refine sum_congr rfl fun a _ ↦ ?_
    simp [Nat.odd_add, Nat.not_odd_iff_even.2 hm, Nat.not_even_iff_odd]
  · rw [← sum_even_weight]
    refine sum_congr rfl fun a _ ↦ ?_
    simp [Nat.odd_add, Nat.not_even_iff_odd.1 hm]

/-- 手順1の結果が β であり，かつ S が奇数となる確率：β となる確率と，A の起きる回数の偶奇が
β の 1 の個数の偶奇と異なる確率の積。 -/
theorem sum_odd_S_of_pattern (p : ℝ) {n : ℕ} (β : Fin n → Bool) :
    ∑ a : Fin n → Bool,
      (if Odd (#{k | β k} + #{k | a k}) then weight (1 / 2) β * weight p a else 0) =
      weight (1 / 2) β *
        if Even #{k | β k} then ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0)
        else 1 - ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) := by
  rw [← sum_odd_add_weight, mul_sum]
  exact sum_congr rfl fun a _ ↦ by rw [mul_ite, mul_zero]

/-- S が奇数である確率：b の 1 の個数が奇数である確率を Q'，A の起きる回数が奇数である確率を Q
として，(1 - Q')Q + Q'(1 - Q)。 -/
theorem prob_odd_S (p : ℝ) (n : ℕ) :
    prob p n (fun d a ↦ Odd (S d a)) =
      (1 - ∑ β : Fin n → Bool, (if Odd #{k | β k} then weight (1 / 2) β else 0)) *
          ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) +
        (∑ β : Fin n → Bool, (if Odd #{k | β k} then weight (1 / 2) β else 0)) *
          (1 - ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0)) := by
  refine (prob_eq p fun x a ↦ Odd (∑ k, if a k then turnOver (x k) else x k)).trans ?_
  simp only [odd_S_iff]
  set x := ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0)
  have h (β : Fin n → Bool) : (∑ a : Fin n → Bool,
      if Odd (#{k | β k} + #{k | a k}) then weight (1 / 2) β * weight p a else 0) =
        (if Even #{k | β k} then weight (1 / 2) β else 0) * x +
          (if Odd #{k | β k} then weight (1 / 2) β else 0) * (1 - x) := by
    rw [sum_odd_S_of_pattern]
    rcases Nat.even_or_odd #{k | β k} with h | h
    · simp [h, Nat.not_odd_iff_even.2 h, x]
    · simp [h, Nat.not_even_iff_odd.2 h, x]
  simp only [h]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_even_weight]

/-- b₁ ≤ ⋯ ≤ bₙ ならば，b の 1 の個数を m として，b は右から m 個が 1，残りが 0 の並び。 -/
theorem eq_of_monotone {n : ℕ} (β : Fin n → Bool)
    (hβ : Monotone (fun k ↦ if β k then 1 else 0 : Fin n → ℕ)) :
    (fun k : Fin n ↦ decide (n ≤ (k : ℕ) + #{k | β k})) = β := by
  funext k
  cases hk : β k
  · have h : #{k' | β k'} ≤ #(Ioi k) := card_le_card fun k' hk' ↦ by
      simp only [mem_filter, mem_univ, true_and, mem_Ioi] at hk' ⊢
      by_contra h
      have := hβ (not_lt.1 h)
      simp [hk, hk'] at this
    rw [Fin.card_Ioi] at h
    simp only [decide_eq_false_iff_not, not_le]
    omega
  · have h : #(Ici k) ≤ #{k' | β k'} := card_le_card fun k' hk' ↦ by
      simp only [mem_filter, mem_univ, true_and, mem_Ici] at hk' ⊢
      have := hβ hk'
      by_contra h
      simp [hk, h] at this
    rw [Fin.card_Ici] at h
    simp only [decide_eq_true_eq]
    omega

/-- 右から m 個（m ≤ n）が 1 の並びの 1 の個数は m。 -/
theorem card_shifted {n m : ℕ} (hm : m ≤ n) : #{k : Fin n | n ≤ (k : ℕ) + m} = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm₀
  · simp only [add_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_le]
    exact fun k ↦ k.isLt
  · rw [show ({k : Fin n | n ≤ (k : ℕ) + m} : Finset _) = Ici ⟨n - m, by omega⟩ by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def]
      omega, Fin.card_Ici]
    simp only
    omega

/-- 右から m 個が 1，残りが 0 の並びは b₁ ≤ ⋯ ≤ bₙ を満たす。 -/
theorem monotone_shifted (n m : ℕ) :
    Monotone (fun k ↦ if decide (n ≤ (k : ℕ) + m) then 1 else 0 : Fin n → ℕ) := by
  intro k k' hk
  have : (k : ℕ) ≤ k' := hk
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-- b₁ ≤ ⋯ ≤ bₙ となる並びは，右から m 個が 1，残りが 0 のもの（m = 0, 1, …, n）の n + 1 通り。 -/
theorem sum_monotone {n : ℕ} (G : (Fin n → Bool) → ℝ) :
    ∑ β : Fin n → Bool, (if Monotone (fun k ↦ if β k then 1 else 0 : Fin n → ℕ) then G β else 0) =
      ∑ m ∈ range (n + 1), G (fun k ↦ decide (n ≤ (k : ℕ) + m)) := by
  rw [← sum_filter]
  refine sum_nbij' (fun β ↦ #{k | β k}) (fun m k ↦ decide (n ≤ (k : ℕ) + m)) ?_ ?_ ?_ ?_ ?_
  · intro β _
    have := card_le_univ (filter (fun k ↦ β k = true) univ)
    rw [Fintype.card_fin] at this
    exact mem_range.2 (by omega)
  · intro m _
    exact mem_filter.2 ⟨mem_univ _, monotone_shifted n m⟩
  · intro β hβ
    exact eq_of_monotone β (mem_filter.1 hβ).2
  · intro m hm
    simp only [decide_eq_true_eq]
    exact card_shifted (Nat.lt_succ_iff.1 (mem_range.1 hm))
  · intro β hβ
    rw [eq_of_monotone β (mem_filter.1 hβ).2]

/-- 偶数番目に x，奇数番目に y を並べた 2k 項の和は k(x + y)。 -/
theorem sum_range_two_mul_ite (x y : ℝ) (k : ℕ) :
    ∑ m ∈ range (2 * k), (if Even m then x else y) = k * (x + y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    simp only [even_two_mul, ↓reduceIte, Nat.not_even_two_mul_add_one]
    push_cast
    ring

/-- b₁ ≤ ⋯ ≤ bₙ かつ S が奇数となる確率：1 が m 個の並び（m = 0, 1, …, n）それぞれについて，
確率 (1/2)ⁿ と，A の起きる回数の偶奇が m の偶奇と異なる確率（A の起きる回数が奇数である確率を Q
として，m が偶数なら Q，奇数なら 1 - Q）の積の和。 -/
theorem prob_monotone_odd (p : ℝ) (n : ℕ) :
    prob p n (fun d a ↦ Monotone (b d) ∧ Odd (S d a)) =
      (1 / 2) ^ n * ∑ m ∈ range (n + 1),
        if Even m then ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0)
        else 1 - ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) := by
  refine (prob_eq p fun x a ↦
    Monotone x ∧ Odd (∑ k, if a k then turnOver (x k) else x k)).trans ?_
  simp only [odd_S_iff]
  have h (β : Fin n → Bool) : (∑ a : Fin n → Bool,
      if Monotone (fun k ↦ if β k then 1 else 0 : Fin n → ℕ) ∧ Odd (#{k | β k} + #{k | a k})
        then weight (1 / 2) β * weight p a else 0) =
      if Monotone (fun k ↦ if β k then 1 else 0 : Fin n → ℕ) then weight (1 / 2) β *
        (if Even #{k | β k} then ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0)
        else 1 - ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0))
      else 0 := by
    by_cases hM : Monotone (fun k ↦ if β k then 1 else 0 : Fin n → ℕ)
    · simp only [hM, true_and, ↓reduceIte]
      exact sum_odd_S_of_pattern p β
    · simp [hM]
  simp only [h]
  rw [sum_monotone, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  simp only [decide_eq_true_eq]
  rw [weight_half, card_shifted (Nat.lt_succ_iff.1 (mem_range.1 hm))]

/-- (1) n = 1 のとき，S が奇数である確率は 1/2。 -/
theorem part1 (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) :
    prob p 1 (fun d a ↦ Odd (S d a)) = 1 / 2 := by
  rw [prob_odd_S, sum_odd_weight, sum_odd_weight]
  ring

/-- (2) n が奇数のとき，手順1により b₁ ≤ b₂ ≤ ⋯ ≤ bₙ となり，手順2の結果 S が奇数となる確率は
(n + 1)/2ⁿ⁺¹。 -/
theorem part2 (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) (n : ℕ) (hn : Odd n) :
    prob p n (fun d a ↦ Monotone (b d) ∧ Odd (S d a)) = (n + 1) / 2 ^ (n + 1) := by
  -- 1 の個数 m = 0, 1, …, n のうち偶数と奇数が (n + 1)/2 個ずつ
  obtain ⟨j, rfl⟩ := hn
  rw [prob_monotone_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, sum_range_two_mul_ite]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

/-- (3) n が偶数（n ≥ 2）のとき，手順2による S が奇数であったときに手順1の結果が
b₁ ≤ b₂ ≤ ⋯ ≤ bₙ を満たしていた条件付き確率（S が奇数かつ b₁ ≤ ⋯ ≤ bₙ である確率を，S が奇数である
確率で割ったもの）は (n + 1 - (2p - 1)ⁿ)/2ⁿ。 -/
theorem part3 (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) (n : ℕ) (hn : Even n) (hn₂ : 2 ≤ n) :
    prob p n (fun d a ↦ Odd (S d a) ∧ Monotone (b d)) / prob p n (fun d a ↦ Odd (S d a)) =
      (n + 1 - (2 * p - 1) ^ n) / 2 ^ n := by
  have hq : (1 - 2 * p) ^ n = (2 * p - 1) ^ n := by
    rw [show 1 - 2 * p = -(2 * p - 1) by ring, hn.neg_pow]
  rw [show (fun d a ↦ Odd (S d a) ∧ Monotone (b d)) =
      fun (d : Fin n → Fin 6) a ↦ Monotone (b d) ∧ Odd (S d a) by
    funext d a
    exact propext and_comm, prob_monotone_odd, prob_odd_S, sum_odd_weight, sum_odd_weight, hq,
    show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_pow (by omega)]
  -- 1 の個数 m = 0, 1, …, n のうち偶数が n/2 + 1 個，奇数が n/2 個
  obtain ⟨j, rfl⟩ := hn
  rw [sum_range_succ, ← two_mul, sum_range_two_mul_ite]
  simp only [even_two_mul, ↓reduceIte]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

namespace Alt.Recurrence

/-! A の起きる回数が奇数である確率 Qₙ を，二項展開の代わりに漸化式で求める。 -/

/-- 1 回目の結果が x，残りの n 回の結果が a となる確率は，それぞれの確率の積。 -/
theorem weight_cons (p : ℝ) {n : ℕ} (x : Bool) (a : Fin n → Bool) :
    weight p (Fin.cons x a : Fin (n + 1) → Bool) = (if x then p else 1 - p) * weight p a := by
  rw [weight, Fin.prod_univ_succ]
  simp [weight]

/-- 漸化式：Qₙ₊₁ = (1 - p)Qₙ + p(1 - Qₙ)（1 回目に A が起きなければ残りの n 回で奇数回，
起きれば残りの n 回で偶数回）。 -/
theorem sum_odd_weight_succ (p : ℝ) (n : ℕ) :
    ∑ a : Fin (n + 1) → Bool, (if Odd #{k | a k} then weight p a else 0) =
      (1 - p) * ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) +
        p * (1 - ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0)) := by
  rw [← sum_even_weight, ← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, mul_sum, mul_sum, add_comm]
  simp only [card_filter]
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    weight_cons, ↓reduceIte, Bool.false_eq_true, zero_add, add_comm 1, Nat.odd_add_one,
    Nat.not_odd_iff_even, mul_ite, mul_zero]

/-- 漸化式を解いて，A の起きる回数が奇数である確率は Qₙ = {1 - (1 - 2p)ⁿ}/2。 -/
theorem sum_odd_weight (p : ℝ) (n : ℕ) :
    ∑ a : Fin n → Bool, (if Odd #{k | a k} then weight p a else 0) =
      (1 - (1 - 2 * p) ^ n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_odd_weight_succ, ih]
    ring

/-- (1) 別解（漸化式）：n = 1 のとき，S が奇数である確率は 1/2。 -/
theorem part1 (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) :
    prob p 1 (fun d a ↦ Odd (S d a)) = 1 / 2 := by
  rw [prob_odd_S, Alt.Recurrence.sum_odd_weight, Alt.Recurrence.sum_odd_weight]
  ring

/-- (3) 別解（漸化式）：n が偶数（n ≥ 2）のとき，手順2による S が奇数であったときに手順1の結果が
b₁ ≤ b₂ ≤ ⋯ ≤ bₙ を満たしていた条件付き確率（S が奇数かつ b₁ ≤ ⋯ ≤ bₙ である確率を，S が奇数である
確率で割ったもの）は (n + 1 - (2p - 1)ⁿ)/2ⁿ。 -/
theorem part3 (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) (n : ℕ) (hn : Even n) (hn₂ : 2 ≤ n) :
    prob p n (fun d a ↦ Odd (S d a) ∧ Monotone (b d)) / prob p n (fun d a ↦ Odd (S d a)) =
      (n + 1 - (2 * p - 1) ^ n) / 2 ^ n := by
  have hq : (1 - 2 * p) ^ n = (2 * p - 1) ^ n := by
    rw [show 1 - 2 * p = -(2 * p - 1) by ring, hn.neg_pow]
  rw [show (fun d a ↦ Odd (S d a) ∧ Monotone (b d)) =
      fun (d : Fin n → Fin 6) a ↦ Monotone (b d) ∧ Odd (S d a) by
    funext d a
    exact propext and_comm, prob_monotone_odd, prob_odd_S, Alt.Recurrence.sum_odd_weight,
    Alt.Recurrence.sum_odd_weight, hq, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num,
    zero_pow (by omega)]
  obtain ⟨j, rfl⟩ := hn
  rw [sum_range_succ, ← two_mul, sum_range_two_mul_ite]
  simp only [even_two_mul, ↓reduceIte]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

end Alt.Recurrence

namespace Alt.Symmetry

/-! S が奇数である確率 1/2 を，1 回目のさいころの目をずらす対称性で求める（(3) の分子は主証明と同じ）。 -/

/-- 目を 1 つずらす（6 の次は 1）と，目の偶奇が入れ替わる。 -/
theorem odd_face_add_one (e : Fin 6) : Odd (face (e + 1)) ↔ ¬Odd (face e) := by
  revert e
  decide

/-- 1 回目の目を 1 つずらすと，1 枚目のカードの見える面の数が入れ替わる（和が 1）。 -/
theorem shown_update_zero {m : ℕ} (d : Fin (m + 1) → Fin 6) (a : Fin (m + 1) → Bool) :
    shown (Function.update d 0 (d 0 + 1)) a 0 + shown d a 0 = 1 := by
  simp only [shown, b, Function.update_self, odd_face_add_one]
  by_cases h : Odd (face (d 0)) <;> cases a 0 <;> simp [h, turnOver]

/-- 1 回目の目を 1 つずらしても，2 枚目以降のカードの見える面の数は変わらない。 -/
theorem shown_update_succ {m : ℕ} (d : Fin (m + 1) → Fin 6) (a : Fin (m + 1) → Bool)
    (k : Fin m) : shown (Function.update d 0 (d 0 + 1)) a k.succ = shown d a k.succ := by
  simp only [shown, b, Function.update_of_ne (Fin.succ_ne_zero k)]

/-- 1 回目の目を 1 つずらすと，S の偶奇が入れ替わる。 -/
theorem odd_S_update_iff {m : ℕ} (d : Fin (m + 1) → Fin 6) (a : Fin (m + 1) → Bool) :
    Odd (S (Function.update d 0 (d 0 + 1)) a) ↔ ¬Odd (S d a) := by
  have h : S (Function.update d 0 (d 0 + 1)) a + S d a = 1 + 2 * ∑ k : Fin m, shown d a k.succ := by
    simp only [S, Fin.sum_univ_succ, shown_update_succ]
    have := shown_update_zero d a
    omega
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-- 1 回目の目をずらす対応で，S が奇数となる場合と偶数となる場合が1対1に対応し，確率が等しい。 -/
theorem prob_odd_S_eq_prob_not_odd_S (p : ℝ) (m : ℕ) :
    prob p (m + 1) (fun d a ↦ Odd (S d a)) = prob p (m + 1) (fun d a ↦ ¬Odd (S d a)) := by
  unfold prob
  refine sum_nbij' (fun ω ↦ (Function.update ω.1 0 (ω.1 0 + 1), ω.2))
    (fun ω ↦ (Function.update ω.1 0 (ω.1 0 - 1), ω.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, a⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    exact fun h' ↦ (odd_S_update_iff d a).1 h' h
  · rintro ⟨d, a⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    have := odd_S_update_iff (Function.update d 0 (d 0 - 1)) a
    simp only [Function.update_self, sub_add_cancel, Function.update_idem,
      Function.update_eq_self] at this
    tauto
  · rintro ⟨d, a⟩ _
    simp
  · rintro ⟨d, a⟩ _
    simp
  · intro _ _
    rfl

/-- 全事象の確率は 1。 -/
theorem prob_odd_S_add_prob_not_odd_S (p : ℝ) (n : ℕ) :
    prob p n (fun d a ↦ Odd (S d a)) + prob p n (fun d a ↦ ¬Odd (S d a)) = 1 := by
  unfold prob
  rw [sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
  simp only [← sum_div, sum_weight, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

/-- n ≥ 1 のとき，S が奇数である確率は 1/2（S が奇数である確率と偶数である確率が等しい）。 -/
theorem prob_odd_S (p : ℝ) {n : ℕ} (hn : 1 ≤ n) : prob p n (fun d a ↦ Odd (S d a)) = 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ := prob_odd_S_eq_prob_not_odd_S p m
  have h₂ := prob_odd_S_add_prob_not_odd_S p (m + 1)
  linarith

/-- (1) 別解（対称性）：n = 1 のとき，S が奇数である確率は 1/2。 -/
theorem part1 (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) :
    prob p 1 (fun d a ↦ Odd (S d a)) = 1 / 2 :=
  Alt.Symmetry.prob_odd_S p le_rfl

/-- (3) 別解（対称性）：n が偶数（n ≥ 2）のとき，手順2による S が奇数であったときに手順1の結果が
b₁ ≤ b₂ ≤ ⋯ ≤ bₙ を満たしていた条件付き確率（S が奇数かつ b₁ ≤ ⋯ ≤ bₙ である確率を，S が奇数である
確率で割ったもの）は (n + 1 - (2p - 1)ⁿ)/2ⁿ。 -/
theorem part3 (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) (n : ℕ) (hn : Even n) (hn₂ : 2 ≤ n) :
    prob p n (fun d a ↦ Odd (S d a) ∧ Monotone (b d)) / prob p n (fun d a ↦ Odd (S d a)) =
      (n + 1 - (2 * p - 1) ^ n) / 2 ^ n := by
  have hq : (1 - 2 * p) ^ n = (2 * p - 1) ^ n := by
    rw [show 1 - 2 * p = -(2 * p - 1) by ring, hn.neg_pow]
  rw [show (fun d a ↦ Odd (S d a) ∧ Monotone (b d)) =
      fun (d : Fin n → Fin 6) a ↦ Monotone (b d) ∧ Odd (S d a) by
    funext d a
    exact propext and_comm, prob_monotone_odd, Alt.Symmetry.prob_odd_S p (by omega),
    sum_odd_weight, hq]
  obtain ⟨j, rfl⟩ := hn
  rw [sum_range_succ, ← two_mul, sum_range_two_mul_ite]
  simp only [even_two_mul, ↓reduceIte]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

end Alt.Symmetry

end NyushiMath.Chiba.Y2025.LateScience.Problem06
