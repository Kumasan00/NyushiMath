module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.DiceScore.Solution

/-!
# 北海道大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem04/README.md)

(1) は理系 第5問 (1) で試行回数を n = 3 とした場合。(2) は文系のみの設問。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.DiceScore` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem04

open NyushiMath.Hokkaido.Y2026.Common.DiceScore
open Finset

/-- 2ᵃ 3ᵇ 5ᶜ が平方数であるのは，a，b，c がすべて偶数のとき（素因数分解の一意性）。 -/
theorem isSquare_two_pow_mul_three_pow_mul_five_pow_iff (a b c : ℕ) :
    IsSquare (2 ^ a * 3 ^ b * 5 ^ c) ↔ Even a ∧ Even b ∧ Even c := by
  constructor
  · intro h
    rw [Nat.isSquare_iff_even_factorization] at h
    have h2 := h 2 Nat.prime_two
    have h3 := h 3 Nat.prime_three
    have h5 := h 5 Nat.prime_five
    simp only [ne_eq, mul_eq_zero, Nat.pow_eq_zero, OfNat.ofNat_ne_zero, false_and, or_self,
      not_false_eq_true, Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
      Finsupp.smul_single, Nat.nsmul_eq_mul, mul_one, Nat.prime_three.factorization,
      Nat.prime_five.factorization, add_apply, Finsupp.single_eq_same, Nat.reduceEqDiff,
      Finsupp.single_eq_of_ne, add_zero, Nat.succ_ne_self, zero_add] at h2 h3 h5
    exact ⟨h2, h3, h5⟩
  · rintro ⟨ha, hb, hc⟩
    exact ((ha.isSquare_pow 2).mul (hb.isSquare_pow 3)).mul (hc.isSquare_pow 5)

/-- n 回試行したあとの持ち点 2ᵘ 3ᵛ 5ʷ（u，v，w はそれぞれ 2，3，5 を掛けた回数）が平方数である
のは，u，v，w がすべて偶数のとき。 -/
theorem isSquare_score_iff {n : ℕ} (ω : Fin n → Fin 6) :
    IsSquare (score (List.ofFn ω)) ↔
      Even #{i | mult (ω i) = 2} ∧ Even #{i | mult (ω i) = 3} ∧ Even #{i | mult (ω i) = 5} := by
  rw [score_ofFn_eq_pow, isSquare_two_pow_mul_three_pow_mul_five_pow_iff]

/-- 2，3，5 を掛けた回数 u，v，w の和は試行回数 n（掛ける数は毎回 2，3，5 のどれか）。 -/
theorem card_add_card_add_card {n : ℕ} (ω : Fin n → Fin 6) :
    #{i | mult (ω i) = 2} + #{i | mult (ω i) = 3} + #{i | mult (ω i) = 5} = n := by
  simp only [card_filter, ← sum_add_distrib]
  rw [sum_congr rfl (g := fun _ ↦ 1)]
  · simp
  · intro i _
    rcases mult_eq (ω i) with h | h | h <;> simp [h]

/-- 和が 4 の 3 つの偶数の組 (u, v, w) は (4, 0, 0)，(0, 4, 0)，(0, 0, 4)，(2, 2, 0)，(2, 0, 2)，
(0, 2, 2) の 6 組。 -/
theorem even_triple_iff {u v w : ℕ} (h : u + v + w = 4) :
    Even u ∧ Even v ∧ Even w ↔ (u, v, w) ∈ ({(4, 0, 0), (0, 4, 0), (0, 0, 4), (2, 2, 0),
      (2, 0, 2), (0, 2, 2)} : Finset (ℕ × ℕ × ℕ)) := by
  simp only [Nat.even_iff, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

/-- 2 種類の掛ける数 p，q だけを使い，p を k 回，q を l 回掛ける n 回（n = k + l）の目の列は
ₙCₖ Aᵏ Bˡ 通り（A，B はそれぞれ p，q を掛ける目の数）：p を掛ける k 回の選び方が ₙCₖ 通りで，
その各回の目が A 通り，残りの各回の目が B 通り。 -/
theorem card_two_kinds {n k l p q : ℕ} (hn : k + l = n) (hpq : p ≠ q) :
    #{ω : Fin n → Fin 6 | (∀ i, mult (ω i) = p ∨ mult (ω i) = q) ∧ #{i | mult (ω i) = p} = k} =
      n.choose k * #{d : Fin 6 | mult d = p} ^ k * #{d : Fin 6 | mult d = q} ^ l := by
  -- p を掛ける回の集合 S で分ける
  have hset : ({ω : Fin n → Fin 6 |
      (∀ i, mult (ω i) = p ∨ mult (ω i) = q) ∧ #{i | mult (ω i) = p} = k} : Finset _) =
      (powersetCard k univ).biUnion
        (fun S ↦ {ω : Fin n → Fin 6 | ∀ i, mult (ω i) = if i ∈ S then p else q}) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
    constructor
    · rintro ⟨h, hk⟩
      refine ⟨({i | mult (ω i) = p} : Finset (Fin n)), hk, fun i ↦ ?_⟩
      by_cases hi : mult (ω i) = p
      · simp [hi]
      · simpa [hi] using (h i).resolve_left hi
    · rintro ⟨S, hS, h⟩
      have hS' : ({i | mult (ω i) = p} : Finset _) = S := by
        ext i
        have := h i
        by_cases hi : i ∈ S <;> simp_all [Ne.symm hpq]
      refine ⟨fun i ↦ ?_, hS' ▸ hS⟩
      have := h i
      split_ifs at this <;> simp [this]
  -- p を掛ける回の集合が S である列は，各回の目の選び方の積で Aᵏ Bˡ 通り
  have hfib (S : Finset (Fin n)) (hS : S ∈ powersetCard k univ) :
      #{ω : Fin n → Fin 6 | ∀ i, mult (ω i) = if i ∈ S then p else q} =
        #{d : Fin 6 | mult d = p} ^ k * #{d : Fin 6 | mult d = q} ^ l := by
    rw [mem_powersetCard] at hS
    have hc := card_add_card_compl S
    rw [Fintype.card_fin] at hc
    rw [card_forall_mult_eq, prod_congr rfl (fun i _ ↦
      apply_ite (fun r ↦ #{d : Fin 6 | mult d = r}) (i ∈ S) p q), prod_ite, prod_const, prod_const]
    simp only [filter_mem_eq_inter, univ_inter, filter_not, ← compl_eq_univ_sdiff]
    rw [hS.2, show #Sᶜ = l by omega]
  rw [hset, card_biUnion]
  · rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_assoc]
  · intro S _ T _ hST
    rw [Function.onFun, disjoint_left]
    intro ω h₁ h₂
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    apply hST
    ext i
    have := (h₁ i).symm.trans (h₂ i)
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- 2 を a 回，3 を b 回掛け，5 は掛けない n 回（n = a + b）の目の列は ₙCₐ 4ᵃ 通り（2 を掛ける
目は 4 通り，3 を掛ける目は 1 通り）。 -/
theorem card_counts_two_three {n a b : ℕ} (hn : a + b = n) :
    #{ω : Fin n → Fin 6 | #{i | mult (ω i) = 2} = a ∧ #{i | mult (ω i) = 3} = b ∧
      #{i | mult (ω i) = 5} = 0} = n.choose a * 4 ^ a := by
  have h := card_two_kinds (p := 2) (q := 3) hn (by norm_num)
  rw [card_mult_eq_two, card_mult_eq_three, one_pow, mul_one] at h
  rw [← h]
  congr 1
  ext ω
  have hsum := card_add_card_add_card ω
  have h5 : #{i | mult (ω i) = 5} = 0 ↔ ∀ i, mult (ω i) = 2 ∨ mult (ω i) = 3 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    refine forall_congr' fun i ↦ ?_
    rcases mult_eq (ω i) with h | h | h <;> simp [h]
  simp only [mem_filter, mem_univ, true_and]
  rw [← h5]
  omega

/-- 2 を a 回，5 を c 回掛け，3 は掛けない n 回（n = a + c）の目の列は ₙCₐ 4ᵃ 通り（2 を掛ける
目は 4 通り，5 を掛ける目は 1 通り）。 -/
theorem card_counts_two_five {n a c : ℕ} (hn : a + c = n) :
    #{ω : Fin n → Fin 6 | #{i | mult (ω i) = 2} = a ∧ #{i | mult (ω i) = 3} = 0 ∧
      #{i | mult (ω i) = 5} = c} = n.choose a * 4 ^ a := by
  have h := card_two_kinds (p := 2) (q := 5) hn (by norm_num)
  rw [card_mult_eq_two, card_mult_eq_five, one_pow, mul_one] at h
  rw [← h]
  congr 1
  ext ω
  have hsum := card_add_card_add_card ω
  have h3 : #{i | mult (ω i) = 3} = 0 ↔ ∀ i, mult (ω i) = 2 ∨ mult (ω i) = 5 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    refine forall_congr' fun i ↦ ?_
    rcases mult_eq (ω i) with h | h | h <;> simp [h]
  simp only [mem_filter, mem_univ, true_and]
  rw [← h3]
  omega

/-- 3 を b 回，5 を c 回掛け，2 は掛けない n 回（n = b + c）の目の列は ₙC_b 通り（3 を掛ける目も
5 を掛ける目も 1 通り）。 -/
theorem card_counts_three_five {n b c : ℕ} (hn : b + c = n) :
    #{ω : Fin n → Fin 6 | #{i | mult (ω i) = 2} = 0 ∧ #{i | mult (ω i) = 3} = b ∧
      #{i | mult (ω i) = 5} = c} = n.choose b := by
  have h := card_two_kinds (p := 3) (q := 5) hn (by norm_num)
  rw [card_mult_eq_three, card_mult_eq_five, one_pow, one_pow, mul_one, mul_one] at h
  rw [← h]
  congr 1
  ext ω
  have hsum := card_add_card_add_card ω
  have h2 : #{i | mult (ω i) = 2} = 0 ↔ ∀ i, mult (ω i) = 3 ∨ mult (ω i) = 5 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    refine forall_congr' fun i ↦ ?_
    rcases mult_eq (ω i) with h | h | h <;> simp [h]
  simp only [mem_filter, mem_univ, true_and]
  rw [← h2]
  omega

/-- (1) 3 回試行したとき，最後の持ち点が 4 の倍数となる確率は 20/27。 -/
theorem part1 : prob 3 (fun ω ↦ 4 ∣ score (List.ofFn ω)) = 20 / 27 := by
  rw [Common.DiceScore.part1 3 (by norm_num)]
  norm_num

/-- (2) 4 回試行したとき，最後の持ち点が平方数（ある自然数の 2 乗）となる確率は 19/54。 -/
theorem part2 : prob 4 (fun ω ↦ IsSquare (score (List.ofFn ω))) = 19 / 54 := by
  -- 平方数となるのは，(u, v, w) が 6 組のいずれかのとき。その 6 つの場合に分ける
  have hset : ({ω : Fin 4 → Fin 6 | IsSquare (score (List.ofFn ω))} : Finset _) =
      ({(4, 0, 0), (0, 4, 0), (0, 0, 4), (2, 2, 0), (2, 0, 2), (0, 2, 2)} :
        Finset (ℕ × ℕ × ℕ)).biUnion (fun t ↦ {ω : Fin 4 → Fin 6 |
          (#{i | mult (ω i) = 2}, #{i | mult (ω i) = 3}, #{i | mult (ω i) = 5}) = t}) := by
    ext ω
    rw [mem_filter, isSquare_score_iff, even_triple_iff (card_add_card_add_card ω)]
    simp
  have hcount : #{ω : Fin 4 → Fin 6 | IsSquare (score (List.ofFn ω))} = 456 := by
    rw [hset, card_biUnion]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [Prod.mk.injEq]
      -- (4, 0, 0)：4⁴ = 256 通り，(0, 4, 0)，(0, 0, 4)：1 通りずつ，
      -- (2, 2, 0)，(2, 0, 2)：₄C₂ 4² = 96 通りずつ，(0, 2, 2)：₄C₂ = 6 通り
      rw [card_counts_two_three (by norm_num : 4 + 0 = 4),
        card_counts_three_five (by norm_num : 4 + 0 = 4),
        card_counts_three_five (by norm_num : 0 + 4 = 4),
        card_counts_two_three (by norm_num : 2 + 2 = 4),
        card_counts_two_five (by norm_num : 2 + 2 = 4),
        card_counts_three_five (by norm_num : 2 + 2 = 4)]
      norm_num [Nat.choose]
    · intro s _ t _ hst
      rw [Function.onFun, disjoint_left]
      intro ω h₁ h₂
      simp only [mem_filter, mem_univ, true_and] at h₁ h₂
      exact hst (h₁.symm.trans h₂)
  rw [prob, hcount]
  norm_num

namespace Alt.GeneratingFunction

/-- 母関数：n 回の目の列 ω すべてにわたる xᵘ yᵛ zʷ の和（u，v，w はそれぞれ 2，3，5 を掛けた
回数）は (4x + y + z)ⁿ（1 回分の和 4x + y + z の n 個の積を展開したもの）。 -/
theorem sum_pow_counts (n : ℕ) (x y z : ℤ) :
    ∑ ω : Fin n → Fin 6, x ^ #{i | mult (ω i) = 2} * y ^ #{i | mult (ω i) = 3} *
      z ^ #{i | mult (ω i) = 5} = (4 * x + y + z) ^ n := by
  -- xᵘ yᵛ zʷ は，各回の目に応じた x，y，z の積
  have hω (ω : Fin n → Fin 6) : x ^ #{i | mult (ω i) = 2} * y ^ #{i | mult (ω i) = 3} *
      z ^ #{i | mult (ω i) = 5} = ∏ i, ((if mult (ω i) = 2 then x else 1) *
        (if mult (ω i) = 3 then y else 1) * (if mult (ω i) = 5 then z else 1)) := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite, prod_ite, prod_ite]
    simp
  -- 1 回分の和：2 を掛ける目 4 通り，3 を掛ける目と 5 を掛ける目 1 通りずつ
  have hd : ∑ d : Fin 6, ((if mult d = 2 then x else 1) * (if mult d = 3 then y else 1) *
      (if mult d = 5 then z else 1)) = 4 * x + y + z := by
    simp [Fin.sum_univ_succ, mult, face]
    ring
  rw [sum_congr rfl (fun ω _ ↦ hω ω), ← Fintype.prod_sum (fun (_ : Fin n) (d : Fin 6) ↦
    (if mult d = 2 then x else 1) * (if mult d = 3 then y else 1) * (if mult d = 5 then z else 1)),
    prod_const, hd, card_univ, Fintype.card_fin]

/-- 偶奇の判定：1 + (-1)ᵘ は u が偶数なら 2，奇数なら 0。 -/
theorem one_add_neg_one_pow (u : ℕ) : 1 + (-1 : ℤ) ^ u = if Even u then 2 else 0 := by
  split_ifs with h
  · rw [h.neg_one_pow]
    norm_num
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]
    norm_num

/-- (2) 別解（母関数）：4 回試行したとき，最後の持ち点が平方数（ある自然数の 2 乗）となる確率は
19/54。 -/
theorem part2 : prob 4 (fun ω ↦ IsSquare (score (List.ofFn ω))) = 19 / 54 := by
  -- (1 + (-1)ᵘ)(1 + (-1)ᵛ)(1 + (-1)ʷ) は，u，v，w がすべて偶数（平方数）なら 8，そうでなければ 0
  have h8 : (8 : ℤ) * #{ω : Fin 4 → Fin 6 | IsSquare (score (List.ofFn ω))} =
      ∑ ω : Fin 4 → Fin 6, (1 + (-1) ^ #{i | mult (ω i) = 2}) *
        (1 + (-1) ^ #{i | mult (ω i) = 3}) * (1 + (-1) ^ #{i | mult (ω i) = 5}) := by
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun ω _ ↦ ?_
    simp only [isSquare_score_iff, one_add_neg_one_pow]
    split_ifs <;> simp_all
  -- 展開して，x，y，z = ±1 を母関数に代入した 8 つの値の和にする
  have hexp (u v w : ℕ) : (1 + (-1 : ℤ) ^ u) * (1 + (-1) ^ v) * (1 + (-1) ^ w) =
      1 ^ u * 1 ^ v * 1 ^ w + 1 ^ u * 1 ^ v * (-1) ^ w + 1 ^ u * (-1) ^ v * 1 ^ w +
        1 ^ u * (-1) ^ v * (-1) ^ w + (-1) ^ u * 1 ^ v * 1 ^ w + (-1) ^ u * 1 ^ v * (-1) ^ w +
        (-1) ^ u * (-1) ^ v * 1 ^ w + (-1) ^ u * (-1) ^ v * (-1) ^ w := by
    ring
  simp only [hexp, sum_add_distrib, sum_pow_counts] at h8
  -- 6⁴ + 4⁴ + 4⁴ + 2⁴ + 2⁴ + 4⁴ + 4⁴ + 6⁴ = 3648 = 8 × 456
  have hcount : #{ω : Fin 4 → Fin 6 | IsSquare (score (List.ofFn ω))} = 456 := by
    have h : (8 : ℤ) * #{ω : Fin 4 → Fin 6 | IsSquare (score (List.ofFn ω))} = 8 * 456 := by
      rw [h8]
      norm_num
    exact_mod_cast mul_left_cancel₀ (by norm_num) h
  rw [prob, hcount]
  norm_num

end Alt.GeneratingFunction

end NyushiMath.Hokkaido.Y2026.Humanities.Problem04
