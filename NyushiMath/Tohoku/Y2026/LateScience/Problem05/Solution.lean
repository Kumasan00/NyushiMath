module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem05/README.md)

試行を n 回繰り返した結果は `ω : Fin n → Outcome` で表す（`ω i` は i + 1 回目の結果）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem05

open Finset

/-- 大小 2 個のさいころを同時に 1 回投げた結果：`(i, j)` は大きいさいころの目 X が i + 1，
小さいさいころの目 Y が j + 1。 -/
abbrev Outcome := Fin 6 × Fin 6

/-- 大きいさいころの出た目 X（1 から 6 までの整数）。 -/
def X (o : Outcome) : ℕ := (o.1 : ℕ) + 1

/-- 小さいさいころの出た目 Y（1 から 6 までの整数）。 -/
def Y (o : Outcome) : ℕ := (o.2 : ℕ) + 1

/-- 点 A の 1 回の移動：X が 2, 4, 6 のとき +1，それ以外（X は 1 から 6 までなので 1, 3, 5）の
とき -1。 -/
def stepA (o : Outcome) : ℤ := if X o ∈ ({2, 4, 6} : Finset ℕ) then 1 else -1

/-- 点 B の 1 回の移動：X が 3, 6 のとき +1，それ以外（1, 2, 4, 5）のとき -1。 -/
def stepB (o : Outcome) : ℤ := if X o ∈ ({3, 6} : Finset ℕ) then 1 else -1

/-- 点 C の 1 回の移動：Y が 1, 3, 5 のとき +1，それ以外（2, 4, 6）のとき -1。 -/
def stepC (o : Outcome) : ℤ := if Y o ∈ ({1, 3, 5} : Finset ℕ) then 1 else -1

/-- aₙ：原点を出発して，試行を n 回繰り返した結果が ω のときの点 A の座標（各回の移動の和）。 -/
def a {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, stepA (ω i)

/-- bₙ：原点を出発して，試行を n 回繰り返した結果が ω のときの点 B の座標（各回の移動の和）。 -/
def b {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, stepB (ω i)

/-- cₙ：原点を出発して，試行を n 回繰り返した結果が ω のときの点 C の座標（各回の移動の和）。 -/
def c {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, stepC (ω i)

/-- 事象 E の確率：試行を n 回繰り返した結果の 36ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Outcome) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 36 ^ n

/-- p：aₙ = bₙ = n - 2 となる確率。 -/
def p (n : ℕ) : ℚ := prob n fun ω ↦ a ω = n - 2 ∧ b ω = n - 2

/-- q：aₙ = cₙ = n - 2 となる確率。 -/
def q (n : ℕ) : ℚ := prob n fun ω ↦ a ω = n - 2 ∧ c ω = n - 2

/-- 問題文の例：1 回目の試行で X = 2，Y = 3 だとすると，a₁ = 1，b₁ = -1，c₁ = 1。 -/
theorem example_one : a (fun _ : Fin 1 ↦ ((1, 2) : Outcome)) = 1 ∧
    b (fun _ : Fin 1 ↦ ((1, 2) : Outcome)) = -1 ∧ c (fun _ : Fin 1 ↦ ((1, 2) : Outcome)) = 1 := by
  decide

/-- 点 A の 1 回の移動は +1 か -1。 -/
theorem stepA_eq_or (o : Outcome) : stepA o = 1 ∨ stepA o = -1 := by
  unfold stepA; split_ifs <;> simp

/-- 点 B の 1 回の移動は +1 か -1。 -/
theorem stepB_eq_or (o : Outcome) : stepB o = 1 ∨ stepB o = -1 := by
  unfold stepB; split_ifs <;> simp

/-- 点 C の 1 回の移動は +1 か -1。 -/
theorem stepC_eq_or (o : Outcome) : stepC o = 1 ∨ stepC o = -1 := by
  unfold stepC; split_ifs <;> simp

/-- 1 回の試行の 36 通りの結果のうち，点 A が負の向きに進むのは 18 通り（X = 1, 3, 5）。 -/
theorem card_stepA_neg : #{o | stepA o = -1} = 18 := by decide

/-- 1 回の試行の 36 通りの結果のうち，点 A が正の向きに進むのは 18 通り（X = 2, 4, 6）。 -/
theorem card_stepA_pos : #{o | stepA o = 1} = 18 := by decide

/-- 1 回の試行の 36 通りの結果のうち，点 B が負の向きに進むのは 24 通り（X = 1, 2, 4, 5）。 -/
theorem card_stepB_neg : #{o | stepB o = -1} = 24 := by decide

/-- 1 回の試行の 36 通りの結果のうち，点 B が正の向きに進むのは 12 通り（X = 3, 6）。 -/
theorem card_stepB_pos : #{o | stepB o = 1} = 12 := by decide

/-- 1 回の試行の 36 通りの結果のうち，点 C が負の向きに進むのは 18 通り（Y = 2, 4, 6）。 -/
theorem card_stepC_neg : #{o | stepC o = -1} = 18 := by decide

/-- 1 回の試行の 36 通りの結果のうち，点 C が正の向きに進むのは 18 通り（Y = 1, 3, 5）。 -/
theorem card_stepC_pos : #{o | stepC o = 1} = 18 := by decide

/-- 1 回の移動が ±1 である点の n 回後の座標は，負の向きに進んだ回数を m として n - 2m。 -/
theorem sum_step_eq {s : Outcome → ℤ} (hs : ∀ o, s o = 1 ∨ s o = -1) {n : ℕ}
    (ω : Fin n → Outcome) : ∑ i, s (ω i) = n - 2 * #{i | s (ω i) = -1} := by
  have h (i : Fin n) : s (ω i) = 1 - 2 * if s (ω i) = -1 then 1 else 0 := by
    rcases hs (ω i) with h | h <;> simp [h]
  rw [sum_congr rfl fun i _ ↦ h i, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- 1 回の移動が ±1 である点が負の向きに進む回がちょうど t である結果の列は，
（負の向きに進む結果の数）^|t|（正の向きに進む結果の数）^(n - |t|) 通り。 -/
theorem card_neg_eq {s : Outcome → ℤ} (hs : ∀ o, s o = 1 ∨ s o = -1) {n : ℕ}
    (t : Finset (Fin n)) :
    #{ω : Fin n → Outcome | ({i | s (ω i) = -1} : Finset (Fin n)) = t} =
      #{o | s o = -1} ^ #t * #{o | s o = 1} ^ (n - #t) := by
  have : ({ω : Fin n → Outcome | ({i | s (ω i) = -1} : Finset (Fin n)) = t} : Finset _) =
      Fintype.piFinset fun i ↦ ({o | s o = -1 ↔ i ∈ t} : Finset Outcome) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
  rw [this, Fintype.card_piFinset]
  have h (i : Fin n) : #{o | s o = -1 ↔ i ∈ t} =
      if i ∈ t then #{o | s o = -1} else #{o | s o = 1} := by
    by_cases hi : i ∈ t
    · simp [hi]
    · simp only [hi, iff_false, ite_false]
      congr 1
      ext o
      rcases hs o with h | h <;> simp [h]
  rw [prod_congr rfl fun i _ ↦ h i, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
    univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
    card_sdiff_of_subset (subset_univ t), card_univ, Fintype.card_fin]

/-- 1 回の移動が ±1 である点の n 回後の座標が n - 2k になる（負の向きにちょうど k 回進む）
結果の列は，nCk（負の向きに進む結果の数）^k（正の向きに進む結果の数）^(n - k) 通り。 -/
theorem card_sum_step_eq {s : Outcome → ℤ} (hs : ∀ o, s o = 1 ∨ s o = -1) (n k : ℕ) :
    #{ω : Fin n → Outcome | ∑ i, s (ω i) = n - 2 * k} =
      n.choose k * #{o | s o = -1} ^ k * #{o | s o = 1} ^ (n - k) := by
  have hiff (ω : Fin n → Outcome) :
      ∑ i, s (ω i) = n - 2 * k ↔ #{i | s (ω i) = -1} = k := by
    rw [sum_step_eq hs]
    omega
  rw [filter_congr fun ω _ ↦ hiff ω, card_eq_sum_card_fiberwise
    (f := fun ω : Fin n → Outcome ↦ ({i | s (ω i) = -1} : Finset (Fin n)))
    (t := powersetCard k univ)
    (fun ω hω ↦ mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hω).2⟩)]
  have h (t : Finset (Fin n)) (ht : t ∈ powersetCard k univ) :
      #{ω ∈ ({ω : Fin n → Outcome | #{i | s (ω i) = -1} = k} : Finset _) |
        ({i | s (ω i) = -1} : Finset (Fin n)) = t} =
        #{o | s o = -1} ^ k * #{o | s o = 1} ^ (n - k) := by
    have hk := (mem_powersetCard.1 ht).2
    rw [filter_filter, ← hk, ← card_neg_eq hs t]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- aₙ = n - 2k となる確率は nCk/2ⁿ（A は 1 回ごとに確率 1/2 で ±1 だけ進む）。 -/
theorem prob_a (n k : ℕ) (hk : k ≤ n) :
    prob n (fun ω ↦ a ω = n - 2 * k) = n.choose k / 2 ^ n := by
  unfold prob a
  rw [card_sum_step_eq stepA_eq_or, card_stepA_neg, card_stepA_pos]
  have : (36 : ℚ) ^ n = 2 ^ n * (18 ^ k * 18 ^ (n - k)) := by
    rw [← pow_add, Nat.add_sub_cancel' hk, ← mul_pow]
    norm_num
  push_cast
  rw [this]
  field_simp

/-- bₙ = n - 2k となる確率は nCk 2^k/3ⁿ（B は 1 回ごとに確率 1/3 で +1，2/3 で -1 だけ進む）。 -/
theorem prob_b (n k : ℕ) (hk : k ≤ n) :
    prob n (fun ω ↦ b ω = n - 2 * k) = n.choose k * 2 ^ k / 3 ^ n := by
  unfold prob b
  rw [card_sum_step_eq stepB_eq_or, card_stepB_neg, card_stepB_pos]
  have : (36 : ℚ) ^ n = 3 ^ n * (12 ^ k * 12 ^ (n - k)) := by
    rw [← pow_add, Nat.add_sub_cancel' hk, ← mul_pow]
    norm_num
  push_cast
  rw [this, show (24 : ℚ) = 2 * 12 by norm_num, mul_pow]
  field_simp

/-- cₙ = n - 2k となる確率は nCk/2ⁿ（C は 1 回ごとに確率 1/2 で ±1 だけ進む）。 -/
theorem prob_c (n k : ℕ) (hk : k ≤ n) :
    prob n (fun ω ↦ c ω = n - 2 * k) = n.choose k / 2 ^ n := by
  unfold prob c
  rw [card_sum_step_eq stepC_eq_or, card_stepC_neg, card_stepC_pos]
  have : (36 : ℚ) ^ n = 2 ^ n * (18 ^ k * 18 ^ (n - k)) := by
    rw [← pow_add, Nat.add_sub_cancel' hk, ← mul_pow]
    norm_num
  push_cast
  rw [this]
  field_simp

/-- 確率は事象の言い換えで変わらない。 -/
theorem prob_congr {n : ℕ} {E F : (Fin n → Outcome) → Prop} [DecidablePred E]
    [DecidablePred F] (h : ∀ ω, E ω ↔ F ω) : prob n E = prob n F := by
  unfold prob
  rw [filter_congr fun ω _ ↦ h ω]

/-- 必ず起こる事象の確率は 1。 -/
theorem prob_true (n : ℕ) : prob n (fun _ ↦ True) = 1 := by
  unfold prob
  rw [filter_true, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_fin]
  norm_num

/-- 事象の確率は，aₙ = n - 2k（A が負の向きにちょうど k 回進む）の場合（k = 0, 1, …, n）に
分けた確率の和。 -/
theorem prob_eq_sum (n : ℕ) (E : (Fin n → Outcome) → Prop) [DecidablePred E] :
    prob n E = ∑ k ∈ range (n + 1), prob n (fun ω ↦ a ω = n - 2 * k ∧ E ω) := by
  unfold prob
  rw [← sum_div, card_eq_sum_card_fiberwise
    (f := fun ω : Fin n → Outcome ↦ #{i | stepA (ω i) = -1}) (t := range (n + 1))
    (fun ω _ ↦ mem_range.2 (Nat.lt_succ_of_le ((card_filter_le _ _).trans
      (by rw [card_univ, Fintype.card_fin]))))]
  push_cast
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [filter_filter]
  congr 2
  ext ω
  simp only [mem_filter, mem_univ, true_and, a, sum_step_eq stepA_eq_or]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨h', by omega⟩

/-- 1 回の試行の 36 通りの結果は，(X を 2 で割った余り，X を 3 で割った余り，Y) の組と 1 対 1 に
対応し，A の動きは第 1 成分（X の偶奇）だけで，B の動きは第 2 成分（X が 3 の倍数か）だけで，
C の動きは第 3 成分（Y）だけで決まる。 -/
theorem exists_equiv : ∃ (e : Outcome ≃ Fin 2 × Fin 3 × Fin 6) (fA : Fin 2 → ℤ)
    (fB : Fin 3 → ℤ) (fC : Fin 6 → ℤ),
    ∀ o, stepA o = fA (e o).1 ∧ stepB o = fB (e o).2.1 ∧ stepC o = fC (e o).2.2 := by
  let g : Fin 6 ≃ Fin 2 × Fin 3 :=
    Equiv.ofBijective (fun x ↦ (⟨x % 2, by omega⟩, ⟨x % 3, by omega⟩)) (by decide)
  refine ⟨(g.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _),
    fun u ↦ if u = 1 then 1 else -1, fun v ↦ if v = 2 then 1 else -1,
    fun w ↦ if (w : ℕ) % 2 = 0 then 1 else -1, ?_⟩
  decide

/-- 1 回の結果を (第 1 成分，第 2 成分，第 3 成分) に分けると，n 回の結果の列は 3 つの成分の列の組と
1 対 1 に対応するので，aₙ，bₙ，cₙ についての条件 P，Q，R を同時に満たす列の数は，それぞれを
満たす成分の列の数の積。 -/
theorem card_and_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : Outcome ≃ α × β × γ) (fA : α → ℤ) (fB : β → ℤ) (fC : γ → ℤ)
    (he : ∀ o, stepA o = fA (e o).1 ∧ stepB o = fB (e o).2.1 ∧ stepC o = fC (e o).2.2)
    (n : ℕ) (P Q R : ℤ → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R] :
    #{ω : Fin n → Outcome | P (a ω) ∧ Q (b ω) ∧ R (c ω)} =
      #{u : Fin n → α | P (∑ i, fA (u i))} * #{v : Fin n → β | Q (∑ i, fB (v i))} *
        #{w : Fin n → γ | R (∑ i, fC (w i))} := by
  rw [mul_assoc, ← card_product, ← card_product]
  apply card_nbij' (fun ω ↦ (fun i ↦ (e (ω i)).1, fun i ↦ (e (ω i)).2.1, fun i ↦ (e (ω i)).2.2))
    (fun x i ↦ e.symm (x.1 i, x.2.1 i, x.2.2 i))
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, a, b, c, he] at hω
    simpa only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq] using hω
  · intro x hx
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq] at hx
    simpa only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, a, b, c, he,
      Equiv.apply_symm_apply] using hx
  · intro ω _
    funext i
    simp
  · intro x _
    ext i <;> simp

/-- 1 回ごとの A，B，C の動きは独立なので，aₙ，bₙ，cₙ についての条件 P，Q，R がすべて成り立つ
確率は，それぞれが成り立つ確率の積。 -/
theorem prob_indep (n : ℕ) (P Q R : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] :
    prob n (fun ω ↦ P (a ω) ∧ Q (b ω) ∧ R (c ω)) =
      prob n (fun ω ↦ P (a ω)) * prob n (fun ω ↦ Q (b ω)) * prob n (fun ω ↦ R (c ω)) := by
  obtain ⟨e, fA, fB, fC, he⟩ := exists_equiv
  have hA := card_and_eq e fA fB fC he n P (fun _ ↦ True) (fun _ ↦ True)
  have hB := card_and_eq e fA fB fC he n (fun _ ↦ True) Q (fun _ ↦ True)
  have hC := card_and_eq e fA fB fC he n (fun _ ↦ True) (fun _ ↦ True) R
  simp only [and_true, true_and, filter_true, card_univ, Fintype.card_fun,
    Fintype.card_fin] at hA hB hC
  unfold prob
  rw [card_and_eq e fA fB fC he n P Q R, hA, hB, hC]
  have : (36 : ℚ) ^ n = 2 ^ n * 3 ^ n * 6 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
  push_cast
  rw [this]
  field_simp

/-- aₙ，bₙ についての条件 P，Q がともに成り立つ確率は，それぞれが成り立つ確率の積。 -/
theorem prob_indep_ab (n : ℕ) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] :
    prob n (fun ω ↦ P (a ω) ∧ Q (b ω)) = prob n (fun ω ↦ P (a ω)) * prob n (fun ω ↦ Q (b ω)) := by
  rw [prob_congr (F := fun ω ↦ P (a ω) ∧ Q (b ω) ∧ True) (by simp),
    prob_indep n P Q fun _ ↦ True, prob_true, mul_one]

/-- aₙ，cₙ についての条件 P，R がともに成り立つ確率は，それぞれが成り立つ確率の積。 -/
theorem prob_indep_ac (n : ℕ) (P R : ℤ → Prop) [DecidablePred P] [DecidablePred R] :
    prob n (fun ω ↦ P (a ω) ∧ R (c ω)) = prob n (fun ω ↦ P (a ω)) * prob n (fun ω ↦ R (c ω)) := by
  rw [prob_congr (F := fun ω ↦ P (a ω) ∧ True ∧ R (c ω)) (by simp),
    prob_indep n P (fun _ ↦ True) R, prob_true, mul_one]

/-- (1) a₂ = b₂ となる確率は 13/36，a₂ = b₂ = c₂ となる確率は 7/48。 -/
theorem part1 :
    prob 2 (fun ω ↦ a ω = b ω) = 13 / 36 ∧ prob 2 (fun ω ↦ a ω = b ω ∧ b ω = c ω) = 7 / 48 := by
  have hab (k : ℕ) (hk : k ∈ range (2 + 1)) :
      prob 2 (fun ω ↦ a ω = ((2 : ℕ) : ℤ) - 2 * k ∧ a ω = b ω) =
        (Nat.choose 2 k : ℚ) / 2 ^ 2 * ((Nat.choose 2 k : ℚ) * 2 ^ k / 3 ^ 2) := by
    have hk : k ≤ 2 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have := prob_indep_ab 2 (fun x ↦ x = ((2 : ℕ) : ℤ) - 2 * k) (fun x ↦ x = ((2 : ℕ) : ℤ) - 2 * k)
    beta_reduce at this
    rw [prob_congr (F := fun ω ↦ a ω = ((2 : ℕ) : ℤ) - 2 * k ∧ b ω = ((2 : ℕ) : ℤ) - 2 * k)
      fun ω ↦ ⟨fun ⟨h, h'⟩ ↦ ⟨h, h' ▸ h⟩, fun ⟨h, h'⟩ ↦ ⟨h, h.trans h'.symm⟩⟩, this,
      prob_a 2 k hk, prob_b 2 k hk]
  have habc (k : ℕ) (hk : k ∈ range (2 + 1)) :
      prob 2 (fun ω ↦ a ω = ((2 : ℕ) : ℤ) - 2 * k ∧ a ω = b ω ∧ b ω = c ω) =
        (Nat.choose 2 k : ℚ) / 2 ^ 2 * ((Nat.choose 2 k : ℚ) * 2 ^ k / 3 ^ 2) *
          ((Nat.choose 2 k : ℚ) / 2 ^ 2) := by
    have hk : k ≤ 2 := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have := prob_indep 2 (fun x ↦ x = ((2 : ℕ) : ℤ) - 2 * k) (fun x ↦ x = ((2 : ℕ) : ℤ) - 2 * k)
      (fun x ↦ x = ((2 : ℕ) : ℤ) - 2 * k)
    beta_reduce at this
    rw [prob_congr (F := fun ω ↦ a ω = ((2 : ℕ) : ℤ) - 2 * k ∧ b ω = ((2 : ℕ) : ℤ) - 2 * k ∧
        c ω = ((2 : ℕ) : ℤ) - 2 * k)
      fun ω ↦ ⟨fun ⟨h, h', h''⟩ ↦ ⟨h, h' ▸ h, h'' ▸ h' ▸ h⟩,
        fun ⟨h, h', h''⟩ ↦ ⟨h, h.trans h'.symm, h'.trans h''.symm⟩⟩, this,
      prob_a 2 k hk, prob_b 2 k hk, prob_c 2 k hk]
  constructor
  · rw [prob_eq_sum, sum_congr rfl hab]
    simp [sum_range_succ]
    norm_num
  · rw [prob_eq_sum, sum_congr rfl habc]
    simp [sum_range_succ]
    norm_num

/-- (2) aₙ = n - 2 となる確率も cₙ = n - 2 となる確率も n/2ⁿ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob n (fun ω ↦ a ω = n - 2) = n / 2 ^ n ∧ prob n (fun ω ↦ c ω = n - 2) = n / 2 ^ n := by
  have h (x : ℤ) : x = n - 2 ↔ x = n - 2 * ((1 : ℕ) : ℤ) := by push_cast; ring_nf
  rw [prob_congr fun ω ↦ h (a ω), prob_congr fun ω ↦ h (c ω), prob_a n 1 hn, prob_c n 1 hn,
    Nat.choose_one_right]
  exact ⟨rfl, rfl⟩

/-- (3) p/q = 2(2/3)ⁿ。 -/
theorem part3 (n : ℕ) (hn : 0 < n) : p n / q n = 2 * (2 / 3) ^ n := by
  have h (x : ℤ) : x = n - 2 ↔ x = n - 2 * ((1 : ℕ) : ℤ) := by push_cast; ring_nf
  have hp := prob_indep_ab n (fun x ↦ x = (n : ℤ) - 2) (fun x ↦ x = (n : ℤ) - 2)
  have hq := prob_indep_ac n (fun x ↦ x = (n : ℤ) - 2) (fun x ↦ x = (n : ℤ) - 2)
  beta_reduce at hp hq
  rw [p, q, hp, hq, prob_congr fun ω ↦ h (a ω), prob_congr fun ω ↦ h (b ω),
    prob_congr fun ω ↦ h (c ω), prob_a n 1 hn, prob_b n 1 hn, prob_c n 1 hn,
    Nat.choose_one_right, div_pow]
  field_simp

namespace Alt.DirectCount

/-- 2 点が負の向きに進む回がそれぞれちょうど S，T である結果の列の数は，各回 l について
「1 点目が負の向きに進むのは l ∈ S のとき，2 点目が負の向きに進むのは l ∈ T のとき」を満たす
1 回の結果の数の積。 -/
theorem card_neg_neg_eq (s₁ s₂ : Outcome → ℤ) {n : ℕ} (S T : Finset (Fin n)) :
    #{ω : Fin n → Outcome | ({i | s₁ (ω i) = -1} : Finset (Fin n)) = S ∧
        ({i | s₂ (ω i) = -1} : Finset (Fin n)) = T} =
      ∏ l, #{o | (s₁ o = -1 ↔ l ∈ S) ∧ (s₂ o = -1 ↔ l ∈ T)} := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, forall_and]

/-- 1 回の移動が ±1 である 2 点の n 回後の座標がともに n - 2 になる結果の列の数は，2 点が負の
向きに進む回 i，j（それぞれ 1 回だけ）の選び方ごとの列の数の和。 -/
theorem card_eq_sum {s₁ s₂ : Outcome → ℤ} (hs₁ : ∀ o, s₁ o = 1 ∨ s₁ o = -1)
    (hs₂ : ∀ o, s₂ o = 1 ∨ s₂ o = -1) (n : ℕ) :
    #{ω : Fin n → Outcome | ∑ i, s₁ (ω i) = n - 2 ∧ ∑ i, s₂ (ω i) = n - 2} =
      ∑ ST ∈ powersetCard 1 (univ : Finset (Fin n)) ×ˢ powersetCard 1 univ,
        ∏ l, #{o | (s₁ o = -1 ↔ l ∈ ST.1) ∧ (s₂ o = -1 ↔ l ∈ ST.2)} := by
  have hiff {s : Outcome → ℤ} (hs : ∀ o, s o = 1 ∨ s o = -1) (ω : Fin n → Outcome) :
      ∑ i, s (ω i) = n - 2 ↔ #{i | s (ω i) = -1} = 1 := by
    rw [sum_step_eq hs]
    omega
  rw [card_eq_sum_card_fiberwise (f := fun ω : Fin n → Outcome ↦
      (({i | s₁ (ω i) = -1} : Finset (Fin n)), ({i | s₂ (ω i) = -1} : Finset (Fin n))))
    (t := powersetCard 1 univ ×ˢ powersetCard 1 univ)
    (fun ω hω ↦ by
      rw [mem_coe, mem_filter, hiff hs₁, hiff hs₂] at hω
      exact mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hω.2.1⟩,
        mem_powersetCard.2 ⟨subset_univ _, hω.2.2⟩⟩)]
  refine sum_congr rfl fun ST hST ↦ ?_
  obtain ⟨hS, hT⟩ := mem_product.1 hST
  rw [← card_neg_neg_eq, filter_filter]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, hiff hs₁, hiff hs₂, Prod.ext_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁ ▸ (mem_powersetCard.1 hS).2, h₂ ▸ (mem_powersetCard.1 hT).2⟩, h₁, h₂⟩

/-- 1 回の結果で，A，B が負の向きに進むかどうかを指定した結果の数：B が負の向きに進むなら
12 通り（A も負なら X = 1, 5，A は正なら X = 2, 4），B が正の向きに進むなら 6 通り（A が負なら
X = 3，正なら X = 6）。 -/
theorem card_stepA_stepB (x y : Prop) [Decidable x] [Decidable y] :
    #{o | (stepA o = -1 ↔ x) ∧ (stepB o = -1 ↔ y)} = if y then 12 else 6 := by
  by_cases hx : x <;> by_cases hy : y <;>
    simp only [hx, hy, iff_true, iff_false, ite_true, ite_false] <;> decide

/-- 1 回の結果で，A，C が負の向きに進むかどうかを指定した結果の数はどれも 9 通り（X の偶奇
3 通りずつと Y の偶奇 3 通りずつ）。 -/
theorem card_stepA_stepC (x y : Prop) [Decidable x] [Decidable y] :
    #{o | (stepA o = -1 ↔ x) ∧ (stepC o = -1 ↔ y)} = 9 := by
  by_cases hx : x <;> by_cases hy : y <;>
    simp only [hx, hy, iff_true, iff_false] <;> decide

/-- aₙ = bₙ = n - 2 となる結果の列は n² · 12 · 6ⁿ⁻¹ 通り：A，B が負の向きに進む回 i，j の選び方
n² 通りのそれぞれで，j 回目は 12 通り，それ以外の回は 6 通り。 -/
theorem card_p (n : ℕ) :
    #{ω : Fin n → Outcome | a ω = n - 2 ∧ b ω = n - 2} = n * n * (12 * 6 ^ (n - 1)) := by
  unfold a b
  rw [card_eq_sum stepA_eq_or stepB_eq_or]
  have h (ST : Finset (Fin n) × Finset (Fin n))
      (hST : ST ∈ powersetCard 1 (univ : Finset (Fin n)) ×ˢ powersetCard 1 univ) :
      ∏ l, #{o | (stepA o = -1 ↔ l ∈ ST.1) ∧ (stepB o = -1 ↔ l ∈ ST.2)} =
        12 * 6 ^ (n - 1) := by
    have hT := (mem_powersetCard.1 (mem_product.1 hST).2).2
    rw [prod_congr rfl fun l _ ↦ card_stepA_stepB _ _, prod_ite, prod_const, prod_const,
      filter_mem_eq_inter, univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hT, pow_one]
  rw [sum_congr rfl h, sum_const, card_product, card_powersetCard, card_univ, Fintype.card_fin,
    Nat.choose_one_right, smul_eq_mul]

/-- aₙ = cₙ = n - 2 となる結果の列は n² · 9ⁿ 通り：A，C が負の向きに進む回 i，j の選び方
n² 通りのそれぞれで，どの回も 9 通り。 -/
theorem card_q (n : ℕ) :
    #{ω : Fin n → Outcome | a ω = n - 2 ∧ c ω = n - 2} = n * n * 9 ^ n := by
  unfold a c
  rw [card_eq_sum stepA_eq_or stepC_eq_or]
  rw [sum_congr rfl fun ST _ ↦ (prod_congr rfl fun l _ ↦ card_stepA_stepC _ _).trans
      (by rw [prod_const, card_univ, Fintype.card_fin]),
    sum_const, card_product, card_powersetCard, card_univ, Fintype.card_fin,
    Nat.choose_one_right, smul_eq_mul]

/-- (3) 別解（結果の列を直接数える）：p = n² · 12 · 6ⁿ⁻¹/36ⁿ，q = n² · 9ⁿ/36ⁿ より
p/q = 2(2/3)ⁿ。 -/
theorem part3 (n : ℕ) (hn : 0 < n) : p n / q n = 2 * (2 / 3) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p, q, prob, prob, card_p, card_q, Nat.add_sub_cancel]
  push_cast
  rw [show (6 : ℚ) = 2 * 3 by norm_num, show (9 : ℚ) = 3 * 3 by norm_num, mul_pow, mul_pow,
    div_pow]
  field_simp
  ring

end Alt.DirectCount

end NyushiMath.Tohoku.Y2026.LateScience.Problem05
