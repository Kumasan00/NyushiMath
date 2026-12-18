module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem03/README.md)

さいころを n 回投げた結果を `ω : Fin n → Fin 6` で表す（`ω k` は k + 1 回目の結果）。6ⁿ 通りの
列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem03

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- X_{k+1}：k + 1 回目に出た目を 4 で割った余り（添字 `k : Fin n` は 0 始まり）。 -/
def X {n : ℕ} (ω : Fin n → Fin 6) (k : Fin n) : ℕ := face (ω k) % 4

/-- 余事象の確率：P(E) = 1 - P(E でない)。 -/
theorem prob_eq_one_sub_prob_not (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] :
    prob n E = 1 - prob n (fun ω ↦ ¬ E ω) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin 6))) E
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  unfold prob
  rw [eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, h]
  push_cast
  exact div_self (by positivity)

/-! ### (1) -/

/-- 2 回の目 a，b を 4 で割った余りの積が 6 を超えるのは，a，b がともに 3 の目（余りがともに 3 で
積は 9）のときに限る（36 通りの表）。 -/
theorem six_lt_mul_iff (a b : Fin 6) : 6 < face a % 4 * (face b % 4) ↔ a = 2 ∧ b = 2 := by
  decide +revert

/-- 積 X₁X₂ が 6 を超える目の出方は，2 回とも 3 の目が出る 1 通り。 -/
theorem card_six_lt : #{ω : Fin 2 → Fin 6 | ¬ X ω 0 * X ω 1 ≤ 6} = 1 := by
  rw [card_eq_one]
  refine ⟨![2, 2], ?_⟩
  ext ω
  simp only [mem_filter, mem_univ, true_and, mem_singleton, not_le, X, six_lt_mul_iff]
  constructor
  · rintro ⟨h₀, h₁⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- (1) n = 2 のとき，積 X₁X₂ が 6 以下である確率は 35/36。 -/
theorem part1 : prob 2 (fun ω ↦ X ω 0 * X ω 1 ≤ 6) = 35 / 36 := by
  rw [prob_eq_one_sub_prob_not, prob, card_six_lt]
  norm_num

/-! ### (2) -/

/-- X_k は 4 で割った余りだから 4 未満。 -/
theorem X_lt_four {n : ℕ} (ω : Fin n → Fin 6) (k : Fin n) : X ω k < 4 :=
  Nat.mod_lt _ (by norm_num)

/-- 積 X₁X₂⋯Xₙ が 4 の倍数でないのは，すべての X_k が奇数であるか，ちょうど 1 つの X_k が 2 で
残りがすべて奇数であるとき。 -/
theorem not_four_dvd_prod_iff {n : ℕ} (ω : Fin n → Fin 6) :
    ¬ 4 ∣ ∏ k, X ω k ↔
      (∀ k, Odd (X ω k)) ∨ ∃ k, X ω k = 2 ∧ ∀ j, j ≠ k → Odd (X ω j) := by
  constructor
  · -- 対偶：偶数の X_k があり，それが 0 であるか，偶数の X_j がもう 1 つあれば，積は 4 の倍数
    intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨k, hk⟩, hc⟩ := hc
    have hk4 := X_lt_four ω k
    rw [Nat.even_iff] at hk
    have hk' : X ω k = 0 ∨ X ω k = 2 := by omega
    rcases hk' with hk' | hk'
    · exact h (prod_eq_zero (mem_univ k) hk' ▸ dvd_zero 4)
    · obtain ⟨j, hj, hjo⟩ := hc k hk'
      rw [even_iff_two_dvd] at hjo
      have h₁ : ∏ i ∈ {k, j}, X ω i ∣ ∏ i, X ω i :=
        prod_dvd_prod_of_subset _ _ _ (subset_univ _)
      rw [prod_pair hj.symm, hk'] at h₁
      exact h ((mul_dvd_mul_left 2 hjo).trans h₁)
  · rintro (h | ⟨k, hk, h⟩) ⟨c, hc⟩
    · -- 奇数の積は奇数
      obtain ⟨m, hm⟩ := prod_induction _ Odd (fun _ _ ↦ Odd.mul) odd_one fun k _ ↦ h k
      rw [hm] at hc
      omega
    · -- 2 と奇数の積は 4 の倍数でない
      obtain ⟨m, hm⟩ := prod_induction (s := univ.erase k) _ Odd (fun _ _ ↦ Odd.mul) odd_one
        fun j hj ↦ h j (ne_of_mem_erase hj)
      rw [← mul_prod_erase univ _ (mem_univ k), hk, hm] at hc
      omega

/-- さいころの目のうち，4 で割った余りが奇数（1 か 3）のものは 1，3，5 の 3 通り。 -/
theorem card_odd : #{d : Fin 6 | Odd (face d % 4)} = 3 := by
  decide

/-- さいころの目のうち，4 で割った余りが 2 のものは 2，6 の 2 通り。 -/
theorem card_two : #{d : Fin 6 | face d % 4 = 2} = 2 := by
  decide

/-- すべての X_k が奇数である目の出方は 3ⁿ 通り。 -/
theorem card_all_odd (n : ℕ) : #{ω : Fin n → Fin 6 | ∀ k, Odd (X ω k)} = 3 ^ n := by
  have h : ({ω : Fin n → Fin 6 | ∀ k, Odd (X ω k)} : Finset _) =
      Fintype.piFinset fun _ ↦ ({d : Fin 6 | Odd (face d % 4)} : Finset (Fin 6)) := by
    ext ω
    rw [mem_filter, Fintype.mem_piFinset]
    simp [X]
  rw [h, Fintype.card_piFinset_const, card_odd]

/-- X_k = 2 で，残りの n 個がすべて奇数である目の出方は 2 · 3ⁿ 通り。 -/
theorem card_two_and_odd {n : ℕ} (k : Fin (n + 1)) :
    #{ω : Fin (n + 1) → Fin 6 | X ω k = 2 ∧ ∀ j, j ≠ k → Odd (X ω j)} = 2 * 3 ^ n := by
  have h : ({ω : Fin (n + 1) → Fin 6 | X ω k = 2 ∧ ∀ j, j ≠ k → Odd (X ω j)} : Finset _) =
      Fintype.piFinset fun j ↦
        if j = k then ({d : Fin 6 | face d % 4 = 2} : Finset (Fin 6))
        else ({d : Fin 6 | Odd (face d % 4)} : Finset (Fin 6)) := by
    ext ω
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and, X]
    constructor
    · rintro ⟨h₁, h₂⟩ j
      by_cases hj : j = k
      · subst hj
        simpa using h₁
      · simpa [hj] using h₂ j hj
    · intro h
      exact ⟨by simpa using h k, fun j hj ↦ by simpa [hj] using h j⟩
  rw [h, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ k), ite_eq_left rfl, card_two,
    prod_congr rfl fun j hj ↦ by rw [ite_eq_right (ne_of_mem_erase hj), card_odd], prod_const,
    card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- 積 X₁X₂⋯Xₙ₊₁ が 4 の倍数でない目の出方は，すべて奇数の 3ⁿ⁺¹ 通りと，2 になる X_k の選び方
n + 1 通りそれぞれについての 2 · 3ⁿ 通りを合わせた 3ⁿ⁺¹ + (n + 1) · 2 · 3ⁿ 通り。 -/
theorem card_not_four_dvd (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | ¬ 4 ∣ ∏ k, X ω k} = 3 ^ (n + 1) + (n + 1) * (2 * 3 ^ n) := by
  have h : ({ω : Fin (n + 1) → Fin 6 | ¬ 4 ∣ ∏ k, X ω k} : Finset _) =
      ({ω | ∀ k, Odd (X ω k)} : Finset (Fin (n + 1) → Fin 6)) ∪
        univ.biUnion fun k ↦
          ({ω | X ω k = 2 ∧ ∀ j, j ≠ k → Odd (X ω j)} : Finset (Fin (n + 1) → Fin 6)) := by
    ext ω
    simp [not_four_dvd_prod_iff]
  rw [h, card_union_of_disjoint, card_biUnion, card_all_odd,
    sum_congr rfl fun k _ ↦ card_two_and_odd k, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  · -- 2 になる X_k が異なれば排反
    intro k _ k' _ hkk'
    rw [Function.onFun, disjoint_left]
    intro ω hω hω'
    simp only [mem_filter, mem_univ, true_and] at hω hω'
    have := hω'.2 k hkk'
    rw [hω.1] at this
    exact absurd this (by decide)
  · -- すべて奇数の場合と 2 がある場合は排反
    rw [disjoint_left]
    intro ω hω hω'
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω hω'
    obtain ⟨k, hk, -⟩ := hω'
    have := hω k
    rw [hk] at this
    exact absurd this (by decide)

/-- (2) 積 X₁X₂⋯Xₙ が 4 の倍数（0 を含む）である確率は 1 - (2n + 3)/(3·2ⁿ)。 -/
theorem part2 (n : ℕ) :
    prob n (fun ω ↦ 4 ∣ ∏ k, X ω k) = 1 - (2 * n + 3) / (3 * 2 ^ n) := by
  rw [prob_eq_one_sub_prob_not, prob]
  cases n with
  | zero => simp
  | succ n =>
    rw [card_not_four_dvd, show (6 : ℚ) = 3 * 2 by norm_num, mul_pow]
    push_cast
    field_simp
    ring

/-! ### (3) -/

/-- n + 1 回目の目 d で場合分けする：n + 1 回投げたときの事象 E の確率は，n 回目までの結果 ω に
目 d を続けた列が E を満たす確率の，d = 1, 2, …, 6 についての平均。 -/
theorem prob_succ (n : ℕ) (E : (Fin (n + 1) → Fin 6) → Prop) [DecidablePred E] :
    prob (n + 1) E = (∑ d : Fin 6, prob n fun ω ↦ E (Fin.snoc (α := fun _ ↦ Fin 6) ω d)) / 6 := by
  have h : #{ω | E ω} =
      ∑ d : Fin 6, #{ω : Fin n → Fin 6 | E (Fin.snoc (α := fun _ ↦ Fin 6) ω d)} := by
    simp only [card_filter]
    rw [← (Fin.snocEquiv fun _ ↦ Fin 6).sum_comp, Fintype.sum_prod_type]
    rfl
  unfold prob
  rw [h, ← sum_div, pow_succ]
  push_cast
  field_simp

/-- n + 1 回の積は，n 回目までの積に Xₙ₊₁ を掛けたもの。 -/
theorem prod_X_snoc {n : ℕ} (ω : Fin n → Fin 6) (d : Fin 6) :
    ∏ k, X (Fin.snoc (α := fun _ ↦ Fin 6) ω d) k = (∏ k, X ω k) * (face d % 4) := by
  rw [Fin.prod_univ_castSucc]
  simp only [X, Fin.snoc_castSucc, Fin.snoc_last]

/-- 起こりえない事象の確率は 0。 -/
theorem prob_false (n : ℕ) : prob n (fun _ ↦ False) = 0 := by
  simp [prob]

/-- 積 P に目 d を 4 で割った余りを掛けて 3 で割った余りが 2 になるのは，目が 1，5（余り 1）で P の
余りが 2 のときと，目が 2，6（余り 2）で P の余りが 1 のとき。 -/
theorem mul_mod_three_eq_two_iff (P : ℕ) (d : Fin 6) :
    P * (face d % 4) % 3 = 2 ↔ (d = 0 ∨ d = 4) ∧ P % 3 = 2 ∨ (d = 1 ∨ d = 5) ∧ P % 3 = 1 := by
  fin_cases d <;> simp [face] <;> omega

/-- 積 P に目 d を 4 で割った余りを掛けて 3 で割った余りが 1 になるのは，目が 1，5（余り 1）で P の
余りが 1 のときと，目が 2，6（余り 2）で P の余りが 2 のとき。 -/
theorem mul_mod_three_eq_one_iff (P : ℕ) (d : Fin 6) :
    P * (face d % 4) % 3 = 1 ↔ (d = 0 ∨ d = 4) ∧ P % 3 = 1 ∨ (d = 1 ∨ d = 5) ∧ P % 3 = 2 := by
  fin_cases d <;> simp [face] <;> omega

/-- 積を 3 で割った余りが 2，1 である確率を pₙ，qₙ とすると，pₙ₊₁ = (pₙ + qₙ)/3。 -/
theorem prob_mod_three_eq_two_succ (n : ℕ) :
    prob (n + 1) (fun ω ↦ (∏ k, X ω k) % 3 = 2) =
      (prob n (fun ω ↦ (∏ k, X ω k) % 3 = 2) + prob n (fun ω ↦ (∏ k, X ω k) % 3 = 1)) / 3 := by
  rw [prob_succ]
  simp only [prod_X_snoc, mul_mod_three_eq_two_iff, Fin.sum_univ_six]
  simp [prob_false]
  ring

/-- 同じく qₙ₊₁ = (qₙ + pₙ)/3。 -/
theorem prob_mod_three_eq_one_succ (n : ℕ) :
    prob (n + 1) (fun ω ↦ (∏ k, X ω k) % 3 = 1) =
      (prob n (fun ω ↦ (∏ k, X ω k) % 3 = 1) + prob n (fun ω ↦ (∏ k, X ω k) % 3 = 2)) / 3 := by
  rw [prob_succ]
  simp only [prod_X_snoc, mul_mod_three_eq_one_iff, Fin.sum_univ_six]
  simp [prob_false]
  ring

/-- pₙ + qₙ = (2/3)ⁿ（公比 2/3 の等比数列で，p₀ + q₀ = 1）。 -/
theorem prob_two_add_prob_one (n : ℕ) :
    prob n (fun ω ↦ (∏ k, X ω k) % 3 = 2) + prob n (fun ω ↦ (∏ k, X ω k) % 3 = 1) =
      (2 / 3) ^ n := by
  induction n with
  | zero => simp [prob]
  | succ n ih =>
    rw [prob_mod_three_eq_two_succ, prob_mod_three_eq_one_succ, pow_succ, ← ih]
    ring

/-- (3) 積 X₁X₂⋯Xₙ を 3 で割った余りが 2 である確率は 2ⁿ⁻¹/3ⁿ。 -/
theorem part3 (n : ℕ) (hn : 1 ≤ n) :
    prob n (fun ω ↦ (∏ k, X ω k) % 3 = 2) = 2 ^ (n - 1) / 3 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [prob_mod_three_eq_two_succ, prob_two_add_prob_one, Nat.add_sub_cancel, div_pow, pow_succ]
  field_simp

/-! ### 別解 -/

namespace Alt.Recurrence

/-- 積 P に目 d を 4 で割った余りを掛けたものが奇数になるのは，目が 1，3，5（余りが奇数）で P が奇数の
とき。 -/
theorem odd_mul_iff (P : ℕ) (d : Fin 6) :
    Odd (P * (face d % 4)) ↔ (d = 0 ∨ d = 2 ∨ d = 4) ∧ Odd P := by
  fin_cases d <;> simp [face, Nat.odd_iff]
  omega

/-- 積 P に目 d を 4 で割った余りを掛けたものが 4 の倍数になるのは，目が 4（余り 0）のとき，
目が 1，3，5（余りが奇数）で P が 4 の倍数のとき，目が 2，6（余り 2）で P が偶数のとき。 -/
theorem four_dvd_mul_iff (P : ℕ) (d : Fin 6) :
    4 ∣ P * (face d % 4) ↔
      d = 3 ∨ (d = 0 ∨ d = 2 ∨ d = 4) ∧ 4 ∣ P ∨ (d = 1 ∨ d = 5) ∧ Even P := by
  fin_cases d <;> simp [face, Nat.even_iff] <;> omega

/-- 積が奇数である確率を aₙ とすると，aₙ₊₁ = aₙ/2。 -/
theorem prob_odd_succ (n : ℕ) :
    prob (n + 1) (fun ω ↦ Odd (∏ k, X ω k)) = prob n (fun ω ↦ Odd (∏ k, X ω k)) / 2 := by
  rw [prob_succ]
  simp only [prod_X_snoc, odd_mul_iff, Fin.sum_univ_six]
  simp [prob_false]
  ring

/-- 積が奇数である確率は aₙ = 1/2ⁿ。 -/
theorem prob_odd (n : ℕ) : prob n (fun ω ↦ Odd (∏ k, X ω k)) = 1 / 2 ^ n := by
  induction n with
  | zero => simp [prob]
  | succ n ih =>
    rw [prob_odd_succ, ih, pow_succ]
    field_simp

/-- 積が偶数である確率は 1 - aₙ = 1 - 1/2ⁿ（余事象）。 -/
theorem prob_even (n : ℕ) : prob n (fun ω ↦ Even (∏ k, X ω k)) = 1 - 1 / 2 ^ n := by
  rw [prob_eq_one_sub_prob_not, ← prob_odd]
  simp only [Nat.not_even_iff_odd]

/-- 必ず起こる事象の確率は 1。 -/
theorem prob_true (n : ℕ) : prob n (fun _ ↦ True) = 1 := by
  simp [prob]

/-- 積が 4 の倍数である確率を cₙ とすると，cₙ₊₁ = 1/6 + cₙ/2 + (1 - 1/2ⁿ)/3。 -/
theorem prob_four_dvd_succ (n : ℕ) :
    prob (n + 1) (fun ω ↦ 4 ∣ ∏ k, X ω k) =
      1 / 6 + prob n (fun ω ↦ 4 ∣ ∏ k, X ω k) / 2 + (1 - 1 / 2 ^ n) / 3 := by
  rw [prob_succ, ← prob_even]
  simp only [prod_X_snoc, four_dvd_mul_iff, Fin.sum_univ_six]
  simp [prob_true]
  ring

/-- (2) 別解（漸化式）：積 X₁X₂⋯Xₙ が 4 の倍数（0 を含む）である確率は 1 - (2n + 3)/(3·2ⁿ)。 -/
theorem part2 (n : ℕ) :
    prob n (fun ω ↦ 4 ∣ ∏ k, X ω k) = 1 - (2 * n + 3) / (3 * 2 ^ n) := by
  induction n with
  | zero => simp [prob]
  | succ n ih =>
    rw [prob_four_dvd_succ, ih]
    push_cast
    field_simp
    ring

end Alt.Recurrence

namespace Alt.LegendreSymbol

/-- 3 を法とする平方剰余記号 (P/3) の値：P を 3 で割った余りが 1，2，0 のとき，それぞれ 1，-1，0。 -/
theorem legendreSym_three (P : ℕ) :
    legendreSym 3 P = (if P % 3 = 1 then 1 else 0) - (if P % 3 = 2 then 1 else 0) := by
  have h₂ : legendreSym 3 (2 : ℕ) = -1 := by
    rw [legendreSym.eq_neg_one_iff']
    decide
  have h : P % 3 = 0 ∨ P % 3 = 1 ∨ P % 3 = 2 := by omega
  rw [legendreSym.mod, ← Int.natCast_emod]
  rcases h with h | h | h <;> rw [h]
  · simp
  · simp
  · simpa using h₂

/-- 記号の 2 乗 (P/3)² は，P が 3 の倍数でなければ 1，3 の倍数ならば 0。 -/
theorem legendreSym_three_sq (P : ℕ) :
    legendreSym 3 P ^ 2 = (if P % 3 = 1 then 1 else 0) + (if P % 3 = 2 then 1 else 0) := by
  rw [legendreSym_three]
  split_ifs <;> omega

/-- 平方剰余記号の乗法性：積 X₁X₂⋯Xₙ の記号は，各 X_k の記号の積。 -/
theorem legendreSym_prod {n : ℕ} (ω : Fin n → Fin 6) :
    legendreSym 3 (∏ k, X ω k : ℕ) = ∏ k, legendreSym 3 (face (ω k) % 4 : ℕ) := by
  rw [Nat.cast_prod]
  exact map_prod (legendreSym.hom 3) _ _

/-- さいころの 6 つの目について，目を 4 で割った余りの記号を加えると 1 - 1 + 0 + 0 + 1 - 1 = 0。 -/
theorem sum_legendreSym : ∑ d : Fin 6, legendreSym 3 (face d % 4 : ℕ) = 0 := by
  simp only [legendreSym_three]
  decide

/-- さいころの 6 つの目について，目を 4 で割った余りの記号の 2 乗を加えると 1 + 1 + 0 + 0 + 1 + 1 = 4。 -/
theorem sum_legendreSym_sq : ∑ d : Fin 6, legendreSym 3 (face d % 4 : ℕ) ^ 2 = 4 := by
  simp only [legendreSym_three_sq]
  decide

/-- 積を 3 で割った余りが 1 である目の出方の数から，余りが 2 である目の出方の数を引くと，
Σ_ω (X₁X₂⋯Xₙ/3) = (Σ_d (X(d)/3))ⁿ = 0ⁿ。 -/
theorem card_one_sub_card_two (n : ℕ) :
    (#{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 1} : ℤ) -
      #{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 2} = 0 ^ n := by
  calc (#{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 1} : ℤ) -
        #{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 2}
      = ∑ ω : Fin n → Fin 6, legendreSym 3 (∏ k, X ω k : ℕ) := by
        simp only [card_filter, Nat.cast_sum, ← sum_sub_distrib, legendreSym_three, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
    _ = (∑ d : Fin 6, legendreSym 3 (face d % 4 : ℕ)) ^ n := by
        simp only [legendreSym_prod, Fintype.sum_pow]
    _ = 0 ^ n := by rw [sum_legendreSym]

/-- 積を 3 で割った余りが 1 である目の出方の数と，余りが 2 である目の出方の数を加えると，
Σ_ω (X₁X₂⋯Xₙ/3)² = (Σ_d (X(d)/3)²)ⁿ = 4ⁿ。 -/
theorem card_one_add_card_two (n : ℕ) :
    (#{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 1} : ℤ) +
      #{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 2} = 4 ^ n := by
  calc (#{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 1} : ℤ) +
        #{ω : Fin n → Fin 6 | (∏ k, X ω k) % 3 = 2}
      = ∑ ω : Fin n → Fin 6, legendreSym 3 (∏ k, X ω k : ℕ) ^ 2 := by
        simp only [card_filter, Nat.cast_sum, ← sum_add_distrib, legendreSym_three_sq,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = (∑ d : Fin 6, legendreSym 3 (face d % 4 : ℕ) ^ 2) ^ n := by
        simp only [legendreSym_prod, ← prod_pow, Fintype.sum_pow]
    _ = 4 ^ n := by rw [sum_legendreSym_sq]

/-- (3) 別解（平方剰余記号）：積 X₁X₂⋯Xₙ を 3 で割った余りが 2 である確率は 2ⁿ⁻¹/3ⁿ。 -/
theorem part3 (n : ℕ) (hn : 1 ≤ n) :
    prob n (fun ω ↦ (∏ k, X ω k) % 3 = 2) = 2 ^ (n - 1) / 3 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h₁ := card_one_sub_card_two (m + 1)
  have h₂ := card_one_add_card_two (m + 1)
  rw [zero_pow m.succ_ne_zero] at h₁
  have h : (#{ω : Fin (m + 1) → Fin 6 | (∏ k, X ω k) % 3 = 2} : ℤ) = 2 * 4 ^ m := by
    rw [pow_succ] at h₂
    linarith
  have h' : (#{ω : Fin (m + 1) → Fin 6 | (∏ k, X ω k) % 3 = 2} : ℚ) = 2 * 4 ^ m := by
    exact_mod_cast h
  rw [prob, h', Nat.add_sub_cancel, show (4 : ℚ) = 2 * 2 by norm_num,
    show (6 : ℚ) = 2 * 3 by norm_num, mul_pow, mul_pow]
  field_simp
  ring

end Alt.LegendreSymbol

end NyushiMath.Chiba.Y2026.LateScience.Problem03
