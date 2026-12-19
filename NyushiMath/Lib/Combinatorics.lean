module

public import Mathlib

/-!
# 重複組合せ・同じものを含む順列・試行の列の数え上げ・独立な試行

受験数学で公式として使われる，または答案で暗黙に使われるが Mathlib に（その形では）ないもの。

- x₁ + x₂ + ⋯ + xₖ = n を満たす0以上の整数の組 (x₁, …, xₖ) の個数は ₙ₊ₖ₋₁Cₙ（= ₖHₙ）。
- x₁ + x₂ + ⋯ + xₖ = n を満たす正の整数の組の個数は ₙ₋₁Cₖ₋₁。
- 同じものを含む順列：各 a を k a 個ずつ（合計 n 個）1 列に並べる仕方は n! / ∏ (k a)! 通り。
  2 種類なら ₙCᵣ 通り。
- n + 1 回の試行の結果のうち条件を満たすものの個数は，最後（または最初）の 1 回の結果ごとに，
  残りの n 回の結果で条件を満たすものの個数を足したもの（確率の漸化式を立てるときに使う）。
- 重複組合せを整数の組 `ℤ × ℤ`・`ℤ × ℤ × ℤ` の点集合で数えた形：x + y + z = n の正の整数解は
  ₙ₋₁C₂ 個，0以上の整数解は ₙ₊₂C₂ 個（2変数なら n - 1 個，n + 1 個）。
- 独立な試行の積の法則：標本空間 Ω₁ × Ω₂ で，Ω₁ だけで決まる事象と Ω₂ だけで決まる事象がともに
  起こる確率はそれぞれの確率の積。また，試行の列の i 回目の結果は，i 回目の結果によらない事象と
  独立（その事象が起こり i 回目が x である列の個数の |α| 倍は，その事象が起こる列の個数）。

重複組合せについて，Mathlib には有限台関数の形 `Finset.card_finsuppAntidiag_nat_eq_choose`
だけがある。同じものを含む順列について，Mathlib には多項係数 `Nat.multinomial` と多項定理
`MvPolynomial.coeff_sum_X_pow_of_fintype` はあるが，並べ方の個数としての形はない。
試行の列の数え上げについて，Mathlib には列と (最後の結果, 最初の n 回の結果) の対応
`Fin.snocEquiv`・`Fin.consEquiv` と，条件が最初の n 回（残りの n 回）だけによる場合の
`Finset.card_snocEquiv_filter_piFinset` などはあるが，一般の条件での和の形はない。
独立な試行について，Mathlib には直積の個数 `Finset.card_product`・`Finset.filter_product` はあるが，
確率（個数の比）の形と，列の1回の結果についての形はない。
-/

@[expose] public section

namespace NyushiMath

open Finset

/-- 重複組合せ：x₁ + ⋯ + xₖ = n を満たす0以上の整数の組 (x₁, …, xₖ) の個数は ₙ₊ₖ₋₁Cₙ。 -/
theorem ncard_sum_eq (k n : ℕ) :
    {x : Fin k → ℕ | ∑ i, x i = n}.ncard = (n + k - 1).choose n := by
  have h : {x : Fin k → ℕ | ∑ i, x i = n} =
      Finsupp.equivFunOnFinite '' ↑((univ : Finset (Fin k)).finsuppAntidiag n) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_finsuppAntidiag, subset_univ,
      and_true]
    constructor
    · intro hx
      exact ⟨Finsupp.equivFunOnFinite.symm x, by simpa using hx, by simp⟩
    · rintro ⟨f, hf, rfl⟩
      simpa using hf
  rw [h, Set.ncard_image_of_injective _ Finsupp.equivFunOnFinite.injective, Set.ncard_coe_finset,
    card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin, add_comm]

/-- 重複組合せ（正の整数解）：k ≥ 1，n ≥ 1 のとき，x₁ + ⋯ + xₖ = n を満たす正の整数の組
(x₁, …, xₖ) の個数は ₙ₋₁Cₖ₋₁。 -/
theorem ncard_sum_eq_of_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    {x : Fin k → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n}.ncard = (n - 1).choose (k - 1) := by
  rcases lt_or_ge n k with hnk | hkn
  · -- n < k なら各 xᵢ ≥ 1 から和は k 以上で，解はない。
    have he : {x : Fin k → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hs
      have : ∑ _i : Fin k, 1 ≤ ∑ i, x i := sum_le_sum fun i _ ↦ hx i
      simp at this
      omega
    rw [he, Set.ncard_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · -- yᵢ = xᵢ - 1 とおくと y₁ + ⋯ + yₖ = n - k を満たす0以上の整数の組に対応する。
    have h : {x : Fin k → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n} =
        (fun y i ↦ y i + 1) '' {y : Fin k → ℕ | ∑ i, y i = n - k} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hx, hs⟩
        refine ⟨fun i ↦ x i - 1, ?_, funext fun i ↦ Nat.sub_add_cancel (hx i)⟩
        have : ∑ i, (x i - 1 + 1) = ∑ i, x i := sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hx i)
        rw [sum_add_distrib] at this
        simp at this
        change ∑ i, (x i - 1) = n - k
        omega
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun i ↦ Nat.le_add_left 1 (y i), ?_⟩
        rw [sum_add_distrib, hy]
        simp
        omega
    have hinj : Function.Injective (fun (y : Fin k → ℕ) i ↦ y i + 1) := fun y z h ↦
      funext fun i ↦ by simpa using congrFun h i
    rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq,
      show n - k + k - 1 = n - 1 by omega,
      Nat.choose_symm_of_eq_add (show n - 1 = (n - k) + (k - 1) by omega)]

/-- 同じものを含む順列：k a 個ずつの a（a ∈ α，k a の和が n）を 1 列に並べる仕方，すなわち
各 a の現れる回数が k a である s : Fin n → α は n! / ∏ (k a)! 通り（多項係数）。
（X a の和の n 乗を展開した各項 ∏ X (s i) の，単項式 ∏ X a ^ k a の係数を比べる。） -/
theorem card_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (k : α → ℕ)
    (hk : ∑ a, k a = n) :
    #{s : Fin n → α | ∀ a, #{i | s i = a} = k a} = Nat.multinomial univ k := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) (Finsupp.equivFunOnFinite.symm k) n
  have hd : ((Finsupp.equivFunOnFinite.symm k).sum fun _ m ↦ m) = n := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact hk
  rw [ite_eq_left hd, Finsupp.multinomial_eq_of_support_subset (subset_univ _),
    Finsupp.coe_equivFunOnFinite_symm] at h
  have hexp : (∑ a, MvPolynomial.X a : MvPolynomial α ℕ) ^ n =
      ∑ s : Fin n → α, MvPolynomial.monomial (∑ i, Finsupp.single (s i) 1) 1 := by
    rw [← Fin.prod_const, Fintype.prod_sum]
    congr 1
    ext1 s
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [hexp, MvPolynomial.coeff_sum] at h
  simp only [MvPolynomial.coeff_monomial, sum_boole, Nat.cast_id] at h
  rw [← h]
  congr 1
  ext s
  simp [Finsupp.ext_iff, Finsupp.single_apply, eq_comm]

/-- 同じものを含む順列（2 種類）：0 を r 個，1 を m 個（r + m = n）1 列に並べる仕方は ₙCᵣ 通り。
`card_eq_multinomial` で α = `Fin 2` の場合。 -/
theorem card_eq_choose (n r m : ℕ) (h : r + m = n) :
    #{s : Fin n → Fin 2 | #{i | s i = 0} = r ∧ #{i | s i = 1} = m} = n.choose r := by
  have hk : ∑ a, ![r, m] a = n := by simp [h]
  have hc := card_eq_multinomial n ![r, m] hk
  rw [show (univ : Finset (Fin 2)) = {0, 1} from rfl,
    Nat.binomial_eq_choose (f := ![r, m]) (by decide)] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h] at hc
  rw [← hc]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- 最後の 1 回の結果で場合分けして数える：n + 1 回の試行の結果 ω : Fin (n + 1) → α のうち
Q を満たすものの個数は，最後の 1 回の結果 d ごとの，最初の n 回の結果 τ で τ のあとに d を続けた列が
Q を満たすものの個数の和。 -/
theorem card_filter_snoc {α : Type*} [Fintype α] {n : ℕ} (Q : (Fin (n + 1) → α) → Prop)
    [DecidablePred Q] :
    #{ω : Fin (n + 1) → α | Q ω} = ∑ d : α, #{τ : Fin n → α | Q (Fin.snoc τ d)} := by
  simp only [card_filter]
  rw [← (Fin.snocEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- 最初の 1 回の結果で場合分けして数える：n + 1 回の試行の結果 ω : Fin (n + 1) → α のうち
Q を満たすものの個数は，最初の 1 回の結果 d ごとの，残りの n 回の結果 τ で d のあとに τ を続けた列が
Q を満たすものの個数の和。 -/
theorem card_filter_cons {α : Type*} [Fintype α] {n : ℕ} (Q : (Fin (n + 1) → α) → Prop)
    [DecidablePred Q] :
    #{ω : Fin (n + 1) → α | Q ω} = ∑ d : α, #{τ : Fin n → α | Q (Fin.cons d τ)} := by
  simp only [card_filter]
  rw [← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- 重複組合せ（3変数の正の整数解）：n ≥ 1 のとき，x + y + z = n を満たす正の整数の組 (x, y, z) の
個数は ₙ₋₁C₂。`ncard_sum_eq_of_pos` で k = 3 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_pos_triple_sum_eq {n : ℕ} (hn : 1 ≤ n) :
    {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n}.ncard =
      (n - 1).choose 2 := by
  have h : {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n} =
      (fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ))) ''
        {v | (∀ i, 1 ≤ v i) ∧ ∑ i, v i = n} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.forall_fin_succ,
      Fin.sum_univ_three]
    constructor
    · rintro ⟨hx, hy, hz, h⟩
      lift x to ℕ using hx.le
      lift y to ℕ using hy.le
      lift z to ℕ using hz.le
      refine ⟨![x, y, z], ?_⟩
      simp
      omega
    · rintro ⟨v, ⟨hv, h⟩, rfl, rfl, rfl⟩
      simp at hv
      omega
  have hinj : Function.Injective fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq_of_pos (by norm_num) hn]

/-- 重複組合せ（2変数の正の整数解）：n ≥ 1 のとき，x + y = n を満たす正の整数の組 (x, y) の個数は
n - 1。`ncard_sum_eq_of_pos` で k = 2 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_pos_pair_sum_eq {n : ℕ} (hn : 1 ≤ n) :
    {(x, y) : ℤ × ℤ | 0 < x ∧ 0 < y ∧ x + y = n}.ncard = n - 1 := by
  have h : {(x, y) : ℤ × ℤ | 0 < x ∧ 0 < y ∧ x + y = n} =
      (fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ))) ''
        {v | (∀ i, 1 ≤ v i) ∧ ∑ i, v i = n} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.forall_fin_succ,
      Fin.sum_univ_two]
    constructor
    · rintro ⟨hx, hy, h⟩
      lift x to ℕ using hx.le
      lift y to ℕ using hy.le
      refine ⟨![x, y], ?_⟩
      simp
      omega
    · rintro ⟨v, ⟨hv, h⟩, rfl, rfl⟩
      simp at hv
      omega
  have hinj : Function.Injective fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq_of_pos (by norm_num) hn,
    Nat.choose_one_right]

/-- 重複組合せ（3変数の0以上の整数解）：x + y + z = n を満たす0以上の整数の組 (x, y, z) の個数は
ₙ₊₂C₂。`ncard_sum_eq` で k = 3 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_nonneg_triple_sum_eq (n : ℕ) :
    {(x, y, z) : ℤ × ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = n}.ncard =
      (n + 2).choose 2 := by
  have h : {(x, y, z) : ℤ × ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = n} =
      (fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ))) '' {v | ∑ i, v i = n} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.sum_univ_three]
    constructor
    · rintro ⟨hx, hy, hz, h⟩
      lift x to ℕ using hx
      lift y to ℕ using hy
      lift z to ℕ using hz
      refine ⟨![x, y, z], ?_⟩
      simp
      omega
    · rintro ⟨v, h, rfl, rfl, rfl⟩
      omega
  have hinj : Function.Injective fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq,
    show n + 3 - 1 = n + 2 by omega, Nat.choose_symm_of_eq_add rfl]

/-- 重複組合せ（2変数の0以上の整数解）：x + y = n を満たす0以上の整数の組 (x, y) の個数は n + 1。
`ncard_sum_eq` で k = 2 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_nonneg_pair_sum_eq (n : ℕ) :
    {(x, y) : ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ x + y = n}.ncard = n + 1 := by
  have h : {(x, y) : ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ x + y = n} =
      (fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ))) '' {v | ∑ i, v i = n} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.sum_univ_two]
    constructor
    · rintro ⟨hx, hy, h⟩
      lift x to ℕ using hx
      lift y to ℕ using hy
      refine ⟨![x, y], ?_⟩
      simp
      omega
    · rintro ⟨v, h, rfl, rfl⟩
      omega
  have hinj : Function.Injective fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq,
    show n + 2 - 1 = n + 1 by omega, Nat.choose_symm_of_eq_add rfl, Nat.choose_one_right]

/-- 独立な試行の積の法則：標本空間が Ω₁ × Ω₂（どの結果も同様に確からしい）のとき，Ω₁ の結果だけで
決まる事象 E₁ と Ω₂ の結果だけで決まる事象 E₂ がともに起こる確率は，それぞれの確率の積。
確率は（事象が起こる結果の個数）/（全体の個数）で表す。 -/
theorem prob_prod_eq_mul {K Ω₁ Ω₂ : Type*} [Field K] [CharZero K] [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂] (E₁ : Ω₁ → Prop) (E₂ : Ω₂ → Prop) [DecidablePred E₁]
    [DecidablePred E₂] :
    (#{ω : Ω₁ × Ω₂ | E₁ ω.1 ∧ E₂ ω.2} : K) / Fintype.card (Ω₁ × Ω₂) =
      (#{ω | E₁ ω} / Fintype.card Ω₁) * (#{ω | E₂ ω} / Fintype.card Ω₂) := by
  have h₁ : (Fintype.card Ω₁ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h₂ : (Fintype.card Ω₂ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : #{ω : Ω₁ × Ω₂ | E₁ ω.1 ∧ E₂ ω.2} = #{ω | E₁ ω} * #{ω | E₂ ω} := by
    rw [← card_product, ← filter_product, univ_product_univ]
  rw [hc, Fintype.card_prod]
  push_cast
  field_simp

/-- 独立な試行：標本空間が Ω₁ × Ω₂ のとき，Ω₁ の結果だけで決まる事象 E₁ の確率は，Ω₁ だけを
標本空間としたときの確率に等しい。`prob_prod_eq_mul` で E₂ が常に起こる場合。 -/
theorem prob_prod_fst {K Ω₁ Ω₂ : Type*} [Field K] [CharZero K] [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂] (E₁ : Ω₁ → Prop) [DecidablePred E₁] :
    (#{ω : Ω₁ × Ω₂ | E₁ ω.1} : K) / Fintype.card (Ω₁ × Ω₂) = #{ω | E₁ ω} / Fintype.card Ω₁ := by
  have h₂ : (Fintype.card Ω₂ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := prob_prod_eq_mul (K := K) E₁ (fun _ : Ω₂ ↦ True)
  simp only [and_true, filter_true, card_univ] at h
  rw [h, div_self h₂, mul_one]

/-- 独立な試行：標本空間が Ω₁ × Ω₂ のとき，Ω₂ の結果だけで決まる事象 E₂ の確率は，Ω₂ だけを
標本空間としたときの確率に等しい。`prob_prod_eq_mul` で E₁ が常に起こる場合。 -/
theorem prob_prod_snd {K Ω₁ Ω₂ : Type*} [Field K] [CharZero K] [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂] (E₂ : Ω₂ → Prop) [DecidablePred E₂] :
    (#{ω : Ω₁ × Ω₂ | E₂ ω.2} : K) / Fintype.card (Ω₁ × Ω₂) = #{ω | E₂ ω} / Fintype.card Ω₂ := by
  have h₁ : (Fintype.card Ω₁ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := prob_prod_eq_mul (K := K) (fun _ : Ω₁ ↦ True) E₂
  simp only [true_and, filter_true, card_univ] at h
  rw [h, div_self h₁, one_mul]

/-- 試行の列の1回の結果の独立性：結果の列 ω : ι → α（どの列も同様に確からしい）のうち，i 回目の結果を
変えても成り立つかどうかが変わらない事象 R について，R が起こり i 回目の結果が x である列の個数の
|α| 倍は，R が起こる列の個数（i 回目の結果は R と独立で，どの結果も確率 1/|α|）。
（i 回目の結果を x と y で入れ替えると，R が起こり i 回目が x である列と y である列が1対1に
対応する。） -/
theorem card_filter_and_apply_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (R : (ι → α) → Prop) [DecidablePred R] (i : ι)
    (hR : ∀ ω y, R (Function.update ω i y) ↔ R ω) (x : α) :
    #{ω | R ω ∧ ω i = x} * Fintype.card α = #{ω | R ω} := by
  have h : ∀ y, #{ω ∈ ({ω | R ω} : Finset _) | ω i = y} = #{ω | R ω ∧ ω i = x} := by
    intro y
    rw [filter_filter]
    apply card_nbij' (fun ω ↦ Function.update ω i x) (fun ω ↦ Function.update ω i y)
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨(hR ω x).2 hω.1, by simp⟩
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨(hR ω y).2 hω.1, by simp⟩
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp [← hω.2]
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp [← hω.2]
  rw [card_eq_sum_card_fiberwise (s := ({ω | R ω} : Finset _)) (f := fun ω ↦ ω i) (t := univ)
    (by simp)]
  simp [h, mul_comm]

end NyushiMath
