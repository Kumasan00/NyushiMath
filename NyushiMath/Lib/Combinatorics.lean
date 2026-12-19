module

public import Mathlib

/-!
# 重複組合せ・同じものを含む順列・試行の列の数え上げ

受験数学で公式として使われる，または答案で暗黙に使われるが Mathlib に（その形では）ないもの。

- x₁ + x₂ + ⋯ + xₖ = n を満たす0以上の整数の組 (x₁, …, xₖ) の個数は ₙ₊ₖ₋₁Cₙ（= ₖHₙ）。
- x₁ + x₂ + ⋯ + xₖ = n を満たす正の整数の組の個数は ₙ₋₁Cₖ₋₁。
- 同じものを含む順列：各 a を k a 個ずつ（合計 n 個）1 列に並べる仕方は n! / ∏ (k a)! 通り。
  2 種類なら ₙCᵣ 通り。
- n + 1 回の試行の結果のうち条件を満たすものの個数は，最後（または最初）の 1 回の結果ごとに，
  残りの n 回の結果で条件を満たすものの個数を足したもの（確率の漸化式を立てるときに使う）。

重複組合せについて，Mathlib には有限台関数の形 `Finset.card_finsuppAntidiag_nat_eq_choose`
だけがある。同じものを含む順列について，Mathlib には多項係数 `Nat.multinomial` と多項定理
`MvPolynomial.coeff_sum_X_pow_of_fintype` はあるが，並べ方の個数としての形はない。
試行の列の数え上げについて，Mathlib には列と (最後の結果, 最初の n 回の結果) の対応
`Fin.snocEquiv`・`Fin.consEquiv` と，条件が最初の n 回（残りの n 回）だけによる場合の
`Finset.card_snocEquiv_filter_piFinset` などはあるが，一般の条件での和の形はない。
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

end NyushiMath
