module

public import Mathlib

/-!
# 重複組合せ

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- x₁ + x₂ + ⋯ + xₖ = n を満たす0以上の整数の組 (x₁, …, xₖ) の個数は ₙ₊ₖ₋₁Cₙ（= ₖHₙ）。
- x₁ + x₂ + ⋯ + xₖ = n を満たす正の整数の組の個数は ₙ₋₁Cₖ₋₁。

Mathlib には有限台関数の形 `Finset.card_finsuppAntidiag_nat_eq_choose` だけがある。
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

end NyushiMath
