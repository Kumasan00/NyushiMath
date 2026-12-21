module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 包除原理

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 3つの有限集合の包除原理：n(A ∪ B ∪ C) = n(A) + n(B) + n(C) - n(A ∩ B) - n(B ∩ C) - n(C ∩ A)
  + n(A ∩ B ∩ C)。
- ちょうど m 種類の値がすべて現れる長さ n の列の個数は Σ_{k=0}^{m} (-1)ᵏ ₘCₖ (m - k)ⁿ。
  m = 2 なら 2ⁿ - 2，m = 3 なら 3ⁿ - 3·2ⁿ + 3（n ≥ 1）。

Mathlib には2つの集合の場合 `Set.ncard_union_add_ncard_inter` と，`Finset` の族についての
一般形 `Finset.inclusion_exclusion_card_biUnion`・`Finset.inclusion_exclusion_card_inf_compl`
（添字の部分集合にわたる符号つき和）がある。列の個数について，Mathlib の第2種スターリング数
`Nat.stirlingSecond` は漸化式による定義だけで，全射（すべての値が現れる列）の個数との関係はない。
ℕ の引き算の切り捨てを避けるため，個数は ℤ に移して書く。
-/

@[expose] public section

namespace NyushiMath

open Finset

/-- 包除原理（3つの集合）：有限集合 A, B, C について
n(A ∪ B ∪ C) = n(A) + n(B) + n(C) - n(A ∩ B) - n(B ∩ C) - n(C ∩ A) + n(A ∩ B ∩ C)。 -/
theorem ncard_union_three {α : Type*} {A B C : Set α} (hA : A.Finite) (hB : B.Finite)
    (hC : C.Finite) :
    ((A ∪ B ∪ C).ncard : ℤ) = A.ncard + B.ncard + C.ncard - (A ∩ B).ncard - (B ∩ C).ncard -
      (C ∩ A).ncard + (A ∩ B ∩ C).ncard := by
  -- 2つの集合の包除原理を A と B，A ∪ B と C，A ∩ C と B ∩ C に使う。
  have h₁ := Set.ncard_union_add_ncard_inter A B hA hB
  have h₂ := Set.ncard_union_add_ncard_inter (A ∪ B) C (hA.union hB) hC
  have h₃ := Set.ncard_union_add_ncard_inter (A ∩ C) (B ∩ C) (hA.inter_of_left C)
    (hB.inter_of_left C)
  rw [← Set.union_inter_distrib_right] at h₃
  have e₁ : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext; simp only [Set.mem_inter_iff]; tauto
  have e₂ : A ∩ C = C ∩ A := Set.inter_comm A C
  rw [e₁, e₂] at h₃
  rw [Set.inter_comm B C] at h₃ ⊢
  omega

/-- ちょうど m 種類の値がすべて現れる列の個数（包除原理）：m 個の要素からなる有限集合 T について，
値の集合がちょうど T である（T の値がすべて現れ，ほかの値は現れない）長さ n の列の個数は
Σ_{k=0}^{m} (-1)ᵏ ₘCₖ (m - k)ⁿ（T のうち k 個の値を現さない列を引いて足す）。 -/
theorem ncard_range_eq {α : Type*} (n : ℕ) (T : Finset α) :
    ({a : Fin n → α | Set.range a = ↑T}.ncard : ℤ) =
      ∑ k ∈ range (#T + 1), (-1) ^ k * ((#T).choose k : ℤ) * ((#T : ℤ) - k) ^ n := by
  classical
  -- 値の集合が T の列は，T への全射 b : Fin n → T と1対1に対応する。
  have hinj : Function.Injective fun (b : Fin n → T) i ↦ (b i : α) :=
    fun b b' h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  have h₁ : {a : Fin n → α | Set.range a = ↑T} =
      (fun (b : Fin n → T) i ↦ (b i : α)) '' {b | Function.Surjective b} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      have hm : ∀ i, a i ∈ T := fun i ↦ by rw [← Finset.mem_coe, ← h]; exact ⟨i, rfl⟩
      refine ⟨fun i ↦ ⟨a i, hm i⟩, fun x ↦ ?_, rfl⟩
      obtain ⟨i, hi⟩ : (x : α) ∈ Set.range a := h ▸ x.property
      exact ⟨i, Subtype.ext hi⟩
    · rintro ⟨b, hb, rfl⟩
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (b i).property
      · intro hx
        obtain ⟨i, hi⟩ := hb ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
  -- 全射は，T のどの x についても「x を値にとらない」の否定を満たす列。包除原理を使う。
  have h₂ : {b : Fin n → T | Function.Surjective b} =
      ↑(univ.inf fun x : T ↦ ({b | ∀ i, b i ≠ x} : Finset (Fin n → T))ᶜ) := by
    ext b
    simp [Function.Surjective, Finset.mem_inf]
  -- x ∈ t のどれも値にとらない列は (|T| - |t|)ⁿ 個。
  have h₃ : ∀ t : Finset T, #(t.inf fun x ↦ ({b | ∀ i, b i ≠ x} : Finset (Fin n → T))) =
      (#T - #t) ^ n := by
    intro t
    have e : (t.inf fun x ↦ ({b | ∀ i, b i ≠ x} : Finset (Fin n → T))) =
        ({b | ∀ i, b i ∉ t} : Finset (Fin n → T)) := by
      ext b
      simp only [Finset.mem_inf, mem_filter, mem_univ, true_and]
      exact ⟨fun h i hi ↦ h _ hi i rfl, fun h x hx i hi ↦ h i (hi ▸ hx)⟩
    rw [e, card_forall fun _ x ↦ x ∉ t, prod_const, card_univ, Fintype.card_fin,
      filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ t), card_univ,
      Fintype.card_coe]
  rw [h₁, Set.ncard_image_of_injective _ hinj, h₂, Set.ncard_coe_finset,
    inclusion_exclusion_card_inf_compl]
  simp only [h₃, Nat.cast_pow]
  rw [sum_powerset_apply_card (f := fun k ↦ (-1 : ℤ) ^ k * ((#T - k : ℕ) : ℤ) ^ n), card_univ,
    Fintype.card_coe]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [Nat.cast_sub (by simpa [Nat.lt_succ_iff] using hk), nsmul_eq_mul]
  ring

/-- ちょうど2種類の値がすべて現れる列の個数：n ≥ 1 のとき，2 個の要素からなる集合 T について，値の
集合がちょうど T である長さ n の列は 2ⁿ - 2 通り（T の値だけからなる 2ⁿ 通りから，すべての項が
等しい 2 通りを除く）。`ncard_range_eq` で m = 2 の場合。 -/
theorem ncard_range_eq_of_card_eq_two {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {T : Finset α} (hT : #T = 2) :
    ({a : Fin n → α | Set.range a = ↑T}.ncard : ℤ) = 2 ^ n - 2 := by
  rw [ncard_range_eq, hT]
  simp [sum_range_succ, zero_pow (by omega : n ≠ 0)]
  ring

/-- ちょうど3種類の値がすべて現れる列の個数：n ≥ 1 のとき，3 個の要素からなる集合 T について，値の
集合がちょうど T である長さ n の列は 3ⁿ - 3·2ⁿ + 3 通り。`ncard_range_eq` で m = 3 の場合。 -/
theorem ncard_range_eq_of_card_eq_three {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {T : Finset α} (hT : #T = 3) :
    ({a : Fin n → α | Set.range a = ↑T}.ncard : ℤ) = 3 ^ n - 3 * 2 ^ n + 3 := by
  rw [ncard_range_eq, hT]
  simp [sum_range_succ, zero_pow (by omega : n ≠ 0)]
  ring

end NyushiMath
