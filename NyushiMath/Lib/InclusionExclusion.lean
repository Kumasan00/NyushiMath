module

public import Mathlib

/-!
# 包除原理

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 3つの有限集合の包除原理：n(A ∪ B ∪ C) = n(A) + n(B) + n(C) - n(A ∩ B) - n(B ∩ C) - n(C ∩ A)
  + n(A ∩ B ∩ C)。

Mathlib には2つの集合の場合 `Set.ncard_union_add_ncard_inter` と，`Finset` の族についての
一般形 `Finset.inclusion_exclusion_card_biUnion`（添字の部分集合にわたる符号つき和）がある。
ℕ の引き算の切り捨てを避けるため，個数は ℤ に移して書く。
-/

@[expose] public section

namespace NyushiMath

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

end NyushiMath
