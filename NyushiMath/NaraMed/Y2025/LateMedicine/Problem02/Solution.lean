module

public import Mathlib

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem02/README.md)

二進数表示の指数 a₁ > a₂ > … > aᵣ を `a : Fin r → ℕ` で表す（aⱼ₊₁ が `a j`）。
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem02

open Polynomial Finset

/-- 関係式 F(x) ≡ G(x) (mod 2)：F(x) - G(x) = 2H(x) を満たす整数係数の整式 H(x) が存在する。 -/
def ModTwo (F G : ℤ[X]) : Prop := ∃ H : ℤ[X], F - G = 2 * H

/-- n の二進数表示：n = 2^a₁ + 2^a₂ + ⋯ + 2^aᵣ，0 ≤ aᵣ < ⋯ < a₂ < a₁。 -/
def IsBinary (n : ℕ) {r : ℕ} (a : Fin r → ℕ) : Prop := StrictAnti a ∧ n = ∑ j, 2 ^ a j

/-- 1 より大きい正整数 n は二進数表示できる。 -/
theorem exists_isBinary {n : ℕ} (_hn : 1 < n) : ∃ (r : ℕ) (a : Fin r → ℕ), IsBinary n a := by
  refine ⟨n.bitIndices.reverse.length, n.bitIndices.reverse.get, ?_, ?_⟩
  · exact Nat.bitIndices_sorted.reverse.strictAnti_get
  · have h : (n.bitIndices.reverse.map fun i ↦ 2 ^ i).sum = n := by
      rw [List.map_reverse, List.sum_reverse, Nat.sum_map_two_pow_bitIndices]
    conv_lhs => rw [← h]
    rw [← Fin.sum_univ_fun_getElem]
    rfl

/-- (1) 任意の正整数 m について (1 + x)^(2^m) ≡ 1 + x^(2^m) (mod 2)。 -/
theorem part1 {m : ℕ} (hm : 0 < m) : ModTwo ((1 + X) ^ 2 ^ m) (1 + X ^ 2 ^ m) := by
  sorry

/-- (2) n > 1 の二進数表示が n = 2^a₁ + ⋯ + 2^aᵣ のとき，
(1 + x)ⁿ ≡ (1 + x^(2^a₁))(1 + x^(2^a₂))⋯(1 + x^(2^aᵣ)) (mod 2)。 -/
theorem part2 {n r : ℕ} {a : Fin r → ℕ} (hn : 1 < n) (ha : IsBinary n a) :
    ModTwo ((1 + X) ^ n) (∏ j, (1 + X ^ 2 ^ a j)) := by
  sorry

/-- (3) n > 1 の二進数表示が n = 2^a₁ + ⋯ + 2^aᵣ のとき，
ₙCᵢ（i = 0, 1, …, n）のうち奇数であるものの個数は 2ʳ。 -/
theorem part3 {n r : ℕ} {a : Fin r → ℕ} (hn : 1 < n) (ha : IsBinary n a) :
    #{i ∈ range (n + 1) | Odd (n.choose i)} = 2 ^ r := by
  sorry

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem02
