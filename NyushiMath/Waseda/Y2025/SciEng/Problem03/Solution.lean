module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem03/README.md)

最初に左から i 番目にあるカードを `i : Fin n` で表し，並べ替えを，カード i の移動先の位置を `σ i` とする
置換 `σ : Equiv.Perm (Fin n)` で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem03

/-- aₙ：どのカードも現在とは異なる位置に移動するような並べ替えの総数。 -/
def a (n : ℕ) : ℕ := Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i, σ i ≠ i}

/-- pₙ：並べ方の総数 n! に占める aₙ の割合。 -/
noncomputable def p (n : ℕ) : ℝ := a n / n.factorial

/-- (1) a₄ = 9。 -/
theorem part1 : a 4 = 9 := by
  sorry

/-- (2) n ≧ 3 のとき，aₙ = (n - 1)(aₙ₋₁ + aₙ₋₂)。 -/
theorem part2 {n : ℕ} (hn : 3 ≤ n) :
    (a n : ℤ) = (n - 1) * (a (n - 1) + a (n - 2)) := by
  sorry

/-- (3) n ≧ 2 のとき，pₙ - pₙ₋₁ = (-1)ⁿ/n!。 -/
theorem part3 {n : ℕ} (hn : 2 ≤ n) :
    p n - p (n - 1) = (-1) ^ n / n.factorial := by
  sorry

end NyushiMath.Waseda.Y2025.SciEng.Problem03
