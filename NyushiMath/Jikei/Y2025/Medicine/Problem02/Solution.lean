module

public import Mathlib

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem02/README.md)

(2) の被積分関数は 0 < x < 1，x > 1 で定義されるので，不定積分はこの2つの区間のそれぞれで考える
（積分定数は区間ごとにとる）。
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem02

open Set Real

/-- (1) 3 以上の自然数 n について 1/(2 log(n + 1)) ≦ ∫_0^1 x/log(x + n) dx ≦ 1/(2 log n)。 -/
theorem part1 (n : ℕ) (hn : 3 ≤ n) :
    1 / (2 * log (n + 1)) ≤ ∫ x in (0 : ℝ)..1, x / log (x + n) ∧
      ∫ x in (0 : ℝ)..1, x / log (x + n) ≤ 1 / (2 * log n) := by
  sorry

/-- (2) の不定積分を考える区間：0 < x < 1，x > 1。 -/
def domains : Set (Set ℝ) := {Ioo 0 1, Ioi 1}

/-- (2) ∫ 1/(x(log x)²) dx = -1/log x + C（C は積分定数）：定義域の各区間 s で
F' = 1/(x(log x)²) となる F は -1/log x + C の形の関数に限る。 -/
theorem part2 (s : Set ℝ) (hs : s ∈ domains) (F : ℝ → ℝ) :
    (∀ x ∈ s, HasDerivAt F (1 / (x * log x ^ 2)) x) ↔
      ∃ C, ∀ x ∈ s, F x = -(1 / log x) + C := by
  sorry

/-- (3) m ≧ n をみたす 3 以上の自然数 m，n について
1/log n - 1/log(m + 1) ≦ ∑_{k=n}^m 2/(k log k) ∫_0^1 x/log(x + k) dx ≦ 1/log(n - 1) - 1/log m。 -/
theorem part3 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (hnm : n ≤ m) :
    1 / log n - 1 / log (m + 1) ≤
        ∑ k ∈ Finset.Icc n m, 2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ∧
      ∑ k ∈ Finset.Icc n m, 2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ≤
        1 / log ((n : ℝ) - 1) - 1 / log m := by
  sorry

end NyushiMath.Jikei.Y2025.Medicine.Problem02
