module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Humanities/Problem03/README.md)

f(x)，g(x) は `ℝ[X]` の元とし，「a_n ≠ 0 の n 次の式」を `f.natDegree = n` で表す
（n ≥ 1 なので，これは f の x^n の係数が 0 でなく，それより高い次の係数が 0 であることと同値）。
x の関数としては `f.eval` で表し，f'(x) はその導関数 `deriv f.eval x` とする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Humanities.Problem03

open Polynomial

/-- 条件：f(x) は a_n ≠ 0 の n 次の式，g(x) は b_m ≠ 0 の m 次の式で，すべての実数 x に対して
x f'(x) = 3{f(x) + g(x)} - 3，x^(n-m+1) g'(x) = 2{f(x) - g(x)} + 20x + 2 をみたす。 -/
def Cond (m n : ℕ) (f g : ℝ[X]) : Prop :=
  f.natDegree = n ∧ g.natDegree = m ∧
    ∀ x : ℝ, x * deriv f.eval x = 3 * (f.eval x + g.eval x) - 3 ∧
      x ^ (n - m + 1) * deriv g.eval x = 2 * (f.eval x - g.eval x) + 20 * x + 2

/-- (1) n > m ≥ 1 で条件をみたす f(x)，g(x) が存在するのは n = 3 のときに限る。 -/
theorem part1 (n : ℕ) : (∃ (m : ℕ) (f g : ℝ[X]), 0 < m ∧ m < n ∧ Cond m n f g) ↔ n = 3 := by
  sorry

/-- (2) 条件をみたす f(x)，g(x) は，n = 3 で，m = 1 のとき f(x) = 2x³ - 6x，g(x) = 4x + 1，
m = 2 のとき f(x) = -x³/2 + 3x²/2 - 6x，g(x) = -x²/2 + 4x + 1 に限る。 -/
theorem part2 (m n : ℕ) (hm : 0 < m) (hmn : m < n) (f g : ℝ[X]) :
    Cond m n f g ↔
      n = 3 ∧
        ((m = 1 ∧ f = C 2 * X ^ 3 - C 6 * X ∧ g = C 4 * X + C 1) ∨
          (m = 2 ∧ f = C (-1 / 2) * X ^ 3 + C (3 / 2) * X ^ 2 - C 6 * X ∧
            g = C (-1 / 2) * X ^ 2 + C 4 * X + C 1)) := by
  sorry

end NyushiMath.YNU.Y2026.Humanities.Problem03
