module

public import Mathlib

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem03

open Real Set

/-- 数列 {a_n}（n = 1, 2, 3, …）の条件：a_1 = 1，a_{n+1} = a_n + gcd(p, a_n)。 -/
def Seq (p : ℕ) (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n ≥ 1, a (n + 1) = a n + Nat.gcd p (a n)

/-- 問いの対象：n = 1, 2, 3, … のうち，cos((a_{n+p}/a_n)π) を最大にする n 全体。 -/
def maximizers (p : ℕ) (a : ℕ → ℕ) : Set ℕ :=
  {n ∈ Ici 1 | IsMaxOn (fun n ↦ cos ((a (n + p) : ℝ) / a n * π)) (Ici 1) n}

/-- cos((a_{n+p}/a_n)π) を最大にする n は n = 1，p，2p - 1。 -/
theorem main (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (a : ℕ → ℕ) (ha : Seq p a) :
    maximizers p a = {1, p, 2 * p - 1} := by
  sorry

end NyushiMath.Jikei.Y2026.Medicine.Problem03
