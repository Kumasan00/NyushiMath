module

public import Mathlib

/-!
# 筑波大学 2025年度入試 文理共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem01

open Real

/-- 数列 {aₙ} の条件：初項 a，公比 r の等比数列（a₁ = a，a_{n+1} = r aₙ (n = 1, 2, 3, …)）。 -/
def IsGeom (a r : ℝ) (s : ℕ → ℝ) : Prop :=
  s 1 = a ∧ ∀ n : ℕ, 1 ≤ n → s (n + 1) = r * s n

/-- 条件を満たす数列が存在する：aₙ = a rⁿ⁻¹ は条件を満たす。 -/
theorem exists_isGeom (a r : ℝ) : ∃ s, IsGeom a r s := by
  sorry

/-- 条件 (A)：初項 a，公比 r の等比数列 {aₙ} は，すべての正の整数 n について
tan a_{n+1} = tan 3aₙ を満たす。ただし，いずれの正の整数 n に対しても，aₙ および 3aₙ は
π/2 + kπ（k は整数）の形でない。 -/
def CondA (a r : ℝ) : Prop :=
  ∀ s : ℕ → ℝ, IsGeom a r s →
    (∀ n : ℕ, 1 ≤ n → tan (s (n + 1)) = tan (3 * s n)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, s n ≠ π / 2 + k * π ∧ 3 * s n ≠ π / 2 + k * π

/-- (1) 組 (a, r) が条件 (A) を満たすとき，tan ar = tan 3a かつ tan ar² = tan 3ar。 -/
theorem part1 (a r : ℝ) (h : CondA a r) :
    tan (a * r) = tan (3 * a) ∧ tan (a * r ^ 2) = tan (3 * a * r) := by
  sorry

/-- (2) の仮定を満たす組が存在する：(a, r) = (1, 3)（a/π = 1/π は無理数）。 -/
theorem exists_condA_irrational : ∃ a r : ℝ, CondA a r ∧ Irrational (a / π) := by
  sorry

/-- (2) 組 (a, r) が条件 (A) を満たし，a/π が無理数ならば，r = 3。 -/
theorem part2 (a r : ℝ) (h : CondA a r) (ha : Irrational (a / π)) : r = 3 := by
  sorry

/-- (3) 組 (2π/5, r) が条件 (A) を満たすならば，r は整数。 -/
theorem part3 (r : ℝ) (h : CondA (2 / 5 * π) r) : ∃ m : ℤ, r = m := by
  sorry

/-- (4) 1 ≤ r ≤ 10 で組 (2π/5, r) が条件 (A) を満たす r は，r = 3，8。 -/
theorem part4 : {r : ℝ | 1 ≤ r ∧ r ≤ 10 ∧ CondA (2 / 5 * π) r} = {3, 8} := by
  sorry

end NyushiMath.Tsukuba.Y2025.General.Problem01
