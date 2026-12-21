module

public import Mathlib

/-!
# 平方数の剰余

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 平方数を 3 で割った余りは 0 か 1。これから，x² + y² が 3 の倍数ならば x，y はともに 3 の倍数。

Mathlib には 2 と 4 で割った余り（`Int.sq_emod_two`・`Int.sq_emod_four`）だけがある。
4 で割った余りが 0 か 1 であることは `Int.sq_emod_four`（x² を 4 で割った余りは x を 2 で割った
余り）から直接出るので，ここには置かない。
-/

@[expose] public section

namespace NyushiMath

/-- 平方数を 3 で割った余り：整数 n について，n² を 3 で割った余りは 0 か 1。 -/
theorem sq_emod_three (n : ℤ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  -- n を 3 で割った余り r（0 ≦ r < 3）で場合分けする（n² ≡ r² (mod 3)）
  have h0 : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
  have h3 : n % 3 < 3 := Int.emod_lt_of_pos n (by norm_num)
  rw [pow_two, Int.mul_emod]
  interval_cases n % 3 <;> norm_num

/-- 平方数を 3 で割った余り（自然数）：自然数 n について，n² を 3 で割った余りは 0 か 1。
`sq_emod_three` で n が自然数の場合。 -/
theorem sq_mod_three (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  exact_mod_cast sq_emod_three n

/-- 平方数の和が 3 の倍数：整数 x，y について，x² + y² が 3 の倍数ならば x，y はともに 3 の倍数
（`sq_emod_three` より，x²，y² の一方でも 3 の倍数でないと x² + y² を 3 で割った余りは 1 か 2）。 -/
theorem three_dvd_of_three_dvd_sq_add_sq {x y : ℤ} (h : 3 ∣ x ^ 2 + y ^ 2) :
    3 ∣ x ∧ 3 ∣ y := by
  have hx := sq_emod_three x
  have hy := sq_emod_three y
  have hx' : 3 ∣ x ^ 2 := by omega
  have hy' : 3 ∣ y ^ 2 := by omega
  exact ⟨Int.prime_three.dvd_of_dvd_pow hx', Int.prime_three.dvd_of_dvd_pow hy'⟩

/-- 平方数の和が 3 の倍数（自然数）：自然数 x，y について，x² + y² が 3 の倍数ならば x，y は
ともに 3 の倍数。`three_dvd_of_three_dvd_sq_add_sq` で x，y が自然数の場合。 -/
theorem three_dvd_of_three_dvd_sq_add_sq_nat {x y : ℕ} (h : 3 ∣ x ^ 2 + y ^ 2) :
    3 ∣ x ∧ 3 ∣ y := by
  have := three_dvd_of_three_dvd_sq_add_sq (x := x) (y := y) (by exact_mod_cast h)
  exact_mod_cast this

end NyushiMath
