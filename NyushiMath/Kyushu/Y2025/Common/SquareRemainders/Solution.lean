module

public import Mathlib
import NyushiMath.Lib.Remainder

/-!
# 平方数の余りと指数方程式（九州大学 2025年度入試 理系・文系 第3問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Common/SquareRemainders/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Common.SquareRemainders

/-- (2) の条件：0 以上の整数の組 (m, n) が 2^m = n² + 3 をみたす。 -/
def IsSolution (m n : ℕ) : Prop := 2 ^ m = n ^ 2 + 3

/-- (1) 整数 n について，n² を 8 で割った余りは 0，1，4 のいずれかである。 -/
theorem part1 (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  -- n を 4 で割った余りで分類し，n = 4k + r（k = n / 4）とおく
  have hn : n = 4 * (n / 4) + n % 4 := by omega
  set k := n / 4
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] at hn
  · -- n = 4k のとき n² = 8 · 2k²
    have h : n ^ 2 = 8 * (2 * k ^ 2) := by rw [hn]; ring
    omega
  · -- n = 4k + 1 のとき n² = 8(2k² + k) + 1
    have h : n ^ 2 = 8 * (2 * k ^ 2 + k) + 1 := by rw [hn]; ring
    omega
  · -- n = 4k + 2 のとき n² = 8(2k² + 2k) + 4
    have h : n ^ 2 = 8 * (2 * k ^ 2 + 2 * k) + 4 := by rw [hn]; ring
    omega
  · -- n = 4k + 3 のとき n² = 8(2k² + 3k + 1) + 1
    have h : n ^ 2 = 8 * (2 * k ^ 2 + 3 * k + 1) + 1 := by rw [hn]; ring
    omega

/-- m ≥ 3 のとき，2^m は 8 で割り切れる。 -/
theorem two_pow_emod_eight {m : ℕ} (hm : 3 ≤ m) : (2 : ℤ) ^ m % 8 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  norm_num

/-- m ≥ 3 のとき，2^m = n² + 3 をみたす n はない（n² を 8 で割った余りが 5 になり，(1) に反する）。 -/
theorem not_isSolution_of_three_le {m n : ℕ} (hm : 3 ≤ m) : ¬IsSolution m n := by
  intro h
  have hz : (2 : ℤ) ^ m = (n : ℤ) ^ 2 + 3 := by exact_mod_cast h
  have h5 : ((n : ℤ) ^ 2 + 3) % 8 = 0 := hz ▸ two_pow_emod_eight hm
  rcases part1 n with h1 | h1 | h1 <;> omega

/-- m ≤ 2 のとき，2^m = n² + 3 をみたすのは (m, n) = (2, 1) のみ。 -/
theorem isSolution_of_le_two {m n : ℕ} (hm : m ≤ 2) (h : IsSolution m n) : m = 2 ∧ n = 1 := by
  unfold IsSolution at h
  interval_cases m
  · -- 1 = n² + 3 は不可能
    omega
  · -- 2 = n² + 3 は不可能
    omega
  · -- 4 = n² + 3 より n² = 1，n ≥ 0 だから n = 1
    have hn : n ^ 2 = 1 := by omega
    exact ⟨rfl, (pow_eq_one_iff.1 hn).resolve_right two_ne_zero⟩

/-- (2) 2^m = n² + 3 をみたす 0 以上の整数の組 (m, n) は (2, 1) のみ。 -/
theorem part2 : {(m, n) : ℕ × ℕ | IsSolution m n} = {(2, 1)} := by
  ext ⟨m, n⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    by_cases hm : 3 ≤ m
    · exact absurd h (not_isSolution_of_three_le hm)
    · exact isSolution_of_le_two (by omega) h
  · rintro ⟨rfl, rfl⟩
    norm_num [IsSolution]

namespace Alt.ModEight

/-- (1) 別解（8 で割った余り）：整数 n について，n² を 8 で割った余りは 0，1，4 のいずれかである。 -/
theorem part1 (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  -- n を 8 で割った余り r（0 ≤ r < 8）で場合分けする（n² ≡ r² (mod 8)）
  have h0 : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
  have h8 : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
  rw [pow_two, Int.mul_emod]
  interval_cases n % 8 <;> norm_num

end Alt.ModEight

namespace Alt.Parity

/-- n が奇数のとき，n² を 8 で割った余りは 1（n = 2k + 1 とおくと n² = 4k(k + 1) + 1 で，連続する
2整数の積 k(k + 1) は偶数）。 -/
theorem sq_emod_eight_of_odd {n : ℤ} (hn : Odd n) : n ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have h : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
  omega

/-- n が偶数のとき，n² を 8 で割った余りは 0 または 4（n = 2k とおくと n² = 4k² で，k が偶数なら
余り 0，k が奇数なら余り 4）。 -/
theorem sq_emod_eight_of_even {n : ℤ} (hn : Even n) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 4 := by
  obtain ⟨k, rfl⟩ := hn.two_dvd
  have h : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  rcases Int.even_or_odd (k ^ 2) with ⟨j, hj⟩ | ⟨j, hj⟩ <;> omega

/-- (1) 別解（偶奇）：整数 n について，n² を 8 で割った余りは 0，1，4 のいずれかである。 -/
theorem part1 (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rcases Int.even_or_odd n with hn | hn
  · rcases sq_emod_eight_of_even hn with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (sq_emod_eight_of_odd hn))

/-- 2^m = n² + 3 ならば n は奇数で，n = 2k + 1 とおくと 2^m = 4(k² + k + 1)。 -/
theorem exists_eq_four_mul {m n : ℕ} (h : IsSolution m n) :
    ∃ k, n = 2 * k + 1 ∧ 2 ^ m = 4 * (k ^ 2 + k + 1) := by
  unfold IsSolution at h
  cases m with
  | zero =>
    -- 1 = n² + 3 は不可能
    omega
  | succ m =>
    -- 2^(m+1) は偶数だから n² + 3 も偶数で，n は奇数
    rw [pow_succ] at h
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
      omega
    · exact ⟨j, rfl, by rw [pow_succ, h]; ring⟩

/-- k² + k + 1 は奇数（k² + k = k(k + 1) は偶数）。 -/
theorem odd_sq_add_add_one (k : ℕ) : Odd (k ^ 2 + k + 1) := by
  have h : k ^ 2 + k = k * (k + 1) := by ring
  rw [h]
  exact (Nat.even_mul_succ_self k).add_one

/-- 2^m = 4q（q は奇数）ならば m = 2，q = 1。 -/
theorem eq_two_of_two_pow_eq_four_mul {m q : ℕ} (hq : Odd q) (h : 2 ^ m = 4 * q) :
    m = 2 ∧ q = 1 := by
  obtain ⟨r, rfl⟩ := hq
  have hm : m ≤ 2 := by
    -- m ≥ 3 なら 2^m = 8 · 2^(m-3) で，q = 2 · 2^(m-3) は偶数になる
    by_contra hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    rw [pow_add] at h
    norm_num at h
    omega
  interval_cases m <;> norm_num at h ⊢ <;> omega

/-- (2) 別解（偶奇）：2^m = n² + 3 をみたす 0 以上の整数の組 (m, n) は (2, 1) のみ。 -/
theorem part2 : {(m, n) : ℕ × ℕ | IsSolution m n} = {(2, 1)} := by
  ext ⟨m, n⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    obtain ⟨k, rfl, hk⟩ := exists_eq_four_mul h
    obtain ⟨rfl, hq⟩ := eq_two_of_two_pow_eq_four_mul (odd_sq_add_add_one k) hk
    -- k² + k + 1 = 1 より k = 0
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [IsSolution]

end Alt.Parity

namespace Alt.ModThree

/-- m が奇数のとき，2^m を 3 で割った余りは 2 である（2^m = 2 · 4^j で，4^j ≡ 1 (mod 3)）。 -/
theorem two_pow_emod_three_of_odd {m : ℕ} (hm : Odd m) : (2 : ℤ) ^ m % 3 = 2 := by
  obtain ⟨j, rfl⟩ := hm
  have h4 : (4 : ℤ) ^ j ≡ 1 [ZMOD 3] := by
    simpa using (show (4 : ℤ) ≡ 1 [ZMOD 3] by decide).pow j
  have h : (2 : ℤ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; ring
  rw [h, Int.mul_emod, h4]
  norm_num

/-- 2^m = n² + 3 ならば m は偶数（両辺を 3 で割った余りを比べる）。 -/
theorem even_of_isSolution {m n : ℕ} (h : IsSolution m n) : Even m := by
  have hz : (2 : ℤ) ^ m = (n : ℤ) ^ 2 + 3 := by exact_mod_cast h
  by_contra hm
  have h2 := two_pow_emod_three_of_odd (Nat.not_even_iff_odd.1 hm)
  rw [hz] at h2
  rcases NyushiMath.sq_emod_three n with h1 | h1 <;> omega

/-- m = 2k のとき，2^m = n² + 3 は (2^k - n)(2^k + n) = 3 と因数分解できる。 -/
theorem sub_mul_add_eq_three {k n : ℕ} (h : IsSolution (2 * k) n) :
    ((2 : ℤ) ^ k - n) * (2 ^ k + n) = 3 := by
  have hz : (2 : ℤ) ^ (2 * k) = (n : ℤ) ^ 2 + 3 := by exact_mod_cast h
  rw [pow_mul'] at hz
  linear_combination hz

/-- 整数 x，y が xy = 3，y > 0，x ≤ y をみたすならば x = 1，y = 3。 -/
theorem eq_one_and_eq_three {x y : ℤ} (h : x * y = 3) (hy : 0 < y) (hxy : x ≤ y) :
    x = 1 ∧ y = 3 := by
  -- 積が正で y > 0 だから x > 0，よって x ≥ 1 で y ≤ xy = 3
  have hx : 0 < x := by
    by_contra hx
    nlinarith
  have hy3 : y ≤ 3 := by nlinarith
  interval_cases y <;> omega

/-- (2) 別解（3 で割った余りと因数分解）：2^m = n² + 3 をみたす 0 以上の整数の組 (m, n) は (2, 1) のみ。 -/
theorem part2 : {(m, n) : ℕ × ℕ | IsSolution m n} = {(2, 1)} := by
  ext ⟨m, n⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    -- m は偶数なので m = 2k とおく
    obtain ⟨k, rfl⟩ := even_of_isSolution h
    rw [← two_mul] at h ⊢
    -- (2^k - n)(2^k + n) = 3 で，2^k + n > 0，2^k - n ≤ 2^k + n
    have hpos : (0 : ℤ) < 2 ^ k + n := by positivity
    have hle : (2 : ℤ) ^ k - n ≤ 2 ^ k + n := by have := Int.natCast_nonneg n; linarith
    obtain ⟨h1, h3⟩ := eq_one_and_eq_three (sub_mul_add_eq_three h) hpos hle
    -- 辺々加えて 2 · 2^k = 4，よって 2^k = 2 で k = 1，n = 1
    have hk : (2 : ℤ) ^ k = 2 ^ 1 := by linarith
    have hk' : k = 1 := Nat.pow_right_injective le_rfl (by exact_mod_cast hk)
    subst hk'
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [IsSolution]

end Alt.ModThree

end NyushiMath.Kyushu.Y2025.Common.SquareRemainders
