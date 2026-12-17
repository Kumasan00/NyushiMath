module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem06

open scoped Nat

/-- r ≥ 2 のとき，ₙCᵣ · r! = n(n - 1)⋯(n - r + 1) < nʳ（積の各因数は n 以下で，
n - 1 < n を含む）。 -/
theorem choose_mul_factorial_lt_pow {n : ℕ} (hn : n ≠ 0) {r : ℕ} (hr : 2 ≤ r) :
    n.choose r * r ! < n ^ r := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_lt_pow hn hr

/-- (1) n ≥ 3，2 ≤ r ≤ n のとき，ₙCᵣ / nʳ < 1 / r!。 -/
theorem part1 (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr₁ : 2 ≤ r) (_hr₂ : r ≤ n) :
    (n.choose r : ℝ) / (n : ℝ) ^ r < 1 / (r ! : ℝ) := by
  have h : ((n.choose r * r ! : ℕ) : ℝ) < ((n ^ r : ℕ) : ℝ) := by
    exact_mod_cast choose_mul_factorial_lt_pow (by omega) hr₁
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf : (0 : ℝ) < r ! := by exact_mod_cast Nat.factorial_pos r
  rw [div_lt_div_iff₀ (pow_pos hn₀ r) hf]
  push_cast at h
  linarith

/-- 二項定理：(1 + 1/n)ⁿ = Σ_{r=0}^{n} ₙCᵣ / nʳ。 -/
theorem binomial_expand (n : ℕ) :
    (1 + 1 / (n : ℝ)) ^ n = ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) / (n : ℝ) ^ r := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_pow, mul_one, div_pow, one_pow, one_div_mul_eq_div]

/-- (2) n ≥ 3 のとき，(1 + 1/n)ⁿ < 1 + 1 + 1/2! + … + 1/n!（右辺は k = 0, 1, …, n にわたる
1/k! の和）。 -/
theorem part2 (n : ℕ) (hn : 3 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < ∑ k ∈ Finset.range (n + 1), 1 / (k ! : ℝ) := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [binomial_expand]
  apply Finset.sum_lt_sum
  · intro r hr
    rw [Finset.mem_range] at hr
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · simp
      · simp [hn₀]
    · exact (part1 n hn r h (by omega)).le
  · exact ⟨2, Finset.mem_range.2 (by omega), part1 n hn 2 le_rfl (by omega)⟩

/-- k ≥ 2 のとき，k! ≥ 2 · 3^(k - 2)（k = m + 2 と書いて示す）。 -/
theorem two_mul_three_pow_le_factorial (m : ℕ) : 2 * 3 ^ m ≤ (m + 2) ! := by
  simpa [Nat.factorial_two, add_comm] using Nat.factorial_mul_pow_le_factorial (m := 2) (n := m)

/-- k ≥ 2 のとき，1/k! ≤ (1/2)(1/3)^(k - 2)（k = m + 2 と書いて示す）。 -/
theorem inv_factorial_le (m : ℕ) : 1 / ((m + 2) ! : ℝ) ≤ 1 / 2 * (1 / 3) ^ m := by
  have h : (2 * 3 ^ m : ℝ) ≤ (m + 2) ! := by
    exact_mod_cast two_mul_three_pow_le_factorial m
  rw [one_div_pow, one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) h

/-- Σ_{k=0}^{n} 1/k! ≤ 1 + 1 + Σ_{k=2}^{n} (1/2)(1/3)^(k - 2) = (1/4)(11 - 1/3ⁿ⁻²)
（n = m + 2 と書いて示す）。 -/
theorem sum_inv_factorial_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2 + 1), 1 / (k ! : ℝ) ≤ 1 / 4 * (11 - 1 / (3 : ℝ) ^ m) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h : ∑ j ∈ Finset.range (m + 1), 1 / ((j + 1 + 1) ! : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), 1 / 2 * (1 / 3 : ℝ) ^ j :=
    Finset.sum_le_sum fun j _ ↦ inv_factorial_le j
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)] at h
  have h₃ : (1 / 3 : ℝ) ^ (m + 1) = 1 / 3 * (1 / (3 : ℝ) ^ m) := by
    rw [pow_succ, one_div_pow]; ring
  rw [h₃] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

/-- (3) n ≥ 3 のとき，(1 + 1/n)ⁿ < (1/4)(11 - 1/3ⁿ⁻²)。 -/
theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < 1 / 4 * (11 - 1 / (3 : ℝ) ^ (n - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  exact (part2 _ hn).trans_le (sum_inv_factorial_le m)

namespace Alt.Counting

/-- r ≥ 2 のとき，すべて同じものを並べる並べ方（定数関数 Fin r → Fin n）は，異なるものを並べる
並べ方（単射 Fin r ↪ Fin n）ではない。 -/
theorem const_notMem_range {n r : ℕ} (hn : n ≠ 0) (hr : 2 ≤ r) :
    (fun _ ↦ (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) ∉
      Set.range (fun e : Fin r ↪ Fin n ↦ (e : Fin r → Fin n)) := by
  rintro ⟨e, he⟩
  have he' : (e : Fin r → Fin n) = fun _ ↦ ⟨0, Nat.pos_of_ne_zero hn⟩ := he
  have h : e ⟨0, by omega⟩ = e ⟨1, by omega⟩ := by
    rw [congrFun he', congrFun he']
  exact zero_ne_one (congrArg Fin.val (e.injective h))

/-- r ≥ 2 のとき，n 個から異なる r 個を並べる順列の数 ₙPᵣ は，重複を許して r 個並べる
重複順列の数 nʳ より小さい（重複順列のうち順列でないものがある）。 -/
theorem descFactorial_lt_pow {n r : ℕ} (hn : n ≠ 0) (hr : 2 ≤ r) :
    n.descFactorial r < n ^ r := by
  have h := Fintype.card_lt_of_injective_not_surjective
    (fun e : Fin r ↪ Fin n ↦ (e : Fin r → Fin n)) Function.Embedding.coe_injective
    fun hs ↦ const_notMem_range hn hr (hs _)
  rwa [Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h

/-- (1) 別解（順列と重複順列の数え上げ）：n ≥ 3，2 ≤ r ≤ n のとき，ₙCᵣ / nʳ < 1 / r!。 -/
theorem part1 (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr₁ : 2 ≤ r) (_hr₂ : r ≤ n) :
    (n.choose r : ℝ) / (n : ℝ) ^ r < 1 / (r ! : ℝ) := by
  have h : ((r ! * n.choose r : ℕ) : ℝ) < ((n ^ r : ℕ) : ℝ) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast descFactorial_lt_pow (by omega) hr₁
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf : (0 : ℝ) < r ! := by exact_mod_cast Nat.factorial_pos r
  rw [div_lt_div_iff₀ (pow_pos hn₀ r) hf]
  push_cast at h
  linarith

end Alt.Counting

namespace Alt.ExpBound

/-- n ≥ 1 のとき，(1 + 1/n)ⁿ < e（1 + x < eˣ を x = 1/n に使って n 乗する）。 -/
theorem one_add_one_div_pow_lt_exp_one {n : ℕ} (hn : n ≠ 0) :
    (1 + 1 / (n : ℝ)) ^ n < Real.exp 1 := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h : 1 + 1 / (n : ℝ) < Real.exp (1 / n) := by
    rw [add_comm]
    exact Real.add_one_lt_exp (one_div_ne_zero hn₀)
  have hn₁ : (n : ℝ) * (1 / n) = 1 := mul_one_div_cancel hn₀
  calc (1 + 1 / (n : ℝ)) ^ n < Real.exp (1 / n) ^ n :=
        pow_lt_pow_left₀ h (by positivity) hn
    _ = Real.exp 1 := by rw [← Real.exp_natCast_mul, hn₁]

/-- m ≥ 2 のとき，e < (1/4)(11 - 1/3^m)（1/3^m ≤ 1/9 より右辺は 49/18 以上で，49/18 > 2.72 > e）。 -/
theorem exp_one_lt {m : ℕ} (hm : 2 ≤ m) : Real.exp 1 < 1 / 4 * (11 - 1 / (3 : ℝ) ^ m) := by
  have h : (9 : ℝ) ≤ 3 ^ m := by
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have h' : 1 / (3 : ℝ) ^ m ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) h
  have he := Real.exp_one_lt_d9
  norm_num at he
  linarith

/-- (3) 別解（指数関数 eˣ による評価）：n ≥ 3 のとき，(1 + 1/n)ⁿ < (1/4)(11 - 1/3ⁿ⁻²)。 -/
theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < 1 / 4 * (11 - 1 / (3 : ℝ) ^ (n - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl : m = 1 := by omega
    norm_num
  · exact (one_add_one_div_pow_lt_exp_one (by omega)).trans (exp_one_lt hm)

end Alt.ExpBound

end NyushiMath.Tohoku.Y2025.LateScience.Problem06
