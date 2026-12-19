module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence

/-!
# 神戸大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem04/README.md)

数字 c が書かれたカードを `c : Fin 5` で表す。n 回の試行で取り出したカードの列を
`ω : Fin n → Fin 5` で表す（`ω k` は k + 1 回目に取り出したカードの数字 a_{k+1}）。
取り出したカードはもとに戻すので，5ⁿ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem04

open Finset

/-- S_n = a_1 + a_2 + ⋯ + a_n：取り出したカードの列 ω に書かれた数字の和。 -/
def S {n : ℕ} (ω : Fin n → Fin 5) : ℕ := ∑ k, (ω k : ℕ)

/-- 事象 E の確率：n 回の試行で取り出したカードの 5ⁿ 通りの列 ω（どれも同様に確からしい）の
うち E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 5) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 5 ^ n

/-- x_n：S_n を 3 で割った余りが 0 となる確率。 -/
def x (n : ℕ) : ℚ := prob n fun ω ↦ S ω % 3 = 0

/-- y_n：S_n を 3 で割った余りが 1 となる確率。 -/
def y (n : ℕ) : ℚ := prob n fun ω ↦ S ω % 3 = 1

/-- z_n：S_n を 3 で割った余りが 2 となる確率。 -/
def z (n : ℕ) : ℚ := prob n fun ω ↦ S ω % 3 = 2

/-- 数列 {b_n}：b_n = x_{3n}（n = 1, 2, 3, …）。 -/
def b (n : ℕ) : ℚ := x (3 * n)

/-- S_{n+1} = S_n + a_{n+1}：列 τ のあとに d を取り出すと，和は d だけ増える。 -/
theorem S_snoc {n : ℕ} (τ : Fin n → Fin 5) (d : Fin 5) :
    S (Fin.snoc (α := fun _ ↦ Fin 5) τ d) = S τ + d := by
  simp [S, Fin.sum_univ_castSucc]

/-- S_n + d を 3 で割った余りが r となるのは，S_n を 3 で割った余りが r + 2d を 3 で割った余り
（r - d を 3 で割った余り）となるとき。 -/
theorem card_add_mod (n d r : ℕ) (hr : r < 3) :
    #{τ : Fin n → Fin 5 | (S τ + d) % 3 = r} =
      #{τ : Fin n → Fin 5 | S τ % 3 = (r + 2 * d) % 3} := by
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- S_{n+1} を 3 で割った余りが r となる列の個数を，a_{n+1} で場合分けして数える：a_{n+1} = 0, 3 なら
S_n の余りは r，a_{n+1} = 1, 4 なら r - 1（を 3 で割った余り），a_{n+1} = 2 なら r - 2。 -/
theorem card_succ (n r : ℕ) (hr : r < 3) :
    #{ω : Fin (n + 1) → Fin 5 | S ω % 3 = r} =
      2 * #{τ : Fin n → Fin 5 | S τ % 3 = r} + 2 * #{τ : Fin n → Fin 5 | S τ % 3 = (r + 2) % 3} +
        #{τ : Fin n → Fin 5 | S τ % 3 = (r + 1) % 3} := by
  rw [NyushiMath.card_filter_snoc, Fin.sum_univ_five]
  simp only [S_snoc, card_add_mod _ _ _ hr]
  have h₀ : (r + 2 * ((0 : Fin 5) : ℕ)) % 3 = r := by simp; omega
  have h₁ : (r + 2 * ((1 : Fin 5) : ℕ)) % 3 = (r + 2) % 3 := by simp
  have h₂ : (r + 2 * ((2 : Fin 5) : ℕ)) % 3 = (r + 1) % 3 := by simp; omega
  have h₃ : (r + 2 * ((3 : Fin 5) : ℕ)) % 3 = r := by simp; omega
  have h₄ : (r + 2 * ((4 : Fin 5) : ℕ)) % 3 = (r + 2) % 3 := by simp; omega
  rw [h₀, h₁, h₂, h₃, h₄]
  ring

/-- S_n を 3 で割った余りは 0, 1, 2 のいずれかなので，x_n + y_n + z_n = 1。 -/
theorem x_add_y_add_z (n : ℕ) : x n + y n + z n = 1 := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → Fin 5)))
    (t := range 3) (f := fun ω ↦ S ω % 3) (fun ω _ ↦ mem_range.2 (Nat.mod_lt _ (by norm_num)))
  simp only [sum_range_succ, sum_range_zero, zero_add, card_univ, Fintype.card_fun,
    Fintype.card_fin] at h
  have h' : ((5 : ℚ) ^ n) = #{ω : Fin n → Fin 5 | S ω % 3 = 0} +
      #{ω : Fin n → Fin 5 | S ω % 3 = 1} + #{ω : Fin n → Fin 5 | S ω % 3 = 2} := by
    exact_mod_cast h
  unfold x y z prob
  rw [← add_div, ← add_div, ← h']
  exact div_self (by positivity)

/-- x_{n+1} = (2/5)x_n + (1/5)y_n + (2/5)z_n。 -/
theorem x_succ (n : ℕ) : x (n + 1) = 2 / 5 * x n + 1 / 5 * y n + 2 / 5 * z n := by
  unfold x y z prob
  rw [card_succ n 0 (by norm_num)]
  norm_num
  rw [pow_succ]
  field_simp
  ring

/-- y_{n+1} = (2/5)x_n + (2/5)y_n + (1/5)z_n。 -/
theorem y_succ (n : ℕ) : y (n + 1) = 2 / 5 * x n + 2 / 5 * y n + 1 / 5 * z n := by
  unfold x y z prob
  rw [card_succ n 1 (by norm_num)]
  norm_num
  rw [pow_succ]
  field_simp
  ring

/-- z_{n+1} = (1/5)x_n + (2/5)y_n + (2/5)z_n。 -/
theorem z_succ (n : ℕ) : z (n + 1) = 1 / 5 * x n + 2 / 5 * y n + 2 / 5 * z n := by
  unfold x y z prob
  rw [card_succ n 2 (by norm_num)]
  norm_num
  rw [pow_succ]
  field_simp
  ring

/-- (1) x_{n+1} = (2 - y_n)/5，y_{n+1} = (1 + x_n + y_n)/5，z_{n+1} = (2 - x_n)/5。 -/
theorem part1 (n : ℕ) (_hn : 1 ≤ n) :
    x (n + 1) = (2 - y n) / 5 ∧ y (n + 1) = (1 + x n + y n) / 5 ∧
      z (n + 1) = (2 - x n) / 5 := by
  have h := x_add_y_add_z n
  refine ⟨?_, ?_, ?_⟩
  · rw [x_succ]; linear_combination 2 / 5 * h
  · rw [y_succ]; linear_combination 1 / 5 * h
  · rw [z_succ]; linear_combination 2 / 5 * h

/-- (2) x_{n+3} = (42 - x_n)/125。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : x (n + 3) = (42 - x n) / 125 := by
  obtain ⟨h₁, -, -⟩ := part1 (n + 2) (by omega)
  obtain ⟨-, h₂, -⟩ := part1 (n + 1) (by omega)
  obtain ⟨h₃, h₄, -⟩ := part1 n hn
  rw [h₁, h₂, h₃, h₄]
  ring

/-- x_1 = 2/5：1 回目に 0, 3 のカードを取り出す確率。 -/
theorem x_one : x 1 = 2 / 5 := by
  unfold x prob
  norm_num
  decide

/-- y_1 = 2/5：1 回目に 1, 4 のカードを取り出す確率。 -/
theorem y_one : y 1 = 2 / 5 := by
  unfold y prob
  norm_num
  decide

/-- b_1 = x_3 = 41/125。 -/
theorem b_one : b 1 = 41 / 125 := by
  obtain ⟨h₁, -, -⟩ := part1 2 (by norm_num)
  obtain ⟨-, h₂, -⟩ := part1 1 le_rfl
  rw [b, h₁, h₂, x_one, y_one]
  norm_num

/-- (2) より b_{n+1} = x_{3n+3} = -(1/125)b_n + 42/125。 -/
theorem b_succ (n : ℕ) (hn : 1 ≤ n) : b (n + 1) = -1 / 125 * b n + 42 / 125 := by
  rw [b, b, show 3 * (n + 1) = 3 * n + 3 by ring, part2 (3 * n) (by omega)]
  ring

/-- (3) 数列 {b_n} の一般項は b_n = 1/3 + (2/3)(-1/125)ⁿ。 -/
theorem part3 (n : ℕ) (hn : 1 ≤ n) : b n = 1 / 3 + 2 / 3 * (-1 / 125) ^ n := by
  -- b_{m+1} - 1/3 = (-1/125)ᵐ (b_1 - 1/3)
  have h := NyushiMath.eq_of_succ_eq_mul_add (a := fun m ↦ b (m + 1)) (p := -1 / 125)
    (q := 42 / 125) (by norm_num) (fun m ↦ b_succ (m + 1) (by omega)) (n - 1)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, zero_add, b_one] at h
  rw [h, pow_succ]
  norm_num
  ring

namespace Alt.RootsOfUnity

/-! 1 の 3 乗根 ζ（ζ³ = 1，ζ ≠ 1）を使い，1 + ζ^S + ζ^{2S} が S ≡ 0 (mod 3) のとき 3，
そうでないとき 0 となることで x_n を直接求める。 -/

/-- 和の母関数：Σ_ω z^{S_n} = (1 + z + z² + z³ + z⁴)ⁿ。 -/
theorem sum_pow_S (n : ℕ) (w : ℂ) :
    ∑ ω : Fin n → Fin 5, w ^ S ω = (1 + w + w ^ 2 + w ^ 3 + w ^ 4) ^ n := by
  rw [show 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = ∑ c : Fin 5, w ^ (c : ℕ) by
    simp [Fin.sum_univ_five], Fintype.sum_pow]
  simp only [S, Finset.prod_pow_eq_pow_sum]

/-- ζ を 1 の原始 3 乗根とすると，1 + ζ^k + (ζ²)^k は k が 3 の倍数なら 3，そうでなければ 0。 -/
theorem one_add_pow_add_pow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (k : ℕ) :
    1 + ζ ^ k + (ζ ^ 2) ^ k = if k % 3 = 0 then 3 else 0 := by
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have h2 : ζ ^ 2 + ζ + 1 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using this
  have hk : ∀ m : ℕ, ζ ^ m = ζ ^ (m % 3) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, h3, one_pow, one_mul]
  rw [← pow_mul, hk k, hk (2 * k)]
  have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : k % 3
  · simp only [show 2 * k % 3 = 0 by omega, pow_zero, ite_true]
    norm_num
  · simp only [show 2 * k % 3 = 2 by omega, pow_one, one_ne_zero, ite_false]
    linear_combination h2
  · simp only [show 2 * k % 3 = 1 by omega, pow_one, two_ne_zero, ite_false]
    linear_combination h2

/-- 3 · 5ⁿ · x_n = 5ⁿ + (-ζ²)ⁿ + (-ζ)ⁿ（ζ は 1 の原始 3 乗根）。 -/
theorem x_eq {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (n : ℕ) :
    3 * 5 ^ n * (x n : ℂ) = 5 ^ n + (-ζ ^ 2) ^ n + (-ζ) ^ n := by
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have h2 : ζ ^ 2 + ζ + 1 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using this
  -- 3 · #{S_n ≡ 0} = Σ_ω (1 + ζ^{S_n} + (ζ²)^{S_n})
  have hcard : (3 : ℂ) * #{ω : Fin n → Fin 5 | S ω % 3 = 0} =
      ∑ ω : Fin n → Fin 5, (1 + ζ ^ S ω + (ζ ^ 2) ^ S ω) := by
    simp only [one_add_pow_add_pow hζ, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_pow_S, sum_pow_S] at hcard
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcard
  have e₁ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = -ζ ^ 2 := by
    linear_combination (1 + ζ) * h3 + 2 * h2
  have e₂ : 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 + (ζ ^ 2) ^ 3 + (ζ ^ 2) ^ 4 = -ζ := by
    linear_combination (ζ + (ζ ^ 3 + 1) + ζ ^ 2 * (ζ ^ 3 + 1)) * h3 + 2 * h2
  rw [e₁, e₂] at hcard
  unfold x prob
  push_cast
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n (by norm_num)), hcard]

/-- (-ζ²)³ = (-ζ)³ = -1（ζ は 1 の原始 3 乗根）。 -/
theorem neg_pow_three {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (-ζ ^ 2) ^ 3 = -1 ∧ (-ζ) ^ 3 = -1 := by
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  constructor
  · linear_combination (-(ζ ^ 3) - 1) * h3
  · linear_combination -h3

/-- (2) 別解（1 の 3 乗根）：x_{n+3} = (42 - x_n)/125。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) : x (n + 3) = (42 - x n) / 125 := by
  have hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨hA, hB⟩ := neg_pow_three hζ
  have e₃ := x_eq hζ (n + 3)
  have e₀ := x_eq hζ n
  rw [pow_add (-_), pow_add (-_), hA, hB] at e₃
  apply Rat.cast_injective (α := ℂ)
  push_cast
  have key : (5 : ℂ) ^ n * (375 * (x (n + 3) : ℂ) - 3 * (42 - (x n : ℂ))) = 0 := by
    linear_combination e₃ + e₀
  have h5 : (5 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  linear_combination (mul_eq_zero.1 key).resolve_left h5 / 375

/-- (3) 別解（1 の 3 乗根）：数列 {b_n} の一般項は b_n = 1/3 + (2/3)(-1/125)ⁿ。 -/
theorem part3 (n : ℕ) (_hn : 1 ≤ n) : b n = 1 / 3 + 2 / 3 * (-1 / 125) ^ n := by
  have hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨hA, hB⟩ := neg_pow_three hζ
  have e := x_eq hζ (3 * n)
  rw [pow_mul (-_), pow_mul (-_), hA, hB, pow_mul] at e
  apply Rat.cast_injective (α := ℂ)
  rw [b]
  push_cast
  have h125 : (125 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [div_pow]
  field_simp
  norm_num at e
  linear_combination e

end Alt.RootsOfUnity

end NyushiMath.Kobe.Y2025.LateScience.Problem04
