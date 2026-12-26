module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.RiemannSum

/-!
# 慶應義塾大学 2026年度入試 理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem03/README.md)

硬貨を k 回投げた結果を `ω : Fin k → Coin` で表す（`ω i` は i + 1 回目の結果）。
続けて投げる試行の結果は，はじめの n 回の結果と，続けて投げた回の結果の組で表す。
(1) は続けて投げる回数がいつも n 回なので，2²ⁿ 通りの組はどれも同様に確からしい。(2) は続けて投げる
回数 c + 1 がはじめの n 回の結果で変わり，組は同様に確からしくないので，それぞれの組の確率
（投げた回数だけ 1/2 をかけたもの）の和で確率を表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem03

open Finset Filter Topology

/-- 硬貨を1回投げた結果：表（`heads`）または裏（`tails`）。どちらの確率も 1/2。 -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- k 回投げた結果 ω のうちで，表が出た回数。 -/
def countHeads {k : ℕ} (ω : Fin k → Coin) : ℕ := #{i | ω i = .heads}

/-! ### (1) の設定 -/

/-- (1) の試行の結果：はじめの n 回の結果と，続けて投げた n 回の結果の組。 -/
abbrev Outcome₁ (n : ℕ) : Type := (Fin n → Coin) × (Fin n → Coin)

/-- はじめの n 回のうちで，表が出た回数 a。 -/
def a {n : ℕ} (ω : Outcome₁ n) : ℕ := countHeads ω.1

/-- 続けて投げた n 回のうちで，表が出た回数 b。 -/
def b {n : ℕ} (ω : Outcome₁ n) : ℕ := countHeads ω.2

/-- (1) の試行で事象 E の起こる確率：2ⁿ × 2ⁿ 通りの結果（どれも同様に確からしい）のうち E を満たす
ものの割合。 -/
def prob₁ (n : ℕ) (E : Outcome₁ n → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / (2 ^ n * 2 ^ n)

/-- 「a と b の和が n である」という事象の起こる場合の数 M_n。 -/
def M (n : ℕ) : ℕ := #{ω : Outcome₁ n | a ω + b ω = n}

/-! ### (2) の設定 -/

/-- (2) の試行の結果：はじめの n 回の結果 ω と，続けて投げた c + 1 回の結果の組（c は ω のうちで表が
出た回数）。 -/
abbrev Outcome₂ (n : ℕ) : Type := (ω : Fin n → Coin) × (Fin (countHeads ω + 1) → Coin)

/-- はじめの n 回のうちで，表が出た回数 c。 -/
def c {n : ℕ} (ω : Outcome₂ n) : ℕ := countHeads ω.1

/-- 続けて投げた c + 1 回のうちで，表が出た回数 d。 -/
def d {n : ℕ} (ω : Outcome₂ n) : ℕ := countHeads ω.2

/-- (2) の試行の結果が ω となる確率：投げた回数は全部で n + (c + 1) 回で，各回の結果の確率は 1/2 なので，
(1/2)^(n + (c + 1))。 -/
def weight {n : ℕ} (ω : Outcome₂ n) : ℚ := (1 / 2) ^ (n + (c ω + 1))

/-- (2) の試行で事象 E の起こる確率：E を満たす結果の確率の和。 -/
def prob₂ (n : ℕ) (E : Outcome₂ n → Prop) [DecidablePred E] : ℚ := ∑ ω with E ω, weight ω

/-- 「c = 0 である」という事象 C。 -/
abbrev C {n : ℕ} (ω : Outcome₂ n) : Prop := c ω = 0

/-- 「d = 0 である」という事象 D。 -/
abbrev D {n : ℕ} (ω : Outcome₂ n) : Prop := d ω = 0

/-! ### 補題 -/

/-- n 回のうちで，表が k 回出る結果は ₙCₖ 通り。 -/
theorem card_countHeads_eq (n k : ℕ) : #{ω : Fin n → Coin | countHeads ω = k} = n.choose k := by
  have h := NyushiMath.card_card_filter_eq (n := n) (· = Coin.heads) k
  rw [show #{x : Coin | x = .heads} = 1 from rfl, show #{x : Coin | ¬x = .heads} = 1 from rfl,
    one_pow, one_pow, mul_one, mul_one] at h
  exact h

/-- n 回の結果は全部で 2ⁿ 通り。 -/
theorem card_tosses (n : ℕ) : #(univ : Finset (Fin n → Coin)) = 2 ^ n := by
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, show Fintype.card Coin = 2 from rfl]

/-- a = 0 となる確率は (1/2)ⁿ。 -/
theorem prob₁_a_eq_zero (n : ℕ) : prob₁ n (fun ω ↦ a ω = 0) = (1 / 2) ^ n := by
  have h : ({ω | a ω = 0} : Finset (Outcome₁ n)) =
      ({x | countHeads x = 0} : Finset (Fin n → Coin)) ×ˢ univ := by
    ext ω
    simp only [mem_filter, mem_product, mem_univ, true_and, and_true]
    rfl
  rw [prob₁, h, card_product, card_countHeads_eq, card_tosses]
  push_cast [Nat.choose_zero_right]
  field_simp
  simp

/-- b = 0 となる確率は (1/2)ⁿ。 -/
theorem prob₁_b_eq_zero (n : ℕ) : prob₁ n (fun ω ↦ b ω = 0) = (1 / 2) ^ n := by
  have h : ({ω | b ω = 0} : Finset (Outcome₁ n)) =
      univ ×ˢ ({y | countHeads y = 0} : Finset (Fin n → Coin)) := by
    ext ω
    simp only [mem_filter, mem_product, mem_univ, true_and]
    rfl
  rw [prob₁, h, card_product, card_countHeads_eq, card_tosses]
  push_cast [Nat.choose_zero_right]
  field_simp
  simp

/-- a = 0 かつ b = 0 となる確率は (1/2)²ⁿ。 -/
theorem prob₁_a_b_eq_zero (n : ℕ) :
    prob₁ n (fun ω ↦ a ω = 0 ∧ b ω = 0) = (1 / 2) ^ (2 * n) := by
  have h : ({ω | a ω = 0 ∧ b ω = 0} : Finset (Outcome₁ n)) =
      ({x | countHeads x = 0} : Finset (Fin n → Coin)) ×ˢ
        ({y | countHeads y = 0} : Finset (Fin n → Coin)) := by
    ext ω
    simp only [mem_filter, mem_product, mem_univ, true_and]
    rfl
  rw [prob₁, h, card_product, card_countHeads_eq, one_div_pow, two_mul, pow_add]
  simp

/-- (シ) ab = 0 は「a = 0 または b = 0」なので，P(ab = 0) = P(a = 0) + P(b = 0) - P(a = 0 かつ b = 0)
= (2ⁿ⁺¹ - 1)/4ⁿ。 -/
theorem prob₁_mul_eq_zero (n : ℕ) :
    prob₁ n (fun ω ↦ a ω * b ω = 0) = (2 ^ (n + 1) - 1) / 4 ^ n := by
  have h : prob₁ n (fun ω ↦ a ω * b ω = 0) = prob₁ n (fun ω ↦ a ω = 0) +
      prob₁ n (fun ω ↦ b ω = 0) - prob₁ n (fun ω ↦ a ω = 0 ∧ b ω = 0) := by
    have hc := card_union_add_card_inter ({ω | a ω = 0} : Finset (Outcome₁ n)) {ω | b ω = 0}
    rw [← filter_or, ← filter_and] at hc
    simp only [prob₁, mul_eq_zero]
    rw [← add_div, ← sub_div]
    congr 1
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hc
  rw [h, prob₁_a_eq_zero, prob₁_b_eq_zero, prob₁_a_b_eq_zero, one_div_pow, one_div_pow,
    show (4 : ℚ) = 2 * 2 by norm_num, mul_pow, two_mul n, pow_add]
  field_simp
  ring

/-- はじめの m 回と続けて投げた n 回を並べた m + n 回のうちで表が出た回数は，それぞれの表の回数の和。 -/
theorem countHeads_append {m n : ℕ} (x : Fin m → Coin) (y : Fin n → Coin) :
    countHeads (Fin.append x y) = countHeads x + countHeads y := by
  simp only [countHeads, card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- a + b = n となるのは，2n 回投げたときに表が n 回だけ出るときなので，M_n = ₂ₙCₙ。 -/
theorem M_eq (n : ℕ) : M n = (2 * n).choose n := by
  rw [two_mul, ← card_countHeads_eq (n + n) n, M]
  refine card_equiv (Fin.appendEquiv n n) fun ω ↦ ?_
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.of_eq (congrArg (· = n) (countHeads_append ω.1 ω.2).symm)

/-- n! M_n = (2n)!/n! = (n + 1)(n + 2)⋯(n + n)。 -/
theorem factorial_mul_M (n : ℕ) : n.factorial * M n = ∏ k ∈ Icc 1 n, (n + k) := by
  rw [M_eq, two_mul, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range,
    range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    show Ico 1 (n + 1) = Ico (0 + 1) (n + 1) from rfl,
    ← prod_Ico_add' (fun k ↦ n + k) 0 n 1]
  exact prod_congr rfl fun k _ ↦ by ring

/-- n ≥ 1 のとき，log(n! M_n / nⁿ) = Σ_{k=1}^n log(1 + k/n)。 -/
theorem log_factorial_mul_M_div {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial * M n / (n : ℝ) ^ n) = ∑ k ∈ Icc 1 n, Real.log (1 + k / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n.factorial * M n / (n : ℝ) ^ n) = ∏ k ∈ Icc 1 n, (1 + (k : ℝ) / n) := by
    rw [← Nat.cast_mul, factorial_mul_M, Nat.cast_prod,
      prod_congr rfl fun (k : ℕ) _ ↦ show 1 + (k : ℝ) / n = ((n + k : ℕ) : ℝ) / n by
        rw [Nat.cast_add, add_div, div_self hn'.ne'],
      prod_div_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [h, Real.log_prod fun (k : ℕ) _ ↦ (by positivity : 1 + (k : ℝ) / n ≠ 0)]

/-- ∫₀¹ log(1 + x) dx = 2 log 2 - 1。 -/
theorem integral_log_one_add : ∫ x in (0 : ℝ)..1, Real.log (1 + x) = 2 * Real.log 2 - 1 := by
  rw [intervalIntegral.integral_comp_add_left Real.log, integral_log, add_zero, Real.log_one,
    one_add_one_eq_two]
  ring

/-- (セ) 区分求積法により，(1/n) log(n! M_n / nⁿ) → ∫₀¹ log(1 + x) dx = 2 log 2 - 1。 -/
theorem tendsto_log_factorial_mul_M_div :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * Real.log (n.factorial * M n / (n : ℝ) ^ n)) atTop
      (𝓝 (2 * Real.log 2 - 1)) := by
  have hf : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Icc 0 1) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.1]
  rw [← integral_log_one_add]
  refine (NyushiMath.tendsto_sum_Icc_div hf).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [log_factorial_mul_M_div hn]

/-- はじめの n 回の結果が ω のとき，続けて投げた c + 1 回がすべて裏となる結果は1通りなので，
はじめが ω で D が起こる確率は (1/2)^(n + (c + 1))。 -/
theorem sum_weight_countHeads_eq_zero {n : ℕ} (ω : Fin n → Coin) :
    ∑ τ : Fin (countHeads ω + 1) → Coin with countHeads τ = 0, weight ⟨ω, τ⟩ =
      (1 / 2) ^ (n + (countHeads ω + 1)) := by
  simp only [weight, c, sum_const, card_countHeads_eq, Nat.choose_zero_right, one_smul]

/-- c = k かつ D となる確率は，表が k 回出る確率 ₙCₖ(1/2)ⁿ と，続けて投げた k + 1 回がすべて裏となる確率
(1/2)ᵏ⁺¹ の積。 -/
theorem prob₂_c_eq_and_D (n k : ℕ) :
    prob₂ n (fun ω ↦ c ω = k ∧ D ω) = n.choose k * (1 / 2) ^ n * (1 / 2) ^ (k + 1) := by
  have h (ω : Fin n → Coin) : (∑ τ : Fin (countHeads ω + 1) → Coin,
      if countHeads ω = k ∧ countHeads τ = 0 then weight ⟨ω, τ⟩ else 0) =
      if countHeads ω = k then (1 / 2) ^ n * (1 / 2) ^ (k + 1) else 0 := by
    split_ifs with hk
    · simp only [hk, true_and]
      rw [← sum_filter, sum_weight_countHeads_eq_zero, hk, pow_add]
    · simp [hk]
  rw [prob₂, sum_filter, Fintype.sum_sigma]
  refine (sum_congr rfl fun ω _ ↦ h ω).trans ?_
  rw [← sum_filter, sum_const, card_countHeads_eq, nsmul_eq_mul,
    mul_assoc]

/-- P(D) = Σ_{k=0}^n ₙCₖ(1/2)ⁿ(1/2)ᵏ⁺¹ = (1/2)ⁿ⁺¹(1 + 1/2)ⁿ（二項定理）。 -/
theorem prob₂_D (n : ℕ) : prob₂ n D = (1 / 2) ^ (n + 1) * (1 + 1 / 2) ^ n := by
  -- c の値 k = 0, 1, …, n で場合分けする
  have hc (ω : Outcome₂ n) : c ω ∈ range (n + 1) := by
    rw [mem_range, Nat.lt_succ_iff]
    exact (card_filter_le _ _).trans_eq (card_fin n)
  have h : prob₂ n D = ∑ k ∈ range (n + 1), prob₂ n (fun ω ↦ c ω = k ∧ D ω) := by
    rw [prob₂, ← sum_fiberwise_of_maps_to fun ω _ ↦ hc ω]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [prob₂, filter_filter]
    exact sum_congr (filter_congr fun ω _ ↦ and_comm) fun _ _ ↦ rfl
  rw [h, add_comm (1 : ℚ), add_pow, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [prob₂_c_eq_and_D, one_pow]
  ring

/-- P(C ∩ D) = (1/2)ⁿ⁺¹（c = 0 のとき，続けて投げるのは1回）。 -/
theorem prob₂_C_and_D (n : ℕ) : prob₂ n (fun ω ↦ C ω ∧ D ω) = (1 / 2) ^ (n + 1) := by
  rw [prob₂_c_eq_and_D, Nat.choose_zero_right]
  ring

/-! ### 主定理 -/

/-- (1) (シ) a と b の積が 0 である確率は (2ⁿ⁺¹ - 1)/4ⁿ，(ス) M₅ = 252，
(セ) n → ∞ のとき (1/n) log(n! M_n / nⁿ) → 2 log 2 - 1。 -/
theorem part1 :
    (∀ n : ℕ, 1 ≤ n → prob₁ n (fun ω ↦ a ω * b ω = 0) = (2 ^ (n + 1) - 1) / 4 ^ n) ∧
      M 5 = 252 ∧
      Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * Real.log (n.factorial * M n / (n : ℝ) ^ n)) atTop
        (𝓝 (2 * Real.log 2 - 1)) := by
  refine ⟨fun n _ ↦ prob₁_mul_eq_zero n, ?_, tendsto_log_factorial_mul_M_div⟩
  rw [M_eq]
  rfl

/-- (2) (ソ) n = 4 のとき，事象 D の起こる確率は 81/512，(タ) 一般の n に対して，事象 D が起こった
ときに事象 C の起こる条件付き確率（C と D がともに起こる確率を，D の起こる確率で割ったもの）は
(2/3)ⁿ。 -/
theorem part2 :
    prob₂ 4 D = 81 / 512 ∧
      ∀ n : ℕ, 1 ≤ n → prob₂ n (fun ω ↦ C ω ∧ D ω) / prob₂ n D = (2 / 3) ^ n := by
  refine ⟨by rw [prob₂_D]; norm_num, fun n _ ↦ ?_⟩
  rw [prob₂_C_and_D, prob₂_D, div_mul_eq_div_div, div_self (by positivity), ← one_div_pow]
  norm_num

/-! ### 別解 -/

namespace Alt.Complement

/-- (シ) 余事象 ab ≠ 0 は「前半・後半のどちらにも表が1回以上出る」なので，(2ⁿ - 1)² 通り。 -/
theorem card_mul_ne_zero (n : ℕ) :
    #{ω : Outcome₁ n | ¬a ω * b ω = 0} = (2 ^ n - 1 : ℚ) * (2 ^ n - 1) := by
  have h : ({ω | ¬a ω * b ω = 0} : Finset (Outcome₁ n)) =
      ({x | ¬countHeads x = 0} : Finset (Fin n → Coin)) ×ˢ
        ({y | ¬countHeads y = 0} : Finset (Fin n → Coin)) := by
    ext ω
    simp [a, b]
  have hc : (#{x : Fin n → Coin | ¬countHeads x = 0} : ℚ) = 2 ^ n - 1 := by
    have := card_filter_add_card_filter_not (s := univ) fun x : Fin n → Coin ↦ countHeads x = 0
    rw [card_countHeads_eq, Nat.choose_zero_right, card_tosses] at this
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast this
  rw [h, card_product, Nat.cast_mul, hc]

/-- (1) (シ) 別解（余事象）：a と b の積が 0 である確率は，余事象の確率 ((2ⁿ - 1)/2ⁿ)² を1から引いて
(2ⁿ⁺¹ - 1)/4ⁿ。 -/
theorem prob₁_mul_eq_zero (n : ℕ) :
    prob₁ n (fun ω ↦ a ω * b ω = 0) = (2 ^ (n + 1) - 1) / 4 ^ n := by
  have h := card_filter_add_card_filter_not (s := univ) fun ω : Outcome₁ n ↦ a ω * b ω = 0
  rw [← univ_product_univ, card_product, card_tosses, univ_product_univ] at h
  have h' : (#{ω : Outcome₁ n | a ω * b ω = 0} : ℚ) =
      2 ^ n * 2 ^ n - (2 ^ n - 1) * (2 ^ n - 1) := by
    rw [← card_mul_ne_zero, eq_sub_iff_add_eq]
    exact_mod_cast h
  rw [prob₁, h', show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
  ring

end Alt.Complement

namespace Alt.Vandermonde

/-- はじめの n 回で表が k 回，続く n 回で表が n - k 回出る場合の数を足して，
M_n = Σ_{k=0}^n ₙCₖ ₙCₙ₋ₖ = ₂ₙCₙ（ヴァンデルモンドの畳み込み）。 -/
theorem M_eq (n : ℕ) : M n = (2 * n).choose n := by
  rw [two_mul, Nat.add_choose_eq, M,
    card_eq_sum_card_fiberwise (f := fun ω ↦ (a ω, b ω)) (t := antidiagonal n)
      fun ω hω ↦ by simpa using hω]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← card_countHeads_eq, ← card_countHeads_eq, ← card_product, filter_filter]
  congr 1
  ext ω
  have := mem_antidiagonal.1 hp
  simp only [a, b, mem_filter, mem_univ, true_and, mem_product, Prod.ext_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨h₁, h₂⟩
    exact ⟨by rw [h₁, h₂, this], h₁, h₂⟩

/-- (1) (ス) 別解（ヴァンデルモンドの畳み込み）：M₅ = Σ_{k=0}^5 ₅Cₖ ₅C₅₋ₖ = ₁₀C₅ = 252。 -/
theorem M_five : M 5 = 252 := by
  rw [M_eq]
  rfl

end Alt.Vandermonde

namespace Alt.Stirling

/-- sₙ = n!/(√(2n)(n/e)ⁿ) とおくと，n ≥ 1 のとき，n! M_n / nⁿ = (2n)!/(n! nⁿ) より，
(1/n) log(n! M_n / nⁿ) = (log s₂ₙ - log sₙ + (log 2)/2)/n + (2 log 2 - 1)。 -/
theorem log_div_eq {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) * Real.log (n.factorial * M n / (n : ℝ) ^ n) =
      (Real.log (Stirling.stirlingSeq (2 * n)) - Real.log (Stirling.stirlingSeq n) +
        Real.log 2 / 2) / n + (2 * Real.log 2 - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hf₂ : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast (2 * n).factorial_pos
  have hM : (n.factorial * M n : ℝ) = (2 * n).factorial / n.factorial := by
    rw [eq_div_iff hf.ne', M_eq]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by lia)
    rw [show 2 * n - n = n by lia] at this
    rw [← this]
    push_cast
    ring
  rw [hM, Real.log_div (by positivity) (by positivity), Real.log_div hf₂.ne' hf.ne', Real.log_pow,
    Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula]
  push_cast
  rw [Real.log_div (by positivity) (Real.exp_ne_zero 1),
    Real.log_div hn'.ne' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero hn'.ne']
  field_simp
  ring

/-- (1) (セ) 別解（スターリングの公式）：sₙ → √π から，n → ∞ のとき
(1/n) log(n! M_n / nⁿ) → 2 log 2 - 1。 -/
theorem tendsto_log_factorial_mul_M_div :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * Real.log (n.factorial * M n / (n : ℝ) ^ n)) atTop
      (𝓝 (2 * Real.log 2 - 1)) := by
  -- log s₂ₙ - log sₙ + (log 2)/2 は収束するので，n で割ると 0 に収束する
  have hs : Tendsto (fun n ↦ Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log √Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have hs₂ := hs.comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)
  have h := (((hs₂.sub hs).add_const (Real.log 2 / 2)).div_atTop
    tendsto_natCast_atTop_atTop).add_const (2 * Real.log 2 - 1)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (log_div_eq hn).symm

end Alt.Stirling

namespace Alt.PerToss

/-- はじめの各回に，裏なら 1/2，表なら続けて投げる1回が裏となる確率も合わせた 1/2 · 1/2 を割り当てる。 -/
theorem pow_eq_prod {n : ℕ} (ω : Fin n → Coin) :
    (1 / 2 : ℚ) ^ (n + (countHeads ω + 1)) =
      1 / 2 * ∏ i, (1 / 2 * if ω i = .heads then 1 / 2 else 1) := by
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const, prod_const_one, card_univ,
    Fintype.card_fin, countHeads]
  ring

/-- P(D) = (1/2)(1/2 + 1/2 · 1/2)ⁿ = (1/2)(3/4)ⁿ：はじめの各回について裏と表の割り当てを足し，最後に
必ず投げる1回が裏となる確率 1/2 をかける。 -/
theorem prob₂_D (n : ℕ) : prob₂ n D = 1 / 2 * (3 / 4) ^ n := by
  have h (ω : Fin n → Coin) : (∑ τ : Fin (countHeads ω + 1) → Coin,
      if countHeads τ = 0 then weight ⟨ω, τ⟩ else 0) =
      1 / 2 * ∏ i, (1 / 2 * if ω i = .heads then 1 / 2 else 1) := by
    rw [← sum_filter, sum_weight_countHeads_eq_zero, pow_eq_prod]
  have hu : (univ : Finset Coin) = {.heads, .tails} := rfl
  rw [prob₂, sum_filter, Fintype.sum_sigma]
  refine (sum_congr rfl fun ω _ ↦ h ω).trans ?_
  rw [← mul_sum,
    ← Fintype.prod_sum fun (_ : Fin n) x ↦ (1 / 2 * if x = Coin.heads then 1 / 2 else 1 : ℚ),
    prod_const, card_univ, Fintype.card_fin, hu, sum_pair (by decide)]
  norm_num

/-- (2) 別解（はじめの各回ごとの確率の積）：表が出るたびに続けて投げる回数が1回増えるので，
続けて投げる回をはじめの各回に割り当てると P(D) = (1/2)(3/4)ⁿ となり，c の値で場合分けしなくてよい。 -/
theorem part2 :
    prob₂ 4 D = 81 / 512 ∧
      ∀ n : ℕ, 1 ≤ n → prob₂ n (fun ω ↦ C ω ∧ D ω) / prob₂ n D = (2 / 3) ^ n := by
  refine ⟨by rw [prob₂_D]; norm_num, fun n _ ↦ ?_⟩
  rw [prob₂_C_and_D, prob₂_D, pow_succ', mul_div_mul_left _ _ (by norm_num), ← div_pow]
  norm_num

end Alt.PerToss

end NyushiMath.Keio.Y2026.SciEng.Problem03
