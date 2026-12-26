module

public import Mathlib
import NyushiMath.Lib.Recurrence
import NyushiMath.Lib.Sum

/-!
# 大阪大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Humanities.Problem01

/-- 正の実数の列 {aₙ} の定義：a₁ = 1，a₂ = 2，a_{n+2} = 3ⁿ a_{n+1}² / aₙ (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < a n) ∧ a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n ≥ 1, a (n + 2) = 3 ^ n * a (n + 1) ^ 2 / a n

/-- 3 の指数の漸化式：ₙ₊₂C₃ + ₙC₃ = 2 · ₙ₊₁C₃ + n。 -/
theorem choose_three_rec (n : ℕ) :
    (n + 2).choose 3 + n.choose 3 = 2 * (n + 1).choose 3 + n := by
  have e1 : (n + 2).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 :=
    Nat.choose_succ_succ' (n + 1) 2
  have e2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
  have e3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
  rw [Nat.choose_one_right] at e2
  omega

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  -- aₙ = 2^{n-1} · 3^{ₙC₃} が条件を満たす（a₀ の値は条件に現れない）。
  refine ⟨fun n ↦ 2 ^ n / 2 * 3 ^ n.choose 3, fun n _ ↦ by positivity,
    by norm_num [Nat.choose_eq_zero_of_lt], by norm_num [Nat.choose_eq_zero_of_lt],
    fun n _ ↦ ?_⟩
  rw [eq_div_iff (by positivity)]
  have h3 : (3 : ℝ) ^ (n + 2).choose 3 * 3 ^ n.choose 3 =
      3 ^ n * (3 ^ (n + 1).choose 3) ^ 2 := by
    rw [← pow_add, choose_three_rec, ← pow_mul, ← pow_add]
    ring_nf
  linear_combination (2 : ℝ) ^ (n + 2) / 2 * 2 ^ n / 2 * h3

/-- bₙ = log₂ a_{n+1} - log₂ aₙ (n = 1, 2, 3, …)。 -/
noncomputable def b (a : ℕ → ℝ) (n : ℕ) : ℝ := Real.logb 2 (a (n + 1)) - Real.logb 2 (a n)

/-- 漸化式の両辺の log₂ をとると
log₂ a_{n+2} = n log₂ 3 + 2 log₂ a_{n+1} - log₂ aₙ。 -/
theorem logb_rec {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (a (n + 2)) =
      n * Real.logb 2 3 + 2 * Real.logb 2 (a (n + 1)) - Real.logb 2 (a n) := by
  obtain ⟨hpos, -, -, hrec⟩ := ha
  have h0 := hpos n hn
  have h1 := hpos (n + 1) (by omega)
  rw [hrec n hn, Real.logb_div (by positivity) h0.ne', Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_pow]
  ring

/-- {bₙ} の漸化式：b_{n+1} = bₙ + n log₂ 3。 -/
theorem b_succ {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a (n + 1) = b a n + n * Real.logb 2 3 := by
  unfold b
  rw [show n + 1 + 1 = n + 2 by ring, logb_rec ha hn]
  ring

/-- 初項：b₁ = log₂ 2 - log₂ 1 = 1。 -/
theorem b_one {a : ℕ → ℝ} (ha : Seq a) : b a 1 = 1 := by
  obtain ⟨-, h1, h2, -⟩ := ha
  simp [b, h1, h2]

open Finset

/-- 階差数列の公式：n ≥ 1 のとき bₙ = b₁ + Σ_{k=1}^{n-1} k log₂ 3。 -/
theorem b_eq_sum {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a n = b a 1 + ∑ k ∈ Ico 1 n, (k : ℝ) * Real.logb 2 3 :=
  NyushiMath.eq_add_sum_of_succ_sub (fun k hk ↦ by rw [b_succ ha hk]; ring) hn

/-- (1) bₙ = 1 + n(n - 1)/2 · log₂ 3。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a n = 1 + (n : ℝ) * (n - 1) / 2 * Real.logb 2 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [b_eq_sum ha hn, b_one ha, ← sum_mul, Ico_add_one_right_eq_Icc, NyushiMath.sum_Icc_id]
  push_cast
  ring

/-- 階差数列の公式：n ≥ 1 のとき log₂ aₙ = log₂ a₁ + Σ_{k=1}^{n-1} bₖ。 -/
theorem logb_eq_sum (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (a n) = Real.logb 2 (a 1) + ∑ k ∈ Ico 1 n, b a k :=
  NyushiMath.eq_add_sum_of_succ_sub (a := fun k ↦ Real.logb 2 (a k)) (fun _ _ ↦ rfl) hn

/-- 累乗の和：Σ_{k=1}^{n-1} k(k - 1) = Σk² - Σk = (n - 2)(n - 1)n/3。 -/
theorem sum_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Ico 1 n, (k : ℝ) * (k - 1) = (n - 2) * (n - 1) * n / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp_rw [Ico_add_one_right_eq_Icc, mul_sub, mul_one, ← sq, sum_sub_distrib,
    NyushiMath.sum_Icc_sq, NyushiMath.sum_Icc_id]
  push_cast
  ring

/-- log₂ aₙ = Σ_{k=1}^{n-1} {1 + k(k - 1)/2 · log₂ 3} = (n - 1) + n(n - 1)(n - 2)/6 · log₂ 3。 -/
theorem logb_a {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (a n) = (n - 1 : ℝ) + (n : ℝ) * (n - 1) * (n - 2) / 6 * Real.logb 2 3 := by
  rw [logb_eq_sum a hn, ha.2.1, Real.logb_one,
    sum_congr rfl fun k hk => part1 ha (mem_Ico.mp hk).1, sum_add_distrib, ← sum_mul,
    ← sum_div, sum_mul_sub_one hn, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]
  ring

/-- (2) aₙ = 2^{n-1} · 3^{n(n-1)(n-2)/6}。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ (n - 1) * (3 : ℝ) ^ ((n : ℝ) * (n - 1) * (n - 2) / 6) := by
  have hpos := ha.1 n hn
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos, logb_a ha hn,
    Real.rpow_add (by norm_num), mul_comm _ (Real.logb 2 3), Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), ← Real.rpow_natCast,
    Nat.cast_sub hn, Nat.cast_one]

namespace Alt.Induction

/-- (1) 別解（数学的帰納法）：bₙ = 1 + n(n - 1)/2 · log₂ 3。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a n = 1 + (n : ℝ) * (n - 1) / 2 * Real.logb 2 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp [b_one ha]
  | succ n hn ih =>
    rw [b_succ ha hn, ih]
    push_cast
    ring

/-- 漸化式 log₂ aₙ₊₁ = log₂ aₙ + bₙ と n についての帰納法により，
log₂ aₙ = (n - 1) + n(n - 1)(n - 2)/6 · log₂ 3。 -/
theorem logb_a {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (a n) = (n - 1 : ℝ) + (n : ℝ) * (n - 1) * (n - 2) / 6 * Real.logb 2 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp [ha.2.1]
  | succ n hn ih =>
    rw [show Real.logb 2 (a (n + 1)) = b a n + Real.logb 2 (a n) by unfold b; ring,
      part1 ha hn, ih]
    push_cast
    ring

/-- (2) 別解（数学的帰納法）：aₙ = 2^{n-1} · 3^{n(n-1)(n-2)/6}。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ (n - 1) * (3 : ℝ) ^ ((n : ℝ) * (n - 1) * (n - 2) / 6) := by
  have hpos := ha.1 n hn
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos, logb_a ha hn,
    Real.rpow_add (by norm_num), mul_comm _ (Real.logb 2 3), Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), ← Real.rpow_natCast,
    Nat.cast_sub hn, Nat.cast_one]

end Alt.Induction

namespace Alt.Telescoping

open Finset

/-- 累乗の和：k(k - 1) = {(k + 1)k(k - 1) - k(k - 1)(k - 2)}/3 と差の形にして，
Σ_{k=1}^{n-1} k(k - 1) = (n - 2)(n - 1)n/3。 -/
theorem sum_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Ico 1 n, (k : ℝ) * (k - 1) = (n - 2) * (n - 1) * n / 3 := by
  have := sum_Ico_sub (fun k : ℕ => ((k : ℝ) - 2) * (k - 1) * k / 3) hn
  rw [show ((1 : ℕ) : ℝ) = 1 by norm_num] at this
  rw [show (n - 2) * (n - 1) * n / 3 = ((n : ℝ) - 2) * (n - 1) * n / 3 -
      ((1 : ℝ) - 2) * (1 - 1) * 1 / 3 by ring, ← this]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- log₂ aₙ = Σ_{k=1}^{n-1} {1 + k(k - 1)/2 · log₂ 3} = (n - 1) + n(n - 1)(n - 2)/6 · log₂ 3。 -/
theorem logb_a {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (a n) = (n - 1 : ℝ) + (n : ℝ) * (n - 1) * (n - 2) / 6 * Real.logb 2 3 := by
  rw [logb_eq_sum a hn, ha.2.1, Real.logb_one,
    sum_congr rfl fun k hk => Problem01.part1 ha (mem_Ico.mp hk).1, sum_add_distrib, ← sum_mul,
    ← sum_div, sum_mul_sub_one hn, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hn, Nat.cast_one]
  ring

/-- (2) 別解（差の形の和）：aₙ = 2^{n-1} · 3^{n(n-1)(n-2)/6}。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ (n - 1) * (3 : ℝ) ^ ((n : ℝ) * (n - 1) * (n - 2) / 6) := by
  have hpos := ha.1 n hn
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos, logb_a ha hn,
    Real.rpow_add (by norm_num), mul_comm _ (Real.logb 2 3), Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), ← Real.rpow_natCast,
    Nat.cast_sub hn, Nat.cast_one]

end Alt.Telescoping

namespace Alt.PrimeExponents

/-- n ≥ 1 のとき aₙ = 2^{n-1} · 3^{ₙC₃}（2 と 3 の指数についての数学的帰納法）。 -/
theorem eq_pow_mul_pow {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ (n - 1) * 3 ^ n.choose 3 := by
  obtain ⟨-, h1, h2, hrec⟩ := ha
  have key : ∀ m, a (m + 1) = 2 ^ m * 3 ^ (m + 1).choose 3 ∧
      a (m + 2) = 2 ^ (m + 1) * 3 ^ (m + 2).choose 3 := by
    intro m
    induction m with
    | zero => simp [h1, h2, Nat.choose_eq_zero_of_lt]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec (m + 1) (by omega), ih.1, ih.2, div_eq_iff (by positivity)]
      have h3 : (3 : ℝ) ^ (m + 3).choose 3 * 3 ^ (m + 1).choose 3 =
          3 ^ (m + 1) * (3 ^ (m + 2).choose 3) ^ 2 := by
        rw [← pow_add, choose_three_rec (m + 1), ← pow_mul, ← pow_add]
        ring_nf
      rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
      linear_combination -(2 : ℝ) ^ (m + 2) * 2 ^ m * h3
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [(key m).1, Nat.add_sub_cancel]

/-- 3 の指数：ₙC₃ = n(n - 1)(n - 2)/6。 -/
theorem cast_choose_three (n : ℕ) : (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

/-- (2) 別解（2 と 3 の指数）：aₙ = 2^{n-1} · 3^{n(n-1)(n-2)/6}。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ (n - 1) * (3 : ℝ) ^ ((n : ℝ) * (n - 1) * (n - 2) / 6) := by
  rw [eq_pow_mul_pow ha hn, ← cast_choose_three, Real.rpow_natCast]

end Alt.PrimeExponents

end NyushiMath.Osaka.Y2026.Humanities.Problem01
