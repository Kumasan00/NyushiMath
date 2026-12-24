module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 早稲田大学 2026年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Commerce/Problem02/README.md)

数列 {aₙ} を `a : ℕ → ℝ` の `a 1`，`a 2`，`a 3`，… で表す（`a 0` は使わない）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Commerce.Problem02

/-- 数列の条件：整数 c を初項とし，n²aₙ₊₁ = (n + 1)²aₙ - 26n(n + 1)（n = 1, 2, 3, …）。 -/
def IsSeq (c : ℤ) (a : ℕ → ℝ) : Prop :=
  a 1 = c ∧ ∀ n : ℕ, 1 ≤ n → n ^ 2 * a (n + 1) = (n + 1) ^ 2 * a n - 26 * n * (n + 1)

/-- 漸化式の両辺を n²(n + 1)² で割ると，
aₙ₊₁/(n + 1)² - aₙ/n² = -26/(n(n + 1)) = 26/(n + 1) - 26/n。 -/
theorem div_sq_succ_sub {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 - a n / (n : ℝ) ^ 2 =
      26 / ((n + 1 : ℕ) : ℝ) - 26 / (n : ℝ) := by
  have h := ha.2 n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination h

/-- (1) 一般項は aₙ = (c - 26)n² + 26n。 -/
theorem part1 {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (c - 26) * n ^ 2 + 26 * n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- aₙ/n² = a₁ + Σ (26/(k + 1) - 26/k) = c + 26/n - 26。
  have h := NyushiMath.eq_add_sum_of_succ_sub (a := fun k ↦ a k / (k : ℝ) ^ 2)
    (fun k hk ↦ div_sq_succ_sub ha hk) hn
  rw [Finset.sum_Ico_sub (fun k : ℕ ↦ 26 / (k : ℝ)) hn] at h
  simp only [ha.1, Nat.cast_one, one_pow, div_one] at h
  field_simp at h
  linear_combination h

/-- 最大の項が存在すれば c ≦ 25（c ≧ 26 ならば aₙ ≧ 26n で，a₃ ≧ 78 > 56）。 -/
theorem le_of_isGreatest {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a)
    (h : IsGreatest {x | ∃ n, 1 ≤ n ∧ x = a n} 56) : c ≤ 25 := by
  by_contra! hc
  have hc' : (26 : ℝ) ≤ c := by exact_mod_cast hc
  have h3 : a 3 ≤ 56 := h.2 ⟨3, by norm_num, rfl⟩
  rw [part1 ha (by norm_num)] at h3
  push_cast at h3
  linarith

/-- aₙ = 56 となる n があれば，(26 - c)n² - 26n + 56 = 0 が実数解をもつから，判別式より
13² - 56(26 - c) ≧ 0，すなわち c ≧ 23。 -/
theorem ge_of_eq {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) {n : ℕ} (hn : 1 ≤ n) (h : 56 = a n) :
    23 ≤ c := by
  rw [part1 ha hn] at h
  have hD : 0 ≤ discrim (26 - c : ℝ) (-26) 56 := by
    rw [discrim_eq_sq_of_quadratic_eq_zero (x := (n : ℝ)) (by linear_combination h)]
    positivity
  have hD' : (0 : ℝ) ≤ 13 ^ 2 - 56 * (26 - c) := by
    unfold discrim at hD
    linarith
  have : (0 : ℤ) ≤ 13 ^ 2 - 56 * (26 - c) := by exact_mod_cast hD'
  omega

/-- c = 23 のとき，最大の項は a₄ = 56（56 - aₙ = (n - 4)(3n - 14) は n ≦ 4 でも n ≧ 5 でも
0 以上）。 -/
theorem isGreatest_of_eq {a : ℕ → ℝ} (ha : IsSeq 23 a) :
    IsGreatest {x | ∃ n, 1 ≤ n ∧ x = a n} 56 := by
  refine ⟨⟨4, by norm_num, by rw [part1 ha (by norm_num)]; norm_num⟩, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [part1 ha hn]
  push_cast
  rcases Nat.lt_or_ge 4 n with h | h
  · have h' : (5 : ℝ) ≤ n := by exact_mod_cast h
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 4) (by linarith : (0 : ℝ) ≤ 3 * n - 14)]
  · have h' : (n : ℝ) ≤ 4 := by exact_mod_cast h
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - n) (by linarith : (0 : ℝ) ≤ 14 - 3 * n)]

/-- (2) 最大の項が 56 であるのは c = 23 のとき。 -/
theorem part2 {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) :
    IsGreatest {x | ∃ n, 1 ≤ n ∧ x = a n} 56 ↔ c = 23 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact isGreatest_of_eq ha⟩
  have hc := le_of_isGreatest ha h
  obtain ⟨n, hn, han⟩ := h.1
  have hc' := ge_of_eq ha hn han
  -- c = 24 ならば a₆ = 84，c = 25 ならば a₁₃ = 169 で，どちらも 56 より大きい。
  have h6 : a 6 ≤ 56 := h.2 ⟨6, by norm_num, rfl⟩
  have h13 : a 13 ≤ 56 := h.2 ⟨13, by norm_num, rfl⟩
  rw [part1 ha (by norm_num)] at h6 h13
  obtain rfl | rfl | rfl : c = 23 ∨ c = 24 ∨ c = 25 := by omega
  · rfl
  · norm_num at h6
  · norm_num at h13

namespace Alt.Invariant

/-- bₙ = aₙ/n² - 26/n とおくと，bₙ₊₁ = bₙ。 -/
theorem invariant_succ {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 - 26 / ((n + 1 : ℕ) : ℝ) = a n / (n : ℝ) ^ 2 - 26 / n := by
  linear_combination div_sq_succ_sub ha hn

/-- (1) 別解（一定な数列を作る）：一般項は aₙ = (c - 26)n² + 26n。 -/
theorem part1 {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (c - 26) * n ^ 2 + 26 * n := by
  -- bₙ = b₁ = c - 26。
  have hb : a n / (n : ℝ) ^ 2 - 26 / n = c - 26 := by
    induction n, hn using Nat.le_induction with
    | base => simp [ha.1]
    | succ n hn ih => rw [invariant_succ ha hn, ih]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp at hb
  linear_combination hb

end Alt.Invariant

namespace Alt.Divisor

/-- aₙ = 56 ならば，n((c - 26)n + 26) = 56 だから n は 56 の約数。c ≦ 25 のとき，
約数 1，2，4，7，8，14，28，56 を順に調べると，c が整数になるのは n = 4，c = 23 だけ。 -/
theorem eq_of_eq {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) (hc : c ≤ 25) {n : ℕ} (hn : 1 ≤ n)
    (h : 56 = a n) : c = 23 := by
  rw [Problem02.part1 ha hn] at h
  have hZ : (56 : ℤ) = n * ((c - 26) * n + 26) := by
    have : (56 : ℝ) = n * ((c - 26) * n + 26) := by linear_combination h
    exact_mod_cast this
  have hdvd : n ∣ 56 := by exact_mod_cast Dvd.intro _ hZ.symm
  have hmem : n ∈ ({1, 2, 4, 7, 8, 14, 28, 56} : Finset ℕ) := by
    rw [show ({1, 2, 4, 7, 8, 14, 28, 56} : Finset ℕ) = Nat.divisors 56 by decide]
    exact Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at hZ <;> omega

/-- (2) 別解（約数）：最大の項が 56 であるのは c = 23 のとき。 -/
theorem part2 {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) :
    IsGreatest {x | ∃ n, 1 ≤ n ∧ x = a n} 56 ↔ c = 23 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact isGreatest_of_eq ha⟩
  obtain ⟨n, hn, han⟩ := h.1
  exact eq_of_eq ha (le_of_isGreatest ha h) hn han

end Alt.Divisor

end NyushiMath.Waseda.Y2026.Commerce.Problem02
