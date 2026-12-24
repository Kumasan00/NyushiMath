module

public import Mathlib
import NyushiMath.Lib.Trigonometric

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem03

open scoped Real

/-- 二次方程式 x² - x + 1 = 0 の（複素数の範囲での）解の全体が α，β である。 -/
def IsSolutions (α β : ℂ) : Prop := {x : ℂ | x ^ 2 - x + 1 = 0} = {α, β}

/-- 数列 {a_n}：a_n = αⁿ + βⁿ（n = 1, 2, 3, …）。 -/
def a (α β : ℂ) (n : ℕ) : ℂ := α ^ n + β ^ n

/-- (3) の対象：数列 {a_n}（n ≧ 1）がとる値の全体。 -/
def values (α β : ℂ) : Set ℂ := {z | ∃ n, 1 ≤ n ∧ a α β n = z}

/-- x² - x + 1 = 0 の解の全体となる α，β は存在する。 -/
theorem exists_isSolutions : ∃ α β, IsSolutions α β := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨(1 + (√3 : ℝ) * Complex.I) / 2, (1 - (√3 : ℝ) * Complex.I) / 2, ?_⟩
  ext x
  have key : x ^ 2 - x + 1 = (x - (1 + (√3 : ℝ) * Complex.I) / 2) *
      (x - (1 - (√3 : ℝ) * Complex.I) / 2) := by
    linear_combination -(1 / 4 : ℂ) * h3 + ((√3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, key, mul_eq_zero,
    sub_eq_zero]

/-- 解と係数の関係：α + β = 1，αβ = 1。 -/
theorem add_eq_one_and_mul_eq_one {α β : ℂ} (h : IsSolutions α β) : α + β = 1 ∧ α * β = 1 := by
  have hα : α ^ 2 - α + 1 = 0 := h.symm.subset (Set.mem_insert α {β})
  -- 1 - α も解で，α とは異なるから β に等しい
  have h1 : 1 - α ∈ ({α, β} : Set ℂ) := h.subset (show (1 - α) ^ 2 - (1 - α) + 1 = 0 by
    linear_combination hα)
  have hβ : 1 - α = β := by
    refine h1.resolve_left fun h2 ↦ ?_
    have : (3 : ℂ) = 0 := by linear_combination 4 * hα + (2 * α - 1) * h2
    norm_num at this
  constructor
  · linear_combination -hβ
  · linear_combination -α * hβ - hα

/-- (1) a₁ = 1，a₂ = -1。 -/
theorem part1 {α β : ℂ} (h : IsSolutions α β) : a α β 1 = 1 ∧ a α β 2 = -1 := by
  obtain ⟨hs, hp⟩ := add_eq_one_and_mul_eq_one h
  unfold a
  constructor
  · linear_combination hs
  · linear_combination (α + β + 1) * hs - 2 * hp

/-- (2) a_{n+2} = a_{n+1} - a_n。 -/
theorem part2 {α β : ℂ} (h : IsSolutions α β) (n : ℕ) (_hn : 1 ≤ n) :
    a α β (n + 2) = a α β (n + 1) - a α β n := by
  obtain ⟨hs, hp⟩ := add_eq_one_and_mul_eq_one h
  unfold a
  linear_combination (α ^ (n + 1) + β ^ (n + 1)) * hs - (α ^ n + β ^ n) * hp

/-- 漸化式をくり返し使うと a₃ = -2，a₄ = -1，a₅ = 1，a₆ = 2。 -/
theorem a_three_to_six {α β : ℂ} (h : IsSolutions α β) :
    a α β 3 = -2 ∧ a α β 4 = -1 ∧ a α β 5 = 1 ∧ a α β 6 = 2 := by
  obtain ⟨h1, h2⟩ := part1 h
  have h3 : a α β 3 = -2 := by rw [part2 h 1 le_rfl, h1, h2]; norm_num
  have h4 : a α β 4 = -1 := by rw [part2 h 2 (by norm_num), h2, h3]; norm_num
  have h5 : a α β 5 = 1 := by rw [part2 h 3 (by norm_num), h3, h4]; norm_num
  have h6 : a α β 6 = 2 := by rw [part2 h 4 (by norm_num), h4, h5]; norm_num
  exact ⟨h3, h4, h5, h6⟩

/-- 数列 {a_n} は周期 6 をもつ：a_{n+6} = a_n。 -/
theorem a_add_six {α β : ℂ} (h : IsSolutions α β) (n : ℕ) (hn : 1 ≤ n) :
    a α β (n + 6) = a α β n := by
  linear_combination part2 h (n + 4) (by lia) + part2 h (n + 3) (by lia) -
    part2 h (n + 1) (by lia) - part2 h n hn

/-- 数列 {a_n} は 1，-1，-2，-1，1，2 をこの順にくり返す。 -/
theorem a_cycle {α β : ℂ} (h : IsSolutions α β) (n : ℕ) (hn : 1 ≤ n) :
    (n % 6 = 1 ∧ a α β n = 1) ∨ (n % 6 = 2 ∧ a α β n = -1) ∨ (n % 6 = 3 ∧ a α β n = -2) ∨
      (n % 6 = 4 ∧ a α β n = -1) ∨ (n % 6 = 5 ∧ a α β n = 1) ∨ (n % 6 = 0 ∧ a α β n = 2) := by
  obtain ⟨h1, h2⟩ := part1 h
  obtain ⟨h3, h4, h5, h6⟩ := a_three_to_six h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain hn6 | ⟨m, hm, rfl⟩ : n ≤ 6 ∨ ∃ m, 1 ≤ m ∧ n = m + 6 := by
      by_cases hn6 : n ≤ 6
      · exact .inl hn6
      · exact .inr ⟨n - 6, by lia, by lia⟩
    · interval_cases n <;> simp [h1, h2, h3, h4, h5, h6]
    · rw [a_add_six h m hm, Nat.add_mod_right]
      exact ih m (by lia) hm

/-- (3) 数列 {a_n} がとる値は -2，-1，1，2 である。 -/
theorem part3 {α β : ℂ} (h : IsSolutions α β) : values α β = {-2, -1, 1, 2} := by
  obtain ⟨h1, h2⟩ := part1 h
  obtain ⟨h3, -, -, h6⟩ := a_three_to_six h
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have := a_cycle h n hn
    tauto
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨3, by norm_num, h3⟩, ⟨2, by norm_num, h2⟩, ⟨1, le_rfl, h1⟩, ⟨6, by norm_num, h6⟩]

/-- (3) で求めた値を実数の集合とみると {-2，-1，1，2} である。 -/
theorem real_values_eq {α β : ℂ} (h : IsSolutions α β) :
    {x : ℝ | (x : ℂ) ∈ values α β} = {-2, -1, 1, 2} := by
  ext x
  rw [part3 h]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_cast

/-- (4) (3) で求めた値（すべて実数）の最大値は 2 で，n が 6 の倍数のときにとる。最小値は -2 で，
n を 6 で割った余りが 3 のときにとる。 -/
theorem part4 {α β : ℂ} (h : IsSolutions α β) :
    (IsGreatest {x : ℝ | (x : ℂ) ∈ values α β} 2 ∧ ∀ n, 1 ≤ n → (a α β n = 2 ↔ 6 ∣ n)) ∧
      IsLeast {x : ℝ | (x : ℂ) ∈ values α β} (-2) ∧
        ∀ n, 1 ≤ n → (a α β n = -2 ↔ n % 6 = 3) := by
  rw [real_values_eq h]
  refine ⟨⟨⟨by simp, ?_⟩, fun n hn ↦ ?_⟩, ⟨by simp, ?_⟩, fun n hn ↦ ?_⟩
  · rintro x (rfl | rfl | rfl | rfl) <;> norm_num
  · rcases a_cycle h n hn with ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ <;>
      rw [ha, Nat.dvd_iff_mod_eq_zero, hr] <;> norm_num
  · rintro x (rfl | rfl | rfl | rfl) <;> norm_num
  · rcases a_cycle h n hn with ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ | ⟨hr, ha⟩ <;>
      rw [ha, hr] <;> norm_num

namespace Alt.RootRelation

/-- 解 x は x² = x - 1 をみたすから，x³ = -1 である。 -/
theorem pow_three {x : ℂ} (hx : x ^ 2 - x + 1 = 0) : x ^ 3 = -1 := by
  linear_combination (x + 1) * hx

/-- (2) 別解（解の関係式 α² = α - 1）：a_{n+2} = a_{n+1} - a_n。 -/
theorem part2 {α β : ℂ} (h : IsSolutions α β) (n : ℕ) (_hn : 1 ≤ n) :
    a α β (n + 2) = a α β (n + 1) - a α β n := by
  have hα : α ^ 2 - α + 1 = 0 := h.symm.subset (Set.mem_insert α {β})
  have hβ : β ^ 2 - β + 1 = 0 := h.symm.subset (Set.mem_insert_of_mem α rfl)
  unfold a
  linear_combination α ^ n * hα + β ^ n * hβ

/-- α³ = β³ = -1 より，a_{3q+r} = (-1)^q a_r。 -/
theorem a_three_mul_add {α β : ℂ} (h : IsSolutions α β) (q r : ℕ) :
    a α β (3 * q + r) = (-1) ^ q * a α β r := by
  have hα : α ^ 2 - α + 1 = 0 := h.symm.subset (Set.mem_insert α {β})
  have hβ : β ^ 2 - β + 1 = 0 := h.symm.subset (Set.mem_insert_of_mem α rfl)
  unfold a
  rw [pow_add, pow_add, pow_mul, pow_mul, pow_three hα, pow_three hβ]
  ring

/-- (3) 別解（α³ = β³ = -1 の利用）：数列 {a_n} がとる値は -2，-1，1，2 である。 -/
theorem part3 {α β : ℂ} (h : IsSolutions α β) : values α β = {-2, -1, 1, 2} := by
  have h0 : a α β 0 = 2 := by unfold a; norm_num
  obtain ⟨h1, h2⟩ := part1 h
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, -, rfl⟩
    -- n を 3 で割った余りで分ける
    rw [← Nat.div_add_mod n 3, a_three_mul_add h]
    have hr : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    interval_cases n % 3 <;> rcases neg_one_pow_eq_or ℂ (n / 3) with hq | hq <;>
      simp [hq, h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨3, by norm_num, by rw [a_three_mul_add h 1 0, h0]; norm_num⟩
    · exact ⟨2, by norm_num, h2⟩
    · exact ⟨1, le_rfl, h1⟩
    · exact ⟨6, by norm_num, by rw [a_three_mul_add h 2 0, h0]; norm_num⟩

end Alt.RootRelation

namespace Alt.Polar

/-- 解を極形式で表すと α，β は cos(π/3) ± i sin(π/3) である。 -/
theorem eq_polar {α β : ℂ} (h : IsSolutions α β) :
    (α = Complex.cos (π / 3 : ℝ) + Complex.sin (π / 3 : ℝ) * Complex.I ∧
      β = Complex.cos (-(π / 3) : ℝ) + Complex.sin (-(π / 3) : ℝ) * Complex.I) ∨
    (β = Complex.cos (π / 3 : ℝ) + Complex.sin (π / 3 : ℝ) * Complex.I ∧
      α = Complex.cos (-(π / 3) : ℝ) + Complex.sin (-(π / 3) : ℝ) * Complex.I) := by
  obtain ⟨hs, -⟩ := add_eq_one_and_mul_eq_one h
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hz : (1 / 2 + (√3 : ℝ) / 2 * Complex.I : ℂ) ∈ ({α, β} : Set ℂ) := h.subset <| by
    change (1 / 2 + (√3 : ℝ) / 2 * Complex.I : ℂ) ^ 2 - (1 / 2 + (√3 : ℝ) / 2 * Complex.I) + 1 = 0
    linear_combination -(1 / 4 : ℂ) * h3 + ((√3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I_sq
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  rcases hz with hz | (hz : _ = β)
  · exact .inl ⟨hz.symm, by linear_combination hs + hz⟩
  · exact .inr ⟨hz.symm, by linear_combination hs + hz⟩

/-- ド・モアブルの定理より a_n = 2cos(nπ/3)。 -/
theorem a_eq_two_mul_cos {α β : ℂ} (h : IsSolutions α β) (n : ℕ) :
    a α β n = (2 * Real.cos (n * (π / 3)) : ℝ) := by
  have key : a α β n = (Complex.cos (π / 3 : ℝ) + Complex.sin (π / 3 : ℝ) * Complex.I) ^ n +
      (Complex.cos (-(π / 3) : ℝ) + Complex.sin (-(π / 3) : ℝ) * Complex.I) ^ n := by
    rcases eq_polar h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [a, h1, h2]
    · rw [a, h1, h2, add_comm]
  rw [key, Complex.cos_add_sin_mul_I_pow, Complex.cos_add_sin_mul_I_pow]
  push_cast
  rw [mul_neg, Complex.cos_neg, Complex.sin_neg]
  ring

/-- (1) 別解（極形式）：a₁ = 1，a₂ = -1。 -/
theorem part1 {α β : ℂ} (h : IsSolutions α β) : a α β 1 = 1 ∧ a α β 2 = -1 := by
  rw [a_eq_two_mul_cos h, a_eq_two_mul_cos h]
  constructor
  · rw [Nat.cast_one, one_mul, Real.cos_pi_div_three]
    norm_num
  · rw [show ((2 : ℕ) : ℝ) * (π / 3) = 2 * π / 3 by push_cast; ring,
      NyushiMath.cos_two_pi_div_three]
    norm_num

/-- cos(nπ/3) = 1 となるのは n が 6 の倍数のときである。 -/
theorem cos_eq_one_iff (n : ℕ) : Real.cos (n * (π / 3)) = 1 ↔ 6 ∣ n := by
  rw [Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have : (n : ℝ) = 6 * k := mul_right_cancel₀ Real.pi_ne_zero (by linear_combination -3 * hk)
    have : (n : ℤ) = 6 * k := by exact_mod_cast this
    lia
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- cos(nπ/3) = -1 となるのは n を 6 で割った余りが 3 のときである。 -/
theorem cos_eq_neg_one_iff (n : ℕ) : Real.cos (n * (π / 3)) = -1 ↔ n % 6 = 3 := by
  rw [Real.cos_eq_neg_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have : (n : ℝ) = 6 * k + 3 :=
      mul_right_cancel₀ Real.pi_ne_zero (by linear_combination -3 * hk)
    have : (n : ℤ) = 6 * k + 3 := by exact_mod_cast this
    lia
  · intro hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by lia⟩
    exact ⟨k, by push_cast; ring⟩

/-- (4) 別解（極形式，-1 ≦ cos(nπ/3) ≦ 1 の利用）：(3) で求めた値（すべて実数）の最大値は 2 で，
n が 6 の倍数のときにとる。最小値は -2 で，n を 6 で割った余りが 3 のときにとる。 -/
theorem part4 {α β : ℂ} (h : IsSolutions α β) :
    (IsGreatest {x : ℝ | (x : ℂ) ∈ values α β} 2 ∧ ∀ n, 1 ≤ n → (a α β n = 2 ↔ 6 ∣ n)) ∧
      IsLeast {x : ℝ | (x : ℂ) ∈ values α β} (-2) ∧
        ∀ n, 1 ≤ n → (a α β n = -2 ↔ n % 6 = 3) := by
  have hmax (n : ℕ) : a α β n = 2 ↔ 6 ∣ n := by
    rw [a_eq_two_mul_cos h, ← cos_eq_one_iff]
    norm_cast
    constructor <;> intro _ <;> linarith
  have hmin (n : ℕ) : a α β n = -2 ↔ n % 6 = 3 := by
    rw [a_eq_two_mul_cos h, ← cos_eq_neg_one_iff]
    norm_cast
    constructor <;> intro _ <;> push_cast at * <;> linarith
  refine ⟨⟨⟨⟨6, by norm_num, ?_⟩, ?_⟩, fun n _ ↦ hmax n⟩, ⟨⟨3, by norm_num, ?_⟩, ?_⟩,
    fun n _ ↦ hmin n⟩
  · exact_mod_cast (hmax 6).2 (dvd_refl 6)
  · rintro x ⟨n, -, hx⟩
    rw [a_eq_two_mul_cos h, Complex.ofReal_inj] at hx
    linarith [Real.cos_le_one (n * (π / 3))]
  · exact_mod_cast (hmin 3).2 rfl
  · rintro x ⟨n, -, hx⟩
    rw [a_eq_two_mul_cos h, Complex.ofReal_inj] at hx
    linarith [Real.neg_one_le_cos (n * (π / 3))]

end Alt.Polar

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem03
