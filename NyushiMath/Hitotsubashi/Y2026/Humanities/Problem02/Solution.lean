module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 一橋大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem02

/-- 数列 {aₙ} の初項と漸化式：a₁ = √2，a₂ = √5，a_{n+2} = a_{n+1} aₙ² (n = 1, 2, 3, …)。 -/
def SeqA (a : ℕ → ℝ) : Prop :=
  a 1 = Real.sqrt 2 ∧ a 2 = Real.sqrt 5 ∧ ∀ n ≥ 1, a (n + 2) = a (n + 1) * a n ^ 2

/-- 初項と漸化式を満たす数列が存在する。形式化で使わない第 0 項には 0 を置く。 -/
theorem exists_seqA : ∃ a, SeqA a := by
  let pair : ℕ → ℝ × ℝ := Nat.rec (Real.sqrt 2, Real.sqrt 5)
    (fun _ p ↦ (p.2, p.2 * p.1 ^ 2))
  let a : ℕ → ℝ
    | 0 => 0
    | n + 1 => (pair n).1
  refine ⟨a, rfl, rfl, ?_⟩
  rintro (_ | n) hn
  · omega
  · rfl

/-- a₁ = √2 > 1，a₂ = √5 > 1 で，aₙ, aₙ₊₁ > 1 ならば aₙ₊₂ = aₙ₊₁ aₙ² > 1。よって n ≥ 1 で aₙ > 1。 -/
theorem one_lt {a : ℕ → ℝ} (ha : SeqA a) {n : ℕ} (hn : 1 ≤ n) : 1 < a n := by
  obtain ⟨h1, h2, hrec⟩ := ha
  have key : ∀ n ≥ 1, 1 < a n ∧ 1 < a (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [h1, h2]
      exact ⟨Real.lt_sqrt (by norm_num) |>.2 (by norm_num),
        Real.lt_sqrt (by norm_num) |>.2 (by norm_num)⟩
    | succ n hn ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec n hn]
      have : 1 < a n ^ 2 := one_lt_pow₀ ih.1 (by norm_num)
      nlinarith [ih.1, ih.2]
  exact (key n hn).1

/-- n ≥ 1 で aₙ ≤ aₙ₊₁（a₁ < a₂ と，aₙ > 1 より aₙ₊₂ = aₙ₊₁ aₙ² > aₙ₊₁）。 -/
theorem le_succ {a : ℕ → ℝ} (ha : SeqA a) {n : ℕ} (hn : 1 ≤ n) : a n ≤ a (n + 1) := by
  obtain ⟨h1, h2, hrec⟩ := ha
  obtain rfl | hn' := eq_or_lt_of_le hn
  · rw [h1, h2]
    exact Real.sqrt_le_sqrt (by norm_num)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    rw [hrec m hm]
    have h₁ := one_lt ⟨h1, h2, hrec⟩ hm
    have h₂ := one_lt ⟨h1, h2, hrec⟩ (by omega : 1 ≤ m + 1)
    have : 1 < a m ^ 2 := one_lt_pow₀ h₁ (by norm_num)
    nlinarith

/-- 数列は n ≥ 1 で単調増加：1 ≤ m ≤ n ならば aₘ ≤ aₙ。 -/
theorem mono {a : ℕ → ℝ} (ha : SeqA a) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    a m ≤ a n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (le_succ ha (hm.trans hn))

/-- 2乗すると漸化式は aₙ₊₂² = aₙ₊₁² (aₙ²)² となる。 -/
theorem sq_rec {a : ℕ → ℝ} (ha : SeqA a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 2) ^ 2 = a (n + 1) ^ 2 * (a n ^ 2) ^ 2 := by
  rw [ha.2.2 n hn]
  ring

/-- aₙ² = 2·10ᵏ，aₙ₊₁² = 5·10ˡ ならば aₙ₊₂² = 5·10ˡ·(2·10ᵏ)² = 2·10^(l+2k+1)。 -/
theorem sq_rec_odd {a : ℕ → ℝ} (ha : SeqA a) {n k l : ℕ} (hn : 1 ≤ n)
    (hk : a n ^ 2 = 2 * 10 ^ k) (hl : a (n + 1) ^ 2 = 5 * 10 ^ l) :
    a (n + 2) ^ 2 = 2 * 10 ^ (l + 2 * k + 1) := by
  rw [sq_rec ha hn, hk, hl]
  ring

/-- aₙ² = 5·10ᵏ，aₙ₊₁² = 2·10ˡ ならば aₙ₊₂² = 2·10ˡ·(5·10ᵏ)² = 5·10^(l+2k+1)。 -/
theorem sq_rec_even {a : ℕ → ℝ} (ha : SeqA a) {n k l : ℕ} (hn : 1 ≤ n)
    (hk : a n ^ 2 = 5 * 10 ^ k) (hl : a (n + 1) ^ 2 = 2 * 10 ^ l) :
    a (n + 2) ^ 2 = 5 * 10 ^ (l + 2 * k + 1) := by
  rw [sq_rec ha hn, hk, hl]
  ring

/-- 順に計算すると a₁₄² = 5·10²⁷³⁰，a₁₅² = 2·10⁵⁴⁶¹。 -/
theorem sq_fourteen_fifteen {a : ℕ → ℝ} (ha : SeqA a) :
    a 14 ^ 2 = 5 * 10 ^ 2730 ∧ a 15 ^ 2 = 2 * 10 ^ 5461 := by
  have h1 : a 1 ^ 2 = 2 * 10 ^ 0 := by rw [ha.1]; norm_num
  have h2 : a 2 ^ 2 = 5 * 10 ^ 0 := by rw [ha.2.1]; norm_num
  have h3 := sq_rec_odd ha le_rfl h1 h2
  have h4 := sq_rec_even ha (by norm_num) h2 h3
  have h5 := sq_rec_odd ha (by norm_num) h3 h4
  have h6 := sq_rec_even ha (by norm_num) h4 h5
  have h7 := sq_rec_odd ha (by norm_num) h5 h6
  have h8 := sq_rec_even ha (by norm_num) h6 h7
  have h9 := sq_rec_odd ha (by norm_num) h7 h8
  have h10 := sq_rec_even ha (by norm_num) h8 h9
  have h11 := sq_rec_odd ha (by norm_num) h9 h10
  have h12 := sq_rec_even ha (by norm_num) h10 h11
  have h13 := sq_rec_odd ha (by norm_num) h11 h12
  have h14 := sq_rec_even ha (by norm_num) h12 h13
  have h15 := sq_rec_odd ha (by norm_num) h13 h14
  norm_num at h14 h15
  exact ⟨h14, h15⟩

/-- aₙ ≥ 10²⁰²⁶ となる最小の n は 15 である。 -/
theorem main (a : ℕ → ℝ) (ha : SeqA a) :
    IsLeast {n : ℕ | 1 ≤ n ∧ a n ≥ 10 ^ 2026} 15 := by
  obtain ⟨h14, h15⟩ := sq_fourteen_fifteen ha
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · -- (10²⁰²⁶)² = 10⁴⁰⁵² ≤ 10⁵⁴⁶¹ ≤ 2·10⁵⁴⁶¹ = a₁₅²
    have hpos : 0 ≤ a 15 := (zero_lt_one.trans (one_lt ha (by norm_num))).le
    refine le_of_pow_le_pow_left₀ two_ne_zero hpos ?_
    rw [h15, ← pow_mul]
    calc (10 : ℝ) ^ (2026 * 2) ≤ 10 ^ 5461 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ 2 * 10 ^ 5461 := le_mul_of_one_le_left (by positivity) (by norm_num)
  · rintro n ⟨hn, hge⟩
    by_contra hlt
    -- a₁₄² = 5·10²⁷³⁰ < 10²⁷³¹ ≤ 10⁴⁰⁵² = (10²⁰²⁶)² より a₁₄ < 10²⁰²⁶
    have hlt14 : a 14 < 10 ^ 2026 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [h14, ← pow_mul]
      calc (5 : ℝ) * 10 ^ 2730 < 10 * 10 ^ 2730 := by gcongr; norm_num
        _ = 10 ^ (2730 + 1) := (pow_succ' _ _).symm
        _ ≤ 10 ^ (2026 * 2) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (hge.trans (mono ha hn (by omega))) (not_le.2 hlt14)

namespace Alt.Log

/-- aₙ > 0 なので bₙ = log₁₀ aₙ がとれ，漸化式は bₙ₊₂ = bₙ₊₁ + 2bₙ (n ≥ 1) となる。 -/
theorem logb_rec {a : ℕ → ℝ} (ha : SeqA a) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 10 (a (n + 2)) = Real.logb 10 (a (n + 1)) + 2 * Real.logb 10 (a n) := by
  have h₀ : a n ≠ 0 := (zero_lt_one.trans (one_lt ha hn)).ne'
  have h₁ : a (n + 1) ≠ 0 := (zero_lt_one.trans (one_lt ha (by omega))).ne'
  rw [ha.2.2 n hn, Real.logb_mul h₁ (pow_ne_zero 2 h₀), Real.logb_pow]
  norm_num

/-- L = log₁₀ 2 とおくと b₁ = log₁₀ √2 = L/2。 -/
theorem logb_one {a : ℕ → ℝ} (ha : SeqA a) : Real.logb 10 (a 1) = Real.logb 10 2 / 2 := by
  rw [ha.1, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
  ring

/-- b₂ = log₁₀ √5 = (log₁₀ 10 - log₁₀ 2)/2 = (1 - L)/2。 -/
theorem logb_two {a : ℕ → ℝ} (ha : SeqA a) :
    Real.logb 10 (a 2) = (1 - Real.logb 10 2) / 2 := by
  rw [ha.2.1, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
    show (5 : ℝ) = 10 / 2 by norm_num, Real.logb_div (by norm_num) (by norm_num),
    Real.logb_self_eq_one (by norm_num)]
  ring

/-- 3項間漸化式 bₙ₊₂ = bₙ₊₁ + 2bₙ を特性方程式 t² = t + 2 の解 2, -1 で解くと
bₙ₊₁ = {2ⁿ + (3L - 1)(-1)ⁿ}/6 (n ≥ 0)。 -/
theorem logb_eq {a : ℕ → ℝ} (ha : SeqA a) (n : ℕ) :
    Real.logb 10 (a (n + 1)) = (2 ^ n + (3 * Real.logb 10 2 - 1) * (-1) ^ n) / 6 := by
  have h := NyushiMath.eq_of_add_two_eq (a := fun k ↦ Real.logb 10 (a (k + 1))) (p := 1)
    (q := 2) (α := 2) (β := -1) (by norm_num) (by norm_num) (by norm_num)
    (fun k ↦ by simpa using logb_rec ha (n := k + 1) (by omega)) n
  simp only [zero_add, logb_one ha, logb_two ha] at h
  rw [h]
  ring

/-- 0 < L より b₁₄ = (8193 - 3L)/6 < 8193/6 < 2026。 -/
theorem logb_fourteen_lt {a : ℕ → ℝ} (ha : SeqA a) : Real.logb 10 (a 14) < 2026 := by
  have hL : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
  rw [logb_eq ha 13]
  norm_num
  linarith

/-- 0 < L より b₁₅ = (16383 + 3L)/6 > 16383/6 > 2026。 -/
theorem lt_logb_fifteen {a : ℕ → ℝ} (ha : SeqA a) : 2026 < Real.logb 10 (a 15) := by
  have hL : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
  rw [logb_eq ha 14]
  norm_num
  linarith

/-- 別解（常用対数）：aₙ ≥ 10²⁰²⁶ となる最小の n は 15 である。 -/
theorem main (a : ℕ → ℝ) (ha : SeqA a) :
    IsLeast {n : ℕ | 1 ≤ n ∧ a n ≥ 10 ^ 2026} 15 := by
  have hpos : ∀ n, 1 ≤ n → 0 < a n := fun n hn ↦ zero_lt_one.trans (one_lt ha hn)
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · -- b₁₅ > 2026 より a₁₅ > 10²⁰²⁶
    have h := (Real.lt_logb_iff_rpow_lt (by norm_num) (hpos 15 (by norm_num))).1
      (lt_logb_fifteen ha)
    rw [show ((2026 : ℝ)) = ((2026 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h.le
  · rintro n ⟨hn, hge⟩
    by_contra hlt
    -- b₁₄ < 2026 より a₁₄ < 10²⁰²⁶
    have h := (Real.logb_lt_iff_lt_rpow (by norm_num) (hpos 14 (by norm_num))).1
      (logb_fourteen_lt ha)
    rw [show ((2026 : ℝ)) = ((2026 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact absurd (hge.trans (mono ha hn (by omega))) (not_le.2 h)

end Alt.Log

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem02
