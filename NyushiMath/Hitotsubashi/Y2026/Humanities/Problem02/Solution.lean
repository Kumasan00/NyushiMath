module

public import Mathlib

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

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem02
