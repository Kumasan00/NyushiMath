module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem04

/-- 数列 a(1)，a(2)，a(3)，… の定義：a(1) = 2，
a(2n) = 3a(n) + 1，a(2n + 1) = 3a(n) + 2 (n = 1, 2, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 2 ∧ ∀ n ≥ 1, a (2 * n) = 3 * a n + 1 ∧ a (2 * n + 1) = 3 * a n + 2

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  -- m の 2 進法の各桁に 1 を足し，3 進法の桁として読んだ数を a(m) とする。
  refine ⟨fun m ↦ (Nat.ofDigits 3 ((Nat.digits 2 m).map (· + 1)) : ℕ), by norm_num, fun n hn ↦ ?_⟩
  have h₀ : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    simpa using Nat.digits_add 2 (by norm_num) 0 n (by norm_num) (Or.inr (by omega))
  have h₁ : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    simpa [add_comm] using Nat.digits_add 2 (by norm_num) 1 n (by norm_num) (Or.inl (by norm_num))
  simp only [h₀, h₁, List.map_cons, Nat.ofDigits_cons]
  push_cast
  constructor <;> ring

/-- (2) の条件：b₀，b₁，…，bₙ はそれぞれ 1 または 2 で，a(2ⁿ + 1) = ∑_{k=0}^{n} bₖ · 3ᵏ。 -/
def IsExpansion (a : ℕ → ℝ) (n : ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ k ≤ n, b k = 1 ∨ b k = 2) ∧ a (2 ^ n + 1) = ∑ k ∈ Finset.range (n + 1), b k * 3 ^ k

/-- (1) a(7) = 26，a(9) = 68。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : a 7 = 26 ∧ a 9 = 68 := by
  obtain ⟨h₁, h⟩ := ha
  have h₂ : a 2 = 7 := by linarith [(h 1 le_rfl).1]
  have h₃ : a 3 = 8 := by linarith [(h 1 le_rfl).2]
  have h₄ : a 4 = 22 := by linarith [(h 2 (by norm_num)).1]
  exact ⟨by linarith [(h 3 (by norm_num)).2], by linarith [(h 4 (by norm_num)).2]⟩

/-- 漸化式 a(2ᵐ⁺¹) = 3a(2ᵐ) + 1 をくり返し用いると，a(2ᵐ) = 2 · 3ᵐ + (3ᵐ⁻¹ + … + 3 + 1)。 -/
theorem a_two_pow {a : ℕ → ℝ} (ha : Seq a) (m : ℕ) :
    a (2 ^ m) = 2 * 3 ^ m + ∑ k ∈ Finset.range m, (3 : ℝ) ^ k := by
  induction m with
  | zero => simp [ha.1]
  | succ m ih =>
    rw [pow_succ', (ha.2 _ Nat.one_le_two_pow).1, ih, Finset.sum_range_succ', pow_succ]
    simp only [pow_succ, ← Finset.sum_mul]
    ring

/-- n ≧ 1 のとき a(2ⁿ + 1) = 3a(2ⁿ⁻¹) + 2 = 2 · 3ⁿ + (3ⁿ⁻¹ + … + 3) + 2。 -/
theorem a_two_pow_add_one {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a (2 ^ n + 1) = 2 * 3 ^ n + ∑ k ∈ Finset.range (n - 1), (3 : ℝ) ^ (k + 1) + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ', (ha.2 _ Nat.one_le_two_pow).2, a_two_pow ha, Nat.add_sub_cancel]
  simp only [pow_succ, ← Finset.sum_mul]
  ring

/-- b₀ = bₙ = 2，bₖ = 1（1 ≦ k ≦ n - 1）のとき，∑_{k=0}^{n} bₖ · 3ᵏ = 2 · 3ⁿ + (3ⁿ⁻¹ + … + 3) + 2。 -/
theorem sum_expansion {n : ℕ} (hn : 1 ≤ n) {b : ℕ → ℝ} (h₀ : b 0 = 2) (h₁ : b n = 2)
    (h : ∀ k, 1 ≤ k → k ≤ n - 1 → b k = 1) :
    ∑ k ∈ Finset.range (n + 1), b k * 3 ^ k =
      2 * 3 ^ n + ∑ k ∈ Finset.range (n - 1), (3 : ℝ) ^ (k + 1) + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmid : ∑ k ∈ Finset.range m, b (k + 1) * 3 ^ (k + 1) =
      ∑ k ∈ Finset.range m, (3 : ℝ) ^ (k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [h (k + 1) (by omega) (by have := Finset.mem_range.1 hk; omega), one_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hmid, h₀, h₁, Nat.add_sub_cancel]
  ring

/-- 各桁の差が 1 以下なら，下 n 桁の差は (3ⁿ - 1)/2 以下である：
|∑_{k=0}^{n-1} dₖ · 3ᵏ| ≦ 1 + 3 + … + 3ⁿ⁻¹ = (3ⁿ - 1)/2。 -/
theorem abs_sum_mul_three_pow_le {d : ℕ → ℝ} {n : ℕ} (hd : ∀ k < n, |d k| ≤ 1) :
    |∑ k ∈ Finset.range n, d k * 3 ^ k| ≤ (3 ^ n - 1) / 2 := by
  calc |∑ k ∈ Finset.range n, d k * 3 ^ k|
      ≤ ∑ k ∈ Finset.range n, |d k * 3 ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (3 : ℝ) ^ k := Finset.sum_le_sum fun k hk ↦ by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ k)]
        exact mul_le_of_le_one_left (by positivity) (hd k (Finset.mem_range.1 hk))
    _ = (3 ^ n - 1) / 2 := by rw [geom_sum_eq (by norm_num)]; norm_num

/-- 1 と 2 だけを桁に使う 3 進法の表し方は 1 通りである（最高位の桁から順に比較する）。 -/
theorem expansion_unique {b c : ℕ → ℝ} {n : ℕ} (hb : ∀ k ≤ n, b k = 1 ∨ b k = 2)
    (hc : ∀ k ≤ n, c k = 1 ∨ c k = 2)
    (h : ∑ k ∈ Finset.range (n + 1), b k * 3 ^ k = ∑ k ∈ Finset.range (n + 1), c k * 3 ^ k) :
    ∀ k ≤ n, b k = c k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa using h
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1)] at h
    have hd : ∀ k < n + 1, |b k - c k| ≤ 1 := fun k hk ↦ by
      rcases hb k (by omega) with h₁ | h₁ <;> rcases hc k (by omega) with h₂ | h₂ <;>
        norm_num [h₁, h₂]
    have hle := abs_le.1 (abs_sum_mul_three_pow_le hd)
    simp only [sub_mul, Finset.sum_sub_distrib] at hle
    have hpos : (0 : ℝ) < 3 ^ (n + 1) := by positivity
    -- 最高位の桁が異なると，最高位の差 3ⁿ⁺¹ を下の桁の差で打ち消せない。
    have htop : b (n + 1) = c (n + 1) := by
      rcases hb (n + 1) le_rfl with h₁ | h₁ <;> rcases hc (n + 1) le_rfl with h₂ | h₂ <;>
        rw [h₁, h₂] at h ⊢ <;> linarith [hle.1, hle.2]
    rw [htop] at h
    intro k hk
    rcases Nat.lt_or_ge n k with hk' | hk'
    · obtain rfl : k = n + 1 := by omega
      exact htop
    · exact ih (fun k hk ↦ hb k (by omega)) (fun k hk ↦ hc k (by omega)) (by linarith) k hk'

/-- a(2ⁿ + 1) = 2 · 3ⁿ + (3ⁿ⁻¹ + … + 3) + 2 と，条件の式の係数を比較する。 -/
theorem isExpansion_iff_of_eq {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : a (2 ^ n + 1) = 2 * 3 ^ n + ∑ k ∈ Finset.range (n - 1), (3 : ℝ) ^ (k + 1) + 2)
    (b : ℕ → ℝ) :
    IsExpansion a n b ↔ b 0 = 2 ∧ b n = 2 ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → b k = 1 := by
  constructor
  · rintro ⟨hb, hsum⟩
    let c : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then 2 else 1
    have hmid (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ n - 1) : c k = 1 := ite_eq_right (by omega)
    have hc : ∀ k ≤ n, c k = 1 ∨ c k = 2 := fun k _ ↦ by
      by_cases hk : k = 0 ∨ k = n
      · exact Or.inr (ite_eq_left hk)
      · exact Or.inl (ite_eq_right hk)
    have h := expansion_unique hb hc (by
      rw [← hsum, ha, sum_expansion hn (b := c) (by simp [c]) (by simp [c]) hmid])
    exact ⟨by simp [h 0 (by omega), c], by simp [h n le_rfl, c],
      fun k h₁ h₂ ↦ (h k (by omega)).trans (hmid k h₁ h₂)⟩
  · rintro ⟨h₀, h₁, h⟩
    refine ⟨fun k hk ↦ ?_, by rw [ha, sum_expansion hn h₀ h₁ h]⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · exact Or.inr h₀
    rcases hk.eq_or_lt with rfl | hk₁
    · exact Or.inr h₁
    · exact Or.inl (h k hk₀ (by omega))

/-- (2) 自然数 n に対して，a(2ⁿ + 1) を表す b₀，b₁，…，bₙ は
b₀ = bₙ = 2，bₖ = 1（1 ≦ k ≦ n - 1）に限り，これは実際に a(2ⁿ + 1) を表す。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℝ) :
    IsExpansion a n b ↔ b 0 = 2 ∧ b n = 2 ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → b k = 1 := by
  exact isExpansion_iff_of_eq hn (a_two_pow_add_one ha hn) b

/-- 2m 番目から 2l - 1 番目までの和を，偶数番目と奇数番目を組にして
∑_{k=m}^{l-1} {f(2k) + f(2k + 1)} とまとめる。 -/
theorem sum_Ico_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) {m l : ℕ} (hml : m ≤ l) :
    ∑ k ∈ Finset.Ico (2 * m) (2 * l), f k =
      ∑ k ∈ Finset.Ico m l, (f (2 * k) + f (2 * k + 1)) := by
  induction l, hml using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [Finset.sum_Ico_succ_top hl, ← ih, mul_add_one, ← add_assoc,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), add_assoc]

/-- 漸化式により ∑_{k=2m}^{2l-1} a(k) = ∑_{k=m}^{l-1} {6a(k) + 3} = 6∑_{k=m}^{l-1} a(k) + 3(l - m)
（1 ≦ m ≦ l）。 -/
theorem sum_a_two_mul {a : ℕ → ℝ} (ha : Seq a) {m l : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) :
    ∑ k ∈ Finset.Ico (2 * m) (2 * l), a k = 6 * ∑ k ∈ Finset.Ico m l, a k + 3 * (l - m) := by
  have h : ∀ k ∈ Finset.Ico m l, a (2 * k) + a (2 * k + 1) = 6 * a k + 3 := fun k hk ↦ by
    obtain ⟨h₁, h₂⟩ := ha.2 k (hm.trans (Finset.mem_Ico.1 hk).1)
    rw [h₁, h₂]
    ring
  rw [sum_Ico_two_mul a hml, Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hml]
  ring

/-- Tⱼ = a(2ʲ) + a(2ʲ + 1) + … + a(2ʲ⁺¹ - 1) とおくと Tⱼ₊₁ = 6Tⱼ + 3 · 2ʲ。 -/
theorem block_succ {a : ℕ → ℝ} (ha : Seq a) (j : ℕ) :
    ∑ k ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)), a k =
      6 * ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a k + 3 * 2 ^ j := by
  have h := sum_a_two_mul ha (Nat.one_le_two_pow (n := j))
    (Nat.pow_le_pow_right two_pos (Nat.le_add_right j 1))
  rw [← pow_succ', ← pow_succ'] at h
  rw [h]
  push_cast
  ring

/-- Tⱼ₊₁/2ʲ⁺¹ = 3 · Tⱼ/2ʲ + 3/2 と T₀ = a(1) = 2 から，Tⱼ = (11 · 6ʲ - 3 · 2ʲ)/4。 -/
theorem block_eq {a : ℕ → ℝ} (ha : Seq a) (j : ℕ) :
    ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a k = (11 * 6 ^ j - 3 * 2 ^ j) / 4 := by
  have h := NyushiMath.eq_of_succ_eq_mul_add
    (a := fun j ↦ (∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a k) / 2 ^ j)
    (p := 3) (q := 3 / 2) (by norm_num) (fun j ↦ by
      simp only [block_succ ha j]
      field_simp
      ring) j
  have h₀ : ∑ k ∈ Finset.Ico (2 ^ 0) (2 ^ (0 + 1)), a k = 2 := by simp [ha.1]
  simp only [h₀] at h
  rw [div_eq_iff (by positivity)] at h
  rw [h, show (6 : ℝ) = 3 * 2 by norm_num, mul_pow]
  ring

/-- 1 から 2ⁿ - 1 までの和を区切って ∑_{k=1}^{2ⁿ-1} a(k) = T₀ + T₁ + … + Tₙ₋₁。 -/
theorem sum_eq_sum_block (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ n), a k =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
      (Nat.pow_le_pow_right two_pos (Nat.le_succ n))]

/-- k が 1 から 2ⁿ - 1 まで動くことは 1 ≦ k < 2ⁿ と同じ。 -/
theorem Icc_eq_Ico (n : ℕ) : Finset.Icc 1 (2 ^ n - 1) = Finset.Ico 1 (2 ^ n) := by
  have := Nat.one_le_two_pow (n := n)
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- (3) 自然数 n に対して，∑_{k=1}^{2ⁿ-1} a(k) = (11 · 6ⁿ - 15 · 2ⁿ + 4)/20。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (_hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), a k = (11 * 6 ^ n - 15 * 2 ^ n + 4) / 20 := by
  rw [Icc_eq_Ico, sum_eq_sum_block, Finset.sum_congr rfl fun j _ ↦ block_eq ha j,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    geom_sum_eq (by norm_num), geom_sum_eq (by norm_num)]
  ring

namespace Alt.GeneralTerm

/-- a(2ⁿ⁺¹) = 3a(2ⁿ) + 1，a(1) = 2 を解くと a(2ⁿ) = (5 · 3ⁿ - 1)/2。 -/
theorem a_two_pow {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) : a (2 ^ n) = (5 * 3 ^ n - 1) / 2 := by
  have h := NyushiMath.eq_of_succ_eq_mul_add (a := fun n ↦ a (2 ^ n)) (p := 3) (q := 1)
    (by norm_num) (fun n ↦ by rw [pow_succ', (ha.2 _ Nat.one_le_two_pow).1]) n
  simp only [pow_zero, ha.1] at h
  rw [h]
  ring

/-- a(2ⁿ + 1) = a(2ⁿ) + 1 = (5 · 3ⁿ + 1)/2（n ≧ 1）。 -/
theorem a_two_pow_add_one {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a (2 ^ n + 1) = (5 * 3 ^ n + 1) / 2 := by
  have h : a (2 ^ n + 1) = a (2 ^ n) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨h₁, h₂⟩ := ha.2 (2 ^ m) Nat.one_le_two_pow
    rw [pow_succ', h₁, h₂]
    ring
  rw [h, a_two_pow ha]
  ring

/-- 等比数列の和の公式により (5 · 3ⁿ + 1)/2 = 2 · 3ⁿ + (3ⁿ⁻¹ + … + 3) + 2（n ≧ 1）。 -/
theorem eq_expansion {n : ℕ} (hn : 1 ≤ n) :
    (5 * 3 ^ n + 1) / 2 = 2 * 3 ^ n + ∑ k ∈ Finset.range (n - 1), (3 : ℝ) ^ (k + 1) + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, pow_succ, ← Finset.sum_mul]
  rw [geom_sum_eq (by norm_num)]
  ring

/-- (2) 別解（一般項）：a(2ⁿ + 1) = (5 · 3ⁿ + 1)/2 を求めてから 3 のべきの和に直すと，
b₀ = bₙ = 2，bₖ = 1（1 ≦ k ≦ n - 1）。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℝ) :
    IsExpansion a n b ↔ b 0 = 2 ∧ b n = 2 ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → b k = 1 := by
  exact isExpansion_iff_of_eq hn ((a_two_pow_add_one ha hn).trans (eq_expansion hn)) b

end Alt.GeneralTerm

namespace Alt.PartialSum

/-- Sₙ = ∑_{k=1}^{2ⁿ-1} a(k) とおくと，a(1) を除いて偶数番目と奇数番目を組にすることで
Sₙ₊₁ = 6Sₙ + 3 · 2ⁿ - 1。 -/
theorem sum_succ {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ (n + 1)), a k =
      6 * ∑ k ∈ Finset.Ico 1 (2 ^ n), a k + 3 * 2 ^ n - 1 := by
  have h := sum_a_two_mul ha le_rfl (Nat.one_le_two_pow (n := n))
  have h₁ : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
  rw [Finset.sum_eq_sum_Ico_succ_bot h₁, ha.1, pow_succ', show 1 + 1 = 2 * 1 from rfl, h]
  push_cast
  ring

/-- Sₙ₊₁/6ⁿ⁺¹ - Sₙ/6ⁿ = (1/2)(1/3)ⁿ - (1/6)(1/6)ⁿ。 -/
theorem sum_div_succ_sub {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) :
    (∑ k ∈ Finset.Ico 1 (2 ^ (n + 1)), a k) / 6 ^ (n + 1) -
      (∑ k ∈ Finset.Ico 1 (2 ^ n), a k) / 6 ^ n = 1 / 2 * (1 / 3) ^ n - 1 / 6 * (1 / 6) ^ n := by
  rw [sum_succ ha, one_div_pow, one_div_pow, show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, mul_pow]
  field_simp
  ring

/-- (3) 別解（和の漸化式）：和 Sₙ の漸化式 Sₙ₊₁ = 6Sₙ + 3 · 2ⁿ - 1 を立て，6ⁿ⁺¹ で割って
階差数列の公式を使うと，∑_{k=1}^{2ⁿ-1} a(k) = (11 · 6ⁿ - 15 · 2ⁿ + 4)/20。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), a k = (11 * 6 ^ n - 15 * 2 ^ n + 4) / 20 := by
  have h := NyushiMath.eq_add_sum_of_succ_sub (m := 1)
    (a := fun n ↦ (∑ k ∈ Finset.Ico 1 (2 ^ n), a k) / 6 ^ n) (fun k _ ↦ sum_div_succ_sub ha k) hn
  have h₁ : ∑ k ∈ Finset.Ico 1 (2 ^ 1), a k = 2 := by simp [ha.1]
  simp only [h₁] at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, geom_sum_Ico (by norm_num) hn,
    geom_sum_Ico (by norm_num) hn, div_eq_iff (by positivity)] at h
  rw [Icc_eq_Ico, h]
  simp only [one_div_pow, show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
  field_simp
  ring

end Alt.PartialSum

namespace Alt.Ternary

/-- a(k) の 3 進法表示：1 ≦ k < 2ⁿ のとき，a(k) の 3ⁱ の位は，k の 2 進法の 2ⁱ の位（0 か 1）に，
k が 2ⁱ の位をもつ（2ⁱ ≦ k）ならば 1 を足したものである。 -/
theorem a_eq_sum {a : ℕ → ℝ} (ha : Seq a) (n : ℕ) :
    ∀ k, 1 ≤ k → k < 2 ^ n → a k =
      ∑ i ∈ Finset.range n, (((k / 2 ^ i % 2 : ℕ) : ℝ) + if 2 ^ i ≤ k then 1 else 0) * 3 ^ i := by
  induction n with
  | zero => intro k h₁ h₂; omega
  | succ n ih =>
    intro k hk₁ hk₂
    -- k の 2ⁱ⁺¹ の位は，⌊k/2⌋ の 2ⁱ の位である。
    have hshift (i : ℕ) :
        (((k / 2 ^ (i + 1) % 2 : ℕ) : ℝ) + if 2 ^ (i + 1) ≤ k then 1 else 0) * 3 ^ (i + 1) =
          3 * ((((k / 2 / 2 ^ i % 2 : ℕ) : ℝ) + if 2 ^ i ≤ k / 2 then 1 else 0) * 3 ^ i) := by
      have hle : 2 ^ (i + 1) ≤ k ↔ 2 ^ i ≤ k / 2 := by
        rw [Nat.le_div_iff_mul_le two_pos, pow_succ]
      rw [pow_succ' 2 i, ← Nat.div_div_eq_div_mul, ← pow_succ' 2 i]
      simp only [hle]
      ring
    simp only [Finset.sum_range_succ', hshift, ← Finset.mul_sum, pow_zero, Nat.div_one, mul_one,
      ite_eq_left hk₁]
    rcases hk₁.eq_or_lt with rfl | hk
    · simp [ha.1]
      norm_num
    · rw [← ih (k / 2) (by omega) (by rw [pow_succ] at hk₂; omega)]
      obtain ⟨h₁, h₂⟩ := ha.2 (k / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [h, ← show 2 * (k / 2) = k by omega, h₁]
        simp
      · rw [h]
        nth_rw 1 [← show 2 * (k / 2) + 1 = k by omega]
        rw [h₂]
        push_cast
        ring

/-- 0 ≦ k < 2ⁿ のうち，2 進法の 2ⁱ の位（i < n）が 1 であるものはちょうど半分である。 -/
theorem two_mul_sum_digit {n i : ℕ} (hi : i < n) :
    2 * ∑ k ∈ Finset.Ico 0 (2 ^ n), k / 2 ^ i % 2 = 2 ^ n := by
  induction i generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [zero_add, pow_succ', ← mul_zero 2, sum_Ico_two_mul _ (Nat.zero_le _)]
    simp
  | succ i ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h (k : ℕ) : 2 * k / 2 ^ (i + 1) % 2 + (2 * k + 1) / 2 ^ (i + 1) % 2 =
        2 * (k / 2 ^ i % 2) := by
      rw [pow_succ' 2 i, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, two_mul]
    rw [pow_succ' 2 m, ← mul_zero 2, sum_Ico_two_mul _ (Nat.zero_le _)]
    simp only [h, ← Finset.mul_sum]
    rw [ih (by omega)]

/-- 1 ≦ k < 2ⁿ のとき，2 進法の 2ⁱ の位（i < n）が 1 である k は 2ⁿ⁻¹ 個，2ⁱ の位をもつ k は
2ⁿ - 2ⁱ 個あるから，a(k) の 3ⁱ の位の総和は 2ⁿ/2 + (2ⁿ - 2ⁱ)。 -/
theorem sum_column {n i : ℕ} (hi : i < n) :
    ∑ k ∈ Finset.Ico 1 (2 ^ n), (((k / 2 ^ i % 2 : ℕ) : ℝ) + if 2 ^ i ≤ k then 1 else 0) =
      2 ^ n / 2 + (2 ^ n - 2 ^ i) := by
  have hle : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hi.le
  have h₁ : ∑ k ∈ Finset.Ico 1 (2 ^ n), ((k / 2 ^ i % 2 : ℕ) : ℝ) = 2 ^ n / 2 := by
    have h := two_mul_sum_digit hi
    rw [Finset.sum_eq_sum_Ico_succ_bot (by positivity), Nat.zero_div, Nat.zero_mod, zero_add,
      zero_add] at h
    have h' : (2 : ℝ) * ∑ k ∈ Finset.Ico 1 (2 ^ n), ((k / 2 ^ i % 2 : ℕ) : ℝ) = 2 ^ n := by
      exact_mod_cast h
    linarith
  have h₂ : (Finset.Ico 1 (2 ^ n)).filter (2 ^ i ≤ ·) = Finset.Ico (2 ^ i) (2 ^ n) := by
    have := Nat.one_le_two_pow (n := i)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [Finset.sum_add_distrib, h₁, Finset.sum_boole, h₂, Nat.card_Ico, Nat.cast_sub hle]
  push_cast
  ring

/-- (3) 別解（3 進法）：a(k) を 3 進法で表し，位ごとに和をとると，
∑_{k=1}^{2ⁿ-1} a(k) = (11 · 6ⁿ - 15 · 2ⁿ + 4)/20。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (_hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), a k = (11 * 6 ^ n - 15 * 2 ^ n + 4) / 20 := by
  have h (i : ℕ) : ((2 : ℝ) ^ n / 2 + (2 ^ n - 2 ^ i)) * 3 ^ i =
      3 / 2 * 2 ^ n * 3 ^ i - 6 ^ i := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
    ring
  rw [Icc_eq_Ico, Finset.sum_congr rfl fun k hk ↦
    a_eq_sum ha n k (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2, Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [sum_column (Finset.mem_range.1 hi), h],
    Finset.sum_sub_distrib, ← Finset.mul_sum, geom_sum_eq (by norm_num), geom_sum_eq (by norm_num),
    show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
  ring

end Alt.Ternary

end NyushiMath.Waseda.Y2026.SciEng.Problem04
