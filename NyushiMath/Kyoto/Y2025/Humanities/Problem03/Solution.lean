module

public import Mathlib

/-!
# 京都大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem03/README.md)

硬貨を n 回投げた結果を `s : Fin n → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem03

/-- 1 回の試行で記録する数字：表が出たら 1，裏が出たら 2。 -/
def record (b : Bool) : ℕ := if b then 1 else 2

/-- 記録された順に数字を左から並べた n 桁の十進数 X。`Nat.ofDigits` はリストの先頭を
一の位とするので，記録の列を逆順にして渡す（1 回目 1，2 回目 2 なら X = 12）。 -/
def X {n : ℕ} (s : Fin n → Bool) : ℕ := Nat.ofDigits 10 (List.ofFn fun i ↦ record (s i)).reverse

/-- X が 6 で割り切れる確率：2ⁿ 通りの硬貨の出方のうち 6 ∣ X となるものの割合。 -/
def p (n : ℕ) : ℚ := ((Finset.univ.filter fun s : Fin n → Bool ↦ 6 ∣ X s).card : ℚ) / 2 ^ n

/-- 1 回目から n + 1 回目までの X は，n 回目までの X を 10 倍して n + 1 回目の数字を足したもの：
X_{n+1} = 10 X_n + x_{n+1}。 -/
theorem X_snoc {n : ℕ} (s : Fin n → Bool) (b : Bool) :
    X (Fin.snoc s b : Fin (n + 1) → Bool) = 10 * X s + record b := by
  rw [X, X, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp [Nat.ofDigits_cons]
  ring

/-- n + 1 回の出方についての和は，n 回までの出方と n + 1 回目の表裏に分けて計算できる。 -/
theorem sum_snoc {n : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (n + 1) → Bool) → M) :
    ∑ s, f s = ∑ s : Fin n → Bool, (f (Fin.snoc s true) + f (Fin.snoc s false)) := by
  rw [← (Fin.snocEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  rfl

/-- X を 3 で割った余りが 1 となる出方の個数の漸化式：X_{n+1} ≡ X_n + x_{n+1} (mod 3) より，
X_{n+1} ≡ 1 となるのは X_n ≢ 1 のときにちょうど 1 通りずつで，個数の和は 2ⁿ。 -/
theorem card_mod_three_succ (n : ℕ) :
    (Finset.univ.filter fun s : Fin (n + 1) → Bool ↦ X s % 3 = 1).card +
      (Finset.univ.filter fun s : Fin n → Bool ↦ X s % 3 = 1).card = 2 ^ n := by
  simp only [Finset.card_filter]
  rw [sum_snoc, ← Finset.sum_add_distrib]
  simp only [X_snoc, record, ite_true, Bool.false_eq_true, ite_false]
  rw [Finset.sum_congr rfl fun s _ ↦ (?_ : _ = 1)]
  · simp
  · split_ifs <;> omega

/-- 漸化式を解いて，X を 3 で割った余りが 1 となる出方は (2ⁿ - (-1)ⁿ)/3 通り。 -/
theorem card_mod_three (n : ℕ) :
    ((Finset.univ.filter fun s : Fin n → Bool ↦ X s % 3 = 1).card : ℚ) =
      (2 ^ n - (-1) ^ n) / 3 := by
  induction n with
  | zero => simp [X]
  | succ n ih =>
    have h := card_mod_three_succ n
    have h' : ((Finset.univ.filter fun s : Fin (n + 1) → Bool ↦ X s % 3 = 1).card : ℚ) =
        2 ^ n - (Finset.univ.filter fun s : Fin n → Bool ↦ X s % 3 = 1).card := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h
    rw [h', ih]
    ring

/-- X_{n+1} が 6 で割り切れるのは，X_n を 3 で割った余りが 1 かつ n + 1 回目が裏のとき。 -/
theorem six_dvd_X_snoc_iff {n : ℕ} (s : Fin n → Bool) (b : Bool) :
    6 ∣ X (Fin.snoc s b : Fin (n + 1) → Bool) ↔ X s % 3 = 1 ∧ b = false := by
  rw [X_snoc]
  cases b <;> simp [record] <;> omega

/-- X_{n+1} が 6 で割り切れる出方の個数は，X_n を 3 で割った余りが 1 となる出方の個数に等しい。 -/
theorem card_six_dvd_succ (n : ℕ) :
    (Finset.univ.filter fun s : Fin (n + 1) → Bool ↦ 6 ∣ X s).card =
      (Finset.univ.filter fun s : Fin n → Bool ↦ X s % 3 = 1).card := by
  simp only [Finset.card_filter]
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [six_dvd_X_snoc_iff]
  simp

/-- X が 6 で割り切れる確率は 1/6 + (-1)ⁿ/(3·2ⁿ) である。 -/
theorem main (n : ℕ) (hn : 0 < n) : p n = 1 / 6 + (-1) ^ n / (3 * 2 ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p, card_six_dvd_succ, card_mod_three]
  field_simp
  ring

namespace Alt.RootsOfUnity

/-- 10 ≡ 1 (mod 3) より，X を 3 で割った余りは記録した数字の和 x_1 + … + x_n を 3 で割った余りに等しい。 -/
theorem X_mod_three {n : ℕ} (s : Fin n → Bool) : X s % 3 = (∑ i, record (s i)) % 3 := by
  rw [X, Nat.ofDigits_modEq 10 3, show 10 % 3 = 1 from rfl, Nat.ofDigits_one, List.sum_reverse,
    List.sum_ofFn]

/-- ω を 1 の原始 3 乗根とすると，Σ_{j=0}^{2} ω^{jm} は 3 ∣ m のとき 3，それ以外のとき 0。 -/
theorem sum_pow_mul {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (m : ℕ) :
    ∑ j ∈ Finset.range 3, ω ^ (j * m) = if 3 ∣ m then 3 else 0 := by
  simp_rw [mul_comm _ m, pow_mul]
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd m).2 h]
    simp
  · have h1 : ω ^ m - 1 ≠ 0 := sub_ne_zero.2 fun h' ↦ h ((hω.pow_eq_one_iff_dvd m).1 h')
    have h2 := geom_sum_mul (ω ^ m) 3
    rw [← pow_mul, mul_comm m 3, pow_mul, hω.pow_eq_one, one_pow, sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_right h1

/-- 1 回の試行についての和：x ∈ {1, 2} について Σ ω^{jx} = ω^j + ω^{2j}。 -/
theorem sum_record (ω : ℂ) (j : ℕ) : ∑ b : Bool, ω ^ (j * record b) = ω ^ j + ω ^ (2 * j) := by
  simp [record, mul_comm]

/-- 出方全体についての和は 1 回ごとの和の積に分解できる：
Σ_s ω^{j(x_1 + … + x_n)} = (ω^j + ω^{2j})ⁿ。 -/
theorem sum_pow_sum_record (ω : ℂ) (n j : ℕ) :
    ∑ s : Fin n → Bool, ω ^ (j * ∑ i, record (s i)) = (ω ^ j + ω ^ (2 * j)) ^ n := by
  simp_rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  rw [← sum_record, ← Fin.prod_const, Fintype.prod_sum]

/-- 1 の 3 乗根による抽出：X を 3 で割った余りが 1 となる出方の個数の 3 倍は
Σ_{j=0}^{2} ω^{-j} (ω^j + ω^{2j})ⁿ に等しい（ω^{-j} = ω^{2j}）。 -/
theorem three_mul_card {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (n : ℕ) :
    3 * ((Finset.univ.filter fun s : Fin n → Bool ↦ X s % 3 = 1).card : ℂ) =
      ∑ j ∈ Finset.range 3, ω ^ (2 * j) * (ω ^ j + ω ^ (2 * j)) ^ n := by
  have key : ∀ s : Fin n → Bool, (if X s % 3 = 1 then 3 else 0 : ℂ) =
      ∑ j ∈ Finset.range 3, ω ^ (2 * j) * ω ^ (j * ∑ i, record (s i)) := by
    intro s
    rw [Finset.sum_congr rfl fun j _ ↦ (by rw [← pow_add]; ring_nf :
      ω ^ (2 * j) * ω ^ (j * ∑ i, record (s i)) = ω ^ (j * (∑ i, record (s i) + 2))),
      sum_pow_mul hω, X_mod_three]
    congr 1
    apply propext
    omega
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero, key]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pow_sum_record]

/-- 抽出した和を計算して，X を 3 で割った余りが 1 となる出方は (2ⁿ - (-1)ⁿ)/3 通り。 -/
theorem card_mod_three (n : ℕ) :
    ((Finset.univ.filter fun s : Fin n → Bool ↦ X s % 3 = 1).card : ℚ) =
      (2 ^ n - (-1) ^ n) / 3 := by
  have hω := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by norm_num)
  have h := three_mul_card hω n
  have e1 : ω + ω ^ 2 = -1 := by linear_combination hsum
  have e1' : ω ^ 2 + ω = -1 := by linear_combination hsum
  have e4 : ω ^ 4 = ω := by linear_combination ω * h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, mul_one, pow_zero, pow_one,
    one_mul, zero_add, show 2 * 2 = 4 from rfl, e4] at h
  rw [e1, e1'] at h
  have hq : (((3 * (Finset.univ.filter fun s : Fin n → Bool ↦ X s % 3 = 1).card : ℚ)) : ℂ) =
      ((2 ^ n - (-1) ^ n : ℚ) : ℂ) := by
    push_cast
    linear_combination h + (-1) ^ n * hsum
  have := Rat.cast_injective hq
  linear_combination this / 3

/-- 別解（1 の 3 乗根による抽出）：X が 6 で割り切れる確率は 1/6 + (-1)ⁿ/(3·2ⁿ) である。 -/
theorem main (n : ℕ) (hn : 0 < n) : p n = 1 / 6 + (-1) ^ n / (3 * 2 ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p, card_six_dvd_succ, card_mod_three]
  field_simp
  ring

end Alt.RootsOfUnity

end NyushiMath.Kyoto.Y2025.Humanities.Problem03
