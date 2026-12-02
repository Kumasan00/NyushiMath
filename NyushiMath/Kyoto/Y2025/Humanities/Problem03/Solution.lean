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

end NyushiMath.Kyoto.Y2025.Humanities.Problem03
