module

public import Mathlib

/-!
# 京都府立医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2025/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem01

/-- 等式 (E)：14m²n + 10m² + 133n = 70k + 45。 -/
def E (m n k : ℕ) : Prop := 14 * m ^ 2 * n + 10 * m ^ 2 + 133 * n = 70 * k + 45

/-- (1) 自然数 m に対して，2m² + 19 は 5 の倍数でない。 -/
theorem part1 (m : ℕ) (_hm : 0 < m) : ¬ 5 ∣ 2 * m ^ 2 + 19 := by
  -- m を 5 で割った余り r（0 ≦ r < 5）で場合分けする（m² ≡ r² (mod 5)）
  have h5 : m % 5 < 5 := Nat.mod_lt m (by norm_num)
  have hsq : m ^ 2 % 5 = (m % 5) ^ 2 % 5 := Nat.pow_mod m 2 5
  interval_cases m % 5 <;> omega

/-- 等式 (E) は (2m² + 19)(7n + 5) = 70(k + 2) と変形できる。 -/
theorem E_iff (m n k : ℕ) : E m n k ↔ (2 * m ^ 2 + 19) * (7 * n + 5) = 70 * (k + 2) := by
  have : (2 * m ^ 2 + 19) * (7 * n + 5) = 14 * m ^ 2 * n + 10 * m ^ 2 + 133 * n + 95 := by ring
  unfold E
  omega

/-- (2) 自然数 m，n，k が等式 (E) を満たすとき，(2m² + 19)(7n + 5) は 70 の倍数である。 -/
theorem part2 (m n k : ℕ) (_hm : 0 < m) (_hn : 0 < n) (_hk : 0 < k) (h : E m n k) :
    70 ∣ (2 * m ^ 2 + 19) * (7 * n + 5) :=
  ⟨k + 2, (E_iff m n k).1 h⟩

/-- 7n + 5 は 7 の倍数でないから，(2m² + 19)(7n + 5) が 70 の倍数ならば 2m² + 19 は
7 の倍数である。 -/
theorem seven_dvd {m n : ℕ} (h : 70 ∣ (2 * m ^ 2 + 19) * (7 * n + 5)) : 7 ∣ 2 * m ^ 2 + 19 := by
  have h7 : 7 ∣ (2 * m ^ 2 + 19) * (7 * n + 5) := dvd_trans (by norm_num) h
  exact ((Nat.Prime.dvd_mul (by norm_num)).1 h7).resolve_right (by omega)

/-- 2m² + 19 は 5 の倍数でないから，(2m² + 19)(7n + 5) が 70 の倍数ならば 7n + 5 は 2 の倍数かつ
5 の倍数で，n を 10 で割った余りは 5 である。 -/
theorem n_mod_ten {m n : ℕ} (hm : 0 < m) (h : 70 ∣ (2 * m ^ 2 + 19) * (7 * n + 5)) :
    n % 10 = 5 := by
  have h2 : 2 ∣ 7 * n + 5 :=
    ((Nat.Prime.dvd_mul Nat.prime_two).1 (dvd_trans (by norm_num) h)).resolve_left (by omega)
  have h5 : 5 ∣ 7 * n + 5 :=
    ((Nat.Prime.dvd_mul Nat.prime_five).1 (dvd_trans (by norm_num) h)).resolve_left (part1 m hm)
  omega

/-- 2m² + 19 が 7 の倍数ならば，m を 7 で割った余りは 1 か 6 である。 -/
theorem m_mod_seven {m : ℕ} (h : 7 ∣ 2 * m ^ 2 + 19) : m % 7 = 1 ∨ m % 7 = 6 := by
  -- m を 7 で割った余り r（0 ≦ r < 7）で場合分けする（m² ≡ r² (mod 7)）
  have h7 : m % 7 < 7 := Nat.mod_lt m (by norm_num)
  have hsq : m ^ 2 % 7 = (m % 7) ^ 2 % 7 := Nat.pow_mod m 2 7
  interval_cases m % 7 <;> omega

/-- n ≧ 1，k ≦ 50 のとき，12(2m² + 19) ≦ (2m² + 19)(7n + 5) = 70(k + 2) ≦ 3640 より
m ≦ 11 である。 -/
theorem m_le {m n k : ℕ} (hn : 0 < n) (hk : k ≤ 50)
    (h : (2 * m ^ 2 + 19) * (7 * n + 5) = 70 * (k + 2)) : m ≤ 11 := by
  have h12 : (2 * m ^ 2 + 19) * 12 ≤ (2 * m ^ 2 + 19) * (7 * n + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsq : m ^ 2 < 12 ^ 2 := by omega
  exact Nat.lt_succ_iff.1 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)

/-- (3) k ≦ 50 のとき，等式 (E) を満たす自然数の組 (m, n, k) は
(1, 5, 10)，(1, 15, 31)，(6, 5, 50) の3つである。 -/
theorem part3 :
    {(m, n, k) : ℕ × ℕ × ℕ | 0 < m ∧ 0 < n ∧ 0 < k ∧ k ≤ 50 ∧ E m n k} =
      {(1, 5, 10), (1, 15, 31), (6, 5, 50)} := by
  ext ⟨m, n, k⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hm, hn, hk, hk50, h⟩
    have h70 := part2 m n k hm hn hk h
    have hn10 := n_mod_ten hm h70
    have hm7 := m_mod_seven (seven_dvd h70)
    rw [E_iff] at h
    have hm11 := m_le hn hk50 h
    -- m ≦ 11 で，m を 7 で割った余りは 1 か 6
    obtain rfl | rfl | rfl : m = 1 ∨ m = 6 ∨ m = 8 := by omega
    · -- 3(7n + 5) = 10(k + 2) ≦ 520 より n ≦ 24
      obtain rfl | rfl : n = 5 ∨ n = 15 := by omega
      · omega
      · omega
    · -- 13(7n + 5) = 10(k + 2) ≦ 520 より n ≦ 5
      obtain rfl : n = 5 := by omega
      omega
    · -- 21(7n + 5) = 10(k + 2) ≦ 520 より n < 5 となり，不適
      omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num [E]

end NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem01
