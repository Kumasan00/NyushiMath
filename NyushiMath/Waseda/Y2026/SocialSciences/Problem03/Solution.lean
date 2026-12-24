module

public import Mathlib
import NyushiMath.Lib.LinearDiophantine

/-!
# 早稲田大学 2026年度入試 社会科学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SocialSciences/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SocialSciences.Problem03

/-- 31 と 19 は互いに素で，互除法を逆にたどると 31・8 + 19・(-13) = 1。 -/
theorem isCoprime_31_19 : IsCoprime (31 : ℤ) 19 := ⟨8, -13, by norm_num⟩

/-- (1) 31x + 19y = 1 の整数解は，x = -19k + 8，y = 31k - 13（k は整数）。 -/
theorem part1 :
    {p : ℤ × ℤ | 31 * p.1 + 19 * p.2 = 1} = {p | ∃ k : ℤ, p = (-19 * k + 8, 31 * k - 13)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  -- 31・8 + 19・(-13) = 1 を辺々引くと 31(x - 8) = -19(y + 13)
  have h := NyushiMath.add_mul_eq_iff_of_isCoprime isCoprime_31_19
    (x := x) (y := y) (x₀ := 8) (y₀ := -13)
  rw [show (31 : ℤ) * 8 + 19 * (-13) = 1 by norm_num] at h
  rw [h]
  constructor
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨-k, by ring, by ring⟩
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨-k, by ring, by ring⟩

/-- 19 で割ると割り切れ，31 で割ると 1 余る自然数 n は，整数 l を用いて n = 19(31l - 13) と
表される（n = 19a = 31b + 1 とおくと 31(-b) + 19a = 1 なので，(1) を使う）。 -/
theorem eq_of_dvd_of_mod {n : ℕ} (ha : 19 ∣ n) (hb : n % 31 = 1) :
    ∃ l : ℤ, (n : ℤ) = 19 * (31 * l - 13) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, hb⟩ : ∃ b : ℤ, 19 * (a : ℤ) = 31 * b + 1 := ⟨19 * (a : ℤ) / 31, by omega⟩
  have h : (-b, (a : ℤ)) ∈ {p : ℤ × ℤ | 31 * p.1 + 19 * p.2 = 1} := by
    change 31 * -b + 19 * (a : ℤ) = 1
    linear_combination hb
  rw [part1] at h
  obtain ⟨l, hl⟩ := h
  have hal : (a : ℤ) = 31 * l - 13 := congrArg Prod.snd hl
  exact ⟨l, by push_cast; rw [hal]⟩

/-- (2) 19 で割ると割り切れ，31 で割ると 1 余る最小の自然数は 342。 -/
theorem part2 : IsLeast {n : ℕ | 0 < n ∧ 19 ∣ n ∧ n % 31 = 1} 342 := by
  refine ⟨by norm_num, ?_⟩
  rintro n ⟨hn, ha, hb⟩
  obtain ⟨l, hl⟩ := eq_of_dvd_of_mod ha hb
  -- n > 0 より l ≧ 1
  have hl₁ : 1 ≤ l := by omega
  omega

/-- 19 で割ると 10 余り，31 で割ると 20 余る自然数 n は，整数 l を用いて
n = 19(31l - 130) + 10 と表される（n = 19a + 10 = 31b + 20 とおくと 31(-b) + 19a = 10。
31・80 + 19・(-130) = 10 を辺々引いて，31 と 19 が互いに素であることを使う）。 -/
theorem eq_of_mod_of_mod {n : ℕ} (ha : n % 19 = 10) (hb : n % 31 = 20) :
    ∃ l : ℤ, (n : ℤ) = 19 * (31 * l - 130) + 10 := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (n : ℤ) = 19 * a + 10 := ⟨(n : ℤ) / 19, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (n : ℤ) = 31 * b + 20 := ⟨(n : ℤ) / 31, by omega⟩
  have h : 31 * -b + 19 * a = 31 * 80 + 19 * (-130) := by linear_combination hb - ha
  obtain ⟨k, -, hk⟩ := (NyushiMath.add_mul_eq_iff_of_isCoprime isCoprime_31_19).1 h
  exact ⟨-k, by rw [ha, hk]; ring⟩

/-- (3) 19 で割ると 10 余り，31 で割ると 20 余る最小の自然数は 485。 -/
theorem part3 : IsLeast {n : ℕ | 0 < n ∧ n % 19 = 10 ∧ n % 31 = 20} 485 := by
  refine ⟨by norm_num, ?_⟩
  rintro n ⟨-, ha, hb⟩
  obtain ⟨l, hl⟩ := eq_of_mod_of_mod ha hb
  -- n ≧ 0 より l ≧ 5
  have hl₅ : 5 ≤ l := by omega
  omega

namespace Alt.Congruence

/-- 19・18 = 342 = 31・11 + 1 より，18 は 31 を法とする 19 の逆数なので，
19a ≡ c (mod 31) ならば a ≡ 18c (mod 31)。 -/
theorem modEq_of_mul_modEq {a c : ℤ} (h : 19 * a ≡ c [ZMOD 31]) : a ≡ 18 * c [ZMOD 31] :=
  calc a ≡ 18 * (19 * a) [ZMOD 31] := Int.modEq_iff_dvd.2 ⟨11 * a, by ring⟩
    _ ≡ 18 * c [ZMOD 31] := h.mul_left 18

/-- (1) 別解（合同式）：31x + 19y = 1 の整数解は，x = -19k + 8，y = 31k - 13（k は整数）。 -/
theorem part1 :
    {p : ℤ × ℤ | 31 * p.1 + 19 * p.2 = 1} = {p | ∃ k : ℤ, p = (-19 * k + 8, 31 * k - 13)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · intro h
    -- 31 を法として 19y ≡ 1 なので y ≡ 18 ≡ -13
    have hy : y ≡ 18 * 1 [ZMOD 31] :=
      modEq_of_mul_modEq (Int.modEq_iff_dvd.2 ⟨x, by linear_combination -h⟩)
    obtain ⟨k, hk⟩ := hy.symm.dvd
    refine ⟨k + 1, ?_, by linear_combination hk⟩
    -- y = 31(k + 1) - 13 を方程式に代入して x を求める
    have hx : 31 * x = 31 * (-19 * (k + 1) + 8) := by linear_combination h - 19 * hk
    exact mul_left_cancel₀ (by norm_num) hx
  · rintro ⟨k, rfl, rfl⟩
    ring

/-- (2) 別解（合同式）：19 で割ると割り切れ，31 で割ると 1 余る最小の自然数は 342。 -/
theorem part2 : IsLeast {n : ℕ | 0 < n ∧ 19 ∣ n ∧ n % 31 = 1} 342 := by
  refine ⟨by norm_num, ?_⟩
  rintro n ⟨-, ⟨a, rfl⟩, hb⟩
  -- n = 19a とおくと 19a ≡ 1 (mod 31) なので a ≡ 18 (mod 31)
  have h : (a : ℤ) ≡ 18 * 1 [ZMOD 31] := modEq_of_mul_modEq (by unfold Int.ModEq; omega)
  have ha : 18 ≤ a := by unfold Int.ModEq at h; omega
  omega

/-- (3) 別解（合同式）：19 で割ると 10 余り，31 で割ると 20 余る最小の自然数は 485。 -/
theorem part3 : IsLeast {n : ℕ | 0 < n ∧ n % 19 = 10 ∧ n % 31 = 20} 485 := by
  refine ⟨by norm_num, ?_⟩
  rintro n ⟨-, ha, hb⟩
  -- n = 19a + 10 とおくと 19a ≡ 10 (mod 31) なので a ≡ 180 ≡ 25 (mod 31)
  obtain ⟨a, rfl⟩ : ∃ a, n = 19 * a + 10 := ⟨n / 19, by omega⟩
  have h : (a : ℤ) ≡ 18 * 10 [ZMOD 31] := modEq_of_mul_modEq (by unfold Int.ModEq; omega)
  have ha : 25 ≤ a := by unfold Int.ModEq at h; omega
  omega

end Alt.Congruence

namespace Alt.ChineseRemainder

/-- 中国の剰余定理：342 は 19 の倍数で 31 で割ると 1 余り，248 = 31・8 は 31 の倍数で 19 で割ると
1 余るので，n ≡ r (mod 19)，n ≡ s (mod 31) ならば n ≡ 248r + 342s (mod 19・31)。 -/
theorem modEq_of_modEq {n r s : ℕ} (hr : n ≡ r [MOD 19]) (hs : n ≡ s [MOD 31]) :
    n ≡ 248 * r + 342 * s [MOD 19 * 31] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)]
  unfold Nat.ModEq at *
  constructor <;> omega

/-- (2) 別解（中国の剰余定理）：19 で割ると割り切れ，31 で割ると 1 余る最小の自然数は 342。 -/
theorem part2 : IsLeast {n : ℕ | 0 < n ∧ 19 ∣ n ∧ n % 31 = 1} 342 := by
  refine ⟨by norm_num, ?_⟩
  rintro n ⟨-, ha, hb⟩
  -- n を 19・31 = 589 で割った余りは 342
  have h : n % 589 = 342 := modEq_of_modEq (r := 0) (s := 1) (Nat.modEq_zero_iff_dvd.2 ha) hb
  exact h ▸ Nat.mod_le n 589

/-- (3) 別解（中国の剰余定理）：19 で割ると 10 余り，31 で割ると 20 余る最小の自然数は 485。 -/
theorem part3 : IsLeast {n : ℕ | 0 < n ∧ n % 19 = 10 ∧ n % 31 = 20} 485 := by
  refine ⟨by norm_num, ?_⟩
  rintro n ⟨-, ha, hb⟩
  -- 248・10 + 342・20 = 9320 = 589・15 + 485 より，n を 589 で割った余りは 485
  have h : n % 589 = 485 := modEq_of_modEq (r := 10) (s := 20) ha hb
  exact h ▸ Nat.mod_le n 589

end Alt.ChineseRemainder

end NyushiMath.Waseda.Y2026.SocialSciences.Problem03
