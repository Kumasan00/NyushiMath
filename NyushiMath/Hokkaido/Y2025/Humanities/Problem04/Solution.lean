module

public import Mathlib

/-!
# 北海道大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem04

/-- f の条件：f のとりうる値は 0 でない実数，すべての実数 x およびすべての整数 n について
f(nx) = {f(x)}ⁿ，さらに f(1) = 2。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  (∀ x, f x ≠ 0) ∧ (∀ (x : ℝ) (n : ℤ), f (n * x) = f x ^ n) ∧ f 1 = 2

/-- 条件を満たす f が存在する：f(x) = 2ˣ。 -/
theorem exists_isF : ∃ f, IsF f := by
  refine ⟨fun x ↦ (2 : ℝ) ^ x, fun x ↦ by positivity, fun x n ↦ ?_, Real.rpow_one 2⟩
  dsimp only
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_intCast]

/-- 整数 n について f(n) = 2ⁿ（条件で x = 1 とおく）。 -/
theorem f_intCast {f : ℝ → ℝ} (hf : IsF f) (n : ℤ) : f n = 2 ^ n := by
  rw [← hf.2.2, ← hf.2.1 1 n, mul_one]

/-- (1) f(n) ≤ 100 となるような最大の整数 n は 6。 -/
theorem part1 (f : ℝ → ℝ) (hf : IsF f) : IsGreatest {n : ℤ | f n ≤ 100} 6 := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · change f ((6 : ℤ) : ℝ) ≤ 100
    rw [f_intCast hf]
    norm_num
  · have hn : (2 : ℝ) ^ n ≤ 100 := by rw [← f_intCast hf]; exact hn
    by_contra h
    have h7 : (2 : ℝ) ^ (7 : ℤ) ≤ 2 ^ n := zpow_le_zpow_right₀ one_le_two (by omega)
    norm_num at h7
    linarith

/-- f(x) = {f(x/2)}²（条件で x を x/2，n = 2 とおく）。 -/
theorem f_eq_sq_half {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) : f x = f (x / 2) ^ 2 := by
  have h := hf.2.1 (x / 2) 2
  rw [zpow_ofNat] at h
  rw [← h]
  congr 1
  push_cast
  ring

/-- (2) すべての実数 x について f(x) > 0。 -/
theorem part2 (f : ℝ → ℝ) (hf : IsF f) (x : ℝ) : 0 < f x := by
  rw [f_eq_sq_half hf x]
  exact sq_pos_of_ne_zero (hf.1 _)

/-- 正の整数 q について f(1/q) = 2^(1/q)（{f(1/q)}^q = f(1) = 2 と f(1/q) > 0 から）。 -/
theorem f_one_div_natCast {f : ℝ → ℝ} (hf : IsF f) {q : ℕ} (hq : q ≠ 0) :
    f (1 / q) = 2 ^ ((1 : ℝ) / q) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have h : f (1 / q) ^ q = 2 := by
    have := hf.2.1 (1 / q) q
    rw [zpow_natCast, Int.cast_natCast, mul_one_div_cancel hq', hf.2.2] at this
    exact this.symm
  have h2 : ((2 : ℝ) ^ ((1 : ℝ) / q)) ^ q = 2 := by
    rw [one_div, Real.rpow_inv_natCast_pow (by norm_num) hq]
  rw [← pow_left_inj₀ (part2 f hf _).le (by positivity) hq, h, h2]

/-- (3) f(0.25) = ⁴√2。 -/
theorem part3 (f : ℝ → ℝ) (hf : IsF f) : f (1 / 4) = 2 ^ ((1 : ℝ) / 4) := by
  have := f_one_div_natCast hf (q := 4) (by norm_num)
  norm_num at this ⊢
  exact this

/-- (4) a が有理数のとき，f(a) = 2ᵃ。 -/
theorem part4 (f : ℝ → ℝ) (hf : IsF f) (a : ℚ) : f a = 2 ^ (a : ℝ) := by
  have ha : (a : ℝ) = a.num * (1 / a.den) := by
    rw [Rat.cast_def, mul_one_div]
  rw [ha, hf.2.1, f_one_div_natCast hf a.den_ne_zero, ← Real.rpow_intCast,
    ← Real.rpow_mul (by norm_num), mul_comm]

namespace Alt.DenominatorPower

/-- 有理数 a = p/q（q は正の整数）について {f(a)}^q = f(p) = 2ᵖ（条件で n = q とおく）。 -/
theorem f_pow_den {f : ℝ → ℝ} (hf : IsF f) (a : ℚ) : f a ^ a.den = 2 ^ a.num := by
  have hden : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have h := hf.2.1 a a.den
  rw [zpow_natCast, Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ hden,
    f_intCast hf] at h
  rw [Rat.cast_def]
  exact h.symm

/-- (4) 別解（分母の累乗）：a が有理数のとき，f(a) = 2ᵃ。 -/
theorem part4 (f : ℝ → ℝ) (hf : IsF f) (a : ℚ) : f a = 2 ^ (a : ℝ) := by
  have hden : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
  have h2 : ((2 : ℝ) ^ (a : ℝ)) ^ a.den = 2 ^ a.num := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Rat.cast_def,
      div_mul_cancel₀ _ hden, Real.rpow_intCast]
  rw [← pow_left_inj₀ (part2 f hf _).le (by positivity) a.den_ne_zero, f_pow_den hf, h2]

end Alt.DenominatorPower

end NyushiMath.Hokkaido.Y2025.Humanities.Problem04
