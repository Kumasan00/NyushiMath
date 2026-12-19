module

public import Mathlib

/-!
# 2次方程式が実数解をもつ条件

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- a ≠ 0 のとき，2次方程式 ax² + bx + c = 0 が実数解をもつのは，判別式 D = b² - 4ac が D ≥ 0 のとき。
  x の係数が偶数（ax² + 2b'x + c = 0）なら D/4 = b'² - ac ≥ 0 のとき。

Mathlib には，解があれば判別式 `discrim a b c` が平方であること（`discrim_eq_sq_of_quadratic_eq_zero`）と，
判別式が平方なら解があること（`exists_quadratic_eq_zero`）はあるが，D ≥ 0 との同値の形はない。
-/

@[expose] public section

namespace NyushiMath

/-- 2次方程式が実数解をもつ条件：a ≠ 0 のとき，ax² + bx + c = 0 が実数解をもつのは
判別式 D = b² - 4ac が D ≥ 0 のとき。 -/
theorem exists_quadratic_eq_zero_iff {a b c : ℝ} (ha : a ≠ 0) :
    (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) ↔ 0 ≤ b ^ 2 - 4 * a * c := by
  have hd : discrim a b c = b ^ 2 - 4 * a * c := by rw [discrim]
  constructor
  -- 解 x があれば D = (2ax + b)² ≥ 0。
  · rintro ⟨x, hx⟩
    rw [← hd, discrim_eq_sq_of_quadratic_eq_zero (x := x) (by linear_combination hx)]
    exact sq_nonneg _
  -- D ≥ 0 なら D = (√D)² だから解 x = (-b + √D)/(2a) がある。
  · intro h
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero ha
      ⟨√(discrim a b c), (Real.mul_self_sqrt (hd ▸ h)).symm⟩
    exact ⟨x, by linear_combination hx⟩

/-- 2次方程式が実数解をもつ条件（x の係数が偶数）：a ≠ 0 のとき，ax² + 2b'x + c = 0 が実数解をもつのは
D/4 = b'² - ac ≥ 0 のとき。`exists_quadratic_eq_zero_iff` で b = 2b' の場合。 -/
theorem exists_quadratic_eq_zero_iff_two_mul {a b' c : ℝ} (ha : a ≠ 0) :
    (∃ x : ℝ, a * x ^ 2 + 2 * b' * x + c = 0) ↔ 0 ≤ b' ^ 2 - a * c := by
  rw [exists_quadratic_eq_zero_iff ha]
  constructor <;> intro h <;> nlinarith

end NyushiMath
