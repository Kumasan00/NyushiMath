module

public import Mathlib

/-!
# 無理数の相等

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 無理数の相等：x が無理数で p，q が有理数のとき，p + qx = 0 ならば p = q = 0。
  係数を比べる形 p + qx = p' + q'x ならば p = p'，q = q' と，x = √n（n は平方数でない自然数）の形。

Mathlib には，有理数を足しても 0 でない有理数を掛けても無理数のままであること
（`Irrational.ratCast_add`・`Irrational.ratCast_mul`）と，√n が無理数になる条件
`irrational_sqrt_natCast_iff` だけがある。係数が整数のときは `Int.cast` を `Rat.cast` に直して使う。
-/

@[expose] public section

namespace NyushiMath

/-- 無理数の相等：x が無理数で p，q が有理数のとき，p + qx = 0 ならば p = q = 0
（q ≠ 0 なら x = -p/q が有理数になる）。 -/
theorem eq_zero_of_add_mul_irrational {x : ℝ} (hx : Irrational x) {p q : ℚ}
    (h : (p : ℝ) + q * x = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    exact ⟨by exact_mod_cast (by simpa using h : (p : ℝ) = 0), rfl⟩
  · exact absurd h ((hx.ratCast_mul hq).ratCast_add p).ne_zero

/-- 無理数の相等（係数を比べる形）：x が無理数で p，q，p'，q' が有理数のとき，p + qx = p' + q'x
ならば p = p'，q = q'。`eq_zero_of_add_mul_irrational` を (p - p') + (q - q')x = 0 に使う。 -/
theorem eq_of_add_mul_irrational {x : ℝ} (hx : Irrational x) {p q p' q' : ℚ}
    (h : (p : ℝ) + q * x = p' + q' * x) : p = p' ∧ q = q' := by
  have := eq_zero_of_add_mul_irrational hx (p := p - p') (q := q - q') (by
    push_cast
    linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- 無理数の相等（√n の形）：n が平方数でない自然数で p，q が有理数のとき，p + q√n = 0 ならば
p = q = 0。`eq_zero_of_add_mul_irrational` で x = √n の場合。 -/
theorem eq_zero_of_add_mul_sqrt {n : ℕ} (hn : ¬IsSquare n) {p q : ℚ}
    (h : (p : ℝ) + q * √n = 0) : p = 0 ∧ q = 0 :=
  eq_zero_of_add_mul_irrational (irrational_sqrt_natCast_iff.2 hn) h

end NyushiMath
