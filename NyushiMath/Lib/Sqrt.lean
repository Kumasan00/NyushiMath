module

public import Mathlib

/-!
# 根号を含む式の変形

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 分子・分母の有理化：a, b ≥ 0，a + b > 0 のとき √a - √b = (a - b)/(√a + √b)。
  根号と数の差 √a - c（c ≥ 0）も同じ形で有理化できる。
-/

@[expose] public section

namespace NyushiMath

/-- 有理化（√a - √b = (a - b)/(√a + √b)）：a, b ≥ 0，a + b > 0 のとき，√a - √b の分子を
有理化すると (a - b)/(√a + √b)。分母 √a + √b は a + b > 0 から 0 でない。 -/
theorem sqrt_sub_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    √a - √b = (a - b) / (√a + √b) := by
  have hd : 0 < √a + √b := by
    rcases lt_or_eq_of_le ha with ha' | rfl
    · linarith [Real.sqrt_pos.2 ha', Real.sqrt_nonneg b]
    · rw [zero_add] at hab
      linarith [Real.sqrt_pos.2 hab, Real.sqrt_nonneg 0]
  rw [eq_div_iff hd.ne']
  linear_combination Real.sq_sqrt ha - Real.sq_sqrt hb

/-- 有理化（√a - c = (a - c²)/(√a + c)）：a, c ≥ 0，√a + c > 0 のとき，√a - c の分子を有理化すると
(a - c²)/(√a + c)。√(n² + 1) - n = 1/(√(n² + 1) + n) のような根号と数の差の有理化。
`sqrt_sub_sqrt` で b = c² の場合。 -/
theorem sqrt_sub_eq_div {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 < √a + c) :
    √a - c = (a - c ^ 2) / (√a + c) := by
  have hab : 0 < a + c ^ 2 := by
    rcases lt_or_eq_of_le hc with hc' | rfl
    · positivity
    · rw [add_zero] at h
      simpa using Real.sqrt_pos.1 h
  have := sqrt_sub_sqrt ha (sq_nonneg c) hab
  rwa [Real.sqrt_sq hc] at this

end NyushiMath
