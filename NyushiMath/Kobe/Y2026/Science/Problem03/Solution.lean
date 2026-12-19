module

public import Mathlib

/-!
# 神戸大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem03

/-- 性質 P：実部と虚部が共に整数である複素数 z で，m = |z²| となるものが存在する。 -/
def P (m : ℤ) : Prop :=
  ∃ z : ℂ, (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b) ∧ (m : ℝ) = ‖z ^ 2‖

/-- (1) 性質 P をみたす整数 m で 30 < m < 40 をみたすものは 32，34，36，37 である。 -/
theorem part1 : {m : ℤ | P m ∧ 30 < m ∧ m < 40} = {32, 34, 36, 37} := by
  sorry

/-- (2) 性質 P をみたす整数 2 つの積は，性質 P をみたす。 -/
theorem part2 {m n : ℤ} (hm : P m) (hn : P n) : P (m * n) := by
  sorry

/-- (3) 4 で割った余りが 3 であるような整数は，性質 P をみたさない。 -/
theorem part3 {m : ℤ} (hm : m % 4 = 3) : ¬ P m := by
  sorry

end NyushiMath.Kobe.Y2026.Science.Problem03
