module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.Science.Problem02

open Real MeasureTheory

/-- 関数 f(x) = 2(x - 1)e^x - ax² + 5a。 -/
noncomputable def f (a x : ℝ) : ℝ := 2 * (x - 1) * exp x - a * x ^ 2 + 5 * a

/-- (1) 方程式 f'(x) = 0 の解は x = 0，log a（a = 1 のときは x = 0 のみ）。 -/
theorem part1 (a : ℝ) (ha : 0 < a) :
    {x | deriv (f a) x = 0} = if a = 1 then {0} else {0, log a} := by
  sorry

/-- (2) f(x) が極小値 0 をもつような a の値は a = 2/5，e³。 -/
theorem part2 (a : ℝ) (ha : 0 < a) :
    (∃ x, IsLocalMin (f a) x ∧ f a x = 0) ↔ a = 2 / 5 ∨ a = exp 3 := by
  sorry

/-- (3) I = ∫ (x - 1)e^x dx = (x - 2)e^x + C（C は積分定数）。 -/
theorem part3 (I : ℝ → ℝ) :
    (∀ x, HasDerivAt I ((x - 1) * exp x) x) ↔ ∃ C, ∀ x, I x = (x - 2) * exp x + C := by
  sorry

/-- (4) の曲線 y = f(x)（a = 2）。 -/
noncomputable def curve : Set (ℝ × ℝ) := {X | X.2 = f 2 X.1}

/-- (4) の接線 ℓ：曲線 y = f(x)（a = 2）上の点 (0, f(0)) を通り，傾きが微分係数 f'(0) の直線。 -/
noncomputable def ℓ : Set (ℝ × ℝ) := {X | X.2 = deriv (f 2) 0 * (X.1 - 0) + f 2 0}

/-- 曲線 y = f(x) と接線 ℓ で囲まれた領域：曲線上にも ℓ 上にもない点のうち，これらを横切らずに
行ける範囲（曲線と ℓ の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {X | X ∉ curve ∪ ℓ ∧ Bornology.IsBounded (connectedComponentIn (curve ∪ ℓ)ᶜ X)}

/-- (4) 曲線 y = f(x) と接線 ℓ で囲まれた領域の面積は S = 2e - 16/3。 -/
theorem part4 : (volume region).toReal = 2 * exp 1 - 16 / 3 := by
  sorry

end NyushiMath.UEC.Y2025.Science.Problem02
