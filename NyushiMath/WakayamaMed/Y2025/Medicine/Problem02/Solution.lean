module

public import Mathlib

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem02

open Set Filter Topology

/-- 二次方程式 (a + 1)x² - 4(a + 2)x + 2(a + 1) = 0 の左辺。 -/
def f (a x : ℝ) : ℝ := (a + 1) * x ^ 2 - 4 * (a + 2) * x + 2 * (a + 1)

/-- 方程式の解を α，β とする：解全体が {α, β}。 -/
def IsRoots (a α β : ℝ) : Prop := {x : ℝ | f a x = 0} = {α, β}

/-- (3) の対象：|a| < 1，α < β のときに α がとりうる値全体。 -/
def alphaValues : Set ℝ := {α | ∃ a β, |a| < 1 ∧ IsRoots a α β ∧ α < β}

/-- (3) の対象：|a| < 1，α < β のときに β がとりうる値全体。 -/
def betaValues : Set ℝ := {β | ∃ a α, |a| < 1 ∧ IsRoots a α β ∧ α < β}

/-- |a| < 1 の各 a に対して，方程式の解 α，β（α < β）が存在する。 -/
theorem exists_isRoots :
    ∃ α β : ℝ → ℝ, ∀ a, |a| < 1 → IsRoots a (α a) (β a) ∧ α a < β a := by
  sorry

/-- (1) |a| < 1 のとき，方程式は異なる2つの実数解をもつ。 -/
theorem part1 {a : ℝ} (ha : |a| < 1) : {x : ℝ | f a x = 0}.encard = 2 := by
  sorry

/-- (2) |a| < 1 の各 a に対する方程式の解を α，β とすると，a → -1+0 のとき α + β → +∞。 -/
theorem part2 {α β : ℝ → ℝ} (h : ∀ a, |a| < 1 → IsRoots a (α a) (β a)) :
    Tendsto (fun a ↦ α a + β a) (𝓝[>] (-1)) atTop := by
  sorry

/-- (3) α < β としたとき，α のとりうる値の範囲は 0 < α < 3 - √7，β のとりうる値の範囲は
3 + √7 < β。 -/
theorem part3 : alphaValues = Ioo 0 (3 - √7) ∧ betaValues = Ioi (3 + √7) := by
  sorry

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem02
