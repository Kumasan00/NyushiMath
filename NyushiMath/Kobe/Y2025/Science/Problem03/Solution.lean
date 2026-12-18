module

public import Mathlib

/-!
# 神戸大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem03

open MeasureTheory Real

/-- 曲線 C：媒介変数 θ を用いて x = sin θ，y = cos θ + |sin θ|（0 ≤ θ ≤ 2π）で表される点
(x, y) 全体。 -/
noncomputable def C : Set (ℝ × ℝ) := (fun θ ↦ (sin θ, cos θ + |sin θ|)) '' Set.Icc 0 (2 * π)

/-- 曲線 C で囲まれた部分：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）
が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ p)}

/-- (1) C は y 軸に関して対称で，-1 ≤ x ≤ 1 における上側の曲線 y = |x| + √(1 - x²) と下側の曲線
y = |x| - √(1 - x²) からなり，両者は x = ±1 の点 (-1, 1)，(1, 1) でつながる。上側は (0, 1) を
通り，x = ±1/√2 で最高点 (±1/√2, √2) に達する。下側は x = 0 で最も低くなり，その点は (0, -1)。 -/
theorem part1 :
    let upper : ℝ → ℝ := fun x ↦ |x| + √(1 - x ^ 2)
    let lower : ℝ → ℝ := fun x ↦ |x| - √(1 - x ^ 2)
    (∀ x y, (x, y) ∈ C ↔ (-x, y) ∈ C) ∧
      C = {p | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 = upper p.1} ∪
        {p | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 = lower p.1} ∧
      {x ∈ Set.Icc (-1) 1 | upper x = lower x} = {-1, 1} ∧ upper (-1) = 1 ∧ upper 1 = 1 ∧
      upper 0 = 1 ∧
      {x ∈ Set.Icc (-1) 1 | IsMaxOn upper (Set.Icc (-1) 1) x} = {-(1 / √2), 1 / √2} ∧
      upper (1 / √2) = √2 ∧
      {x ∈ Set.Icc (-1) 1 | IsMinOn lower (Set.Icc (-1) 1) x} = {0} ∧ lower 0 = -1 := by
  sorry

/-- (2) 曲線 C で囲まれた部分の面積は π。 -/
theorem part2 : (volume region).toReal = π := by
  sorry

end NyushiMath.Kobe.Y2025.Science.Problem03
