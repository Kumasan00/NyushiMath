module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem05

open MeasureTheory Real
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の式：x = g(y)，g(y) = y²。 -/
def g (y : ℝ) : ℝ := y ^ 2

/-- 曲線 C: x = y²。 -/
def C : Set Plane := {P | P 0 = g (P 1)}

/-- 点 (t², t) における C の法線 ℓ：点 (t², t) を通り，その点における C の接線
（方向ベクトル (g'(t), 1)）に垂直な直線。すなわち，ベクトル P - (t², t) が (g'(t), 1) と
直交する点 P 全体。 -/
noncomputable def normal (t : ℝ) : Set Plane :=
  {P | ⟪P - !₂[t ^ 2, t], !₂[deriv g t, 1]⟫_ℝ = 0}

/-- 直線 x = 1。 -/
def lineX1 : Set Plane := {P | P 0 = 1}

/-- 曲線 C と直線 x = 1 で囲まれる領域 D：C 上にも直線 x = 1 上にもない点のうち，C と直線
x = 1 を横切らずに行ける範囲（C と直線 x = 1 の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def D : Set Plane :=
  closure {P | P ∉ C ∪ lineX1 ∧ Bornology.IsBounded (connectedComponentIn (C ∪ lineX1)ᶜ P)}

/-- 実数 t が t ≤ 0 をみたしながら動くとき，法線 ℓ が通過する領域 E。 -/
noncomputable def E : Set Plane := ⋃ (t : ℝ) (_ : t ≤ 0), normal t

/-- (1) 法線 ℓ の方程式は y = -2tx + 2t³ + t。 -/
theorem part1 (t : ℝ) : normal t = {P | P 1 = -2 * t * P 0 + 2 * t ^ 3 + t} := by
  sorry

/-- (2) D と E の共通部分は，0 ≤ x ≤ 1/2 では -√x ≤ y ≤ 0，1/2 ≤ x ≤ 1 では
-√x ≤ y ≤ (√6/9)(2x - 1)^(3/2) の部分。 -/
theorem part2 :
    D ∩ E = {P | (P 0 ∈ Set.Icc 0 (1 / 2) ∧ P 1 ∈ Set.Icc (-√(P 0)) 0) ∨
      (P 0 ∈ Set.Icc (1 / 2) 1 ∧
        P 1 ∈ Set.Icc (-√(P 0)) (√6 / 9 * (2 * P 0 - 1) ^ ((3 : ℝ) / 2)))} := by
  sorry

/-- (3) D と E の共通部分の面積は 2/3 + √6/45。 -/
theorem part3 : (volume (D ∩ E)).toReal = 2 / 3 + √6 / 45 := by
  sorry

end NyushiMath.YNU.Y2025.Science.Problem05
