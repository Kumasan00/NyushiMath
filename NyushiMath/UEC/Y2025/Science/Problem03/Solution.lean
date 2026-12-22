module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/Science/Problem03/README.md)

点の座標は `ℝ × ℝ` で表す。「P が 2 回通過する点」は，0 ≦ t ≦ π の範囲の異なる 2 つの
時刻で P の位置になる点とする。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.Science.Problem03

open Real Set

/-- 時刻 t における点 P の座標 (cos 5t, cos 6t)。 -/
noncomputable def P (t : ℝ) : ℝ × ℝ := (cos (5 * t), cos (6 * t))

/-- 点 p は，t が 0 ≦ t ≦ π の範囲で動くとき点 P が 2 回通過する点（異なる 2 つの時刻で
P の位置になる）。 -/
def IsDoublePoint (p : ℝ × ℝ) : Prop :=
  ∃ t₁ ∈ Icc 0 π, ∃ t₂ ∈ Icc 0 π, t₁ ≠ t₂ ∧ P t₁ = p ∧ P t₂ = p

/-- 点 M の条件：P が 2 回通過する点で，y 軸上の y < 0 の部分にある。 -/
def IsM (M : ℝ × ℝ) : Prop :=
  IsDoublePoint M ∧ M.1 = 0 ∧ M.2 < 0

/-- 点 B の条件：P が 2 回通過する点で，第 3 象限にあり，点 M と y 座標が等しい。 -/
def IsB (M B : ℝ × ℝ) : Prop :=
  IsDoublePoint B ∧ B.1 < 0 ∧ B.2 < 0 ∧ B.2 = M.2

/-- 点 A：t = α₁ = π/30 のときの P の位置。 -/
noncomputable def A : ℝ × ℝ := P (π / 30)

/-- 条件を満たす点 M は存在する。 -/
theorem exists_isM : ∃ M, IsM M := by
  sorry

/-- 条件を満たす点 M，B は存在する。 -/
theorem exists_isB : ∃ M B, IsM M ∧ IsB M B := by
  sorry

/-- (1) 点 M の y 座標は 1/4 - (1/4)√5。 -/
theorem part1 (M : ℝ × ℝ) (hM : IsM M) : M.2 = 1 / 4 - 1 / 4 * √5 := by
  sorry

/-- (2) 0 ≦ t ≦ π で cos 6t = cos(π/5) の解は t = π/30，9π/30，11π/30，19π/30，21π/30，
29π/30。 -/
theorem part2 :
    {t : ℝ | t ∈ Icc 0 π ∧ cos (6 * t) = cos (π / 5)} =
      {π / 30, 9 * π / 30, 11 * π / 30, 19 * π / 30, 21 * π / 30, 29 * π / 30} := by
  sorry

/-- (3) α₁ < α₂ < π で t = α₂ のときも P が点 A となる α₂ は 11π/30。 -/
theorem part3 : {α₂ : ℝ | π / 30 < α₂ ∧ α₂ < π ∧ P α₂ = A} = {11 * π / 30} := by
  sorry

/-- (4) 点 B の x 座標は -√3/2 で，直線 AB の方程式は y = (√15/6)x + 1/4。 -/
theorem part4 (M B : ℝ × ℝ) (hM : IsM M) (hB : IsB M B) :
    B.1 = -√3 / 2 ∧
      (line[ℝ, A, B] : Set (ℝ × ℝ)) = {p | p.2 = √15 / 6 * p.1 + 1 / 4} := by
  sorry

end NyushiMath.UEC.Y2025.Science.Problem03
