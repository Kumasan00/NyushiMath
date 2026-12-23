module

public import Mathlib

/-!
# 滋賀医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem03

/-- xy 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C：xy = k²（x > 0）。 -/
def C (k : ℝ) : Set Plane := {X | X 0 * X 1 = k ^ 2 ∧ 0 < X 0}

/-- C 上の点で，点 (a, a) との距離が最小となるような点全体。 -/
def nearest (a k : ℝ) : Set Plane := {X ∈ C k | ∀ Y ∈ C k, dist X !₂[a, a] ≤ dist Y !₂[a, a]}

/-- 点 P の条件：C 上の点で，点 (a, a) との距離が最小となるような点のうち，x 座標が最大のもの。 -/
def IsP (a k : ℝ) (P : Plane) : Prop := P ∈ nearest a k ∧ ∀ X ∈ nearest a k, X 0 ≤ P 0

/-- (1) a/2 ≦ k < a のとき，P はただ1つ存在し，その座標は (k, k)。 -/
theorem part1 {a k : ℝ} (ha : 0 < a) (hk : a / 2 ≤ k) (hka : k < a) (P : Plane) :
    IsP a k P ↔ P = !₂[k, k] := by
  sorry

/-- (2) 0 < k < a/2 のとき，P はただ1つ存在し，その座標は
((a + √(a² - 4k²))/2, (a - √(a² - 4k²))/2)。 -/
theorem part2 {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hka : k < a / 2) (P : Plane) :
    IsP a k P ↔ P = !₂[(a + √(a ^ 2 - 4 * k ^ 2)) / 2, (a - √(a ^ 2 - 4 * k ^ 2)) / 2] := by
  sorry

/-- (3) の対象：k が 0 < k < a の範囲を動くときの P の軌跡。 -/
def locus (a : ℝ) : Set Plane := {P | ∃ k, 0 < k ∧ k < a ∧ IsP a k P}

/-- (3) P の軌跡は，点 (a/2, a/2) と点 (a, 0) を結ぶ線分と，点 (a/2, a/2) と点 (a, a) を結ぶ線分を
合わせたものから，2点 (a, 0)，(a, a) を除いたもの（点 (a/2, a/2) は含む）。 -/
theorem part3 {a : ℝ} (ha : 0 < a) :
    locus a = (segment ℝ !₂[a / 2, a / 2] !₂[a, 0] ∪ segment ℝ !₂[a / 2, a / 2] !₂[a, a]) \
      {!₂[a, 0], !₂[a, a]} := by
  sorry

end NyushiMath.ShigaMed.Y2026.Medicine.Problem03
