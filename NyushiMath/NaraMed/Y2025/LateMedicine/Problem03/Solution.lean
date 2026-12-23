module

public import Mathlib

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem03/README.md)

実数の組 (a, b, c) を `ℝ × ℝ × ℝ` の元で表す。
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem03

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- a，b，c の条件：a > 0，b > 0，c > 0，a + b + c = k。 -/
def Admissible (k a b c : ℝ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = k

/-- 3点 A(a, 0, 0)，B(0, b, 0)，C(0, 0, c) を通る平面 H(a, b, c)。 -/
noncomputable def H (a b c : ℝ) : AffineSubspace ℝ Space :=
  affineSpan ℝ {!₂[a, 0, 0], !₂[0, b, 0], !₂[0, 0, c]}

/-- 平面 H(a, b, c) と原点 O(0, 0, 0) との距離 d(a, b, c)。 -/
noncomputable def d (a b c : ℝ) : ℝ := Metric.infDist !₂[0, 0, 0] (H a b c : Set Space)

/-- (2) の対象：条件を満たす (a, b, c) に対する d(a, b, c) の値全体。 -/
def distances (k : ℝ) : Set ℝ := {y | ∃ a b c, Admissible k a b c ∧ d a b c = y}

/-- (2) の対象：条件を満たす (a, b, c) のうち，d(a, b, c) を最大にするもの全体。 -/
def maximizers (k : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {(a, b, c) | Admissible k a b c ∧ IsGreatest (distances k) (d a b c)}

/-- (1) d(a, b, c) = abc/√(a²b² + b²c² + c²a²)。 -/
theorem part1 {k a b c : ℝ} (h : Admissible k a b c) :
    d a b c = a * b * c / √(a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) := by
  sorry

/-- (2) d(a, b, c) が最大となるのは a = b = c = k/3 のときで，最大値は k/(3√3)。 -/
theorem part2 {k : ℝ} (hk : 0 < k) :
    maximizers k = {(k / 3, k / 3, k / 3)} ∧ IsGreatest (distances k) (k / (3 * √3)) := by
  sorry

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem03
