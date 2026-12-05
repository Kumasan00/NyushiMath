module

public import Mathlib

/-!
# 名古屋大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Science.Problem01

open MeasureTheory EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
def O : Plane := 0

/-- 曲線 C（y = 1/x の第1象限の部分）上の点 (x, 1/x)。 -/
noncomputable def pt (x : ℝ) : Plane := !₂[x, 1 / x]

/-- 条件：0 < a < 1，a < b。 -/
def Admissible (a b : ℝ) : Prop := 0 < a ∧ a < 1 ∧ a < b

/-- θ = ∠BOA（A = (a, 1/a)，B = (b, 1/b)）。 -/
noncomputable def θ (a b : ℝ) : ℝ := ∠ (pt b) O (pt a)

/-- 2直線 OA，OB と C で囲まれた部分：角 AOB の内部または周上（OA→, OB→ の非負結合）で，
C より原点側（y ≤ 1/x）にある点全体。 -/
noncomputable def region (a b : ℝ) : Set Plane :=
  {P | (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ P = s • pt a + t • pt b) ∧ P 1 ≤ 1 / P 0}

/-- 面積 S。 -/
noncomputable def S (a b : ℝ) : ℝ := (volume (region a b)).toReal

/-- (1) S = log b - log a。 -/
theorem part1 {a b : ℝ} (h : Admissible a b) : S a b = log b - log a := by
  sorry

/-- (2) θ = π/4 のとき，b = √((1 + a²)/(1 - a²))。 -/
theorem part2 {a b : ℝ} (h : Admissible a b) (hθ : θ a b = π / 4) :
    b = √((1 + a ^ 2) / (1 - a ^ 2)) := by
  sorry

/-- (3) の対象：A，B が θ = π/4 をみたしながら動くときの S の値全体。 -/
def values3 : Set ℝ := {v | ∃ a b, Admissible a b ∧ θ a b = π / 4 ∧ S a b = v}

/-- (3) の対象：a のとき S が最小となる。 -/
def IsMinimizer3 (a : ℝ) : Prop :=
  ∃ b, Admissible a b ∧ θ a b = π / 4 ∧ IsLeast values3 (S a b)

/-- (3) S の最小値を与える a の値は √(√2 - 1)。 -/
theorem part3 (a : ℝ) : IsMinimizer3 a ↔ a = √(√2 - 1) := by
  sorry

end NyushiMath.Nagoya.Y2026.Science.Problem01
