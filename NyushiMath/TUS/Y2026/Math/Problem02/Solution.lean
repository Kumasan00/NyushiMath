module

public import Mathlib

/-!
# 東京理科大学 2026年度入試 理学部第一部 数学科・応用数学科指定 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/Math/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.Math.Problem02

open MeasureTheory
open scoped Real

/-- y ≥ x² + z² かつ x ≥ y² + z² をみたす点 (x, y, z) の全体からなる立体 D。 -/
def D : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ≥ p.1 ^ 2 + p.2.2 ^ 2 ∧ p.1 ≥ p.2.1 ^ 2 + p.2.2 ^ 2}

/-- 平面 z = k。 -/
def plane (k : ℝ) : Set (ℝ × ℝ × ℝ) := {p | p.2.2 = k}

/-- (3)(a) の対象：立体 D と平面 z = k が共有点をもつような実数 k 全体。 -/
def heights : Set ℝ := {k | (D ∩ plane k).Nonempty}

/-- 平面 z = k で立体 D を切った切り口（平面 z = k 上の点 (x, y, k) を (x, y) で表す）。 -/
def crossSection (k : ℝ) : Set (ℝ × ℝ) := {q | (q.1, q.2, k) ∈ D}

/-- (1) y = x² + a と x = y² + a をともにみたし，かつ x ≠ y である実数 x，y が存在するような a の範囲は
a < -3/4。 -/
theorem part1 (a : ℝ) :
    (∃ x y : ℝ, y = x ^ 2 + a ∧ x = y ^ 2 + a ∧ x ≠ y) ↔ a < -3 / 4 := by
  sorry

/-- (2) y = x² + a と x = y² + a をともにみたし，かつ x = y である実数 x，y が存在するような a の範囲は
a ≤ 1/4。 -/
theorem part2 (a : ℝ) :
    (∃ x y : ℝ, y = x ^ 2 + a ∧ x = y ^ 2 + a ∧ x = y) ↔ a ≤ 1 / 4 := by
  sorry

/-- (3)(a) 立体 D と平面 z = k が共有点をもつための k の範囲は -1/2 ≤ k ≤ 1/2。 -/
theorem part3_1 : heights = Set.Icc (-1 / 2) (1 / 2) := by
  sorry

/-- (3)(b) k が (a) の条件をみたすとき，平面 z = k で D を切った切り口の面積は (1/3)(1 - 4k²)^(3/2)。 -/
theorem part3_2 {k : ℝ} (hk : k ∈ heights) :
    (volume (crossSection k)).toReal = 1 / 3 * (1 - 4 * k ^ 2) ^ ((3 : ℝ) / 2) := by
  sorry

/-- (3)(c) 立体 D の体積は π/16。 -/
theorem part3_3 : (volume D).toReal = π / 16 := by
  sorry

end NyushiMath.TUS.Y2026.Math.Problem02
