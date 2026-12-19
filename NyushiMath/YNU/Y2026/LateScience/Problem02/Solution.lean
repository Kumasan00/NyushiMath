module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem02

open Filter Topology

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 条件 (ii)：3 辺の長さがそれぞれ x，y，z である三角形が存在する：平面上の 3 点 A，B，C で，
一直線上になく，BC = x，CA = y，AB = z となるものがある。 -/
def ExistsTriangle (x y z : ℝ) : Prop :=
  ∃ A B C : Plane, AffineIndependent ℝ ![A, B, C] ∧ dist B C = x ∧ dist C A = y ∧ dist A B = z

/-- (i) をみたす正の整数の組 (x, y, z) 全体：x，y，z は正の整数で x + y + z = n。 -/
def triples (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n}

/-- (i) かつ (ii) をみたす正の整数の組 (x, y, z) 全体。 -/
def triangleTriples (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ ExistsTriangle x y z}

/-- a_n：(i) をみたす組 (x, y, z) の個数。 -/
noncomputable def a (n : ℕ) : ℕ := (triples n).ncard

/-- b_n：(i) かつ (ii) をみたす組 (x, y, z) の個数。 -/
noncomputable def b (n : ℕ) : ℕ := (triangleTriples n).ncard

/-- (2) の対象：(i) かつ (ii) をみたす組 (x, y, z) について，x がとりうる値全体。 -/
def xValues (n : ℕ) : Set ℚ := (fun p : ℤ × ℤ × ℤ ↦ (p.1 : ℚ)) '' triangleTriples n

/-- (1) a₇ = 15，b₇ = 6。 -/
theorem part1 : a 7 = 15 ∧ b 7 = 6 := by
  sorry

/-- (2) x の最大値は，n が奇数のとき (n - 1)/2，n が 6 以上の偶数のとき n/2 - 1 で，n = 4 のときは
(i) かつ (ii) をみたす組が存在しない。 -/
theorem part2 (n : ℕ) (hn : 3 ≤ n) :
    (Odd n → IsGreatest (xValues n) (((n : ℚ) - 1) / 2)) ∧
      (Even n → 6 ≤ n → IsGreatest (xValues n) ((n : ℚ) / 2 - 1)) ∧
      (n = 4 → triangleTriples n = ∅) := by
  sorry

/-- (3) a_n = (n - 1)(n - 2)/2 で，b_n は，n が奇数のとき (n + 1)(n - 1)/8，n が偶数のとき
(n - 2)(n - 4)/8。 -/
theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 ∧
      (Odd n → (b n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) - 1) / 8) ∧
      (Even n → (b n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 4) / 8) := by
  sorry

/-- (4) b_n/a_n → 1/4（n → ∞）。 -/
theorem part4 : Tendsto (fun n ↦ (b n : ℝ) / a n) atTop (𝓝 (1 / 4)) := by
  sorry

end NyushiMath.YNU.Y2026.LateScience.Problem02
