module

public import Mathlib

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem02

open EuclideanGeometry

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- AB = AC = 2，cos∠BAC = 1/5 なる三角形 ABC。 -/
def Triangle (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A B = 2 ∧ dist A C = 2 ∧ Real.cos (∠ B A C) = 1 / 5

/-- P は辺 AC を n 等分する n - 1 個の点（A から数えて k 番目，k = 1, …, n - 1）の一つ。 -/
def IsP (n : ℕ) (A C P : Plane) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ P = AffineMap.lineMap A C (k / n : ℝ)

/-- Q は点 A から直線 BP におろした垂線と直線 BC との交点。 -/
def IsQ (A B C P Q : Plane) : Prop :=
  Q ∈ line[ℝ, B, C] ∧ inner ℝ (Q - A) (P - B) = 0

/-- 問題の設定：三角形 ABC と点 P，Q。 -/
def Setting (n : ℕ) (A B C P Q : Plane) : Prop :=
  Triangle A B C ∧ IsP n A C P ∧ IsQ A B C P Q

/-- 条件を満たす三角形 ABC が存在する。 -/
theorem exists_triangle : ∃ A B C, Triangle A B C := by
  sorry

/-- 三角形 ABC と等分点 P のとり方によらず，垂線と直線 BC の交点 Q がただ1つ存在する。 -/
theorem existsUnique_isQ {n : ℕ} {A B C P : Plane} (hT : Triangle A B C) (hP : IsP n A C P) :
    ∃! Q, IsQ A B C P Q := by
  sorry

/-- (2) の設定（Q が辺 BC を 2 : 1 に内分する）を満たす配置が存在する。 -/
theorem exists_setting_two_one :
    ∃ n A B C P Q, Setting n A B C P Q ∧ Q = AffineMap.lineMap B C (2 / 3 : ℝ) := by
  sorry

/-- (1) Q が辺 BC 上にないとき，n として考えられる最小値は 6 である。 -/
theorem part1 :
    IsLeast {n : ℕ | ∃ A B C P Q, Setting n A B C P Q ∧ Q ∉ segment ℝ B C} 6 := by
  sorry

/-- (2) Q が辺 BC を 2 : 1 に内分するとき，AB→ · AQ→ = 28/15，AP = 14/11 である。 -/
theorem part2 {n : ℕ} {A B C P Q : Plane} (h : Setting n A B C P Q)
    (hQ : Q = AffineMap.lineMap B C (2 / 3 : ℝ)) :
    inner ℝ (B - A) (Q - A) = 28 / 15 ∧ dist A P = 14 / 11 := by
  sorry

/-- (3) n が 5 で割って 1 余る数のとき，P をうまくとれば，Q は辺 BC を内分し，辺 BC の長さは
線分 QC の長さの整数倍になる。等分点 P がとれるのは n ≧ 2 のときだけなので（n = 1 では
n - 1 = 0 個），問題文の前提として 2 ≦ n を仮定する。 -/
theorem part3 {n : ℕ} (hn : 2 ≤ n) (hmod : n % 5 = 1) {A B C : Plane} (hT : Triangle A B C) :
    ∃ P Q, IsP n A C P ∧ IsQ A B C P Q ∧ Sbtw ℝ B Q C ∧
      ∃ m : ℤ, dist B C = m * dist Q C := by
  sorry

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem02
