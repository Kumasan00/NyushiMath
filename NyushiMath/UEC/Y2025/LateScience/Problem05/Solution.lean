module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem05

open Complex Filter Topology

/-- (1) 楕円 3x² + 2y² - 18x - 4y + 23 = 0。 -/
def ellipse : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 3 * p 0 ^ 2 + 2 * p 1 ^ 2 - 18 * p 0 - 4 * p 1 + 23 = 0}

/-- 2点 F₁，F₂ が楕円の焦点である：楕円は F₁，F₂ からの距離の和が一定である点全体。 -/
def IsFoci (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ a : ℝ, ∀ p, p ∈ ellipse ↔ dist p F₁ + dist p F₂ = a

/-- (1) 楕円の焦点は (3, 0)，(3, 2)。 -/
theorem part1 (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) :
    IsFoci F₁ F₂ ↔ ({F₁, F₂} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[3, 0], !₂[3, 2]} := by
  sorry

/-- 3点 p，q，r を頂点とする正三角形：3辺の長さが等しく，三角形なので辺の長さは正
（このとき3点は相異なる）。 -/
def IsEquilateral (p q r : ℂ) : Prop :=
  0 < dist p q ∧ dist p q = dist q r ∧ dist q r = dist r p

/-- (2) A(1 + i)，B(2 - i)，C(z) について △ABC が正三角形となるのは
z = 3/2 ± (√3/2)(2 + i) のとき。 -/
theorem part2 (z : ℂ) :
    IsEquilateral (1 + I) (2 - I) z ↔
      z = 3 / 2 + (Real.sqrt 3 / 2 : ℝ) * (2 + I) ∨
        z = 3 / 2 - (Real.sqrt 3 / 2 : ℝ) * (2 + I) := by
  sorry

/-- (3) (1³ + 2³ + … + n³)³ / {(n + 1)⁵ + (n + 2)⁵ + … + (n + n)⁵}² → 1/7056（n → ∞）。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3) ^ 3 /
        (∑ k ∈ Finset.Icc 1 n, ((n : ℝ) + k) ^ 5) ^ 2) atTop (𝓝 (1 / 7056)) := by
  sorry

/-- [II] 連立不等式 (x - 1)² + (y - 2)² ≤ 4，x ≥ 0 の表す領域。 -/
def D : Set (ℝ × ℝ) := {p | (p.1 - 1) ^ 2 + (p.2 - 2) ^ 2 ≤ 4 ∧ 0 ≤ p.1}

/-- (4) s = x² + y² のとりうる値の範囲は 9 - 4√5 ≤ s ≤ 9 + 4√5。 -/
theorem part4 (s : ℝ) :
    (∃ x y, (x, y) ∈ D ∧ x ^ 2 + y ^ 2 = s) ↔
      s ∈ Set.Icc (9 - 4 * Real.sqrt 5) (9 + 4 * Real.sqrt 5) := by
  sorry

/-- (5) k = 2x + y のとりうる値の範囲は 2 - √3 ≤ k ≤ 4 + 2√5。 -/
theorem part5 (k : ℝ) :
    (∃ x y, (x, y) ∈ D ∧ 2 * x + y = k) ↔
      k ∈ Set.Icc (2 - Real.sqrt 3) (4 + 2 * Real.sqrt 5) := by
  sorry

/-- (6) の対象：D 上で k = 2x + y の値が最大となる点 (x, y) 全体。 -/
def maxPoints : Set (ℝ × ℝ) :=
  {p | p ∈ D ∧ ∀ q ∈ D, 2 * q.1 + q.2 ≤ 2 * p.1 + p.2}

/-- (6) k = 2x + y の値が最大となる点は (1 + 4/√5, 2 + 2/√5)。 -/
theorem part6 : maxPoints = {(1 + 4 / Real.sqrt 5, 2 + 2 / Real.sqrt 5)} := by
  sorry

end NyushiMath.UEC.Y2025.LateScience.Problem05
