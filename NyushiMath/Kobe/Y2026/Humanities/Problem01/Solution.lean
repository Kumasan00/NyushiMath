module

public import Mathlib

/-!
# 神戸大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Humanities.Problem01

/-- 関数 f(x) = x³。 -/
def f (x : ℝ) : ℝ := x ^ 3

/-- C：y = x³ のグラフ。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 点 P(-1, -1)。 -/
def P : ℝ × ℝ := (-1, -1)

/-- 直線 ℓ：y = ax + t。 -/
def line (a t : ℝ) : Set (ℝ × ℝ) := {p | p.2 = a * p.1 + t}

/-- 条件：直線 ℓ: y = ax + t は P を通り，C と相異なる 3 つの共有点 P, A, B をもつ。 -/
def Cond (a t : ℝ) (A B : ℝ × ℝ) : Prop :=
  P ∈ line a t ∧ C ∩ line a t = {P, A, B} ∧ P ≠ A ∧ P ≠ B ∧ A ≠ B

/-- C の x = s における接線：点 (s, f(s)) を通り，傾きが微分係数 f'(s) の直線。 -/
noncomputable def tangent (s : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f s * (X.1 - s) + f s}

/-- (3) の対象：ℓ が条件を満たして動くときの，A における接線 ℓ_A と B における接線 ℓ_B の
交点 Q 全体。 -/
noncomputable def locus : Set (ℝ × ℝ) :=
  {Q | ∃ a t A B, Cond a t A B ∧ tangent A.1 ∩ tangent B.1 = {Q}}

/-- (1) t のとりうる値の範囲は -1/4 < t < 2 または 2 < t。 -/
theorem part1 (t : ℝ) :
    (∃ a A B, Cond a t A B) ↔ t ∈ Set.Ioo (-1 / 4) 2 ∪ Set.Ioi 2 := by
  sorry

/-- 条件を満たす ℓ, A, B が存在する（例：t = 0 のとき ℓ: y = x，A(0, 0)，B(1, 1)）。 -/
theorem exists_cond : ∃ a t A B, Cond a t A B := by
  sorry

/-- (2) A, B の x 座標を α, β とすると，αβ = -t，α² + β² = 2t + 1。 -/
theorem part2 (a t : ℝ) (A B : ℝ × ℝ) (h : Cond a t A B) :
    A.1 * B.1 = -t ∧ A.1 ^ 2 + B.1 ^ 2 = 2 * t + 1 := by
  sorry

/-- (3) Q の軌跡は放物線 y = (9/2)(x - 2/3)² のうち 1/2 < x < 2 または 2 < x の部分。 -/
theorem part3 :
    locus = {Q | Q.2 = 9 / 2 * (Q.1 - 2 / 3) ^ 2 ∧ Q.1 ∈ Set.Ioo (1 / 2) 2 ∪ Set.Ioi 2} := by
  sorry

end NyushiMath.Kobe.Y2026.Humanities.Problem01
