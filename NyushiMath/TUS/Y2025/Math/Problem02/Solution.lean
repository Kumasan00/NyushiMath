module

public import Mathlib

/-!
# 東京理科大学 2025年度入試 理学部第一部 数学科・応用数学科指定 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/Math/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.Math.Problem02

open MeasureTheory
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 関数 f(x) = ax²。 -/
def f (a x : ℝ) : ℝ := a * x ^ 2

/-- 曲線 y = f(x)。 -/
def curve (a : ℝ) : Set Plane := {X | X 1 = f a (X 0)}

/-- 曲線 y = f(x) 上の点 P(t, f(t))。 -/
noncomputable def P (a t : ℝ) : Plane := !₂[t, f a t]

/-- 点 P における曲線 y = f(x) の法線 ℓ：P を通り，P における接線（方向ベクトル (1, f'(t))）に
垂直な直線。すなわち，ベクトル X - P が (1, f'(t)) と直交する点 X 全体。 -/
noncomputable def normal (a t : ℝ) : Set Plane :=
  {X | ⟪X - P a t, !₂[1, deriv (f a) t]⟫_ℝ = 0}

/-- Q は，直線 ℓ と曲線 y = f(x) の共有点のうち，点 P と異なるもの。 -/
def IsQ (a t : ℝ) (Q : Plane) : Prop := Q ∈ normal a t ∩ curve a ∧ Q ≠ P a t

/-- (2) の対象：点 P が t > 0 の範囲で動くとき，点 Q の x 座標 q が最大となるときの t と Q の組
(t, Q) 全体。 -/
def maximizers (a : ℝ) : Set (ℝ × Plane) :=
  {p | (0 < p.1 ∧ IsQ a p.1 p.2) ∧ ∀ t Q, 0 < t → IsQ a t Q → Q 0 ≤ p.2 0}

/-- R は直線 y = k と ℓ の交点。 -/
def IsR (a k t : ℝ) (R : Plane) : Prop := R 1 = k ∧ R ∈ normal a t

/-- 不等式 2/a ≥ y ≥ f(x) の表す領域 D。 -/
def D (a : ℝ) : Set Plane := {X | 2 / a ≥ X 1 ∧ X 1 ≥ f a (X 0)}

/-- 点 P が t ≥ 0 の範囲で動くとき，領域 D のなかで直線 ℓ が通る部分。 -/
noncomputable def swept (a : ℝ) : Set Plane := D a ∩ ⋃ (t : ℝ) (_ : 0 ≤ t), normal a t

/-- 領域 D のなかで直線 ℓ が通る部分の面積 S(a)。 -/
noncomputable def S (a : ℝ) : ℝ := (volume (swept a)).toReal

/-- (5) の変数 u の関数 a = ue^(-3u)。 -/
noncomputable def aOf (u : ℝ) : ℝ := u * Real.exp (-3 * u)

/-- (5) の対象：u > 0 の範囲で，a = ue^(-3u) のときの面積 S(a) が最小となる u 全体。 -/
def minimizers : Set ℝ := {u | 0 < u ∧ ∀ v, 0 < v → S (aOf u) ≤ S (aOf v)}

/-- (1) 直線 ℓ の方程式は，t ≠ 0 のとき y = -(x - t)/(2at) + at²，t = 0 のとき x = 0。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (t ≠ 0 → normal a t = {X | X 1 = -(X 0 - t) / (2 * a * t) + a * t ^ 2}) ∧
      (t = 0 → normal a t = {X | X 0 = 0}) := by
  sorry

/-- t > 0 のとき，直線 ℓ と曲線 y = f(x) の共有点で点 P と異なるもの Q がただ1つ存在する。 -/
theorem existsUnique_isQ {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : ∃! Q, IsQ a t Q := by
  sorry

/-- (2) q が最大となるときの点 Q の y 座標は 2/a，q の最大値を与える t の値は 1/(√2 a)
（かつそのときだけ）。 -/
theorem part2 {a : ℝ} (ha : 0 < a) :
    (fun p ↦ (p.1, p.2 1)) '' maximizers a = {(1 / (√2 * a), 2 / a)} := by
  sorry

/-- 直線 y = k と ℓ の交点 R がただ1つ存在する。 -/
theorem existsUnique_isR (a k t : ℝ) : ∃! R, IsR a k t R := by
  sorry

/-- (3) 点 P が t ≥ 0 の範囲で動くときの点 R の x 座標 r の最小値は，k ≤ 1/(2a) のとき 0，
k > 1/(2a) のとき -√6(2ak - 1)^(3/2)/(9a)。 -/
theorem part3 {a : ℝ} (ha : 0 < a) (k : ℝ) :
    (k ≤ 1 / (2 * a) → IsLeast {r | ∃ t R, 0 ≤ t ∧ IsR a k t R ∧ R 0 = r} 0) ∧
      (1 / (2 * a) < k → IsLeast {r | ∃ t R, 0 ≤ t ∧ IsR a k t R ∧ R 0 = r}
        (-(√6 * (2 * a * k - 1) ^ ((3 : ℝ) / 2)) / (9 * a))) := by
  sorry

/-- (4) 領域 D のなかで直線 ℓ が通る部分の面積は S(a) = 29√2/(15a²)。 -/
theorem part4 {a : ℝ} (ha : 0 < a) : S a = 29 * √2 / (15 * a ^ 2) := by
  sorry

/-- (5) S(a) が最小となる u はただ1つで u = 1/3，そのときの S(a) の値は (87√2/5)e²。 -/
theorem part5 :
    minimizers = {1 / 3} ∧ S (aOf (1 / 3)) = 87 * √2 / 5 * Real.exp 1 ^ 2 := by
  sorry

end NyushiMath.TUS.Y2025.Math.Problem02
