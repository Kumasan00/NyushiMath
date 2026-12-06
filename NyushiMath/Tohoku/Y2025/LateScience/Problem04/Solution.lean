module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = kx²e^(-x)。 -/
noncomputable def f (k x : ℝ) : ℝ := k * x ^ 2 * exp (-x)

/-- 曲線 y = h(x) の x = t における接線：点 (t, h(t)) を通り，傾きが微分係数 h'(t) の直線。 -/
noncomputable def tangent (h : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv h t * (X.1 - t) + h t}

/-- 直線 y = x。 -/
def line : Set (ℝ × ℝ) := {X | X.2 = X.1}

/-- 条件：曲線 y = f(x) が直線 y = x に接している（直線 y = x が，曲線のある点における接線である）。 -/
def IsTangent (k : ℝ) : Prop := ∃ t, tangent (f k) t = line

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 曲線 y = f(x)。 -/
def curve (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = f k p.1}

/-- 曲線 y = f(x) と直線 y = x で囲まれた部分：曲線上にも直線上にもない点のうち，曲線と直線を
横切らずに行ける範囲（曲線と直線の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（面積は変わらない）。 -/
def enclosed (k : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∉ curve k ∪ line ∧ Bornology.IsBounded (connectedComponentIn (curve k ∪ line)ᶜ p)}

/-- 囲まれた部分の面積 S。 -/
noncomputable def area (k : ℝ) : ℝ := (volume (enclosed k)).toReal

/-- (1) 曲線 y = f(x) が直線 y = x に接するのは k = e のときに限る。 -/
theorem part1 (k : ℝ) (hk : 0 < k) : IsTangent k ↔ k = exp 1 := by
  sorry

/-- (2) f(x) = x²e^(1-x) であり，f は x ≤ 0 で減少，0 ≤ x ≤ 2 で増加，x ≥ 2 で減少し，
x = 0 で極小値 0，x = 2 で極大値 4/e をとる。x < 2 - √2，x > 2 + √2 で下に凸，
2 - √2 < x < 2 + √2 で上に凸であり，変曲点は (2 - √2, (6 - 4√2)e^(-1 + √2)) と
(2 + √2, (6 + 4√2)e^(-1 - √2)) の2点で，y 座標は (6 - 4√2)e^(-1 + √2) < (6 + 4√2)e^(-1 - √2)。
x → ∞ で f(x) → 0（漸近線 y = 0），x → -∞ で f(x) → ∞。 -/
theorem part2 (k : ℝ) (hk : 0 < k) (h : IsTangent k) :
    (∀ x, f k x = x ^ 2 * exp (1 - x)) ∧
      StrictAntiOn (f k) (Set.Iic 0) ∧ StrictMonoOn (f k) (Set.Icc 0 2) ∧
      StrictAntiOn (f k) (Set.Ici 2) ∧
      IsLocalMin (f k) 0 ∧ f k 0 = 0 ∧ IsLocalMax (f k) 2 ∧ f k 2 = 4 / exp 1 ∧
      StrictConvexOn ℝ (Set.Iio (2 - √2)) (f k) ∧
      StrictConcaveOn ℝ (Set.Ioo (2 - √2) (2 + √2)) (f k) ∧
      StrictConvexOn ℝ (Set.Ioi (2 + √2)) (f k) ∧
      {Q | IsInflectionPoint (f k) Q} =
        {(2 - √2, (6 - 4 * √2) * exp (-1 + √2)), (2 + √2, (6 + 4 * √2) * exp (-1 - √2))} ∧
      (6 - 4 * √2) * exp (-1 + √2) < (6 + 4 * √2) * exp (-1 - √2) ∧
      Tendsto (f k) atTop (𝓝 0) ∧ Tendsto (f k) atBot atTop := by
  sorry

/-- (3) 曲線 y = f(x) と直線 y = x で囲まれた部分の面積は S = 11/2 - 2e。 -/
theorem part3 (k : ℝ) (hk : 0 < k) (h : IsTangent k) : area k = 11 / 2 - 2 * exp 1 := by
  sorry

end NyushiMath.Tohoku.Y2025.LateScience.Problem04
