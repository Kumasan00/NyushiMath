module

public import Mathlib

/-!
# 東北大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Humanities.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = x⁴ - x²。 -/
def f (x : ℝ) : ℝ := x ^ 4 - x ^ 2

/-- 曲線 y = f(x)。 -/
def curve : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 L は x 軸と平行：L は y = c の形の直線。 -/
def IsHorizontal (L : Set (ℝ × ℝ)) : Prop := ∃ c, L = {X | X.2 = c}

/-- ℓ の条件：x 軸と平行な直線 ℓ は曲線 y = f(x) 上の相異なる2点における接線である。 -/
def IsDoubleTangent (ℓ : Set (ℝ × ℝ)) : Prop :=
  IsHorizontal ℓ ∧ ∃ s t, s ≠ t ∧ tangent s = ℓ ∧ tangent t = ℓ

/-- m の条件：直線 m は ℓ と異なり，曲線 y = f(x) とちょうど2つの共有点をもち，x 軸と平行。 -/
def IsSecant (ℓ m : Set (ℝ × ℝ)) : Prop :=
  m ≠ ℓ ∧ (m ∩ curve).encard = 2 ∧ IsHorizontal m

/-- 直線 L と曲線 y = f(x) で囲まれる部分：曲線上にも L 上にもない点のうち，曲線と L を
横切らずに行ける範囲（曲線と L の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（面積は変わらない）。 -/
def enclosed (L : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∉ curve ∪ L ∧ Bornology.IsBounded (connectedComponentIn (curve ∪ L)ᶜ p)}

/-- 直線 L と曲線 y = f(x) で囲まれる部分の面積。 -/
noncomputable def area (L : Set (ℝ × ℝ)) : ℝ := (volume (enclosed L)).toReal

/-- (1) f は x = 0 で極大値 0，x = ±√2/2 で極小値 -1/4 をとる。グラフは y 軸に関して対称で，
f は x ≤ -√2/2 で減少，-√2/2 ≤ x ≤ 0 で増加，0 ≤ x ≤ √2/2 で減少，x ≥ √2/2 で増加する。
f(x) = 0 となるのは x = -1, 0, 1 で，x = 0 では f'(0) = 0（x 軸に接する）。
x → ±∞ で f(x) → ∞。 -/
theorem part1 :
    IsLocalMax f 0 ∧ f 0 = 0 ∧
      IsLocalMin f (-(√2 / 2)) ∧ f (-(√2 / 2)) = -1 / 4 ∧
      IsLocalMin f (√2 / 2) ∧ f (√2 / 2) = -1 / 4 ∧
      (∀ x, f (-x) = f x) ∧
      StrictAntiOn f (Set.Iic (-(√2 / 2))) ∧ StrictMonoOn f (Set.Icc (-(√2 / 2)) 0) ∧
      StrictAntiOn f (Set.Icc 0 (√2 / 2)) ∧ StrictMonoOn f (Set.Ici (√2 / 2)) ∧
      {x | f x = 0} = {-1, 0, 1} ∧ deriv f 0 = 0 ∧
      Tendsto f atTop atTop ∧ Tendsto f atBot atTop := by
  sorry

/-- (2) 直線 ℓ の方程式は y = -1/4。 -/
theorem part2 (ℓ : Set (ℝ × ℝ)) : IsDoubleTangent ℓ ↔ ℓ = {X | X.2 = -1 / 4} := by
  sorry

/-- (3) 直線 ℓ と曲線で囲まれる部分の面積 S，直線 m と曲線で囲まれる部分の面積 T について，
T/S > √2 が成り立つ。 -/
theorem part3 (ℓ m : Set (ℝ × ℝ)) (hℓ : IsDoubleTangent ℓ) (hm : IsSecant ℓ m) :
    √2 < area m / area ℓ := by
  sorry

end NyushiMath.Tohoku.Y2026.Humanities.Problem04
