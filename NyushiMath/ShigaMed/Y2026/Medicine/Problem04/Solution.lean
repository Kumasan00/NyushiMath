module

public import Mathlib

/-!
# 滋賀医科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem04

open MeasureTheory Real

/-- 曲線 C の式 y = 2x log(x + 1) の右辺（x > 0 で考える）。 -/
noncomputable def curveC (x : ℝ) : ℝ := 2 * x * log (x + 1)

/-- 放物線 D の式 y = x² + bx + c の右辺。 -/
def parabolaD (b c x : ℝ) : ℝ := x ^ 2 + b * x + c

/-- 曲線 C: y = 2x log(x + 1)（x > 0）。 -/
def C : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = curveC p.1}

/-- 放物線 D: y = x² + bx + c。 -/
def D (b c : ℝ) : Set (ℝ × ℝ) := {p | p.2 = parabolaD b c p.1}

/-- 曲線 y = g(x) の x = t における接線：点 (t, g(t)) を通り，傾きが微分係数 g'(t) の直線。 -/
noncomputable def tangent (g : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv g t * (X.1 - t) + g t}

/-- 設定：C と D はちょうど2個の共有点をもち，x 座標が大きい方の共有点 P の x 座標が t で，
C と D は P において共通の接線をもつ。 -/
def Setting (b c t : ℝ) : Prop :=
  (C ∩ D b c).encard = 2 ∧ IsGreatest (Prod.fst '' (C ∩ D b c)) t ∧
    tangent curveC t = tangent (parabolaD b c) t

/-- (1) の関数 f(x) = 2x log(x + 1) - x²（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 2 * x * log (x + 1) - x ^ 2

/-- C と D で囲まれた部分：C 上にも D 上にもない点のうち，C と D を横切らずに行ける範囲
（C と D の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (b c : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ D b c ∧ Bornology.IsBounded (connectedComponentIn (C ∪ D b c)ᶜ p)}

/-- C と D で囲まれた部分の面積 S。 -/
noncomputable def area (b c : ℝ) : ℝ := (volume (region b c)).toReal

/-- (1) x > 0 で f''(x) = 0 となる x は (-1 + √5)/2。 -/
theorem part1 : {x | 0 < x ∧ deriv^[2] f x = 0} = {(-1 + √5) / 2} := by
  sorry

/-- (2) b = 2log(t + 1) + 2t/(t + 1) - 2t，c = t²(t - 1)/(t + 1)。 -/
theorem part2 {b c t : ℝ} (h : Setting b c t) :
    b = 2 * log (t + 1) + 2 * t / (t + 1) - 2 * t ∧ c = t ^ 2 * (t - 1) / (t + 1) := by
  sorry

/-- (3) t のとりうる値の範囲は (-1 + √5)/2 < t < 1。 -/
theorem part3 (t : ℝ) : (∃ b c, Setting b c t) ↔ t ∈ Set.Ioo ((-1 + √5) / 2) 1 := by
  sorry

/-- (4) C と D で囲まれた部分の面積 S のとりうる値の範囲は 0 < S < log 2 - 2/3。 -/
theorem part4 (S : ℝ) :
    (∃ b c t, Setting b c t ∧ area b c = S) ↔ S ∈ Set.Ioo 0 (log 2 - 2 / 3) := by
  sorry

end NyushiMath.ShigaMed.Y2026.Medicine.Problem04
