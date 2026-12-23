module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/Science/Problem02/README.md)

(3) の被積分関数は t = 0，-1 で定義されないので，不定積分は定義域を分ける3つの区間
t < -1，-1 < t < 0，t > 0 のそれぞれで考える（積分定数は区間ごとにとる）。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.Science.Problem02

open MeasureTheory Set Real Filter Topology

/-- f(x) = (3eˣ - 1)/(eˣ + 1)²。 -/
noncomputable def f (x : ℝ) : ℝ := (3 * exp x - 1) / (exp x + 1) ^ 2

/-- (1) f(x) の極大値は 9/16 で，極小値はない。 -/
theorem part1 :
    f '' {x | IsLocalMax f x} = {9 / 16} ∧ f '' {x | IsLocalMin f x} = ∅ := by
  sorry

/-- (2) y = f(x) の値域は -1 < y ≤ 9/16。 -/
theorem part2 : range f = Ioc (-1) (9 / 16) := by
  sorry

/-- (3) の不定積分を考える区間：t < -1，-1 < t < 0，t > 0。 -/
def domains : Set (Set ℝ) := {Iio (-1), Ioo (-1) 0, Ioi 0}

/-- (3) I = ∫ 1/(t(t + 1)) dt = log |t/(t + 1)| + C，
J = ∫ 1/(t(t + 1)²) dt = log |t/(t + 1)| + 1/(t + 1) + C（C は積分定数）：定義域の各区間 s で
F' = 1/(t(t + 1)) となる F は log |t/(t + 1)| + C の形の関数に限り，J も同様。 -/
theorem part3 (s : Set ℝ) (hs : s ∈ domains) (I J : ℝ → ℝ) :
    ((∀ t ∈ s, HasDerivAt I (1 / (t * (t + 1))) t) ↔
      ∃ C, ∀ t ∈ s, I t = log |t / (t + 1)| + C) ∧
    ((∀ t ∈ s, HasDerivAt J (1 / (t * (t + 1) ^ 2)) t) ↔
      ∃ C, ∀ t ∈ s, J t = log |t / (t + 1)| + 1 / (t + 1) + C) := by
  sorry

/-- 曲線 y = f(x)（x ≤ M の部分）。 -/
def curve (M : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ M ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 直線 x = M。 -/
def lineM (M : ℝ) : Set (ℝ × ℝ) := {p | p.1 = M}

/-- x ≤ M の範囲で曲線 y = f(x) と x 軸および直線 x = M で囲まれた領域：曲線（x ≤ M の部分），
x 軸，直線 x = M のいずれの上にもない点のうち，これらを横切らずに行ける範囲（3つの和集合の補集合の
連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (M : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve M ∪ xAxis ∪ lineM M ∧
    Bornology.IsBounded (connectedComponentIn (curve M ∪ xAxis ∪ lineM M)ᶜ p)}

/-- 領域の面積 S(M)。 -/
noncomputable def S (M : ℝ) : ℝ := (volume (region M)).toReal

/-- (4) (ア) S(0) = 1 - log 2。 -/
theorem part4_1 : S 0 = 1 - log 2 := by
  sorry

/-- (4) (イ) M → ∞ のとき S(M) → 3 - log 4。 -/
theorem part4_2 : Tendsto S atTop (𝓝 (3 - log 4)) := by
  sorry

end NyushiMath.UEC.Y2026.Science.Problem02
