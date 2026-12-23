module

public import Mathlib

/-!
# 京都府立医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = (x - 1)/x²（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := (x - 1) / x ^ 2

/-- 曲線 C：y = f(x)（x > 0）。 -/
def C : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = f p.1}

/-- C 上の点 P(t, f(t))（t > 0）。 -/
noncomputable def P (t : ℝ) : ℝ × ℝ := (t, f t)

/-- 点 P における C の接線 ℓ：点 P(t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def ell (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- (2) の対象：ℓ と C の P 以外の共有点全体。 -/
noncomputable def otherPoints (t : ℝ) : Set (ℝ × ℝ) := (ell t ∩ C) \ {P t}

/-- ℓ と C で囲まれる部分：ℓ 上にも C 上にもない点のうち，ℓ と C を横切らずに行ける範囲
（ℓ と C の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (t : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ ell t ∪ C ∧ Bornology.IsBounded (connectedComponentIn (ell t ∪ C)ᶜ p)}

open Classical in
/-- 面積 S(t)：ℓ と C で囲まれる部分の面積。ただし，P 以外に ℓ と C の共有点が存在しないときは
S(t) = 0 とする。 -/
noncomputable def S (t : ℝ) : ℝ :=
  if (otherPoints t).Nonempty then (volume (region t)).toReal else 0

/-- (1) x > 0 において，f(x) が極大となるのは x = 2 だけで極大値は 1/4，極小値はない。グラフの
変曲点は (3, 2/9) だけである。 -/
theorem part1 :
    {x ∈ Set.Ioi 0 | IsLocalMax f x} = {2} ∧ f 2 = 1 / 4 ∧
      {x ∈ Set.Ioi 0 | IsLocalMin f x} = ∅ ∧
      {Q | 0 < Q.1 ∧ IsInflectionPoint f Q} = {(3, 2 / 9)} := by
  sorry

/-- (2) ℓ と C の P 以外の共有点が存在するための条件は 2 < t < 3 または 3 < t で，このとき
共有点はただ1つ (t/(t - 2), 2(t - 2)/t²) である。 -/
theorem part2 (t : ℝ) (ht : 0 < t) :
    ((otherPoints t).Nonempty ↔ (2 < t ∧ t < 3) ∨ 3 < t) ∧
      ((2 < t ∧ t < 3) ∨ 3 < t →
        otherPoints t = {(t / (t - 2), 2 * (t - 2) / t ^ 2)}) := by
  sorry

/-- (3) t → ∞ のとき S(t) - log t → -5/2。 -/
theorem part3 : Tendsto (fun t ↦ S t - log t) atTop (𝓝 (-(5 / 2))) := by
  sorry

end NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem04
