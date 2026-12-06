module

public import Mathlib

/-!
# 東北大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = n log x（定義域は x > 0）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := n * log x

/-- 関数 g(x) = a xⁿ。 -/
def g (n : ℕ) (a x : ℝ) : ℝ := a * x ^ n

/-- 曲線 y = h(x) の x = t における接線：点 (t, h(t)) を通り，傾きが微分係数 h'(t) の直線。 -/
noncomputable def tangent (h : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv h t * (X.1 - t) + h t}

/-- 条件：曲線 y = f(x) と y = g(x) が x = t（t > 0）に共有点をもち，その共有点における
2つの曲線の接線が一致する。 -/
def CommonTangent (n : ℕ) (a t : ℝ) : Prop :=
  0 < t ∧ f n t = g n a t ∧ tangent (f n) t = tangent (g n a) t

/-- 2つの曲線と x 軸で囲まれた部分（t は共有点の x 座標）：0 < x ≤ t で，x 軸と y = f(x) の
上側，y = g(x) の下側にある点全体。 -/
def region (n : ℕ) (a t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioc 0 t ∧ 0 ≤ p.2 ∧ f n p.1 ≤ p.2 ∧ p.2 ≤ g n a p.1}

/-- 囲まれた部分の面積。 -/
noncomputable def area (n : ℕ) (a t : ℝ) : ℝ := (volume (region n a t)).toReal

/-- (1) 2曲線が共有点をもち，そこで接線が一致するのは a = 1/e のときである。 -/
theorem part1 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    (∃ t, CommonTangent n a t) ↔ a = 1 / exp 1 := by
  sorry

/-- (2) 2曲線と x 軸で囲まれた部分の面積は S_n = n²/(n + 1) e^(1/n) - n である。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (t : ℝ) (h : CommonTangent n a t) :
    area n a t = (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n := by
  sorry

/-- (3) (2) で求めた S_n について lim_{n → ∞} S_n = 0 である。 -/
theorem part3 (S : ℕ → ℝ)
    (hS : ∀ n, 0 < n → ∃ a t, 0 < a ∧ CommonTangent n a t ∧ S n = area n a t) :
    Tendsto S atTop (𝓝 0) := by
  sorry

end NyushiMath.Tohoku.Y2025.Science.Problem04
