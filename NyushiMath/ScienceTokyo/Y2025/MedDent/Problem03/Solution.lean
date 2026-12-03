module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/MedDent/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.MedDent.Problem03

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 曲線 C₁: y = a^x の式。 -/
noncomputable def f₁ (a x : ℝ) : ℝ := a ^ x

/-- 曲線 C₂: y = log_a x の式。 -/
noncomputable def f₂ (a x : ℝ) : ℝ := logb a x

/-- 曲線 C₁: y = a^x。 -/
def C₁ (a : ℝ) : Set Plane := {P | P 1 = f₁ a (P 0)}

/-- 曲線 C₂: y = log_a x（定義域は x > 0）。 -/
def C₂ (a : ℝ) : Set Plane := {Q | 0 < Q 0 ∧ Q 1 = f₂ a (Q 0)}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (f : ℝ → ℝ) (t : ℝ) : Set Plane :=
  {X | X 1 = deriv f t * (X 0 - t) + f t}

/-- 原点 O を通る傾き k の直線 y = kx。 -/
def lineO (k : ℝ) : Set Plane := {X | X 1 = k * X 0}

/-- △ABC が正三角形：3辺の長さが等しく，三角形なので辺の長さは正（このとき3点は相異なり，
同一直線上にない）。 -/
def IsEquilateral (A B C : Plane) : Prop :=
  0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C A

/-- (1) O を通る傾き k の直線が C₁ に接するのは a = e^(k/e) のときであり，
接点の座標は (1/log a, e)。 -/
theorem part1 (a k : ℝ) (ha : 1 < a) :
    ((∃ t, lineO k = tangent (f₁ a) t) ↔ a = exp (k / exp 1)) ∧
      ∀ t, lineO k = tangent (f₁ a) t → !₂[t, f₁ a t] = !₂[1 / log a, exp 1] := by
  sorry

/-- (2) O を通る直線が C₂ に接するのは，接点の座標が (e, 1/log a) のときである。 -/
theorem part2 (a t : ℝ) (ha : 1 < a) (ht : 0 < t) :
    (∃ m, lineO m = tangent (f₂ a) t) ↔
      !₂[t, f₂ a t] = !₂[exp 1, 1 / log a] := by
  sorry

/-- (3) △OPQ が正三角形となる P, Q の組の個数は，1 < a < e^((2 - √3)/e) のとき 4，
a = e^((2 - √3)/e) のとき 3，e^((2 - √3)/e) < a < e^((2 + √3)/e) のとき 2，
a = e^((2 + √3)/e) のとき 1，a > e^((2 + √3)/e) のとき 0。 -/
theorem part3 (a : ℝ) (ha : 1 < a) :
    {PQ : Plane × Plane | PQ.1 ∈ C₁ a ∧ PQ.2 ∈ C₂ a ∧ IsEquilateral O PQ.1 PQ.2}.encard =
      if a < exp ((2 - √3) / exp 1) then 4
      else if a = exp ((2 - √3) / exp 1) then 3
      else if a < exp ((2 + √3) / exp 1) then 2
      else if a = exp ((2 + √3) / exp 1) then 1
      else 0 := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.MedDent.Problem03
