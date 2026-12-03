module

public import Mathlib

/-!
# 一橋大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem03/README.md)

3次関数 f(x) は次数がちょうど 3 の `ℝ[X]` の元とし，x の関数としては `f.eval` で表す。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem03

open Polynomial

/-- 条件 (i)(ii)(iii)：f(x) は3次関数で 3 次の項の係数は 1，f(x) は x = α と x = β において
極値をとり，-2 ≤ α ≤ -1 かつ 1 ≤ β ≤ 2。 -/
def Cond (f : ℝ[X]) (α β : ℝ) : Prop :=
  f.natDegree = 3 ∧ f.coeff 3 = 1 ∧
    IsLocalExtr f.eval α ∧ IsLocalExtr f.eval β ∧
    -2 ≤ α ∧ α ≤ -1 ∧ 1 ≤ β ∧ β ≤ 2

/-- 2点 (α, f(α)), (β, f(β)) を通る直線の傾き k のとり得る値の範囲は -8 ≤ k ≤ -2 である。 -/
theorem main (k : ℝ) :
    (∃ (f : ℝ[X]) (α β : ℝ), Cond f α β ∧ (f.eval β - f.eval α) / (β - α) = k) ↔
      k ∈ Set.Icc (-8) (-2) := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem03
