module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem02

open MeasureTheory Set

/-- f(x) = x³。 -/
def f (x : ℝ) : ℝ := x ^ 3

/-- 4 点 (k - 1, f(k - 1)), (k + 1, f(k - 1)), (k + 1, f(k + 1)), (k - 1, f(k + 1)) を頂点とする
長方形（周と内部）。 -/
def rect (k : ℝ) : Set (ℝ × ℝ) := Icc (k - 1) (k + 1) ×ˢ Icc (f (k - 1)) (f (k + 1))

/-- 長方形の中で y = f(x) のグラフの下側にある部分。 -/
def below (k : ℝ) : Set (ℝ × ℝ) := {p | p ∈ rect k ∧ p.2 ≤ f p.1}

/-- 長方形の面積 S。 -/
noncomputable def S (k : ℝ) : ℝ := (volume (rect k)).toReal

/-- 長方形の中でグラフの下側にある部分の面積 T。 -/
noncomputable def T (k : ℝ) : ℝ := (volume (below k)).toReal

/-- m = T/S。 -/
noncomputable def m (k : ℝ) : ℝ := T k / S k

/-- 問いの対象：k のとき m が最大となる。 -/
def IsMaximizer (k : ℝ) : Prop := IsGreatest (m '' univ) (m k)

/-- m の最大値は (3 + √3)/6 で，そのときの k の値は -√3/3。 -/
theorem main :
    IsGreatest (m '' univ) ((3 + √3) / 6) ∧ (∀ k, IsMaximizer k ↔ k = -√3 / 3) := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem02
