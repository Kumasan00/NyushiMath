module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem02

open MeasureTheory

/-- 図形 D：連立不等式 0 < x ≦ 1，0 ≦ y ≦ log(1/x) で定まる領域と，y 軸の y ≧ 0 の部分を
合わせたもの。 -/
def D : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.log (1 / p.1)} ∪ {p | p.1 = 0 ∧ 0 ≤ p.2}

/-- 三角形 PQR（3点 P，Q，R は一直線上にない）が D に含まれる：頂点だけでなく，
三角形の周と内部の全体が D に含まれる。 -/
def IsTriangleInD (P Q R : ℝ × ℝ) : Prop :=
  AffineIndependent ℝ ![P, Q, R] ∧ convexHull ℝ {P, Q, R} ⊆ D

/-- 三角形 PQR の面積。 -/
noncomputable def area (P Q R : ℝ × ℝ) : ℝ := (volume (convexHull ℝ {P, Q, R})).toReal

/-- D に含まれる三角形の面積の最大値は 2/e である。 -/
theorem main :
    IsGreatest {S | ∃ P Q R, IsTriangleInD P Q R ∧ area P Q R = S} (2 / Real.exp 1) := by
  sorry

end NyushiMath.Waseda.Y2025.SciEng.Problem02
