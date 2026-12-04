module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem04

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(0, 3, -5)。 -/
def A : Space := !₂[0, 3, -5]

/-- 点 B(5, -2, 10)。 -/
def B : Space := !₂[5, -2, 10]

/-- OP→ = s{(1 - t)OA→ + tOB→}，s ≥ 0，1/5 ≤ t ≤ 3/5 で定まる点 P が存在する範囲 D。 -/
def D : Set Space :=
  {P | ∃ s t : ℝ, 0 ≤ s ∧ 1 / 5 ≤ t ∧ t ≤ 3 / 5 ∧
    P - O = s • ((1 - t) • (A - O) + t • (B - O))}

/-- 平面 α 上の，中心 c，半径 r の円：α 上の点で c からの距離が r であるもの全体。 -/
def circle (α : AffineSubspace ℝ Space) (c : Space) (r : ℝ) : Set Space :=
  {P | P ∈ α ∧ dist P c = r}

/-- 中心 c を含む平面 α 上の，中心 c，半径 10√2 の円が D に含まれる。 -/
def IsCircleInD (α : AffineSubspace ℝ Space) (c : Space) : Prop :=
  Module.finrank ℝ α.direction = 2 ∧ c ∈ α ∧ circle α c (10 * √2) ⊆ D

/-- 問いの対象：D に含まれる半径 10√2 の円のうち，中心と原点との距離が最小となるもの C の中心。 -/
def centerC : Set Space :=
  {c | ∃ α, IsCircleInD α c ∧ ∀ α' c', IsCircleInD α' c' → dist c O ≤ dist c' O}

/-- 円 C の中心は (14, 10, 2)。 -/
theorem main : centerC = {!₂[14, 10, 2]} := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem04
