module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem04

open MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 放物線 C: y = 2x² - x - 2。 -/
def C : Set Plane := {p | p 1 = 2 * p 0 ^ 2 - p 0 - 2}

/-- 直線 l: y = x - 2。 -/
def l : Set Plane := {p | p 1 = p 0 - 2}

/-- 放物線 C と直線 l で囲まれた領域：C 上にも l 上にもない点のうち，C と l を横切らずに
行ける範囲（C と l の和集合の補集合の連結成分）が有界であるもの全体。境界は含めない
（面積・体積は変わらない）。 -/
def region : Set Plane :=
  {p | p ∉ C ∪ l ∧ Bornology.IsBounded (connectedComponentIn (C ∪ l)ᶜ p)}

/-- C 上の点 P(k, 2k² - k - 2)。 -/
noncomputable def P (k : ℝ) : Plane := !₂[k, 2 * k ^ 2 - k - 2]

/-- 点 Q(0, -2)。 -/
noncomputable def Q : Plane := !₂[0, -2]

/-- H は点 X から直線 l へ引いた垂線と l の交点：H は l 上にあり，XH ⊥ l
（l 上のどの点 Y についても XH→ · HY→ = 0）。 -/
def IsFoot (X H : Plane) : Prop := H ∈ l ∧ ∀ Y ∈ l, inner ℝ (X - H) (Y - H) = 0

/-- 座標平面を座標空間の xy 平面とみなす埋め込み (x, y) ↦ (x, y, 0)。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- 領域を直線 l のまわりに一回転させてできる立体：領域の点 p から l へ引いた垂線と l の交点を
H とし，p を l のまわりに角 θ だけ回転した点 H + cos θ · HP→ + sin θ · |HP| (0, 0, 1)
（(0, 0, 1) は平面に垂直な単位ベクトル）全体。 -/
def solid : Set Space :=
  {q | ∃ p ∈ region, ∃ H, IsFoot p H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed p - embed H) + (sin θ * dist p H) • !₂[0, 0, 1]}

/-- 平面のどの点 X からも，直線 l へ垂線を引くことができる（交点 H が存在する）。 -/
theorem exists_isFoot (X : Plane) : ∃ H, IsFoot X H := by
  sorry

/-- (1) 放物線 C と直線 l で囲まれた領域の面積は 1/3。 -/
theorem part1 : (volume region).toReal = 1 / 3 := by
  sorry

/-- (2) 0 ≤ k ≤ 1 のとき，PH = √2 k(1 - k)，QH = √2 k²。 -/
theorem part2 (k : ℝ) (hk : k ∈ Set.Icc 0 1) (H : Plane) (hH : IsFoot (P k) H) :
    dist (P k) H = √2 * k * (1 - k) ∧ dist Q H = √2 * k ^ 2 := by
  sorry

/-- (3) 放物線 C と直線 l で囲まれた領域を l のまわりに一回転させてできる立体の体積は
√2 π / 15。 -/
theorem part3 : (volume solid).toReal = √2 * π / 15 := by
  sorry

end NyushiMath.Kyushu.Y2026.LateScience.Problem04
