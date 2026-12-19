module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem05

open MeasureTheory Real EuclideanGeometry

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O(0, 0, 0)。 -/
def O : Space := 0

/-- 点 A(0, 0, 2)。 -/
def A : Space := !₂[0, 0, 2]

/-- 点 B₁(2, -2, 0)。 -/
def B₁ : Space := !₂[2, -2, 0]

/-- 点 B₂(2, 2, 0)。 -/
def B₂ : Space := !₂[2, 2, 0]

/-- 点 B₃(-2, 2, 0)。 -/
def B₃ : Space := !₂[-2, 2, 0]

/-- 点 B₄(-2, -2, 0)。 -/
def B₄ : Space := !₂[-2, -2, 0]

/-- 四角錐 A-B₁B₂B₃B₄：5 点 A，B₁，B₂，B₃，B₄ の凸包。 -/
def pyramid : Set Space := convexHull ℝ {A, B₁, B₂, B₃, B₄}

/-- 四角錐 A-B₁B₂B₃B₄ の側面：4 つの三角形 AB₁B₂，AB₂B₃，AB₃B₄，AB₄B₁（それぞれ 3 頂点の凸包）の
和集合。 -/
def pyramidSide : Set Space :=
  convexHull ℝ {A, B₁, B₂} ∪ convexHull ℝ {A, B₂, B₃} ∪ convexHull ℝ {A, B₃, B₄} ∪
    convexHull ℝ {A, B₄, B₁}

/-- 円 C：xy 平面上の点で，原点からの距離が 1 であるもの全体。 -/
def C : Set Space := {X | X 2 = 0 ∧ dist X O = 1}

/-- 円 C を周とする円板（D の底面）：xy 平面上の点で，原点からの距離が 1 以下であるもの全体。 -/
def baseDisk : Set Space := {X | X 2 = 0 ∧ dist X O ≤ 1}

/-- 直円柱 D：底面の点 X と，X を z 軸の正の向きに 2 だけ平行移動した点（底面に垂直に高さ 2。
もう 1 つの底面は平面 z = 2 上にあり，A を含む）を結ぶ線分（母線）の和集合。 -/
def D : Set Space := {P | ∃ X ∈ baseDisk, P ∈ segment ℝ X (X + !₂[0, 0, 2])}

/-- D の側面：円 C 上の点 X と，X を z 軸の正の向きに 2 だけ平行移動した点を結ぶ線分（母線）の
和集合。 -/
def cylinderSide : Set Space := {P | ∃ X ∈ C, P ∈ segment ℝ X (X + !₂[0, 0, 2])}

/-- 四角錐 A-B₁B₂B₃B₄ と直円柱 D の共通部分 E。 -/
def E : Set Space := pyramid ∩ D

/-- 平面 z = t。 -/
def plane (t : ℝ) : Set Space := {X | X 2 = t}

/-- (1) の対象：平面 z = t において，四角錐の側面と D の側面がちょうど 8 個の共有点をもつような t
全体。 -/
def eightPoints : Set ℝ := {t | (plane t ∩ pyramidSide ∩ cylinderSide).encard = 8}

/-- 点 P：平面 z = t において四角錐の側面と D の側面が共有する点のうち，△AB₁B₂ 上にあり，y 座標が
正であるもの。 -/
def IsP (t : ℝ) (P : Space) : Prop :=
  P ∈ plane t ∩ pyramidSide ∩ cylinderSide ∧ P ∈ convexHull ℝ {A, B₁, B₂} ∧ 0 < P 1

/-- 点 Q：平面 z = t において四角錐の側面と D の側面が共有する点のうち，△AB₁B₂ 上にあり，y 座標が
負であるもの。 -/
def IsQ (t : ℝ) (Q : Space) : Prop :=
  Q ∈ plane t ∩ pyramidSide ∩ cylinderSide ∧ Q ∈ convexHull ℝ {A, B₁, B₂} ∧ Q 1 < 0

/-- 点 R(0, 0, t)。 -/
def R (t : ℝ) : Space := !₂[0, 0, t]

/-- t が (1) の範囲にあるとき，点 P，Q が存在する。 -/
theorem exists_isP_isQ {t : ℝ} (ht : t ∈ eightPoints) : ∃ P Q, IsP t P ∧ IsQ t Q := by
  sorry

/-- (1) 平面 z = t において四角錐の側面と D の側面がちょうど 8 個の共有点をもつような t の範囲は
1 < t < 2 - √2/2。 -/
theorem part1 : eightPoints = Set.Ioo 1 (2 - √2 / 2) := by
  sorry

/-- (2)(i) t が (1) の範囲にあり，∠PRQ = 2θ のとき，t = 2 - cos θ。 -/
theorem part2_1 {t : ℝ} (ht : t ∈ eightPoints) {P Q : Space} (hP : IsP t P) (hQ : IsQ t Q)
    {θ : ℝ} (hθ : ∠ P (R t) Q = 2 * θ) : t = 2 - cos θ := by
  sorry

/-- (2)(ii) t が (1) の範囲にあり，∠PRQ = 2θ のとき，平面 z = t による E の切り口の面積
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は S = π - 4θ + 2 sin 2θ。 -/
theorem part2_2 {t : ℝ} (ht : t ∈ eightPoints) {P Q : Space} (hP : IsP t P) (hQ : IsQ t Q)
    {θ : ℝ} (hθ : ∠ P (R t) Q = 2 * θ) :
    (μHE[2] (plane t ∩ E)).toReal = π - 4 * θ + 2 * sin (2 * θ) := by
  sorry

/-- (3) E の体積は V = 2π - 4√2/3。 -/
theorem part3 : (volume E).toReal = 2 * π - 4 * √2 / 3 := by
  sorry

end NyushiMath.YNU.Y2025.LateScience.Problem05
