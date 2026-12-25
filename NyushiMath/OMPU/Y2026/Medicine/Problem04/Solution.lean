module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem04

open MeasureTheory Set Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ベクトル v を反時計回りに角 φ だけ回転したベクトル（φ < 0 なら時計回りに |φ| だけ回転）。 -/
noncomputable def rotate (φ : ℝ) (v : Plane) : Plane :=
  !₂[v 0 * cos φ - v 1 * sin φ, v 0 * sin φ + v 1 * cos φ]

/-- D が最初の位置から角 θ だけ回転したときの中心 C(θ, 1)（最初は (0, 1)）。 -/
def C (θ : ℝ) : Plane := !₂[θ, 1]

/-- 最初に X の位置にある D 上の点の，D が角 θ だけ回転したときの位置：D は x 軸の上側を正の方向へ
転がるので時計回りに回転し，中心からその点へのベクトルは，最初のベクトルを時計回りに角 θ だけ
（反時計回りに -θ だけ）回転したものになる。 -/
noncomputable def roll (θ : ℝ) (X : Plane) : Plane := C θ + rotate (-θ) (X - C 0)

/-- D が角 θ だけ回転したときの定点 P の位置。P は最初 (0, 1 - a) にある。 -/
noncomputable def P (a θ : ℝ) : Plane := roll θ !₂[0, 1 - a]

/-- 曲線 F：D が1回転する（0 ≤ θ ≤ 2π）間に P が描く曲線。 -/
noncomputable def F (a : ℝ) : Set Plane := P a '' Icc 0 (2 * π)

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- 直線 x = c。 -/
def vertical (c : ℝ) : Set Plane := {X | X 0 = c}

/-- (3) の境界：曲線 F，x 軸，直線 x = 0，直線 x = 2π の和集合。 -/
noncomputable def boundary (a : ℝ) : Set Plane := F a ∪ xAxis ∪ vertical 0 ∪ vertical (2 * π)

/-- F と x 軸，直線 x = 0，x = 2π で囲まれる図形：境界（F，x 軸，2直線）上にない点のうち，境界を
横切らずに行ける範囲（境界の補集合の連結成分）が有界であるもの全体の閉包（囲まれる図形は境界を
含む）。 -/
def region (a : ℝ) : Set Plane :=
  closure {X | X ∉ boundary a ∧ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ X)}

/-- 囲まれる図形を x 軸の周りに1回転させてできる立体：図形の点 (x, y) を x 軸の周りに角 φ だけ
回転した点 (x, y cos φ, y sin φ) 全体。 -/
def solid (a : ℝ) : Set Space :=
  {q | ∃ X ∈ region a, ∃ φ : ℝ, q = !₂[X 0, X 1 * cos φ, X 1 * sin φ]}

/-- `roll` は滑らない回転になっている：D の周上で最初の接点 (0, 0) から反時計回りに弧の長さ θ だけ
進んだ点 (sin θ, 1 - cos θ) は，D が角 θ だけ回転したとき x 軸との接点 (θ, 0) に来る
（転がった弧の長さと接点の進んだ距離が等しい）。 -/
theorem roll_contact (θ : ℝ) : roll θ !₂[sin θ, 1 - cos θ] = !₂[θ, 0] := by
  ext i
  fin_cases i
  · simp [roll, rotate, C]
    ring
  · simp [roll, rotate, C]
    linear_combination -sin_sq_add_cos_sq θ

/-- (1) D が最初の位置から角 θ だけ回転したときの点 P の座標 (x, y) は
x = θ - a sin θ，y = 1 - a cos θ。 -/
theorem part1 {a θ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hθ : θ ∈ Icc 0 (2 * π)) :
    P a θ = !₂[θ - a * sin θ, 1 - a * cos θ] := by
  sorry

/-- (2) F は 0 ≤ x ≤ 2π で定義された連続関数 y = f(x) のグラフで，(0, 1 - a) から (π, 1 + a) まで
増加し，そこから (2π, 1 - a) まで減少する。直線 x = π に関して対称で，両端 x = 0，2π と最高点
x = π で接線は水平（微分係数が 0。両端では片側の微分係数）である。 -/
theorem part2 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∃ f : ℝ → ℝ, F a = {X | X 0 ∈ Icc 0 (2 * π) ∧ X 1 = f (X 0)} ∧
      ContinuousOn f (Icc 0 (2 * π)) ∧
      f 0 = 1 - a ∧ f π = 1 + a ∧ f (2 * π) = 1 - a ∧
      StrictMonoOn f (Icc 0 π) ∧ StrictAntiOn f (Icc π (2 * π)) ∧
      (∀ x ∈ Icc 0 (2 * π), f (2 * π - x) = f x) ∧
      HasDerivWithinAt f 0 (Icc 0 (2 * π)) 0 ∧ HasDerivAt f 0 π ∧
      HasDerivWithinAt f 0 (Icc 0 (2 * π)) (2 * π) := by
  sorry

/-- (3) F と x 軸，直線 x = 0，x = 2π で囲まれる図形を x 軸の周りに1回転させてできる立体の体積は
π²(2 + 3a²)。 -/
theorem part3 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    (volume (solid a)).toReal = π ^ 2 * (2 + 3 * a ^ 2) := by
  sorry

end NyushiMath.OMPU.Y2026.Medicine.Problem04
