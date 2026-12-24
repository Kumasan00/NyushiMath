module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem03

open Real

/-- 座標空間（座標は `X 0`，`X 1`，`X 2` が順に x，y，z）。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(1, 3, 4)。 -/
def A : Space := !₂[1, 3, 4]

/-- 点 P が動く曲線：xy 平面（z = 0）内の曲線 x = 2y²。 -/
def curveP : Set Space := {P | P 2 = 0 ∧ P 0 = 2 * P 1 ^ 2}

/-- 点 Q が動く曲線：zx 平面（y = 0）内の曲線 x = 2z²。 -/
def curveQ : Set Space := {Q | Q 1 = 0 ∧ Q 0 = 2 * Q 2 ^ 2}

/-- 集合 S：P，Q がそれぞれの曲線上を動くとき，OR→ = OP→ + OQ→ によって定められる点 R の全体。 -/
def S : Set Space := {R | ∃ P ∈ curveP, ∃ Q ∈ curveQ, R = P + Q}

/-- 平面 x = k。 -/
def plane (k : ℝ) : Set Space := {X | X 0 = k}

/-- 平面 x = k 内の，中心 c，半径 r の円：平面 x = k 上の点で c からの距離が r であるもの全体。 -/
def circle (k : ℝ) (c : Space) (r : ℝ) : Set Space := {X | X ∈ plane k ∧ dist X c = r}

/-- x 軸。 -/
def xAxis : Set Space := {X | X 1 = 0 ∧ X 2 = 0}

/-- H は点 A から x 軸に下した垂線 AH の足：H は x 軸上にあり，AH は x 軸（方向ベクトル
(1, 0, 0)）に垂直。 -/
def IsFoot (H : Space) : Prop := H ∈ xAxis ∧ inner ℝ (H - A) (!₂[1, 0, 0] : Space) = 0

/-- 点 X を x 軸の周りに角 θ だけ回転した点：x 座標は変わらず，(y, z) が原点の周りに角 θ だけ
回転する（X が平面 x = 1 上の点なら，平面 x = 1 内での点 (1, 0, 0) を中心とする回転）。 -/
noncomputable def rotate (θ : ℝ) (X : Space) : Space :=
  !₂[X 0, X 1 * cos θ - X 2 * sin θ, X 1 * sin θ + X 2 * cos θ]

/-- 問3 の点 B：A を x 軸の周りに回転した点で，xy 平面（z = 0）上にあり，y 座標が正。 -/
def IsB (B : Space) : Prop := (∃ θ, B = rotate θ A) ∧ B 2 = 0 ∧ 0 < B 1

/-- |AX→|。 -/
noncomputable def distA (X : Space) : ℝ := ‖X - A‖

/-- 問4 の対象：点 X が S 上を動くとき，|AX→| が最小となる X の全体。 -/
def minimizers : Set Space := {X | X ∈ S ∧ IsLeast (distA '' S) (distA X)}

/-- 問1 k > 0 のとき，平面 x = k と S の共通部分は，平面 x = k 内の点 (k, (ア) 0, (イ) 0) を中心とし，
半径 (ウ) √(2k)/2 の円である。 -/
theorem part1 {k : ℝ} (hk : 0 < k) : plane k ∩ S = circle k !₂[k, 0, 0] (√(2 * k) / 2) := by
  sorry

/-- 点 A から x 軸に垂線を下ろせる。 -/
theorem exists_isFoot : ∃ H, IsFoot H := by
  sorry

/-- 問2 点 A から x 軸に下した垂線を AH とするとき，線分 AH の長さは (エ) 5 である。 -/
theorem part2 {H : Space} (hH : IsFoot H) : dist A H = 5 := by
  sorry

/-- 問3 点 A を x 軸の周りに回転して xy 平面上に移した点のうち，y 座標が正となる点 B の座標は
((オ) 1, (カ) 5, (キ) 0) である。 -/
theorem part3 (B : Space) : IsB B ↔ B = !₂[1, 5, 0] := by
  sorry

/-- 問4 点 X が S 上を動くとき，|AX→| は X の座標が ((ク) 2, (ケ) 3/5, (コ) 4/5) のとき（そのときに
限り），最小値 (サ) √17 をとる。 -/
theorem part4 : IsLeast (distA '' S) √17 ∧ minimizers = {!₂[2, 3 / 5, 4 / 5]} := by
  sorry

end NyushiMath.NMS.Y2025.Medicine.Problem03
