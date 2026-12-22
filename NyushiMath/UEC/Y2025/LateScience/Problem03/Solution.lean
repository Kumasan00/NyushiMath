module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem03/README.md)

a→ = AD→，b→ = BC→，c→ = EF→ はそれぞれ `D - A`，`C - B`，`F - E` で表す。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem03

open MeasureTheory RealInnerProductSpace Affine

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 設定：ABCD は四面体（4点 A，B，C，D は同一平面上にない）で，辺 AD，BC 上にそれぞれ点 E，F が
あって，線分 EF は辺 AD，BC の両方と垂直である。 -/
def Setting (A B C D E F : Space) : Prop :=
  AffineIndependent ℝ ![A, B, C, D] ∧ E ∈ segment ℝ A D ∧ F ∈ segment ℝ B C ∧
    ⟪F - E, D - A⟫ = 0 ∧ ⟪F - E, C - B⟫ = 0

/-- (2) 以降の条件：|a→| = |c→| = 5，|b→| = 6，|a→ - b→| = 7。 -/
def Norms (A B C D E F : Space) : Prop :=
  ‖D - A‖ = 5 ∧ ‖F - E‖ = 5 ∧ ‖C - B‖ = 6 ∧ ‖(D - A) - (C - B)‖ = 7

/-- (3) の点：R は辺 AB を t : 1 - t に内分する点，S，T はそれぞれ辺 BD，AC 上の点で
RS ∥ AD，RT ∥ BC。 -/
def IsRST (t : ℝ) (A B C D R S T : Space) : Prop :=
  R = AffineMap.lineMap A B t ∧ S ∈ segment ℝ B D ∧ T ∈ segment ℝ A C ∧
    line[ℝ, R, S] ∥ line[ℝ, A, D] ∧ line[ℝ, R, T] ∥ line[ℝ, B, C]

/-- (3) の切り口：四面体 ABCD（4点の凸包）と，3点 R，S，T を通る平面の共通部分。 -/
noncomputable def cut (A B C D R S T : Space) : Set Space :=
  (affineSpan ℝ {R, S, T} : Set Space) ∩ convexHull ℝ {A, B, C, D}

/-- 条件（(2) 以降の条件も含む）を満たす四面体 ABCD と点 E，F が存在する：E(0, 0, 0)，F(0, 0, 5)，
A(-5/2, 0, 0)，D(5/2, 0, 0)，B(-3/5, -6√6/5, 5)，C(3/5, 6√6/5, 5)。 -/
theorem exists_setting : ∃ A B C D E F : Space, Setting A B C D E F ∧ Norms A B C D E F := by
  sorry

/-- 0 < t < 1 のとき，(3) の点 R，S，T が存在する。 -/
theorem exists_isRST {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) : ∃ R S T, IsRST t A B C D R S T := by
  sorry

/-- (4) の点 G（(3) の切り口と線分 EF の交点）が存在する。 -/
theorem exists_G {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    ∃ G, G ∈ cut A B C D R S T ∧ G ∈ segment ℝ E F := by
  sorry

/-- (1) 辺 AD，BC 上の点 P，Q が EP→ = r a→，FQ→ = s b→ を満たすとき PQ→ = -r a→ + s b→ + c→。
さらに，辺 AD，BC 上の点 P，Q について，線分 PQ の長さは P = E，Q = F のときに最小となり，
最小となるのはそのときに限る。 -/
theorem part1 {A B C D E F : Space} (h : Setting A B C D E F) :
    (∀ (P Q : Space) (r s : ℝ), P ∈ segment ℝ A D → Q ∈ segment ℝ B C →
      P - E = r • (D - A) → Q - F = s • (C - B) →
        Q - P = -r • (D - A) + s • (C - B) + (F - E)) ∧
      ∀ P ∈ segment ℝ A D, ∀ Q ∈ segment ℝ B C,
        dist E F ≤ dist P Q ∧ (dist P Q = dist E F → P = E ∧ Q = F) := by
  sorry

/-- (2) a→ · b→ = 6。 -/
theorem part2 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) :
    ⟪D - A, C - B⟫ = 6 := by
  sorry

/-- (3) 切り口（平行四辺形）の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は
u(t) = 12√6 t(1 - t)。 -/
theorem part3 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    (μHE[2] (cut A B C D R S T)).toReal = 12 * √6 * t * (1 - t) := by
  sorry

/-- (4) 切り口と線分 EF の交点 G について，EG = ℓ(t) = 5t。 -/
theorem part4 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) {G : Space}
    (hG : G ∈ cut A B C D R S T) (hGEF : G ∈ segment ℝ E F) :
    dist E G = 5 * t := by
  sorry

/-- (5) 四面体 ABCD（4点の凸包）の体積は 10√6。 -/
theorem part5 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) :
    (volume (convexHull ℝ ({A, B, C, D} : Set Space))).toReal = 10 * √6 := by
  sorry

end NyushiMath.UEC.Y2025.LateScience.Problem03
