module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 経済学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem05

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Space := !₂[0, 0, 0]

/-- 点 M(4, 0, 0)。 -/
noncomputable def M : Space := !₂[4, 0, 0]

/-- 球面 C：中心 O，半径 1。 -/
noncomputable def C : Set Space := Metric.sphere O 1

/-- 球面 D：中心 M，半径 2。 -/
noncomputable def D : Set Space := Metric.sphere M 2

/-- xy 平面：z 座標が 0 の点全体。 -/
def xyPlane : Set Space := {X | X 2 = 0}

/-- zx 平面：y 座標が 0 の点全体。 -/
def zxPlane : Set Space := {X | X 1 = 0}

/-- (1) の直線：xy 平面上の直線 y = px + q。 -/
def lineXY (p q : ℝ) : Set Space := {X | X ∈ xyPlane ∧ X 1 = p * X 0 + q}

/-- (2) の直線：zx 平面上の直線 z = rx + s。 -/
def lineZX (r s : ℝ) : Set Space := {X | X ∈ zxPlane ∧ X 2 = r * X 0 + s}

/-- (1) の条件：直線 y = px + q は，C と xy 平面が交わってできる円と点 A₁ で接し（共有点は A₁
だけ），D と xy 平面が交わってできる円と点 A₂ で接し，0 < p < 1。 -/
def IsTangentXY (p q : ℝ) (A₁ A₂ : Space) : Prop :=
  lineXY p q ∩ (C ∩ xyPlane) = {A₁} ∧ lineXY p q ∩ (D ∩ xyPlane) = {A₂} ∧ 0 < p ∧ p < 1

/-- (2) の条件：直線 z = rx + s は，C と zx 平面が交わってできる円と点 B₁ で接し（共有点は B₁
だけ），D と zx 平面が交わってできる円と点 B₂ で接し，r < -1。 -/
def IsTangentZX (r s : ℝ) (B₁ B₂ : Space) : Prop :=
  lineZX r s ∩ (C ∩ zxPlane) = {B₁} ∧ lineZX r s ∩ (D ∩ zxPlane) = {B₂} ∧ r < -1

/-- 3点 A₁，A₂，E を通る平面 α。 -/
noncomputable def α (A₁ A₂ E : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A₁, A₂, E}

/-- 3点 B₁，B₂，F を通る平面 β。 -/
noncomputable def β (B₁ B₂ F : Space) : AffineSubspace ℝ Space := affineSpan ℝ {B₁, B₂, F}

/-- α と β が交わってできる直線 ℓ。 -/
noncomputable def ℓ (A₁ A₂ E B₁ B₂ F : Space) : Set Space := α A₁ A₂ E ∩ β B₁ B₂ F

/-- (3)(4) の設定：A₁，A₂ は (1) の接点，B₁，B₂ は (2) の接点，A₁E→ = (0, 0, 1)，
B₁F→ = (0, 1, 0)，G は ℓ と xy 平面の交点，H は ℓ と zx 平面の交点。 -/
def Setting (A₁ A₂ E B₁ B₂ F G H : Space) : Prop :=
  (∃ p q, IsTangentXY p q A₁ A₂) ∧ (∃ r s, IsTangentZX r s B₁ B₂) ∧
    E - A₁ = !₂[0, 0, 1] ∧ F - B₁ = !₂[0, 1, 0] ∧
    G ∈ ℓ A₁ A₂ E B₁ B₂ F ∧ G ∈ xyPlane ∧
    H ∈ ℓ A₁ A₂ E B₁ B₂ F ∧ H ∈ zxPlane

/-- (4) の点 T：OT→ = OG→ + t GH→ を満たす点。 -/
noncomputable def T (G H : Space) (t : ℝ) : Space := O + ((G - O) + t • (H - G))

/-- (4) の △OMT の面積：3頂点の凸包の面積（2次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def area (G H : Space) (t : ℝ) : ℝ :=
  (μHE[2] (convexHull ℝ {O, M, T G H t})).toReal

/-- 設定を満たす点の組が存在する。 -/
theorem exists_setting : ∃ A₁ A₂ E B₁ B₂ F G H : Space, Setting A₁ A₂ E B₁ B₂ F G H := by
  sorry

/-- (1) 条件を満たす p，q の値は p = 1/√15，q = 4/√15。 -/
theorem part1 (p q : ℝ) :
    (∃ A₁ A₂, IsTangentXY p q A₁ A₂) ↔ p = 1 / √15 ∧ q = 4 / √15 := by
  sorry

/-- (2) 条件を満たす r，s の値は r = -3/√7，s = 4/√7。 -/
theorem part2 (r s : ℝ) :
    (∃ B₁ B₂, IsTangentZX r s B₁ B₂) ↔ r = -3 / √7 ∧ s = 4 / √7 := by
  sorry

/-- (3) G の座標は (4/3, 16/(3√15), 0)。 -/
theorem part3 {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) :
    G = !₂[4 / 3, 16 / (3 * √15), 0] := by
  sorry

/-- (4) △OMT の面積が最小となる t の値は t = 7/142。 -/
theorem part4 {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) (t : ℝ) :
    (∀ u, area G H t ≤ area G H u) ↔ t = 7 / 142 := by
  sorry

end NyushiMath.Keio.Y2025.Economics.Problem05
