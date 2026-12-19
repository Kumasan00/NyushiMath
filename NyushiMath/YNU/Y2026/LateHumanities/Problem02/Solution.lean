module

public import Mathlib
public import NyushiMath.YNU.Y2026.Common.OctahedronVectors.Solution

/-!
# 横浜国立大学 2026年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem02/README.md)

(2) は後期 理系 第3問 (1) と共通。設定と証明は `NyushiMath.YNU.Y2026.Common.OctahedronVectors` にある。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem02

open NyushiMath.YNU.Y2026.Common.OctahedronVectors

/-- 点 P は辺 BC を p : (1 - p) に内分する点。 -/
noncomputable def P (B C : Space) (p : ℝ) : Space := AffineMap.lineMap B C p

/-- 点 Q は辺 AD を 1 : 2 に内分する点。 -/
noncomputable def Q (A D : Space) : Space := AffineMap.lineMap A D (1 / 3 : ℝ)

/-- 点 O，P，Q を通る平面 α。 -/
noncomputable def alpha (O A B C D : Space) (p : ℝ) : AffineSubspace ℝ Space :=
  affineSpan ℝ {O, P B C p, Q A D}

/-- R は平面 α と辺 AE の交点。 -/
def IsR (O A B C D E : Space) (p : ℝ) (R : Space) : Prop :=
  R ∈ alpha O A B C D p ∧ R ∈ segment ℝ A E

/-- S は平面 α と辺 BE の交点。 -/
def IsS (O A B C D E : Space) (p : ℝ) (S : Space) : Prop :=
  S ∈ alpha O A B C D p ∧ S ∈ segment ℝ B E

/-- (5) の対象：正八面体を固定して p が 0 < p < 2/3 を動くときの |ES→| - |ER→| の値全体
（(3) の答えを代入）。 -/
def values (O A B C D E : Space) : Set ℝ :=
  {x | ∃ p ∈ Set.Ioo (0 : ℝ) (2 / 3), ∃ R S, IsR O A B C D E p R ∧ IsS O A B C D E p S ∧
    ‖S - E‖ - ‖R - E‖ = x}

/-- (5) の対象：正八面体を固定したとき，0 < p < 2/3 で，p のときの |ES→| - |ER→| が最小となる
（(3) の答えを代入）。 -/
def IsMinimizer (O A B C D E : Space) (p : ℝ) : Prop :=
  p ∈ Set.Ioo 0 (2 / 3) ∧ ∃ R S, IsR O A B C D E p R ∧ IsS O A B C D E p S ∧
    IsLeast (values O A B C D E) (‖S - E‖ - ‖R - E‖)

/-- 0 < p < 1 のとき，3 点 O，P，Q は同一直線上になく，α は平面である。 -/
theorem affineIndependent_OPQ {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : AffineIndependent ℝ ![O, P B C p, Q A D] := by
  sorry

/-- 0 < p < 2/3 のとき，平面 α は辺 AE，BE と交わる（交点 R，S が存在する）。 -/
theorem exists_isR_isS {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (2 / 3)) :
    (∃ R, IsR O A B C D E p R) ∧ ∃ S, IsS O A B C D E p S := by
  sorry

/-- (1) OD→ = a→ - b→ + c→（a→ = OA→，b→ = OB→，c→ = OC→）。 -/
theorem part1 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    D - O = (A - O) - (B - O) + (C - O) := by
  sorry

/-- (2) OE→ = u a→ + v b→ + w c→ と表すとき，(u, v, w) = (1, 0, 1)。 -/
theorem part2 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) (u v w : ℝ) :
    E - O = u • (A - O) + v • (B - O) + w • (C - O) ↔ (u, v, w) = (1, 0, 1) :=
  Common.OctahedronVectors.part1 h u v w

/-- (3) 0 < p < 1 のとき，平面 α が E を通るのは p = 2/3 のとき。 -/
theorem part3 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : E ∈ alpha O A B C D p ↔ p = 2 / 3 := by
  sorry

/-- (4) 0 < p < 2/3 のとき（(3) の答えを代入），OS→ = (3p/2)a→ + (1 - 3p/2)b→ + (3p/2)c→，
OR→ = a→ + (1/(3(1 - p)))c→。 -/
theorem part4 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (2 / 3)) {R S : Space} (hR : IsR O A B C D E p R)
    (hS : IsS O A B C D E p S) :
    S - O = (3 * p / 2) • (A - O) + (1 - 3 * p / 2) • (B - O) + (3 * p / 2) • (C - O) ∧
      R - O = (A - O) + (1 / (3 * (1 - p))) • (C - O) := by
  sorry

/-- (5) 0 < p < 2/3 のとき |ES→| - |ER→| = 1/(3(1 - p)) - 3p/2 で，その最小値は √2 - 3/2，
そのときの p の値は 1 - √2/3。 -/
theorem part5 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    (∀ p ∈ Set.Ioo (0 : ℝ) (2 / 3), ∀ R S, IsR O A B C D E p R → IsS O A B C D E p S →
      ‖S - E‖ - ‖R - E‖ = 1 / (3 * (1 - p)) - 3 * p / 2) ∧
      IsLeast (values O A B C D E) (√2 - 3 / 2) ∧
      ∀ p, IsMinimizer O A B C D E p ↔ p = 1 - √2 / 3 := by
  sorry

end NyushiMath.YNU.Y2026.LateHumanities.Problem02
