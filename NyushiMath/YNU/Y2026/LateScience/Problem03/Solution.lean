module

public import Mathlib
public import NyushiMath.YNU.Y2026.Common.OctahedronVectors.Solution

/-!
# 横浜国立大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem03/README.md)

(1) は後期 文系 第2問 (2) と共通。設定と証明は `NyushiMath.YNU.Y2026.Common.OctahedronVectors` にある。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem03

open NyushiMath.YNU.Y2026.Common.OctahedronVectors

/-- 点 P は辺 BC を p : (1 - p) に内分する点（条件 (i)）。 -/
noncomputable def P (B C : Space) (p : ℝ) : Space := AffineMap.lineMap B C p

/-- 点 Q は辺 OA を 1 : 1 に内分する点（条件 (ii)）。 -/
noncomputable def Q (O A : Space) : Space := AffineMap.lineMap O A (1 / 2 : ℝ)

/-- 点 M は線分 PQ の中点。 -/
noncomputable def M (O A B C : Space) (p : ℝ) : Space := midpoint ℝ (P B C p) (Q O A)

/-- H は点 O と点 M を結ぶ直線と，三角形 ABE の周または内部との共有点。 -/
def IsH (O A B C E : Space) (p : ℝ) (H : Space) : Prop :=
  H ∈ line[ℝ, O, M O A B C p] ∧ H ∈ convexHull ℝ {A, B, E}

/-- (3) の対象：p のとりうる値の範囲。0 < p < 1 で，直線 OM が三角形 ABE の周または内部と
共有点をもつ p 全体。 -/
def pRange (O A B C E : Space) : Set ℝ :=
  {p | p ∈ Set.Ioo 0 1 ∧ ∃ H, IsH O A B C E p H}

/-- (4) の対象：p が (3) で求めた範囲を動くとき，点 H が描く図形。 -/
def locus (O A B C E : Space) : Set Space :=
  {X | ∃ p ∈ pRange O A B C E, IsH O A B C E p X}

/-- 0 < p < 1 のとき O ≠ M で，直線 OM が定まる。 -/
theorem O_ne_M {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : O ≠ M O A B C p := by
  sorry

/-- (1) OE→ = α a→ + β b→ + γ c→（a→ = OA→，b→ = OB→，c→ = OC→）と表すとき，
(α, β, γ) = (1, 0, 1)。 -/
theorem part1 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) (α β γ : ℝ) :
    E - O = α • (A - O) + β • (B - O) + γ • (C - O) ↔ (α, β, γ) = (1, 0, 1) :=
  Common.OctahedronVectors.part1 h α β γ

/-- (2) OM→ = (1/4)a→ + ((1 - p)/2)b→ + (p/2)c→。 -/
theorem part2 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    M O A B C p - O = (1 / 4 : ℝ) • (A - O) + ((1 - p) / 2) • (B - O) + (p / 2) • (C - O) := by
  sorry

/-- (3) OH→ = (a→ + 2(1 - p)b→ + 2p c→)/(3 - 2p) で，p のとりうる値の範囲は 0 < p ≤ 1/2。 -/
theorem part3 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ H, IsH O A B C E p H →
      H - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O))) ∧
      pRange O A B C E = Set.Ioc 0 (1 / 2) := by
  sorry

/-- (4) 点 H が描く図形は，辺 BA を 1 : 2 に内分する点と辺 BE の中点を結ぶ線分から，辺 BA 上の
端点を除いたもの。線分 BH の長さの最小値は √21/14。 -/
theorem part4 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    locus O A B C E =
        segment ℝ (AffineMap.lineMap B A (1 / 3 : ℝ)) (midpoint ℝ B E) \
          {AffineMap.lineMap B A (1 / 3 : ℝ)} ∧
      IsLeast ((fun X ↦ dist B X) '' locus O A B C E) (√21 / 14) := by
  sorry

end NyushiMath.YNU.Y2026.LateScience.Problem03
