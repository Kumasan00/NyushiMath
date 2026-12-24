module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Commerce/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Commerce.Problem03

open MeasureTheory Real

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 設定：異なる 4 点 A，B，C，D が AD = BC = 2，AB = CD = 1 を満たし，線分 AD と線分 BC が点 P のみで
交わり，P は AD，BC をそれぞれ s : (1 - s)，t : (1 - t) に内分する（0 < s < 1，0 < t < 1）。 -/
def Setting (s t : ℝ) (A B C D P : Space) : Prop :=
  (A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D) ∧
    (dist A D = 2 ∧ dist B C = 2 ∧ dist A B = 1 ∧ dist C D = 1) ∧
    segment ℝ A D ∩ segment ℝ B C = {P} ∧
    s ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧
    P = AffineMap.lineMap A D s ∧ P = AffineMap.lineMap B C t

/-- 設定を満たす配置が存在する：AB = 1，AC = √3 の長方形 ABDC（s = t = 1/2）。 -/
theorem exists_setting : ∃ s t A B C D P, Setting s t A B C D P := by
  sorry

/-- (1) s を t を用いて表すと s = 1 - t。 -/
theorem part1 {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) : s = 1 - t := by
  sorry

/-- (2) t のとりうる値の範囲は 1/4 < t < 3/4。 -/
theorem part2 (t : ℝ) : (∃ s A B C D P, Setting s t A B C D P) ↔ t ∈ Set.Ioo (1 / 4) (3 / 4) := by
  sorry

/-- △ABP（辺と内部）を直線 BC を軸にして 1 回転させるときに通過する部分：△ABP の点 X から直線 BC に
下ろした垂線の足を H とし，H を通り直線 BC に垂直な平面上で H を中心とし X を通る円をかくとき，
その円周上の点 Q 全体（X が直線 BC 上にあるときは Q = X = H）。 -/
def solid (A B C P : Space) : Set Space :=
  {Q | ∃ X ∈ convexHull ℝ {A, B, P}, ∃ H ∈ line[ℝ, B, C],
    inner ℝ (X - H) (C - B) = 0 ∧ inner ℝ (Q - H) (C - B) = 0 ∧ dist Q H = dist X H}

/-- (3) の対象：設定を満たす配置全体での，△ABP の辺と内部が通過する部分の体積 V の値の集合。 -/
def volumes : Set ℝ :=
  {V | ∃ s t A B C D P, Setting s t A B C D P ∧ V = (volume (solid A B C P)).toReal}

/-- (3) V の最大値は π(2 - √3)。 -/
theorem part3 : IsGreatest volumes (π * (2 - √3)) := by
  sorry

end NyushiMath.Waseda.Y2025.Commerce.Problem03
