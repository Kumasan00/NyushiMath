module

public import Mathlib
public import NyushiMath.Osaka.Y2025.Common.PerpendicularFoot.Solution

/-!
# 大阪大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Humanities/Problem01/README.md)

理系 第1問と共通。設定と証明は `NyushiMath.Osaka.Y2025.Common.PerpendicularFoot` にある。
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Humanities.Problem01

open NyushiMath.Osaka.Y2025.Common.PerpendicularFoot

/-- (1) OA→ · OB→ = t。 -/
theorem part1 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    inner ℝ (A - O) (B - O) = t :=
  Common.PerpendicularFoot.part1 h

/-- (2) OR = (2t + 9)/(2t + 1)。 -/
theorem part2 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    dist O R = (2 * t + 9) / (2 * t + 1) :=
  Common.PerpendicularFoot.part2 h

/-- (3) 点 R が線分 OB の中点 M と B を結ぶ線分 MB 上にあるような t の範囲は
(1 + √73)/4 ≤ t ≤ (3 + 3√17)/4。 -/
theorem part3 (t : ℝ) :
    (∃ O A B C P R : Plane, Setting t O A B C P R ∧ R ∈ segment ℝ (midpoint ℝ O B) B) ↔
      t ∈ Set.Icc ((1 + √73) / 4) ((3 + 3 * √17) / 4) :=
  Common.PerpendicularFoot.part3 t

end NyushiMath.Osaka.Y2025.Humanities.Problem01
