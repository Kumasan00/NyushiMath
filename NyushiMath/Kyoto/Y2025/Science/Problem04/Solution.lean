module

public import NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint.Solution

/-!
# 京都大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem04/README.md)

(1) の前半は文系 第5問と共通。設定と証明は `NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem04

open NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint MeasureTheory

/-- 4点 P, Q, R, S を頂点とする四面体の体積。 -/
noncomputable def tetraVolume (P Q R S : Space) : ℝ :=
  (volume (convexHull ℝ ({P, Q, R, S} : Set Space))).toReal

/-- (1) 後半：平面 LMN がつねに通る点はただ一つ。 -/
theorem isFixedPoint_unique {O A B C : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    {P Q : Space} (hP : IsFixedPoint O A B C P) (hQ : IsFixedPoint O A B C Q) : P = Q := by
  sorry

/-- (1) 平面 LMN は s, t, u の値に無関係な一定の点 P を通り，そのような P はただ一つ。 -/
theorem part1 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) :
    ∃! P, IsFixedPoint O A B C P := by
  obtain ⟨P, hP⟩ := Common.PlaneFixedPoint.part1 O A B C h
  exact ⟨P, hP, fun Q hQ ↦ isFixedPoint_unique h hQ hP⟩

/-- (2) 四面体 OABC の体積を V とすると，四面体 PABC の体積は V/2。 -/
theorem part2 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (P : Space) (hP : IsFixedPoint O A B C P) :
    tetraVolume P A B C = tetraVolume O A B C / 2 := by
  sorry

end NyushiMath.Kyoto.Y2025.Science.Problem04
