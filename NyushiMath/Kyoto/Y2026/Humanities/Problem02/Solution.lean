module

public import Mathlib
public import NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere.Solution

/-!
# 京都大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem02/README.md)

理系 第2問と共通。設定と証明は `NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem02

open NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere Real

/-- r の範囲は 0 < r < √2/2 または 1 < r。 -/
theorem main (O A B C : Space) (h : IsRegularTetrahedron O A B C) (r : ℝ) (hr : 0 < r) :
    Cond O A B C r ↔ r ∈ Set.Ioo 0 (√2 / 2) ∪ Set.Ioi 1 :=
  Common.TetrahedronSphere.main O A B C h r hr

end NyushiMath.Kyoto.Y2026.Humanities.Problem02
