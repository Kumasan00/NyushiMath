module

public import TodaiMath.Y2026.Common.LatticeTriangles.Solution

/-!
# 2026年度入試 文科 第2問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Humanities/Problem02/README.md)

理科 第2問と共通。設定と証明は `TodaiMath.Y2026.Common.LatticeTriangles` にある。
-/

@[expose] public section

namespace TodaiMath.Y2026.Humanities.Problem02

open TodaiMath.Y2026.Common.LatticeTriangles

/-- (1) p₅ = 412/455。 -/
theorem part1 : p 5 = 412 / 455 := Common.LatticeTriangles.part1

/-- (2) m ≥ 2 のとき p_{2m} = m(16m - 7)/((6m - 1)(3m - 1))。 -/
theorem part2 (m : ℕ) (hm : 2 ≤ m) :
    p (2 * m) = m * (16 * m - 7) / ((6 * m - 1) * (3 * m - 1)) :=
  Common.LatticeTriangles.part2 m hm

end TodaiMath.Y2026.Humanities.Problem02
