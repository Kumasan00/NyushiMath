module

public import Mathlib
public import NyushiMath.YNU.Y2025.Common.CubeCrossSection.Solution

/-!
# 横浜国立大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Humanities/Problem02/README.md)

理系 第3問と共通。設定と証明は `NyushiMath.YNU.Y2025.Common.CubeCrossSection` にある。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Humanities.Problem02

open NyushiMath.YNU.Y2025.Common.CubeCrossSection

/-- (1) α = 1 で，AP→ = (1/2) b→，AQ→ = (1/2) a→ + b→ + c→，AR→ = t a→
（a→ = AB→，b→ = AD→，c→ = AE→）。 -/
theorem part1 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) :
    α = 1 ∧ P - A = (1 / 2 : ℝ) • (D - A) ∧
      Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A) ∧ R - A = t • (B - A) :=
  Common.CubeCrossSection.part1 h

/-- (2) P，Q，R，S が同一平面上にあるとき，β = ((1 + 2t)γ + 2t - 2)/(4t)。 -/
theorem part2 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) (hc : Coplanar ℝ ({P, Q, R, S} : Set Space)) :
    β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t) :=
  Common.CubeCrossSection.part2 h hc

/-- (3) さらに直線 PS と直線 QR が垂直に交わるとき，β = (2t² + 3t - 2)/(6t + 1)，
γ = (4t² - 2t + 2)/(6t + 1)。 -/
theorem part3 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) (hc : Coplanar ℝ ({P, Q, R, S} : Set Space))
    (hp : PerpMeet P Q R S) :
    β = (2 * t ^ 2 + 3 * t - 2) / (6 * t + 1) ∧ γ = (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1) :=
  Common.CubeCrossSection.part3 h hc hp

/-- (4) P，Q，R，S が同一平面上にあり，直線 PS と直線 QR が垂直に交わり，かつ点 S が立方体の
面 BCGF 上にあるような t の範囲は 1/2 ≤ t < 1。 -/
theorem part4 {t : ℝ} {A B C D E F G H : Space} (hcube : IsCube A B C D E F G H) :
    (∃ (α β γ : ℝ) (P Q R S : Space), Setting t α β γ A B C D E F G H P Q R S ∧
        Coplanar ℝ ({P, Q, R, S} : Set Space) ∧ PerpMeet P Q R S ∧
        S ∈ convexHull ℝ {B, C, G, F}) ↔
      t ∈ Set.Ico (1 / 2) 1 :=
  Common.CubeCrossSection.part4 hcube

end NyushiMath.YNU.Y2025.Humanities.Problem02
