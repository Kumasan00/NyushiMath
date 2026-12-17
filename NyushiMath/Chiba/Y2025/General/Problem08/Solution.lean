module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第8問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem08/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem08

open Complex EuclideanGeometry Real

/-- 四角形 PQRS が正方形：4辺の長さが等しく（P ≠ Q），4つの角がすべて直角。 -/
def IsSquareQuad (P Q R S : ℂ) : Prop :=
  P ≠ Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R S ∧ dist R S = dist S P ∧
    ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ ∠ Q R S = π / 2 ∧ ∠ R S P = π / 2

/-- T は正方形 PQRS の中心：2本の対角線 PR，QS の交点。 -/
def IsCenter (P Q R S T : ℂ) : Prop :=
  T ∈ segment ℝ P R ∧ T ∈ segment ℝ Q S

/-- T から見て4点 P，Q，R，S は反時計回りに並ぶ：T を始点とする偏角（実軸の正の向きから
反時計回りに測った角）a < b < c < d < a + 2π をもつ。 -/
def CCWOrder (T P Q R S : ℂ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a + 2 * π ∧
    P - T = ‖P - T‖ * exp (a * I) ∧ Q - T = ‖Q - T‖ * exp (b * I) ∧
    R - T = ‖R - T‖ * exp (c * I) ∧ S - T = ‖S - T‖ * exp (d * I)

/-- (1) の設定をみたす正方形が存在する：P ≠ Q となる任意の頂点 P，Q に対し，正方形 PQRS で
その中心 T から見て P，Q，R，S が反時計回りに並ぶものがとれる。 -/
theorem exists_square (p q : ℂ) (hpq : p ≠ q) :
    ∃ r s t : ℂ, IsSquareQuad p q r s ∧ IsCenter p q r s t ∧ CCWOrder t p q r s := by
  sorry

/-- (1) 中心 T を表す複素数は t = (q - ip)/(1 - i)。 -/
theorem part1 (p q r s t : ℂ) (hsq : IsSquareQuad p q r s) (hT : IsCenter p q r s t)
    (hccw : CCWOrder t p q r s) : t = (q - I * p) / (1 - I) := by
  sorry

/-- 四角形 ABCD が凸四角形：すべての内角が 180° 未満。隣り合う頂点は異なり，頂点 v（前の頂点 u，
次の頂点 w）での内角は，周 A → B → C → D → A が反時計回りなら arg((u - v)/(w - v))，時計回りなら
-arg((u - v)/(w - v)) で，これらがすべて (0, π) にある。 -/
def IsConvexQuad (α β γ δ : ℂ) : Prop :=
  α ≠ β ∧ β ≠ γ ∧ γ ≠ δ ∧ δ ≠ α ∧
    ((arg ((δ - α) / (β - α)) ∈ Set.Ioo 0 π ∧ arg ((α - β) / (γ - β)) ∈ Set.Ioo 0 π ∧
        arg ((β - γ) / (δ - γ)) ∈ Set.Ioo 0 π ∧ arg ((γ - δ) / (α - δ)) ∈ Set.Ioo 0 π) ∨
      (arg ((δ - α) / (β - α)) ∈ Set.Ioo (-π) 0 ∧ arg ((α - β) / (γ - β)) ∈ Set.Ioo (-π) 0 ∧
        arg ((β - γ) / (δ - γ)) ∈ Set.Ioo (-π) 0 ∧ arg ((γ - δ) / (α - δ)) ∈ Set.Ioo (-π) 0))

/-- 凸四角形 ABCD（周とその内部）：4頂点の凸包。 -/
noncomputable def quad (α β γ δ : ℂ) : Set ℂ := convexHull ℝ {α, β, γ, δ}

/-- X は，図形 K の外側に描いた線分 UV を1辺とする正方形の中心：正方形 UVEF で，
正方形（周とその内部，4頂点の凸包）が K の内部と共有点をもたないものがあり，X はその中心。 -/
def IsOuterSquareCenter (U V : ℂ) (K : Set ℂ) (X : ℂ) : Prop :=
  ∃ E F : ℂ, IsSquareQuad U V E F ∧ Disjoint (convexHull ℝ {U, V, E, F}) (interior K) ∧
    IsCenter U V E F X

/-- (2) の設定：ABCD は凸四角形で，X，Y，Z，W はそれぞれ ABCD の外側に描いた線分 AB，BC，CD，DA
を1辺とする正方形の中心。 -/
def Setting (α β γ δ x y z w : ℂ) : Prop :=
  IsConvexQuad α β γ δ ∧ IsOuterSquareCenter α β (quad α β γ δ) x ∧
    IsOuterSquareCenter β γ (quad α β γ δ) y ∧ IsOuterSquareCenter γ δ (quad α β γ δ) z ∧
    IsOuterSquareCenter δ α (quad α β γ δ) w

/-- 凸四角形が存在する。 -/
theorem exists_isConvexQuad : ∃ α β γ δ : ℂ, IsConvexQuad α β γ δ := by
  sorry

/-- 任意の凸四角形 ABCD に対し，その外側に各辺を1辺とする正方形を描くことができ，中心 X，Y，Z，W が
とれる。 -/
theorem exists_setting {α β γ δ : ℂ} (h : IsConvexQuad α β γ δ) :
    ∃ x y z w : ℂ, Setting α β γ δ x y z w := by
  sorry

/-- (2) XZ = YW であり，直線 XZ と直線 YW は（X ≠ Z，Y ≠ W で直線が定まり）直交する。 -/
theorem part2 {α β γ δ x y z w : ℂ} (h : Setting α β γ δ x y z w) :
    dist x z = dist y w ∧ x ≠ z ∧ y ≠ w ∧
      line[ℝ, x, z].direction ⟂ line[ℝ, y, w].direction := by
  sorry

/-- (3) 線分 XZ と線分 YW がそれらの中点で交わる（XZ の中点と YW の中点が一致する）のは，
ABCD が平行四辺形（AB→ = DC→）のときであり，そのときに限る。 -/
theorem part3 {α β γ δ x y z w : ℂ} (h : Setting α β γ δ x y z w) :
    midpoint ℝ x z = midpoint ℝ y w ↔ β - α = γ - δ := by
  sorry

end NyushiMath.Chiba.Y2025.General.Problem08
