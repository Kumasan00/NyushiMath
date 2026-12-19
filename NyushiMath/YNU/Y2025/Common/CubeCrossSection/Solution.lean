module

public import Mathlib

/-!
# 立方体と平面上の点（横浜国立大学 2025年度入試 理系 第3問・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Common/CubeCrossSection/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Common.CubeCrossSection

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 立方体 ABCD-EFGH：辺 AB，AD，AE は長さが等しく（長さは 0 でない）互いに垂直で，ほかの頂点は
AC→ = AB→ + AD→，AF→ = AB→ + AE→，AG→ = AB→ + AD→ + AE→，AH→ = AD→ + AE→ で定まる。 -/
def IsCube (A B C D E F G H : Space) : Prop :=
  A ≠ B ∧ dist A D = dist A B ∧ dist A E = dist A B ∧
    inner ℝ (B - A) (D - A) = 0 ∧ inner ℝ (B - A) (E - A) = 0 ∧ inner ℝ (D - A) (E - A) = 0 ∧
    C - A = (B - A) + (D - A) ∧ F - A = (B - A) + (E - A) ∧
    G - A = (B - A) + (D - A) + (E - A) ∧ H - A = (D - A) + (E - A)

/-- P，Q はそれぞれ辺 AD，GH の中点，R は辺 AB を t : (1 - t) に内分する点（0 < t < 1）。 -/
def IsPQR (t : ℝ) (A B D G H P Q R : Space) : Prop :=
  P = midpoint ℝ A D ∧ Q = midpoint ℝ G H ∧ t ∈ Set.Ioo 0 1 ∧ R = AffineMap.lineMap A B t

/-- S は 4 点 B，C，G，F を通る平面上の点で，AS→ = α AB→ + β AD→ + γ AE→。 -/
def IsS (α β γ : ℝ) (A B C D E F G S : Space) : Prop :=
  S ∈ affineSpan ℝ {B, C, G, F} ∧ S - A = α • (B - A) + β • (D - A) + γ • (E - A)

/-- 問題の設定：立方体 ABCD-EFGH と点 P，Q，R，S。 -/
def Setting (t α β γ : ℝ) (A B C D E F G H P Q R S : Space) : Prop :=
  IsCube A B C D E F G H ∧ IsPQR t A B D G H P Q R ∧ IsS α β γ A B C D E F G S

/-- 直線 PS と直線 QR が垂直に交わる：2 直線が共有点をもち，方向が垂直。 -/
def PerpMeet (P Q R S : Space) : Prop :=
  ((line[ℝ, P, S] : Set Space) ∩ line[ℝ, Q, R]).Nonempty ∧
    line[ℝ, P, S].direction ⟂ line[ℝ, Q, R].direction

/-- 立方体 ABCD-EFGH が存在する：A(0, 0, 0)，B(1, 0, 0)，C(1, 1, 0)，D(0, 1, 0)，E(0, 0, 1)，
F(1, 0, 1)，G(1, 1, 1)，H(0, 1, 1)。 -/
theorem exists_isCube : ∃ A B C D E F G H : Space, IsCube A B C D E F G H := by
  refine ⟨0, !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 0, 1], !₂[1, 1, 1],
    !₂[0, 1, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : Space ↦ p.ofLp 0) h
    simp at this
  · simp [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  · simp [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  all_goals ext i; fin_cases i <;> simp

/-- 立方体 ABCD-EFGH と 0 < t < 1 のそれぞれに対して，P，Q，R，S が同一平面上にあり，直線 PS と
直線 QR が垂直に交わるような点 S がある（AS→ = AB→ + β AD→ + γ AE→，
β = (2t² + 3t - 2)/(6t + 1)，γ = (4t² - 2t + 2)/(6t + 1)）。 -/
theorem exists_setting {t : ℝ} {A B C D E F G H : Space} (hcube : IsCube A B C D E F G H)
    (ht : t ∈ Set.Ioo 0 1) :
    ∃ (α β γ : ℝ) (P Q R S : Space), Setting t α β γ A B C D E F G H P Q R S ∧
      Coplanar ℝ ({P, Q, R, S} : Set Space) ∧ PerpMeet P Q R S := by
  sorry

/-- (1) α = 1 で，AP→ = (1/2) b→，AQ→ = (1/2) a→ + b→ + c→，AR→ = t a→
（a→ = AB→，b→ = AD→，c→ = AE→）。 -/
theorem part1 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) :
    α = 1 ∧ P - A = (1 / 2 : ℝ) • (D - A) ∧
      Q - A = (1 / 2 : ℝ) • (B - A) + (D - A) + (E - A) ∧ R - A = t • (B - A) := by
  sorry

/-- (2) P，Q，R，S が同一平面上にあるとき，β = ((1 + 2t)γ + 2t - 2)/(4t)。 -/
theorem part2 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) (hc : Coplanar ℝ ({P, Q, R, S} : Set Space)) :
    β = ((1 + 2 * t) * γ + 2 * t - 2) / (4 * t) := by
  sorry

/-- (3) さらに直線 PS と直線 QR が垂直に交わるとき，β = (2t² + 3t - 2)/(6t + 1)，
γ = (4t² - 2t + 2)/(6t + 1)。 -/
theorem part3 {t α β γ : ℝ} {A B C D E F G H P Q R S : Space}
    (h : Setting t α β γ A B C D E F G H P Q R S) (hc : Coplanar ℝ ({P, Q, R, S} : Set Space))
    (hp : PerpMeet P Q R S) :
    β = (2 * t ^ 2 + 3 * t - 2) / (6 * t + 1) ∧ γ = (4 * t ^ 2 - 2 * t + 2) / (6 * t + 1) := by
  sorry

/-- (4) P，Q，R，S が同一平面上にあり，直線 PS と直線 QR が垂直に交わり，かつ点 S が立方体の
面 BCGF 上にあるような t の範囲は 1/2 ≤ t < 1。 -/
theorem part4 {t : ℝ} {A B C D E F G H : Space} (hcube : IsCube A B C D E F G H) :
    (∃ (α β γ : ℝ) (P Q R S : Space), Setting t α β γ A B C D E F G H P Q R S ∧
        Coplanar ℝ ({P, Q, R, S} : Set Space) ∧ PerpMeet P Q R S ∧
        S ∈ convexHull ℝ {B, C, G, F}) ↔
      t ∈ Set.Ico (1 / 2) 1 := by
  sorry

end NyushiMath.YNU.Y2025.Common.CubeCrossSection
