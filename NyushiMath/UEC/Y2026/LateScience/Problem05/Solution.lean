module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateScience.Problem05

open EuclideanGeometry Filter Topology

/-! ### [I] -/

/-- (1) (1 - cos x)/x² → 1/2（x → 0）。 -/
theorem part1 :
    Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  sorry

/-- (2) (4ⁿ - 5ⁿ)/2ⁿ⁺² → -∞（n → ∞）。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ ((4 : ℝ) ^ n - 5 ^ n) / 2 ^ (n + 2)) atTop atBot := by
  sorry

/-- (3) 1/√(4n² - 1²) + 1/√(4n² - 2²) + … + 1/√(4n² - n²) → π/6（n → ∞）。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, 1 / √(4 * (n : ℝ) ^ 2 - (k : ℝ) ^ 2)) atTop
      (𝓝 (Real.pi / 6)) := by
  sorry

/-! ### [II] -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(3, 3, 0)。 -/
def A : Space := !₂[3, 3, 0]

/-- 点 B(2, 4, 0)。 -/
def B : Space := !₂[2, 4, 0]

/-- 点 C(2, 3, -1)。 -/
def C : Space := !₂[2, 3, -1]

/-- 3点 A，B，C を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 球面 S の条件：原点 O と3点 A，B，C を通る。 -/
def IsS (S : Sphere Space) : Prop := O ∈ S ∧ A ∈ S ∧ B ∈ S ∧ C ∈ S

/-- O，A，B，C を通る球面 S が存在する。 -/
theorem exists_isS : ∃ S, IsS S := by
  sorry

/-- (4) 球面 S の中心 P は (1, 2, 1)。 -/
theorem part4 {S : Sphere Space} (hS : IsS S) : S.center = !₂[1, 2, 1] := by
  sorry

/-- H は点 P から平面 α に下ろした垂線の足：H は α 上にあり，PH→ は α 上のベクトルに垂直。 -/
def IsFoot (P H : Space) : Prop := H ∈ α ∧ ∀ X ∈ α, inner ℝ (H - P) (X - H) = 0

/-- 点 P から平面 α に垂線 PH を下ろせる。 -/
theorem exists_isFoot (P : Space) : ∃ H, IsFoot P H := by
  sorry

/-- (5) PH→ = (4/3, 4/3, -4/3)（P は S の中心）。 -/
theorem part5 {S : Sphere Space} (hS : IsS S) {H : Space} (hH : IsFoot S.center H) :
    H - S.center = !₂[4 / 3, 4 / 3, -4 / 3] := by
  sorry

/-- (6) 球面 S と平面 α が交わってできる円の半径は √6/3：S と α の共有点全体が，α 上の点 Q を
中心とする半径 r の α 上の円になるのは r = √6/3 のとき。 -/
theorem part6 {S : Sphere Space} (hS : IsS S) (r : ℝ) :
    (∃ Q ∈ α, (S : Set Space) ∩ α = {X | X ∈ α ∧ dist X Q = r}) ↔ r = √6 / 3 := by
  sorry

end NyushiMath.UEC.Y2026.LateScience.Problem05
