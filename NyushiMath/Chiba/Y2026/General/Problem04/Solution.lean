module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem04

open Real

/-! ### (1) -/

/-- (1) n が正の整数のとき，24ⁿ の正の約数のうち 24 の倍数でないものは 6n + 1 個。 -/
theorem part1 (n : ℕ) (hn : 0 < n) :
    ((24 ^ n).divisors.filter (fun d ↦ ¬ 24 ∣ d)).card = 6 * n + 1 := by
  sorry

/-! ### (2) -/

/-- 関数 f(x) = 2 sin x + cos x。 -/
noncomputable def f (x : ℝ) : ℝ := 2 * sin x + cos x

/-- (2) 0 ≤ x ≤ π/2 における f の最小値は 1，最大値は √5。 -/
theorem part2 :
    IsLeast (f '' Set.Icc 0 (π / 2)) 1 ∧ IsGreatest (f '' Set.Icc 0 (π / 2)) √5 := by
  sorry

/-! ### (3) -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ℓ₁：2つの平面 x - y = 0，z - 1 = 0 の交線。 -/
def ℓ₁ : Set Space := {p | p 0 - p 1 = 0} ∩ {p | p 2 - 1 = 0}

/-- ℓ₂：2つの平面 x - 2y = 0，x - 2z + 2 = 0 の交線。 -/
def ℓ₂ : Set Space := {p | p 0 - 2 * p 1 = 0} ∩ {p | p 0 - 2 * p 2 + 2 = 0}

/-- 方向ベクトルが u, v の2直線のなす角（0 以上 π/2 以下）：u, v のなす角 θ（0 ≤ θ ≤ π）を，
π/2 を超えるときは π - θ に折り返したもの。 -/
noncomputable def lineAngle (u v : Space) : ℝ :=
  min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)

/-- ℓ₁ は2点以上を含む（(3) のなす角の主張が空虚に真にならないことの確認）。 -/
theorem ℓ₁_nontrivial : ℓ₁.Nontrivial := by
  sorry

/-- ℓ₂ は2点以上を含む（(3) のなす角の主張が空虚に真にならないことの確認）。 -/
theorem ℓ₂_nontrivial : ℓ₂.Nontrivial := by
  sorry

/-- (3) ℓ₁ と ℓ₂ の交点は (0, 0, 1) で，なす角 θ は π/6（ℓ₁ 上の異なる2点 A, B と ℓ₂ 上の
異なる2点 C, D をどうとっても，方向ベクトル AB→，CD→ の定める角が π/6）。 -/
theorem part3 :
    ℓ₁ ∩ ℓ₂ = {!₂[0, 0, 1]} ∧
      ∀ A ∈ ℓ₁, ∀ B ∈ ℓ₁, A ≠ B → ∀ C ∈ ℓ₂, ∀ D ∈ ℓ₂, C ≠ D →
        lineAngle (B - A) (D - C) = π / 6 := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem04
