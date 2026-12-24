module

public import Mathlib

/-!
# 東京理科大学 2026年度入試 理学部第一部 数学科・応用数学科指定 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/Math/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.Math.Problem01

open MeasureTheory Complex
open scoped Affine Real

/-- α = √(3/2)(-1 + i)。 -/
noncomputable def α : ℂ := √(3 / 2) * (-1 + I)

/-- β = √(3/2)(1 - i)。 -/
noncomputable def β : ℂ := √(3 / 2) * (1 - I)

/-- f(z) = |z - α| + |z - β| - 4。 -/
noncomputable def f (z : ℂ) : ℝ := ‖z - α‖ + ‖z - β‖ - 4

/-- g₁(z) = f((1/√2)(1 + i)(z - 2 - 2i))。 -/
noncomputable def g₁ (z : ℂ) : ℝ := f (1 / √2 * (1 + I) * (z - 2 - 2 * I))

/-- g₂(z) = f((1/√2)(1 - i)(z + 2 + 2i))。 -/
noncomputable def g₂ (z : ℂ) : ℝ := f (1 / √2 * (1 - I) * (z + 2 + 2 * I))

/-- f(z) = 0 をみたす点 z が描く曲線 C。 -/
def C : Set ℂ := {z | f z = 0}

/-- g₁(z) = 0 をみたす点 z が描く曲線 C₁。 -/
def C₁ : Set ℂ := {z | g₁ z = 0}

/-- g₂(z) = 0 をみたす点 z が描く曲線 C₂。 -/
def C₂ : Set ℂ := {z | g₂ z = 0}

/-- C で囲まれた部分：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）が
有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
noncomputable def region : Set ℂ :=
  closure {z | z ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ z)}

/-- 直線 ℓ は C₁ と C₂ の両方に接し，C₁ との接点が P，C₂ との接点が Q である：ℓ と C₁ の共有点は
P だけ，ℓ と C₂ の共有点は Q だけ。 -/
def IsCommonTangent (ℓ : AffineSubspace ℝ ℂ) (P Q : ℂ) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ (ℓ : Set ℂ) ∩ C₁ = {P} ∧ (ℓ : Set ℂ) ∩ C₂ = {Q}

/-- (3) の設定：ℓ₁，ℓ₂ は C₁ と C₂ の両方に接する，互いに平行な（相異なる）2つの直線。ℓ₁ と C₁，C₂ との
接点は P₁(a₁ + b₁i)，P₂(a₂ + b₂i)，ℓ₂ と C₁，C₂ との接点は P₃(a₃ + b₃i)，P₄(a₄ + b₄i)。点 c₁i は ℓ₁ 上，
点 c₂i は ℓ₂ 上にあり，c₁ > c₂。 -/
def Setting (ℓ₁ ℓ₂ : AffineSubspace ℝ ℂ) (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ : ℝ) : Prop :=
  IsCommonTangent ℓ₁ (a₁ + b₁ * I) (a₂ + b₂ * I) ∧
    IsCommonTangent ℓ₂ (a₃ + b₃ * I) (a₄ + b₄ * I) ∧
    ℓ₁ ∥ ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧ (c₁ * I : ℂ) ∈ ℓ₁ ∧ (c₂ * I : ℂ) ∈ ℓ₂ ∧ c₁ > c₂

/-- z₁ が C₁ 上を，z₂ が C₂ 上を動くとき，z₁ と z₂ を結ぶ線分上の点全体がなす領域。 -/
def swept : Set ℂ := {z | ∃ z₁ ∈ C₁, ∃ z₂ ∈ C₂, z ∈ segment ℝ z₁ z₂}

/-- (1) (ア) C で囲まれた部分の面積は 2π。 -/
theorem part1 : (volume region).toReal = 2 * π := by
  sorry

/-- (2) (イ)〜(カ) w₁ = (1/√2)(1 + i)(z - 2 - 2i)，w₂ = (1/√2)(1 - i)(z + 2 + 2i) のとき，
z = (1/√2)(1 - i)w₁ + (2 + 2i)，z = (1/√2)(1 + i)w₂ - (2 + 2i)。 -/
theorem part2 {z w₁ w₂ : ℂ} (hw₁ : w₁ = 1 / √2 * (1 + I) * (z - 2 - 2 * I))
    (hw₂ : w₂ = 1 / √2 * (1 - I) * (z + 2 + 2 * I)) :
    z = 1 / √2 * (1 - I) * w₁ + (2 + 2 * I) ∧ z = 1 / √2 * (1 + I) * w₂ - (2 + 2 * I) := by
  sorry

/-- (3) の設定をみたす直線 ℓ₁，ℓ₂ と実数 a₁，…，a₄，b₁，…，b₄，c₁，c₂ が存在する。 -/
theorem exists_setting :
    ∃ ℓ₁ ℓ₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂, Setting ℓ₁ ℓ₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ := by
  sorry

/-- (3) (キ)〜(ツ) (a₁, b₁) = (2 - 1/√5, 2 + 4/√5)，(a₂, b₂) = (-2 - 4/√5, -2 + 1/√5)，
(a₃, b₃) = (2 + 1/√5, 2 - 4/√5)，(a₄, b₄) = (-2 + 4/√5, -2 - 1/√5)。 -/
theorem part3 {ℓ₁ ℓ₂ : AffineSubspace ℝ ℂ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ : ℝ}
    (h : Setting ℓ₁ ℓ₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂) :
    (a₁, b₁) = (2 - 1 / √5, 2 + 4 / √5) ∧ (a₂, b₂) = (-2 - 4 / √5, -2 + 1 / √5) ∧
      (a₃, b₃) = (2 + 1 / √5, 2 - 4 / √5) ∧ (a₄, b₄) = (-2 + 4 / √5, -2 - 1 / √5) := by
  sorry

/-- (4) (テ)(ト)(ナ) z₁ と z₂ を結ぶ線分上の点全体がなす領域の面積は 2π + 8√5。 -/
theorem part4 : (volume swept).toReal = 2 * π + 8 * √5 := by
  sorry

end NyushiMath.TUS.Y2026.Math.Problem01
