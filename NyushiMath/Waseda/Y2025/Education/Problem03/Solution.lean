module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 教育学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem03

open MeasureTheory Real

/-- 点 H(0, 2√2)。 -/
noncomputable def H : ℝ × ℝ := (0, 2 * √2)

/-- 楕円 C: x² + 2y² = 8。 -/
def C : Set (ℝ × ℝ) := {p | p.1 ^ 2 + 2 * p.2 ^ 2 = 8}

/-- 直線 L は点 H から楕円 C へ引いた接線で，C との共有点が P：L は H を通る直線で，C との共有点が
P だけ。 -/
def IsTangentFromH (L : AffineSubspace ℝ (ℝ × ℝ)) (P : ℝ × ℝ) : Prop :=
  Module.finrank ℝ L.direction = 1 ∧ H ∈ L ∧ (L : Set (ℝ × ℝ)) ∩ C = {P}

/-- 問題の設定：L₁，L₂ は H から C へ引いた2つの（相異なる）接線で，C との共有点がそれぞれ P₁，P₂。
P₁ の x 座標は正。 -/
def Setting (L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)) (P₁ P₂ : ℝ × ℝ) : Prop :=
  IsTangentFromH L₁ P₁ ∧ IsTangentFromH L₂ P₂ ∧ L₁ ≠ L₂ ∧ 0 < P₁.1

/-- 直線 L の傾きが m：L はある実数 c について直線 y = mx + c。 -/
def HasSlope (L : AffineSubspace ℝ (ℝ × ℝ)) (m : ℝ) : Prop :=
  ∃ c, (L : Set (ℝ × ℝ)) = {p | p.2 = m * p.1 + c}

/-- 点 p は直線 L の上側にある：p の真下（x 座標が同じで y 座標が小さいところ）に L 上の点がある。 -/
def IsAbove (L : AffineSubspace ℝ (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∃ q ∈ L, q.1 = p.1 ∧ q.2 < p.2

/-- 直線 L と楕円 C で囲まれた部分のうち L の上側にある方：L 上にも C 上にもない点のうち，L と C を
横切らずに行ける範囲（L と C の和集合の補集合の連結成分）が有界で，L の上側にあるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def upperRegion (L : AffineSubspace ℝ (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ (L : Set (ℝ × ℝ)) ∪ C ∧
    Bornology.IsBounded (connectedComponentIn ((L : Set (ℝ × ℝ)) ∪ C)ᶜ p) ∧ IsAbove L p}

/-- 設定を満たす2つの接線と共有点は存在する。 -/
theorem exists_setting : ∃ L₁ L₂ P₁ P₂, Setting L₁ L₂ P₁ P₂ := by
  sorry

/-- (1) L₁ の傾きは -1/√2，L₂ の傾きは 1/√2。 -/
theorem part1 {L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)} {P₁ P₂ : ℝ × ℝ} (h : Setting L₁ L₂ P₁ P₂) :
    HasSlope L₁ (-(1 / √2)) ∧ HasSlope L₂ (1 / √2) := by
  sorry

/-- (2) 2点 P₁，P₂ を通る直線 L₃ と楕円 C で囲まれた2つの部分のうち，L₃ の上側にある方の面積は
√2π - 2√2。 -/
theorem part2 {L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)} {P₁ P₂ : ℝ × ℝ} (h : Setting L₁ L₂ P₁ P₂) :
    (volume (upperRegion line[ℝ, P₁, P₂])).toReal = √2 * π - 2 * √2 := by
  sorry

end NyushiMath.Waseda.Y2025.Education.Problem03
