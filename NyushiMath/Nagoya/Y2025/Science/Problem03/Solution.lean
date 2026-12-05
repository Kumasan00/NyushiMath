module

public import Mathlib

/-!
# 名古屋大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Science.Problem03

open MeasureTheory Set Real

/-! ### (1) 円板が通過する領域の面積 -/

/-- C：xy 平面内で，点 (1, 0) を中心にもつ半径 r の円周およびその内部。 -/
def C (r : ℝ) : Set (ℝ × ℝ) := {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2}

/-- 原点 (0, 0) を中心に反時計まわりに角度 θ だけ回転させる写像。 -/
noncomputable def rotate (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * cos θ - p.2 * sin θ, p.1 * sin θ + p.2 * cos θ)

/-- C を原点を中心に反時計まわりに角度 α だけ回転させるとき C が通過する領域：
0 ≤ θ ≤ α の各 θ だけ回転させた C の和集合。 -/
noncomputable def sweptC (r α : ℝ) : Set (ℝ × ℝ) := ⋃ θ ∈ Icc 0 α, rotate θ '' C r

/-- (1) C が通過する領域の面積は πr² + 2rα。 -/
theorem part1 (r α : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    volume (sweptC r α) = ENNReal.ofReal (π * r ^ 2 + 2 * r * α) := by
  sorry

/-! ### (2) 球が通過する領域の体積 -/

/-- B：xyz 空間で，点 (1, 0, 0) を中心にもつ半径 R の球面およびその内部。 -/
def B (R : ℝ) : Set (ℝ × ℝ × ℝ) := {q | (q.1 - 1) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ R ^ 2}

/-- z 軸のまわりに角度 θ だけ回転させる写像。向きは (1, 0, 0) を (cos θ, sin θ, 0) に移す向き
（`rotateZ_center`）。 -/
noncomputable def rotateZ (θ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1 * cos θ - q.2.1 * sin θ, q.1 * sin θ + q.2.1 * cos θ, q.2.2)

/-- 回転の向きの確認：角度 α の回転で B の中心 (1, 0, 0) は (cos α, sin α, 0) に移る。 -/
theorem rotateZ_center (α : ℝ) : rotateZ α (1, 0, 0) = (cos α, sin α, 0) := by
  simp [rotateZ]

/-- B を z 軸のまわりに角度 α だけ回転させるとき B が通過する領域：
0 ≤ θ ≤ α の各 θ だけ回転させた B の和集合。 -/
noncomputable def sweptB (R α : ℝ) : Set (ℝ × ℝ × ℝ) := ⋃ θ ∈ Icc 0 α, rotateZ θ '' B R

/-- (2) B が通過する領域の体積は (4/3)πR³ + πR²α。 -/
theorem part2 (R α : ℝ) (hR₀ : 0 < R) (hR₁ : R ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    volume (sweptB R α) = ENNReal.ofReal (4 / 3 * π * R ^ 3 + π * R ^ 2 * α) := by
  sorry

end NyushiMath.Nagoya.Y2025.Science.Problem03
