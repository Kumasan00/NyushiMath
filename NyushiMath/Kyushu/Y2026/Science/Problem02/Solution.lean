module

public import Mathlib

/-!
# 九州大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem02

open Complex MeasureTheory Set

/-- 線分上の点 z = t + ti。 -/
noncomputable def z (t : ℝ) : ℂ := t + t * I

/-- 条件：複素数 w は z = t + ti に対して z² - wz + 1 = 0 をみたす。 -/
def IsW (t : ℝ) (w : ℂ) : Prop := z t ^ 2 - w * z t + 1 = 0

/-- 軌跡 C：点 z = t + ti が線分 (-1 + √3)/2 ≤ t ≤ (1 + √3)/2 の上を動くとき，
z² - wz + 1 = 0 をみたす複素数 w 全体。 -/
noncomputable def C : Set ℂ := {w | ∃ t ∈ Icc ((-1 + √3) / 2) ((1 + √3) / 2), IsW t w}

/-- 軌跡 C，線分 OP₁，線分 OP₂ で囲まれる領域：C，OP₁，OP₂ のいずれの上にもない点のうち，
これらを横切らずに行ける範囲（C，OP₁，OP₂ の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（体積は変わらない）。 -/
noncomputable def region (P₁ P₂ : ℂ) : Set ℂ :=
  {p | p ∉ C ∪ segment ℝ 0 P₁ ∪ segment ℝ 0 P₂ ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ segment ℝ 0 P₁ ∪ segment ℝ 0 P₂)ᶜ p)}

/-- 領域を虚軸の周りに1回転させてできる立体：複素数平面を，虚軸を第1座標軸として座標空間の
平面 w ↦ (Im w, Re w, 0) とみなし，領域の点 w を第1座標軸（虚軸）の周りに角 θ だけ回転した点
(Im w, Re w cos θ, Re w sin θ) 全体。 -/
noncomputable def solid (P₁ P₂ : ℂ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ w ∈ region P₁ P₂, ∃ θ : ℝ, q = (w.im, w.re * Real.cos θ, w.re * Real.sin θ)}

/-- t ≠ 0 のとき，z² - wz + 1 = 0 をみたす w はただ1つ存在する（P₁，P₂ が定まる）。 -/
theorem existsUnique_isW {t : ℝ} (ht : t ≠ 0) : ∃! w, IsW t w := by
  sorry

/-- (1) w = x + yi とすると，軌跡 C は双曲線 x² - y² = 2 の x > 0 の部分のうち
-1 ≤ y ≤ 1 の弧（(√3, -1) から (√2, 0) を経て (√3, 1) に至る両端を含む弧）。 -/
theorem part1 : C = {w | w.re ^ 2 - w.im ^ 2 = 2 ∧ 0 < w.re ∧ w.im ∈ Icc (-1) 1} := by
  sorry

/-- (2) t = (1 + √3)/2 のときの w を P₁，t = (-1 + √3)/2 のときの w を P₂ とすると，
軌跡 C，線分 OP₁，線分 OP₂ で囲まれる領域を虚軸の周りに1回転させてできる立体の体積は 8π/3。 -/
theorem part2 (P₁ P₂ : ℂ) (h₁ : IsW ((1 + √3) / 2) P₁) (h₂ : IsW ((-1 + √3) / 2) P₂) :
    (volume (solid P₁ P₂)).toReal = 8 * Real.pi / 3 := by
  sorry

end NyushiMath.Kyushu.Y2026.Science.Problem02
