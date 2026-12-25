module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem03

open MeasureTheory Set Filter Topology Real

/-- 曲線 C を表す関数 f(x) = √(x² - 4)（x ≧ 2 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := √(x ^ 2 - 4)

/-- 曲線 C: y = √(x² - 4)（x ≧ 2）。 -/
def C : Set (ℝ × ℝ) := {p | 2 ≤ p.1 ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 直線 ℓ は点 A を接点とする曲線 C の接線：A は C 上の点で，ℓ は A を通り，傾きが x ≧ 2 での f の
微分係数 m（x = 2 では右側微分係数）の直線。ただし，C 上の点 X を A に近づけるとき直線 AX の傾きの
絶対値が限りなく大きくなるなら，ℓ は A を通り x 軸に垂直な直線。 -/
def IsTangentAt (ℓ : Set (ℝ × ℝ)) (A : ℝ × ℝ) : Prop :=
  A ∈ C ∧
    ((∃ m, HasDerivWithinAt f m (Ici 2) A.1 ∧ ℓ = {p | p.2 = m * (p.1 - A.1) + A.2}) ∨
      (Tendsto (fun x ↦ |(f x - f A.1) / (x - A.1)|) (𝓝[Ici 2 \ {A.1}] A.1) atTop ∧
        ℓ = {p | p.1 = A.1}))

/-- ℓ は点 (1, 0) を通る C の接線で，A はその接点。 -/
def IsEll (ℓ : Set (ℝ × ℝ)) (A : ℝ × ℝ) : Prop := IsTangentAt ℓ A ∧ (1, 0) ∈ ℓ

/-- 直線 ℓ，曲線 C および x 軸によって囲まれる部分：ℓ 上にも C 上にも x 軸上にもない点のうち，
ℓ，C，x 軸を横切らずに行ける範囲（ℓ，C，x 軸の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれる部分は境界を含む）。 -/
def region (ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ ℓ ∪ C ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (ℓ ∪ C ∪ xAxis)ᶜ p)}

/-- (1) 点 (1, 0) を通る C の接線 ℓ と接点の組はただ1つで，ℓ の方程式は 2x - √3 y = 2，接点の座標は
(4, 2√3)。 -/
theorem part1 {ℓ : Set (ℝ × ℝ)} {A : ℝ × ℝ} :
    IsEll ℓ A ↔ ℓ = {p | 2 * p.1 - √3 * p.2 = 2} ∧ A = (4, 2 * √3) := by
  sorry

/-- (2) t ≧ 0 のとき，曲線 C と直線 x = eᵗ + e⁻ᵗ の共有点はただ1つで，その y 座標は eᵗ - e⁻ᵗ。 -/
theorem part2 {t : ℝ} (ht : 0 ≤ t) :
    C ∩ {p | p.1 = exp t + exp (-t)} = {(exp t + exp (-t), exp t - exp (-t))} := by
  sorry

/-- (3) 直線 ℓ，曲線 C および x 軸によって囲まれる部分の面積は 2 log(2 + √3) - √3。 -/
theorem part3 {ℓ : Set (ℝ × ℝ)} {A : ℝ × ℝ} (h : IsEll ℓ A) :
    (volume (region ℓ)).toReal = 2 * log (2 + √3) - √3 := by
  sorry

end NyushiMath.OMPU.Y2025.LateMedicine.Problem03
