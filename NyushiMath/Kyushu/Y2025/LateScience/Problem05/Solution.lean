module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem05

open Complex Filter Topology

/-- f(z) の定義域：√3(i - 1)z ≠ -(7 + i) となる複素数 z 全体。 -/
def Dom : Set ℂ := {z | (√3 : ℂ) * (I - 1) * z ≠ -(7 + I)}

/-- f(z) = ((5 + 3i)z + √3(i - 1))/(√3(i - 1)z + 7 + i)（z ∈ `Dom` でだけ使う）。 -/
noncomputable def f (z : ℂ) : ℂ :=
  ((5 + 3 * I) * z + √3 * (I - 1)) / (√3 * (I - 1) * z + 7 + I)

/-- (1) の対象：定義域のすべての z に対し，右辺 ((1 + 3λ)z + √3(λ - 1))/(√3(λ - 1)z + 3 + λ) が
定まり（分母 ≠ 0），f(z) と等しくなる複素数 λ 全体。 -/
def lambdaSet : Set ℂ :=
  {l | ∀ z ∈ Dom, (√3 : ℂ) * (l - 1) * z + 3 + l ≠ 0 ∧
    f z = ((1 + 3 * l) * z + √3 * (l - 1)) / (√3 * (l - 1) * z + 3 + l)}

/-- (1) λ₁ = (1 + i)/2：条件を満たす λ はただ1つで，(1 + i)/2 である。 -/
theorem part1 : lambdaSet = {(1 + I) / 2} := by
  sorry

/-- (2) の不等式：|z| = |λ₁| となるすべての複素数 z に対し |3 + z^m| > |√3(z^m - 1)|
（(1) の λ₁ = (1 + i)/2 を代入）。 -/
def IneqHolds (m : ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = ‖(1 + I) / 2‖ → ‖(√3 : ℂ) * (z ^ m - 1)‖ < ‖3 + z ^ m‖

/-- (2) 不等式が成り立つ最小の自然数 m は 3。 -/
theorem part2 : IsLeast {m : ℕ | 0 < m ∧ IneqHolds m} 3 := by
  sorry

/-- (3) の数列 z₀，z₁，z₂，…：z₀ = z で，各 n について z_n は f の定義域にあり，
z_{n+1} = f(z_n)。 -/
def IsSeq (z : ℂ) (zs : ℕ → ℂ) : Prop :=
  zs 0 = z ∧ ∀ n, zs n ∈ Dom ∧ zs (n + 1) = f (zs n)

/-- |z| = 1 のとき，(3) の数列が定まる（各 z_n が f の定義域にある）。 -/
theorem exists_isSeq {z : ℂ} (hz : ‖z‖ = 1) : ∃ zs, IsSeq z zs := by
  sorry

/-- (3) |z| = 1 のとき，z₂ = ((2 + 3i)z + √3(i - 2))/(√3(i - 2)z + 6 + i) であり，
すべての n で z_n = ((1 + 3λ₁ⁿ)z + √3(λ₁ⁿ - 1))/(√3(λ₁ⁿ - 1)z + 3 + λ₁ⁿ)
（(1) の λ₁ = (1 + i)/2 を代入）。どちらも右辺の分母は 0 でない。 -/
theorem part3 {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) :
    ((√3 : ℂ) * (I - 2) * z + 6 + I ≠ 0 ∧
      zs 2 = ((2 + 3 * I) * z + √3 * (I - 2)) / (√3 * (I - 2) * z + 6 + I)) ∧
      ∀ n : ℕ, (√3 : ℂ) * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n ≠ 0 ∧
        zs n = ((1 + 3 * ((1 + I) / 2) ^ n) * z + √3 * (((1 + I) / 2) ^ n - 1)) /
          (√3 * (((1 + I) / 2) ^ n - 1) * z + 3 + ((1 + I) / 2) ^ n) := by
  sorry

/-- (4) |z| = 1 のとき，z_n の実部 r_n は n → ∞ で -1/√3 に収束する。 -/
theorem part4 {z : ℂ} (hz : ‖z‖ = 1) {zs : ℕ → ℂ} (h : IsSeq z zs) :
    Tendsto (fun n ↦ (zs n).re) atTop (𝓝 (-1 / √3)) := by
  sorry

end NyushiMath.Kyushu.Y2025.LateScience.Problem05
