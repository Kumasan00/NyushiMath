module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Commerce/Problem02/README.md)

点 P₁，P₂，P₃，… を `P : ℕ → Plane` の `P 1`，`P 2`，`P 3`，… で表す（`P 0` は使わない）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Commerce.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 直線 y = ax + b。 -/
def ℓ (a b : ℝ) : AffineSubspace ℝ Plane where
  carrier := {p | p 1 = a * p 0 + b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] at *
    rw [h₁, h₂, h₃]
    ring

/-- 直線 y = ax + b は点 (0, b) を通る（空でない）。 -/
instance (a b : ℝ) : Nonempty (ℓ a b) :=
  ⟨!₂[0, b], show (!₂[0, b] : Plane) 1 = a * (!₂[0, b] : Plane) 0 + b by simp⟩

/-- x 軸（直線 y = 0）。 -/
abbrev xAxis : AffineSubspace ℝ Plane := ℓ 0 0

/-- 点 P₁，P₂，P₃，… の条件：すべての正の奇数 n に対して P_n と P_{n+1} は x 軸に関して対称な位置に
あり，すべての正の偶数 n に対して P_n と P_{n+1} は直線 y = ax + b に関して対称な位置にある
（P_n が対称軸上にあるときは P_{n+1} = P_n）。 -/
def IsSeq (a b : ℝ) (P : ℕ → Plane) : Prop :=
  (∀ n, 0 < n → Odd n → P (n + 1) = EuclideanGeometry.reflection xAxis (P n)) ∧
    ∀ n, 0 < n → Even n → P (n + 1) = EuclideanGeometry.reflection (ℓ a b) (P n)

/-- (1) a = 0，b = 1，P₁(0, 0) であるとき，P₂₀₂₅ の座標は (0, 2024)。 -/
theorem part1 {P : ℕ → Plane} (hP : IsSeq 0 1 P) (h₁ : P 1 = !₂[0, 0]) :
    P 2025 = !₂[0, 2024] := by
  sorry

/-- (2) a = 1，b = 0，P₁(2, 1) であるとき，P₂₀₂₅ の座標は (2, 1)。 -/
theorem part2 {P : ℕ → Plane} (hP : IsSeq 1 0 P) (h₁ : P 1 = !₂[2, 1]) :
    P 2025 = !₂[2, 1] := by
  sorry

/-- (3) a = √3，b = 0，P₁(1, 1) であるとき，P_m と P_n（m，n は正の整数）の距離の最大値は 1 + √3。 -/
theorem part3 {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1]) :
    IsGreatest {d | ∃ m n, 0 < m ∧ 0 < n ∧ d = dist (P m) (P n)} (1 + √3) := by
  sorry

end NyushiMath.Waseda.Y2025.Commerce.Problem02
