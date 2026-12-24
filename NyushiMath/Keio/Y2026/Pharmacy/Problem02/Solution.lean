module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 薬学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Pharmacy/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Pharmacy.Problem02

open Polynomial

/-- 方程式 (*) の左辺 x³ + (p² - 4)x² - (8p + 1)x + 16（x の実数係数の多項式）。 -/
noncomputable def f (p : ℝ) : ℝ[X] := X ^ 3 + C (p ^ 2 - 4) * X ^ 2 - C (8 * p + 1) * X + 16

/-- (2) の条件：(*) の3つの解が α，β，γ である（複素数の範囲で，重解は重複度の数だけ並べた解の全体が
α，β，γ）。 -/
def IsRoots (p : ℝ) (α β γ : ℂ) : Prop := (f p).aroots ℂ = {α, β, γ}

/-- 複素数平面上の3点 A(α)，B(β)，C(γ) を頂点とする三角形 ABC の重心を表す複素数。 -/
noncomputable def centroid (α β γ : ℂ) : ℂ := (α + β + γ) / 3

/-- (2) の対象：(*) の3つの解 α，β，γ の表す3点 A，B，C を頂点とする三角形 ABC が存在し（3点が
異なり，同一直線上にない），その重心が原点と一致するような実数 p の全体。 -/
def values : Set ℝ :=
  {p | ∃ α β γ, IsRoots p α β γ ∧ AffineIndependent ℝ ![α, β, γ] ∧ centroid α β γ = 0}

/-- どの実数 p についても，(*) の3つの解 α，β，γ がとれる。 -/
theorem exists_isRoots (p : ℝ) : ∃ α β γ, IsRoots p α β γ := by
  have hd : (f p).natDegree = 3 := by unfold f; compute_degree!
  refine Multiset.card_eq_three.1 ?_
  rw [IsAlgClosed.card_aroots_eq_natDegree, hd]

/-- (1) p = 1 のとき，(*) は相異なる3つの実数解を持つ。 -/
theorem part1 : {x : ℝ | (f 1).eval x = 0}.encard = 3 := by
  sorry

/-- (2) 三角形 ABC が存在し，その重心が原点と一致するような p の値は p = -2。 -/
theorem part2 : values = {-2} := by
  sorry

end NyushiMath.Keio.Y2026.Pharmacy.Problem02
