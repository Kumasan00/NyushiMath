module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Vector

/-!
# 京都府立医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem02

open MeasureTheory

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 問題の設定：4点 A，B，C，D は同一平面上になく，|CA→| = √5，|CB→| = 2，CA→·CB→ = DA→·DB→，
AB→·CD→ = 0 を満たす。 -/
def Setting (A B C D : Space) : Prop :=
  ¬ Coplanar ℝ ({A, B, C, D} : Set Space) ∧
    ‖A - C‖ = √5 ∧ ‖B - C‖ = 2 ∧
    inner ℝ (A - C) (B - C) = inner ℝ (A - D) (B - D) ∧
    inner ℝ (B - A) (D - C) = 0

/-- x = |CD→|。 -/
noncomputable def x (C D : Space) : ℝ := ‖D - C‖

/-- S：△ACD と △BCD（それぞれ3頂点の凸包）の面積（2次元のユークリッド Hausdorff 測度 `μHE[2]`）
の和。 -/
noncomputable def S (A B C D : Space) : ℝ :=
  (μHE[2] (convexHull ℝ {A, C, D})).toReal + (μHE[2] (convexHull ℝ {B, C, D})).toReal

/-- (2) の対象：4点 A，B，C，D が設定を満たして動くとき，x のとりうる値全体。 -/
def xRange : Set ℝ := {t | ∃ A B C D, Setting A B C D ∧ x C D = t}

/-- (3) の対象：4点 A，B，C，D が設定を満たして動くとき，S を最大にする x の値全体。 -/
def maximizers : Set ℝ :=
  {t | ∃ A B C D, Setting A B C D ∧ x C D = t ∧
    ∀ A' B' C' D', Setting A' B' C' D' → S A' B' C' D' ≤ S A B C D}

/-- (4) の設定：x は (3) で求めた値 4√5/3（(3) の答えを代入）で，線分 AB は3点 B，C，D を通る平面に
垂直である。 -/
def Setting₄ (A B C D : Space) : Prop :=
  Setting A B C D ∧ x C D = 4 * √5 / 3 ∧
    line[ℝ, A, B].direction ⟂ (affineSpan ℝ {B, C, D}).direction

/-- 四面体 ABCD（4点 A，B，C，D の凸包）の体積。 -/
noncomputable def tetraVolume (A B C D : Space) : ℝ :=
  (volume (convexHull ℝ ({A, B, C, D} : Set Space))).toReal

/-- (4) の設定を満たす4点が存在する：A(0, 0, 1)，B(0, 0, 0)，C(4/3, 2√5/3, 0)，D(4/3, -2√5/3, 0)。 -/
theorem exists_setting₄ : ∃ A B C D, Setting₄ A B C D := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : √5 ≠ 0 := by positivity
  refine ⟨!₂[0, 0, 1], !₂[0, 0, 0], !₂[4 / 3, 2 * √5 / 3, 0], !₂[4 / 3, -(2 * √5 / 3), 0],
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- p AB→ + q AC→ + r AD→ = 0 を成分で書くと q + r = 0，q - r = 0，p + q + r = 0。
    refine NyushiMath.not_coplanar_iff.2 fun p q r h ↦ ?_
    simp only [vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three] at h
    have e₀ := congrArg (fun v : Space ↦ v.ofLp 0) h
    have e₁ := congrArg (fun v : Space ↦ v.ofLp 1) h
    have e₂ := congrArg (fun v : Space ↦ v.ofLp 2) h
    simp at e₀ e₁ e₂
    have h₁ : q - r = 0 := mul_right_cancel₀ h5' (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three]
    congr 1
    simp
    linear_combination 4 / 9 * h5
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    simp
    linear_combination 4 / 9 * h5
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · rw [x, NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    simp
    ring
  · rw [NyushiMath.isOrtho_line_affineSpan_iff]
    simp only [vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    constructor <;> ring

/-- 問題の設定を満たす4点が存在する（(4) の設定を満たすものをとればよい）。 -/
theorem exists_setting : ∃ A B C D, Setting A B C D :=
  let ⟨A, B, C, D, h⟩ := exists_setting₄
  ⟨A, B, C, D, h.1⟩

/-- (1) |DA→| = √5，|DB→| = 2。 -/
theorem part1 {A B C D : Space} (h : Setting A B C D) : ‖A - D‖ = √5 ∧ ‖B - D‖ = 2 := by
  sorry

/-- (2) x のとりうる値の範囲は 0 < x < 4。 -/
theorem part2 : xRange = Set.Ioo 0 4 := by
  sorry

/-- (3) S を最大にする x の値は 4√5/3（だけ）。 -/
theorem part3 : maximizers = {4 * √5 / 3} := by
  sorry

/-- (4) x = 4√5/3 で，線分 AB が3点 B，C，D を通る平面に垂直であるとき，四面体 ABCD の体積は
8√5/27。 -/
theorem part4 {A B C D : Space} (h : Setting₄ A B C D) : tetraVolume A B C D = 8 * √5 / 27 := by
  sorry

end NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem02
