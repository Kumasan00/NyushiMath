module

public import Mathlib
import NyushiMath.Lib.Area

/-!
# 千葉大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem01

open MeasureTheory

/-- 関数 f(x) = x⁴ + x³。 -/
def f (x : ℝ) : ℝ := x ^ 4 + x ^ 3

/-- 曲線 C：関数 y = f(x) のグラフ。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 曲線 C の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- (1) の対象：-1 ≤ x ≤ 0 の範囲における C の接線の傾き f'(x) が最大となるような x 全体。 -/
noncomputable def slopeMaximizers : Set ℝ :=
  {x | x ∈ Set.Icc (-1) 0 ∧ IsGreatest (deriv f '' Set.Icc (-1) 0) (deriv f x)}

/-- 点 (a, f(a)) における接線と C で囲まれた図形（(1) の答え a = -1/2 を代入）：C 上にも接線上にも
ない点のうち，C と接線を横切らずに行ける範囲（C と接線の和集合の補集合の連結成分）が有界であるもの
全体の閉包（囲まれた部分は境界を含む）。 -/
noncomputable def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ tangent (-1 / 2) ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ tangent (-1 / 2))ᶜ p)}

/-- f'(x) = 4x³ + 3x²。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (4 * x ^ 3 + 3 * x ^ 2) x := by
  have h := (hasDerivAt_pow 4 x).add (hasDerivAt_pow 3 x)
  exact h.congr_deriv (by norm_num)

/-- 接線の傾き f'(x) = 4x³ + 3x²。 -/
theorem deriv_f (x : ℝ) : deriv f x = 4 * x ^ 3 + 3 * x ^ 2 :=
  (hasDerivAt_f x).deriv

/-- 接線の傾き f'(x) をさらに微分すると f''(x) = 6x(2x + 1)。 -/
theorem hasDerivAt_deriv_f (x : ℝ) : HasDerivAt (deriv f) (6 * x * (2 * x + 1)) x := by
  have hf : deriv f = fun x ↦ 4 * x ^ 3 + 3 * x ^ 2 := funext deriv_f
  rw [hf]
  have h := ((hasDerivAt_pow 3 x).const_mul 4).add ((hasDerivAt_pow 2 x).const_mul 3)
  convert h using 1
  push_cast
  ring

/-- -1 < x < -1/2 で f''(x) > 0 だから，f'(x) は -1 ≤ x ≤ -1/2 で増加する。 -/
theorem strictMonoOn_deriv_f : StrictMonoOn (deriv f) (Set.Icc (-1) (-1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (HasDerivAt.continuousOn fun x _ ↦ hasDerivAt_deriv_f x)
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_deriv_f x).deriv]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- -1/2 < x < 0 で f''(x) < 0 だから，f'(x) は -1/2 ≤ x ≤ 0 で減少する。 -/
theorem strictAntiOn_deriv_f : StrictAntiOn (deriv f) (Set.Icc (-1 / 2) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (HasDerivAt.continuousOn fun x _ ↦ hasDerivAt_deriv_f x)
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_deriv_f x).deriv]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- 増減表より，-1 ≤ x ≤ 0，x ≠ -1/2 ならば f'(x) < f'(-1/2)。 -/
theorem deriv_f_lt {x : ℝ} (hx : x ∈ Set.Icc (-1) 0) (hne : x ≠ -1 / 2) :
    deriv f x < deriv f (-1 / 2) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact strictMonoOn_deriv_f ⟨hx.1, h.le⟩ ⟨by norm_num, le_rfl⟩ h
  · exact strictAntiOn_deriv_f ⟨le_rfl, by norm_num⟩ ⟨h.le, hx.2⟩ h

/-- -1 ≤ x ≤ 0 で f'(x) を最大にする x は，x ≠ -1/2 で f'(x) < f'(-1/2) となるとき -1/2 だけ。 -/
theorem slopeMaximizers_eq_of_lt
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 0, x ≠ -1 / 2 → deriv f x < deriv f (-1 / 2)) :
    slopeMaximizers = {-1 / 2} := by
  have hmem : (-1 / 2 : ℝ) ∈ Set.Icc (-1) 0 := ⟨by norm_num, by norm_num⟩
  have hle : ∀ x ∈ Set.Icc (-1 : ℝ) 0, deriv f x ≤ deriv f (-1 / 2) := fun x hx ↦ by
    rcases eq_or_ne x (-1 / 2) with rfl | hne
    · exact le_rfl
    · exact (h x hx hne).le
  ext x
  simp only [slopeMaximizers, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, -, hub⟩
    by_contra hne
    have := hub ⟨-1 / 2, hmem, rfl⟩
    exact absurd this (not_le.2 (h x hx hne))
  · rintro rfl
    exact ⟨hmem, ⟨-1 / 2, hmem, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hle y hy⟩

/-- (1) -1 ≤ x ≤ 0 の範囲で C の接線の傾きが最大となる x はただ1つで，a = -1/2。 -/
theorem part1 : slopeMaximizers = {-1 / 2} := by
  exact slopeMaximizers_eq_of_lt fun x hx hne ↦ deriv_f_lt hx hne

/-- x = -1/2 における接線は y = x/4 + 1/16（f'(-1/2) = 1/4，f(-1/2) = -1/16）。 -/
theorem tangent_eq : tangent (-1 / 2) = {X | X.2 = X.1 / 4 + 1 / 16} := by
  ext X
  simp only [tangent, deriv_f, f, Set.mem_ofPred_eq]
  constructor <;> intro h <;> rw [h] <;> ring

/-- f(x) - (x/4 + 1/16) = (x + 1/2)³(x - 1/2)。 -/
theorem f_sub_tangent (x : ℝ) : f x - (x / 4 + 1 / 16) = (x + 1 / 2) ^ 3 * (x - 1 / 2) := by
  unfold f
  ring

/-- (2) 点 (a, f(a)) における接線と C で囲まれた図形の面積は 1/20。 -/
theorem part2 : (volume region).toReal = 1 / 20 := by
  -- 接線と C の差は (x + 1/2)³(1/2 - x) なので，ベータ積分の公式より 3!1!/5! · 1⁵ = 1/20
  rw [region, tangent_eq, NyushiMath.area_closure_enclosed_sub_pow_mul_sub_pow (u := f)
    (v := fun x ↦ x / 4 + 1 / 16) (by unfold f; fun_prop) (by fun_prop) (fun _ ↦ Iff.rfl)
    (k := 1) (a := -1 / 2) (b := 1 / 2) (m := 3) (n := 1) three_ne_zero one_ne_zero one_pos
    (by norm_num) fun x ↦ by linear_combination -f_sub_tangent x]
  norm_num [Nat.factorial]

namespace Alt.Factorization

/-- f'(-1/2) - f'(x) = 1/4 - (4x³ + 3x²) = (x + 1/2)²(1 - 4x)（x = -1/2 で f' - 1/4 は重根をもつ）。 -/
theorem deriv_f_sub (x : ℝ) :
    deriv f (-1 / 2) - deriv f x = (x + 1 / 2) ^ 2 * (1 - 4 * x) := by
  rw [deriv_f, deriv_f]
  ring

/-- -1 ≤ x ≤ 0，x ≠ -1/2 ならば (x + 1/2)² > 0，1 - 4x > 0 だから f'(x) < f'(-1/2)。 -/
theorem deriv_f_lt {x : ℝ} (hx : x ∈ Set.Icc (-1) 0) (hne : x ≠ -1 / 2) :
    deriv f x < deriv f (-1 / 2) := by
  have h := deriv_f_sub x
  have h₁ : 0 < (x + 1 / 2) ^ 2 := by
    have : x + 1 / 2 ≠ 0 := fun h ↦ hne (by linarith)
    positivity
  have h₂ : 0 < 1 - 4 * x := by linarith [hx.2]
  nlinarith [mul_pos h₁ h₂]

/-- (1) 別解（因数分解）：-1 ≤ x ≤ 0 の範囲で C の接線の傾きが最大となる x はただ1つで，
a = -1/2。 -/
theorem part1 : slopeMaximizers = {-1 / 2} := by
  exact slopeMaximizers_eq_of_lt fun x hx hne ↦ deriv_f_lt hx hne

end Alt.Factorization

end NyushiMath.Chiba.Y2025.LateScience.Problem01
