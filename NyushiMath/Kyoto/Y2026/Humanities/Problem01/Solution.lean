module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral

/-!
# 京都大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem01

open MeasureTheory

/-- 円 C: x² + y² = 1。 -/
def C : Set (ℝ × ℝ) := {X | X.1 ^ 2 + X.2 ^ 2 = 1}

/-- 点 P の条件：C 上で，y 座標が t であり，第1象限にある。 -/
def IsP (t : ℝ) (P : ℝ × ℝ) : Prop := P ∈ C ∧ P.2 = t ∧ 0 < P.1 ∧ 0 < P.2

/-- 点 P における C の接線 l：P を通り半径 OP に垂直な直線 (X - P)·P = 0。 -/
def tangent (P : ℝ × ℝ) : Set (ℝ × ℝ) := {X | (X.1 - P.1) * P.1 + (X.2 - P.2) * P.2 = 0}

/-- 放物線 y = 2 - x²。 -/
def parabola (x : ℝ) : ℝ := 2 - x ^ 2

/-- 放物線と接線 l で囲まれる図形：l より上（l 上を含む）で放物線より下（放物線上を含む）にある
点全体。「l より上」は，真下（x 座標が同じ）に l 上の点があること。 -/
def region (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | (∃ Y ∈ tangent P, Y.1 = X.1 ∧ Y.2 ≤ X.2) ∧ X.2 ≤ parabola X.1}

/-- 図形の面積 S。 -/
noncomputable def area (P : ℝ × ℝ) : ℝ := (volume (region P)).toReal

/-- P = (s, t) が条件を満たすとき，接線 l の方程式は s x + t y = 1。 -/
theorem mem_tangent_iff {t : ℝ} {P X : ℝ × ℝ} (hP : IsP t P) :
    X ∈ tangent P ↔ P.1 * X.1 + t * X.2 = 1 := by
  obtain ⟨hC, rfl, -, -⟩ := hP
  simp only [C, Set.mem_ofPred_eq] at hC
  simp only [tangent, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- 判別式 D = 7t² - 4t + 1 = 7(t - 2/7)² + 3/7 は正。 -/
theorem discr_pos (t : ℝ) : 0 < 7 * t ^ 2 - 4 * t + 1 := by
  nlinarith [sq_nonneg (t - 2 / 7)]

/-- l と放物線の交点の x 座標は t x² - s x + (1 - 2t) = 0 の2解 α ≤ β で，
β - α = √D / t（D = s² - 4t(1 - 2t) = 7t² - 4t + 1）。 -/
theorem exists_roots {t : ℝ} {P : ℝ × ℝ} (hP : IsP t P) :
    ∃ α β, α ≤ β ∧ (∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) ∧
      β - α = Real.sqrt (7 * t ^ 2 - 4 * t + 1) / t := by
  obtain ⟨hC, rfl, -, ht⟩ := hP
  simp only [C, Set.mem_ofPred_eq] at hC
  have hD := discr_pos P.2
  have hsq := Real.sq_sqrt hD.le
  have hs0 := Real.sqrt_nonneg (7 * P.2 ^ 2 - 4 * P.2 + 1)
  refine ⟨(P.1 - Real.sqrt (7 * P.2 ^ 2 - 4 * P.2 + 1)) / (2 * P.2),
    (P.1 + Real.sqrt (7 * P.2 ^ 2 - 4 * P.2 + 1)) / (2 * P.2), ?_, fun x ↦ ?_, ?_⟩
  · gcongr
    linarith
  · unfold parabola
    generalize Real.sqrt (7 * P.2 ^ 2 - 4 * P.2 + 1) = r at hsq ⊢
    field_simp
    linear_combination hC - hsq
  · field_simp
    ring

/-- (β - α)² = D/t² = 7 - 4/t + 1/t² = (1/t - 2)² + 3。 -/
theorem sub_sq_eq {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (7 * t ^ 2 - 4 * t + 1) / t) ^ 2 = (1 / t - 2) ^ 2 + 3 := by
  rw [div_pow, Real.sq_sqrt (discr_pos t).le]
  field_simp
  ring

/-- l より上で放物線より下の部分は，α ≤ x ≤ β で (1 - s x)/t ≤ y ≤ 2 - x² の部分。 -/
theorem region_eq {t α β : ℝ} {P : ℝ × ℝ} (hP : IsP t P) (hab : α ≤ β)
    (hαβ : ∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) :
    region P = {X | X.1 ∈ Set.Icc α β ∧ X.2 ∈ Set.Icc ((1 - P.1 * X.1) / t) (parabola X.1)} := by
  have ht : 0 < t := hP.2.1 ▸ hP.2.2.2
  have hline (Y : ℝ × ℝ) : Y ∈ tangent P ↔ Y.2 = (1 - P.1 * Y.1) / t := by
    rw [mem_tangent_iff hP, eq_div_iff ht.ne']
    constructor <;> intro h <;> linarith
  ext X
  simp only [region, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨Y, hY, h1, h2⟩, h3⟩
    rw [hline, h1] at hY
    have h := hαβ X.1
    refine ⟨?_, hY ▸ h2, h3⟩
    constructor <;> by_contra hx <;> push Not at hx
    · nlinarith [mul_pos (sub_pos.2 hx) (by linarith : (0 : ℝ) < β - X.1)]
    · nlinarith [mul_pos (sub_pos.2 hx) (by linarith : (0 : ℝ) < X.1 - α)]
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨(X.1, (1 - P.1 * X.1) / t), (hline _).2 rfl, rfl, h1⟩, h2⟩

/-- 面積は S = ∫_α^β {-(x - α)(x - β)} dx = (β - α)³/6。 -/
theorem area_eq {t α β : ℝ} {P : ℝ × ℝ} (hP : IsP t P) (hab : α ≤ β)
    (hαβ : ∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) :
    area P = (β - α) ^ 3 / 6 := by
  have hf : Continuous fun x : ℝ ↦ (1 - P.1 * x) / t := by fun_prop
  have hg : Continuous parabola := by unfold parabola; fun_prop
  rw [area, region_eq hP hab hαβ, NyushiMath.area_between hf.measurable hg.measurable hab
    hf.integrableOn_Icc hg.integrableOn_Icc ?_]
  · simp only [hαβ, intervalIntegral.integral_neg, NyushiMath.integral_sub_mul_sub]
    ring
  · intro x hx
    have := hαβ x
    nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]

/-- β - α ≥ 0，(β - α)² ≥ 3 ならば (β - α)³/6 ≥ (√3)³/6 = √3/2。 -/
theorem le_cube_div_six {d : ℝ} (hd : 0 ≤ d) (h : 3 ≤ d ^ 2) :
    Real.sqrt 3 / 2 ≤ d ^ 3 / 6 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have hle : Real.sqrt 3 ≤ d := by nlinarith
  have := pow_le_pow_left₀ h0 hle 3
  nlinarith

/-- S の最小値は √3/2。 -/
theorem main :
    IsLeast {S | ∃ t : ℝ, t ∈ Set.Ioo 0 1 ∧ ∃ P, IsP t P ∧ area P = S} (Real.sqrt 3 / 2) := by
  constructor
  · -- t = 1/2，P = (√3/2, 1/2) のとき β - α = √3 で S = √3/2。
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hP : IsP (1 / 2) (Real.sqrt 3 / 2, 1 / 2) := by
      refine ⟨?_, rfl, by positivity, by norm_num⟩
      simp only [C, Set.mem_ofPred_eq]
      nlinarith
    refine ⟨1 / 2, by norm_num, _, hP, ?_⟩
    obtain ⟨α, β, hab, hαβ, hd⟩ := exists_roots hP
    have hsq := sub_sq_eq (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← hd] at hsq
    norm_num at hsq
    rw [area_eq hP hab hαβ]
    have hd' : β - α = Real.sqrt 3 := by
      rw [← hsq, Real.sqrt_sq (sub_nonneg.2 hab)]
    rw [hd']
    nlinarith
  · rintro S ⟨t, ht, P, hP, rfl⟩
    obtain ⟨α, β, hab, hαβ, hd⟩ := exists_roots hP
    rw [area_eq hP hab hαβ]
    apply le_cube_div_six (sub_nonneg.2 hab)
    rw [hd, sub_sq_eq ht.1]
    nlinarith [sq_nonneg (1 / t - 2)]

end NyushiMath.Kyoto.Y2026.Humanities.Problem01
