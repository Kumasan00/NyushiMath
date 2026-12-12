module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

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

/-- 放物線 y = 2 - x²（点集合）。 -/
def curve : Set (ℝ × ℝ) := {X | X.2 = parabola X.1}

/-- 放物線と接線 l で囲まれる図形：放物線上にも l 上にもない点のうち，放物線と l を横切らずに
行ける範囲（放物線と l の和集合の補集合の連結成分）が有界であるもの全体。境界は含めない
（面積は変わらない）。 -/
def region (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | X ∉ curve ∪ tangent P ∧ Bornology.IsBounded (connectedComponentIn (curve ∪ tangent P)ᶜ X)}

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

/-- 図形は α < x < β で (1 - s x)/t < y < 2 - x² の部分。 -/
theorem region_eq {t α β : ℝ} {P : ℝ × ℝ} (hP : IsP t P) (hab : α ≤ β)
    (hαβ : ∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) :
    region P = regionBetween (fun x ↦ (1 - P.1 * x) / t) parabola (Set.Ioo α β) := by
  have ht : 0 < t := hP.2.1 ▸ hP.2.2.2
  have hs : 0 < P.1 := hP.2.2.1
  -- l 上の点は y = (1 - s x)/t
  have hT (X : ℝ × ℝ) : X ∈ tangent P ↔ X.2 = (1 - P.1 * X.1) / t := by
    rw [mem_tangent_iff hP, eq_div_iff ht.ne']
    constructor <;> intro h <;> linarith
  -- 放物線は l より -(x - α)(x - β) だけ上
  have hv (x : ℝ) : parabola x = (1 - P.1 * x) / t - (x - α) * (x - β) := by
    linarith [hαβ x]
  have hu : Continuous fun x : ℝ ↦ (1 - P.1 * x) / t := by fun_prop
  have hc : Continuous parabola := by unfold parabola; fun_prop
  have hRS : regionBetween (fun x ↦ (1 - P.1 * x) / t) parabola (Set.Ioo α β) ⊆
      (curve ∪ tangent P)ᶜ := by
    rintro ⟨x, y⟩ ⟨_, h₁, h₂⟩ (h | h)
    · change y = parabola x at h
      exact absurd h h₂.ne
    · exact absurd ((hT _).1 h) h₁.ne'
  refine NyushiMath.enclosed_eq_regionBetween hu hc ?_ hRS ?_ ?_
  · -- α < x < β で放物線は l より上
    rintro x ⟨hx₁, hx₂⟩
    show (1 - P.1 * x) / t < parabola x
    rw [hv]
    nlinarith [mul_pos (sub_pos.2 hx₁) (sub_pos.2 hx₂)]
  · -- 境界のうち放物線上にも l 上にもない点は図形に入る（x = α，β では放物線は l 上）
    rintro ⟨x, y⟩ ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hq
    change (1 - P.1 * x) / t ≤ y at hy₁
    change y ≤ parabola x at hy₂
    have hC : y ≠ parabola x := fun h ↦ hq (Or.inl h)
    have hl : y ≠ (1 - P.1 * x) / t := fun h ↦ hq (Or.inr ((hT _).2 h))
    have hy₁' : (1 - P.1 * x) / t < y := lt_of_le_of_ne hy₁ hl.symm
    have hy₂' : y < parabola x := lt_of_le_of_ne hy₂ hC
    refine ⟨⟨lt_of_le_of_ne hx₁ ?_, lt_of_le_of_ne hx₂ ?_⟩, hy₁', hy₂'⟩
    · rintro rfl
      rw [hv, sub_self, zero_mul, sub_zero] at hy₂'
      linarith
    · rintro rfl
      rw [hv, sub_self, mul_zero, sub_zero] at hy₂'
      linarith
  rintro ⟨x, y⟩ hpS hR
  have hC : y ≠ parabola x := fun h ↦ hpS (Or.inl h)
  have hl : y ≠ (1 - P.1 * x) / t := fun h ↦ hpS (Or.inr ((hT _).2 h))
  rcases lt_or_gt_of_ne hC with hC | hC
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- 放物線より下かつ l より下：下向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun τ hτ hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y + -τ = parabola x at hq
        linarith
      · have := (hT _).1 hq
        dsimp only at this
        linarith
    · -- (1 - s x)/t < y < 2 - x² ならば α < x < β で，図形に入る
      exfalso
      have key : (x - α) * (x - β) < 0 := by linarith [hv x]
      refine hR ⟨⟨?_, ?_⟩, hl, hC⟩
      · by_contra h
        push Not at h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ β - x)]
      · by_contra h
        push Not at h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ x - α)]
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- 放物線より上で l より下：x < α または x > β で，l に平行に外へ向かう半直線
      have hx : x < α ∨ β < x := by
        by_contra hx
        push Not at hx
        nlinarith [hv x, mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]
      rcases hx with hx | hx
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, P.1 / t))
          (by simp) (fun τ hτ hq ↦ ?_)
        simp only [mul_neg, mul_one] at hq
        have e : (1 - P.1 * (x + -τ)) / t = (1 - P.1 * x) / t + τ * (P.1 / t) := by ring
        rcases hq with hq | hq
        · change y + τ * (P.1 / t) = parabola (x + -τ) at hq
          rw [hv, e] at hq
          nlinarith [hv x, mul_nonneg hτ (by linarith : 0 ≤ τ + α + β - 2 * x)]
        · have := (hT _).1 hq
          dsimp only at this
          rw [e] at this
          linarith
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, -(P.1 / t)))
          (by simp) (fun τ hτ hq ↦ ?_)
        simp only [mul_neg, mul_one] at hq
        have e : (1 - P.1 * (x + τ)) / t = (1 - P.1 * x) / t + -(τ * (P.1 / t)) := by ring
        rcases hq with hq | hq
        · change y + -(τ * (P.1 / t)) = parabola (x + τ) at hq
          rw [hv, e] at hq
          nlinarith [hv x, mul_nonneg hτ (by linarith : 0 ≤ τ + 2 * x - α - β)]
        · have := (hT _).1 hq
          dsimp only at this
          rw [e] at this
          linarith
    · -- 放物線より上かつ l より上：上向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun τ hτ hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + τ = parabola x at hq
        linarith
      · have := (hT _).1 hq
        dsimp only at this
        linarith

/-- 面積は S = ∫_α^β {-(x - α)(x - β)} dx = (β - α)³/6。 -/
theorem area_eq {t α β : ℝ} {P : ℝ × ℝ} (hP : IsP t P) (hab : α ≤ β)
    (hαβ : ∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) :
    area P = (β - α) ^ 3 / 6 := by
  have hf : Continuous fun x : ℝ ↦ (1 - P.1 * x) / t := by fun_prop
  have hg : Continuous parabola := by unfold parabola; fun_prop
  rw [area, region_eq hP hab hαβ, NyushiMath.area_regionBetween hab hf.integrableOn_Icc
    hg.integrableOn_Icc ?_]
  · simp only [hαβ, intervalIntegral.integral_neg, NyushiMath.integral_sub_mul_sub]
    ring
  · intro x hx
    have := hαβ x
    nlinarith [mul_nonneg (sub_nonneg.2 hx.1.le) (sub_nonneg.2 hx.2.le)]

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
