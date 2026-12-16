module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 東京大学 2026年度入試 文科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Humanities.Problem01

open MeasureTheory

/-- 放物線 C: y = k(x - α)(β - x)。 -/
def parabola (k α β x : ℝ) : ℝ := k * (x - α) * (β - x)

/-- 条件：k > 0，α < β，C の頂点は (-3, 1)（C は y = a(x + 3)² + 1 の形），C は y 軸と
-2 ≤ y ≤ 0 の範囲で交わる。 -/
def Admissible (k α β : ℝ) : Prop :=
  0 < k ∧ α < β ∧ (∃ a, ∀ x, parabola k α β x = a * (x + 3) ^ 2 + 1) ∧
    parabola k α β 0 ∈ Set.Icc (-2) 0

/-- 放物線 C。 -/
def C (k α β : ℝ) : Set (ℝ × ℝ) := {p | p.2 = parabola k α β p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- C と x 軸で囲まれる図形：C 上にも x 軸上にもない点のうち，C と x 軸を横切らずに行ける範囲
（C と x 軸の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def region (k α β : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C k α β ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (C k α β ∪ xAxis)ᶜ p)}

/-- 図形の面積 S。 -/
noncomputable def area (k α β : ℝ) : ℝ := (volume (region k α β)).toReal

/-- 1/6公式より ∫_α^β k(x - α)(β - x) dx = k(β - α)³/6。 -/
theorem integral_parabola (k α β : ℝ) :
    ∫ x in α..β, parabola k α β x = k * (β - α) ^ 3 / 6 := by
  have : parabola k α β = fun x ↦ -k * ((x - α) * (x - β)) := by
    funext x
    unfold parabola
    ring
  rw [this, intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub]
  ring

/-- k > 0，α ≤ β のとき，C が x 軸より上（x 軸上を含む）にあるのは α ≤ x ≤ β の範囲に限る。 -/
theorem mem_Icc_of_nonneg {k α β x : ℝ} (hk : 0 < k) (hab : α ≤ β)
    (h : 0 ≤ parabola k α β x) : x ∈ Set.Icc α β := by
  unfold parabola at h
  constructor <;> by_contra hx <;> push Not at hx
  · nlinarith [mul_pos (mul_pos hk (sub_pos.2 hx)) (by linarith : 0 < β - x)]
  · nlinarith [mul_pos (mul_pos hk (by linarith : 0 < x - α)) (sub_pos.2 hx)]

/-- k > 0，α < β のとき，図形は α ≤ x ≤ β で 0 ≤ y ≤ k(x - α)(β - x) の部分。 -/
theorem region_eq {k α β : ℝ} (hk : 0 < k) (hab : α < β) :
    region k α β = {p | p.1 ∈ Set.Icc α β ∧ p.2 ∈ Set.Icc 0 (parabola k α β p.1)} := by
  have hc : Continuous (parabola k α β) := by unfold parabola; fun_prop
  have hRS : regionBetween (fun _ ↦ 0) (parabola k α β) (Set.Ioo α β) ⊆ (C k α β ∪ xAxis)ᶜ := by
    rintro ⟨x, y⟩ ⟨_, h₁, h₂⟩ (h | h)
    · change y = parabola k α β x at h
      exact absurd h h₂.ne
    · change y = 0 at h
      exact absurd h h₁.ne'
  refine NyushiMath.closure_enclosed_eq_between continuous_const hc hab ?_ hRS ?_ ?_
  · -- α < x < β で C は x 軸より上
    rintro x ⟨hx₁, hx₂⟩
    exact mul_pos (mul_pos hk (sub_pos.2 hx₁)) (sub_pos.2 hx₂)
  · -- 境界のうち C 上にも x 軸上にもない点は図形に入る（x = α，β では C は x 軸上）
    rintro ⟨x, y⟩ ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hq
    have hC : y ≠ parabola k α β x := fun h ↦ hq (Or.inl h)
    have hl : y ≠ 0 := fun h ↦ hq (Or.inr h)
    have hy₁' : 0 < y := lt_of_le_of_ne hy₁ hl.symm
    have hy₂' : y < parabola k α β x := lt_of_le_of_ne hy₂ hC
    refine ⟨⟨lt_of_le_of_ne hx₁ ?_, lt_of_le_of_ne hx₂ ?_⟩, hy₁', hy₂'⟩
    · rintro rfl
      simp only [parabola, sub_self, mul_zero, zero_mul] at hy₂'
      linarith
    · rintro rfl
      simp only [parabola, sub_self, mul_zero] at hy₂'
      linarith
  rintro ⟨x, y⟩ hpS hR
  have hC : y ≠ parabola k α β x := fun h ↦ hpS (Or.inl h)
  have hl : y ≠ 0 := fun h ↦ hpS (Or.inr h)
  rcases lt_or_gt_of_ne hC with hC | hC
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- C より下かつ x 軸より下：下向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun t ht hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y + -t = parabola k α β x at hq
        linarith
      · change y + -t = 0 at hq
        linarith
    · -- 0 < y < k(x - α)(β - x) ならば α < x < β で，図形に入る
      exfalso
      have hx := mem_Icc_of_nonneg hk hab.le (by linarith : 0 ≤ parabola k α β x)
      refine hR ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hl, hC⟩
      · rintro rfl
        simp only [parabola, sub_self, mul_zero, zero_mul] at hC
        linarith
      · rintro rfl
        simp only [parabola, sub_self, mul_zero] at hC
        linarith
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- C より上で x 軸より下：x < α または x > β で，外向きの水平な半直線
      have hx : x < α ∨ β < x := by
        by_contra hx
        push Not at hx
        have : 0 ≤ parabola k α β x :=
          mul_nonneg (mul_nonneg hk.le (sub_nonneg.2 hx.1)) (sub_nonneg.2 hx.2)
        linarith
      rcases hx with hx | hx
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
          (fun t ht hq ↦ ?_)
        simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with hq | hq
        · change y = parabola k α β (x + -t) at hq
          have : parabola k α β (x + -t) ≤ parabola k α β x := by
            unfold parabola
            nlinarith [mul_nonneg (mul_nonneg hk.le ht) (by linarith : 0 ≤ α + β - 2 * x + t)]
          linarith
        · change y = 0 at hq
          linarith
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
          (fun t ht hq ↦ ?_)
        simp only [mul_zero, add_zero, mul_one] at hq
        rcases hq with hq | hq
        · change y = parabola k α β (x + t) at hq
          have : parabola k α β (x + t) ≤ parabola k α β x := by
            unfold parabola
            nlinarith [mul_nonneg (mul_nonneg hk.le ht) (by linarith : 0 ≤ 2 * x - α - β + t)]
          linarith
        · change y = 0 at hq
          linarith
    · -- C より上かつ x 軸より上：上向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun t ht hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + t = parabola k α β x at hq
        linarith
      · change y + t = 0 at hq
        linarith

/-- k > 0，α < β のとき，面積は k(β - α)³/6。 -/
theorem area_eq {k α β : ℝ} (hk : 0 < k) (hab : α < β) : area k α β = k * (β - α) ^ 3 / 6 := by
  have hc : Continuous (parabola k α β) := by unfold parabola; fun_prop
  rw [area, region_eq hk hab, NyushiMath.area_between measurable_const hc.measurable hab.le
    continuous_const.integrableOn_Icc hc.integrableOn_Icc (fun x hx ↦
      mul_nonneg (mul_nonneg hk.le (sub_nonneg.2 hx.1)) (sub_nonneg.2 hx.2)),
    ← integral_parabola]
  simp

/-- 頂点が (-3, 1) ならば，2根の和は -6 で，x = -3 での値は 1。 -/
theorem sum_eq_and_top_of_vertex {k α β a : ℝ} (hk : 0 < k)
    (hv : ∀ x, parabola k α β x = a * (x + 3) ^ 2 + 1) :
    α + β = -6 ∧ k * (-3 - α) * (β + 3) = 1 := by
  have h₁ := hv (-2)
  have h₂ := hv (-4)
  have h₃ := hv (-3)
  unfold parabola at h₁ h₂ h₃
  refine ⟨?_, by linarith⟩
  have : k * (2 * (α + β + 6)) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left hk.ne'
  linarith

/-- 半幅 r で表すと、条件は 3 ≤ r² ≤ 9 となる（k = 1/r²）。 -/
theorem centered (r : ℝ) (hr : 0 < r) :
    Admissible (1 / r ^ 2) (-3 - r) (-3 + r) ↔ 3 ≤ r ^ 2 ∧ r ^ 2 ≤ 9 := by
  have hpos : 0 < r ^ 2 := by positivity
  have hy (x : ℝ) : parabola (1 / r ^ 2) (-3 - r) (-3 + r) x =
      (r ^ 2 - (x + 3) ^ 2) / r ^ 2 := by unfold parabola; ring
  have hv : ∃ a, ∀ x, parabola (1 / r ^ 2) (-3 - r) (-3 + r) x = a * (x + 3) ^ 2 + 1 :=
    ⟨-1 / r ^ 2, fun x ↦ by rw [hy]; field_simp; ring⟩
  simp only [Admissible, hy 0, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · rintro ⟨_, _, _, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact ⟨by positivity, by linarith, hv, by linarith, by linarith⟩

/-- 半幅 r のときの面積は 4r/3。 -/
theorem centered_area (r : ℝ) (hr : 0 < r) :
    area (1 / r ^ 2) (-3 - r) (-3 + r) = 4 * r / 3 := by
  rw [area_eq (by positivity) (by linarith)]
  field_simp
  ring

/-- 条件を満たす (k, α, β) は，半幅 r > 0 を用いて (1/r², -3 - r, -3 + r) と書ける。 -/
theorem exists_centered {k α β : ℝ} (h : Admissible k α β) :
    ∃ r, 0 < r ∧ k = 1 / r ^ 2 ∧ α = -3 - r ∧ β = -3 + r := by
  obtain ⟨hk, hab, ⟨a, hv⟩, _⟩ := h
  obtain ⟨hmid, htop⟩ := sum_eq_and_top_of_vertex hk hv
  refine ⟨(β - α) / 2, by linarith, ?_, by linarith, by linarith⟩
  apply (eq_div_iff (pow_ne_zero 2 (by linarith))).2
  have hα : -3 - α = (β - α) / 2 := by linarith
  have hβ : β + 3 = (β - α) / 2 := by linarith
  rw [hα, hβ] at htop
  linarith only [htop]

/-- 面積のとりうる値は閉区間 [4√3/3, 4] 全体である。 -/
theorem main (S : ℝ) :
    (∃ k α β, Admissible k α β ∧ area k α β = S) ↔
      S ∈ Set.Icc (4 * Real.sqrt 3 / 3) 4 := by
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hnonneg := Real.sqrt_nonneg (3 : ℝ)
  constructor
  · rintro ⟨k, α, β, hadm, rfl⟩
    obtain ⟨r, hr, rfl, rfl, rfl⟩ := exists_centered hadm
    obtain ⟨hl, hu⟩ := (centered r hr).1 hadm
    rw [centered_area r hr]
    constructor <;> nlinarith
  · rintro ⟨hl, hu⟩
    let r := 3 * S / 4
    have hr₁ : Real.sqrt 3 ≤ r := by dsimp [r]; linarith
    have hr₂ : r ≤ 3 := by dsimp [r]; linarith
    have hr : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hr₁
    refine ⟨1 / r ^ 2, -3 - r, -3 + r, (centered r hr).2 ⟨?_, ?_⟩, ?_⟩
    · nlinarith [sq_le_sq' (by linarith : -r ≤ Real.sqrt 3) hr₁]
    · nlinarith [sq_le_sq' (by linarith : -(3 : ℝ) ≤ r) hr₂]
    · rw [centered_area r hr]
      dsimp [r]
      ring

end NyushiMath.Tokyo.Y2026.Humanities.Problem01
