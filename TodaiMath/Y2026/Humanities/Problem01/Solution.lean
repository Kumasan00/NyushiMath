module

public import Mathlib

/-!
# 2026年度入試 文科 第1問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Humanities.Problem01

open MeasureTheory

/-- 放物線 C: y = k(x - α)(β - x)。 -/
def parabola (k α β x : ℝ) : ℝ := k * (x - α) * (β - x)

/-- 条件：k > 0，α < β，C の頂点は (-3, 1)（C は y = a(x + 3)² + 1 の形），C は y 軸と
-2 ≤ y ≤ 0 の範囲で交わる。 -/
def Admissible (k α β : ℝ) : Prop :=
  0 < k ∧ α < β ∧ (∃ a, ∀ x, parabola k α β x = a * (x + 3) ^ 2 + 1) ∧
    parabola k α β 0 ∈ Set.Icc (-2) 0

/-- C と x 軸で囲まれる図形：x 軸と C の間にある点全体。 -/
def region (k α β : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ parabola k α β p.1}

/-- 図形の面積 S。 -/
noncomputable def area (k α β : ℝ) : ℝ := (volume (region k α β)).toReal

/-- 定積分 ∫_α^β k(x - α)(β - x) dx = k(β - α)³/6。 -/
theorem integral_parabola (k α β : ℝ) :
    ∫ x in α..β, parabola k α β x = k * (β - α) ^ 3 / 6 := by
  let F := fun x : ℝ ↦ k * ((β - α) * (x - α) ^ 2 / 2 - (x - α) ^ 3 / 3)
  have hd (x : ℝ) : HasDerivAt F (parabola k α β x) x := by
    have h := (hasDerivAt_id x).sub_const α
    convert ((((h.pow 2).const_mul (β - α)).div_const 2).sub
      ((h.pow 3).div_const 3) |>.const_mul k) using 1 <;> dsimp [F, parabola]
    ring
  have hc : Continuous (parabola k α β) := by unfold parabola; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hc.intervalIntegrable _ _)]
  dsimp [F]
  ring

/-- 図形の面積は C の x 軸より上の部分の積分 ∫ max(f, 0) に等しい。 -/
theorem volume_region (k α β : ℝ) :
    volume (region k α β) = ∫⁻ x, ENNReal.ofReal (parabola k α β x) := by
  have hf : Measurable fun p : ℝ × ℝ ↦ parabola k α β p.1 := by unfold parabola; fun_prop
  have hm : MeasurableSet (region k α β) :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd hf)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  congr 1
  funext x
  have : Prod.mk x ⁻¹' region k α β = Set.Icc 0 (parabola k α β x) := rfl
  rw [this, Real.volume_Icc, sub_zero]

/-- k > 0，α ≤ β のとき，C が x 軸より上にあるのは α ≤ x ≤ β の範囲に限る。 -/
theorem mem_Icc_of_pos {k α β x : ℝ} (hk : 0 < k) (hab : α ≤ β)
    (h : 0 < parabola k α β x) : x ∈ Set.Icc α β := by
  unfold parabola at h
  constructor <;> by_contra hx <;> push Not at hx
  · nlinarith [mul_pos (mul_pos hk (sub_pos.2 hx)) (by linarith : 0 < β - x)]
  · nlinarith [mul_pos (mul_pos hk (by linarith : 0 < x - α)) (sub_pos.2 hx)]

/-- k > 0，α ≤ β のとき，面積は k(β - α)³/6。 -/
theorem area_eq {k α β : ℝ} (hk : 0 < k) (hab : α ≤ β) : area k α β = k * (β - α) ^ 3 / 6 := by
  have hc : Continuous (parabola k α β) := by unfold parabola; fun_prop
  have hsupp : (Function.support fun x ↦ ENNReal.ofReal (parabola k α β x)) ⊆ Set.Icc α β :=
    fun x hx ↦ mem_Icc_of_pos hk hab (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx))
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc α β)] parabola k α β := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    exact mul_nonneg (mul_nonneg hk.le (sub_nonneg.2 hx.1)) (sub_nonneg.2 hx.2)
  rw [area, volume_region, ← setLIntegral_eq_of_support_subset hsupp,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_parabola]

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

end TodaiMath.Y2026.Humanities.Problem01
