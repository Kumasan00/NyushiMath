module

public import Mathlib

/-!
# 2025年度入試 理科 第1問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem01

open MeasureTheory Set

/-- 線分 XY を t : (1 - t) に内分する点。 -/
def divide (X Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (1 - t) • X + t • Y

/-- 点 A(0, 0), B(0, 1), C(1, 1), D(1, 0)。 -/
def A : ℝ × ℝ := (0, 0)
@[inherit_doc A] def B : ℝ × ℝ := (0, 1)
@[inherit_doc A] def C : ℝ × ℝ := (1, 1)
@[inherit_doc A] def D : ℝ × ℝ := (1, 0)

/-- P_t, Q_t, R_t から S_t, T_t を経て得られる点 U_t。この式で t = 0, 1 とした値は
問題文の U_0 = A, U_1 = D と一致する（`U_zero`, `U_one`）。 -/
def U (t : ℝ) : ℝ × ℝ :=
  let P := divide A B t
  let Q := divide B C t
  let R := divide C D t
  divide (divide P Q t) (divide Q R t) t

/-- 定義式の t = 0 での値は A（問題文の U_0 = A と整合する）。 -/
theorem U_zero : U 0 = A := by
  ext <;> simp [U, divide, A]

/-- 定義式の t = 1 での値は D（問題文の U_1 = D と整合する）。 -/
theorem U_one : U 1 = D := by
  ext <;> simp [U, divide, D]

/-- U_t の座標の式はすべての実数 t で成り立つ。 -/
theorem U_eq (t : ℝ) : U t = (3 * t ^ 2 - 2 * t ^ 3, 3 * t - 3 * t ^ 2) := by
  ext <;> simp [U, divide, A, B, C, D] <;> ring

/-- (1) U_t = (3t² - 2t³, 3t - 3t²)。 -/
theorem part1 (t : ℝ) (_ht₀ : 0 < t) (_ht₁ : t < 1) :
    U t = (3 * t ^ 2 - 2 * t ^ 3, 3 * t - 3 * t ^ 2) :=
  U_eq t

/-! ### (2) 面積 -/

/-- 曲線 U_t (0 ≤ t ≤ 1) と線分 AD で囲まれた部分：曲線と線分 AD の間にある点全体。 -/
def enclosed : Set (ℝ × ℝ) :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, p.1 = (U t).1 ∧ 0 ≤ p.2 ∧ p.2 ≤ (U t).2}

/-- U_t の x 座標 x(t) = 3t² - 2t³。 -/
def xU (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

/-- U_t の y 座標 y(t) = 3t - 3t²。 -/
def yU (t : ℝ) : ℝ := 3 * t - 3 * t ^ 2

/-- x'(t) = 6t - 6t²。 -/
theorem hasDerivAt_xU (t : ℝ) : HasDerivAt xU (6 * t - 6 * t ^ 2) t := by
  have := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
  convert this using 1
  · ext s; simp [xU]
  · norm_num
    ring

/-- y'(t) = 3 - 6t。 -/
theorem hasDerivAt_yU (t : ℝ) : HasDerivAt yU (3 - 6 * t) t := by
  have := ((hasDerivAt_id t).const_mul 3).sub ((hasDerivAt_pow 2 t).const_mul 3)
  convert this using 1
  · ext s; simp [yU]
  · norm_num
    ring

/-- x(t) は連続。 -/
theorem continuous_xU : Continuous xU := by unfold xU; fun_prop

/-- y(t) は連続。 -/
theorem continuous_yU : Continuous yU := by unfold yU; fun_prop

/-- x(t) は [0, 1] 上で狭義単調増加：x(t) - x(s) = (t - s)(t(1 - s) + s(1 - t) + 2t(1 - t) + 2s(1 - s))。 -/
theorem strictMonoOn_xU : StrictMonoOn xU (Icc 0 1) := by
  intro s ⟨hs₀, hs₁⟩ t ⟨ht₀, ht₁⟩ hst
  have h : xU t - xU s =
      (t - s) * (t * (1 - s) + s * (1 - t) + 2 * t * (1 - t) + 2 * s * (1 - s)) := by
    unfold xU; ring
  have : 0 < (t - s) * (t * (1 - s) + s * (1 - t) + 2 * t * (1 - t) + 2 * s * (1 - s)) := by
    apply mul_pos (by linarith)
    have : 0 < t * (1 - s) := mul_pos (by linarith) (by linarith)
    have := mul_nonneg hs₀ (by linarith : 0 ≤ 1 - t)
    have := mul_nonneg ht₀ (by linarith : 0 ≤ 1 - t)
    have := mul_nonneg hs₀ (by linarith : 0 ≤ 1 - s)
    linarith
  linarith

/-- x(t) は [0, 1] を [0, 1] 全体にうつす。 -/
theorem surjOn_xU (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1, xU t = u := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) continuous_xU.continuousOn
  have h0 : xU 0 = 0 := by norm_num [xU]
  have h1 : xU 1 = 1 := by norm_num [xU]
  rw [h0, h1] at h
  exact h hu

/-- 0 ≤ t ≤ 1 なら 0 ≤ x(t) ≤ 1。 -/
theorem xU_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : xU t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := ht
  unfold xU
  constructor <;> nlinarith [mul_nonneg (mul_nonneg h₀ h₀) (by linarith : (0 : ℝ) ≤ 1 - t),
    mul_nonneg (sq_nonneg (1 - t)) (by linarith : (0 : ℝ) ≤ 1 + 2 * t)]

/-- u を [0, 1] に押し込む。 -/
def clamp (u : ℝ) : ℝ := max 0 (min u 1)

/-- clamp の値は [0, 1] に入る。 -/
theorem clamp_mem (u : ℝ) : clamp u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- [0, 1] 上では clamp は恒等写像。 -/
theorem clamp_of_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : clamp u = u := by
  unfold clamp
  rw [min_eq_left hu.2, max_eq_right hu.1]

/-- clamp は単調増加。 -/
theorem monotone_clamp : Monotone clamp := fun _ _ h ↦ max_le_max le_rfl (min_le_min h le_rfl)

/-- x(t) の [0, 1] 上の逆関数（[0, 1] の外では端点の値に延長して単調にする）。 -/
noncomputable def xInv (u : ℝ) : ℝ := Function.invFunOn xU (Icc 0 1) (clamp u)

/-- x⁻¹(u) は [0, 1] に入る。 -/
theorem xInv_mem (u : ℝ) : xInv u ∈ Icc (0 : ℝ) 1 :=
  Function.invFunOn_mem (surjOn_xU _ (clamp_mem u))

/-- x(x⁻¹(u)) = clamp(u)。 -/
theorem xU_xInv (u : ℝ) : xU (xInv u) = clamp u :=
  Function.invFunOn_eq (surjOn_xU _ (clamp_mem u))

/-- 0 ≤ t ≤ 1 なら x⁻¹(x(t)) = t。 -/
theorem xInv_xU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : xInv (xU t) = t := by
  apply strictMonoOn_xU.injOn (xInv_mem _) ht
  rw [xU_xInv, clamp_of_mem _ (xU_mem t ht)]

/-- x⁻¹ は単調増加。 -/
theorem monotone_xInv : Monotone xInv := by
  intro u v huv
  by_contra! h
  have := strictMonoOn_xU (xInv_mem v) (xInv_mem u) h
  rw [xU_xInv, xU_xInv] at this
  exact absurd (monotone_clamp huv) (not_le.2 this)

/-- 囲まれた部分の上側の境界 y = g(u) = y(x⁻¹(u))。 -/
noncomputable def g (u : ℝ) : ℝ := yU (xInv u)

/-- g は可測。 -/
theorem measurable_g : Measurable g :=
  continuous_yU.measurable.comp monotone_xInv.measurable

/-- 囲まれた部分は 0 ≤ u ≤ 1, 0 ≤ v ≤ g(u) と表せる。 -/
theorem enclosed_eq : enclosed = {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (g p.1)} := by
  ext ⟨u, v⟩
  simp only [enclosed, U_eq, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl, h₀, h₁⟩
    have hx := xInv_xU t ht
    unfold xU at hx
    refine ⟨xU_mem t ht, h₀, ?_⟩
    rw [g, hx]
    exact h₁
  · rintro ⟨hu, h₀, h₁⟩
    have hx := xU_xInv u
    rw [clamp_of_mem u hu] at hx
    exact ⟨xInv u, xInv_mem u, by unfold xU at hx; linarith, h₀, h₁⟩

/-- 縦線集合 {(u, v) | u ∈ s, 0 ≤ v ≤ G(u)} の面積は ∫_s G⁺。 -/
theorem volume_under_graph (G : ℝ → ℝ) (hG : Measurable G) (s : Set ℝ) (hs : MeasurableSet s) :
    volume {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc 0 (G p.1)} = ∫⁻ u in s, ENNReal.ofReal (G u) := by
  classical
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc 0 (G p.1)} :=
    measurableSet_region_between_cc measurable_const hG hs
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have h : (fun u ↦ volume (Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc 0 (G p.1)})) =
      s.indicator fun u ↦ ENNReal.ofReal (G u) := by
    funext u
    rw [indicator_apply]
    split_ifs with hu
    · have : Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc 0 (G p.1)} = Icc 0 (G u) := by
        ext v; simp [hu]
      rw [this, Real.volume_Icc, sub_zero]
    · have : Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc 0 (G p.1)} = ∅ := by
        ext v; simp [hu]
      rw [this, measure_empty]
  rw [h, lintegral_indicator hs]

/-- 0 ≤ g ≤ 1。 -/
theorem g_mem (u : ℝ) : g u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := xInv_mem u
  unfold g yU
  constructor <;> nlinarith [sq_nonneg (xInv u - 1 / 2)]

/-- 置換積分：∫₀¹ g(u) du = ∫₀¹ y(t) x'(t) dt = 3/5。 -/
theorem integral_g : ∫ u in (0 : ℝ)..1, g u = 3 / 5 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) (a := 0) (b := 1)
    continuous_xU.continuousOn (fun t _ ↦ hasDerivAt_xU t) (fun t ht ↦ by
      simp only [zero_le_one, min_eq_left, max_eq_right, mem_Ioo] at ht
      nlinarith [ht.1, ht.2])
  have h0 : xU 0 = 0 := by norm_num [xU]
  have h1 : xU 1 = 1 := by norm_num [xU]
  rw [h0, h1] at hsub
  rw [← hsub]
  have hcongr : EqOn (fun t ↦ (g ∘ xU) t * (6 * t - 6 * t ^ 2))
      (fun t ↦ 18 * t ^ 2 - 36 * t ^ 3 + 18 * t ^ 4) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [Function.comp_apply, g, xInv_xU t ht, yU]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hF (t : ℝ) : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 3 - 9 * t ^ 4 + 18 / 5 * t ^ 5)
      (18 * t ^ 2 - 36 * t ^ 3 + 18 * t ^ 4) t := by
    have := (((hasDerivAt_pow 3 t).const_mul 6).sub ((hasDerivAt_pow 4 t).const_mul 9)).add
      ((hasDerivAt_pow 5 t).const_mul (18 / 5))
    convert this using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t : ℝ ↦ 18 * t ^ 2 - 36 * t ^ 3 + 18 * t ^ 4).intervalIntegrable
      _ _)]
  norm_num

/-- (2) 囲まれた部分の面積は 3/5。 -/
theorem part2 : (MeasureTheory.volume enclosed).toReal = 3 / 5 := by
  have hint : IntegrableOn g (Icc 0 1) :=
    Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_g.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (g_mem u).1]; exact (g_mem u).2)
  rw [enclosed_eq, volume_under_graph g measurable_g _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ (g_mem u).1),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_g]
  norm_num

/-! ### (3) 曲線の長さ -/

/-- √(x'(t)² + y'(t)²) = 6t² - 6t + 3。 -/
theorem speed_eq (t : ℝ) :
    Real.sqrt (deriv (fun s ↦ (U s).1) t ^ 2 + deriv (fun s ↦ (U s).2) t ^ 2) =
      6 * t ^ 2 - 6 * t + 3 := by
  have hx : (fun s ↦ (U s).1) = xU := by funext s; rw [U_eq]; rfl
  have hy : (fun s ↦ (U s).2) = yU := by funext s; rw [U_eq]; rfl
  rw [hx, hy, (hasDerivAt_xU t).deriv, (hasDerivAt_yU t).deriv]
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by nlinarith [sq_nonneg (2 * t - 1)])]
  ring

/-- 速さ √(x'(t)² + y'(t)²) の 0 から a までの積分は 2a³ - 3a² + 3a。 -/
theorem integral_speed (a : ℝ) :
    ∫ t in (0 : ℝ)..a, Real.sqrt (deriv (fun s ↦ (U s).1) t ^ 2 + deriv (fun s ↦ (U s).2) t ^ 2)
      = 2 * a ^ 3 - 3 * a ^ 2 + 3 * a := by
  simp only [speed_eq]
  have hF (t : ℝ) : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 3 - 3 * t ^ 2 + 3 * t)
      (6 * t ^ 2 - 6 * t + 3) t := by
    have := (((hasDerivAt_pow 3 t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 3)).add
      ((hasDerivAt_id t).const_mul 3)
    convert this using 1
    · ext s; simp
    · norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t : ℝ ↦ 6 * t ^ 2 - 6 * t + 3).intervalIntegrable _ _)]
  ring

/-- 点 U_t を，ユークリッド距離を備えた平面の点とみなしたもの。 -/
noncomputable def UE (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[(U t).1, (U t).2]

/-- 0 ≤ t ≤ a で U_t が描く曲線の長さ：曲線の全変動（内接する折れ線の長さの上限）。 -/
noncomputable def length (a : ℝ) : ℝ := (eVariationOn UE (Icc 0 a)).toReal

/-- (3) 0 ≤ t ≤ a で U_t が描く曲線の長さは 2a³ - 3a² + 3a。 -/
theorem part3 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) : length a = 2 * a ^ 3 - 3 * a ^ 2 + 3 * a := by
  sorry

end TodaiMath.Y2025.Science.Problem01
