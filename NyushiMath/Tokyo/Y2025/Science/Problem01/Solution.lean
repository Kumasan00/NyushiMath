module

public import Mathlib
import NyushiMath.Lib.ArcLength
import NyushiMath.Lib.Area
import NyushiMath.Lib.Graph
import NyushiMath.Lib.ParametricCurve
import NyushiMath.Lib.RegionBetween

/-!
# 東京大学 2025年度入試 理科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Science.Problem01

open MeasureTheory Set

/-- 線分 XY を t : (1 - t) に内分する点。 -/
def divide (X Y : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (1 - t) • X + t • Y

/-- 点 A(0, 0), B(0, 1), C(1, 1), D(1, 0)。 -/
def A : ℝ × ℝ := (0, 0)
@[inherit_doc A] def B : ℝ × ℝ := (0, 1)
@[inherit_doc A] def C : ℝ × ℝ := (1, 1)
@[inherit_doc A] def D : ℝ × ℝ := (1, 0)

/-- 点 U_t：0 < t < 1 では P_t, Q_t, R_t から S_t, T_t を経て得られる点，U_0 = A，U_1 = D。 -/
noncomputable def U (t : ℝ) : ℝ × ℝ :=
  if t = 0 then A
  else if t = 1 then D
  else
    let P := divide A B t
    let Q := divide B C t
    let R := divide C D t
    divide (divide P Q t) (divide Q R t) t

/-- U_t の座標の式はすべての実数 t で成り立つ。 -/
theorem U_eq (t : ℝ) : U t = (3 * t ^ 2 - 2 * t ^ 3, 3 * t - 3 * t ^ 2) := by
  unfold U
  split_ifs with h₀ h₁
  · subst h₀; ext <;> simp [A]
  · subst h₁; ext <;> norm_num [D]
  · ext <;> simp [divide, A, B, C, D] <;> ring

/-- (1) U_t = (3t² - 2t³, 3t - 3t²)。 -/
theorem part1 (t : ℝ) (_ht₀ : 0 < t) (_ht₁ : t < 1) :
    U t = (3 * t ^ 2 - 2 * t ^ 3, 3 * t - 3 * t ^ 2) :=
  U_eq t

/-! ### (2) 面積 -/

/-- t が 0 ≤ t ≤ 1 の範囲を動くときに点 U_t が描く曲線と，線分 AD の和集合。 -/
noncomputable def boundary : Set (ℝ × ℝ) := U '' Set.Icc 0 1 ∪ segment ℝ A D

/-- 曲線 U_t (0 ≤ t ≤ 1) と線分 AD で囲まれた部分：曲線上にも線分 AD 上にもない点のうち，
曲線と線分 AD を横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def enclosed : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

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

/-- 曲線 U_t (0 ≤ t ≤ 1) は y = g(x) の形のグラフ（g は連続）：x(t) は t について単調増加なので，
t を x の関数とみて y を x の連続関数として表せる。 -/
theorem exists_graph : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t :=
  NyushiMath.exists_continuous_comp_eq_of_strictMonoOn zero_le_one continuous_yU.continuousOn
    continuous_xU.continuousOn strictMonoOn_xU

/-- 曲線 U_t (0 ≤ t ≤ 1) は y = g(u) (0 ≤ u ≤ 1) のグラフ。 -/
theorem image_U {g : ℝ → ℝ} (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) :
    U '' Icc 0 1 = {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = g p.1} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨t, ht, he⟩
    rw [show U t = (xU t, yU t) from U_eq t, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨xU_mem t ht, (hgx t ht).symm⟩
  · rintro ⟨hu, hv⟩
    change u ∈ Icc 0 1 at hu
    change v = g u at hv
    obtain ⟨t, ht, rfl⟩ := surjOn_xU u hu
    refine ⟨t, ht, ?_⟩
    rw [show U t = (xU t, yU t) from U_eq t, hv, hgx t ht]

/-- 線分 AD は y = 0 (0 ≤ u ≤ 1)。 -/
theorem segment_AD : segment ℝ A D = {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0} := by
  rw [A, D, NyushiMath.segment_horizontal, uIcc_of_le zero_le_one]

/-- 点が曲線 U_t (0 ≤ t ≤ 1) と線分 AD の和集合の上にあるのは，0 ≤ u ≤ 1 で v = g(u) または
v = 0 のとき。 -/
theorem mem_boundary {g : ℝ → ℝ} (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) (p : ℝ × ℝ) :
    p ∈ boundary ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ (p.2 = g p.1 ∨ p.2 = 0) := by
  rw [boundary, image_U hgx, segment_AD]
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- g(0) = y(0) = 0。 -/
theorem g_zero {g : ℝ → ℝ} (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) : g 0 = 0 := by
  have h := hgx 0 ⟨le_rfl, zero_le_one⟩
  norm_num [xU, yU] at h
  exact h

/-- g(1) = y(1) = 0。 -/
theorem g_one {g : ℝ → ℝ} (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) : g 1 = 0 := by
  have h := hgx 1 ⟨zero_le_one, le_rfl⟩
  norm_num [xU, yU] at h
  exact h

/-- 0 < u < 1 なら u = x(t) となる t は 0 < t < 1 だから g(u) = 3t(1 - t) > 0。 -/
theorem g_pos {g : ℝ → ℝ} (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) (u : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < g u := by
  obtain ⟨t, ⟨h₀, h₁⟩, rfl⟩ := surjOn_xU u (Ioo_subset_Icc_self hu)
  have ht₀ : t ≠ 0 := fun h ↦ by
    rw [h, show xU 0 = 0 by norm_num [xU]] at hu
    exact hu.1.ne rfl
  have ht₁ : t ≠ 1 := fun h ↦ by
    rw [h, show xU 1 = 1 by norm_num [xU]] at hu
    exact hu.2.ne rfl
  have := mul_pos (lt_of_le_of_ne h₀ (Ne.symm ht₀)) (sub_pos.2 (lt_of_le_of_ne h₁ ht₁))
  rw [hgx t ⟨h₀, h₁⟩, yU]
  nlinarith

/-- 0 ≤ u ≤ 1 なら g(u) ≥ 0：u = x(t) となる t をとると g(u) = 3t(1 - t) ≥ 0。 -/
theorem g_nonneg {g : ℝ → ℝ} (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) (u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ g u := by
  obtain ⟨t, ht, rfl⟩ := surjOn_xU u hu
  rw [hgx t ht, yU]
  nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]

/-- 囲まれた部分は 0 ≤ u ≤ 1, 0 ≤ v ≤ g(u) と表せる。 -/
theorem enclosed_eq {g : ℝ → ℝ} (hg : Continuous g)
    (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) :
    enclosed = {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (g p.1)} := by
  -- 境界は曲線 y = g(x) と線分 AD（y = 0）の 0 ≤ x ≤ 1 の部分で，x = 0，1 でつながる
  exact NyushiMath.closure_enclosed_arcs continuous_const hg
    (fun q ↦ by rw [mem_boundary hgx, or_comm]) zero_lt_one (g_pos hgx) (g_zero hgx).symm
    (g_one hgx).symm

/-- 置換積分：∫₀¹ g(u) du = ∫₀¹ y(t) x'(t) dt = 3/5。 -/
theorem integral_g {g : ℝ → ℝ} (hgx : ∀ t ∈ Icc (0 : ℝ) 1, g (xU t) = yU t) :
    ∫ u in (0 : ℝ)..1, g u = 3 / 5 := by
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
    simp only [Function.comp_apply, hgx t ht, yU]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add,
    intervalIntegral.integral_sub]
  · norm_num [intervalIntegral.integral_const_mul, integral_pow]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- (2) 囲まれた部分の面積は 3/5。 -/
theorem part2 : (MeasureTheory.volume enclosed).toReal = 3 / 5 := by
  obtain ⟨g, hg, hgx⟩ := exists_graph
  rw [enclosed_eq hg hgx, NyushiMath.area_between measurable_const hg.measurable zero_le_one
    continuous_const.integrableOn_Icc hg.integrableOn_Icc (g_nonneg hgx)]
  simp only [sub_zero, integral_g hgx]

/-! ### (3) 曲線の長さ -/

/-- 点 U_t を，ユークリッド距離を備えた平面の点とみなしたもの。 -/
noncomputable def UE (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[(U t).1, (U t).2]

/-- y'(t) = 3 - 6t。 -/
theorem hasDerivAt_yU (t : ℝ) : HasDerivAt yU (3 - 6 * t) t := by
  have := ((hasDerivAt_id t).const_mul 3).sub ((hasDerivAt_pow 2 t).const_mul 3)
  convert this using 1
  · ext s; simp [yU]
  · norm_num
    ring

/-- 速さ：√(x'(t)² + y'(t)²) = 3(2t² - 2t + 1)。 -/
theorem speed_eq (t : ℝ) :
    √((6 * t - 6 * t ^ 2) ^ 2 + (3 - 6 * t) ^ 2) = 3 * (2 * t ^ 2 - 2 * t + 1) := by
  rw [show (6 * t - 6 * t ^ 2) ^ 2 + (3 - 6 * t) ^ 2 = (3 * (2 * t ^ 2 - 2 * t + 1)) ^ 2 by ring]
  exact Real.sqrt_sq (by nlinarith [sq_nonneg (2 * t - 1)])

/-- (3) 0 ≤ t ≤ a で U_t が描く曲線の長さは 2a³ - 3a² + 3a。 -/
theorem part3 (a : ℝ) (ha₀ : 0 < a) (_ha₁ : a < 1) :
    arcLength UE 0 a = ENNReal.ofReal (2 * a ^ 3 - 3 * a ^ 2 + 3 * a) := by
  have hUE : UE = fun t ↦ !₂[xU t, yU t] := funext fun t ↦ by simp [UE, U_eq, xU, yU]
  rw [hUE, NyushiMath.arcLength_eq_ofReal_integral_sqrt (x' := fun t ↦ 6 * t - 6 * t ^ 2)
    (y' := fun t ↦ 3 - 6 * t) ha₀.le (fun t _ ↦ hasDerivAt_xU t) (fun t _ ↦ hasDerivAt_yU t)
    (by fun_prop) (by fun_prop)]
  congr 1
  simp_rw [speed_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_id]
  · simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

namespace Alt.Substitution

/-- s = 2t - 1 とおくと，速さ √(x'(t)² + y'(t)²) = (3/2)(1 + s²)。 -/
theorem speed_eq (t : ℝ) :
    √((6 * t - 6 * t ^ 2) ^ 2 + (3 - 6 * t) ^ 2) = 3 / 2 * (1 + (2 * t - 1) ^ 2) := by
  rw [show (6 * t - 6 * t ^ 2) ^ 2 + (3 - 6 * t) ^ 2 = (3 / 2 * (1 + (2 * t - 1) ^ 2)) ^ 2 by
    ring]
  exact Real.sqrt_sq (by positivity)

/-- 置換積分 s = 2t - 1（ds = 2 dt，t : 0 → a のとき s : -1 → 2a - 1）：
∫₀ᵃ (3/2)(1 + (2t - 1)²) dt = (1/2) ∫₋₁^{2a-1} (3/2)(1 + s²) ds。 -/
theorem integral_subst (a : ℝ) :
    ∫ t in (0 : ℝ)..a, 3 / 2 * (1 + (2 * t - 1) ^ 2) =
      (1 / 2) * ∫ s in (-1 : ℝ)..2 * a - 1, 3 / 2 * (1 + s ^ 2) := by
  rw [intervalIntegral.integral_comp_mul_sub (fun s ↦ 3 / 2 * (1 + s ^ 2)) two_ne_zero 1]
  norm_num

/-- (3) 別解（置換積分）：0 ≤ t ≤ a で U_t が描く曲線の長さは 2a³ - 3a² + 3a。
s = 2t - 1 とおいて速さを (3/2)(1 + s²) と表し，s について積分する。 -/
theorem part3 (a : ℝ) (ha₀ : 0 < a) (_ha₁ : a < 1) :
    arcLength UE 0 a = ENNReal.ofReal (2 * a ^ 3 - 3 * a ^ 2 + 3 * a) := by
  have hUE : UE = fun t ↦ !₂[xU t, yU t] := funext fun t ↦ by simp [UE, U_eq, xU, yU]
  rw [hUE, NyushiMath.arcLength_eq_ofReal_integral_sqrt (x' := fun t ↦ 6 * t - 6 * t ^ 2)
    (y' := fun t ↦ 3 - 6 * t) ha₀.le (fun t _ ↦ hasDerivAt_xU t) (fun t _ ↦ hasDerivAt_yU t)
    (by fun_prop) (by fun_prop)]
  congr 1
  simp_rw [speed_eq]
  rw [integral_subst, intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    integral_pow]
  · simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

end Alt.Substitution

end NyushiMath.Tokyo.Y2025.Science.Problem01
