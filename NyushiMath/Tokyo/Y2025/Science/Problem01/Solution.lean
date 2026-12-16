module

public import Mathlib
import NyushiMath.Lib.ArcLength
import NyushiMath.Lib.Area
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
曲線と線分 AD を横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（面積は変わらない）。 -/
def enclosed : Set (ℝ × ℝ) :=
  {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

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

/-- x⁻¹ は連続：単調で，[0, 1] の上への写像だから。 -/
theorem continuous_xInv : Continuous xInv := by
  let f : ℝ → Icc (0 : ℝ) 1 := fun u ↦ ⟨xInv u, xInv_mem u⟩
  have hf : Continuous f := Monotone.continuous_of_surjective
    (fun _ _ huv ↦ Subtype.mk_le_mk.2 (monotone_xInv huv))
    (fun ⟨t, ht⟩ ↦ ⟨xU t, Subtype.ext (xInv_xU t ht)⟩)
  exact continuous_subtype_val.comp hf

/-- g は連続。 -/
theorem continuous_g : Continuous g := continuous_yU.comp continuous_xInv

/-- 0 ≤ u ≤ 1 なら x(x⁻¹(u)) = u。 -/
theorem xU_xInv_of_mem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : xU (xInv u) = u := by
  rw [xU_xInv, clamp_of_mem u hu]

/-- 曲線 U_t (0 ≤ t ≤ 1) は y = g(u) (0 ≤ u ≤ 1) のグラフ。 -/
theorem image_U : U '' Icc 0 1 = {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = g p.1} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨t, ht, he⟩
    rw [show U t = (xU t, yU t) from U_eq t, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨xU_mem t ht, by rw [g, xInv_xU t ht]⟩
  · rintro ⟨hu, hv⟩
    change u ∈ Icc 0 1 at hu
    change v = g u at hv
    refine ⟨xInv u, xInv_mem u, ?_⟩
    rw [show U (xInv u) = (xU (xInv u), yU (xInv u)) from U_eq _, xU_xInv_of_mem u hu, hv]
    rfl

/-- 線分 AD は y = 0 (0 ≤ u ≤ 1)。 -/
theorem segment_AD : segment ℝ A D = {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0} := by
  rw [segment_eq_image]
  ext ⟨u, v⟩
  simp [A, D, eq_comm]

/-- 点が曲線 U_t (0 ≤ t ≤ 1) と線分 AD の和集合の上にあるのは，0 ≤ u ≤ 1 で v = g(u) または
v = 0 のとき。 -/
theorem mem_boundary (p : ℝ × ℝ) :
    p ∈ boundary ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ (p.2 = g p.1 ∨ p.2 = 0) := by
  rw [boundary, image_U, segment_AD]
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- x⁻¹(0) = 0。 -/
theorem xInv_zero : xInv 0 = 0 := by
  have h := xInv_xU 0 ⟨le_rfl, zero_le_one⟩
  rwa [show xU 0 = 0 by norm_num [xU]] at h

/-- x⁻¹(1) = 1。 -/
theorem xInv_one : xInv 1 = 1 := by
  have h := xInv_xU 1 ⟨zero_le_one, le_rfl⟩
  rwa [show xU 1 = 1 by norm_num [xU]] at h

/-- g(0) = y(0) = 0。 -/
theorem g_zero : g 0 = 0 := by
  rw [g, xInv_zero]
  norm_num [yU]

/-- g(1) = y(1) = 0。 -/
theorem g_one : g 1 = 0 := by
  rw [g, xInv_one]
  norm_num [yU]

/-- 0 < u < 1 なら 0 < x⁻¹(u) < 1 だから g(u) = 3t(1 - t) > 0（t = x⁻¹(u)）。 -/
theorem g_pos (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < g u := by
  obtain ⟨h₀, h₁⟩ := xInv_mem u
  have hx := xU_xInv_of_mem u (Ioo_subset_Icc_self hu)
  have ht₀ : xInv u ≠ 0 := fun h ↦ by
    rw [h, show xU 0 = 0 by norm_num [xU]] at hx
    exact hu.1.ne hx
  have ht₁ : xInv u ≠ 1 := fun h ↦ by
    rw [h, show xU 1 = 1 by norm_num [xU]] at hx
    exact hu.2.ne' hx
  have := mul_pos (lt_of_le_of_ne h₀ (Ne.symm ht₀)) (sub_pos.2 (lt_of_le_of_ne h₁ ht₁))
  unfold g yU
  nlinarith

/-- 0 ≤ g ≤ 1。 -/
theorem g_mem (u : ℝ) : g u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := xInv_mem u
  unfold g yU
  constructor <;> nlinarith [sq_nonneg (xInv u - 1 / 2)]

/-- 囲まれた部分は 0 < u < 1, 0 < v < g(u) と表せる。 -/
theorem enclosed_eq : enclosed = regionBetween (fun _ ↦ 0) g (Ioo 0 1) := by
  have hRS : regionBetween (fun _ ↦ 0) g (Ioo 0 1) ⊆ boundaryᶜ := by
    rintro ⟨x, y⟩ ⟨_, h₁, h₂⟩ h
    rcases ((mem_boundary _).1 h).2 with h | h
    · exact h₂.ne h
    · exact h₁.ne' h
  refine NyushiMath.enclosed_eq_regionBetween continuous_const continuous_g g_pos hRS ?_ ?_
  · rintro ⟨x, y⟩ hx ⟨hy₀, hy₁⟩ hq
    rw [mem_compl_iff, mem_boundary] at hq
    have hy : y ≠ g x := fun h ↦ hq ⟨hx, Or.inl h⟩
    have hy' : y ≠ 0 := fun h ↦ hq ⟨hx, Or.inr h⟩
    have hy₀' : 0 < y := lt_of_le_of_ne hy₀ (Ne.symm hy')
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hy₀', lt_of_le_of_ne hy₁ hy⟩
    · rintro h
      change 0 = x at h
      rw [← h, g_zero] at hy₁
      linarith
    · rintro rfl
      rw [g_one] at hy₁
      linarith
  rintro ⟨x, y⟩ hp hR
  rw [mem_boundary] at hp
  -- 上向きの半直線が曲線とも線分とも交わらないとき
  have up (h : x ∈ Icc (0 : ℝ) 1 → g x < y ∧ 0 < y) :
      ¬ Bornology.IsBounded (connectedComponentIn boundaryᶜ (x, y)) := by
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
      (fun t ht hq ↦ ?_)
    obtain ⟨hqx, hq⟩ := (mem_boundary _).1 hq
    simp only [mul_zero, add_zero, mul_one] at hqx hq
    obtain ⟨h₁, h₂⟩ := h hqx
    rcases hq with hq | hq <;> linarith
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hy : y ≠ g x := fun h ↦ hp ⟨hx, Or.inl h⟩
    have hy' : y ≠ 0 := fun h ↦ hp ⟨hx, Or.inr h⟩
    rcases lt_or_gt_of_ne hy' with hy' | hy'
    · -- 線分 AD より下：下向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun t ht hq ↦ ?_)
      obtain ⟨_, hq⟩ := (mem_boundary _).1 hq
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · linarith [(g_mem x).1]
      · linarith
    rcases lt_or_gt_of_ne hy with hy | hy
    · -- 0 < y < g(x)：g(0) = g(1) = 0 より 0 < x < 1 だから囲まれた部分に入る
      refine absurd ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hy', hy⟩ hR
      · rintro h
        change 0 = x at h
        rw [← h, g_zero] at hy
        linarith
      · rintro rfl
        rw [g_one] at hy
        linarith
    · -- 曲線より上：上向きの半直線
      exact up fun _ ↦ ⟨hy, hy'⟩
  · -- 0 ≤ x ≤ 1 の外：上向きの半直線
    exact up fun h ↦ absurd h hx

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
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add,
    intervalIntegral.integral_sub]
  · norm_num [intervalIntegral.integral_const_mul, integral_pow]
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- (2) 囲まれた部分の面積は 3/5。 -/
theorem part2 : (MeasureTheory.volume enclosed).toReal = 3 / 5 := by
  have hint : IntegrableOn g (Icc 0 1) :=
    Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_g.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (g_mem u).1]; exact (g_mem u).2)
  rw [enclosed_eq, NyushiMath.area_regionBetween zero_le_one continuous_const.integrableOn_Icc
    hint fun u _ ↦ (g_mem u).1]
  simp only [sub_zero, integral_g]

/-! ### (3) 曲線の長さ -/

/-- 点 U_t を，ユークリッド距離を備えた平面の点とみなしたもの。 -/
noncomputable def UE (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[(U t).1, (U t).2]

/-- 0 ≤ t ≤ a で U_t が描く曲線の長さ：曲線の全変動（内接する折れ線の長さの上限）。 -/
noncomputable def length (a : ℝ) : ℝ := (eVariationOn UE (Icc 0 a)).toReal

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
    length a = 2 * a ^ 3 - 3 * a ^ 2 + 3 * a := by
  have hUE : UE = fun t ↦ !₂[xU t, yU t] := funext fun t ↦ by simp [UE, U_eq, xU, yU]
  rw [length, hUE, NyushiMath.eVariationOn_eq_integral_sqrt (x' := fun t ↦ 6 * t - 6 * t ^ 2)
    (y' := fun t ↦ 3 - 6 * t) ha₀.le (fun t _ ↦ hasDerivAt_xU t) (fun t _ ↦ hasDerivAt_yU t)
    (by fun_prop) (by fun_prop)]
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
    length a = 2 * a ^ 3 - 3 * a ^ 2 + 3 * a := by
  have hUE : UE = fun t ↦ !₂[xU t, yU t] := funext fun t ↦ by simp [UE, U_eq, xU, yU]
  rw [length, hUE, NyushiMath.eVariationOn_eq_integral_sqrt (x' := fun t ↦ 6 * t - 6 * t ^ 2)
    (y' := fun t ↦ 3 - 6 * t) ha₀.le (fun t _ ↦ hasDerivAt_xU t) (fun t _ ↦ hasDerivAt_yU t)
    (by fun_prop) (by fun_prop)]
  simp_rw [speed_eq]
  rw [integral_subst, intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    integral_pow]
  · simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

end Alt.Substitution

end NyushiMath.Tokyo.Y2025.Science.Problem01
