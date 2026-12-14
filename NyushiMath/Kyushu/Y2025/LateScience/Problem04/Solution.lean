module

public import Mathlib
import NyushiMath.Lib.ArcLength
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 九州大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem04

open MeasureTheory Set Filter Topology Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の x 座標 x = -cos θ - θ sin θ。 -/
noncomputable def xC (θ : ℝ) : ℝ := -cos θ - θ * sin θ

/-- 曲線 C の y 座標 y = sin θ - θ cos θ。 -/
noncomputable def yC (θ : ℝ) : ℝ := sin θ - θ * cos θ

/-- 媒介変数 θ に対応する曲線 C 上の点 (x(θ), y(θ))。 -/
noncomputable def P (θ : ℝ) : Plane := !₂[xC θ, yC θ]

/-- 曲線 C：点 (x(θ), y(θ))（0 ≤ θ ≤ π）全体。 -/
noncomputable def curve : Set Plane := P '' Icc 0 π

/-- C の媒介変数 θ に対応する点における接線：点 (x(θ), y(θ)) を通り，方向ベクトルが
(x'(θ), y'(θ)) の直線。x'(θ) = y'(θ) = 0 となる θ では平面全体になり，直線ではない。 -/
noncomputable def tangent (θ : ℝ) : Set Plane :=
  {X | deriv yC θ * (X 0 - xC θ) = deriv xC θ * (X 1 - yC θ)}

/-- 直線 L は y 軸と平行：L は x = c の形の直線。 -/
def IsVertical (L : Set Plane) : Prop := ∃ c, L = {X | X 0 = c}

/-- dx/dθ = -θ cos θ。 -/
theorem hasDerivAt_xC (θ : ℝ) : HasDerivAt xC (-θ * cos θ) θ := by
  have := ((hasDerivAt_cos θ).neg.sub ((hasDerivAt_id θ).mul (hasDerivAt_sin θ)))
  convert this using 1
  · rfl
  · simp only [id]; ring

/-- dy/dθ = θ sin θ。 -/
theorem hasDerivAt_yC (θ : ℝ) : HasDerivAt yC (θ * sin θ) θ := by
  have := (hasDerivAt_sin θ).sub ((hasDerivAt_id θ).mul (hasDerivAt_cos θ))
  convert this using 1
  · rfl
  · simp only [id]; ring

/-- x'(θ) = -θ cos θ。 -/
theorem deriv_xC (θ : ℝ) : deriv xC θ = -θ * cos θ := (hasDerivAt_xC θ).deriv
/-- y'(θ) = θ sin θ。 -/
theorem deriv_yC (θ : ℝ) : deriv yC θ = θ * sin θ := (hasDerivAt_yC θ).deriv
/-- x(θ) は連続。 -/
theorem continuous_xC : Continuous xC := by unfold xC; fun_prop
/-- y(θ) は連続。 -/
theorem continuous_yC : Continuous yC := by unfold yC; fun_prop

/-- 0 ≤ θ ≤ π/2 で x'(θ) < 0（端点を除く）なので x は減少。 -/
theorem xC_strictAntiOn : StrictAntiOn xC (Icc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_xC.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  rw [deriv_xC]
  have := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  nlinarith [hθ.1]

/-- π/2 ≤ θ ≤ π で x'(θ) > 0（端点を除く）なので x は増加。 -/
theorem xC_strictMonoOn : StrictMonoOn xC (Icc (π / 2) π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_xC.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  rw [deriv_xC]
  have := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, pi_pos])
  nlinarith [hθ.1, pi_pos]

/-- 0 ≤ θ ≤ π で y'(θ) > 0（端点を除く）なので y は増加。 -/
theorem yC_strictMonoOn : StrictMonoOn yC (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_yC.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  rw [deriv_yC]
  exact mul_pos hθ.1 (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

/-- x(π/2) = -π/2。 -/
theorem xC_pi_div_two : xC (π / 2) = -(π / 2) := by simp [xC]
/-- y(π/2) = 1。 -/
theorem yC_pi_div_two : yC (π / 2) = 1 := by simp [yC]
/-- θ = 0 に対応する点は (-1, 0)。 -/
theorem P_zero : P 0 = !₂[-1, 0] := by simp [P, xC, yC]
/-- θ = π に対応する点は (1, π)。 -/
theorem P_pi : P π = !₂[1, π] := by simp [P, xC, yC]

/-- 点 θ の右側の近くで f の値が f(θ) より大きければ，f は θ で極大でない。 -/
theorem not_isLocalMax_of_right {f : ℝ → ℝ} {θ : ℝ} (h : ∀ᶠ y in 𝓝[>] θ, f θ < f y) :
    ¬IsLocalMax f θ := fun hm ↦ by
  obtain ⟨y, h₁, h₂⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and h).exists
  exact absurd h₂ (not_lt.2 h₁)

/-- 点 θ の左側の近くで f の値が f(θ) より大きければ，f は θ で極大でない。 -/
theorem not_isLocalMax_of_left {f : ℝ → ℝ} {θ : ℝ} (h : ∀ᶠ y in 𝓝[<] θ, f θ < f y) :
    ¬IsLocalMax f θ := fun hm ↦ by
  obtain ⟨y, h₁, h₂⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and h).exists
  exact absurd h₂ (not_lt.2 h₁)

/-- 点 θ の左側の近くで f の値が f(θ) より小さければ，f は θ で極小でない。 -/
theorem not_isLocalMin_of_left {f : ℝ → ℝ} {θ : ℝ} (h : ∀ᶠ y in 𝓝[<] θ, f y < f θ) :
    ¬IsLocalMin f θ := fun hm ↦ by
  obtain ⟨y, h₁, h₂⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and h).exists
  exact absurd h₂ (not_lt.2 h₁)

/-- 0 ≤ θ ≤ π で接線が y 軸に平行になるのは θ = π/2 のときだけ（θ = 0 では x'(θ) = y'(θ) = 0 で
接線が直線にならない）。 -/
theorem isVertical_tangent_iff {θ : ℝ} (hθ : θ ∈ Icc 0 π) : IsVertical (tangent θ) ↔ θ = π / 2 := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 : (!₂[c, 0] : Plane) ∈ tangent θ := by rw [hc]; simp
    have h1 : (!₂[c, 1] : Plane) ∈ tangent θ := by rw [hc]; simp
    simp only [tangent, mem_ofPred_eq, deriv_xC, deriv_yC] at h0 h1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      neg_mul, zero_sub, mul_neg, neg_neg] at h0 h1
    have hx : θ * cos θ = 0 := by linarith
    rcases mul_eq_zero.1 hx with h | h
    · subst h
      have h2 : (!₂[c + 1, 0] : Plane) ∈ tangent 0 := by simp [tangent, deriv_xC, deriv_yC]
      rw [hc] at h2
      simp at h2
    · exact injOn_cos hθ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by rw [h, cos_pi_div_two])
  · rintro rfl
    refine ⟨-(π / 2), ?_⟩
    ext X
    simp only [tangent, mem_ofPred_eq, deriv_xC, deriv_yC, sin_pi_div_two, cos_pi_div_two,
      xC_pi_div_two]
    constructor
    · intro h
      have : π / 2 * (X 0 + π / 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith [pi_pos]
      · linarith
    · intro h; rw [h]; ring

/-- (1) dx/dθ = -θ cos θ，dy/dθ = θ sin θ。x は 0 ≤ θ ≤ π/2 で減少，π/2 ≤ θ ≤ π で増加し，
θ = π/2 で極小値 -π/2 をとり，極大値はない。y は 0 ≤ θ ≤ π で増加し，極値をもたない。
C は (-1, 0) から (1, π) に至り，y 軸に平行な直線と接するときの接点は (-π/2, 1)。
両端の接線は水平（θ = 0 では x'(θ) = y'(θ) = 0 なので，接線の傾き y'(θ)/x'(θ) が
θ → +0 で 0 に収束することで表す）。 -/
theorem part1 :
    (∀ θ, HasDerivAt xC (-θ * cos θ) θ ∧ HasDerivAt yC (θ * sin θ) θ) ∧
      StrictAntiOn xC (Icc 0 (π / 2)) ∧ StrictMonoOn xC (Icc (π / 2) π) ∧
      IsLocalMin xC (π / 2) ∧ xC (π / 2) = -(π / 2) ∧ (∀ θ ∈ Ioo 0 π, ¬IsLocalMax xC θ) ∧
      StrictMonoOn yC (Icc 0 π) ∧ (∀ θ ∈ Ioo 0 π, ¬IsLocalMin yC θ ∧ ¬IsLocalMax yC θ) ∧
      P 0 = !₂[-1, 0] ∧ P π = !₂[1, π] ∧
      {Q | ∃ θ ∈ Icc 0 π, IsVertical (tangent θ) ∧ Q = P θ} = {!₂[-(π / 2), 1]} ∧
      Tendsto (fun θ ↦ deriv yC θ / deriv xC θ) (𝓝[>] 0) (𝓝 0) ∧
      tangent π = {X | X 1 = π} := by
  have hπ := pi_pos
  refine ⟨fun θ ↦ ⟨hasDerivAt_xC θ, hasDerivAt_yC θ⟩, xC_strictAntiOn, xC_strictMonoOn, ?_,
    xC_pi_div_two, ?_, yC_strictMonoOn, ?_, P_zero, P_pi, ?_, ?_, ?_⟩
  · -- θ = π/2 の前後で x は減少から増加に変わる
    filter_upwards [Ioo_mem_nhds (by linarith : (0 : ℝ) < π / 2) (by linarith : π / 2 < π)]
      with y hy
    rcases le_total y (π / 2) with h | h
    · exact xC_strictAntiOn.antitoneOn ⟨hy.1.le, h⟩ ⟨by linarith, le_rfl⟩ h
    · exact xC_strictMonoOn.monotoneOn ⟨le_rfl, by linarith⟩ ⟨h, hy.2.le⟩ h
  · intro θ hθ
    rcases le_or_gt θ (π / 2) with h | h
    · refine not_isLocalMax_of_left ?_
      filter_upwards [Ioo_mem_nhdsLT hθ.1] with y hy
      exact xC_strictAntiOn ⟨hy.1.le, by linarith [hy.2]⟩ ⟨hθ.1.le, h⟩ hy.2
    · refine not_isLocalMax_of_right ?_
      filter_upwards [Ioo_mem_nhdsGT hθ.2] with y hy
      exact xC_strictMonoOn ⟨h.le, hθ.2.le⟩ ⟨by linarith [hy.1], hy.2.le⟩ hy.1
  · intro θ hθ
    refine ⟨not_isLocalMin_of_left ?_, not_isLocalMax_of_right ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hθ.1] with y hy
      exact yC_strictMonoOn ⟨hy.1.le, by linarith [hy.2, hθ.2]⟩ ⟨hθ.1.le, hθ.2.le⟩ hy.2
    · filter_upwards [Ioo_mem_nhdsGT hθ.2] with y hy
      exact yC_strictMonoOn ⟨hθ.1.le, hθ.2.le⟩ ⟨by linarith [hy.1, hθ.1], hy.2.le⟩ hy.1
  · ext Q
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨θ, hθ, hv, rfl⟩
      rw [(isVertical_tangent_iff hθ).1 hv]
      simp [P, xC_pi_div_two, yC_pi_div_two]
    · rintro rfl
      refine ⟨π / 2, ⟨by linarith, by linarith⟩,
        (isVertical_tangent_iff ⟨by linarith, by linarith⟩).2 rfl, ?_⟩
      simp [P, xC_pi_div_two, yC_pi_div_two]
  · have hc : ContinuousAt (fun θ ↦ -(sin θ / cos θ)) 0 :=
      (continuous_sin.continuousAt.div continuous_cos.continuousAt (by simp)).neg
    have h := hc.tendsto
    simp only [sin_zero, cos_zero, div_one, neg_zero] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < π / 2)] with θ hθ
    have hc0 := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    rw [deriv_xC, deriv_yC]
    field_simp [hθ.1.ne', hc0.ne']
  · ext X
    simp only [tangent, mem_ofPred_eq, deriv_xC, deriv_yC, sin_pi, cos_pi]
    have h1 : yC π = π := by simp [yC]
    rw [h1]
    constructor
    · intro h
      have : π * (X 1 - π) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    · intro h; rw [h]; ring

/-- θ₁ の条件：θ = 0 の位置から C 上を動く点 P が θ に対応する点に来たときの軌跡の長さ
（0 ≤ θ' ≤ θ で P が描く曲線の全変動。内接する折れ線の長さの上限）が 2π²/9 である。 -/
def IsTheta1 (θ : ℝ) : Prop :=
  θ ∈ Icc 0 π ∧ eVariationOn P (Icc 0 θ) = ENNReal.ofReal (2 * π ^ 2 / 9)

/-- 0 ≤ θ' ≤ θ で P が描く曲線の長さは ∫_0^θ θ' dθ' = θ²/2。 -/
theorem eVariationOn_P {θ : ℝ} (hθ : 0 ≤ θ) :
    eVariationOn P (Icc 0 θ) = ENNReal.ofReal (θ ^ 2 / 2) := by
  have hx : ∀ t ∈ Icc 0 θ, HasDerivAt xC (-t * cos t) t := fun t _ ↦ hasDerivAt_xC t
  have hy : ∀ t ∈ Icc 0 θ, HasDerivAt yC (t * sin t) t := fun t _ ↦ hasDerivAt_yC t
  have hx' : ContinuousOn (fun t ↦ -t * cos t) (Icc 0 θ) := by fun_prop
  have hy' : ContinuousOn (fun t ↦ t * sin t) (Icc 0 θ) := by fun_prop
  have h := NyushiMath.eVariationOn_eq_integral_sqrt hθ hx hy hx' hy'
  have hint : ∫ t in (0 : ℝ)..θ, √((-t * cos t) ^ 2 + (t * sin t) ^ 2) = θ ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ t) fun t ht ↦ ?_, integral_id]
    · ring
    rw [uIcc_of_le hθ] at ht
    have : (-t * cos t) ^ 2 + (t * sin t) ^ 2 = t ^ 2 := by
      linear_combination t ^ 2 * cos_sq_add_sin_sq t
    simp only [this, sqrt_sq ht.1]
  change (eVariationOn P (Icc 0 θ)).toReal = _ at h
  rw [hint] at h
  -- 曲線の長さは速さの積分以下なので有限
  have hd : ∀ t ∈ Icc 0 θ, HasDerivAt P !₂[-t * cos t, t * sin t] t := by
    intro t _
    have hpi : HasDerivAt (fun t ↦ ![xC t, yC t]) ![-t * cos t, t * sin t] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_xC t
      · simpa using hasDerivAt_yC t
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hpi
  have hc : ContinuousOn (fun t ↦ (!₂[-t * cos t, t * sin t] : Plane)) (Icc 0 θ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.continuous.comp_continuousOn
      (continuousOn_pi.2 fun i ↦ by
        fin_cases i <;>
          simp only [neg_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            continuousOn_fun_neg_iff] <;>
          fun_prop)
  have hne : eVariationOn P (Icc 0 θ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (NyushiMath.eVariationOn_le_integral_norm hθ hd hc)
  rw [← h, ENNReal.ofReal_toReal hne]

/-- (2) θ₁ = 2π/3。 -/
theorem part2 (θ : ℝ) : IsTheta1 θ ↔ θ = 2 * π / 3 := by
  have hπ := pi_pos
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    rw [eVariationOn_P h0, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
    nlinarith [sq_nonneg (θ - 2 * π / 3), sq_nonneg (θ + 2 * π / 3)]
  · rintro rfl
    refine ⟨⟨by positivity, by linarith⟩, ?_⟩
    rw [eVariationOn_P (by positivity)]
    congr 1
    ring

/-- 軌跡の長さが 2π²/9 に達する θ₁ が存在する。 -/
theorem exists_isTheta1 : ∃ θ, IsTheta1 θ :=
  ⟨_, (part2 _).2 rfl⟩

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- y 軸。 -/
def yAxis : Set Plane := {X | X 0 = 0}

/-- H は点 A から y 軸に引いた垂線の足：H は y 軸上にあり，AH は y 軸（方向ベクトル (0, 1)）に
垂直。 -/
def IsFoot (A H : Plane) : Prop := H ∈ yAxis ∧ inner ℝ (H - A) (!₂[0, 1] : Plane) = 0

/-- 任意の点から y 軸に垂線の足がとれる。 -/
theorem exists_isFoot (A : Plane) : ∃ H, IsFoot A H :=
  ⟨!₂[0, A 1], by simp [yAxis], by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct,
      Matrix.vecHead, Matrix.vecTail]⟩

/-- 垂線：P₁ と垂線の足 H を結ぶ線分。 -/
noncomputable def perp (θ₁ : ℝ) (H : Plane) : Set Plane := segment ℝ (P θ₁) H

/-- 境界：垂線，曲線 C，x 軸，y 軸の和集合。 -/
noncomputable def boundary (θ₁ : ℝ) (H : Plane) : Set Plane := perp θ₁ H ∪ curve ∪ xAxis ∪ yAxis

/-- 垂線，曲線 C，x 軸，y 軸で囲まれる図形：境界上にない点のうち，属する境界の補集合の連結成分が
有界であり，その連結成分の境界（`frontier`）が垂線，C，x 軸，y 軸の4つすべてと共有点をもつもの
全体（4つのうちの一部だけで囲まれる部分は除く）。境界は含めない（面積は変わらない）。 -/
def region (θ₁ : ℝ) (H : Plane) : Set Plane :=
  {p | p ∉ boundary θ₁ H ∧ Bornology.IsBounded (connectedComponentIn (boundary θ₁ H)ᶜ p) ∧
    ∀ T ∈ ({perp θ₁ H, curve, xAxis, yAxis} : Set (Set Plane)),
      (frontier (connectedComponentIn (boundary θ₁ H)ᶜ p) ∩ T).Nonempty}

/-- 図形の面積。 -/
noncomputable def area (θ₁ : ℝ) (H : Plane) : ℝ := (volume (region θ₁ H)).toReal

/-- x(0) = -1。 -/
theorem xC_zero : xC 0 = -1 := by simp [xC]
/-- y(0) = 0。 -/
theorem yC_zero : yC 0 = 0 := by simp [yC]
/-- x(π) = 1。 -/
theorem xC_pi : xC π = 1 := by simp [xC]
/-- y(π) = π。 -/
theorem yC_pi : yC π = π := by simp [yC]

/-- 0 ≤ θ ≤ π/2 では x ≤ -1。 -/
theorem xC_le_neg_one {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) : xC θ ≤ -1 := by
  rw [← xC_zero]
  exact xC_strictAntiOn.antitoneOn ⟨le_rfl, by linarith [pi_pos]⟩ hθ hθ.1

/-- 0 ≤ θ ≤ π では 0 ≤ y ≤ π。 -/
theorem yC_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc 0 π) : yC θ ∈ Icc 0 π := by
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨pi_pos.le, le_rfl⟩
  exact ⟨yC_zero ▸ yC_strictMonoOn.monotoneOn h0 hθ hθ.1,
    yC_pi ▸ yC_strictMonoOn.monotoneOn hθ hπ hθ.2⟩

/-- 0 ≤ a ≤ π の各 a に対し，C 上の点で y 座標が a のものがある。 -/
theorem exists_yC_eq {a : ℝ} (ha : a ∈ Icc 0 π) : ∃ θ ∈ Icc 0 π, yC θ = a := by
  have := intermediate_value_Icc pi_pos.le continuous_yC.continuousOn
  rw [yC_zero, yC_pi] at this
  exact this ha

/-- C は x = X(y) の形のグラフ（X は連続）：y は θ について単調増加なので，θ を y の関数とみて
x を y の連続関数として表せる。 -/
theorem exists_graph : ∃ X : ℝ → ℝ, Continuous X ∧ ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ := by
  have hπ := pi_pos
  -- y を [0, π] の外へ傾き 1 の直線でのばした連続な狭義単調増加関数 g
  set c : ℝ → ℝ := fun θ ↦ max 0 (min θ π) with hc_def
  have hc : ∀ θ, c θ ∈ Icc 0 π := fun θ ↦ ⟨le_max_left _ _, max_le hπ.le (min_le_right _ _)⟩
  have hc_id : ∀ θ ∈ Icc 0 π, c θ = θ := fun θ hθ ↦ by
    simp only [hc_def, min_eq_left hθ.2, max_eq_right hθ.1]
  have hc_le : ∀ θ θ', θ ≤ θ' → c θ ≤ c θ' ∧ c θ' - c θ ≤ θ' - θ := by
    intro θ θ' h
    simp only [hc_def, max_def, min_def]
    constructor <;> split_ifs <;> linarith
  set g : ℝ → ℝ := fun θ ↦ yC (c θ) + (θ - c θ) with hg_def
  have hg_cont : Continuous g := by
    simp only [hg_def, hc_def]
    exact (continuous_yC.comp (by fun_prop)).add (by fun_prop)
  have hg_mono : StrictMono g := by
    intro θ θ' h
    obtain ⟨h₁, h₂⟩ := hc_le θ θ' h.le
    rcases h₁.lt_or_eq with h' | h'
    · have := yC_strictMonoOn (hc θ) (hc θ') h'
      simp only [hg_def]
      linarith
    · simp only [hg_def, h']
      linarith
  have hbound : ∀ θ, θ - π ≤ g θ ∧ g θ ≤ θ + π := fun θ ↦ by
    obtain ⟨h₁, h₂⟩ := yC_mem_Icc (hc θ)
    obtain ⟨h₃, h₄⟩ := hc θ
    simp only [hg_def]
    constructor <;> linarith
  have hsurj : Function.Surjective g := hg_cont.surjective
    (tendsto_atTop_mono (fun θ ↦ (hbound θ).1) (tendsto_atTop_add_const_right _ _ tendsto_id))
    (tendsto_atBot_mono (fun θ ↦ (hbound θ).2) (tendsto_atBot_add_const_right _ _ tendsto_id))
  set G := StrictMono.orderIsoOfSurjective g hg_mono hsurj
  refine ⟨fun a ↦ xC (G.symm a), continuous_xC.comp G.symm.continuous, fun θ hθ ↦ ?_⟩
  have : G θ = yC θ := by
    rw [StrictMono.coe_orderIsoOfSurjective]
    simp only [hg_def, hc_id θ hθ, sub_self, add_zero]
  simp only [← this, OrderIso.symm_apply_apply]

/-- π/2 ≤ θ₁ ≤ π で x(θ₁) < 0 なら，θ₁ < θ < π に x(θ) = 0 となる θ（C と y 軸の交点）がある。 -/
theorem exists_xC_eq_zero {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) (hx₁ : xC θ₁ < 0) :
    ∃ θ ∈ Ioo θ₁ π, xC θ = 0 := by
  have := intermediate_value_Icc hθ₁.2 continuous_xC.continuousOn
  rw [xC_pi] at this
  obtain ⟨θ, hθ, h⟩ := this ⟨hx₁.le, zero_le_one⟩
  refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, h⟩
  · rintro rfl; linarith
  · rintro rfl; rw [xC_pi] at h; norm_num at h

/-- H が点 A から y 軸に引いた垂線の足なら，H = (0, A の y 座標)。 -/
theorem foot_eq {A H : Plane} (h : IsFoot A H) : H = !₂[0, A 1] := by
  obtain ⟨h₀, h₁⟩ := h
  simp only [yAxis, mem_ofPred_eq] at h₀
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct] at h₁
  ext i
  fin_cases i
  · simpa using h₀
  · simp; linarith

/-- x(θ₁) < 0 のとき，垂線（P₁ と H = (0, y(θ₁)) を結ぶ線分）上の点は y = y(θ₁)，
x(θ₁) ≤ x ≤ 0 の点。 -/
theorem mem_perp_iff {θ₁ : ℝ} (hx₁ : xC θ₁ < 0) (Z : Plane) :
    Z ∈ perp θ₁ !₂[0, yC θ₁] ↔ Z 1 = yC θ₁ ∧ Z 0 ∈ Icc (xC θ₁) 0 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Fin.isValue, P, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Matrix.cons_val_zero, mul_zero, add_zero, mem_Icc]
    refine ⟨by rw [← add_mul, hab, one_mul], ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h₁, h₀, h₀'⟩
    refine ⟨Z 0 / xC θ₁, 1 - Z 0 / xC θ₁, div_nonneg_of_nonpos h₀' hx₁.le, ?_, by ring, ?_⟩
    · rw [sub_nonneg, div_le_one_of_neg hx₁]; exact h₀
    · ext i
      fin_cases i
      · simp only [Fin.isValue, P, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_zero, smul_eq_mul, mul_zero, add_zero]
        exact div_mul_cancel₀ _ hx₁.ne
      · simp [P, h₁]; ring

/-- 境界（垂線，C，x 軸，y 軸）を，点 (x, y) を (y, x) と並べ替えて `ℝ × ℝ` で表したもの。 -/
theorem mem_boundary_iff {θ₁ : ℝ} (hx₁ : xC θ₁ < 0) (q : ℝ × ℝ) :
    (!₂[q.2, q.1] : Plane) ∈ boundary θ₁ !₂[0, yC θ₁] ↔
      (q.1 = yC θ₁ ∧ q.2 ∈ Icc (xC θ₁) 0) ∨ (∃ θ ∈ Icc 0 π, xC θ = q.2 ∧ yC θ = q.1) ∨
        q.1 = 0 ∨ q.2 = 0 := by
  simp only [boundary, mem_union, mem_perp_iff hx₁, curve, mem_image, xAxis, yAxis,
    mem_ofPred_eq, P]
  simp [or_assoc]

/-- π/2 ≤ θ₁ ≤ π のとき，0 < y(θ₁) ≤ π。 -/
theorem yC_pos {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) : 0 < yC θ₁ ∧ yC θ₁ ≤ π := by
  have hπ := pi_pos
  refine ⟨yC_zero ▸ yC_strictMonoOn ⟨le_rfl, hπ.le⟩ ⟨by linarith [hθ₁.1], hθ₁.2⟩
    (by linarith [hθ₁.1]), (yC_mem_Icc ⟨by linarith [hθ₁.1], hθ₁.2⟩).2⟩

/-- 0 < y < y(θ₁) では，C は y 軸より左（X(y) < 0）。 -/
theorem X_neg {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) (hx₁ : xC θ₁ < 0) {X : ℝ → ℝ}
    (hXC : ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ) : ∀ a ∈ Ioo 0 (yC θ₁), X a < 0 := by
  have hπ := pi_pos
  intro a ha
  have hθ₁' : θ₁ ∈ Icc 0 π := ⟨by linarith [hθ₁.1], hθ₁.2⟩
  obtain ⟨θ, hθ, rfl⟩ := exists_yC_eq ⟨ha.1.le, ha.2.le.trans (yC_pos hθ₁).2⟩
  rw [hXC θ hθ]
  have hlt : θ < θ₁ := (yC_strictMonoOn.lt_iff_lt hθ hθ₁').1 ha.2
  rcases le_or_gt θ (π / 2) with h | h
  · linarith [xC_le_neg_one ⟨hθ.1, h⟩]
  · linarith [xC_strictMonoOn ⟨h.le, hθ.2⟩ hθ₁ hlt]

/-- y(θ₁) < y < y(θₛ)（x(θₛ) = 0）では，C は y 軸より左（X(y) < 0）。 -/
theorem X_neg' {θ₁ θs : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) (hθs : θs ∈ Ioo θ₁ π) (hxs : xC θs = 0)
    {X : ℝ → ℝ} (hXC : ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ) :
    ∀ a ∈ Ioo (yC θ₁) (yC θs), X a < 0 := by
  have hπ := pi_pos
  intro a ha
  have hθ₁' : θ₁ ∈ Icc 0 π := ⟨by linarith [hθ₁.1], hθ₁.2⟩
  have hθs' : θs ∈ Icc 0 π := ⟨by linarith [hθ₁.1, hθs.1], hθs.2.le⟩
  obtain ⟨θ, hθ, rfl⟩ := exists_yC_eq ⟨(yC_pos hθ₁).1.le.trans ha.1.le,
    ha.2.le.trans (yC_mem_Icc hθs').2⟩
  rw [hXC θ hθ]
  have h₁ : θ₁ < θ := (yC_strictMonoOn.lt_iff_lt hθ₁' hθ).1 ha.1
  have h₂ : θ < θs := (yC_strictMonoOn.lt_iff_lt hθ hθs').1 ha.2
  rw [← hxs]
  exact xC_strictMonoOn ⟨by linarith [hθ₁.1], hθ.2⟩ ⟨by linarith [hθ₁.1], hθs.2.le⟩ h₂

/-- C と y 軸に挟まれた部分 X(y) < x < 0（a < y < b）は開集合。 -/
theorem isOpen_regionBetween {X : ℝ → ℝ} (hX : Continuous X) (a b : ℝ) :
    IsOpen (regionBetween X (fun _ ↦ 0) (Ioo a b)) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (hX.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

/-- C と y 軸に挟まれた部分 X(y) < x < 0（a < y < b，0 ≤ a，y(θ₁) ∉ (a, b)）は境界と交わらない。
（点 (x, y) を (y, x) と並べ替えて `ℝ × ℝ` で表す。） -/
theorem regionBetween_subset_compl {θ₁ : ℝ} {X : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ q, q ∈ S ↔ (q.1 = yC θ₁ ∧ q.2 ∈ Icc (xC θ₁) 0) ∨
      (∃ θ ∈ Icc 0 π, xC θ = q.2 ∧ yC θ = q.1) ∨ q.1 = 0 ∨ q.2 = 0)
    (hXC : ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ) {a b : ℝ} (ha : 0 ≤ a) (hy₁ : yC θ₁ ∉ Ioo a b) :
    regionBetween X (fun _ ↦ 0) (Ioo a b) ⊆ Sᶜ := by
  rintro q ⟨h₁, h₂, h₃⟩ hq
  rcases (hS q).1 hq with ⟨e, -⟩ | ⟨θ, hθ, hx, hy⟩ | e | e
  · exact hy₁ (e ▸ h₁)
  · rw [← hy, hXC θ hθ, hx] at h₂
    exact lt_irrefl _ h₂
  · linarith [h₁.1]
  · exact absurd e h₃.ne

/-- 境界上にない点 q を含む連結成分：q が C と y 軸に挟まれた部分 X(y) < x < 0（a < y < b）に
あり，その上下の辺（y = a，y = b）が境界上にあれば，連結成分はその部分。 -/
theorem connectedComponentIn_eq_of_mem {θ₁ : ℝ} {X : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ q, q ∈ S ↔ (q.1 = yC θ₁ ∧ q.2 ∈ Icc (xC θ₁) 0) ∨
      (∃ θ ∈ Icc 0 π, xC θ = q.2 ∧ yC θ = q.1) ∨ q.1 = 0 ∨ q.2 = 0)
    (hX : Continuous X) (hXC : ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ π) (hy₁ : yC θ₁ ∉ Ioo a b) (hneg : ∀ y ∈ Ioo a b, X y < 0)
    (hend : ∀ q : ℝ × ℝ, (q.1 = a ∨ q.1 = b) → q.2 ∈ Icc (X q.1) 0 → q ∈ S)
    {q : ℝ × ℝ} (hq : q ∈ regionBetween X (fun _ ↦ 0) (Ioo a b)) :
    connectedComponentIn Sᶜ q = regionBetween X (fun _ ↦ 0) (Ioo a b) := by
  refine NyushiMath.connectedComponentIn_eq_regionBetween hX continuous_const hneg
    (regionBetween_subset_compl hS hXC ha hy₁) (fun p h₁ h₂ hpS ↦ ?_) hq
  have h1a : p.1 ≠ a := fun e ↦ hpS (hend p (Or.inl e) h₂)
  have h1b : p.1 ≠ b := fun e ↦ hpS (hend p (Or.inr e) h₂)
  refine ⟨⟨lt_of_le_of_ne h₁.1 (Ne.symm h1a), lt_of_le_of_ne h₁.2 h1b⟩,
    lt_of_le_of_ne h₂.1 fun e ↦ ?_, lt_of_le_of_ne h₂.2 fun e ↦ hpS ((hS p).2 (by simp [e]))⟩
  obtain ⟨θ, hθ, hy⟩ := exists_yC_eq ⟨ha.trans h₁.1, h₁.2.trans hb⟩
  exact hpS ((hS p).2 (Or.inr (Or.inl ⟨θ, hθ, by rw [← hXC θ hθ, hy, e], hy⟩)))

/-- 境界上になく，C と y 軸に挟まれた2つの部分（0 < y < y(θ₁) と y(θ₁) < y < y(θₛ)）のどちらにも
ない点 q を含む連結成分は有界でない：q から境界と交わらない半直線が引ける。 -/
theorem not_isBounded_of_notMem {θ₁ θs : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) (hθs : θs ∈ Ioo θ₁ π)
    (hxs : xC θs = 0) {X : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : ∀ q, q ∈ S ↔ (q.1 = yC θ₁ ∧ q.2 ∈ Icc (xC θ₁) 0) ∨
      (∃ θ ∈ Icc 0 π, xC θ = q.2 ∧ yC θ = q.1) ∨ q.1 = 0 ∨ q.2 = 0)
    (hXC : ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ) {q : ℝ × ℝ} (hqS : q ∉ S)
    (hRa : q ∉ regionBetween X (fun _ ↦ 0) (Ioo 0 (yC θ₁)))
    (hRb : q ∉ regionBetween X (fun _ ↦ 0) (Ioo (yC θ₁) (yC θs))) :
    ¬Bornology.IsBounded (connectedComponentIn Sᶜ q) := by
  have hπ := pi_pos
  obtain ⟨a, b⟩ := q
  have hθ₁' : θ₁ ∈ Icc 0 π := ⟨by linarith [hθ₁.1], hθ₁.2⟩
  have hθs' : θs ∈ Icc 0 π := ⟨by linarith [hθ₁.1, hθs.1], hθs.2.le⟩
  obtain ⟨hy₁, hy₁π⟩ := yC_pos hθ₁
  have ha0 : a ≠ 0 := fun h ↦ hqS ((hS _).2 (Or.inr (Or.inr (Or.inl h))))
  have hb0 : b ≠ 0 := fun h ↦ hqS ((hS _).2 (Or.inr (Or.inr (Or.inr h))))
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · -- y < 0：x 軸から遠ざかる向き（y の負の向き）の半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
      fun t ht h ↦ ?_
    rcases (hS _).1 h with ⟨e, -⟩ | ⟨θ, hθ, -, e⟩ | e | e <;> dsimp only at e
    · linarith
    · linarith [(yC_mem_Icc hθ).1]
    · linarith
    · exact hb0 (by linarith)
  rcases le_or_gt a π with haπ | haπ
  swap
  · -- y > π：y の正の向きの半直線（C は y ≤ π の範囲にある）
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
      fun t ht h ↦ ?_
    rcases (hS _).1 h with ⟨e, -⟩ | ⟨θ, hθ, -, e⟩ | e | e <;> dsimp only at e
    · linarith
    · linarith [(yC_mem_Icc hθ).2]
    · linarith
    · exact hb0 (by linarith)
  -- 0 < y ≤ π：C 上の点で y 座標が y のもの (x(θₐ), y)
  obtain ⟨θa, hθa, hya⟩ := exists_yC_eq ⟨ha.le, haπ⟩
  have hxa : X a = xC θa := hya ▸ hXC θa hθa
  have hinj : ∀ θ ∈ Icc 0 π, yC θ = a → θ = θa := fun θ hθ e ↦
    yC_strictMonoOn.injOn hθ hθa (e.trans hya.symm)
  have hcurve : b ≠ xC θa := fun e ↦ hqS ((hS _).2 (Or.inr (Or.inl ⟨θa, hθa, e.symm, hya⟩)))
  rcases lt_or_gt_of_ne hb0 with hb | hb
  · rcases lt_or_gt_of_ne hcurve with hbx | hbx
    · -- C より左：x の負の向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        fun t ht h ↦ ?_
      rcases (hS _).1 h with ⟨e, he⟩ | ⟨θ, hθ, ex, e⟩ | e | e <;> dsimp only at e
      · have := hinj θ₁ hθ₁' (by linarith)
        subst this
        dsimp only at he
        linarith [he.1]
      · have := hinj θ hθ (by linarith)
        subst this
        dsimp only at ex
        linarith
      · linarith
      · linarith
    · -- C と y 軸の間
      rcases lt_trichotomy a (yC θ₁) with h₁ | h₁ | h₁
      · exact absurd ⟨⟨ha, h₁⟩, hxa ▸ hbx, hb⟩ hRa
      · have := hinj θ₁ hθ₁' h₁.symm
        subst this
        exact absurd ((hS _).2 (Or.inl ⟨h₁, hbx.le, hb.le⟩)) hqS
      · have hlt₁ : θ₁ < θa := (yC_strictMonoOn.lt_iff_lt hθ₁' hθa).1 (hya ▸ h₁)
        have hlt₂ : θa < θs := by
          by_contra hle
          push Not at hle
          have := xC_strictMonoOn.monotoneOn ⟨by linarith [hθ₁.1, hθs.1], hθs.2.le⟩
            ⟨by linarith [hθ₁.1], hθa.2⟩ hle
          linarith
        exact absurd ⟨⟨h₁, hya ▸ yC_strictMonoOn hθa hθs' hlt₂⟩, hxa ▸ hbx, hb⟩ hRb
  · rcases lt_or_gt_of_ne hcurve with hbx | hbx
    · -- C より左（C は y 軸より右）：y の正の向きの半直線
      have hθa2 : π / 2 < θa := by
        by_contra hle
        push Not at hle
        linarith [xC_le_neg_one ⟨hθa.1, hle⟩]
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
        fun t ht h ↦ ?_
      rcases (hS _).1 h with ⟨e, he⟩ | ⟨θ, hθ, ex, e⟩ | e | e <;> dsimp only at e
      · dsimp only at he
        linarith [he.2]
      · dsimp only at ex
        have hle : θa ≤ θ := (yC_strictMonoOn.le_iff_le hθa hθ).1 (by linarith)
        have := xC_strictMonoOn.monotoneOn ⟨hθa2.le, hθa.2⟩ ⟨by linarith, hθ.2⟩ hle
        linarith
      · linarith
      · linarith
    · -- C より右：x の正の向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        fun t ht h ↦ ?_
      rcases (hS _).1 h with ⟨e, he⟩ | ⟨θ, hθ, ex, e⟩ | e | e <;> dsimp only at e
      · dsimp only at he
        linarith [he.2]
      · have := hinj θ hθ (by linarith)
        subst this
        dsimp only at ex
        linarith
      · linarith
      · linarith

/-- 開集合 R の外の点 z に R 内の点 f(t) が近づく（t → +0）なら，z は R の境界上にある。 -/
theorem mem_frontier_of_tendsto {R : Set (ℝ × ℝ)} (hR : IsOpen R) {z : ℝ × ℝ} (hz : z ∉ R)
    {f : ℝ → ℝ × ℝ} (hf : Continuous f) (hf0 : f 0 = z) (hfR : ∀ᶠ t in 𝓝[>] 0, f t ∈ R) :
    z ∈ frontier R := by
  rw [frontier, hR.interior_eq]
  refine ⟨mem_closure_of_tendsto ?_ hfR, hz⟩
  rw [← hf0]
  exact hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- 図形（0 < y < y(θ₁)，X(y) < x < 0）の境界は，垂線，C，x 軸，y 軸のどれとも共有点をもつ。
（点 (x, y) を (y, x) と並べ替えて `ℝ × ℝ` で表す。） -/
theorem frontier_inter_nonempty {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) (hx₁ : xC θ₁ < 0)
    {X : ℝ → ℝ} (hX : Continuous X) (hXC : ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ) :
    (∃ z ∈ frontier (regionBetween X (fun _ ↦ 0) (Ioo 0 (yC θ₁))),
        z.1 = yC θ₁ ∧ z.2 ∈ Icc (xC θ₁) 0) ∧
      (∃ z ∈ frontier (regionBetween X (fun _ ↦ 0) (Ioo 0 (yC θ₁))),
        ∃ θ ∈ Icc 0 π, xC θ = z.2 ∧ yC θ = z.1) ∧
      (∃ z ∈ frontier (regionBetween X (fun _ ↦ 0) (Ioo 0 (yC θ₁))), z.1 = 0) ∧
      (∃ z ∈ frontier (regionBetween X (fun _ ↦ 0) (Ioo 0 (yC θ₁))), z.2 = 0) := by
  have hπ := pi_pos
  have hθ₁' : θ₁ ∈ Icc 0 π := ⟨by linarith [hθ₁.1], hθ₁.2⟩
  obtain ⟨hy₁, hy₁π⟩ := yC_pos hθ₁
  have hR := isOpen_regionBetween hX 0 (yC θ₁)
  have hneg := X_neg hθ₁ hx₁ hXC
  set m := yC θ₁ / 2 with hm_def
  have hm : m ∈ Ioo 0 (yC θ₁) := ⟨by positivity, by rw [hm_def]; linarith⟩
  have hXm := hneg m hm
  refine ⟨⟨(yC θ₁, xC θ₁ / 2), ?_, rfl, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · -- 垂線上の点 (x(θ₁)/2, y(θ₁)) には (x(θ₁)/2, y(θ₁) - t) が近づく
    refine mem_frontier_of_tendsto hR (fun h ↦ lt_irrefl _ h.1.2)
      (f := fun t ↦ (yC θ₁ - t, xC θ₁ / 2)) (by fun_prop) (by simp) ?_
    have hXt : Tendsto (fun t ↦ X (yC θ₁ - t)) (𝓝 0) (𝓝 (xC θ₁)) := by
      have hc : Continuous fun t ↦ X (yC θ₁ - t) := hX.comp (by fun_prop)
      simpa [hXC θ₁ hθ₁'] using hc.tendsto 0
    filter_upwards [(hXt.eventually (gt_mem_nhds (by linarith : xC θ₁ < xC θ₁ / 2))).filter_mono
      nhdsWithin_le_nhds, Ioo_mem_nhdsGT hy₁] with t h₁ h₂
    exact ⟨⟨by linarith [h₂.2], by linarith [h₂.1]⟩, h₁, by linarith⟩
  · -- C 上の点 (X(m), m) には (X(m) + t, m) が近づく
    obtain ⟨θ, hθ, hyθ⟩ := exists_yC_eq ⟨hm.1.le, hm.2.le.trans hy₁π⟩
    refine ⟨(m, X m), mem_frontier_of_tendsto hR (fun h ↦ lt_irrefl _ h.2.1)
      (f := fun t ↦ (m, X m + t)) (by fun_prop) (by simp) ?_, θ, hθ,
      by rw [← hXC θ hθ, hyθ], hyθ⟩
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < -X m)] with t ht
    exact ⟨hm, by linarith [ht.1], by linarith [ht.2]⟩
  · -- x 軸上の点 (-1/2, 0) には (-1/2, t) が近づく
    refine ⟨(0, -1 / 2), mem_frontier_of_tendsto hR (fun h ↦ lt_irrefl _ h.1.1)
      (f := fun t ↦ (t, -1 / 2)) (by fun_prop) (by simp) ?_, rfl⟩
    have hX0 : X 0 = -1 := by
      have := hXC 0 ⟨le_rfl, hπ.le⟩
      rwa [yC_zero, xC_zero] at this
    have hXt : Tendsto X (𝓝 0) (𝓝 (-1)) := hX0 ▸ hX.tendsto 0
    filter_upwards [(hXt.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 2))).filter_mono
      nhdsWithin_le_nhds, Ioo_mem_nhdsGT hy₁] with t h₁ h₂
    exact ⟨h₂, h₁, by norm_num⟩
  · -- y 軸上の点 (0, m) には (-t, m) が近づく
    refine ⟨(m, 0), mem_frontier_of_tendsto hR (fun h ↦ lt_irrefl _ h.2.2)
      (f := fun t ↦ (m, -t)) (by fun_prop) (by simp) ?_, rfl⟩
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < -X m)] with t ht
    exact ⟨hm, by linarith [ht.2], by linarith [ht.1]⟩

/-- 囲まれる図形の特定：点 (x, y) を (y, x) と並べ替えて `ℝ × ℝ` で表すと，垂線，C，x 軸，y 軸で
囲まれる図形は 0 < y < y(θ₁)，X(y) < x < 0 の部分（C と y 軸に挟まれた部分のうち垂線より下）。 -/
theorem preimage_region {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) (hx₁ : xC θ₁ < 0) {X : ℝ → ℝ}
    (hX : Continuous X) (hXC : ∀ θ ∈ Icc 0 π, X (yC θ) = xC θ) :
    (fun q : ℝ × ℝ ↦ (!₂[q.2, q.1] : Plane)) ⁻¹' region θ₁ !₂[0, yC θ₁] =
      regionBetween X (fun _ ↦ 0) (Ioo 0 (yC θ₁)) := by
  have hπ := pi_pos
  have hθ₁' : θ₁ ∈ Icc 0 π := ⟨by linarith [hθ₁.1], hθ₁.2⟩
  obtain ⟨hy₁, hy₁π⟩ := yC_pos hθ₁
  obtain ⟨e, he⟩ : ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∀ q : ℝ × ℝ, e q = !₂[q.2, q.1] :=
    ⟨(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm),
      fun q ↦ by ext i; fin_cases i <;> simp⟩
  have hfun : (fun q : ℝ × ℝ ↦ (!₂[q.2, q.1] : Plane)) = ⇑e := funext fun q ↦ (he q).symm
  set B := boundary θ₁ !₂[0, yC θ₁] with hB
  set S := e ⁻¹' B with hS_def
  have hS : ∀ q, q ∈ S ↔ (q.1 = yC θ₁ ∧ q.2 ∈ Icc (xC θ₁) 0) ∨
      (∃ θ ∈ Icc 0 π, xC θ = q.2 ∧ yC θ = q.1) ∨ q.1 = 0 ∨ q.2 = 0 := fun q ↦ by
    rw [hS_def, mem_preimage, he]
    exact mem_boundary_iff hx₁ q
  -- 連結成分は e で移る
  have hcc : ∀ q, q ∉ S → connectedComponentIn Bᶜ (e q) = e '' connectedComponentIn Sᶜ q := by
    intro q hq
    have := e.toHomeomorph.image_connectedComponentIn (s := Sᶜ) hq
    simp only [ContinuousLinearEquiv.coe_toHomeomorph] at this
    rw [this, hS_def, ← preimage_compl, image_preimage_eq _ e.surjective]
  -- 上下の辺は境界上にある
  have hend₁ : ∀ q : ℝ × ℝ, q.1 = yC θ₁ → q.2 ∈ Icc (X q.1) 0 → q ∈ S := by
    intro q h h₂
    rw [h, hXC θ₁ hθ₁'] at h₂
    exact (hS q).2 (Or.inl ⟨h, h₂⟩)
  have hendA : ∀ q : ℝ × ℝ, (q.1 = 0 ∨ q.1 = yC θ₁) → q.2 ∈ Icc (X q.1) 0 → q ∈ S := by
    rintro q (h | h) h₂
    · exact (hS q).2 (Or.inr (Or.inr (Or.inl h)))
    · exact hend₁ q h h₂
  obtain ⟨θs, hθs, hxs⟩ := exists_xC_eq_zero hθ₁ hx₁
  have hθs' : θs ∈ Icc 0 π := ⟨by linarith [hθ₁.1, hθs.1], hθs.2.le⟩
  have hendB : ∀ q : ℝ × ℝ, (q.1 = yC θ₁ ∨ q.1 = yC θs) → q.2 ∈ Icc (X q.1) 0 → q ∈ S := by
    rintro q (h | h) h₂
    · exact hend₁ q h h₂
    · rw [h, hXC θs hθs', hxs] at h₂
      exact (hS q).2 (Or.inr (Or.inr (Or.inr (le_antisymm h₂.2 h₂.1))))
  have hnotA : yC θ₁ ∉ Ioo 0 (yC θ₁) := fun h ↦ lt_irrefl _ h.2
  have hfront : ∀ s : Set (ℝ × ℝ), frontier (⇑e '' s) = ⇑e '' frontier s := fun s ↦
    (e.toHomeomorph.image_frontier s).symm
  rw [hfun]
  ext q
  simp only [mem_preimage]
  constructor
  · rintro ⟨hqB, hbdd, hfr⟩
    have hqS : q ∉ S := hqB
    by_contra hRa
    rw [hcc q hqS] at hbdd hfr
    by_cases hRb : q ∈ regionBetween X (fun _ ↦ 0) (Ioo (yC θ₁) (yC θs))
    · -- 垂線より上の部分は x 軸と接しない
      have hccb := connectedComponentIn_eq_of_mem hS hX hXC hy₁.le (yC_mem_Icc hθs').2
        (fun h ↦ lt_irrefl _ h.1) (X_neg' hθ₁ hθs hxs hXC) hendB hRb
      obtain ⟨w, hw, hwx⟩ := hfr xAxis (by simp)
      rw [hccb, hfront] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have hcl : closure (regionBetween X (fun _ ↦ 0) (Ioo (yC θ₁) (yC θs))) ⊆
          {z | yC θ₁ ≤ z.1} :=
        closure_minimal (fun z hz ↦ hz.1.1.le) (isClosed_le continuous_const continuous_fst)
      have h₁ := hcl (frontier_subset_closure hz)
      simp only [xAxis, mem_ofPred_eq, he] at hwx h₁
      simp at hwx
      linarith
    · refine not_isBounded_of_notMem hθ₁ hθs hxs hS hXC hqS hRa hRb ?_
      have := e.antilipschitzWith.isBounded_preimage hbdd
      rwa [preimage_image_eq _ e.injective] at this
  · intro hq
    have hqS : q ∉ S := regionBetween_subset_compl hS hXC le_rfl hnotA hq
    have hcca := connectedComponentIn_eq_of_mem hS hX hXC le_rfl hy₁π hnotA
      (X_neg hθ₁ hx₁ hXC) hendA hq
    refine ⟨hqS, ?_, ?_⟩
    · rw [hcc q hqS, hcca]
      exact e.lipschitzWith.isBounded_image
        (NyushiMath.isBounded_regionBetween hX continuous_const _ _)
    · intro T hT
      rw [hcc q hqS, hcca, hfront]
      obtain ⟨⟨z₁, hz₁, h₁⟩, ⟨z₂, hz₂, θ, hθ, h₂, h₂'⟩, ⟨z₃, hz₃, h₃⟩, ⟨z₄, hz₄, h₄⟩⟩ :=
        frontier_inter_nonempty hθ₁ hx₁ hX hXC
      simp only [mem_insert_iff, mem_singleton_iff] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · refine ⟨e z₁, mem_image_of_mem _ hz₁, ?_⟩
        rw [he, mem_perp_iff hx₁]
        simpa using h₁
      · refine ⟨e z₂, mem_image_of_mem _ hz₂, θ, hθ, ?_⟩
        rw [he]
        simp [P, h₂, h₂']
      · refine ⟨e z₃, mem_image_of_mem _ hz₃, ?_⟩
        simp [xAxis, he, h₃]
      · refine ⟨e z₄, mem_image_of_mem _ hz₄, ?_⟩
        simp [yAxis, he, h₄]

/-- 面積を y で積分して置換積分する：図形の面積は ∫_0^{y(θ₁)} (-x) dy
= ∫_0^{θ₁} (cos θ + θ sin θ) θ sin θ dθ。 -/
theorem area_eq_integral {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc (π / 2) π) (hx₁ : xC θ₁ < 0) :
    area θ₁ !₂[0, yC θ₁] = ∫ θ in 0..θ₁, (cos θ + θ * sin θ) * (θ * sin θ) := by
  have hπ := pi_pos
  obtain ⟨hy₁, -⟩ := yC_pos hθ₁
  obtain ⟨X, hX, hXC⟩ := exists_graph
  have hpre := preimage_region hθ₁ hx₁ hX hXC
  have hswap : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region θ₁ !₂[0, yC θ₁] =
      Prod.swap ⁻¹' ((fun q : ℝ × ℝ ↦ (!₂[q.2, q.1] : Plane)) ⁻¹' region θ₁ !₂[0, yC θ₁]) :=
    rfl
  unfold area
  rw [← NyushiMath.volume_preimage_toLp_fin_two, hswap, hpre, Measure.volume_eq_prod,
    Measure.measurePreserving_swap.measure_preimage
      (isOpen_regionBetween hX _ _).measurableSet.nullMeasurableSet, ← Measure.volume_eq_prod,
    NyushiMath.area_regionBetween hy₁.le hX.integrableOn_Icc continuous_const.integrableOn_Icc
      fun a ha ↦ (X_neg hθ₁ hx₁ hXC a ha).le]
  -- 置換積分 y = y(θ)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := θ₁) (f := yC)
    (f' := fun θ ↦ θ * sin θ) (g := fun a ↦ 0 - X a) (fun θ _ ↦ hasDerivAt_yC θ)
    (by fun_prop) (by fun_prop)
  rw [yC_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (by linarith [hθ₁.1])] at hθ
  simp only [Function.comp_apply, hXC θ ⟨hθ.1, hθ.2.trans hθ₁.2⟩, xC]
  ring

/-- cos(2π/3) = -1/2。 -/
theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

/-- sin(2π/3) = √3/2。 -/
theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- ∫_0^{2π/3} (cos θ + θ sin θ) θ sin θ dθ = 4π³/81 + √3π²/18 + π/6 - √3/8。 -/
theorem integral_eq :
    ∫ θ in 0..(2 * π / 3), (cos θ + θ * sin θ) * (θ * sin θ) =
      4 * π ^ 3 / 81 + √3 * π ^ 2 / 18 + π / 6 - √3 / 8 := by
  -- 原始関数 F(θ) = θ³/6 - (θ/2)(2cos²θ - 1) + (sin θ cos θ)/2 - (θ²/2) sin θ cos θ
  have hF : ∀ θ, HasDerivAt
      (fun θ ↦ θ ^ 3 / 6 - θ / 2 * (2 * cos θ ^ 2 - 1) + sin θ * cos θ / 2 -
        θ ^ 2 / 2 * (sin θ * cos θ))
      ((cos θ + θ * sin θ) * (θ * sin θ)) θ := by
    intro θ
    have h1 := (hasDerivAt_pow 3 θ).div_const 6
    have h2 := ((hasDerivAt_id θ).div_const 2).mul
      (((hasDerivAt_cos θ).pow 2).const_mul 2 |>.sub_const 1)
    have h3 := ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).div_const 2
    have h4 := ((hasDerivAt_pow 2 θ).div_const 2).mul ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ))
    convert ((h1.sub h2).add h3).sub h4 using 1
    · funext x
      simp
    simp only [id, Pi.mul_apply, Pi.pow_apply]
    norm_num
    linear_combination ((θ ^ 2 + 1) / 2) * sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    ((by fun_prop : Continuous fun θ ↦ (cos θ + θ * sin θ) * (θ * sin θ)).intervalIntegrable _ _)]
  simp only [cos_two_pi_div_three, sin_two_pi_div_three, sin_zero, cos_zero]
  ring

/-- (3) 面積は 4π³/81 + √3π²/18 + π/6 - √3/8。 -/
theorem part3 (θ₁ : ℝ) (H : Plane) (hθ₁ : IsTheta1 θ₁) (hH : IsFoot (P θ₁) H) :
    area θ₁ H = 4 * π ^ 3 / 81 + √3 * π ^ 2 / 18 + π / 6 - √3 / 8 := by
  have hπ := pi_pos
  rw [(part2 θ₁).1 hθ₁] at hH ⊢
  have hH' : H = !₂[0, yC (2 * π / 3)] := by
    rw [foot_eq hH]
    simp [P]
  -- x(2π/3) = 1/2 - √3π/3 < 0
  have hx₁ : xC (2 * π / 3) < 0 := by
    have h3 : 1 < √3 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [xC, cos_two_pi_div_three, sin_two_pi_div_three]
    nlinarith [pi_gt_three]
  rw [hH', area_eq_integral ⟨by linarith, by linarith⟩ hx₁, integral_eq]

end NyushiMath.Kyushu.Y2025.LateScience.Problem04
