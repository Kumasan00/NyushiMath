module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 名古屋大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Science.Problem03

open MeasureTheory Set Real

/-! ### (1) 円板が通過する領域の面積 -/

/-- C：xy 平面内で，点 (1, 0) を中心にもつ半径 r の円周およびその内部。 -/
noncomputable def C (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall !₂[1, 0] r

/-- 原点 (0, 0) を中心に反時計まわりに角度 θ だけ回転させる写像。 -/
noncomputable def rotate (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 * cos θ - p 1 * sin θ, p 0 * sin θ + p 1 * cos θ]

/-- C を原点を中心に反時計まわりに角度 α だけ回転させるとき C が通過する領域：
0 ≤ θ ≤ α の各 θ だけ回転させた C の和集合。 -/
noncomputable def sweptC (r α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ θ ∈ Icc 0 α, rotate θ '' C r

/-- r ≥ 0 のとき，点 p = (x, y) が中心 c = (a, b)，半径 r の円周およびその内部にある条件は
(x - a)² + (y - b)² ≤ r²。 -/
theorem mem_closedBall_iff_two {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- C を角度 θ だけ回転させたものは，点 (cos θ, sin θ) を中心とする半径 r の円周およびその内部。 -/
theorem mem_rotate_image_C {r θ : ℝ} (hr : 0 ≤ r) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rotate θ '' C r ↔ (p 0 - cos θ) ^ 2 + (p 1 - sin θ) ^ 2 ≤ r ^ 2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [C, mem_closedBall_iff_two hr] at hq
    have e : (q 0 * cos θ - q 1 * sin θ - cos θ) ^ 2 + (q 0 * sin θ + q 1 * cos θ - sin θ) ^ 2 =
        (q 0 - 1) ^ 2 + q 1 ^ 2 := by
      linear_combination ((q 0 - 1) ^ 2 + q 1 ^ 2) * sin_sq_add_cos_sq θ
    simp only [rotate, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e]
    simpa using hq
  · intro h
    refine ⟨!₂[p 0 * cos θ + p 1 * sin θ, -p 0 * sin θ + p 1 * cos θ], ?_, ?_⟩
    · have e : (p 0 * cos θ + p 1 * sin θ - 1) ^ 2 + (-p 0 * sin θ + p 1 * cos θ) ^ 2 =
          (p 0 - cos θ) ^ 2 + (p 1 - sin θ) ^ 2 := by
        linear_combination (p 0 ^ 2 + p 1 ^ 2 - 1) * sin_sq_add_cos_sq θ
      rw [C, mem_closedBall_iff_two hr]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      linarith [e, h]
    · ext i
      fin_cases i
      · simp only [rotate]
        simp
        linear_combination p 0 * sin_sq_add_cos_sq θ
      · simp only [rotate]
        simp
        linear_combination p 1 * sin_sq_add_cos_sq θ

/-- C が通過する領域の点は，0 ≤ θ ≤ α のある θ について点 (cos θ, sin θ) からの距離が r 以下の点。 -/
theorem mem_sweptC {r α : ℝ} (hr : 0 ≤ r) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sweptC r α ↔ ∃ θ ∈ Icc 0 α, (p 0 - cos θ) ^ 2 + (p 1 - sin θ) ^ 2 ≤ r ^ 2 := by
  simp only [sweptC, mem_iUnion₂, mem_rotate_image_C hr, exists_prop]

/-- C が通過する領域を座標 (x, y) ∈ ℝ × ℝ で表すと，0 ≤ θ ≤ α のある θ について
(x - cos θ)² + (y - sin θ)² ≤ r² を満たす点全体。 -/
theorem preimage_sweptC {r α : ℝ} (hr : 0 ≤ r) :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ⁻¹' sweptC r α =
      {p : ℝ × ℝ | ∃ θ ∈ Icc 0 α,
        (p.1 - cos θ) ^ 2 + (p.2 - sin θ) ^ 2 ≤ r ^ 2} := by
  ext p
  simp [mem_sweptC hr]

/-- 極形式（偏角を長さ 2π の区間 (a, a + 2π] にとる）：平面の任意の点 p は，t ≥ 0 と
a < φ ≤ a + 2π を用いて p = (t cos φ, t sin φ) と書ける。 -/
theorem exists_polar_Ioc (p : ℝ × ℝ) (a : ℝ) :
    ∃ t ≥ 0, ∃ φ ∈ Ioc a (a + 2 * π), p = (t * cos φ, t * sin φ) := by
  obtain ⟨φ₀, hx, hy⟩ :=
    NyushiMath.exists_polar (Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)).symm
  refine ⟨√(p.1 ^ 2 + p.2 ^ 2), Real.sqrt_nonneg _, toIocMod Real.two_pi_pos a φ₀,
    toIocMod_mem_Ioc _ _ _, ?_⟩
  have h := self_sub_toIocMod Real.two_pi_pos a φ₀
  rw [zsmul_eq_mul] at h
  have e : φ₀ = toIocMod Real.two_pi_pos a φ₀ + (toIocDiv Real.two_pi_pos a φ₀ : ℝ) * (2 * π) := by
    linarith
  rw [e, cos_add_int_mul_two_pi] at hx
  rw [e, sin_add_int_mul_two_pi] at hy
  ext
  · exact hx
  · exact hy

/-- 領域の分解（⊇）（座標で表した通過領域，`preimage_sweptC`）：扇形環（原点からの距離が 1 - r 以上 1 + r 以下で偏角が 0 以上 α 以下），
C の下半分，回転後の C の外側半分（原点から (cos α, sin α) へ向かう直線の左側）は，いずれも
C が通過する領域に含まれる。 -/
theorem union_subset_sweptC_coord {r α : ℝ} (hα₀ : 0 ≤ α) :
    {p : ℝ × ℝ | ∃ ρ ∈ Icc (1 - r) (1 + r), ∃ θ ∈ Icc 0 α, p = (ρ * cos θ, ρ * sin θ)} ∪
      {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0} ∪
      {p | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧ 0 ≤ -p.1 * sin α + p.2 * cos α} ⊆
      {p : ℝ × ℝ | ∃ θ ∈ Icc 0 α, (p.1 - cos θ) ^ 2 + (p.2 - sin θ) ^ 2 ≤ r ^ 2} := by
  rintro p ((⟨ρ, ⟨hρ₁, hρ₂⟩, θ, hθ, rfl⟩ | ⟨h, -⟩) | ⟨h, -⟩)
  · refine ⟨θ, hθ, ?_⟩
    have e : (ρ * cos θ - cos θ) ^ 2 + (ρ * sin θ - sin θ) ^ 2 = (ρ - 1) ^ 2 := by
      linear_combination (ρ - 1) ^ 2 * sin_sq_add_cos_sq θ
    simp only [e]
    nlinarith
  · exact ⟨0, ⟨le_rfl, hα₀⟩, by simpa using h⟩
  · exact ⟨α, ⟨hα₀, le_rfl⟩, h⟩

/-- 領域の分解（⊆）（座標で表した通過領域，`preimage_sweptC`）：C が通過する領域の点
p = (t cos φ, t sin φ)（α/2 - π < φ ≤ α/2 + π）は，
0 ≤ φ ≤ α なら扇形環に，φ < 0 なら C の下半分に，φ > α なら回転後の C の外側半分に入る。 -/
theorem sweptC_coord_subset_union {r α : ℝ} (hr₀ : 0 ≤ r) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    {p : ℝ × ℝ | ∃ θ ∈ Icc 0 α, (p.1 - cos θ) ^ 2 + (p.2 - sin θ) ^ 2 ≤ r ^ 2} ⊆
      {p : ℝ × ℝ | ∃ ρ ∈ Icc (1 - r) (1 + r), ∃ θ ∈ Icc 0 α, p = (ρ * cos θ, ρ * sin θ)} ∪
      {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0} ∪
      {p | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧ 0 ≤ -p.1 * sin α + p.2 * cos α} := by
  intro p hp
  obtain ⟨θ, ⟨hθ₀, hθα⟩, h⟩ := hp
  obtain ⟨t, ht, φ, ⟨hφ₁, hφ₂⟩, rfl⟩ := exists_polar_Ioc p (α / 2 - π)
  -- 点 (cos β, sin β) からの距離の2乗は t² + 1 - 2t cos(φ - β)
  have hd (β : ℝ) : (t * cos φ - cos β) ^ 2 + (t * sin φ - sin β) ^ 2 =
      t ^ 2 + 1 - 2 * t * cos (φ - β) := by
    rw [cos_sub]
    linear_combination t ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq β
  simp only [hd] at h
  rcases lt_or_ge φ 0 with hφ0 | hφ0
  · -- φ < 0：C の下半分
    refine Or.inl (Or.inr ⟨?_, ?_⟩)
    · have e := hd 0
      simp only [cos_zero, sin_zero, sub_zero] at e
      simp only [e]
      have hc : cos (φ - θ) ≤ cos φ := by
        have h0 := cos_sub_cos φ (φ - θ)
        have h1 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have h2 : sin ((φ + (φ - θ)) / 2) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        rw [show (φ - (φ - θ)) / 2 = θ / 2 by ring] at h0
        nlinarith
      nlinarith
    · exact mul_nonpos_of_nonneg_of_nonpos ht
        (sin_nonpos_of_nonpos_of_neg_pi_le hφ0.le (by linarith))
  rcases le_or_gt φ α with hφα | hφα
  · -- 0 ≤ φ ≤ α：扇形環
    refine Or.inl (Or.inl ⟨t, ⟨?_, ?_⟩, φ, ⟨hφ0, hφα⟩, rfl⟩)
    all_goals
      have := cos_le_one (φ - θ)
      nlinarith
  · -- φ > α：回転後の C の外側半分
    refine Or.inr ⟨?_, ?_⟩
    · simp only [hd]
      have hc : cos (φ - θ) ≤ cos (φ - α) := by
        have h0 := cos_sub_cos (φ - α) (φ - θ)
        have h1 : 0 ≤ sin ((φ - α + (φ - θ)) / 2) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have h2 : sin ((φ - α - (φ - θ)) / 2) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        nlinarith
      nlinarith
    · have e : -(t * cos φ) * sin α + t * sin φ * cos α = t * sin (φ - α) := by
        rw [sin_sub]
        ring
      simp only [e]
      exact mul_nonneg ht (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- 領域の分解（座標で表した通過領域，`preimage_sweptC`）：C が通過する領域は，扇形環（原点からの距離が 1 - r 以上 1 + r 以下で偏角が 0 以上
α 以下），C の下半分，回転後の C の外側半分（原点から (cos α, sin α) へ向かう直線の左側）の和集合。 -/
theorem sweptC_coord_eq_union {r α : ℝ} (hr₀ : 0 ≤ r) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    {p : ℝ × ℝ | ∃ θ ∈ Icc 0 α, (p.1 - cos θ) ^ 2 + (p.2 - sin θ) ^ 2 ≤ r ^ 2} =
      {p : ℝ × ℝ | ∃ ρ ∈ Icc (1 - r) (1 + r), ∃ θ ∈ Icc 0 α, p = (ρ * cos θ, ρ * sin θ)} ∪
      {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0} ∪
      {p | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧ 0 ≤ -p.1 * sin α + p.2 * cos α} :=
  (sweptC_coord_subset_union hr₀ hα₀ hα₁).antisymm (union_subset_sweptC_coord hα₀)

/-- 回転で面積は変わらない：原点のまわりに角 -a だけ回転させる写像による逆像の面積は，もとの面積に
等しい。 -/
theorem volume_preimage_rotate (a : ℝ) (s : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ ↦ (p.1 * cos a + p.2 * sin a, -p.1 * sin a + p.2 * cos a)) ⁻¹' s) =
      volume s := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (cos a, -sin a) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (sin a, cos a) with hL
  have hdet : LinearMap.det L = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
    nlinarith [sin_sq_add_cos_sq a]
  have hfun : (L : ℝ × ℝ → ℝ × ℝ) =
      fun p : ℝ × ℝ ↦ (p.1 * cos a + p.2 * sin a, -p.1 * sin a + p.2 * cos a) := by
    funext p
    simp only [hL, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    congr 1
    ring
  rw [← hfun, Measure.addHaar_preimage_linearMap _ (by rw [hdet]; norm_num), hdet]
  simp

/-- 直線 y = 0 の面積は 0。 -/
theorem volume_snd_eq_zero : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
  have e : {p : ℝ × ℝ | p.2 = 0} = univ ×ˢ {0} := by
    ext p
    simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- 原点を通る直線 -x sin a + y cos a = 0 の面積は 0。 -/
theorem volume_line_eq_zero (a : ℝ) :
    volume {p : ℝ × ℝ | -p.1 * sin a + p.2 * cos a = 0} = 0 := by
  have h := volume_preimage_rotate a {p : ℝ × ℝ | p.2 = 0}
  rw [volume_snd_eq_zero] at h
  exact h

/-- C の面積は πr²（座標で表した C：(x - 1)² + y² ≤ r²）。 -/
theorem volume_disk {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2} = ENNReal.ofReal (π * r ^ 2) := by
  have e : {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2} = (fun p : ℝ × ℝ ↦ p + (-1, 0)) ⁻¹'
      {w : ℝ × ℝ | (0 : ℝ) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Prod.fst_add, Prod.snd_add, add_zero,
      ← sub_eq_add_neg]
    exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2], h⟩, fun h ↦ h.2⟩
  rw [e, measure_preimage_add_right, NyushiMath.volume_annulus le_rfl hr]
  congr 1
  ring

/-- C の下半分 (y ≤ 0) と上半分 (y ≥ 0) の面積の和は C の面積 πr²（共通部分は直線 y = 0 上）。 -/
theorem volume_C_lower_add_upper {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0} +
      volume {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} =
      ENNReal.ofReal (π * r ^ 2) := by
  have hm : MeasurableSet {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} := by
    rw [ofPred_and]
    exact MeasurableSet.inter (measurableSet_le (by fun_prop) (by fun_prop))
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hd : AEDisjoint volume {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0}
      {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} :=
    measure_mono_null (fun p hp ↦ (le_antisymm hp.1.2 hp.2.2 : p.2 = 0)) volume_snd_eq_zero
  rw [← measure_union₀ hm.nullMeasurableSet hd, ← volume_disk hr]
  congr 1
  ext p
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total p.2 0 with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

/-- 回転後の C の外側半分の面積は C の上半分の面積に等しい（角 α の回転で移り合う）。 -/
theorem volume_outer_half (r α : ℝ) :
    volume {p : ℝ × ℝ | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧
        0 ≤ -p.1 * sin α + p.2 * cos α} =
      volume {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} := by
  rw [← volume_preimage_rotate α {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2}]
  congr 1
  ext p
  have e : (p.1 * cos α + p.2 * sin α - 1) ^ 2 + (-p.1 * sin α + p.2 * cos α) ^ 2 =
      (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 := by
    linear_combination (p.1 ^ 2 + p.2 ^ 2 - 1) * sin_sq_add_cos_sq α
  simp only [mem_ofPred_eq, mem_preimage, e]

/-- 扇形環（原点からの距離が 1 - r 以上 1 + r 以下で偏角が 0 以上 α 以下）の面積は 2rα。 -/
theorem volume_annularSector_piece {r α : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hα₀ : 0 ≤ α)
    (hα₁ : α < π) :
    volume {p : ℝ × ℝ | ∃ ρ ∈ Icc (1 - r) (1 + r), ∃ θ ∈ Icc 0 α, p = (ρ * cos θ, ρ * sin θ)} =
      ENNReal.ofReal (2 * r * α) := by
  rw [NyushiMath.volume_annularSector (by linarith) (by linarith) hα₀ (by linarith [pi_pos])]
  congr 1
  ring

/-- 扇形環と C の下半分の共通部分は直線 y = 0 上にある。 -/
theorem annularSector_inter_lower_subset {r α : ℝ} (hr₁ : r ≤ 1) (hα₁ : α < π) :
    {p : ℝ × ℝ | ∃ ρ ∈ Icc (1 - r) (1 + r), ∃ θ ∈ Icc 0 α, p = (ρ * cos θ, ρ * sin θ)} ∩
      {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0} ⊆ {p | p.2 = 0} := by
  rintro _ ⟨⟨ρ, ⟨hρ, -⟩, θ, ⟨hθ₀, hθα⟩, rfl⟩, -, hy⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith)
  exact le_antisymm hy (mul_nonneg (by linarith) hs)

/-- 扇形環と回転後の C の外側半分の共通部分は直線 -x sin α + y cos α = 0 上にある。 -/
theorem annularSector_inter_outer_subset {r α : ℝ} (hr₁ : r ≤ 1) (hα₁ : α < π) :
    {p : ℝ × ℝ | ∃ ρ ∈ Icc (1 - r) (1 + r), ∃ θ ∈ Icc 0 α, p = (ρ * cos θ, ρ * sin θ)} ∩
      {p | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧ 0 ≤ -p.1 * sin α + p.2 * cos α} ⊆
      {p | -p.1 * sin α + p.2 * cos α = 0} := by
  rintro _ ⟨⟨ρ, ⟨hρ, -⟩, θ, ⟨hθ₀, hθα⟩, rfl⟩, -, h⟩
  have e : -(ρ * cos θ) * sin α + ρ * sin θ * cos α = ρ * sin (θ - α) := by
    rw [sin_sub]
    ring
  have hs : sin (θ - α) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  change -(ρ * cos θ) * sin α + ρ * sin θ * cos α = 0
  change 0 ≤ -(ρ * cos θ) * sin α + ρ * sin θ * cos α at h
  rw [e] at h ⊢
  exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos (by linarith) hs) h

/-- C の下半分と回転後の C の外側半分の共通部分は直線 y = 0 上にある。 -/
theorem lower_inter_outer_subset {r α : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0} ∩
      {p | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧ 0 ≤ -p.1 * sin α + p.2 * cos α} ⊆
      {p | p.2 = 0} := by
  rintro p ⟨⟨h₀, hy⟩, hα, hn⟩
  change p.2 = 0
  have hs : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα₀ hα₁.le
  have hsc := sin_sq_add_cos_sq α
  have hr : r ^ 2 ≤ 1 := by nlinarith
  -- C に入るので x ≥ 0
  have hx : 0 ≤ p.1 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  by_contra hne
  have hy' : p.2 < 0 := lt_of_le_of_ne hy hne
  -- y cos α ≥ x sin α ≥ 0 と y < 0 から cos α ≤ 0
  have hc : cos α ≤ 0 := by nlinarith [mul_nonneg hx hs]
  -- 回転後の C に入るので x² + y² ≤ 2(x cos α + y sin α) ≤ 0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hc, mul_nonpos_of_nonpos_of_nonneg hy hs,
    sq_nonneg p.1, mul_pos_of_neg_of_neg hy' hy']

/-- C が通過する領域の面積（座標で表した通過領域，0 ≤ r ≤ 1 で成り立つ形）：扇形環の面積 2rα と，
C の下半分・回転後の C の外側半分の面積の和 πr² を足して πr² + 2rα。 -/
theorem volume_sweptC_coord {r α : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    volume {p : ℝ × ℝ | ∃ θ ∈ Icc 0 α, (p.1 - cos θ) ^ 2 + (p.2 - sin θ) ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (π * r ^ 2 + 2 * r * α) := by
  have hm₂ : MeasurableSet {p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0} := by
    rw [ofPred_and]
    exact MeasurableSet.inter (measurableSet_le (by fun_prop) (by fun_prop))
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hm₃ : MeasurableSet {p : ℝ × ℝ | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧
      0 ≤ -p.1 * sin α + p.2 * cos α} := by
    rw [ofPred_and]
    exact MeasurableSet.inter (measurableSet_le (by fun_prop) (by fun_prop))
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hd₂ := measure_mono_null (annularSector_inter_lower_subset hr₁ hα₁) volume_snd_eq_zero
  have hd₃ : AEDisjoint volume
      ({p : ℝ × ℝ | ∃ ρ ∈ Icc (1 - r) (1 + r), ∃ θ ∈ Icc 0 α, p = (ρ * cos θ, ρ * sin θ)} ∪
        {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.2 ≤ 0})
      {p | (p.1 - cos α) ^ 2 + (p.2 - sin α) ^ 2 ≤ r ^ 2 ∧ 0 ≤ -p.1 * sin α + p.2 * cos α} := by
    refine measure_mono_null ?_
      (measure_union_null (volume_line_eq_zero α) volume_snd_eq_zero)
    rw [union_inter_distrib_right]
    exact union_subset_union (annularSector_inter_outer_subset hr₁ hα₁)
      (lower_inter_outer_subset hr₀ hr₁ hα₀ hα₁)
  rw [sweptC_coord_eq_union hr₀ hα₀ hα₁, measure_union₀ hm₃.nullMeasurableSet hd₃,
    measure_union₀ hm₂.nullMeasurableSet hd₂, volume_annularSector_piece hr₀ hr₁ hα₀ hα₁,
    volume_outer_half, add_assoc, volume_C_lower_add_upper hr₀,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- C が通過する領域の面積（0 ≤ r ≤ 1 で成り立つ形）：座標で表した通過領域の面積に等しい。 -/
theorem volume_sweptC {r α : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    volume (sweptC r α) = ENNReal.ofReal (π * r ^ 2 + 2 * r * α) := by
  rw [← NyushiMath.volume_preimage_toLp_fin_two, preimage_sweptC hr₀,
    volume_sweptC_coord hr₀ hr₁ hα₀ hα₁]

/-- (1) C が通過する領域の面積は πr² + 2rα。 -/
theorem part1 (r α : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    volume (sweptC r α) = ENNReal.ofReal (π * r ^ 2 + 2 * r * α) :=
  volume_sweptC hr₀.le hr₁ hα₀ hα₁

/-! ### (2) 球が通過する領域の体積 -/

/-- B：xyz 空間で，点 (1, 0, 0) を中心にもつ半径 R の球面およびその内部。 -/
noncomputable def B (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall !₂[1, 0, 0] R

/-- z 軸のまわりに角度 θ だけ回転させる写像。向きは (1, 0, 0) を (cos θ, sin θ, 0) に移す向き
（`rotateZ_center`）。 -/
noncomputable def rotateZ (θ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0 * cos θ - q 1 * sin θ, q 0 * sin θ + q 1 * cos θ, q 2]

/-- 回転の向きの確認：角度 α の回転で B の中心 (1, 0, 0) は (cos α, sin α, 0) に移る。 -/
theorem rotateZ_center (α : ℝ) : rotateZ α !₂[1, 0, 0] = !₂[cos α, sin α, 0] := by
  ext i
  fin_cases i <;> simp [rotateZ]

/-- B を z 軸のまわりに角度 α だけ回転させるとき B が通過する領域：
0 ≤ θ ≤ α の各 θ だけ回転させた B の和集合。 -/
noncomputable def sweptB (R α : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ θ ∈ Icc 0 α, rotateZ θ '' B R

/-- R ≥ 0 のとき，点 q = (x, y, z) が中心 c = (a, b, d)，半径 R の球面およびその内部にある条件は
(x - a)² + (y - b)² + (z - d)² ≤ R²。 -/
theorem mem_closedBall_iff_three {c q : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 ≤ R) :
    q ∈ Metric.closedBall c R ↔ (q 0 - c 0) ^ 2 + (q 1 - c 1) ^ 2 + (q 2 - c 2) ^ 2 ≤ R ^ 2 := by
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hR, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, sq_abs]

/-- B を z 軸のまわりに角度 θ だけ回転させたものは，点 (cos θ, sin θ, 0) を中心とする半径 R の
球面およびその内部。 -/
theorem mem_rotateZ_image_B {R θ : ℝ} (hR : 0 ≤ R) {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ rotateZ θ '' B R ↔ (q 0 - cos θ) ^ 2 + (q 1 - sin θ) ^ 2 + q 2 ^ 2 ≤ R ^ 2 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [B, mem_closedBall_iff_three hR] at hq
    have e : (q 0 * cos θ - q 1 * sin θ - cos θ) ^ 2 +
        (q 0 * sin θ + q 1 * cos θ - sin θ) ^ 2 = (q 0 - 1) ^ 2 + q 1 ^ 2 := by
      linear_combination ((q 0 - 1) ^ 2 + q 1 ^ 2) * sin_sq_add_cos_sq θ
    simp only [rotateZ, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e]
    simpa using hq
  · intro h
    refine ⟨!₂[q 0 * cos θ + q 1 * sin θ, -q 0 * sin θ + q 1 * cos θ, q 2], ?_, ?_⟩
    · have e : (q 0 * cos θ + q 1 * sin θ - 1) ^ 2 + (-q 0 * sin θ + q 1 * cos θ) ^ 2 =
          (q 0 - cos θ) ^ 2 + (q 1 - sin θ) ^ 2 := by
        linear_combination (q 0 ^ 2 + q 1 ^ 2 - 1) * sin_sq_add_cos_sq θ
      rw [B, mem_closedBall_iff_three hR]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sub_zero]
      linarith [e, h]
    · ext i
      fin_cases i
      · simp only [rotateZ]
        simp
        linear_combination q 0 * sin_sq_add_cos_sq θ
      · simp only [rotateZ]
        simp
        linear_combination q 1 * sin_sq_add_cos_sq θ
      · simp [rotateZ]

/-- B が通過する領域の点は，0 ≤ θ ≤ α のある θ について点 (cos θ, sin θ, 0) からの距離が R 以下の点。 -/
theorem mem_sweptB {R α : ℝ} (hR : 0 ≤ R) {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ sweptB R α ↔
      ∃ θ ∈ Icc 0 α, (q 0 - cos θ) ^ 2 + (q 1 - sin θ) ^ 2 + q 2 ^ 2 ≤ R ^ 2 := by
  simp only [sweptB, mem_iUnion₂, mem_rotateZ_image_B hR, exists_prop]

/-- B が通過する領域は可測（コンパクト集合 [0, α] × B の連続写像 (θ, q) ↦ rotateZ θ q による像）。 -/
theorem measurableSet_sweptB (R α : ℝ) : MeasurableSet (sweptB R α) := by
  have e : sweptB R α =
      (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rotateZ x.1 x.2) '' (Icc 0 α ×ˢ B R) := by
    ext q
    simp only [sweptB, mem_iUnion₂, mem_image, exists_prop]
    constructor
    · rintro ⟨θ, hθ, q', hq', rfl⟩
      exact ⟨(θ, q'), ⟨hθ, hq'⟩, rfl⟩
    · rintro ⟨⟨θ, q'⟩, ⟨hθ, hq'⟩, rfl⟩
      exact ⟨θ, hθ, q', hq', rfl⟩
  rw [e]
  exact ((isCompact_Icc.prod (isCompact_closedBall _ R)).image
    (by unfold rotateZ; fun_prop)).isClosed.measurableSet

/-- B が通過する領域の体積は，平面 z = t による断面の面積の t についての積分。 -/
theorem volume_sweptB_eq_lintegral (R α : ℝ) :
    volume (sweptB R α) =
      ∫⁻ t, volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : EuclideanSpace ℝ (Fin 3)) ∈ sweptB R α} := by
  have hm : MeasurableSet
      ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.2.1, q.2.2, q.1] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
        sweptB R α) :=
    (measurableSet_sweptB R α).preimage (by fun_prop)
  rw [← NyushiMath.volume_preimage_toLp_fin_three_rotate, Measure.volume_eq_prod,
    Measure.prod_apply hm]
  rfl

/-- 平面 z = t（|t| ≤ R）による断面の面積：断面は (1) で半径を √(R² - t²) とした円板が通過する
領域なので，面積は π(R² - t²) + 2α√(R² - t²)。 -/
theorem volume_slice_of_sq_le {R α t : ℝ} (hR₀ : 0 < R) (hR₁ : R ≤ 1) (hα₀ : 0 ≤ α)
    (hα₁ : α < π) (ht : t ^ 2 ≤ R ^ 2) :
    volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : EuclideanSpace ℝ (Fin 3)) ∈ sweptB R α} =
      ENNReal.ofReal (π * (R ^ 2 - t ^ 2) + 2 * √(R ^ 2 - t ^ 2) * α) := by
  have e : {w : ℝ × ℝ | (!₂[w.1, w.2, t] : EuclideanSpace ℝ (Fin 3)) ∈ sweptB R α} =
      {p : ℝ × ℝ | ∃ θ ∈ Icc 0 α,
        (p.1 - cos θ) ^ 2 + (p.2 - sin θ) ^ 2 ≤ √(R ^ 2 - t ^ 2) ^ 2} := by
    ext w
    rw [mem_ofPred_eq, mem_sweptB hR₀.le, mem_ofPred_eq, Real.sq_sqrt (by linarith)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    constructor
    · rintro ⟨θ, hθ, h⟩
      exact ⟨θ, hθ, by linarith⟩
    · rintro ⟨θ, hθ, h⟩
      exact ⟨θ, hθ, by linarith⟩
  rw [e, volume_sweptC_coord (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (by nlinarith)) hα₀ hα₁,
    Real.sq_sqrt (by linarith)]

/-- |t| > R のとき，平面 z = t による断面は空なので，面積は 0。 -/
theorem volume_slice_of_lt_sq {R α t : ℝ} (hR : 0 ≤ R) (ht : R ^ 2 < t ^ 2) :
    volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : EuclideanSpace ℝ (Fin 3)) ∈ sweptB R α} = 0 := by
  have e : {w : ℝ × ℝ | (!₂[w.1, w.2, t] : EuclideanSpace ℝ (Fin 3)) ∈ sweptB R α} = ∅ := by
    ext w
    simp only [mem_ofPred_eq, mem_sweptB hR, mem_empty_iff_false, iff_false, not_exists, not_and,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    intro θ _ h
    nlinarith [sq_nonneg (w.1 - cos θ), sq_nonneg (w.2 - sin θ)]
  rw [e, measure_empty]

/-- 断面積の積分：∫_{-R}^{R} (π(R² - t²) + 2α√(R² - t²)) dt = (4/3)πR³ + πR²α。 -/
theorem integral_slice {R α : ℝ} (hR : 0 ≤ R) :
    ∫ t in -R..R, (π * (R ^ 2 - t ^ 2) + 2 * √(R ^ 2 - t ^ 2) * α) =
      4 / 3 * π * R ^ 3 + π * R ^ 2 * α := by
  have h₁ : ∫ t in -R..R, π * (R ^ 2 - t ^ 2) = 4 / 3 * π * R ^ 3 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, integral_pow,
      intervalIntegral.integral_const]
    · simp
      ring
    · exact intervalIntegrable_const
    · exact (continuous_pow 2).intervalIntegrable _ _
  have h₂ : ∫ t in -R..R, 2 * √(R ^ 2 - t ^ 2) * α = π * R ^ 2 * α := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      NyushiMath.integral_sqrt_sq_sub_sq_neg_self hR]
    ring
  rw [intervalIntegral.integral_add, h₁, h₂]
  · exact (by fun_prop : Continuous fun t : ℝ ↦ π * (R ^ 2 - t ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ ↦ 2 * √(R ^ 2 - t ^ 2) * α).intervalIntegrable _ _

/-- (2) B が通過する領域の体積は (4/3)πR³ + πR²α。 -/
theorem part2 (R α : ℝ) (hR₀ : 0 < R) (hR₁ : R ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α < π) :
    volume (sweptB R α) = ENNReal.ofReal (4 / 3 * π * R ^ 3 + π * R ^ 2 * α) := by
  rw [volume_sweptB_eq_lintegral]
  -- |t| > R では断面積は 0 なので，積分は -R ≤ t ≤ R の範囲でよい
  have hsupp : Function.support
      (fun t : ℝ ↦
        volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : EuclideanSpace ℝ (Fin 3)) ∈ sweptB R α}) ⊆
        Icc (-R) R := by
    intro t ht
    by_contra h
    have h' : R ^ 2 < t ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h <;> nlinarith
    exact ht (volume_slice_of_lt_sq hR₀.le h')
  rw [← setLIntegral_eq_of_support_subset hsupp,
    setLIntegral_congr_fun measurableSet_Icc fun t ht ↦
      volume_slice_of_sq_le hR₀ hR₁ hα₀ hα₁ (by nlinarith [ht.1, ht.2])]
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-R) R)]
      fun t : ℝ ↦ π * (R ^ 2 - t ^ 2) + 2 * √(R ^ 2 - t ^ 2) * α :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      have : t ^ 2 ≤ R ^ 2 := by nlinarith [ht.1, ht.2]
      exact add_nonneg (mul_nonneg pi_pos.le (by linarith)) (by positivity)
  have hint : IntegrableOn (fun t : ℝ ↦ π * (R ^ 2 - t ^ 2) + 2 * √(R ^ 2 - t ^ 2) * α)
      (Icc (-R) R) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      π * (R ^ 2 - t ^ 2) + 2 * √(R ^ 2 - t ^ 2) * α).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_slice hR₀.le]

end NyushiMath.Nagoya.Y2025.Science.Problem03
