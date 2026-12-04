module

public import Mathlib
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Vector
import NyushiMath.Lib.Volume

/-!
# 一橋大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem04

open MeasureTheory Set

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(6, 0, 0)。 -/
def A : Space := !₂[6, 0, 0]

/-- 点 B(0, 6, 0)。 -/
def B : Space := !₂[0, 6, 0]

/-- 点 C(0, 0, 6)。 -/
def C : Space := !₂[0, 0, 6]

/-- 点 D(0, 2, 6)。 -/
def D : Space := !₂[0, 2, 6]

/-- 点 E(0, 6, 3)。 -/
def E : Space := !₂[0, 6, 3]

/-- 点 F(3, 6, 0)。 -/
def F : Space := !₂[3, 6, 0]

/-- OA, OB, OC を辺にもつ立方体 K（O + s OA→ + t OB→ + u OC→，0 ≤ s, t, u ≤ 1）。 -/
def K : Set Space :=
  {P | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
    P = O + s • (A - O) + t • (B - O) + u • (C - O)}

/-- 3 点 D, E, F を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {D, E, F}

/-- α による K の切り口：α と K の共通部分。 -/
noncomputable def crossSection : Set Space := (α : Set Space) ∩ K

/-- 切り口を底面とし，O を頂点とする錐体：O と切り口の点を結ぶ線分全体の和集合。 -/
noncomputable def cone : Set Space := ⋃ P ∈ crossSection, segment ℝ O P

/-- 平面 α の方程式は 4x + 3y + 4z = 30。 -/
theorem mem_α {P : Space} : P ∈ α ↔ 4 * P 0 + 3 * P 1 + 4 * P 2 = 30 := by
  constructor
  · intro hP
    -- α の点を 4x + 3y + 4z に写すと，D, E, F の値 30 の張る点 {30} に入る。
    let φ : Space →ᵃ[ℝ] ℝ :=
      ((4 : ℝ) • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).toLinearMap +
        (3 : ℝ) • (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).toLinearMap +
        (4 : ℝ) • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).toLinearMap).toAffineMap
    have hφ (Q : Space) : φ Q = 4 * Q 0 + 3 * Q 1 + 4 * Q 2 := by simp [φ]
    have h : φ P ∈ α.map φ := AffineSubspace.mem_map.2 ⟨P, hP, rfl⟩
    have himg : φ '' {D, E, F} = {30} := by
      simp only [image_insert_eq, image_singleton, hφ]
      norm_num [D, E, F]
    rw [α, AffineSubspace.map_span, himg, AffineSubspace.mem_affineSpan_singleton, hφ] at h
    exact h
  · intro h
    -- P = aD + bE + cF（a + b + c = 1）と書ける。
    refine NyushiMath.mem_affineSpan_of_vsub_eq (O := O)
      (a := 1 - P 0 / 3 - ((P 1 - 2) / 4 - P 0 / 3)) (b := (P 1 - 2) / 4 - P 0 / 3)
      (c := P 0 / 3) (by ring) ?_
    ext i
    fin_cases i <;> simp [O, D, E, F] <;> linarith

/-- K は 0 ≤ x ≤ 6，0 ≤ y ≤ 6，0 ≤ z ≤ 6 の部分。 -/
theorem mem_K {P : Space} :
    P ∈ K ↔ (0 ≤ P 0 ∧ P 0 ≤ 6) ∧ (0 ≤ P 1 ∧ P 1 ≤ 6) ∧ (0 ≤ P 2 ∧ P 2 ≤ 6) := by
  constructor
  · rintro ⟨s, ⟨hs₀, hs₁⟩, t, ⟨ht₀, ht₁⟩, u, ⟨hu₀, hu₁⟩, rfl⟩
    simp only [Fin.isValue, O, A, B, C, PiLp.add_apply, Matrix.cons_val_zero, PiLp.smul_apply,
      PiLp.sub_apply, sub_zero, smul_eq_mul, zero_add, sub_self, mul_zero, add_zero, Nat.ofNat_pos,
      mul_nonneg_iff_of_pos_right, mul_le_iff_le_one_left, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩
    refine ⟨P 0 / 6, ⟨by linarith, by linarith⟩, P 1 / 6, ⟨by linarith, by linarith⟩,
      P 2 / 6, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp [O, A, B, C]

/-- 錐体は x, y, z ≥ 0，4x + 3y + 4z ≤ 30 で，5x, 5y, 5z がいずれも 4x + 3y + 4z 以下の部分：
O から点 Q を通る半直線が α と交わる点 (30/(4x + 3y + 4z))Q が K に入る条件。 -/
theorem mem_cone {Q : Space} : Q ∈ cone ↔
    0 ≤ Q 0 ∧ 0 ≤ Q 1 ∧ 0 ≤ Q 2 ∧ 4 * Q 0 + 3 * Q 1 + 4 * Q 2 ≤ 30 ∧
      5 * Q 0 ≤ 4 * Q 0 + 3 * Q 1 + 4 * Q 2 ∧ 5 * Q 1 ≤ 4 * Q 0 + 3 * Q 1 + 4 * Q 2 ∧
      5 * Q 2 ≤ 4 * Q 0 + 3 * Q 1 + 4 * Q 2 := by
  simp only [cone, crossSection, mem_iUnion, mem_inter_iff, SetLike.mem_coe, mem_α, mem_K,
    exists_prop]
  constructor
  · rintro ⟨P, ⟨hP, ⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩, a, b, ha, hb, hab, rfl⟩
    simp only [O, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      mul_zero, zero_add, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨mul_nonneg hb h₀, mul_nonneg hb h₁, mul_nonneg hb h₂, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left h₀' hb, mul_le_mul_of_nonneg_left h₁' hb,
        mul_le_mul_of_nonneg_left h₂' hb]
  · rintro ⟨h₀, h₁, h₂, hl, hx, hy, hz⟩
    rcases (show 0 ≤ 4 * Q 0 + 3 * Q 1 + 4 * Q 2 by linarith).eq_or_lt with hl₀ | hl₀
    · -- Q = O のときは，切り口の点 D と O を結ぶ線分の端点。
      have hQ : Q = O := by
        ext i
        fin_cases i <;> simp [O] <;> linarith
      refine ⟨D, ⟨by norm_num [D], ?_⟩, hQ ▸ left_mem_segment ℝ O D⟩
      norm_num [D]
    · -- Q = (l/30) P，P = (30/l) Q（l = 4x + 3y + 4z）。
      set l := 4 * Q 0 + 3 * Q 1 + 4 * Q 2 with hl_def
      refine ⟨(30 / l) • Q, ⟨?_, ?_⟩, 1 - l / 30, l / 30, by linarith,
        by positivity, by ring, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp
        linarith
      · simp only [PiLp.smul_apply, smul_eq_mul]
        refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, by positivity, ?_⟩ <;>
          rw [div_mul_eq_mul_div, div_le_iff₀ hl₀] <;> linarith
      · have hO : O = 0 := by
          ext i
          fin_cases i <;> simp [O]
        rw [hO, smul_zero, zero_add, smul_smul, div_mul_div_comm, mul_comm l 30,
          div_self (by positivity), one_smul]

/-- 変数変換：w = 4x + 3y + 4z，a = x，b = z とおくと，錐体は
0 ≤ w ≤ 30，a, b ≥ 0，5a ≤ w，5b ≤ w，4(a + b) ≤ w ≤ 10(a + b) の部分に移り，
逆変換 (w, a, b) ↦ (a, (w - 4a - 4b)/3, b) の行列式は -1/3 なので体積は 1/3 倍。 -/
theorem volume_cone_eq : (volume cone).toReal =
    (volume {u : Space | 0 ≤ u 0 ∧ u 0 ≤ 30 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ 5 * u 1 ≤ u 0 ∧
      5 * u 2 ≤ u 0 ∧ 4 * (u 1 + u 2) ≤ u 0 ∧ u 0 ≤ 10 * (u 1 + u 2)}).toReal / 3 := by
  set L : Space →ₗ[ℝ] Space :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).toLinearMap.smulRight !₂[0, 1 / 3, 0] +
      (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).toLinearMap.smulRight !₂[1, -4 / 3, 0] +
      (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).toLinearMap.smulRight !₂[0, -4 / 3, 1] with hL
  have hdet : LinearMap.det L = -1 / 3 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hL]
    norm_num
  have hLu (u : Space) : L u = !₂[u 1, (u 0 - 4 * u 1 - 4 * u 2) / 3, u 2] := by
    ext i
    fin_cases i <;> simp [hL]
    ring
  have h : cone = L '' {u : Space | 0 ≤ u 0 ∧ u 0 ≤ 30 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ 5 * u 1 ≤ u 0 ∧
      5 * u 2 ≤ u 0 ∧ 4 * (u 1 + u 2) ≤ u 0 ∧ u 0 ≤ 10 * (u 1 + u 2)} := by
    ext Q
    rw [mem_cone]
    constructor
    · rintro ⟨h₀, h₁, h₂, hl, hx, hy, hz⟩
      refine ⟨!₂[4 * Q 0 + 3 * Q 1 + 4 * Q 2, Q 0, Q 2], ?_, ?_⟩
      · simp only [mem_ofPred_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [hLu]
        ext i
        fin_cases i <;> simp
        ring
    · rintro ⟨u, ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, rfl⟩
      simp only [hLu]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rw [h, Measure.addHaar_image_linearMap, ENNReal.toReal_mul, hdet,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num
  ring

/-- 平面 w = t（t ≥ 0）による断面 {(a, b) | a, b ≥ 0，5a ≤ t，5b ≤ t，4(a + b) ≤ t ≤ 10(a + b)}
（一辺 t/5 の正方形から2つの直角二等辺三角形を除いた六角形）の面積は 19t²/800。 -/
theorem area_slice {t : ℝ} (ht : 0 ≤ t) :
    (volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 5 * p.1 ≤ t ∧ 5 * p.2 ≤ t ∧
      4 * (p.1 + p.2) ≤ t ∧ t ≤ 10 * (p.1 + p.2)}).toReal = 19 * t ^ 2 / 800 := by
  have hset : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 5 * p.1 ≤ t ∧ 5 * p.2 ≤ t ∧
      4 * (p.1 + p.2) ≤ t ∧ t ≤ 10 * (p.1 + p.2)} =
      {p : ℝ × ℝ | p.1 ∈ Icc 0 (t / 5) ∧
        p.2 ∈ Icc ((fun a ↦ max 0 (t / 10 - a)) p.1) ((fun a ↦ min (t / 5) (t / 4 - a)) p.1)} := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
      refine ⟨⟨h₀, by linarith⟩, ⟨h₁, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h₀, h₁⟩, ⟨h₂, h₃⟩, h₄, h₅⟩
      refine ⟨h₀, h₂, by linarith, by linarith, by linarith, by linarith⟩
  have hf : Continuous fun a : ℝ ↦ max 0 (t / 10 - a) := by fun_prop
  have hg : Continuous fun a : ℝ ↦ min (t / 5) (t / 4 - a) := by fun_prop
  rw [hset, NyushiMath.area_between hf.measurable hg.measurable (by positivity)
    hf.integrableOn_Icc hg.integrableOn_Icc
    (fun a ha ↦ max_le (le_min (by positivity) (by linarith [ha.2]))
      (le_min (by linarith [ha.1]) (by linarith)))]
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun a ↦ min (t / 5) (t / 4 - a) - max 0 (t / 10 - a)) volume a b :=
    fun a b ↦ (hg.sub hf).intervalIntegrable a b
  -- 0 ≤ a ≤ t/20，t/20 ≤ a ≤ t/10，t/10 ≤ a ≤ t/5 に分けて積分する。
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (t / 20)) (hi (t / 20) (t / 5)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (t / 20) (t / 10)) (hi (t / 10) (t / 5))]
  have e₁ : ∫ a in (0 : ℝ)..t / 20, (min (t / 5) (t / 4 - a) - max 0 (t / 10 - a)) =
      ∫ a in (0 : ℝ)..t / 20, (t / 10 + a) := by
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le (by positivity)] at ha
    rw [min_eq_left (by linarith [ha.2]), max_eq_right (by linarith [ha.2])]
    ring
  have e₂ : ∫ a in t / 20..t / 10, (min (t / 5) (t / 4 - a) - max 0 (t / 10 - a)) =
      ∫ a in t / 20..t / 10, (3 * t / 20) := by
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le (by linarith)] at ha
    rw [min_eq_right (by linarith [ha.1]), max_eq_right (by linarith [ha.2])]
    ring
  have e₃ : ∫ a in t / 10..t / 5, (min (t / 5) (t / 4 - a) - max 0 (t / 10 - a)) =
      ∫ a in t / 10..t / 5, (t / 4 - a) := by
    refine intervalIntegral.integral_congr fun a ha ↦ ?_
    rw [uIcc_of_le (by linarith)] at ha
    rw [min_eq_right (by linarith [ha.1]), max_eq_left (by linarith [ha.1])]
    ring
  rw [e₁, e₂, e₃, intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- 変換後の立体の体積は，断面積 19t²/800 を 0 から 30 まで積分して 855/4。 -/
theorem volume_image :
    (volume {u : Space | 0 ≤ u 0 ∧ u 0 ≤ 30 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ 5 * u 1 ≤ u 0 ∧
      5 * u 2 ≤ u 0 ∧ 4 * (u 1 + u 2) ≤ u 0 ∧ u 0 ≤ 10 * (u 1 + u 2)}).toReal = 855 / 4 := by
  set S : Set (ℝ × ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ 30 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      5 * q.2.1 ≤ q.1 ∧ 5 * q.2.2 ≤ q.1 ∧ 4 * (q.2.1 + q.2.2) ≤ q.1 ∧
      q.1 ≤ 10 * (q.2.1 + q.2.2)} with hSdef
  have hpre : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : Space)) ⁻¹'
      {u : Space | 0 ≤ u 0 ∧ u 0 ≤ 30 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 ∧ 5 * u 1 ≤ u 0 ∧
        5 * u 2 ≤ u 0 ∧ 4 * (u 1 + u 2) ≤ u 0 ∧ u 0 ≤ 10 * (u 1 + u 2)} = S := rfl
  have hS : MeasurableSet S := by
    simp only [hSdef, ofPred_and]
    apply_rules [MeasurableSet.inter, measurableSet_le] <;> fun_prop
  have hSb : Bornology.IsBounded S := by
    refine (Metric.isBounded_Icc (0 : ℝ × ℝ × ℝ) 30).subset
      fun q ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ?_
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_ofNat,
      Prod.snd_ofNat]
    refine ⟨⟨h₀, h₂, h₃⟩, h₁, ?_, ?_⟩ <;> linarith
  have hslice : ∀ t ∈ uIcc (0 : ℝ) 30,
      (volume {w : ℝ × ℝ | (t, w) ∈ S}).toReal = 19 * t ^ 2 / 800 := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    rw [← area_slice ht.1]
    congr 2
    ext w
    simp only [hSdef, mem_ofPred_eq]
    constructor
    · rintro ⟨-, -, h⟩
      exact h
    · intro h
      exact ⟨ht.1, ht.2, h⟩
  rw [← NyushiMath.volume_preimage_toLp_fin_three, hpre,
    NyushiMath.volume_eq_integral_slice hS hSb (by norm_num : (0 : ℝ) ≤ 30)
      fun q hq ↦ ⟨hq.1, hq.2.1⟩,
    intervalIntegral.integral_congr hslice, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- 錐体の体積は 285/4。 -/
theorem main : (volume cone).toReal = 285 / 4 := by
  rw [volume_cone_eq, volume_image]
  norm_num

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem04
