module

public import Mathlib
import NyushiMath.Lib.Area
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
abbrev Space := ℝ × ℝ × ℝ

/-- 点 O(0, 0, 0)。 -/
def O : Space := (0, 0, 0)

/-- 点 A(6, 0, 0)。 -/
def A : Space := (6, 0, 0)

/-- 点 B(0, 6, 0)。 -/
def B : Space := (0, 6, 0)

/-- 点 C(0, 0, 6)。 -/
def C : Space := (0, 0, 6)

/-- 点 D(0, 2, 6)。 -/
def D : Space := (0, 2, 6)

/-- 点 E(0, 6, 3)。 -/
def E : Space := (0, 6, 3)

/-- 点 F(3, 6, 0)。 -/
def F : Space := (3, 6, 0)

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
theorem mem_α {P : Space} : P ∈ α ↔ 4 * P.1 + 3 * P.2.1 + 4 * P.2.2 = 30 := by
  constructor
  · intro hP
    -- α の点を 4x + 3y + 4z に写すと，D, E, F の値 30 の張る点 {30} に入る。
    let φ : Space →ᵃ[ℝ] ℝ :=
      ((4 : ℝ) • LinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (3 : ℝ) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (4 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))).toAffineMap
    have hφ (Q : Space) : φ Q = 4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2 := by simp [φ]
    have h : φ P ∈ α.map φ := AffineSubspace.mem_map.2 ⟨P, hP, rfl⟩
    have himg : φ '' {D, E, F} = {30} := by
      simp only [image_insert_eq, image_singleton, hφ]
      norm_num [D, E, F]
    rw [α, AffineSubspace.map_span, himg, AffineSubspace.mem_affineSpan_singleton, hφ] at h
    exact h
  · intro h
    -- P = aD + bE + cF（a + b + c = 1）と書ける。
    refine NyushiMath.mem_affineSpan_of_vsub_eq (O := O)
      (a := 1 - P.1 / 3 - ((P.2.1 - 2) / 4 - P.1 / 3)) (b := (P.2.1 - 2) / 4 - P.1 / 3)
      (c := P.1 / 3) (by ring) ?_
    simp only [O, D, E, F, vsub_eq_sub, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sub_zero]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- K は 0 ≤ x ≤ 6，0 ≤ y ≤ 6，0 ≤ z ≤ 6 の部分。 -/
theorem mem_K {P : Space} :
    P ∈ K ↔ (0 ≤ P.1 ∧ P.1 ≤ 6) ∧ (0 ≤ P.2.1 ∧ P.2.1 ≤ 6) ∧ (0 ≤ P.2.2 ∧ P.2.2 ≤ 6) := by
  constructor
  · rintro ⟨s, ⟨hs₀, hs₁⟩, t, ⟨ht₀, ht₁⟩, u, ⟨hu₀, hu₁⟩, rfl⟩
    simp only [O, A, B, C, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, sub_zero,
      mul_zero, add_zero, zero_add]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩
    refine ⟨P.1 / 6, ⟨by linarith, by linarith⟩, P.2.1 / 6, ⟨by linarith, by linarith⟩,
      P.2.2 / 6, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [O, A, B, C, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, sub_zero,
      mul_zero, add_zero, zero_add, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- 錐体は x, y, z ≥ 0，4x + 3y + 4z ≤ 30 で，5x, 5y, 5z がいずれも 4x + 3y + 4z 以下の部分：
O から点 Q を通る半直線が α と交わる点 (30/(4x + 3y + 4z))Q が K に入る条件。 -/
theorem mem_cone {Q : Space} : Q ∈ cone ↔
    0 ≤ Q.1 ∧ 0 ≤ Q.2.1 ∧ 0 ≤ Q.2.2 ∧ 4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2 ≤ 30 ∧
      5 * Q.1 ≤ 4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2 ∧ 5 * Q.2.1 ≤ 4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2 ∧
      5 * Q.2.2 ≤ 4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2 := by
  simp only [cone, crossSection, mem_iUnion, mem_inter_iff, SetLike.mem_coe, mem_α, mem_K,
    exists_prop]
  constructor
  · rintro ⟨P, ⟨hP, ⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩, a, b, ha, hb, hab, rfl⟩
    simp only [O, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul, mul_zero, zero_add]
    refine ⟨mul_nonneg hb h₀, mul_nonneg hb h₁, mul_nonneg hb h₂, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left h₀' hb, mul_le_mul_of_nonneg_left h₁' hb,
        mul_le_mul_of_nonneg_left h₂' hb]
  · rintro ⟨h₀, h₁, h₂, hl, hx, hy, hz⟩
    rcases (show 0 ≤ 4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2 by linarith).eq_or_lt with hl₀ | hl₀
    · -- Q = O のときは，切り口の点 D と O を結ぶ線分の端点。
      have hQ : Q = O := by
        simp only [O, Prod.ext_iff]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      refine ⟨D, ⟨by norm_num [D], ?_⟩, hQ ▸ left_mem_segment ℝ O D⟩
      norm_num [D]
    · -- Q = (l/30) P，P = (30/l) Q（l = 4x + 3y + 4z）。
      set l := 4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2 with hl_def
      refine ⟨(30 / l) • Q, ⟨?_, ?_⟩, 1 - l / 30, l / 30, by linarith,
        by positivity, by ring, ?_⟩
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp
        linarith
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, by positivity, ?_⟩ <;>
          rw [div_mul_eq_mul_div, div_le_iff₀ hl₀] <;> linarith
      · have hO : O = 0 := rfl
        rw [hO, smul_zero, zero_add, smul_smul, div_mul_div_comm, mul_comm l 30,
          div_self (by positivity), one_smul]

/-- O と3点 P, Q, R を頂点とする四面体の点は，係数が 0 以上で和が 1 以下の
1次結合 a OP→ + b OQ→ + c OR→ で表される点。 -/
theorem mem_convexHull_zero_iff {P Q R p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ convexHull ℝ {0, P, Q, R} ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧ p = a • P + b • Q + c • R := by
  constructor
  -- 右辺は4頂点を含む凸集合。
  · intro hp
    refine convexHull_min (t := {p | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c ≤ 1 ∧
      p = a • P + b • Q + c • R}) ?_ ?_ hp
    · rintro q (rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    · rintro _ ⟨a, b, c, ha, hb, hc, h, rfl⟩ _ ⟨a', b', c', ha', hb', hc', h', rfl⟩ s t hs ht hst
      refine ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity,
        by positivity, ?_, by module⟩
      nlinarith [mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_left h' ht]
  -- p = (1 - a - b - c)O + aP + bQ + cR と4頂点の凸結合で書ける。
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    have := (convex_convexHull ℝ ({0, P, Q, R} : Set (EuclideanSpace ℝ (Fin 3)))).sum_mem
      (t := Finset.univ) (w := ![1 - a - b - c, a, b, c]) (z := ![0, P, Q, R])
      (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    simpa [Fin.sum_univ_four] using this

/-- 四面体 OPQR（P(15/2, 0, 0)，Q(0, 10, 0)，R(0, 0, 15/2) は α と x, y, z 軸の交点）は
x, y, z ≥ 0，4x + 3y + 4z ≤ 30 の部分で，体積は (1/3)·(1/2)·(15/2)·10·(15/2) = 375/4。 -/
theorem volume_OPQR : (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30}).toReal = 375 / 4 := by
  -- q = (2x/15)P + (y/10)Q + (2z/15)R。
  have h : {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30} =
      (fun q : Space ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
        convexHull ℝ {0, !₂[15 / 2, 0, 0], !₂[0, 10, 0], !₂[0, 0, 15 / 2]} := by
    ext q
    simp only [mem_preimage, mem_convexHull_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h₀, h₁, h₂, h⟩
      refine ⟨2 * q.1 / 15, q.2.1 / 10, 2 * q.2.2 / 15, by linarith, by linarith, by linarith,
        by linarith, ?_⟩
      ext i
      fin_cases i <;> simp <;> ring
    · rintro ⟨a, b, c, ha, hb, hc, h, hq⟩
      have h₀ := congrArg (· 0) hq
      have h₁ := congrArg (· 1) hq
      have h₂ := congrArg (· 2) hq
      simp at h₀ h₁ h₂
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [h, NyushiMath.volume_preimage_toLp_fin_three, NyushiMath.volume_tetrahedron,
    Matrix.det_fin_three]
  norm_num

/-- 四面体 OPGH（G(6, 2, 0)，H(6, 0, 3/2)）は四面体 OPQR の 5x ≥ 4x + 3y + 4z の部分で，
体積は 15/4。 -/
theorem volume_OPGH : (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.1}).toReal =
      15 / 4 := by
  -- q = (2(x - 3y - 4z)/15)P + (y/2)G + (2z/3)H。
  have h : {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.1} =
      (fun q : Space ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
        convexHull ℝ {0, !₂[15 / 2, 0, 0], !₂[6, 2, 0], !₂[6, 0, 3 / 2]} := by
    ext q
    simp only [mem_preimage, mem_convexHull_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h₀, h₁, h₂, h, hx⟩
      refine ⟨2 * (q.1 - 3 * q.2.1 - 4 * q.2.2) / 15, q.2.1 / 2, 2 * q.2.2 / 3, by linarith,
        by linarith, by linarith, by linarith, ?_⟩
      ext i
      fin_cases i <;> simp <;> ring
    · rintro ⟨a, b, c, ha, hb, hc, h, hq⟩
      have h₀ := congrArg (· 0) hq
      have h₁ := congrArg (· 1) hq
      have h₂ := congrArg (· 2) hq
      simp at h₀ h₁ h₂
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rw [h, NyushiMath.volume_preimage_toLp_fin_three, NyushiMath.volume_tetrahedron,
    Matrix.det_fin_three]
  norm_num

/-- 四面体 OQFE は四面体 OPQR の 5y ≥ 4x + 3y + 4z の部分で，体積は 15。 -/
theorem volume_OQFE : (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.1}).toReal =
      15 := by
  -- q = ((y - 2x - 2z)/10)Q + (x/3)F + (z/3)E。
  have h : {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.1} =
      (fun q : Space ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
        convexHull ℝ {0, !₂[0, 10, 0], !₂[3, 6, 0], !₂[0, 6, 3]} := by
    ext q
    simp only [mem_preimage, mem_convexHull_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h₀, h₁, h₂, h, hy⟩
      refine ⟨(q.2.1 - 2 * q.1 - 2 * q.2.2) / 10, q.1 / 3, q.2.2 / 3, by linarith,
        by linarith, by linarith, by linarith, ?_⟩
      ext i
      fin_cases i <;> simp
      ring
    · rintro ⟨a, b, c, ha, hb, hc, h, hq⟩
      have h₀ := congrArg (· 0) hq
      have h₁ := congrArg (· 1) hq
      have h₂ := congrArg (· 2) hq
      simp at h₀ h₁ h₂
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rw [h, NyushiMath.volume_preimage_toLp_fin_three, NyushiMath.volume_tetrahedron,
    Matrix.det_fin_three]
  norm_num

/-- 四面体 ORID（I(3/2, 0, 6)）は四面体 OPQR の 5z ≥ 4x + 3y + 4z の部分で，体積は 15/4。 -/
theorem volume_ORID : (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.2}).toReal =
      15 / 4 := by
  -- q = (2(z - 4x - 3y)/15)R + (2x/3)I + (y/2)D。
  have h : {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.2} =
      (fun q : Space ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
        convexHull ℝ {0, !₂[0, 0, 15 / 2], !₂[3 / 2, 0, 6], !₂[0, 2, 6]} := by
    ext q
    simp only [mem_preimage, mem_convexHull_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h₀, h₁, h₂, h, hz⟩
      refine ⟨2 * (q.2.2 - 4 * q.1 - 3 * q.2.1) / 15, 2 * q.1 / 3, q.2.1 / 2, by linarith,
        by linarith, by linarith, by linarith, ?_⟩
      ext i
      fin_cases i <;> simp <;> ring
    · rintro ⟨a, b, c, ha, hb, hc, h, hq⟩
      have h₀ := congrArg (· 0) hq
      have h₁ := congrArg (· 1) hq
      have h₂ := congrArg (· 2) hq
      simp at h₀ h₁ h₂
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  rw [h, NyushiMath.volume_preimage_toLp_fin_three, NyushiMath.volume_tetrahedron,
    Matrix.det_fin_three]
  norm_num

/-- 原点を通る平面 ax + by + cz = 0（(a, b, c) ≠ (0, 0, 0)）の体積は 0。 -/
theorem volume_plane {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    volume {q : Space | a * q.1 + b * q.2.1 + c * q.2.2 = 0} = 0 := by
  -- ℝ × ℝ × ℝ の体積は Haar 測度（インスタンス探索が届かないので明示する）
  have : (volume : Measure Space).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- 平面は線形写像 (x, y, z) ↦ ax + by + cz の核。
  let φ : Space →ₗ[ℝ] ℝ :=
    a • LinearMap.fst ℝ ℝ (ℝ × ℝ) +
      b • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hφ : {q : Space | a * q.1 + b * q.2.1 + c * q.2.2 = 0} = (LinearMap.ker φ : Set Space) := by
    ext q
    simp [φ]
  rw [hφ]
  refine Measure.addHaar_submodule _ _ fun htop ↦ ?_
  have h₁ := htop ▸ Submodule.mem_top (x := ((1, 0, 0) : Space))
  have h₂ := htop ▸ Submodule.mem_top (x := ((0, 1, 0) : Space))
  have h₃ := htop ▸ Submodule.mem_top (x := ((0, 0, 1) : Space))
  simp [φ] at h₁ h₂ h₃
  rcases h with h | h | h <;> contradiction

/-- 四面体 OPQR は，錐体と四面体 OPGH（5x ≥ 4x + 3y + 4z の部分），OQFE（5y ≥ 4x + 3y + 4z の部分），
ORID（5z ≥ 4x + 3y + 4z の部分）に分かれる。それらの重なりは平面 5x = 4x + 3y + 4z などに含まれて
体積 0 なので，四面体 OPQR の体積は4つの体積の和。 -/
theorem volume_OPQR_eq :
    volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30} =
      volume cone +
        volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
          4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.1} +
        volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
          4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.1} +
        volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
          4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.2} := by
  set T₁ : Set Space := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.1} with hT₁
  set T₂ : Set Space := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.1} with hT₂
  set T₃ : Set Space := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.2} with hT₃
  -- 四面体 OPQR の点は，5x, 5y, 5z がすべて 4x + 3y + 4z 以下なら錐体に，そうでなければ
  -- 四面体 OPGH，OQFE，ORID のどれかに入る。
  have hunion : {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30} = cone ∪ T₁ ∪ T₂ ∪ T₃ := by
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_cone, hT₁, hT₂, hT₃]
    constructor
    · rintro ⟨h₀, h₁, h₂, hl⟩
      rcases le_or_gt (5 * q.1) (4 * q.1 + 3 * q.2.1 + 4 * q.2.2) with hx | hx
      · rcases le_or_gt (5 * q.2.1) (4 * q.1 + 3 * q.2.1 + 4 * q.2.2) with hy | hy
        · rcases le_or_gt (5 * q.2.2) (4 * q.1 + 3 * q.2.1 + 4 * q.2.2) with hz | hz
          · exact Or.inl (Or.inl (Or.inl ⟨h₀, h₁, h₂, hl, hx, hy, hz⟩))
          · exact Or.inr ⟨h₀, h₁, h₂, hl, hz.le⟩
        · exact Or.inl (Or.inr ⟨h₀, h₁, h₂, hl, hy.le⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h₀, h₁, h₂, hl, hx.le⟩))
    · rintro (((⟨h₀, h₁, h₂, hl, -⟩ | ⟨h₀, h₁, h₂, hl, -⟩) | ⟨h₀, h₁, h₂, hl, -⟩) |
        ⟨h₀, h₁, h₂, hl, -⟩) <;> exact ⟨h₀, h₁, h₂, hl⟩
  have hm₁ : MeasurableSet T₁ := by
    simp only [hT₁, ofPred_and]
    apply_rules [MeasurableSet.inter, measurableSet_le] <;> fun_prop
  have hm₂ : MeasurableSet T₂ := by
    simp only [hT₂, ofPred_and]
    apply_rules [MeasurableSet.inter, measurableSet_le] <;> fun_prop
  have hm₃ : MeasurableSet T₃ := by
    simp only [hT₃, ofPred_and]
    apply_rules [MeasurableSet.inter, measurableSet_le] <;> fun_prop
  -- 錐体と四面体 OPGH の共通部分は平面 5x = 4x + 3y + 4z に含まれる。
  have hd₁ : AEDisjoint volume cone T₁ := by
    refine measure_mono_null ?_ (volume_plane (a := 1) (b := -3) (c := -4) (by norm_num))
    rintro q ⟨hq, h₀, h₁, h₂, hl, hx⟩
    rw [mem_cone] at hq
    simp only [mem_ofPred_eq]
    linarith [hq.2.2.2.2.1]
  -- 四面体 OQFE と錐体，OPGH の共通部分は平面 5y = 4x + 3y + 4z に含まれる
  -- （OPGH との共通部分は原点だけ）。
  have hd₂ : AEDisjoint volume (cone ∪ T₁) T₂ := by
    refine measure_mono_null ?_ (volume_plane (a := -4) (b := 2) (c := -4) (by norm_num))
    rintro q ⟨hq | ⟨h₀, h₁, h₂, hl, hx⟩, -, -, -, -, hy⟩
    · rw [mem_cone] at hq
      simp only [mem_ofPred_eq]
      linarith [hq.2.2.2.2.2.1]
    · simp only [mem_ofPred_eq]
      linarith
  -- 四面体 ORID と錐体，OPGH，OQFE の共通部分は平面 5z = 4x + 3y + 4z に含まれる
  -- （OPGH，OQFE との共通部分は原点だけ）。
  have hd₃ : AEDisjoint volume (cone ∪ T₁ ∪ T₂) T₃ := by
    refine measure_mono_null ?_ (volume_plane (a := -4) (b := -3) (c := 1) (by norm_num))
    rintro q ⟨(hq | ⟨h₀, h₁, h₂, hl, hx⟩) | ⟨h₀, h₁, h₂, hl, hy⟩, -, -, -, -, hz⟩
    · rw [mem_cone] at hq
      simp only [mem_ofPred_eq]
      linarith [hq.2.2.2.2.2.2]
    · simp only [mem_ofPred_eq]
      linarith
    · simp only [mem_ofPred_eq]
      linarith
  rw [hunion, measure_union₀ hm₃.nullMeasurableSet hd₃, measure_union₀ hm₂.nullMeasurableSet hd₂,
    measure_union₀ hm₁.nullMeasurableSet hd₁]

/-- 錐体の体積は 285/4。 -/
theorem main : (volume cone).toReal = 285 / 4 := by
  -- 375/4 - 15/4 - 15 - 15/4 = 285/4。
  have h := volume_OPQR_eq
  have htop : volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30} ≠ ⊤ := by
    -- 四面体 OPQR は有界なので，体積は有限。
    refine (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (Metric.isBounded_Icc (0 : Space) 10).subset fun q ⟨h₀, h₁, h₂, hl⟩ ↦ ?_
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_ofNat,
      Prod.snd_ofNat]
    refine ⟨⟨h₀, h₁, h₂⟩, ?_, ?_, ?_⟩ <;> linarith
  rw [h] at htop
  obtain ⟨h₁₂₃, h₄⟩ := ENNReal.add_ne_top.1 htop
  obtain ⟨h₁₂, h₃⟩ := ENNReal.add_ne_top.1 h₁₂₃
  obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.1 h₁₂
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h₁₂₃ h₄, ENNReal.toReal_add h₁₂ h₃, ENNReal.toReal_add h₁ h₂,
    volume_OPQR, volume_OPGH, volume_OQFE, volume_ORID] at h'
  linarith

namespace Alt.Slice

/-- 変換後の立体：0 ≤ w ≤ 30，a, b ≥ 0，5a ≤ w，5b ≤ w，4(a + b) ≤ w ≤ 10(a + b) の部分
（座標を (w, a, b) とする）。 -/
theorem volume_cone_eq : (volume cone).toReal =
    (volume {u : Space | 0 ≤ u.1 ∧ u.1 ≤ 30 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ 5 * u.2.1 ≤ u.1 ∧
      5 * u.2.2 ≤ u.1 ∧ 4 * (u.2.1 + u.2.2) ≤ u.1 ∧ u.1 ≤ 10 * (u.2.1 + u.2.2)}).toReal / 3 := by
  -- ℝ × ℝ × ℝ の体積は Haar 測度（インスタンス探索が届かないので明示する）
  have : (volume : Measure Space).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- 逆変換 (w, a, b) ↦ (a, (w - 4a - 4b)/3, b) を，ℝ³ の行列 Mat で表す。
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] Space :=
    { toFun := fun v ↦ (v 0, v 1, v 2)
      invFun := fun q ↦ ![q.1, q.2.1, q.2.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  let Mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1 / 3, -4 / 3, -4 / 3; 0, 0, 1]
  let L : Space →ₗ[ℝ] Space :=
    (e : (Fin 3 → ℝ) →ₗ[ℝ] Space) ∘ₗ Matrix.toLin' Mat ∘ₗ (e.symm : Space →ₗ[ℝ] _)
  have hdet : LinearMap.det L = -1 / 3 := by
    rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_three]
    norm_num [Mat]
  have hLu (u : Space) : L u = (u.2.1, (u.1 - 4 * u.2.1 - 4 * u.2.2) / 3, u.2.2) := by
    change (Mat.mulVec ![u.1, u.2.1, u.2.2] 0, Mat.mulVec ![u.1, u.2.1, u.2.2] 1,
      Mat.mulVec ![u.1, u.2.1, u.2.2] 2) = _
    simp only [Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Prod.ext_iff]
    simp
    ring
  have h : cone = L '' {u : Space | 0 ≤ u.1 ∧ u.1 ≤ 30 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧
      5 * u.2.1 ≤ u.1 ∧ 5 * u.2.2 ≤ u.1 ∧ 4 * (u.2.1 + u.2.2) ≤ u.1 ∧
      u.1 ≤ 10 * (u.2.1 + u.2.2)} := by
    ext Q
    rw [mem_cone]
    constructor
    · rintro ⟨h₀, h₁, h₂, hl, hx, hy, hz⟩
      refine ⟨(4 * Q.1 + 3 * Q.2.1 + 4 * Q.2.2, Q.1, Q.2.2), ?_, ?_⟩
      · simp only [mem_ofPred_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [hLu]
        exact Prod.ext rfl (Prod.ext (by ring) rfl)
    · rintro ⟨u, ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, rfl⟩
      simp only [hLu]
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
    (volume {u : Space | 0 ≤ u.1 ∧ u.1 ≤ 30 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ 5 * u.2.1 ≤ u.1 ∧
      5 * u.2.2 ≤ u.1 ∧ 4 * (u.2.1 + u.2.2) ≤ u.1 ∧ u.1 ≤ 10 * (u.2.1 + u.2.2)}).toReal =
      855 / 4 := by
  set S : Set Space := {u | 0 ≤ u.1 ∧ u.1 ≤ 30 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ 5 * u.2.1 ≤ u.1 ∧
      5 * u.2.2 ≤ u.1 ∧ 4 * (u.2.1 + u.2.2) ≤ u.1 ∧ u.1 ≤ 10 * (u.2.1 + u.2.2)} with hSdef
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
  rw [NyushiMath.volume_eq_integral_slice hS hSb (by norm_num : (0 : ℝ) ≤ 30)
      fun q hq ↦ ⟨hq.1, hq.2.1⟩,
    intervalIntegral.integral_congr hslice, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- 別解（座標変換と断面積の積分）：錐体の体積は 285/4。 -/
theorem main : (volume cone).toReal = 285 / 4 := by
  rw [volume_cone_eq, volume_image]
  norm_num

end Alt.Slice

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem04
