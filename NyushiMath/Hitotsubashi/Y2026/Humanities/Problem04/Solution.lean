module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Sphere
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

/-- D，E，F は一直線上にない：DE→ = (0, 4, -3)，DF→ = (3, 4, -6) の外積 (-12, -9, -12) は 0 でない。 -/
theorem affineIndependent_DEF : AffineIndependent ℝ ![D, E, F] := by
  rw [NyushiMath.affineIndependent_iff_cross_ne_zero]
  intro h
  have := congrFun h 0
  simp [cross_apply, D, E, F] at this
  norm_num at this

/-- 平面 α の方程式は 4x + 3y + 4z = 30（D，E，F はこの平面上にある）。 -/
theorem mem_α {P : Space} : P ∈ α ↔ 4 * P.1 + 3 * P.2.1 + 4 * P.2.2 = 30 := by
  rw [α, ← SetLike.mem_coe, NyushiMath.affineSpan_eq_setOf (a := 4) (b := 3) (c := 4) (d := -30)
    (Or.inl four_ne_zero) affineIndependent_DEF (by norm_num [D]) (by norm_num [E])
    (by norm_num [F]), mem_ofPred_eq]
  constructor <;> intro h <;> linarith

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

/-- 四面体 OPQR（P(15/2, 0, 0)，Q(0, 10, 0)，R(0, 0, 15/2) は α と x, y, z 軸の交点）は
x, y, z ≥ 0，4x + 3y + 4z ≤ 30 の部分で，体積は (1/3)·(1/2)·(15/2)·10·(15/2) = 375/4。 -/
theorem volume_OPQR : (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30}).toReal = 375 / 4 := by
  -- 4x + 3y + 4z ≤ 30 は x/(15/2) + y/10 + z/(15/2) ≤ 1
  rw [show {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30} =
      {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
        q.1 / (15 / 2) + q.2.1 / 10 + q.2.2 / (15 / 2) ≤ 1} by
      ext q
      simp only [mem_ofPred_eq]
      constructor <;> rintro ⟨h₀, h₁, h₂, h⟩ <;> exact ⟨h₀, h₁, h₂, by linarith⟩,
    NyushiMath.volume_tetrahedron_axes (by norm_num) (by norm_num) (by norm_num)]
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
    simp only [mem_preimage, NyushiMath.mem_convexHull_tetrahedron_zero_iff, mem_ofPred_eq]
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
    simp only [mem_preimage, NyushiMath.mem_convexHull_tetrahedron_zero_iff, mem_ofPred_eq]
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
    simp only [mem_preimage, NyushiMath.mem_convexHull_tetrahedron_zero_iff, mem_ofPred_eq]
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

/-- 四面体 OPQR は，錐体と四面体 OPGH（5x ≥ 4x + 3y + 4z の部分），OQFE（5y ≥ 4x + 3y + 4z の部分），
ORID（5z ≥ 4x + 3y + 4z の部分）に分かれる。それらの重なりは平面 5x = 4x + 3y + 4z などに含まれて
体積 0 なので，四面体 OPQR の体積は4つの体積の和。 -/
theorem volume_OPQR_eq :
    (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30}).toReal =
      (volume cone).toReal +
        (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
          4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧
            4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.1}).toReal +
        (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
          4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧
            4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.1}).toReal +
        (volume {q : Space | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
          4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧
            4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.2}).toReal := by
  set T : Set Space := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30} with hT
  set T₁ : Set Space := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.1} with hT₁
  set T₂ : Set Space := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.1} with hT₂
  set T₃ : Set Space := {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
    4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 30 ∧ 4 * q.1 + 3 * q.2.1 + 4 * q.2.2 ≤ 5 * q.2.2} with hT₃
  -- 四面体 OPQR の点は，5x, 5y, 5z がすべて 4x + 3y + 4z 以下なら錐体に，そうでなければ
  -- 四面体 OPGH，OQFE，ORID のどれかに入る。
  have hunion : T = cone ∪ T₁ ∪ T₂ ∪ T₃ := by
    ext q
    simp only [hT, mem_ofPred_eq, mem_union, mem_cone, hT₁, hT₂, hT₃]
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
  -- 四面体 OPQR は有界閉集合なのでコンパクトで，錐体と OPGH，OQFE，ORID はその閉部分集合。
  have hc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [hT, ofPred_and]
      apply_rules [IsClosed.inter, isClosed_le] <;> fun_prop
    · refine (Metric.isBounded_Icc (0 : Space) 10).subset fun q ⟨h₀, h₁, h₂, hl⟩ ↦ ?_
      simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_ofNat,
        Prod.snd_ofNat]
      refine ⟨⟨h₀, h₁, h₂⟩, ?_, ?_, ?_⟩ <;> linarith
  -- 錐体は mem_cone の不等式で表される部分。
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ : IsCompact cone ∧ IsCompact T₁ ∧ IsCompact T₂ ∧ IsCompact T₃ := by
    rw [show cone = {q | _} from ext fun _ ↦ mem_cone]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      refine hc.of_isClosed_subset ?_ fun q hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩ <;>
      simp only [hT₁, hT₂, hT₃, ofPred_and] <;>
      apply_rules [IsClosed.inter, isClosed_le] <;> fun_prop
  -- 錐体と四面体 OPGH の共通部分は平面 5x = 4x + 3y + 4z に含まれる。
  have hd₁ : cone ∩ T₁ ⊆ {q | 1 * q.1 + -3 * q.2.1 + -4 * q.2.2 = 0} := by
    rintro q ⟨hq, h₀, h₁, h₂, hl, hx⟩
    rw [mem_cone] at hq
    simp only [mem_ofPred_eq]
    linarith [hq.2.2.2.2.1]
  -- 四面体 OQFE と錐体，OPGH の共通部分は平面 5y = 4x + 3y + 4z に含まれる
  -- （OPGH との共通部分は原点だけ）。
  have hd₂ : (cone ∪ T₁) ∩ T₂ ⊆ {q | -4 * q.1 + 2 * q.2.1 + -4 * q.2.2 = 0} := by
    rintro q ⟨hq | ⟨h₀, h₁, h₂, hl, hx⟩, -, -, -, -, hy⟩
    · rw [mem_cone] at hq
      simp only [mem_ofPred_eq]
      linarith [hq.2.2.2.2.2.1]
    · simp only [mem_ofPred_eq]
      linarith
  -- 四面体 ORID と錐体，OPGH，OQFE の共通部分は平面 5z = 4x + 3y + 4z に含まれる
  -- （OPGH，OQFE との共通部分は原点だけ）。
  have hd₃ : (cone ∪ T₁ ∪ T₂) ∩ T₃ ⊆ {q | -4 * q.1 + -3 * q.2.1 + 1 * q.2.2 = 0} := by
    rintro q ⟨(hq | ⟨h₀, h₁, h₂, hl, hx⟩) | ⟨h₀, h₁, h₂, hl, hy⟩, -, -, -, -, hz⟩
    · rw [mem_cone] at hq
      simp only [mem_ofPred_eq]
      linarith [hq.2.2.2.2.2.2]
    · simp only [mem_ofPred_eq]
      linarith
    · simp only [mem_ofPred_eq]
      linarith
  rw [hunion, NyushiMath.volume_union_of_inter_subset_plane ((hc₀.union hc₁).union hc₂) hc₃
      (by norm_num) 0 hd₃,
    NyushiMath.volume_union_of_inter_subset_plane (hc₀.union hc₁) hc₂ (by norm_num) 0 hd₂,
    NyushiMath.volume_union_of_inter_subset_plane hc₀ hc₁ (by norm_num) 0 hd₁]

/-- 錐体の体積は 285/4。 -/
theorem main : (volume cone).toReal = 285 / 4 := by
  -- 375/4 - 15/4 - 15 - 15/4 = 285/4。
  have h := volume_OPQR_eq
  rw [volume_OPQR, volume_OPGH, volume_OQFE, volume_ORID] at h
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
    rw [LinearMap.det_conj, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_fin_three]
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
  rw [hset, NyushiMath.area_between (by positivity) hf.integrableOn_Icc hg.integrableOn_Icc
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

namespace Alt.BaseHeight

open RealInnerProductSpace

/-- 切り口の頂点 G(6, 2, 0)。 -/
def G : EuclideanSpace ℝ (Fin 3) := !₂[6, 2, 0]

/-- 平面 α：点 G(6, 2, 0) を通り，法線ベクトルが n = (4, 3, 4) の平面。 -/
noncomputable def planeα : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' G (ℝ ∙ !₂[4, 3, 4])ᗮ

/-- 切り口（底面）：平面 4x + 3y + 4z = 30 の 0 ≤ x, y, z ≤ 6 の部分。 -/
def base : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 4 * p 0 + 3 * p 1 + 4 * p 2 = 30 ∧ (0 ≤ p 0 ∧ p 0 ≤ 6) ∧ (0 ≤ p 1 ∧ p 1 ≤ 6) ∧
    0 ≤ p 2 ∧ p 2 ≤ 6}

/-- planeα の方程式は 4x + 3y + 4z = 30。 -/
theorem mem_planeα {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ planeα ↔ 4 * p 0 + 3 * p 1 + 4 * p 2 + -30 = 0 := by
  rw [planeα, NyushiMath.mem_mk'_orthogonal_singleton_iff_fin_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, G, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  constructor <;> intro h <;> linarith

/-- 切り口は凸集合。 -/
theorem convex_base : Convex ℝ base := by
  rintro p ⟨hp, ⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩ q ⟨hq, ⟨k₀, k₀'⟩, ⟨k₁, k₁'⟩, k₂, k₂'⟩ a b ha hb hab
  simp only [base, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by linear_combination a * hp + b * hq + 30 * hab, ⟨by positivity, ?_⟩,
    ⟨by positivity, ?_⟩, by positivity, ?_⟩ <;> nlinarith

/-- 切り口は有界閉集合なのでコンパクト。 -/
theorem isCompact_base : IsCompact base := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [base, ofPred_and]
    apply_rules [IsClosed.inter, isClosed_le, isClosed_eq] <;> fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 18)).subset ?_
    rintro p ⟨-, ⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩
    rw [NyushiMath.mem_closedBall_iff_fin_three (by norm_num)]
    simp only [PiLp.zero_apply, sub_zero]
    nlinarith

/-- 錐体は，O と切り口を合わせた集合の凸包（座標を `EuclideanSpace` の点とみる）。 -/
theorem cone_eq : cone = (fun q : Space ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
    convexHull ℝ (insert 0 base) := by
  have hne : base.Nonempty := ⟨!₂[6, 2, 0], by simp [base]; norm_num⟩
  ext q
  rw [mem_preimage, convexHull_insert hne, convex_base.convexHull_eq, convexJoin_singleton_left]
  simp only [cone, crossSection, mem_iUnion, mem_inter_iff, SetLike.mem_coe, mem_α, mem_K,
    exists_prop]
  constructor
  · rintro ⟨P, hP, a, b, ha, hb, hab, rfl⟩
    refine ⟨!₂[P.1, P.2.1, P.2.2], by simpa [base] using hP, a, b, ha, hb, hab, ?_⟩
    ext i
    fin_cases i <;> simp [O]
  · rintro ⟨p, hp, a, b, ha, hb, hab, h⟩
    refine ⟨(p 0, p 1, p 2), by simpa [base] using hp, a, b, ha, hb, hab, ?_⟩
    have h₀ := congrArg (· 0) h
    have h₁ := congrArg (· 1) h
    have h₂ := congrArg (· 2) h
    simp at h₀ h₁ h₂
    simp [O, Prod.ext_iff, h₀, h₁, h₂]

/-- 錐体の高さ：O と平面 4x + 3y + 4z = 30 の距離は 30/√41。 -/
theorem infDist_planeα : Metric.infDist 0 (planeα : Set (EuclideanSpace ℝ (Fin 3))) = 30 / √41 := by
  rw [show (planeα : Set (EuclideanSpace ℝ (Fin 3))) =
      {p | 4 * p 0 + 3 * p 1 + 4 * p 2 + -30 = 0} from ext fun _ ↦ mem_planeα,
    NyushiMath.infDist_plane _ (Or.inl four_ne_zero)]
  norm_num

/-- 切り口の xy 平面への正射影：1辺 6 の正方形 0 ≤ x, y ≤ 6 から，2つの直角三角形
4x + 3y < 6，4x + 3y > 30 の部分を除いたもの（0 ≤ z ≤ 6 は 6 ≤ 4x + 3y ≤ 30 と同値）。 -/
def shadow : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.1 ∧ p.1 ≤ 6) ∧ (0 ≤ p.2 ∧ p.2 ≤ 6) ∧ 6 ≤ 4 * p.1 + 3 * p.2 ∧ 4 * p.1 + 3 * p.2 ≤ 30}

/-- 正射影の面積は 57/2。 -/
theorem area_shadow : (volume shadow).toReal = 57 / 2 := by
  have hset : shadow = {p : ℝ × ℝ | p.1 ∈ Icc 0 6 ∧
      p.2 ∈ Icc ((fun x ↦ max 0 (2 - 4 / 3 * x)) p.1) ((fun x ↦ min 6 (10 - 4 / 3 * x)) p.1)} := by
    ext p
    simp only [shadow, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨h₀, ⟨h₁, h₁'⟩, h₂, h₃⟩
      exact ⟨h₀, ⟨h₁, by linarith⟩, h₁', by linarith⟩
    · rintro ⟨h₀, ⟨h₁, h₂⟩, h₁', h₃⟩
      exact ⟨h₀, ⟨h₁, h₁'⟩, by linarith, by linarith⟩
  have hf : Continuous fun x : ℝ ↦ max 0 (2 - 4 / 3 * x) := by fun_prop
  have hg : Continuous fun x : ℝ ↦ min 6 (10 - 4 / 3 * x) := by fun_prop
  rw [hset, NyushiMath.area_between (by norm_num) hf.integrableOn_Icc hg.integrableOn_Icc
    fun x hx ↦ max_le (le_min (by norm_num) (by linarith [hx.2]))
      (le_min (by linarith [hx.1]) (by linarith)),
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  -- 上の境界は x = 3，下の境界は x = 3/2 で折れる
  have e₁ : ∫ x in (0 : ℝ)..6, min 6 (10 - 4 / 3 * x) = 30 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 3)
      (hg.intervalIntegrable 3 6),
      intervalIntegral.integral_congr (g := fun _ ↦ (6 : ℝ)) fun x hx ↦ ?_,
      intervalIntegral.integral_congr (a := 3) (g := fun x ↦ 10 - 4 / 3 * x) fun x hx ↦ ?_,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id]
    · norm_num
    · rw [uIcc_of_le (by norm_num)] at hx
      exact min_eq_right (by linarith [hx.1])
    · rw [uIcc_of_le (by norm_num)] at hx
      exact min_eq_left (by linarith [hx.2])
  have e₂ : ∫ x in (0 : ℝ)..6, max 0 (2 - 4 / 3 * x) = 3 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (3 / 2))
      (hf.intervalIntegrable (3 / 2) 6),
      intervalIntegral.integral_congr (g := fun x ↦ 2 - 4 / 3 * x) fun x hx ↦ ?_,
      intervalIntegral.integral_congr (a := 3 / 2) (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id]
    · norm_num
    · rw [uIcc_of_le (by norm_num)] at hx
      exact max_eq_left (by linarith [hx.1])
    · rw [uIcc_of_le (by norm_num)] at hx
      exact max_eq_right (by linarith [hx.2])
  rw [e₁, e₂]
  norm_num

/-- 平面 α 上の，xy 平面に平行な単位ベクトル e₁ = (1/5)(3, -4, 0)。 -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 3) := !₂[3 / 5, -4 / 5, 0]

/-- 平面 α 上の，e₁ に垂直な単位ベクトル e₂ = (1/(5√41))(16, 12, -25)。 -/
noncomputable def e₂ : EuclideanSpace ℝ (Fin 3) :=
  !₂[16 / 5 * (√41)⁻¹, 12 / 5 * (√41)⁻¹, -5 * (√41)⁻¹]

/-- (1/√41)² = 1/41。 -/
theorem inv_sqrt_sq : (√41)⁻¹ ^ 2 = (1 / 41 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- e₁，e₂ は互いに垂直な単位ベクトル。 -/
theorem orthonormal_e : Orthonormal ℝ ![e₁, e₂] := by
  have h := inv_sqrt_sq
  have h₁ : ⟪e₁, e₁⟫ = 1 := by
    rw [NyushiMath.inner_eq_fin_three]
    simp [e₁]
    norm_num
  have h₂ : ⟪e₂, e₂⟫ = 1 := by
    rw [NyushiMath.inner_eq_fin_three]
    simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 41 * h
  have h₁₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [NyushiMath.inner_eq_fin_three]
    simp only [e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h₁, h₂, h₁₂, real_inner_comm e₁, -inner_self_eq_norm_sq_to_K]

/-- xy 平面への正射影を平面 α 上の座標 (u, v)（点 G + u e₁ + v e₂）で表したときの1次変換
(u, v) ↦ ((3u + (16/√41)v)/5, (-4u + (12/√41)v)/5)。 -/
noncomputable def proj : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![3 / 5, 16 / 5 * (√41)⁻¹; -4 / 5, 12 / 5 * (√41)⁻¹]

/-- 正射影で面積は cos φ = 4/√41 倍になる（φ は平面 α と xy 平面のなす角。e₁ 方向の長さは変わらず，
e₂ 方向の長さは 20/(5√41) = 4/√41 倍になる）。 -/
theorem det_proj : LinearMap.det proj = 4 * (√41)⁻¹ := by
  rw [proj, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- 平面 α 上の点 G + u e₁ + v e₂ が切り口に属することは，その正射影が `shadow` に属することと同値。 -/
theorem mem_base_iff (w : ℝ × ℝ) :
    G + w.1 • e₁ + w.2 • e₂ ∈ base ↔ proj w + (6, 2) ∈ shadow := by
  rw [proj, Matrix.toLin_finTwoProd_apply]
  simp only [G, base, shadow, e₁, e₂, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Prod.mk_add_mk]
  constructor
  · rintro ⟨h, ⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, h₂, h₂'⟩
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

open MeasureTheory in
/-- 切り口の面積は (57/2)/(4/√41) = 57√41/8。 -/
theorem area_base : (μHE[2] base).toReal = 57 * √41 / 8 := by
  have hs : √41 ≠ 0 := by positivity
  have hsub : base ⊆ (AffineSubspace.mk' G (Submodule.span ℝ {e₁, e₂}) :
      Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro p ⟨hp, -⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_pair]
    refine ⟨3 / 5 * (p 0 - 6) - 4 / 5 * (p 1 - 2), -(√41 / 5) * p 2, ?_⟩
    ext i
    fin_cases i <;> simp [G, e₁, e₂] <;> field_simp <;> linarith
  have hset : {w : ℝ × ℝ | G + w.1 • e₁ + w.2 • e₂ ∈ base} =
      proj ⁻¹' ((fun q ↦ q + (6, 2)) ⁻¹' shadow) := ext mem_base_iff
  rw [NyushiMath.euclideanHausdorffMeasure_two_eq_volume_coord orthonormal_e hsub, hset,
    Measure.addHaar_preimage_linearMap _ (by rw [det_proj]; positivity),
    measure_preimage_add_right, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    area_shadow, det_proj, abs_of_pos (by positivity)]
  field_simp
  norm_num

/-- 別解（底面積と高さ）：錐体の体積は (1/3)·(57√41/8)·(30/√41) = 285/4。 -/
theorem main : (volume cone).toReal = 285 / 4 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hfin : Module.finrank ℝ planeα.direction = 2 := by
    rw [planeα, AffineSubspace.direction_mk', Submodule.finrank_orthogonal_span_singleton (n := 2)]
    intro h0
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  have hsub : base ⊆ (planeα : Set (EuclideanSpace ℝ (Fin 3))) := fun p hp ↦
    mem_planeα.2 (by linarith [hp.1])
  rw [cone_eq, NyushiMath.volume_preimage_toLp_fin_three,
    NyushiMath.volume_convexHull_insert_eq_area_mul_infDist
      (by rw [convex_base.convexHull_eq]; exact isCompact_base) hfin hsub,
    convex_base.convexHull_eq, area_base, infDist_planeα]
  have hs : √41 ≠ 0 := by positivity
  field_simp
  norm_num

end Alt.BaseHeight

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem04
