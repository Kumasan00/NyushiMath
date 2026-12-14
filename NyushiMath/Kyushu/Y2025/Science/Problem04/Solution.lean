module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Triangle

/-!
# 九州大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Science.Problem04

open EuclideanGeometry MeasureTheory Metric Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 4点は中心 O から見て反時計回りに A，B，C，D の順に並ぶ：偏角（x 軸の正の向きから
反時計回りに測った角）a < b < c < d < a + 2π をもつ。 -/
def CCWOrder (O A B C D : Plane) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a + 2 * π ∧
    A - O = !₂[cos a, sin a] ∧ B - O = !₂[cos b, sin b] ∧
    C - O = !₂[cos c, sin c] ∧ D - O = !₂[cos d, sin d]

/-- 中心 O，半径 1 の円周上に反時計回りに点 A，B，C，D を順にとり，線分 AD は直径
（O は AD の中点）で，AC = CD，AB = BC が成り立つ。 -/
def Setting (O A B C D : Plane) : Prop :=
  A ∈ sphere O 1 ∧ B ∈ sphere O 1 ∧ C ∈ sphere O 1 ∧ D ∈ sphere O 1 ∧
    CCWOrder O A B C D ∧ midpoint ℝ A D = O ∧ dist A C = dist C D ∧ dist A B = dist B C

/-- 中心 O から見た偏角が s の単位円周上の点 P の座標は (O₁ + cos s, O₂ + sin s)。 -/
theorem coord_of_sub_eq {O P : Plane} {s : ℝ} (hP : P - O = !₂[cos s, sin s]) :
    P 0 = O 0 + cos s ∧ P 1 = O 1 + sin s := by
  have h0 := congrArg (fun v : Plane ↦ v 0) hP
  have h1 := congrArg (fun v : Plane ↦ v 1) hP
  simp at h0 h1
  constructor <;> linarith

/-- 中心 O から見た偏角が s，t の単位円周上の2点 P，Q について PQ² = 2 - 2cos(s - t)。 -/
theorem dist_sq_eq {O P Q : Plane} {s t : ℝ} (hP : P - O = !₂[cos s, sin s])
    (hQ : Q - O = !₂[cos t, sin t]) : dist P Q ^ 2 = 2 - 2 * cos (s - t) := by
  obtain ⟨hP0, hP1⟩ := coord_of_sub_eq hP
  obtain ⟨hQ0, hQ1⟩ := coord_of_sub_eq hQ
  rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, cos_sub]
  change (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = _
  rw [hP0, hP1, hQ0, hQ1]
  nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t]

/-- AD は直径なので，D の偏角は d = a + π。 -/
theorem eq_add_pi {O A D : Plane} {a d : ℝ} (had : a < d) (hda : d < a + 2 * π)
    (hA : A - O = !₂[cos a, sin a]) (hD : D - O = !₂[cos d, sin d])
    (hm : midpoint ℝ A D = O) : d = a + π := by
  -- O が AD の中点なので OD→ = -OA→。
  have hDA : D - O = -(A - O) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv] at hm
    rw [← hm]
    module
  obtain ⟨hA0, hA1⟩ := coord_of_sub_eq hA
  obtain ⟨hD0, hD1⟩ := coord_of_sub_eq hD
  have h0 := congrArg (fun v : Plane ↦ v 0) hDA
  have h1 := congrArg (fun v : Plane ↦ v 1) hDA
  simp only [PiLp.sub_apply, PiLp.neg_apply] at h0 h1
  -- cos(d - (a + π)) = 1 で，-π < d - (a + π) < π。
  have hcos : cos (d - (a + π)) = 1 := by
    have hc : cos d = -cos a := by linarith
    have hs : sin d = -sin a := by linarith
    rw [cos_sub, cos_add_pi, sin_add_pi, hc, hs]
    nlinarith [sin_sq_add_cos_sq a]
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).1 hcos
  linarith

/-- AC = CD なので，C の偏角は c = a + π/2（C は弧 AD の中点）。 -/
theorem eq_add_pi_div_two {O A C D : Plane} {a c : ℝ} (hac : a < c) (hca : c < a + π)
    (hA : A - O = !₂[cos a, sin a]) (hC : C - O = !₂[cos c, sin c])
    (hD : D - O = !₂[cos (a + π), sin (a + π)]) (h : dist A C = dist C D) : c = a + π / 2 := by
  have h1 := dist_sq_eq hA hC
  have h2 := dist_sq_eq hC hD
  rw [h] at h1
  rw [show c - (a + π) = (c - a) - π by ring, cos_sub_pi, ← cos_neg,
    show -(c - a) = a - c by ring] at h2
  -- 2 - 2cos(c - a) = 2 + 2cos(c - a) より cos(c - a) = 0 で，0 < c - a < π。
  have hcos : cos (c - a) = cos (π / 2) := by
    rw [cos_pi_div_two, ← cos_neg, show -(c - a) = a - c by ring]
    linarith
  have := injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcos
  linarith

/-- AB = BC なので，B の偏角は b = a + π/4（B は弧 AC の中点）。 -/
theorem eq_add_pi_div_four {O A B C : Plane} {a b : ℝ} (hab : a < b) (hbc : b < a + π / 2)
    (hA : A - O = !₂[cos a, sin a]) (hB : B - O = !₂[cos b, sin b])
    (hC : C - O = !₂[cos (a + π / 2), sin (a + π / 2)]) (h : dist A B = dist B C) :
    b = a + π / 4 := by
  have h1 := dist_sq_eq hA hB
  have h2 := dist_sq_eq hB hC
  rw [h] at h1
  -- cos(b - a) = cos(c - b) で，b - a，c - b はともに 0 と π の間。
  have hcos : cos (b - a) = cos (a + π / 2 - b) := by
    rw [← cos_neg, show -(b - a) = a - b by ring, ← cos_neg (a + π / 2 - b),
      show -(a + π / 2 - b) = b - (a + π / 2) by ring]
    linarith
  have := injOn_cos ⟨by linarith, by linarith [pi_pos]⟩ ⟨by linarith, by linarith [pi_pos]⟩ hcos
  linarith

/-- A の偏角を a とすると，B，C，D の偏角はそれぞれ a + π/4，a + π/2，a + π。 -/
theorem exists_angles {O A B C D : Plane} (h : Setting O A B C D) :
    ∃ a : ℝ, A - O = !₂[cos a, sin a] ∧ B - O = !₂[cos (a + π / 4), sin (a + π / 4)] ∧
      C - O = !₂[cos (a + π / 2), sin (a + π / 2)] ∧ D - O = !₂[cos (a + π), sin (a + π)] := by
  obtain ⟨-, -, -, -, ⟨a, b, c, d, hab, hbc, hcd, hda, hA, hB, hC, hD⟩, hm, hACD, hABC⟩ := h
  have hd := eq_add_pi (by linarith) hda hA hD hm
  rw [hd] at hD
  have hc := eq_add_pi_div_two (by linarith) (by linarith) hA hC hD hACD
  rw [hc] at hC
  have hb := eq_add_pi_div_four hab (by linarith) hA hB hC hABC
  rw [hb] at hB
  exact ⟨a, hA, hB, hC, hD⟩

/-- AC = √2（中心角 π/2）。 -/
theorem dist_A_C {O A B C D : Plane} (h : Setting O A B C D) : dist A C = √2 := by
  obtain ⟨a, hA, -, hC, -⟩ := exists_angles h
  have h1 := dist_sq_eq hA hC
  rw [show a - (a + π / 2) = -(π / 2) by ring, cos_neg, cos_pi_div_two] at h1
  rw [← sqrt_sq dist_nonneg, h1]
  norm_num

/-- BC² = AB² = 2 - √2（中心角 π/4）。 -/
theorem dist_sq_A_B_and_B_C {O A B C D : Plane} (h : Setting O A B C D) :
    dist A B ^ 2 = 2 - √2 ∧ dist B C ^ 2 = 2 - √2 := by
  obtain ⟨a, hA, hB, hC, -⟩ := exists_angles h
  have h1 := dist_sq_eq hA hB
  have h2 := dist_sq_eq hB hC
  rw [show a - (a + π / 4) = -(π / 4) by ring, cos_neg, cos_pi_div_four] at h1
  rw [show a + π / 4 - (a + π / 2) = -(π / 4) by ring, cos_neg, cos_pi_div_four] at h2
  constructor <;> linarith

/-- 問題の条件をみたす点 O，A，B，C，D が存在する。 -/
theorem exists_setting : ∃ O A B C D : Plane, Setting O A B C D := by
  -- O を原点，A，B，C，D の偏角を 0，π/4，π/2，π とする。
  have hO (s : ℝ) : !₂[cos s, sin s] - 0 = !₂[cos s, sin s] := sub_zero _
  have hS (s : ℝ) : !₂[cos s, sin s] ∈ sphere (0 : Plane) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  refine ⟨0, !₂[cos 0, sin 0], !₂[cos (π / 4), sin (π / 4)], !₂[cos (π / 2), sin (π / 2)],
    !₂[cos π, sin π], hS _, hS _, hS _, hS _,
    ⟨0, π / 4, π / 2, π, by linarith [pi_pos], by linarith [pi_pos], by linarith [pi_pos],
      by linarith [pi_pos], hO _, hO _, hO _, hO _⟩, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [midpoint_eq_smul_add]
  · rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq (hO _) (hO _),
      dist_sq_eq (hO _) (hO _)]
    ring_nf
  · rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq (hO _) (hO _),
      dist_sq_eq (hO _) (hO _)]
    ring_nf

/-- 線分 AC と線分 BD は交わる（(3) の交点 E が存在する）。 -/
theorem exists_inter {O A B C D : Plane} (h : Setting O A B C D) :
    ∃ E, E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : 1 < √2 := one_lt_sqrt_two
  have h2 : √2 < 3 / 2 := by nlinarith
  obtain ⟨a, hA, hB, hC, hD⟩ := exists_angles h
  obtain ⟨hA0, hA1⟩ := coord_of_sub_eq hA
  obtain ⟨hB0, hB1⟩ := coord_of_sub_eq hB
  obtain ⟨hC0, hC1⟩ := coord_of_sub_eq hC
  obtain ⟨hD0, hD1⟩ := coord_of_sub_eq hD
  rw [cos_add, cos_pi_div_four, sin_pi_div_four] at hB0
  rw [sin_add, cos_pi_div_four, sin_pi_div_four] at hB1
  rw [cos_add_pi_div_two] at hC0
  rw [sin_add_pi_div_two] at hC1
  rw [cos_add_pi] at hD0
  rw [sin_add_pi] at hD1
  -- E = (√2 - 1)A + (2 - √2)C = (2√2 - 2)B + (3 - 2√2)D。
  refine ⟨(√2 - 1) • A + (2 - √2) • C, ⟨√2 - 1, 2 - √2, by linarith, by linarith, by ring, rfl⟩,
    ⟨2 * √2 - 2, 3 - 2 * √2, by linarith, by linarith, by ring, ?_⟩⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hA0, hB0, hC0, hD0]
    linear_combination (cos a - sin a) * hr
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hA1, hB1, hC1, hD1]
    linear_combination (sin a + cos a) * hr

/-- 中心角 ∠AOB = π/4（余弦定理 AB² = OA² + OB² - 2 OA · OB cos∠AOB から）。 -/
theorem angle_A_O_B {O A B C D : Plane} (h : Setting O A B C D) : ∠ A O B = π / 4 := by
  have hAO : dist A O = 1 := h.1
  have hBO : dist B O = 1 := h.2.1
  have hAB := (dist_sq_A_B_and_B_C h).1
  have hlaw := law_cos A O B
  rw [hAO, hBO, ← sq, hAB] at hlaw
  have hcos : cos (∠ A O B) = cos (π / 4) := by
    rw [cos_pi_div_four]
    linarith
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcos

/-- AB = BC より △ABC は二等辺三角形で ∠BAC = ∠BCA なので，2∠ACB = π - ∠ABC ≤ π。 -/
theorem two_mul_angle_A_C_B_le_pi {O A B C D : Plane} (h : Setting O A B C D) :
    2 * ∠ A C B ≤ π := by
  have hAC := dist_A_C h
  have hAC0 : C ≠ A := fun h' ↦ by
    rw [h', dist_self] at hAC
    exact absurd hAC.symm (by positivity)
  have hAB : dist A B = dist B C := h.2.2.2.2.2.2.2
  have hiso : ∠ B A C = ∠ B C A := angle_eq_angle_of_dist_eq (by rw [dist_comm, hAB])
  have hsum := angle_add_angle_add_angle_eq_pi B hAC0
  rw [hiso, angle_comm B C A] at hsum
  linarith [angle_nonneg C B A]

/-- (1) ∠ACB = π/8（22.5°）。 -/
theorem part1 {O A B C D : Plane} (h : Setting O A B C D) : ∠ A C B = π / 8 := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hAC0 : C ≠ A := fun h' ↦ by
    have hAC := dist_A_C h
    rw [h', dist_self] at hAC
    exact absurd hAC.symm (by positivity)
  have hBC0 : C ≠ B := fun h' ↦ by
    have hlt : 0 < 2 - √2 := by nlinarith [sqrt_nonneg 2, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hBC := (dist_sq_A_B_and_B_C h).2
    rw [h', dist_self] at hBC
    linarith
  -- 円周角の定理：2∠ACB ≤ π なので ∠AOB = 2∠ACB。
  have hc := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi
    (s := ⟨O, 1⟩) (p₁ := A) (p₂ := C) (p₃ := B) h.1 h.2.2.1 h.2.1 hAC0 hBC0
    (two_mul_angle_A_C_B_le_pi h)
  have hO := angle_A_O_B h
  change ∠ A O B = _ at hc
  linarith

/-- (2) BC = √(2 - √2)。 -/
theorem part2 {O A B C D : Plane} (h : Setting O A B C D) : dist B C = √(2 - √2) := by
  rw [← sqrt_sq dist_nonneg, (dist_sq_A_B_and_B_C h).2]

/-- AD = 2，CD = √2，BD² = 2 + √2。 -/
theorem dists_D {O A B C D : Plane} (h : Setting O A B C D) :
    dist A D = 2 ∧ dist C D = √2 ∧ dist B D ^ 2 = 2 + √2 := by
  obtain ⟨a, hA, hB, hC, hD⟩ := exists_angles h
  have h1 := dist_sq_eq hA hD
  have h2 := dist_sq_eq hC hD
  have h3 := dist_sq_eq hB hD
  rw [show a - (a + π) = -π by ring, cos_neg, cos_pi] at h1
  rw [show a + π / 2 - (a + π) = π / 2 - π by ring, cos_sub_pi, cos_pi_div_two] at h2
  rw [show a + π / 4 - (a + π) = π / 4 - π by ring, cos_sub_pi, cos_pi_div_four] at h3
  refine ⟨?_, ?_, by linarith⟩
  · rw [← sqrt_sq dist_nonneg, h1, show (2 : ℝ) - 2 * -1 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  · rw [← sqrt_sq dist_nonneg, h2]
    norm_num

/-- 中心角 ∠BOC = π/4（余弦定理 BC² = OB² + OC² - 2 OB · OC cos∠BOC から）。 -/
theorem angle_B_O_C {O A B C D : Plane} (h : Setting O A B C D) : ∠ B O C = π / 4 := by
  have hBO : dist B O = 1 := h.2.1
  have hCO : dist C O = 1 := h.2.2.1
  have hBC := (dist_sq_A_B_and_B_C h).2
  have hlaw := law_cos B O C
  rw [hBO, hCO, ← sq, hBC] at hlaw
  have hcos : cos (∠ B O C) = cos (π / 4) := by
    rw [cos_pi_div_four]
    linarith
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcos

/-- PX² + PY² ≥ XY² ならば ∠XPY は鈍角でない（余弦定理）。 -/
theorem two_mul_angle_le_pi {X P Y : Plane} (hX : X ≠ P) (hY : Y ≠ P)
    (h : dist X Y ^ 2 ≤ dist X P ^ 2 + dist Y P ^ 2) : 2 * ∠ X P Y ≤ π := by
  have hlaw := law_cos X P Y
  have hXP : 0 < dist X P := dist_pos.2 hX
  have hYP : 0 < dist Y P := dist_pos.2 hY
  by_contra hlt
  have hcos := cos_neg_of_pi_div_two_lt_of_lt (x := ∠ X P Y) (by linarith)
    (by linarith [angle_le_pi X P Y, pi_pos])
  nlinarith [mul_pos (mul_pos hXP hYP) (neg_pos.2 hcos)]

/-- 円周角の定理より ∠ADB = ∠BDC = π/8（弧 AB，弧 BC に対する中心角はともに π/4）。
すなわち DB は ∠ADC を2等分する。 -/
theorem angle_A_D_B_and_B_D_C {O A B C D : Plane} (h : Setting O A B C D) :
    ∠ A D B = π / 8 ∧ ∠ B D C = π / 8 := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlt : 0 < 2 - √2 := by nlinarith [sqrt_nonneg 2]
  obtain ⟨hAD, hCD, hBD⟩ := dists_D h
  obtain ⟨hAB, hBC⟩ := dist_sq_A_B_and_B_C h
  have hDA : D ≠ A := fun h' ↦ by rw [h', dist_self] at hAD; norm_num at hAD
  have hDC : D ≠ C := fun h' ↦ by
    rw [h', dist_self] at hCD
    exact absurd hCD.symm (by positivity)
  have hDB : D ≠ B := fun h' ↦ by
    rw [h', dist_self] at hBD
    nlinarith [sqrt_nonneg 2]
  have h1 := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi
    (s := ⟨O, 1⟩) (p₁ := A) (p₂ := D) (p₃ := B) h.1 h.2.2.2.1 h.2.1 hDA hDB
    (two_mul_angle_le_pi hDA.symm hDB.symm (by
      rw [hAB, hAD, hBD]
      nlinarith [sqrt_nonneg 2]))
  have h2 := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi
    (s := ⟨O, 1⟩) (p₁ := B) (p₂ := D) (p₃ := C) h.2.1 h.2.2.2.1 h.2.2.1 hDB hDC
    (two_mul_angle_le_pi hDB.symm hDC.symm (by
      rw [hBC, hCD, hBD]
      nlinarith [sqrt_nonneg 2]))
  change ∠ A O B = _ at h1
  change ∠ B O C = _ at h2
  rw [angle_A_O_B h] at h1
  rw [angle_B_O_C h] at h2
  constructor <;> linarith

/-- 角の二等分線の定理：E が線分 AC 上（両端を除く）にあり，DE が ∠ADC を2等分するならば
AE : EC = DA : DC。△DAE，△DCE の面積を2通りに表して示す。 -/
theorem angle_bisector {A C D E : Plane} (hE : Sbtw ℝ A E C) (hθ : ∠ A D E = ∠ E D C)
    (hDA : D ≠ A) (hDE : D ≠ E) (hsin : sin (∠ A D E) ≠ 0) :
    dist A E * dist D C = dist E C * dist D A := by
  have hS₁ : ({D, A, E} : Set Plane) = {E, A, D} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hS₂ : ({D, C, E} : Set Plane) = {E, C, D} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h₁ := NyushiMath.area_triangle_sin D A E
  have h₂ := NyushiMath.area_triangle_sin D C E
  rw [hS₁, NyushiMath.area_triangle_sin] at h₁
  rw [hS₂, NyushiMath.area_triangle_sin] at h₂
  -- ∠AED + ∠DEC = π なので sin∠AED = sin∠CED。
  have hpi := angle_add_angle_eq_pi_of_angle_eq_pi D hE.angle₁₂₃_eq_pi
  have hsin' : sin (∠ C E D) = sin (∠ A E D) := by
    rw [angle_comm C E D, show ∠ D E C = π - ∠ D E A by linarith, sin_pi_sub, angle_comm]
  rw [hsin', angle_comm C D E, ← hθ] at h₂
  set X := dist D E * sin (∠ A D E)
  set Y := dist E D * sin (∠ A E D)
  have e₁ : dist D A * X = dist E A * Y := by linarith
  have e₂ : dist D C * X = dist E C * Y := by linarith
  have hX : dist D A * X ≠ 0 :=
    mul_ne_zero (dist_ne_zero.2 hDA) (mul_ne_zero (dist_ne_zero.2 hDE) hsin)
  have hY : Y ≠ 0 := fun hY ↦ hX (by rw [e₁, hY, mul_zero])
  have : (dist E A * dist D C - dist E C * dist D A) * Y = 0 := by
    linear_combination dist D A * e₂ - dist D C * e₁
  rw [dist_comm A E]
  linarith [(mul_eq_zero.1 this).resolve_right hY]

/-- E が線分 BD 上にあり E ≠ D ならば，DE→ は DB→ の正の数倍。 -/
theorem exists_pos_smul_of_mem_segment {B D E : Plane} (hE : E ∈ segment ℝ B D) (hED : E ≠ D) :
    ∃ p : ℝ, 0 < p ∧ E - D = p • (B - D) := by
  obtain ⟨p, q, hp, -, hpq, rfl⟩ := hE
  refine ⟨p, lt_of_le_of_ne hp fun hp0 ↦ hED ?_, ?_⟩
  · rw [← hp0, zero_smul, zero_add, show q = 1 by linarith, one_smul]
  · rw [show q = 1 - p by linarith]
    module

/-- 角の二等分線の定理より AE : EC = DA : DC = √2 : 1 なので CE = 2 - √2。 -/
theorem dist_C_E {O A B C D E : Plane} (h : Setting O A B C D)
    (hE : E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D) : dist C E = 2 - √2 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  obtain ⟨hAD, hCD, -⟩ := dists_D h
  obtain ⟨hADB, hBDC⟩ := angle_A_D_B_and_B_D_C h
  have hAC := dist_A_C h
  have hDA : D ≠ A := fun h' ↦ by rw [h', dist_self] at hAD; norm_num at hAD
  -- E ≠ D：D が線分 AC 上なら AD + DC = AC となり矛盾。
  have hED : E ≠ D := by
    rintro rfl
    have := dist_add_dist_of_mem_segment hE.1
    rw [hAD, dist_comm, hCD, hAC] at this
    linarith
  -- DE は ∠ADC を2等分する：∠ADE = ∠ADB = π/8，∠EDC = ∠BDC = π/8。
  obtain ⟨p, hp, hDE⟩ := exists_pos_smul_of_mem_segment hE.2 hED
  have h₁ : ∠ A D E = π / 8 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hDE,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hp, ← vsub_eq_sub, ← vsub_eq_sub,
      ← EuclideanGeometry.angle, hADB]
  have h₂ : ∠ E D C = π / 8 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hDE,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hp, ← vsub_eq_sub, ← vsub_eq_sub,
      ← EuclideanGeometry.angle, hBDC]
  have hsin : sin (π / 8) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [pi_pos])).ne'
  -- E は A，C と異なる（∠ADE，∠EDC は 0 でない）。
  have hEA : E ≠ A := by
    rintro rfl
    rw [angle_self_of_ne hDA.symm] at h₁
    linarith [pi_pos]
  have hEC : E ≠ C := by
    rintro rfl
    rw [angle_self_of_ne hED] at h₂
    linarith [pi_pos]
  have hsbtw : Sbtw ℝ A E C := ⟨mem_segment_iff_wbtw.1 hE.1, hEA, hEC⟩
  have hbis := angle_bisector hsbtw (h₁.trans h₂.symm) hDA hED.symm (h₁ ▸ hsin)
  have hsum := dist_add_dist_of_mem_segment hE.1
  rw [dist_comm D C, hCD, dist_comm D A, hAD] at hbis
  rw [hAC] at hsum
  rw [dist_comm]
  -- √2 AE = 2 EC，AE + EC = √2 より EC(2 + √2) = 2。
  have hk : (dist E C - (2 - √2)) * (2 + √2) = 0 := by
    linear_combination √2 * hsum - hbis + 2 * hr
  have := (mul_eq_zero.1 hk).resolve_right (by positivity)
  linarith

/-- (3) 線分 AC と線分 BD の交点を E とすると，三角形 BCE の面積は (3 - 2√2)/2。 -/
theorem part3 {O A B C D E : Plane} (h : Setting O A B C D)
    (hE : E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D) :
    (volume (convexHull ℝ {B, C, E})).toReal = (3 - 2 * √2) / 2 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlt : 0 < 2 - √2 := by nlinarith [sqrt_nonneg 2]
  have hCE := dist_C_E h hE
  have hEC : E ≠ C := fun h' ↦ by
    rw [h', dist_self] at hCE
    linarith
  -- E は線分 CA 上にあるので ∠BCE = ∠BCA = π/8。
  obtain ⟨p, hp, hCE'⟩ := exists_pos_smul_of_mem_segment hE.1 hEC
  have hangle : ∠ B C E = π / 8 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hCE',
      InnerProductGeometry.angle_smul_right_of_pos _ _ hp, ← vsub_eq_sub, ← vsub_eq_sub,
      ← EuclideanGeometry.angle, angle_comm, part1 h]
  -- △BCE = ½ CB · CE sin∠BCE。
  rw [Set.insert_comm, NyushiMath.area_triangle_sin, dist_comm, part2 h, hCE, hangle,
    sin_pi_div_eight]
  linear_combination (2 - √2) / 4 * sq_sqrt hlt.le + 1 / 4 * hr

namespace Alt.LawOfCosines

/-- (1) 別解（余弦定理）：∠ACB = π/8（22.5°）。余弦定理で cos∠ACB = cos(π/8) を示す。 -/
theorem part1 {O A B C D : Plane} (h : Setting O A B C D) : ∠ A C B = π / 8 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlt : 0 < 2 - √2 := by nlinarith [sqrt_nonneg 2]
  obtain ⟨hAB, hBC⟩ := dist_sq_A_B_and_B_C h
  have hAC := dist_A_C h
  have hBC' : dist B C = √(2 - √2) := by rw [← sqrt_sq dist_nonneg, hBC]
  -- 余弦定理：AB² = CA² + CB² - 2 CA · CB cos∠ACB より √2 · √(2 - √2) cos∠ACB = 1。
  have hlaw := law_cos A C B
  rw [hAC, hBC'] at hlaw
  have hk : 0 < √2 * √(2 - √2) := by positivity
  have hcos : √2 * √(2 - √2) * cos (∠ A C B) = 1 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sq_sqrt hlt.le]
  -- cos(π/8) = √(2 + √2)/2 も √2 · √(2 - √2) cos(π/8) = 1 をみたす。
  have hcos8 : √2 * √(2 - √2) * cos (π / 8) = 1 := by
    have hm : √(2 - √2) * √(2 + √2) = √2 := by
      rw [← sqrt_mul hlt.le]
      congr 1
      linear_combination -hr
    rw [cos_pi_div_eight, show √2 * √(2 - √2) * (√(2 + √2) / 2) =
      √2 * (√(2 - √2) * √(2 + √2)) / 2 by ring, hm, mul_self_sqrt (by norm_num)]
    norm_num
  have heq : cos (∠ A C B) = cos (π / 8) :=
    mul_left_cancel₀ hk.ne' (hcos.trans hcos8.symm)
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ heq

end Alt.LawOfCosines

namespace Alt.CyclicQuadrilateral

/-- 円周角：中心 O の単位円周上の点 P，Q，R の偏角 p，q，r が p < q < r < p + 2π をみたす
（P から反時計回りに Q，R の順に並ぶ）とき，∠PQR = π - (r - p)/2。 -/
theorem angle_eq_pi_sub {O P Q R : Plane} {p q r : ℝ} (hpq : p < q) (hqr : q < r)
    (hrp : r < p + 2 * π) (hP : P - O = !₂[cos p, sin p]) (hQ : Q - O = !₂[cos q, sin q])
    (hR : R - O = !₂[cos r, sin r]) : ∠ P Q R = π - (r - p) / 2 := by
  -- p = q - 2x，r = q + 2y（0 < x，0 < y，x + y < π）とおく。
  obtain ⟨x, rfl⟩ : ∃ x, p = q - 2 * x := ⟨(q - p) / 2, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, r = q + 2 * y := ⟨(r - q) / 2, by ring⟩
  have hx : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- QP = 2sin x，QR = 2sin y。
  have hQP : dist Q P = 2 * sin x := by
    rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, dist_sq_eq hQ hP,
      show q - (q - 2 * x) = 2 * x by ring, cos_two_mul]
    linear_combination -4 * sin_sq_add_cos_sq x
  have hQR : dist Q R = 2 * sin y := by
    rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, dist_sq_eq hQ hR,
      show q - (q + 2 * y) = -(2 * y) by ring, cos_neg, cos_two_mul]
    linear_combination -4 * sin_sq_add_cos_sq y
  -- QP · QR cos∠PQR = QP→ · QR→ = -4 sin x sin y cos(x + y)。
  have hcos := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two Q P R
  obtain ⟨hP0, hP1⟩ := coord_of_sub_eq hP
  obtain ⟨hQ0, hQ1⟩ := coord_of_sub_eq hQ
  obtain ⟨hR0, hR1⟩ := coord_of_sub_eq hR
  rw [hQP, hQR, hP0, hP1, hQ0, hQ1, hR0, hR1] at hcos
  have hinner : (O 0 + cos (q - 2 * x) - (O 0 + cos q)) * (O 0 + cos (q + 2 * y) - (O 0 + cos q)) +
      (O 1 + sin (q - 2 * x) - (O 1 + sin q)) * (O 1 + sin (q + 2 * y) - (O 1 + sin q)) =
      cos (π - (x + y)) * (2 * sin x * (2 * sin y)) := by
    rw [cos_pi_sub, cos_sub, sin_sub, cos_add q, sin_add q, cos_two_mul, sin_two_mul,
      cos_two_mul, sin_two_mul, cos_add x]
    linear_combination
      (4 * (1 - cos x ^ 2) * (1 - cos y ^ 2) - 4 * sin x * sin y * cos x * cos y) *
        sin_sq_add_cos_sq q + (-2 * sin y ^ 2 - 2 + 2 * cos y ^ 2) * sin_sq_add_cos_sq x +
      (-2 + 2 * cos x ^ 2 - 2 * sin x ^ 2) * sin_sq_add_cos_sq y
  have heq : cos (∠ P Q R) = cos (π - (x + y)) :=
    mul_right_cancel₀ (by positivity) (hcos.trans hinner)
  rw [show π - (q + 2 * y - (q - 2 * x)) / 2 = π - (x + y) by ring]
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by linarith, by linarith⟩ heq

/-- 円に内接する四角形の対角の和は π：中心 O の単位円周上に反時計回りに A，B，C，D が並ぶとき，
∠ABC + ∠CDA = π。受験では証明なしに使う事実で，ここでは偏角の計算（`angle_eq_pi_sub`）で示す。 -/
theorem angle_add_angle_eq_pi {O A B C D : Plane} (h : CCWOrder O A B C D) :
    ∠ A B C + ∠ C D A = π := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hA, hB, hC, hD⟩ := h
  -- A の偏角を a + 2π ととり直す。
  have hA' : A - O = !₂[cos (a + 2 * π), sin (a + 2 * π)] := by
    rw [cos_add_two_pi, sin_add_two_pi]
    exact hA
  rw [angle_eq_pi_sub hab hbc (by linarith) hA hB hC,
    angle_eq_pi_sub hcd hda (by linarith) hC hD hA']
  ring

/-- AD は直径なので ∠ACD = π/2（直径に対する円周角）で，AC = CD より △ACD は直角二等辺三角形。
よって ∠CDA = π/4。 -/
theorem angle_C_D_A {O A B C D : Plane} (h : Setting O A B C D) : ∠ C D A = π / 4 := by
  have hAC := dist_A_C h
  have hCA : C ≠ A := fun h' ↦ by
    rw [h', dist_self] at hAC
    exact absurd hAC.symm (by positivity)
  have hACD : ∠ A C D = π / 2 :=
    (Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter (s := ⟨O, 1⟩)
      ⟨h.1, h.2.2.2.2.2.1⟩).2 h.2.2.1
  have hiso : ∠ C A D = ∠ C D A := angle_eq_angle_of_dist_eq (by
    rw [dist_comm C A]
    exact h.2.2.2.2.2.2.1)
  have hsum := angle_add_angle_add_angle_eq_pi D hCA
  rw [angle_comm D A C, hiso, hACD] at hsum
  linarith

/-- 円に内接する四角形 ABCD の対角の和は π なので，∠ABC = π - ∠CDA = 3π/4。 -/
theorem angle_A_B_C {O A B C D : Plane} (h : Setting O A B C D) : ∠ A B C = 3 * π / 4 := by
  linarith [angle_add_angle_eq_pi h.2.2.2.2.1, angle_C_D_A h]

/-- (1) 別解（円に内接する四角形）：∠ACB = π/8（22.5°）。対角の和から ∠ABC = 3π/4 で，
△ABC は AB = BC の二等辺三角形。 -/
theorem part1 {O A B C D : Plane} (h : Setting O A B C D) : ∠ A C B = π / 8 := by
  have hAC := dist_A_C h
  have hCA : C ≠ A := fun h' ↦ by
    rw [h', dist_self] at hAC
    exact absurd hAC.symm (by positivity)
  -- 底角 ∠BAC = ∠BCA。
  have hiso : ∠ B A C = ∠ B C A := angle_eq_angle_of_dist_eq (by
    rw [dist_comm B A]
    exact h.2.2.2.2.2.2.2)
  have hsum := angle_add_angle_add_angle_eq_pi B hCA
  rw [angle_comm C B A, angle_A_B_C h, hiso, angle_comm B C A] at hsum
  linarith

/-- (2) 別解（円に内接する四角形）：BC = √(2 - √2)。△ABC の余弦定理
AC² = AB² + BC² - 2 AB · BC cos∠ABC に AB = BC，AC = √2，∠ABC = 3π/4 を代入する。 -/
theorem part2 {O A B C D : Plane} (h : Setting O A B C D) : dist B C = √(2 - √2) := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlaw := law_cos A B C
  rw [dist_A_C h, h.2.2.2.2.2.2.2, dist_comm C B, angle_A_B_C h,
    show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four] at hlaw
  -- BC²(2 + √2) = 2 より BC² = 2 - √2。
  have hk : (dist B C ^ 2 - (2 - √2)) * (2 + √2) = 0 := by
    linear_combination -hlaw + 2 * hr
  have := (mul_eq_zero.1 hk).resolve_right (by positivity)
  rw [← sqrt_sq dist_nonneg, show dist B C ^ 2 = 2 - √2 by linarith]

end Alt.CyclicQuadrilateral

namespace Alt.Coordinate

/-- 線分 AC と線分 BD の交点 E は CE→ = (√2 - 1)CA→ をみたす（AE : EC = √2 : 1）。 -/
theorem eq_of_mem_inter {O A B C D E : Plane} (h : Setting O A B C D)
    (hE : E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D) : E = C + (√2 - 1) • (A - C) := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  obtain ⟨a, hA, hB, hC, hD⟩ := exists_angles h
  obtain ⟨hA0, hA1⟩ := coord_of_sub_eq hA
  obtain ⟨hB0, hB1⟩ := coord_of_sub_eq hB
  obtain ⟨hC0, hC1⟩ := coord_of_sub_eq hC
  obtain ⟨hD0, hD1⟩ := coord_of_sub_eq hD
  rw [cos_add, cos_pi_div_four, sin_pi_div_four] at hB0
  rw [sin_add, cos_pi_div_four, sin_pi_div_four] at hB1
  rw [cos_add_pi_div_two] at hC0
  rw [sin_add_pi_div_two] at hC1
  rw [cos_add_pi] at hD0
  rw [sin_add_pi] at hD1
  -- E = pA + qC = p'B + q'D と表す。
  obtain ⟨p, q, -, -, hpq, rfl⟩ := hE.1
  obtain ⟨p', q', -, -, hpq', hE'⟩ := hE.2
  obtain rfl : p = 1 - q := by linarith
  obtain rfl : p' = 1 - q' := by linarith
  have e0 := congrArg (fun v : Plane ↦ v 0) hE'
  have e1 := congrArg (fun v : Plane ↦ v 1) hE'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  rw [hA0, hB0, hC0, hD0] at e0
  rw [hA1, hB1, hC1, hD1] at e1
  -- OA→ = (cos a, sin a)，OC→ = (-sin a, cos a) の係数を比べる。
  have hu : (1 - q') * (√2 / 2) - q' = 1 - q := by
    linear_combination cos a * e0 + sin a * e1 +
      -((1 - q') * (√2 / 2) - q' - (1 - q)) * sin_sq_add_cos_sq a
  have hw : (1 - q') * (√2 / 2) = q := by
    linear_combination -sin a * e0 + cos a * e1 - ((1 - q') * (√2 / 2) - q) * sin_sq_add_cos_sq a
  -- q' を消去して q(1 + √2) = √2，すなわち q = 2 - √2。
  have hq : (q - (2 - √2)) * (1 + √2) = 0 := by
    linear_combination (-(1 + √2 / 2)) * hw + (√2 / 2) * hu + hr
  obtain rfl : q = 2 - √2 := by
    have := (mul_eq_zero.1 hq).resolve_right (by positivity)
    linarith
  module

/-- (3) 別解（座標）：線分 AC と線分 BD の交点を E とすると，三角形 BCE の面積は (3 - 2√2)/2。 -/
theorem part3 {O A B C D E : Plane} (h : Setting O A B C D)
    (hE : E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D) :
    (volume (convexHull ℝ {B, C, E})).toReal = (3 - 2 * √2) / 2 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlt : 0 < 2 - √2 := by nlinarith [sqrt_nonneg 2]
  have hpos : 0 < √2 - 1 := by linarith [one_lt_sqrt_two]
  have hCE : E - C = (√2 - 1) • (A - C) := by
    rw [eq_of_mem_inter h hE]
    abel
  -- ∠BCE = ∠BCA = π/8。
  have hangle : ∠ B C E = π / 8 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hCE,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpos, ← vsub_eq_sub, ← vsub_eq_sub,
      ← EuclideanGeometry.angle, angle_comm, part1 h]
  -- CE = (√2 - 1)CA = 2 - √2。
  have hdCE : dist C E = 2 - √2 := by
    rw [dist_comm, dist_eq_norm, hCE, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      ← dist_eq_norm, dist_A_C h]
    linear_combination hr
  -- △BCE = ½ CB · CE sin∠BCE。
  rw [Set.insert_comm, NyushiMath.area_triangle_sin, dist_comm, part2 h, hdCE, hangle,
    sin_pi_div_eight]
  linear_combination (2 - √2) / 4 * sq_sqrt hlt.le + 1 / 4 * hr

end Alt.Coordinate

namespace Alt.LawOfSines

/-- 中心角 ∠COD = π/2（余弦定理 CD² = OC² + OD² - 2 OC · OD cos∠COD から）。 -/
theorem angle_C_O_D {O A B C D : Plane} (h : Setting O A B C D) : ∠ C O D = π / 2 := by
  have hCO : dist C O = 1 := h.2.2.1
  have hDO : dist D O = 1 := h.2.2.2.1
  have hlaw := law_cos C O D
  rw [hCO, hDO, (dists_D h).2.1, mul_self_sqrt (by norm_num)] at hlaw
  have hcos : cos (∠ C O D) = cos (π / 2) := by
    rw [cos_pi_div_two]
    linarith
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcos

/-- 円周角の定理より ∠CBD = π/4（弦 CD に対する中心角 ∠COD = π/2 の半分）。 -/
theorem angle_C_B_D {O A B C D : Plane} (h : Setting O A B C D) : ∠ C B D = π / 4 := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  obtain ⟨-, hCD, hBD⟩ := dists_D h
  have hBC := (dist_sq_A_B_and_B_C h).2
  have hBC0 : B ≠ C := fun h' ↦ by
    rw [h', dist_self] at hBC
    nlinarith
  have hBD0 : B ≠ D := fun h' ↦ by
    rw [h', dist_self] at hBD
    nlinarith [sqrt_nonneg 2]
  have hc := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi
    (s := ⟨O, 1⟩) (p₁ := C) (p₂ := B) (p₃ := D) h.2.2.1 h.2.1 h.2.2.2.1 hBC0 hBD0
    (two_mul_angle_le_pi hBC0.symm hBD0.symm (by
      rw [hCD, dist_comm C B, hBC, dist_comm D B, hBD]
      linarith))
  change ∠ C O D = _ at hc
  rw [angle_C_O_D h] at hc
  linarith

/-- (3) 別解（正弦定理）：線分 AC と線分 BD の交点を E とすると，三角形 BCE の面積は
(3 - 2√2)/2。△BCE で ∠BCE = π/8，∠CBE = π/4，∠BEC = 5π/8 から正弦定理で CE を求める。 -/
theorem part3 {O A B C D E : Plane} (h : Setting O A B C D)
    (hE : E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D) :
    (volume (convexHull ℝ {B, C, E})).toReal = (3 - 2 * √2) / 2 := by
  have hr : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hlt : 0 < 2 - √2 := by nlinarith [sqrt_nonneg 2]
  have hBC := part2 h
  -- E ≠ B：B が線分 AC 上なら AB + BC = AC，すなわち 2√(2 - √2) = √2 となり矛盾。
  have hEB : E ≠ B := by
    rintro rfl
    have h1 := dist_add_dist_of_mem_segment hE.1
    rw [h.2.2.2.2.2.2.2, hBC, dist_A_C h] at h1
    have h2 : (√(2 - √2) + √(2 - √2)) ^ 2 = √2 ^ 2 := by rw [h1]
    nlinarith [sq_sqrt hlt.le]
  -- E は線分 BD 上にあるので ∠CBE = ∠CBD = π/4。
  obtain ⟨p, hp, hBE⟩ := exists_pos_smul_of_mem_segment (segment_symm ℝ B D ▸ hE.2) hEB
  have hCBE : ∠ C B E = π / 4 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hBE,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hp, ← vsub_eq_sub, ← vsub_eq_sub,
      ← EuclideanGeometry.angle, angle_C_B_D h]
  -- E ≠ C（∠CBE ≠ 0）。
  have hEC : E ≠ C := by
    rintro rfl
    rw [angle_self_of_ne hEB] at hCBE
    linarith [pi_pos]
  -- E は線分 CA 上にあるので ∠BCE = ∠BCA = π/8。
  obtain ⟨q, hq, hCE'⟩ := exists_pos_smul_of_mem_segment hE.1 hEC
  have hBCE : ∠ B C E = π / 8 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hCE',
      InnerProductGeometry.angle_smul_right_of_pos _ _ hq, ← vsub_eq_sub, ← vsub_eq_sub,
      ← EuclideanGeometry.angle, angle_comm, part1 h]
  -- ∠BEC = π - π/8 - π/4 = 5π/8。
  have hsum := angle_add_angle_add_angle_eq_pi C hEB
  rw [angle_comm E C B, hBCE, hCBE] at hsum
  have hBEC : ∠ B E C = π / 8 + π / 2 := by linarith
  -- 正弦定理：CE sin∠BEC = BC sin∠CBE，sin(5π/8) = cos(π/8) = √(2 + √2)/2。
  have hsine := sin_angle_mul_dist_eq_sin_angle_mul_dist B E C
  rw [hBEC, sin_add_pi_div_two, cos_pi_div_eight, hCBE, sin_pi_div_four, dist_comm C B,
    hBC] at hsine
  have hm : √(2 - √2) * √(2 + √2) = √2 := by
    rw [← sqrt_mul hlt.le]
    congr 1
    linear_combination -hr
  -- CE(2 + √2) = 2 より CE = 2 - √2。
  have hk : (dist E C - (2 - √2)) * (2 + √2) = 0 := by
    have ht : √(2 + √2) ^ 2 = 2 + √2 := sq_sqrt (by positivity)
    linear_combination 2 * √(2 + √2) * hsine - dist E C * ht + √2 * hm + 2 * hr
  have hCE : dist C E = 2 - √2 := by
    rw [dist_comm]
    linarith [(mul_eq_zero.1 hk).resolve_right (by positivity)]
  -- △BCE = ½ CB · CE sin∠BCE。
  rw [Set.insert_comm, NyushiMath.area_triangle_sin, dist_comm, hBC, hCE, hBCE,
    sin_pi_div_eight]
  linear_combination (2 - √2) / 4 * sq_sqrt hlt.le + 1 / 4 * hr

end Alt.LawOfSines

end NyushiMath.Kyushu.Y2025.Science.Problem04
