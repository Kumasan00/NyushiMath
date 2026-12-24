module

public import Mathlib
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Volume

/-!
# 早稲田大学 2025年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Commerce/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Commerce.Problem03

open MeasureTheory Real

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 設定：異なる 4 点 A，B，C，D が AD = BC = 2，AB = CD = 1 を満たし，線分 AD と線分 BC が点 P のみで
交わり，P は AD，BC をそれぞれ s : (1 - s)，t : (1 - t) に内分する（0 < s < 1，0 < t < 1）。 -/
def Setting (s t : ℝ) (A B C D P : Space) : Prop :=
  (A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D) ∧
    (dist A D = 2 ∧ dist B C = 2 ∧ dist A B = 1 ∧ dist C D = 1) ∧
    segment ℝ A D ∩ segment ℝ B C = {P} ∧
    s ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧
    P = AffineMap.lineMap A D s ∧ P = AffineMap.lineMap B C t

/-- △ABP があるとき，PA→，PB→ は1次独立：x PA→ + y PB→ = 0 なら x = y = 0。 -/
theorem eq_zero_of_smul_add_smul {A B P : Space} (h : AffineIndependent ℝ ![A, B, P]) {x y : ℝ}
    (hxy : x • (A - P) + y • (B - P) = 0) : x = 0 ∧ y = 0 := by
  have h' := affineIndependent_iff.1 h Finset.univ ![x, y, -x - y]
    (by simp [Fin.sum_univ_three]) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      linear_combination (norm := module) hxy)
  exact ⟨h' 0 (Finset.mem_univ _), h' 1 (Finset.mem_univ _)⟩

/-- △ABP から設定の配置を作る：BP = 2t，PA = 2(1 - t)，AB = 1 の △ABP があれば，AP，BP を P の側に
延長して AD = BC = 2 となる点 D，C をとると，s = 1 - t として設定を満たす。 -/
theorem setting_of_triangle {t : ℝ} {A B P : Space} (ht : t ∈ Set.Ioo 0 1)
    (h : AffineIndependent ℝ ![A, B, P]) (hBP : dist B P = 2 * t) (hPA : dist P A = 2 * (1 - t))
    (hAB : dist A B = 1) :
    Setting (1 - t) t A B (AffineMap.lineMap B P (1 / t)) (AffineMap.lineMap A P (1 / (1 - t)))
      P := by
  obtain ⟨ht0, ht1⟩ := ht
  have ht0' : t ≠ 0 := ht0.ne'
  have ht1' : 1 - t ≠ 0 := by linarith
  set C := AffineMap.lineMap B P (1 / t) with hC
  set D := AffineMap.lineMap A P (1 / (1 - t)) with hD
  have hPD : P = AffineMap.lineMap A D (1 - t) := by
    simp only [hD, AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp
    ring
  have hPC : P = AffineMap.lineMap B C t := by
    simp only [hC, AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp
    ring
  have hCP : C - P = (-((1 - t) / t)) • (B - P) := by
    simp only [hC, AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp
    ring
  have hDP : D - P = (-(t / (1 - t))) • (A - P) := by
    simp only [hD, AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp
    · ring
    · ring
  have hAD : dist A D = 2 := by
    rw [hD, dist_left_lineMap, dist_comm A P, hPA, Real.norm_of_nonneg (by
      have : 0 < 1 - t := by linarith
      positivity)]
    field_simp
  have hBC : dist B C = 2 := by
    rw [hC, dist_left_lineMap, hBP, Real.norm_of_nonneg (by positivity)]
    field_simp
  -- 対頂角 ∠APB = ∠DPC と PC = PA，PD = PB から △CDP ≡ △ABP なので CD = AB = 1。
  have hne : A ≠ D := by
    rintro e
    rw [← e, dist_self] at hAD
    norm_num at hAD
  have hne' : B ≠ C := by
    rintro e
    rw [← e, dist_self] at hBC
    norm_num at hBC
  have hπ₁ : EuclideanGeometry.angle A P D = π := by
    have : Sbtw ℝ A P D := by
      rw [hPD]
      exact sbtw_lineMap_iff.2 ⟨hne, by linarith, by linarith⟩
    exact this.angle₁₂₃_eq_pi
  have hπ₂ : EuclideanGeometry.angle B P C = π := by
    have : Sbtw ℝ B P C := by
      rw [hPC]
      exact sbtw_lineMap_iff.2 ⟨hne', ht0, ht1⟩
    exact this.angle₁₂₃_eq_pi
  have hPD' : dist P D = 2 * t := by
    have := dist_lineMap_right A D (1 - t)
    rw [← hPD, hAD, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have hPC' : dist P C = 2 * (1 - t) := by
    have := dist_lineMap_right B C t
    rw [← hPC, hBC, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have hCD : dist C D = 1 := by
    have hang : EuclideanGeometry.angle A P B = EuclideanGeometry.angle C P D := by
      rw [EuclideanGeometry.angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hπ₁ hπ₂,
        EuclideanGeometry.angle_comm]
    have hcong := EuclideanGeometry.side_angle_side hang
      (by rw [dist_comm A P, hPA, dist_comm C P, hPC']) (by rw [dist_comm P B, hBP, hPD'])
    have := hcong.dist_eq 0 2
    simp only [Matrix.cons_val] at this
    rw [← this, hAB]
  refine ⟨⟨?_, ?_, hne, hne', ?_, ?_⟩, ⟨hAD, hBC, hAB, hCD⟩, ?_, ⟨by linarith, by linarith⟩,
    ⟨ht0, ht1⟩, hPD, hPC⟩
  · rintro e
    rw [e, dist_self] at hAB
    norm_num at hAB
  · -- A = C なら PA→ と PB→ が平行になる。
    intro e
    rw [← e] at hCP
    exact one_ne_zero (eq_zero_of_smul_add_smul h (x := 1) (y := (1 - t) / t)
      (by linear_combination (norm := module) hCP)).1
  · intro e
    rw [← e] at hDP
    exact one_ne_zero (eq_zero_of_smul_add_smul h (x := t / (1 - t)) (y := 1)
      (by linear_combination (norm := module) hDP)).2
  · rintro e
    rw [e, dist_self] at hCD
    norm_num at hCD
  · -- 2線分の共有点 X は PX→ = x PA→ = y PB→ と書けるので，x = y = 0 で X = P。
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, ?_⟩, ?_⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, hPD.symm⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨t, ⟨ht0.le, ht1.le⟩, hPC.symm⟩
    · rintro X ⟨hX₁, hX₂⟩
      rw [segment_eq_image_lineMap] at hX₁ hX₂
      obtain ⟨x, -, rfl⟩ := hX₁
      obtain ⟨y, -, hy⟩ := hX₂
      rw [AffineMap.lineMap_apply_module'] at hy ⊢
      rw [AffineMap.lineMap_apply_module'] at hy
      have hDP' : D = P + (-(t / (1 - t))) • (A - P) := by rw [← hDP]; abel
      have hCP' : C = P + (-((1 - t) / t)) • (B - P) := by rw [← hCP]; abel
      rw [hDP', hCP'] at hy
      have h0 := (eq_zero_of_smul_add_smul h (x := 1 - x - x * (t / (1 - t)))
        (y := -(1 - y - y * ((1 - t) / t))) (by linear_combination (norm := module) -hy)).1
      rw [hDP']
      linear_combination (norm := module) h0 • (A - P)

/-- 1/4 < t < 3/4 なら，三角形の成立条件により BP = 2t，PA = 2(1 - t)，AB = 1 の △ABP があるから，
s = 1 - t として設定を満たす配置がある。 -/
theorem exists_setting_of_mem {t : ℝ} (ht : t ∈ Set.Ioo (1 / 4) (3 / 4)) :
    ∃ A B C D P, Setting (1 - t) t A B C D P := by
  obtain ⟨h1, h2⟩ := ht
  obtain ⟨A, B, P, h, hBP, hPA, hAB⟩ := (NyushiMath.exists_triangle_iff (E := Space) (by simp)
    (x := 2 * t) (y := 2 * (1 - t)) (z := 1)).2 ⟨by linarith, by linarith, by linarith⟩
  exact ⟨A, B, _, _, P, setting_of_triangle ⟨by linarith, by linarith⟩ h hBP hPA hAB⟩

/-- 設定を満たす配置が存在する：AB = 1，AC = √3 の長方形 ABDC（s = t = 1/2）。 -/
theorem exists_setting : ∃ s t A B C D P, Setting s t A B C D P := by
  exact ⟨1 - 1 / 2, 1 / 2, exists_setting_of_mem (by norm_num)⟩

/-- 設定のもとで AP = 2s，PD = 2(1 - s)，BP = 2t，PC = 2(1 - t)。 -/
theorem dists {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    dist A P = 2 * s ∧ dist P D = 2 * (1 - s) ∧ dist B P = 2 * t ∧ dist P C = 2 * (1 - t) := by
  obtain ⟨-, ⟨hAD, hBC, -, -⟩, -, ⟨hs0, hs1⟩, ⟨ht0, ht1⟩, hs, ht⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs, dist_left_lineMap, hAD, Real.norm_of_nonneg hs0.le, mul_comm]
  · rw [hs, dist_lineMap_right, hAD, Real.norm_of_nonneg (by linarith), mul_comm]
  · rw [ht, dist_left_lineMap, hBC, Real.norm_of_nonneg ht0.le, mul_comm]
  · rw [ht, dist_lineMap_right, hBC, Real.norm_of_nonneg (by linarith), mul_comm]

/-- P は線分 AD，BC の内部（両端以外）にある。 -/
theorem sbtw_of_setting {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    Sbtw ℝ A P D ∧ Sbtw ℝ B P C := by
  obtain ⟨⟨-, -, hne, hne', -⟩, -, -, hs01, ht01, hs, ht⟩ := h
  exact ⟨hs ▸ sbtw_lineMap_iff.2 ⟨hne, hs01⟩, ht ▸ sbtw_lineMap_iff.2 ⟨hne', ht01⟩⟩

/-- 線分 AD と線分 BC が点 P のみで交わるから，A，B，P は一直線上になく，△ABP ができる。
一直線上にあるとすると，AD = BC より AD→ = ±BC→ なので，P から AD→ の向きに少し進んだ点も
両方の線分の上にある。 -/
theorem affineIndependent_of_setting {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    AffineIndependent ℝ ![A, B, P] := by
  obtain ⟨hAP, -, hBP, -⟩ := dists h
  obtain ⟨⟨-, -, hne, -⟩, ⟨hAD, hBC, -, -⟩, hI, ⟨hs0, hs1⟩, ⟨ht0, ht1⟩, hs, ht⟩ := h
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  rw [collinear_iff_of_mem (p₀ := P) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨a, ha⟩ := hv A (by simp)
  obtain ⟨b, hb⟩ := hv B (by simp)
  rw [vadd_eq_add] at ha hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hb
    rw [hb, dist_self] at hBP
    linarith
  rw [AffineMap.lineMap_apply_module'] at hs ht
  -- AD→ = c BC→ と書ける。
  obtain ⟨c, hc⟩ : ∃ c : ℝ, D - A = c • (C - B) := by
    refine ⟨a * t / (b * s), ?_⟩
    have h1 : s • (D - A) = (-a) • v := by linear_combination (norm := module) -hs - ha
    have h2 : t • (C - B) = (-b) • v := by linear_combination (norm := module) -ht - hb
    have h3 : s • (D - A) = s • (a * t / (b * s)) • (C - B) := by
      rw [h1, smul_smul, show s * (a * t / (b * s)) = a / b * t by field_simp, ← smul_smul, h2,
        smul_smul]
      congr 1
      field_simp
    exact smul_right_injective _ hs0.ne' h3
  -- 長さが等しいから |c| = 1。
  have hc1 : |c| = 1 := by
    have := congrArg norm hc
    rw [norm_smul, ← dist_eq_norm, ← dist_eq_norm, dist_comm D A, dist_comm C B, hAD, hBC,
      Real.norm_eq_abs] at this
    linarith
  obtain ⟨hc2, hc3⟩ := abs_le.1 hc1.le
  -- P から AD→ の向きに δ だけ進んだ点。
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 - s ∧ δ ≤ 1 - t ∧ δ ≤ t :=
    ⟨min (1 - s) (min (1 - t) t),
      lt_min (by linarith) (lt_min (by linarith) ht0), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmem : P + δ • (D - A) ∈ segment ℝ A D ∩ segment ℝ B C := by
    constructor
    · rw [segment_eq_image_lineMap]
      refine ⟨s + δ, ⟨by linarith, by linarith⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module']
      linear_combination (norm := module) -hs
    · rw [segment_eq_image_lineMap]
      refine ⟨t + c * δ, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module']
      linear_combination (norm := module) -ht - δ • hc
  rw [hI, Set.mem_singleton_iff, add_eq_left, smul_eq_zero, sub_eq_zero] at hmem
  rcases hmem with h0 | h0
  · exact hδ0.ne' h0
  · exact hne h0.symm

open EuclideanGeometry in
/-- △ABD ≡ △CDB（3辺相等）より ∠ADB = ∠CBD，すなわち ∠PDB = ∠PBD だから，PD = PB。 -/
theorem dist_PD_eq_dist_PB {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    dist P D = dist P B := by
  have hind := affineIndependent_of_setting h
  obtain ⟨hPAD, hPBC⟩ := sbtw_of_setting h
  obtain ⟨-, ⟨hAD, hBC, hAB, hCD⟩, -⟩ := h
  have hcong : Congruent ![B, D, A] ![D, B, C] :=
    side_side_side (dist_comm _ _) (by rw [dist_comm D A, hAD, hBC]) (by rw [hAB, hCD])
  have hang : ∠ B D A = ∠ D B C := angle_eq_of_congruent hcong 0 1 2
  have hπ₁ : ∠ D P A = π := hPAD.angle₃₂₁_eq_pi
  have hπ₂ : ∠ B P C = π := hPBC.angle₁₂₃_eq_pi
  apply dist_eq_of_angle_eq_angle_of_angle_ne_pi
  · rw [angle_comm P D B, angle_comm P B D, angle_eq_angle_of_angle_eq_pi B hπ₁, hang,
      angle_eq_angle_of_angle_eq_pi D hπ₂]
  · -- ∠DPB = π なら ∠APB = 0 となり，A，B，P が一直線上にある。
    intro hπ
    have h1 := angle_add_angle_eq_pi_of_angle_eq_pi B hπ₁
    rw [angle_comm B P D, hπ] at h1
    have h2 : ∠ B P A = 0 := by linarith
    have h3 := collinear_of_angle_eq_zero h2
    rw [affineIndependent_iff_not_collinear_set] at hind
    apply hind
    convert h3 using 1
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- (1) s を t を用いて表すと s = 1 - t。 -/
theorem part1 {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) : s = 1 - t := by
  obtain ⟨-, hPD, hBP, -⟩ := dists h
  have := dist_PD_eq_dist_PB h
  rw [hPD, dist_comm, hBP] at this
  linarith

/-- (2) t のとりうる値の範囲は 1/4 < t < 3/4。 -/
theorem part2 (t : ℝ) : (∃ s A B C D P, Setting s t A B C D P) ↔ t ∈ Set.Ioo (1 / 4) (3 / 4) := by
  constructor
  · -- △ABP の成立条件：BP < PA + AB，PA < AB + BP。
    rintro ⟨s, A, B, C, D, P, h⟩
    obtain ⟨hAP, -, hBP, -⟩ := dists h
    have hAB : dist A B = 1 := h.2.1.2.2.1
    obtain ⟨h1, h2, -⟩ :=
      NyushiMath.dist_lt_add_of_affineIndependent (affineIndependent_of_setting h)
    rw [dist_comm P A, hAP, hBP, hAB, part1 h] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro ht
    exact ⟨1 - t, exists_setting_of_mem ht⟩

/-- △ABP（辺と内部）を直線 BC を軸にして 1 回転させるときに通過する部分：△ABP の点 X から直線 BC に
下ろした垂線の足を H とし，H を通り直線 BC に垂直な平面上で H を中心とし X を通る円をかくとき，
その円周上の点 Q 全体（X が直線 BC 上にあるときは Q = X = H）。 -/
def solid (A B C P : Space) : Set Space :=
  {Q | ∃ X ∈ convexHull ℝ {A, B, P}, ∃ H ∈ line[ℝ, B, C],
    inner ℝ (X - H) (C - B) = 0 ∧ inner ℝ (Q - H) (C - B) = 0 ∧ dist Q H = dist X H}

/-- (3) の対象：設定を満たす配置全体での，△ABP の辺と内部が通過する部分の体積 V の値の集合。 -/
def volumes : Set ℝ :=
  {V | ∃ s t A B C D P, Setting s t A B C D P ∧ V = (volume (solid A B C P)).toReal}

open EuclideanGeometry in
/-- △ABP の余弦定理：θ = ∠APB とおくと cos θ = (8t² - 8t + 3)/(8t(1 - t))。 -/
theorem cos_angle {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    cos (∠ A P B) = (8 * t ^ 2 - 8 * t + 3) / (8 * t * (1 - t)) := by
  obtain ⟨hAP, -, hBP, -⟩ := dists h
  have hAB : dist A B = 1 := h.2.1.2.2.1
  obtain ⟨ht0, ht1⟩ := h.2.2.2.2.1
  have hlaw := law_cos A P B
  rw [hAP, hBP, hAB, part1 h] at hlaw
  have ht1' : 1 - t ≠ 0 := by linarith
  rw [eq_div_iff (mul_ne_zero (by linarith) ht1')]
  linarith

open EuclideanGeometry in
/-- sin²θ = 1 - cos²θ = 3(16t(1 - t) - 3)/(64t²(1 - t)²)。 -/
theorem sin_sq_angle {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    sin (∠ A P B) ^ 2 = 3 * (16 * t * (1 - t) - 3) / (64 * t ^ 2 * (1 - t) ^ 2) := by
  obtain ⟨ht0, ht1⟩ := h.2.2.2.2.1
  have ht0' : t ≠ 0 := ht0.ne'
  have ht1' : 1 - t ≠ 0 := by linarith
  rw [sin_sq, cos_angle h]
  field_simp
  ring

/-- △ABP の辺と内部を直線 BP のまわりに 1 回転させてできる立体：直線 BP 上に B を原点とし P の座標が
p = BP となる座標 x をとり，A から直線 BP に下ろした垂線の足 H の座標を m，AH = h とする。座標 x の
平面による △ABP の断面は，直線 BP からの距離 d が dm ≦ hx，d(p - m) ≦ h(p - x) を満たす部分
（直線 AB と直線 AP の間）だから，立体は直線 BP からの距離がこれを満たす点全体。 -/
theorem solid_eq {A B C P u : Space} {k m h p : ℝ} (hu : ‖u‖ = 1) (hk : k ≠ 0) (hh : 0 < h)
    (hp : 0 < p) (hC : C - B = k • u) (hP : P - B = p • u) (hm : inner ℝ u (A - B) = m)
    (hd : ‖A - B - m • u‖ = h) :
    solid A B C P = {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))} := by
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  -- 直線 BC 上の点 H が X から下ろした垂線の足 ⟺ H = B + ⟨u, X - B⟩u。
  have hfoot (X H : Space) (hH : H ∈ line[ℝ, B, C]) (hX : inner ℝ (X - H) (C - B) = 0) :
      H = B + inner ℝ u (X - B) • u := by
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hH
    rw [AffineMap.lineMap_apply_module', hC, real_inner_smul_right, mul_eq_zero,
      or_iff_right hk, real_inner_comm,
      show X - (r • k • u + B) = X - B - (r * k) • u by module, inner_sub_right,
      real_inner_smul_right, huu, mul_one, sub_eq_zero] at hX
    rw [AffineMap.lineMap_apply_module', hC, hX]
    module
  have hperp (X : Space) : inner ℝ (X - (B + inner ℝ u (X - B) • u)) (C - B) = 0 := by
    rw [hC, real_inner_smul_right, real_inner_comm,
      show X - (B + inner ℝ u (X - B) • u) = X - B - inner ℝ u (X - B) • u by module,
      inner_sub_right, real_inner_smul_right, huu, mul_one, sub_self, mul_zero]
  have hline (x : ℝ) : B + x • u ∈ line[ℝ, B, C] := by
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨x / k, ?_⟩
    rw [AffineMap.lineMap_apply_module', hC, smul_smul, div_mul_cancel₀ _ hk, add_comm]
  -- △ABP の点 X = B + α BA→ + β BP→ の座標は αm + βp，直線 BP からの距離は αh。
  have hx (α β : ℝ) : inner ℝ u (B + α • (A - B) + β • (P - B) - B) = α * m + β * p := by
    rw [hP, show B + α • (A - B) + β • p • u - B = α • (A - B) + (β * p) • u by module,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hm, huu, mul_one]
  have hdist {α : ℝ} (β : ℝ) (hα : 0 ≤ α) :
      dist (B + α • (A - B) + β • (P - B)) (B + (α * m + β * p) • u) = α * h := by
    rw [dist_eq_norm, hP, show B + α • (A - B) + β • p • u - (B + (α * m + β * p) • u) =
      α • (A - B - m • u) by module, norm_smul, hd, Real.norm_of_nonneg hα]
  ext Q
  simp only [solid, Set.mem_ofPred_eq, Set.insert_comm A B {P},
    NyushiMath.mem_convexHull_triangle_iff]
  set x := inner ℝ u (Q - B) with hxQ
  constructor
  · rintro ⟨X, ⟨α, β, hα, hβ, hαβ, rfl⟩, H, hH, hXH, hQH, hQX⟩
    have hH1 := hfoot _ _ hH hXH
    have hH2 := hfoot _ _ hH hQH
    have hxx := hx α β
    rw [hx] at hH1
    have hxe : x = α * m + β * p := by
      have h1 : (x - (α * m + β * p)) • u = 0 := by
        linear_combination (norm := module) hH1 - hH2
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at hu
      exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hu0)
    rw [← hH2, hQX, hH1, hdist β hα, hxe]
    have h1 : 0 ≤ h * (β * p) := by positivity
    have h2 : 0 ≤ h * ((1 - α - β) * p) := by
      have : 0 ≤ 1 - α - β := by linarith
      positivity
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    set d := dist Q (B + x • u) with hdQ
    have hαm : d / h * m + (x - d / h * m) / p * p = x := by
      rw [div_mul_cancel₀ _ hp.ne']
      ring
    have hd0 : 0 ≤ d / h := div_nonneg dist_nonneg hh.le
    refine ⟨B + (d / h) • (A - B) + ((x - d / h * m) / p) • (P - B),
      ⟨d / h, (x - d / h * m) / p, hd0, ?_, ?_, rfl⟩, B + x • u, hline x, ?_, hperp Q, ?_⟩
    · refine div_nonneg ?_ hp.le
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hh, mul_comm x]
      exact h1
    · rw [← le_sub_iff_add_le', div_le_iff₀ hp, ← sub_nonneg]
      have : (1 - d / h) * p - (x - d / h * m) = (h * (p - x) - d * (p - m)) / h := by
        field_simp
        ring
      rw [this]
      exact div_nonneg (by linarith) hh.le
    · have := hperp (B + (d / h) • (A - B) + ((x - d / h * m) / p) • (P - B))
      rwa [hx, hαm] at this
    · have := hdist ((x - d / h * m) / p) hd0
      rw [hαm, div_mul_cancel₀ _ hh.ne'] at this
      exact this.symm

/-- 1次式の2乗の積分：∫_a^b (k(x - c))² dx = k²((b - c)³ - (a - c)³)/3。 -/
theorem integral_sq_linear (k c a b : ℝ) :
    ∫ x in a..b, (k * (x - c)) ^ 2 = k ^ 2 * ((b - c) ^ 3 - (a - c) ^ 3) / 3 := by
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2), integral_pow]
  norm_num
  ring

/-- (i) 垂線の足 H が B と P の間にある（0 < m < p）とき：立体は底面の半径 h，高さ BH，HP の2つの円錐を
合わせたもので，体積は πh²·BH/3 + πh²·HP/3 = πh²·BP/3。 -/
theorem volume_of_foot_inside {B u : Space} {m h p : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hm : 0 < m)
    (hmp : m < p) :
    (volume {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))}).toReal =
      π * h ^ 2 * p / 3 := by
  have hpm : 0 < p - m := sub_pos.2 hmp
  have hset : {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))} =
      {Q | inner ℝ u (Q - B) ∈ Set.Icc 0 p ∧
        (fun _ ↦ (0 : ℝ)) (inner ℝ u (Q - B)) ≤ dist Q (B + inner ℝ u (Q - B) • u) ∧
        dist Q (B + inner ℝ u (Q - B) • u) ≤ (fun x ↦ min (h / m * (x - 0))
          (-(h / (p - m)) * (x - p))) (inner ℝ u (Q - B))} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    set x := inner ℝ u (Q - B)
    have hd0 : 0 ≤ dist Q (B + x • u) := dist_nonneg
    rw [← le_div_iff₀ hm, ← le_div_iff₀ hpm, show h / m * (x - 0) = h * x / m by ring,
      show -(h / (p - m)) * (x - p) = h * (p - x) / (p - m) by ring]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨?_, ?_⟩, hd0, h1, h2⟩, fun h ↦ h.2.2⟩
    · have := (le_div_iff₀ hm).1 (hd0.trans h1)
      rw [zero_mul] at this
      exact nonneg_of_mul_nonneg_right this hh
    · have := (le_div_iff₀ hpm).1 (hd0.trans h2)
      rw [zero_mul] at this
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this hh)
  have hcont : Continuous fun x : ℝ ↦ min (h / m * (x - 0)) (-(h / (p - m)) * (x - p)) := by
    fun_prop
  rw [hset, NyushiMath.volume_solid_of_revolution_axis hu hcont.continuousOn continuousOn_const
    (hm.trans hmp).le (fun _ _ ↦ le_rfl)]
  · -- H の座標 m で積分区間を分ける。
    have hle (x : ℝ) : h / m * (x - 0) ≤ -(h / (p - m)) * (x - p) ↔ x ≤ m := by
      have : -(h / (p - m)) * (x - p) - h / m * (x - 0) = h * p / (m * (p - m)) * (m - x) := by
        field_simp
        ring
      rw [← sub_nonneg, this, mul_nonneg_iff_of_pos_left, sub_nonneg]
      have := hm.trans hmp
      positivity
    have h1 : ∫ x in 0..m, (min (h / m * (x - 0)) (-(h / (p - m)) * (x - p)) ^ 2 - 0 ^ 2) =
        h ^ 2 * m / 3 := by
      rw [intervalIntegral.integral_congr (g := fun x ↦ (h / m * (x - 0)) ^ 2),
        integral_sq_linear]
      · field_simp
        ring
      · intro x hx
        rw [Set.uIcc_of_le hm.le] at hx
        simp only [min_eq_left ((hle x).2 hx.2)]
        ring
    have h2 : ∫ x in m..p, (min (h / m * (x - 0)) (-(h / (p - m)) * (x - p)) ^ 2 - 0 ^ 2) =
        h ^ 2 * (p - m) / 3 := by
      rw [intervalIntegral.integral_congr (g := fun x ↦ (-(h / (p - m)) * (x - p)) ^ 2),
        integral_sq_linear]
      · field_simp
        ring
      · intro x hx
        rw [Set.uIcc_of_le hmp.le] at hx
        have : -(h / (p - m)) * (x - p) ≤ h / m * (x - 0) := by
          rcases hx.1.eq_or_lt with rfl | hx1
          · field_simp
            linarith
          · exact (not_le.1 ((hle x).not.2 (not_le.2 hx1))).le
        simp only [min_eq_right this]
        ring
    have hc2 : Continuous fun x : ℝ ↦
        min (h / m * (x - 0)) (-(h / (p - m)) * (x - p)) ^ 2 - 0 ^ 2 := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable 0 m)
      (hc2.intervalIntegrable m p), h1, h2]
    ring
  · intro x hx
    refine le_min (mul_nonneg (by positivity) (by linarith [hx.1])) ?_
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (by linarith [hx.2])

/-- (i)(ii) の境目：垂線の足 H が B に一致する（m = 0）とき，立体は底面の半径 h，高さ BP の円錐で，
体積は πh²·BP/3。 -/
theorem volume_of_foot_eq {B u : Space} {h p : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hp : 0 < p) :
    (volume {Q | dist Q (B + inner ℝ u (Q - B) • u) * 0 ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - 0) ≤ h * (p - inner ℝ u (Q - B))}).toReal =
      π * h ^ 2 * p / 3 := by
  have hset : {Q | dist Q (B + inner ℝ u (Q - B) • u) * 0 ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - 0) ≤ h * (p - inner ℝ u (Q - B))} =
      {Q | inner ℝ u (Q - B) ∈ Set.Icc 0 p ∧
        (fun _ ↦ (0 : ℝ)) (inner ℝ u (Q - B)) ≤ dist Q (B + inner ℝ u (Q - B) • u) ∧
        dist Q (B + inner ℝ u (Q - B) • u) ≤
          (fun x ↦ -(h / p) * (x - p)) (inner ℝ u (Q - B))} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    set x := inner ℝ u (Q - B)
    have hd0 : 0 ≤ dist Q (B + x • u) := dist_nonneg
    rw [mul_zero, sub_zero, ← le_div_iff₀ hp, mul_nonneg_iff_of_pos_left hh,
      show -(h / p) * (x - p) = h * (p - x) / p by ring]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ?_⟩, hd0, h2⟩, fun h ↦ ⟨h.1.1, h.2.2⟩⟩
    have := (le_div_iff₀ hp).1 (hd0.trans h2)
    rw [zero_mul] at this
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this hh)
  have hcont : Continuous fun x : ℝ ↦ -(h / p) * (x - p) := by fun_prop
  rw [hset, NyushiMath.volume_solid_of_revolution_axis hu hcont.continuousOn continuousOn_const
    hp.le (fun _ _ ↦ le_rfl)]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [integral_sq_linear]
    field_simp
    ring
  · intro x hx
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (by linarith [hx.2])

/-- (ii) 垂線の足 H が線分 BP の B の側の延長上にある（m < 0）とき：立体は底面の半径 h，高さ HP の円錐
から高さ HB の円錐を除いたもので，体積は πh²·HP/3 - πh²·HB/3 = πh²·BP/3。 -/
theorem volume_of_foot_outside {B u : Space} {m h p : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hm : m < 0)
    (hp : 0 < p) :
    (volume {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))}).toReal =
      π * h ^ 2 * p / 3 := by
  have hpm : 0 < p - m := by linarith
  have hhm : h / m < 0 := div_neg_of_pos_of_neg hh hm
  -- 直線 AP の高さから直線 AB の高さを引いた差。
  have hdiff (x : ℝ) : -(h / (p - m)) * (x - p) - h / m * (x - 0) =
      h * p / (-m * (p - m)) * (x - m) := by
    have := hm.ne
    field_simp
    ring
  have hcoef : 0 < h * p / (-m * (p - m)) := by
    have : 0 < -m := by linarith
    positivity
  have hset : {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))} =
      {Q | inner ℝ u (Q - B) ∈ Set.Icc m p ∧
        (fun x ↦ max (h / m * (x - 0)) 0) (inner ℝ u (Q - B)) ≤
          dist Q (B + inner ℝ u (Q - B) • u) ∧
        dist Q (B + inner ℝ u (Q - B) • u) ≤
          (fun x ↦ -(h / (p - m)) * (x - p)) (inner ℝ u (Q - B))} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff]
    set x := inner ℝ u (Q - B)
    have hd0 : 0 ≤ dist Q (B + x • u) := dist_nonneg
    rw [← div_le_iff_of_neg hm, ← le_div_iff₀ hpm, show h * x / m = h / m * (x - 0) by ring,
      show h * (p - x) / (p - m) = -(h / (p - m)) * (x - p) by ring]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨?_, ?_⟩, ⟨h1, hd0⟩, h2⟩, fun h ↦ ⟨h.2.1.1, h.2.2⟩⟩
    · have := sub_nonneg.2 (h1.trans h2)
      rw [hdiff] at this
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this hcoef)
    · have h3 := hd0.trans h2
      rw [show -(h / (p - m)) * (x - p) = h / (p - m) * (p - x) by ring] at h3
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h3 (by positivity))
  have hf : Continuous fun x : ℝ ↦ -(h / (p - m)) * (x - p) := by fun_prop
  have hg : Continuous fun x : ℝ ↦ max (h / m * (x - 0)) 0 := by fun_prop
  rw [hset, NyushiMath.volume_solid_of_revolution_axis hu hf.continuousOn hg.continuousOn
    (hm.trans hp).le (fun _ _ ↦ le_max_right _ _)]
  · have h1 : ∫ x in m..p, (-(h / (p - m)) * (x - p)) ^ 2 = h ^ 2 * (p - m) / 3 := by
      rw [integral_sq_linear]
      field_simp
      ring
    have h2 : ∫ x in m..0, max (h / m * (x - 0)) 0 ^ 2 = h ^ 2 * (-m) / 3 := by
      rw [intervalIntegral.integral_congr (g := fun x ↦ (h / m * (x - 0)) ^ 2),
        integral_sq_linear]
      · have := hm.ne
        field_simp
        ring
      · intro x hx
        rw [Set.uIcc_of_le hm.le] at hx
        have : 0 ≤ h / m * (x - 0) :=
          mul_nonneg_of_nonpos_of_nonpos hhm.le (by linarith [hx.2])
        simp only [max_eq_left this]
    have h3 : ∫ x in 0..p, max (h / m * (x - 0)) 0 ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
      intro x hx
      rw [Set.uIcc_of_le hp.le] at hx
      have : h / m * (x - 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hhm.le (by linarith [hx.1])
      simp only [max_eq_right this]
      ring
    have hf2 : Continuous fun x : ℝ ↦ (-(h / (p - m)) * (x - p)) ^ 2 := by fun_prop
    have hg2 : Continuous fun x : ℝ ↦ max (h / m * (x - 0)) 0 ^ 2 := by fun_prop
    rw [intervalIntegral.integral_sub (hf2.intervalIntegrable _ _) (hg2.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hg2.intervalIntegrable m 0)
      (hg2.intervalIntegrable 0 p), h1, h2, h3]
    ring
  · intro x hx
    refine max_le ?_ ?_
    · rw [← sub_nonneg, hdiff]
      exact mul_nonneg hcoef.le (by linarith [hx.1])
    · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) (by linarith [hx.2])

open EuclideanGeometry in
/-- sin θ > 0（θ = ∠APB は三角形の内角）。 -/
theorem sin_angle_pos {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    0 < sin (∠ A P B) := by
  refine sin_pos_of_not_collinear fun hcol ↦ ?_
  have hind := affineIndependent_of_setting h
  rw [affineIndependent_iff_not_collinear_set, Set.pair_comm B P] at hind
  exact hind hcol

open EuclideanGeometry in
/-- 直線 BC に，B を原点とし C の向きを正とする座標 x をとる（u はその向きの単位ベクトル）。
BP = 2t，AP = 2(1 - t)，θ = ∠APB から，A から直線 BC に下ろした垂線の足 H の座標は
m = 2t - 2(1 - t)cos θ，垂線の長さは h = 2(1 - t)sin θ である。△ABP を 1 回転させてできる立体を，
座標 x と直線 BC からの距離で表す。 -/
theorem exists_solid_eq {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    ∃ u : Space, ‖u‖ = 1 ∧ solid A B C P = {Q |
      dist Q (B + inner ℝ u (Q - B) • u) * (2 * t - 2 * (1 - t) * cos (∠ A P B)) ≤
        2 * (1 - t) * sin (∠ A P B) * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (2 * t - (2 * t - 2 * (1 - t) * cos (∠ A P B))) ≤
        2 * (1 - t) * sin (∠ A P B) * (2 * t - inner ℝ u (Q - B))} := by
  obtain ⟨hAP, -, hBP, -⟩ := dists h
  have hsin := sin_angle_pos h
  rw [part1 h] at hAP
  obtain ⟨-, ⟨-, hBC, -, -⟩, -, -, ⟨ht0, ht1⟩, -, ht⟩ := h
  have ht1' : 0 < 1 - t := by linarith
  set θ := ∠ A P B with hθ
  set u : Space := (1 / 2 : ℝ) • (C - B) with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, ← dist_eq_norm, dist_comm, hBC]
    norm_num
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hP : P - B = (2 * t) • u := by
    rw [ht, AffineMap.lineMap_apply_module', hudef]
    module
  -- PA→・u = -AP cos θ。
  have hin : inner ℝ u (A - P) = -(2 * (1 - t) * cos θ) := by
    have h1 : inner ℝ (A - P) (B - P) = cos θ * (2 * (1 - t) * (2 * t)) := by
      rw [hθ, EuclideanGeometry.angle, ← hAP, ← hBP, dist_eq_norm, dist_eq_norm]
      exact (InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - P) (B - P)).symm
    rw [show B - P = (-(2 * t)) • u by linear_combination (norm := module) -hP,
      real_inner_smul_right, real_inner_comm] at h1
    have : 2 * t * (inner ℝ u (A - P) + 2 * (1 - t) * cos θ) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  refine ⟨u, hu, solid_eq hu two_ne_zero (by positivity) (by positivity)
    (by rw [hudef]; module) hP ?_ ?_⟩
  · rw [show A - B = (A - P) + (2 * t) • u by rw [← hP]; abel, inner_add_right,
      real_inner_smul_right, hin, huu]
    ring
  · -- AH² = AP² - PH² = AP²(1 - cos²θ)。
    rw [show A - B - (2 * t - 2 * (1 - t) * cos θ) • u = (A - P) + (2 * (1 - t) * cos θ) • u by
        linear_combination (norm := module) hP,
      ← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_add_sq_real, real_inner_smul_right,
      real_inner_comm, hin, norm_smul, hu, ← dist_eq_norm, hAP, mul_one, Real.norm_eq_abs, sq_abs,
      mul_pow _ (sin θ), sin_sq]
    ring

open EuclideanGeometry in
/-- 体積の計算：h = 2(1 - t)sin θ，BP = 2t のとき πh²·BP/3 = (8/3)πt(1 - t)²sin²θ
= π(2 - (2t + 3/(8t)))。 -/
theorem cone_volume_eq {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    π * (2 * (1 - t) * sin (∠ A P B)) ^ 2 * (2 * t) / 3 =
      π * (2 - (2 * t + 3 / (8 * t))) := by
  obtain ⟨ht0, ht1⟩ := h.2.2.2.2.1
  have ht0' : t ≠ 0 := ht0.ne'
  have ht1' : 1 - t ≠ 0 := by linarith
  rw [mul_pow _ (sin _), sin_sq_angle h]
  field_simp
  ring

open EuclideanGeometry in
/-- cos θ = (8(t - 1/2)² + 1)/(8t(1 - t)) > 0 より θ は鋭角で，H は半直線 PB の上にある。よって
(i) H が B と P の間にある場合と (ii) H が線分 BP の B の側の延長上にある場合（と，境目の H = B の場合）
だけで，どの場合も V = πh²·BP/3 = π(2 - (2t + 3/(8t)))。 -/
theorem volume_solid {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
    (volume (solid A B C P)).toReal = π * (2 - (2 * t + 3 / (8 * t))) := by
  obtain ⟨u, hu, hsolid⟩ := exists_solid_eq h
  rw [hsolid, ← cone_volume_eq h]
  obtain ⟨ht0, ht1⟩ := h.2.2.2.2.1
  have ht1' : 0 < 1 - t := by linarith
  have hh : 0 < 2 * (1 - t) * sin (∠ A P B) := mul_pos (by positivity) (sin_angle_pos h)
  have hcos : 0 < cos (∠ A P B) := by
    rw [cos_angle h, show 8 * t ^ 2 - 8 * t + 3 = 8 * (t - 1 / 2) ^ 2 + 1 by ring]
    positivity
  have hmp : 2 * t - 2 * (1 - t) * cos (∠ A P B) < 2 * t := by
    have : 0 < 2 * (1 - t) * cos (∠ A P B) := by positivity
    linarith
  rcases lt_trichotomy (2 * t - 2 * (1 - t) * cos (∠ A P B)) 0 with hm | hm | hm
  · exact volume_of_foot_outside hu hh hm (by positivity)
  · rw [hm]
    exact volume_of_foot_eq hu hh (by positivity)
  · exact volume_of_foot_inside hu hh hm hmp

/-- 相加平均と相乗平均の関係：t > 0 のとき 2t + 3/(8t) ≧ 2√(2t·3/(8t)) = √3。 -/
theorem sqrt_three_le {t : ℝ} (ht : 0 < t) : √3 ≤ 2 * t + 3 / (8 * t) := by
  have h1 : 0 < 3 / (8 * t) := by positivity
  have h2 : 2 * t * (3 / (8 * t)) = 3 / 4 := by
    field_simp
    norm_num
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (2 * t - 3 / (8 * t))]

/-- 等号は 2t = 3/(8t)，すなわち t = √3/4 のとき成り立ち，これは 1/4 < t < 3/4 を満たす。 -/
theorem sqrt_three_eq :
    √3 / 4 ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∧ 2 * (√3 / 4) + 3 / (8 * (√3 / 4)) = √3 := by
  have h0 : 0 < √3 := by positivity
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  field_simp
  linarith

/-- (3) V の最大値は π(2 - √3)。 -/
theorem part3 : IsGreatest volumes (π * (2 - √3)) := by
  constructor
  · obtain ⟨ht, heq⟩ := sqrt_three_eq
    obtain ⟨A, B, C, D, P, h⟩ := exists_setting_of_mem ht
    exact ⟨_, _, A, B, C, D, P, h, by rw [volume_solid h, heq]⟩
  · rintro V ⟨s, t, A, B, C, D, P, h, rfl⟩
    rw [volume_solid h]
    exact mul_le_mul_of_nonneg_left (by linarith [sqrt_three_le h.2.2.2.2.1.1]) pi_pos.le

namespace Alt.LawOfCosines

open EuclideanGeometry in
/-- (1) 別解（余弦定理）：θ = ∠APB = ∠CPD（対頂角）とおき，AB² = CD² を △ABP，△CDP の余弦定理で
書くと (s + t - 1)(1 - cos θ) = 0。cos θ ≠ 1 だから s = 1 - t。 -/
theorem part1 {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) : s = 1 - t := by
  obtain ⟨hAP, hPD, hBP, hPC⟩ := dists h
  obtain ⟨hPAD, hPBC⟩ := sbtw_of_setting h
  have hθ : ∠ C P D = ∠ A P B := by
    rw [angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi hPAD.angle₁₂₃_eq_pi hPBC.angle₁₂₃_eq_pi,
      angle_comm]
  have hsin := sin_angle_pos h
  have h1 := law_cos A P B
  have h2 := law_cos C P D
  rw [hAP, hBP, h.2.1.2.2.1] at h1
  rw [hθ, dist_comm C P, dist_comm D P, hPC, hPD, h.2.1.2.2.2] at h2
  have hcos : cos (∠ A P B) ≠ 1 := by
    intro hc
    rw [cos_eq_one_iff_angle_eq_zero] at hc
    rw [hc, sin_zero] at hsin
    exact hsin.false
  have h3 : (s + t - 1) * (1 - cos (∠ A P B)) = 0 := by linarith
  linarith [(mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hcos.symm)]

end Alt.LawOfCosines

namespace Alt.Shell

/-- バウムクーヘン分割：直線 BP からの距離が r（0 ≦ r ≦ h）の円筒面で切ると，直線 BP に平行な
切り口の長さは，A の垂線の足 H の位置によらず p(1 - r/h)（p = BP）。よって体積は
2π∫_0^h r·p(1 - r/h) dr = πh²p/3。 -/
theorem volume_eq {B u : Space} {m h p : ℝ} (hu : ‖u‖ = 1) (hh : 0 < h) (hp : 0 < p) :
    (volume {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
      dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))}).toReal =
      π * h ^ 2 * p / 3 := by
  set S := {Q | dist Q (B + inner ℝ u (Q - B) • u) * m ≤ h * inner ℝ u (Q - B) ∧
    dist Q (B + inner ℝ u (Q - B) • u) * (p - m) ≤ h * (p - inner ℝ u (Q - B))}
  -- 平行移動と鏡映で直線 BP を y 軸に移す。
  set e : Space := EuclideanSpace.single 1 1
  have he : ‖e‖ = ‖u‖ := by simp [e, hu]
  set R := Submodule.reflection (ℝ ∙ (e - u))ᗮ
  have hRe : R e = u := Submodule.reflection_sub he
  have hx (q : Space) : inner ℝ u (B + R q - B) = q 1 := by
    rw [add_sub_cancel_left, ← hRe, LinearIsometryEquiv.inner_map_map,
      EuclideanSpace.inner_single_left]
    simp
  have hd (q : Space) : dist (B + R q) (B + q 1 • u) = √(q 0 ^ 2 + q 2 ^ 2) := by
    rw [dist_add_left, dist_eq_norm, ← hRe, ← LinearIsometryEquiv.map_smul,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    simp [e]
  have hvol : volume S = volume ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : Space)) ⁻¹'
      ((fun q ↦ R q) ⁻¹' ((fun q ↦ B + q) ⁻¹' S))) := by
    rw [NyushiMath.volume_preimage_toLp_fin_three,
      R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding,
      measure_preimage_add]
  have hset : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : Space)) ⁻¹'
      ((fun q ↦ R q) ⁻¹' ((fun q ↦ B + q) ⁻¹' S)) =
      {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Set.Icc 0 h ∧
        q.2.1 ∈ Set.Icc ((fun r ↦ r * m / h) √(q.1 ^ 2 + q.2.2 ^ 2))
          ((fun r ↦ p - r * (p - m) / h) √(q.1 ^ 2 + q.2.2 ^ 2))} := by
    ext q
    have hdq := hd !₂[q.1, q.2.1, q.2.2]
    simp only [Matrix.cons_val] at hdq
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hx, Set.mem_Icc, Matrix.cons_val, hdq]
    set r := √(q.1 ^ 2 + q.2.2 ^ 2)
    have hr : 0 ≤ r := sqrt_nonneg _
    rw [div_le_iff₀ hh, le_sub_comm, div_le_iff₀ hh, mul_comm q.2.1, mul_comm (p - q.2.1)]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hr, ?_⟩, h1, h2⟩, fun h ↦ h.2⟩
    exact le_of_mul_le_mul_right (by linarith : r * p ≤ h * p) hp
  rw [hvol, hset, NyushiMath.volume_shell (f := fun r ↦ p - r * (p - m) / h)
    (g := fun r ↦ r * m / h) (by fun_prop) (by fun_prop) le_rfl hh.le]
  · have : ∀ r : ℝ, r * (p - r * (p - m) / h - r * m / h) = p * r - p / h * r ^ 2 := by
      intro r
      field_simp
      ring
    simp only [this]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    field_simp
    norm_num
    ring
  · intro r hr
    have : p - r * (p - m) / h - r * m / h = p * (h - r) / h := by
      field_simp
      ring
    rw [← sub_nonneg, this]
    exact div_nonneg (mul_nonneg hp.le (by linarith [hr.2])) hh.le

/-- (3) 別解（バウムクーヘン分割）：直線 BC を軸とする円筒で分割すると，垂線の足 H の位置による
場合分けをせずに V = πh²·BP/3 が得られる。V = π(2 - (2t + 3/(8t))) の最大値は π(2 - √3)。 -/
theorem part3 : IsGreatest volumes (π * (2 - √3)) := by
  have hV {s t : ℝ} {A B C D P : Space} (h : Setting s t A B C D P) :
      (volume (solid A B C P)).toReal = π * (2 - (2 * t + 3 / (8 * t))) := by
    obtain ⟨u, hu, hsolid⟩ := exists_solid_eq h
    obtain ⟨ht0, ht1⟩ := h.2.2.2.2.1
    rw [hsolid, ← cone_volume_eq h]
    exact volume_eq hu (mul_pos (by linarith) (sin_angle_pos h)) (by positivity)
  constructor
  · obtain ⟨ht, heq⟩ := sqrt_three_eq
    obtain ⟨A, B, C, D, P, h⟩ := exists_setting_of_mem ht
    exact ⟨_, _, A, B, C, D, P, h, by rw [hV h, heq]⟩
  · rintro V ⟨s, t, A, B, C, D, P, h, rfl⟩
    rw [hV h]
    exact mul_le_mul_of_nonneg_left (by linarith [sqrt_three_le h.2.2.2.2.1.1]) pi_pos.le

end Alt.Shell

end NyushiMath.Waseda.Y2025.Commerce.Problem03
