module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Vector

/-!
# 九州大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem01

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := 0

/-- 点 P(1, 0, √3)。 -/
noncomputable def P : Space := !₂[1, 0, √3]

/-- 球 S：原点 O を中心とする半径 3 の球面。 -/
noncomputable def S : Set Space := Metric.sphere O 3

/-- 平面 T は直線 OP と直交する平面：T の方向が直線 OP の方向の直交補空間。 -/
def IsPerpOP (T : AffineSubspace ℝ Space) : Prop :=
  T.direction = (line[ℝ, O, P]).directionᗮ

/-- 平面 T と S の共通部分。 -/
noncomputable def C (T : AffineSubspace ℝ Space) : Set Space := (T : Set Space) ∩ S

/-- T と S の共通部分は，中心 c，半径 1 の円：c は T 上の点で，共通部分は T 上の点で c からの
距離が 1 であるもの全体。 -/
def IsUnitCircle (T : AffineSubspace ℝ Space) (c : Space) : Prop :=
  c ∈ T ∧ C T = (T : Set Space) ∩ Metric.sphere c 1

/-- 設定：T₁，T₂ は直線 OP と直交する相異なる2つの平面，C₁ = T₁ ∩ S，C₂ = T₂ ∩ S は
どちらも半径 1 の円で，その中心 c₁，c₂ の z 座標はそれぞれ正，負。 -/
def Setting (T₁ T₂ : AffineSubspace ℝ Space) (c₁ c₂ : Space) : Prop :=
  IsPerpOP T₁ ∧ IsPerpOP T₂ ∧ T₁ ≠ T₂ ∧ IsUnitCircle T₁ c₁ ∧ IsUnitCircle T₂ c₂ ∧
    0 < c₁ 2 ∧ c₂ 2 < 0

/-- 円 C₁，C₂ を底面とする円柱の側面：C₁ 上の点 X と C₂ 上の点 Y で，XY が中心を結ぶ線分と
平行で同じ長さ（Y - X = c₂ - c₁）であるものを結ぶ線分（母線）の和集合。 -/
def lateral (T₁ T₂ : AffineSubspace ℝ Space) (c₁ c₂ : Space) : Set Space :=
  {Q | ∃ X ∈ C T₁, ∃ Y ∈ C T₂, Y - X = c₂ - c₁ ∧ Q ∈ segment ℝ X Y}

/-- 平面 z = 0。 -/
def zPlane : Set Space := {X | X 2 = 0}

open RealInnerProductSpace

/-- P との内積の成分表示：⟪P, v⟫ =（x 成分）+ √3 ·（z 成分）。 -/
theorem inner_P (v : Space) : ⟪P, v⟫ = v 0 + √3 * v 2 := by
  simp [P, NyushiMath.inner_eq_fin_three]

/-- |OP|² = 4。 -/
theorem inner_P_self : ⟪P, P⟫ = 4 := by
  rw [inner_P]
  simp [P]
  norm_num

/-- ベクトル v が直線 OP と直交する平面の方向にあることは，⟪P, v⟫ = 0 と同値。 -/
theorem mem_perp_iff (v : Space) : v ∈ (line[ℝ, O, P]).directionᗮ ↔ ⟪P, v⟫ = 0 := by
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [O, inner_neg_left]

/-- 三平方の定理：直線 OP 上の点 H = k P と，HX が OP と直交する点 X = H + v について
OX² = OH² + HX²（OH² = 4k²）。 -/
theorem norm_smul_P_add_sq (k : ℝ) {v : Space} (hv : ⟪P, v⟫ = 0) :
    ‖k • P + v‖ ^ 2 = 4 * k ^ 2 + ‖v‖ ^ 2 := by
  have hP : ‖P‖ ^ 2 = 4 := by rw [← real_inner_self_eq_norm_sq, inner_P_self]
  rw [NyushiMath.norm_smul_add_sq, hv, hP]
  ring

/-- 直線 OP 上の点 k P（k² = 2）を通り直線 OP と直交する平面と S の共通部分は，
k P を中心とする半径 1 の円。 -/
theorem isUnitCircle_mk' {k : ℝ} (hk : k ^ 2 = 2) :
    IsUnitCircle (AffineSubspace.mk' (k • P) (line[ℝ, O, P]).directionᗮ) (k • P) := by
  refine ⟨AffineSubspace.self_mem_mk' _ _, ?_⟩
  -- 中心 O と平面の距離は OH = |k| OP = √8（H = k P は O から平面に下ろした垂線の足）
  have hd : dist O (k • P) ^ 2 = 8 := by
    rw [dist_comm, dist_eq_norm, O, sub_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hk,
      ← real_inner_self_eq_norm_sq, inner_P_self]
    norm_num
  -- 平面と S の交わりは，H を中心とする半径 √(3² - OH²) = 1 の円
  rw [C, S, NyushiMath.inter_sphere_eq_inter_sphere_foot _ (AffineSubspace.self_mem_mk' _ _) ?_
    (by nlinarith [dist_nonneg (x := O) (y := k • P)]), hd]
  · norm_num
  · rw [AffineSubspace.direction_mk', Submodule.orthogonal_orthogonal,
      show O - k • P = (-k) • (P -ᵥ O) by simp [O]]
    exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
      (right_mem_affineSpan_pair ℝ O P) (left_mem_affineSpan_pair ℝ O P))

/-- 条件を満たす平面 T₁，T₂ と円の中心 c₁，c₂ が存在する。 -/
theorem exists_setting : ∃ T₁ T₂ c₁ c₂, Setting T₁ T₂ c₁ c₂ := by
  refine ⟨AffineSubspace.mk' (√2 • P) (line[ℝ, O, P]).directionᗮ,
    AffineSubspace.mk' ((-√2) • P) (line[ℝ, O, P]).directionᗮ, √2 • P, (-√2) • P,
    AffineSubspace.direction_mk' _ _, AffineSubspace.direction_mk' _ _, ?_,
    isUnitCircle_mk' (by simp), isUnitCircle_mk' (by simp), ?_, ?_⟩
  · intro hT
    have h := AffineSubspace.self_mem_mk' (√2 • P) (line[ℝ, O, P]).directionᗮ
    rw [hT, AffineSubspace.mem_mk', vsub_eq_sub, ← sub_smul, mem_perp_iff, inner_smul_right,
      inner_P_self] at h
    have : (0 : ℝ) < √2 := by positivity
    linarith
  · simp [P]
  · simp [P]

/-- 円の中心 c から T の方向に長さ 1 だけ進んだ点は円 C 上にあるので，S 上にある：
⟪P, v⟫ = 0，‖v‖ = 1 なら ‖c + v‖ = 3。 -/
theorem norm_center_add {T : AffineSubspace ℝ Space} {c : Space} (hT : IsPerpOP T)
    (hc : IsUnitCircle T c) {v : Space} (hv : ⟪P, v⟫ = 0) (hv1 : ‖v‖ = 1) : ‖c + v‖ = 3 := by
  have hmem : c + v ∈ C T := by
    rw [hc.2]
    refine ⟨?_, ?_⟩
    · have hd : v ∈ T.direction := by rw [hT, mem_perp_iff]; exact hv
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hd hc.1
    · simp [hv1]
  simpa [S, O, Metric.mem_sphere, dist_eq_norm] using hmem.2

/-- 円の中心 c は，T の方向の長さ 1 のベクトル v と直交し，|Oc|² = 8：c ± v がともに S 上に
あることから。 -/
theorem inner_center_eq_zero_and_norm_sq {T : AffineSubspace ℝ Space} {c : Space}
    (hT : IsPerpOP T) (hc : IsUnitCircle T c) {v : Space} (hv : ⟪P, v⟫ = 0) (hv1 : ‖v‖ = 1) :
    ⟪c, v⟫ = 0 ∧ ‖c‖ ^ 2 = 8 := by
  have h1 := norm_center_add hT hc hv hv1
  have h2 := norm_center_add hT hc (v := -v) (by simp [inner_neg_right, hv]) (by simp [hv1])
  rw [← sub_eq_add_neg] at h2
  have e1 := norm_add_sq_real c v
  have e2 := norm_sub_sq_real c v
  rw [h1, hv1] at e1
  rw [h2, hv1] at e2
  constructor <;> linarith

/-- 円の中心は直線 OP 上で O からの距離が 2√2 の点：(√2, 0, √6) または (-√2, 0, -√6)。 -/
theorem center_eq {T : AffineSubspace ℝ Space} {c : Space} (hT : IsPerpOP T)
    (hc : IsUnitCircle T c) : c = !₂[√2, 0, √6] ∨ c = !₂[-√2, 0, -√6] := by
  obtain ⟨he, hn⟩ := inner_center_eq_zero_and_norm_sq hT hc (v := !₂[0, 1, 0])
    (by rw [inner_P]; simp)
    (by simp [NyushiMath.norm_eq_fin_three])
  obtain ⟨hw, -⟩ := inner_center_eq_zero_and_norm_sq hT hc (v := !₂[√3 / 2, 0, -1 / 2])
    (by rw [inner_P]; simp; ring_nf)
    (by rw [NyushiMath.norm_eq_fin_three, Real.sqrt_eq_one]; norm_num [div_pow])
  simp only [NyushiMath.inner_eq_fin_three, Fin.isValue, Matrix.cons_val_zero, mul_zero,
    Matrix.cons_val_one, mul_one, zero_add, Matrix.cons_val, add_zero] at he hw
  rw [NyushiMath.norm_sq_eq_fin_three, he] at hn
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc2 : c 2 = √3 * c 0 := by nlinarith
  have hc0 : c 0 ^ 2 = √2 ^ 2 := by rw [hc2] at hn; rw [Real.sq_sqrt (by norm_num)]; nlinarith
  have h6 : √3 * √2 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc0 with h | h
  · left
    ext i
    fin_cases i <;> simp [h, he, hc2, h6]
  · right
    ext i
    fin_cases i <;> simp [h, he, hc2, ← h6]

/-- (1) 円 C₁ の中心は (√2, 0, √6)，円 C₂ の中心は (-√2, 0, -√6)。 -/
theorem part1 {T₁ T₂ : AffineSubspace ℝ Space} {c₁ c₂ : Space} (h : Setting T₁ T₂ c₁ c₂) :
    c₁ = !₂[√2, 0, √6] ∧ c₂ = !₂[-√2, 0, -√6] := by
  obtain ⟨hT₁, hT₂, -, hc₁, hc₂, hz₁, hz₂⟩ := h
  have h6 : (0 : ℝ) < √6 := by positivity
  refine ⟨(center_eq hT₁ hc₁).resolve_right ?_, (center_eq hT₂ hc₂).resolve_left ?_⟩
  · rintro rfl
    simp at hz₁
    linarith
  · rintro rfl
    simp at hz₂
    linarith

/-- 円 C = T ∩ S 上の点 X は，X - c が直線 OP と直交し，|X - c| = 1 となる点。 -/
theorem mem_C_iff {T : AffineSubspace ℝ Space} {c : Space} (hT : IsPerpOP T)
    (hc : IsUnitCircle T c) (X : Space) : X ∈ C T ↔ ⟪P, X - c⟫ = 0 ∧ ‖X - c‖ = 1 := by
  rw [hc.2, Set.mem_inter_iff, SetLike.mem_coe,
    ← AffineSubspace.vsub_right_mem_direction_iff_mem hc.1 X, hT, mem_perp_iff, vsub_eq_sub,
    Metric.mem_sphere, dist_eq_norm]

/-- (1) の中心は直線 OP 上の点 ±√2 P。 -/
theorem centers_eq_smul {T₁ T₂ : AffineSubspace ℝ Space} {c₁ c₂ : Space}
    (h : Setting T₁ T₂ c₁ c₂) : c₁ = √2 • P ∧ c₂ = (-√2) • P := by
  obtain ⟨h₁, h₂⟩ := part1 h
  have h6 : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  refine ⟨h₁ ▸ ?_, h₂ ▸ ?_⟩ <;>
  · ext i
    fin_cases i <;> simp [P, h6]

/-- 円柱の側面は，直線 OP 上の点 H = s P から OP と垂直な向きに距離 1 の点 Q で，H が
2つの底面の中心 ±√2 P の間にある（|s| ≤ √2）もの全体。 -/
theorem mem_lateral_iff {T₁ T₂ : AffineSubspace ℝ Space} {c₁ c₂ : Space}
    (h : Setting T₁ T₂ c₁ c₂) (Q : Space) :
    Q ∈ lateral T₁ T₂ c₁ c₂ ↔ ∃ s, |s| ≤ √2 ∧ ⟪P, Q - s • P⟫ = 0 ∧ ‖Q - s • P‖ = 1 := by
  obtain ⟨h₁, h₂⟩ := centers_eq_smul h
  obtain ⟨hT₁, hT₂, -, hc₁, hc₂, -, -⟩ := h
  have h2 : (0 : ℝ) < √2 := by positivity
  constructor
  · rintro ⟨X, hX, Y, -, hXY, hQ⟩
    rw [mem_C_iff hT₁ hc₁] at hX
    rw [segment_eq_image'] at hQ
    obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hQ
    have key : X + t • (Y - X) - (√2 - 2 * √2 * t) • P = X - c₁ := by
      rw [hXY, h₁, h₂]
      module
    refine ⟨√2 - 2 * √2 * t, abs_le.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [key]
    exact hX
  · rintro ⟨s, hs, hsP, hs₁⟩
    refine ⟨√2 • P + (Q - s • P), ?_, (-√2) • P + (Q - s • P), ?_, ?_, ?_⟩
    · rw [mem_C_iff hT₁ hc₁, h₁, add_sub_cancel_left]
      exact ⟨hsP, hs₁⟩
    · rw [mem_C_iff hT₂ hc₂, h₂, add_sub_cancel_left]
      exact ⟨hsP, hs₁⟩
    · rw [h₁, h₂]
      module
    · obtain ⟨hs₀, hs₁⟩ := abs_le.mp hs
      rw [segment_eq_image']
      refine ⟨(√2 - s) / (2 * √2), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        linarith
      · have e : √2 - (√2 - s) / (2 * √2) * (2 * √2) = s := by
          field_simp
          ring
        calc √2 • P + (Q - s • P) + ((√2 - s) / (2 * √2)) •
              ((-√2) • P + (Q - s • P) - (√2 • P + (Q - s • P)))
            = (√2 - (√2 - s) / (2 * √2) * (2 * √2)) • P + (Q - s • P) := by module
          _ = Q := by rw [e]; abel

/-- 直線 OP 上の点 H = s P について，HQ ⊥ OP となるのは s = ⟪P, Q⟫ / 4 のとき（H は Q から
直線 OP に下ろした垂線の足）。 -/
theorem inner_sub_smul_eq_zero_iff (Q : Space) (s : ℝ) :
    ⟪P, Q - s • P⟫ = 0 ↔ s = ⟪P, Q⟫ / 4 := by
  rw [inner_sub_right, inner_smul_right, inner_P_self]
  constructor <;> intro h <;> linarith

/-- 点 Q と直線 OP の距離の2乗：H を垂線の足とすると，三角形 OHQ で HQ² = OQ² - OH² =
|Q|² - ⟪P, Q⟫² / 4。 -/
theorem norm_sub_foot_sq (Q : Space) :
    ‖Q - (⟪P, Q⟫ / 4) • P‖ ^ 2 = ‖Q‖ ^ 2 - ⟪P, Q⟫ ^ 2 / 4 := by
  have h := norm_smul_P_add_sq (⟪P, Q⟫ / 4) ((inner_sub_smul_eq_zero_iff Q _).mpr rfl)
  rw [add_sub_cancel] at h
  rw [h]
  ring

/-- (2) 円柱の側面を平面 z = 0 で切った切り口は，曲線 (3/4)x² + y² = 1，z = 0。 -/
theorem part2 {T₁ T₂ : AffineSubspace ℝ Space} {c₁ c₂ : Space} (h : Setting T₁ T₂ c₁ c₂) :
    lateral T₁ T₂ c₁ c₂ ∩ zPlane = {X | X 2 = 0 ∧ 3 / 4 * X 0 ^ 2 + X 1 ^ 2 = 1} := by
  ext Q
  simp only [Set.mem_inter_iff, zPlane, Set.mem_ofPred_eq, mem_lateral_iff h]
  have hd := norm_sub_foot_sq Q
  have hcoord (hz : Q 2 = 0) : ‖Q‖ ^ 2 - ⟪P, Q⟫ ^ 2 / 4 = 3 / 4 * Q 0 ^ 2 + Q 1 ^ 2 := by
    rw [NyushiMath.norm_sq_eq_fin_three Q, inner_P, hz]
    ring
  constructor
  · rintro ⟨⟨s, -, hsP, hs₁⟩, hz⟩
    rw [inner_sub_smul_eq_zero_iff] at hsP
    subst hsP
    rw [hs₁, hcoord hz] at hd
    exact ⟨hz, by linarith⟩
  · rintro ⟨hz, hQ⟩
    refine ⟨⟨⟪P, Q⟫ / 4, ?_, (inner_sub_smul_eq_zero_iff Q _).mpr rfl, ?_⟩, hz⟩
    · rw [inner_P, hz]
      apply Real.abs_le_sqrt
      nlinarith
    · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hd, hcoord hz, hQ]

end NyushiMath.Kyushu.Y2026.Science.Problem01
