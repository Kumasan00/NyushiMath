module

public import Mathlib
import NyushiMath.Lib.Apollonius
import NyushiMath.Lib.Coordinate

/-!
# 浜松医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2026.Medicine.Problem03

open RealInnerProductSpace EuclideanGeometry

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 条件：a，b，c は互いに異なる正の定数，OA = a，OB = b で，3点 O，A，B はこの順に一直線上に並ぶ。
（点 C の条件 OC = c は，C を動かすので別に書く。） -/
def Setting (a b c : ℝ) (O A B : Space) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ dist O A = a ∧ dist O B = b ∧ Sbtw ℝ O A B

/-- (1) の条件：OC = c を満たす点 C のとり方に関係なく，比 AC/BC は一定の値 r である。 -/
def IsConstRatio (c : ℝ) (O A B : Space) (r : ℝ) : Prop :=
  ∀ C, dist O C = c → dist A C / dist B C = r

/-- (2) の条件：D は線分 OB を 3 : 1 に内分する点で，OD = c，OB : OD = OD : OA。 -/
def IsD (c : ℝ) (O A B D : Space) : Prop :=
  D = AffineMap.lineMap O B (3 / 4 : ℝ) ∧ dist O D = c ∧
    dist O B / dist O D = dist O D / dist O A

/-- 0 < a < b で，c が a，b と異なる正の数なら，条件を満たす点 O，A，B が存在する。 -/
theorem exists_setting {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hbc : b ≠ c)
    (hca : c ≠ a) : ∃ O A B, Setting a b c O A B := by
  have hb := ha.trans hab
  refine ⟨!₂[0, 0, 0], !₂[a, 0, 0], !₂[b, 0, 0], ha, hb, hc, hab.ne, hbc, hca, ?_, ?_,
    ⟨a / b, ⟨by positivity, (div_le_one hb).2 hab.le⟩, ?_⟩, ?_, ?_⟩
  · rw [NyushiMath.vec_dist_fin_three]
    simp [Real.sqrt_sq ha.le]
  · rw [NyushiMath.vec_dist_fin_three]
    simp [Real.sqrt_sq hb.le]
  · rw [AffineMap.lineMap_apply_module, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
      NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, by ring, by ring⟩
    field_simp
    ring
  · rw [Ne, NyushiMath.vec_eq_iff_fin_three]
    exact fun h ↦ ha.ne' h.1
  · rw [Ne, NyushiMath.vec_eq_iff_fin_three]
    exact fun h ↦ hab.ne h.1

/-- (2) の条件を満たす a，b，c と点 O，A，B，C，D が存在する。 -/
theorem exists_isD :
    ∃ a b c O A B C D, Setting a b c O A B ∧ dist O C = c ∧ IsD c O A B D := by
  -- (a, b, c) = (9, 16, 12)，O(0, 0, 0)，A(9, 0, 0)，B(16, 0, 0)，C(0, 12, 0)，D(12, 0, 0)。
  have h9 : dist (!₂[0, 0, 0] : Space) !₂[9, 0, 0] = 9 := by
    rw [NyushiMath.vec_dist_fin_three, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h16 : dist (!₂[0, 0, 0] : Space) !₂[16, 0, 0] = 16 := by
    rw [NyushiMath.vec_dist_fin_three, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h12 : dist (!₂[0, 0, 0] : Space) !₂[12, 0, 0] = 12 := by
    rw [NyushiMath.vec_dist_fin_three, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  refine ⟨9, 16, 12, !₂[0, 0, 0], !₂[9, 0, 0], !₂[16, 0, 0], !₂[0, 12, 0], !₂[12, 0, 0],
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h9, h16,
      ⟨9 / 16, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, h12, ?_⟩
  · rw [AffineMap.lineMap_apply_module, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
      NyushiMath.vec_eq_iff_fin_three]
    norm_num
  · rw [Ne, NyushiMath.vec_eq_iff_fin_three]
    norm_num
  · rw [Ne, NyushiMath.vec_eq_iff_fin_three]
    norm_num
  · rw [NyushiMath.vec_dist_fin_three, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  · rw [AffineMap.lineMap_apply_module, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
      NyushiMath.vec_eq_iff_fin_three]
    norm_num
  · rw [h16, h12, h9]
    norm_num

/-- O を原点とし，半直線 OA を x 軸の正の部分にとる：x 軸の向きの単位ベクトルを u とすると，
A，B の x 座標は a，b（OA→ = au，OB→ = bu）。 -/
theorem exists_unit {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B) :
    ∃ u : Space, ‖u‖ = 1 ∧ A = O + a • u ∧ B = O + b • u := by
  obtain ⟨ha, hb, _, _, _, _, hA, hB, hO, _, _⟩ := h
  have hA' : ‖A - O‖ = a := by rw [← dist_eq_norm, dist_comm, hA]
  have hB' : ‖B - O‖ = b := by rw [← dist_eq_norm, dist_comm, hB]
  have hray : a • (B - O) = b • (A - O) := by
    have := sameRay_iff_norm_smul_eq.1 hO.sameRay_vsub_left
    rwa [vsub_eq_sub, vsub_eq_sub, hA', hB'] at this
  refine ⟨a⁻¹ • (A - O), ?_, ?_, ?_⟩
  · rw [norm_smul, hA', Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
  · rw [smul_inv_smul₀ ha.ne', add_sub_cancel]
  · rw [smul_comm, ← hray, inv_smul_smul₀ ha.ne', add_sub_cancel]

/-- OP→ = pu，OC = c で，C の x 座標を x（= u·OC→）とすると，PC² = p² + c² - 2px。 -/
theorem dist_sq_eq {c p : ℝ} {O C u : Space} (hu : ‖u‖ = 1) (hC : dist O C = c) :
    dist (O + p • u) C ^ 2 = p ^ 2 + c ^ 2 - 2 * p * ⟪u, C - O⟫ := by
  have hC' : ‖C - O‖ = c := by rw [← dist_eq_norm, dist_comm, hC]
  rw [dist_eq_norm, show O + p • u - C = p • u - (C - O) by abel, norm_sub_sq_real, norm_smul, hu,
    hC', real_inner_smul_left, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- OB ≠ OC だから B ≠ C，つまり BC > 0。 -/
theorem dist_pos_of_setting {a b c : ℝ} {O A B C : Space} (h : Setting a b c O A B)
    (hC : dist O C = c) : 0 < dist B C := by
  obtain ⟨_, _, _, _, hbc, _, _, hB, _⟩ := h
  refine dist_pos.2 ?_
  rintro rfl
  exact hbc (hB.symm.trans hC)

/-- 比 AC/BC が一定の値 r なら，a² + c² - 2ax = r²(b² + c² - 2bx) が C の x 座標 x によらず
成り立つので，係数を比べて r²b = a，a² + c² = r²(b² + c²)
（x = c，-c となる C について比べればよい）。 -/
theorem coeff_eq_of_isConstRatio {a b c r : ℝ} {O A B : Space} (h : Setting a b c O A B)
    (hr : IsConstRatio c O A B r) : r ^ 2 * b = a ∧ a ^ 2 + c ^ 2 = r ^ 2 * (b ^ 2 + c ^ 2) := by
  obtain ⟨u, hu, hA, hB⟩ := exists_unit h
  have hc : 0 < c := h.2.2.1
  have key (x : ℝ) (hx : |x| = c) :
      a ^ 2 + c ^ 2 - 2 * a * x = r ^ 2 * (b ^ 2 + c ^ 2 - 2 * b * x) := by
    have hC : dist O (O + x • u) = c := by
      rw [dist_self_add_right, norm_smul, hu, mul_one, Real.norm_eq_abs, hx]
    have hAB := (div_eq_iff (dist_pos_of_setting h hC).ne').1 (hr _ hC)
    have hx' : ⟪u, O + x • u - O⟫ = x := by
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    have hA2 := dist_sq_eq (p := a) hu hC
    have hB2 := dist_sq_eq (p := b) hu hC
    rw [← hA, hx'] at hA2
    rw [← hB, hx'] at hB2
    rw [← hA2, ← hB2, hAB, mul_pow]
  have h1 := key c (abs_of_pos hc)
  have h2 := key (-c) (by rw [abs_neg, abs_of_pos hc])
  refine ⟨mul_left_cancel₀ hc.ne' ?_, ?_⟩ <;> linarith

/-- c² = ab のとき，AC² = a(a + b - 2x)，BC² = b(a + b - 2x) だから，C のとり方に関係なく
AC/BC = √(a/b)。 -/
theorem isConstRatio_of_sq_eq {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B)
    (habc : c ^ 2 = a * b) : IsConstRatio c O A B √(a / b) := by
  intro C hC
  obtain ⟨u, hu, hA, hB⟩ := exists_unit h
  have hb : 0 < b := h.2.1
  have hBC := dist_pos_of_setting h hC
  have hA2 := dist_sq_eq (p := a) hu hC
  have hB2 := dist_sq_eq (p := b) hu hC
  rw [← hA] at hA2
  rw [← hB] at hB2
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg dist_nonneg : 0 ≤ dist A C / dist B C), div_pow]
  congr 1
  rw [div_eq_div_iff (by positivity) hb.ne', hA2, hB2, habc]
  ring

/-- (1) 比 AC/BC が点 C のとり方に関係なく一定となる条件は c² = ab であり，このとき r = √(a/b)。 -/
theorem part1 {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B) :
    ((∃ r, IsConstRatio c O A B r) ↔ c ^ 2 = a * b) ∧
      ∀ r, IsConstRatio c O A B r → r = √(a / b) := by
  have hb : 0 < b := h.2.1
  have hab : a ≠ b := h.2.2.2.1
  refine ⟨⟨?_, fun habc ↦ ⟨_, isConstRatio_of_sq_eq h habc⟩⟩, fun r hr ↦ ?_⟩
  · -- r² = a/b を a² + c² = r²(b² + c²) に代入すると，(ab - c²)(a - b) = 0。
    rintro ⟨r, hr⟩
    obtain ⟨h1, h2⟩ := coeff_eq_of_isConstRatio h hr
    have : (a * b - c ^ 2) * (a - b) = 0 := by linear_combination b * h2 + (b ^ 2 + c ^ 2) * h1
    linarith [(mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)]
  · -- r は距離の比だから r ≧ 0 で，r² = a/b。
    obtain ⟨h1, _⟩ := coeff_eq_of_isConstRatio h hr
    have hr0 : 0 ≤ r := by
      obtain ⟨u, hu, _⟩ := exists_unit h
      have hC : dist O (O + c • u) = c := by
        rw [dist_self_add_right, norm_smul, hu, mul_one, Real.norm_of_nonneg h.2.2.1.le]
      rw [← hr _ hC]
      positivity
    rw [← Real.sqrt_sq hr0, (eq_div_iff hb.ne').2 h1]

/-- OD = c，OB : OD = OD : OA より b : c = c : a だから，c² = ab。D は線分 OB を 3 : 1 に内分する
から，c = 3b/4。 -/
theorem sq_eq_and_eq_of_isD {a b c : ℝ} {O A B D : Space} (h : Setting a b c O A B)
    (hD : IsD c O A B D) : c ^ 2 = a * b ∧ c = 3 / 4 * b := by
  obtain ⟨ha, _, hc, _, _, _, hA, hB, _⟩ := h
  obtain ⟨rfl, hDc, hratio⟩ := hD
  rw [hDc, hA, hB, div_eq_div_iff hc.ne' ha.ne'] at hratio
  rw [dist_left_lineMap, hB, Real.norm_of_nonneg (by norm_num)] at hDc
  exact ⟨by linarith, hDc.symm⟩

/-- (2) AC/BC = 3/4。 -/
theorem part2 {a b c : ℝ} {O A B C D : Space} (h : Setting a b c O A B) (hC : dist O C = c)
    (hD : IsD c O A B D) : dist A C / dist B C = 3 / 4 := by
  obtain ⟨habc, hcb⟩ := sq_eq_and_eq_of_isD h hD
  have hb : 0 < b := h.2.1
  -- ab = (3b/4)² より a/b = 9/16。
  have hab : a / b = (3 / 4) ^ 2 := by
    rw [div_eq_iff hb.ne']
    refine mul_right_cancel₀ hb.ne' ?_
    rw [← habc, hcb]
    ring
  rw [isConstRatio_of_sq_eq h habc C hC, hab, Real.sqrt_sq (by norm_num)]

namespace Alt.Similar

/-- c² = ab のとき，OA : OC = OC : OB で ∠AOC は共通だから △OAC ∽ △OCB。よって
AC : CB = OC : OB = c : b。C が直線 OA 上にあって三角形ができないときは，OC→ = tu（t² = c² = ab）
とおくと b·AC = |bt - ab| = |t||b - t| = c·BC となり，やはり成り立つ。 -/
theorem ratio_eq {a b c : ℝ} {O A B C : Space} (h : Setting a b c O A B) (hC : dist O C = c)
    (habc : c ^ 2 = a * b) : dist A C / dist B C = c / b := by
  obtain ⟨u, hu, hA, hB⟩ := exists_unit h
  have hBC := dist_pos_of_setting h hC
  obtain ⟨ha, hb, hc, _, _, _, hOA, hOB, hO, _, _⟩ := h
  rw [div_eq_div_iff hBC.ne' hb.ne']
  have hAO : A ≠ O := (dist_pos.1 (hOA ▸ ha)).symm
  by_cases hcol : Collinear ℝ {A, O, C}
  · obtain ⟨t, rfl⟩ : ∃ t : ℝ, C = O + t • u := by
      have hmem : C ∈ line[ℝ, O, A] :=
        hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAO.symm
      obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmem
      refine ⟨s * a, ?_⟩
      rw [hA, AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, add_comm]
    have hd (p q : ℝ) : dist (O + p • u) (O + q • u) = |p - q| := by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
    have ht : |t| = c := by
      rw [← hC, dist_self_add_right, norm_smul, hu, mul_one, Real.norm_eq_abs]
    have ht2 : t ^ 2 = a * b := by rw [← habc, ← ht, sq_abs]
    rw [hA, hB, hd, hd, ← ht, ← abs_of_pos hb, ← abs_mul, abs_of_pos hb, ← abs_mul, ← abs_neg]
    congr 1
    linear_combination ht2
  · -- 2辺の比 OA : OC = OC : OB とその間の角が等しいから，△AOC ∽ △COB。
    have hang : ∠ A O C = ∠ C O B := by rw [hO.angle_eq_left C hAO, angle_comm]
    have hcol' : ¬ Collinear ℝ {C, O, B} := by
      intro hcol'
      have hOB' : O ≠ B := dist_pos.1 (hOB ▸ hb)
      have hCmem : C ∈ line[ℝ, O, B] :=
        hcol'.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hOB'
      exact hcol (collinear_triple_of_mem_affineSpan_pair hO.mem_affineSpan
        (left_mem_affineSpan_pair ℝ O B) hCmem)
    have hsim : _root_.Similar ![A, O, C] ![C, O, B] := by
      refine similar_of_side_angle_side hcol hcol' hang ?_
      rw [dist_comm A O, dist_comm C O, hOA, hOB, hC, ← habc, sq]
    obtain ⟨k, _, hk⟩ := similar_iff_exists_pos_dist_eq.1 hsim
    have hAC : dist A C = k * dist C B := hk 0 2
    have hOC : dist O C = k * dist O B := hk 1 2
    rw [hC, hOB] at hOC
    rw [hAC, hOC, dist_comm C B]
    ring

/-- 直線 OA 上にあって OC = c となる2点 C について比 AC/BC を比べると，
|a - c| : |b - c| = (a + c) : (b + c) となり，c² = ab が必要。 -/
theorem sq_eq_of_isConstRatio {a b c r : ℝ} {O A B : Space} (h : Setting a b c O A B)
    (hr : IsConstRatio c O A B r) : c ^ 2 = a * b := by
  obtain ⟨u, hu, hA, hB⟩ := exists_unit h
  obtain ⟨ha, hb, hc, hab, hbc, _⟩ := h
  have hd (p q : ℝ) : dist (O + p • u) (O + q • u) = |p - q| := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hC (q : ℝ) (hq : |q| = c) : |a - q| / |b - q| = r := by
    rw [← hd, ← hd, ← hA, ← hB]
    refine hr _ ?_
    rw [dist_self_add_right, norm_smul, hu, mul_one, Real.norm_eq_abs, hq]
  have h1 := hC c (abs_of_pos hc)
  rw [← hC (-c) (by rw [abs_neg, abs_of_pos hc]), sub_neg_eq_add, sub_neg_eq_add,
    div_eq_div_iff (abs_pos.2 (sub_ne_zero.2 hbc)).ne' (by positivity), ← abs_mul, ← abs_mul,
    abs_eq_abs] at h1
  rcases h1 with h1 | h1
  · have : 2 * c * (a - b) = 0 := by linear_combination h1
    exact absurd this (mul_ne_zero (by positivity) (sub_ne_zero.2 hab))
  · linarith

/-- (1) 別解（相似）：直線 OA 上の2点 C で比を比べて c² = ab が必要。逆に c² = ab なら，
△OAC ∽ △OCB より AC/BC = c/b = √(a/b) で一定。 -/
theorem part1 {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B) :
    ((∃ r, IsConstRatio c O A B r) ↔ c ^ 2 = a * b) ∧
      ∀ r, IsConstRatio c O A B r → r = √(a / b) := by
  have hb : 0 < b := h.2.1
  -- c² = ab のとき，c/b = √(a/b)。
  have hsqrt (habc : c ^ 2 = a * b) : c / b = √(a / b) := by
    rw [← Real.sqrt_sq (div_pos h.2.2.1 hb).le, div_pow, habc, sq, mul_div_mul_right _ _ hb.ne']
  refine ⟨⟨fun ⟨_, hr⟩ ↦ sq_eq_of_isConstRatio h hr,
    fun habc ↦ ⟨c / b, fun C hC ↦ ratio_eq h hC habc⟩⟩, fun r hr ↦ ?_⟩
  have habc := sq_eq_of_isConstRatio h hr
  obtain ⟨C, hC⟩ : ∃ C, dist O C = c := by
    obtain ⟨u, hu, _⟩ := exists_unit h
    exact ⟨O + c • u, by
      rw [dist_self_add_right, norm_smul, hu, mul_one, Real.norm_of_nonneg h.2.2.1.le]⟩
  rw [← hr C hC, ratio_eq h hC habc, hsqrt habc]

/-- (2) 別解（相似）：OA : OC = OC : OB より △OAC ∽ △OCB で，AC/BC = OC/OB = OD/OB = 3/4。 -/
theorem part2 {a b c : ℝ} {O A B C D : Space} (h : Setting a b c O A B) (hC : dist O C = c)
    (hD : IsD c O A B D) : dist A C / dist B C = 3 / 4 := by
  obtain ⟨habc, hcb⟩ := sq_eq_and_eq_of_isD h hD
  rw [ratio_eq h hC habc, div_eq_iff h.2.1.ne', hcb]

end Alt.Similar

namespace Alt.Inversion

/-- c² = ab のとき，A は中心 O，半径 c の球面に関する反転で B が移る点で，球面上の点 C は動かない。
反転での距離の変わり方 AC = c²/(OB·OC)·BC より，AC/BC = c/b。 -/
theorem ratio_eq {a b c : ℝ} {O A B C : Space} (h : Setting a b c O A B) (hC : dist O C = c)
    (habc : c ^ 2 = a * b) : dist A C / dist B C = c / b := by
  obtain ⟨u, hu, hA, hB⟩ := exists_unit h
  have hBC := dist_pos_of_setting h hC
  obtain ⟨_, hb, hc, _, _, _, _, hOB, _⟩ := h
  have hBO : dist B O = b := by rw [dist_comm, hOB]
  have hCO : dist C O = c := by rw [dist_comm, hC]
  have hinvB : inversion O c B = A := by
    rw [inversion, hBO, hA, hB, vsub_eq_sub, add_sub_cancel_left, smul_smul, vadd_eq_add,
      add_comm, div_pow, habc]
    congr 2
    field_simp
  have hinvC : inversion O c C = C := inversion_of_mem_sphere hCO
  have key := dist_inversion_inversion (dist_pos.1 (hBO ▸ hb)) (dist_pos.1 (hCO ▸ hc)) c
  rw [hinvB, hinvC, hBO, hCO] at key
  rw [key, mul_div_cancel_right₀ _ hBC.ne']
  field_simp

/-- (1) 別解（反転）：c² = ab が必要なことは相似による別解と同じ。逆に c² = ab なら，A，C は B，C を
中心 O，半径 c の球面に関する反転で移した点で，AC/BC = c/b = √(a/b) で一定。 -/
theorem part1 {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B) :
    ((∃ r, IsConstRatio c O A B r) ↔ c ^ 2 = a * b) ∧
      ∀ r, IsConstRatio c O A B r → r = √(a / b) := by
  have hb : 0 < b := h.2.1
  -- c² = ab のとき，c/b = √(a/b)。
  have hsqrt (habc : c ^ 2 = a * b) : c / b = √(a / b) := by
    rw [← Real.sqrt_sq (div_pos h.2.2.1 hb).le, div_pow, habc, sq, mul_div_mul_right _ _ hb.ne']
  refine ⟨⟨fun ⟨_, hr⟩ ↦ Alt.Similar.sq_eq_of_isConstRatio h hr,
    fun habc ↦ ⟨c / b, fun C hC ↦ ratio_eq h hC habc⟩⟩, fun r hr ↦ ?_⟩
  have habc := Alt.Similar.sq_eq_of_isConstRatio h hr
  obtain ⟨C, hC⟩ : ∃ C, dist O C = c := by
    obtain ⟨u, hu, _⟩ := exists_unit h
    exact ⟨O + c • u, by
      rw [dist_self_add_right, norm_smul, hu, mul_one, Real.norm_of_nonneg h.2.2.1.le]⟩
  rw [← hr C hC, ratio_eq h hC habc, hsqrt habc]

/-- (2) 別解（反転）：OA·OB = OD² = c² より，A，C は B，C を中心 O，半径 c の球面に関する反転で
移した点で，AC/BC = c/b = 3/4。 -/
theorem part2 {a b c : ℝ} {O A B C D : Space} (h : Setting a b c O A B) (hC : dist O C = c)
    (hD : IsD c O A B D) : dist A C / dist B C = 3 / 4 := by
  obtain ⟨habc, hcb⟩ := sq_eq_and_eq_of_isD h hD
  rw [ratio_eq h hC habc, div_eq_iff h.2.1.ne', hcb]

end Alt.Inversion

namespace Alt.Apollonius

/-- O が原点，A，B の x 座標が a，b のとき，r > 0，r ≠ 1 なら，AC = r·BC を満たす点 C の全体は，
中心の x 座標が (a - r²b)/(1 - r²)，半径が r|a - b|/|1 - r²| の球面（アポロニウスの球）。 -/
theorem setOf_dist_eq {a b r : ℝ} {O A B u : Space} (hu : ‖u‖ = 1) (hA : A = O + a • u)
    (hB : B = O + b • u) (hr : 0 < r) (hr1 : r ≠ 1) :
    {C | dist A C = r * dist B C} =
      Metric.sphere (O + ((a - r ^ 2 * b) / (1 - r ^ 2)) • u) (r * |a - b| / |1 - r ^ 2|) := by
  have hm : 1 - r ^ 2 ≠ 0 := fun h ↦ hr1 (by nlinarith)
  have hAB : dist A B = |a - b| := by
    rw [hA, hB, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hcenter : (1 - r ^ 2)⁻¹ • (A - r ^ 2 • B) = O + ((a - r ^ 2 * b) / (1 - r ^ 2)) • u := by
    rw [inv_smul_eq_iff₀ hm, hA, hB, smul_add (1 - r ^ 2), smul_smul (1 - r ^ 2),
      mul_div_cancel₀ _ hm]
    module
  rw [← hcenter, ← hAB, ← NyushiMath.setOf_dist_eq_mul_dist hr hr1]
  simp only [dist_comm]

/-- 半径 c > 0 の球面が別の球面に含まれるなら，2つの球面の中心と半径は一致する。 -/
theorem center_eq_and_radius_eq {O P u : Space} {c ρ : ℝ} (hu : ‖u‖ = 1) (hc : 0 < c)
    (h : Metric.sphere O c ⊆ Metric.sphere P ρ) : P = O ∧ ρ = c := by
  -- |v| = c のとき，直径の両端 O + v，O - v が P から等距離にあるので，v ⊥ OP。
  have horth (v : Space) (hv : ‖v‖ = c) : ⟪v, P - O⟫ = 0 := by
    have h1 : ‖v - (P - O)‖ = ρ := by
      have : O + v ∈ Metric.sphere P ρ := h (by simp [hv])
      rwa [mem_sphere_iff_norm, show O + v - P = v - (P - O) by abel] at this
    have h2 : ‖v + (P - O)‖ = ρ := by
      have : O - v ∈ Metric.sphere P ρ := h (by simp [hv])
      rwa [mem_sphere_iff_norm, ← norm_neg, show -(O - v - P) = v + (P - O) by abel] at this
    have h3 := norm_sub_sq_real v (P - O)
    have h4 := norm_add_sq_real v (P - O)
    rw [h1] at h3
    rw [h2] at h4
    linarith
  -- OP→ ≠ 0 とすると，v を OP→ の向きにとって矛盾。
  have hP : P = O := by
    by_contra hne
    have hd : ‖P - O‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
    have := horth ((c / ‖P - O‖) • (P - O)) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd])
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    exact absurd this (by positivity)
  subst hP
  refine ⟨rfl, ?_⟩
  have h1 : P + c • u ∈ Metric.sphere P c := by
    simp [norm_smul, hu, hc.le]
  exact (h h1).symm.trans h1

/-- r = 1 のとき，AC = BC を満たす点 C の全体は AB の垂直二等分面で，球面 OC = c を含まない
（含むなら，球面の直径の中点である O もこの平面上にあり，OA = OB となる）。 -/
theorem not_isConstRatio_one {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B) :
    ¬IsConstRatio c O A B 1 := by
  intro hr
  obtain ⟨u, hu, _⟩ := exists_unit h
  have hmem (C : Space) (hC : dist O C = c) : C ∈ AffineSubspace.perpBisector A B := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq', ← div_eq_one_iff_eq
      (dist_pos_of_setting h hC).ne']
    exact hr C hC
  have hc : 0 < c := h.2.2.1
  have h1 := hmem (O + c • u) (by simp [norm_smul, hu, hc.le])
  have h2 := hmem (O - c • u) (by simp [norm_smul, hu, hc.le])
  have hO := AffineMap.lineMap_mem (1 / 2 : ℝ) h1 h2
  rw [show AffineMap.lineMap (O + c • u) (O - c • u) (1 / 2 : ℝ) = O by
    rw [AffineMap.lineMap_apply_module]; module,
    AffineSubspace.mem_perpBisector_iff_dist_eq, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1] at hO
  exact h.2.2.2.1 hO

/-- 比 AC/BC が一定の値 r なら，A，B が球面 OC = c の上にないので r > 0。 -/
theorem pos_of_isConstRatio {a b c r : ℝ} {O A B : Space} (h : Setting a b c O A B)
    (hr : IsConstRatio c O A B r) : 0 < r := by
  obtain ⟨u, hu, _⟩ := exists_unit h
  have hC : dist O (O + c • u) = c := by simp [norm_smul, hu, h.2.2.1.le]
  rw [← hr _ hC]
  refine div_pos (dist_pos.2 ?_) (dist_pos_of_setting h hC)
  intro hA
  rw [← hA, h.2.2.2.2.2.2.1] at hC
  exact h.2.2.2.2.2.1 hC.symm

/-- r > 0 のとき，比 AC/BC が一定の値 r であることは，球面 OC = c がアポロニウスの球に一致すること，
つまり中心と半径を比べて r²b = a，rb = c と同値である。 -/
theorem isConstRatio_iff {a b c r : ℝ} {O A B : Space} (h : Setting a b c O A B) (hr : 0 < r) :
    IsConstRatio c O A B r ↔ r ^ 2 * b = a ∧ r * b = c := by
  obtain ⟨u, hu, hA, hB⟩ := exists_unit h
  have hb : 0 < b := h.2.1
  have hc : 0 < c := h.2.2.1
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ one_ne_zero)
  -- 一定であることは，球面 OC = c が AC = r·BC を満たす点の全体に含まれること。
  have hsub : IsConstRatio c O A B r ↔ Metric.sphere O c ⊆ {C | dist A C = r * dist B C} := by
    refine forall_congr' fun C ↦ ?_
    rw [Metric.mem_sphere, dist_comm C O]
    exact forall_congr' fun hC ↦ div_eq_iff (dist_pos_of_setting h hC).ne'
  -- r²b = a のとき，アポロニウスの球の半径は r|a - b|/|1 - r²| = rb。
  have hradius (hm : 1 - r ^ 2 ≠ 0) (hab : r ^ 2 * b = a) : r * |a - b| / |1 - r ^ 2| = r * b := by
    rw [← hab, show r ^ 2 * b - b = -((1 - r ^ 2) * b) by ring, abs_neg, abs_mul, abs_of_pos hb]
    field_simp
  constructor
  · intro hconst
    have hr1 : r ≠ 1 := by
      rintro rfl
      exact not_isConstRatio_one h hconst
    have hm : 1 - r ^ 2 ≠ 0 := fun h ↦ hr1 (by nlinarith)
    rw [hsub, setOf_dist_eq hu hA hB hr hr1] at hconst
    obtain ⟨h1, h2⟩ := center_eq_and_radius_eq hu hc hconst
    have hab : r ^ 2 * b = a := by
      have := (div_eq_zero_iff.1 ((smul_eq_zero.1 (add_eq_left.1 h1)).resolve_right
        hu0)).resolve_right hm
      linarith
    exact ⟨hab, (hradius hm hab).symm.trans h2⟩
  · rintro ⟨hab, hrc⟩
    have hr1 : r ≠ 1 := by
      rintro rfl
      exact h.2.2.2.1 (by linarith)
    have hm : 1 - r ^ 2 ≠ 0 := fun h ↦ hr1 (by nlinarith)
    rw [hsub, setOf_dist_eq hu hA hB hr hr1, hradius hm hab, hrc, hab, sub_self, zero_div,
      zero_smul, add_zero]

/-- (1) 別解（アポロニウスの球）：球面 OC = c が，AC = r·BC を満たす点の全体（アポロニウスの球）と
一致する条件は r²b = a，rb = c。よって比が一定となる条件は c² = ab であり，このとき r = √(a/b)。 -/
theorem part1 {a b c : ℝ} {O A B : Space} (h : Setting a b c O A B) :
    ((∃ r, IsConstRatio c O A B r) ↔ c ^ 2 = a * b) ∧
      ∀ r, IsConstRatio c O A B r → r = √(a / b) := by
  have ha : 0 < a := h.1
  have hb : 0 < b := h.2.1
  refine ⟨⟨?_, fun habc ↦ ⟨c / b, ?_⟩⟩, fun r hr ↦ ?_⟩
  · rintro ⟨r, hr⟩
    obtain ⟨h1, h2⟩ := (isConstRatio_iff h (pos_of_isConstRatio h hr)).1 hr
    rw [← h2, ← h1]
    ring
  · refine (isConstRatio_iff h (div_pos h.2.2.1 hb)).2 ⟨?_, div_mul_cancel₀ _ hb.ne'⟩
    rw [div_pow, habc]
    field_simp
  · have hr0 := pos_of_isConstRatio h hr
    rw [← Real.sqrt_sq hr0.le, (eq_div_iff hb.ne').2 ((isConstRatio_iff h hr0).1 hr).1]

end Alt.Apollonius

end NyushiMath.HamamatsuMed.Y2026.Medicine.Problem03
