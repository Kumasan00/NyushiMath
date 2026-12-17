module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.TangentQuadrilateral
import NyushiMath.Lib.Triangle

/-!
# 北海道大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem02

open MeasureTheory
open RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 円 C₁: x² + y² = 1。 -/
def C₁ : Set Plane := {X | X 0 ^ 2 + X 1 ^ 2 = 1}

/-- 直線 ℓ が点 P から C₁ に引いた接線で，その接点が Q である：ℓ は P を通る直線で，
C₁ との共有点が Q だけ。 -/
def IsTangentFrom (P Q : Plane) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ P ∈ ℓ ∧ (ℓ : Set Plane) ∩ C₁ = {Q}

/-- O は零ベクトル。 -/
theorem O_eq : O = 0 := by
  ext i
  fin_cases i <;> simp [O]

/-- 内積の成分表示：OX→·OY→ = x₁y₁ + x₂y₂。 -/
theorem inner_eq (X Y : Plane) : ⟪X, Y⟫ = X 0 * Y 0 + X 1 * Y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- ベクトルの大きさの成分表示：|OX→|² = x² + y²。 -/
theorem norm_sq_eq (X : Plane) : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue]
  rw [Real.sq_sqrt (by positivity)]

/-- C₁ は原点 O を中心とする半径 1 の円。 -/
theorem C₁_eq_sphere : C₁ = Metric.sphere O 1 := by
  ext X
  rw [mem_sphere_iff_norm, O_eq, sub_zero, C₁, Set.mem_ofPred_eq, ← norm_sq_eq]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg X) two_ne_zero

/-- |OP→|² = p² + q²。 -/
theorem norm_P_sq (p q : ℝ) : ‖(!₂[p, q] : Plane)‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_sq_eq]
  simp

/-- 接線は接点における半径に垂直：P から引いた接線 ℓ の接点 Q は C₁ 上にあり（|OQ→| = 1），
ℓ 上の点 X について OQ→·QX→ = 0。 -/
theorem isTangentFrom_perp {P Q : Plane} {ℓ : AffineSubspace ℝ Plane} (h : IsTangentFrom P Q ℓ) :
    ‖Q‖ = 1 ∧ Q ∈ ℓ ∧ ∀ X ∈ ℓ, ⟪Q, X - Q⟫ = 0 := by
  have ht := (NyushiMath.inter_sphere_eq_singleton_iff ⟨O, 1⟩ ℓ Q).1
    (C₁_eq_sphere ▸ h.2.2)
  refine ⟨?_, ht.mem_space, fun X hX ↦ ?_⟩
  · have := ht.mem_sphere
    rw [EuclideanGeometry.mem_sphere, O_eq, dist_zero_right] at this
    exact this
  · have := EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left.1 (ht.le_orthRadius hX)
    rw [vsub_eq_sub, vsub_eq_sub, O_eq, sub_zero] at this
    rw [real_inner_comm]
    exact this

/-- 接点 Q について OQ→·OP→ = 1（OQ→·QP→ = 0 と |OQ→| = 1 から）。 -/
theorem inner_eq_one {P Q : Plane} {ℓ : AffineSubspace ℝ Plane} (h : IsTangentFrom P Q ℓ) :
    ⟪Q, P⟫ = 1 := by
  obtain ⟨hQ, -, hperp⟩ := isTangentFrom_perp h
  have := hperp P h.2.1
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hQ] at this
  linarith

/-- 三平方の定理：|OQ→| = 1，OQ→·OP→ = 1 のとき PQ² = OP² - 1。 -/
theorem norm_sub_sq {P Q : Plane} (hQ : ‖Q‖ = 1) (hPQ : ⟪Q, P⟫ = 1) :
    ‖P - Q‖ ^ 2 = ‖P‖ ^ 2 - 1 := by
  rw [norm_sub_sq_real, real_inner_comm, hPQ, hQ]
  ring

/-- 接線 ℓ は直線 OQ→·OX→ = 1：P から引いた接線の接点が Q のとき（P は C₁ の外部），
ℓ 上の点は OQ→·OX→ = 1 を満たす点 X 全体。 -/
theorem coe_eq_of_isTangentFrom {P Q : Plane} {ℓ : AffineSubspace ℝ Plane} (hP : 1 < ‖P‖)
    (h : IsTangentFrom P Q ℓ) : (ℓ : Set Plane) = {X | ⟪Q, X⟫ = 1} := by
  obtain ⟨hQ, hQℓ, hperp⟩ := isTangentFrom_perp h
  have hPQ := inner_eq_one h
  ext X
  constructor
  · intro hX
    have := hperp X hX
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hQ] at this
    change ⟪Q, X⟫ = 1
    linarith
  · intro hX
    change ⟪Q, X⟫ = 1 at hX
    -- X は直線 PQ 上の点 Q + t(P - Q)
    have hN : Q 0 ^ 2 + Q 1 ^ 2 = 1 := by rw [← norm_sq_eq, hQ, one_pow]
    rw [inner_eq] at hX hPQ
    have hD : 0 < (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
      have h1 := norm_sub_sq hQ (by rw [inner_eq]; exact hPQ)
      rw [norm_sq_eq] at h1
      simp only [PiLp.sub_apply] at h1
      rw [h1]
      nlinarith
    have hA : Q 0 * (X 0 - Q 0) + Q 1 * (X 1 - Q 1) = 0 := by linear_combination hX - hN
    have hB : Q 0 * (P 0 - Q 0) + Q 1 * (P 1 - Q 1) = 0 := by linear_combination hPQ - hN
    have hcross : (X 0 - Q 0) * (P 1 - Q 1) - (X 1 - Q 1) * (P 0 - Q 0) = 0 := by
      linear_combination ((Q 0) * (P 1 - Q 1) - (Q 1) * (P 0 - Q 0)) * hA +
        ((Q 1) * (X 0 - Q 0) - (Q 0) * (X 1 - Q 1)) * hB -
        ((X 0 - Q 0) * (P 1 - Q 1) - (X 1 - Q 1) * (P 0 - Q 0)) * hN
    set t := ((X 0 - Q 0) * (P 0 - Q 0) + (X 1 - Q 1) * (P 1 - Q 1)) /
      ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) with ht
    have hXt : X = AffineMap.lineMap Q P t := by
      have h0 : X 0 - Q 0 = t * (P 0 - Q 0) := by
        rw [ht, div_mul_eq_mul_div, eq_div_iff hD.ne']
        linear_combination (P 1 - Q 1) * hcross
      have h1 : X 1 - Q 1 = t * (P 1 - Q 1) := by
        rw [ht, div_mul_eq_mul_div, eq_div_iff hD.ne']
        linear_combination (-(P 0 - Q 0)) * hcross
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply] <;> linarith
    rw [hXt]
    exact AffineMap.lineMap_mem t hQℓ h.2.1

/-- 逆に，|OQ→| = 1，OQ→·OP→ = 1（P は C₁ の外部）のとき，直線 PQ は P から C₁ に引いた接線で，
接点は Q。 -/
theorem isTangentFrom_affineSpan {P Q : Plane} (hP : 1 < ‖P‖) (hQ : ‖Q‖ = 1) (hPQ : ⟪Q, P⟫ = 1) :
    IsTangentFrom P Q line[ℝ, Q, P] := by
  have hne : Q ≠ P := by
    rintro rfl
    linarith
  refine ⟨?_, right_mem_affineSpan_pair ℝ Q P, ?_⟩
  · rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.2 hne)
  · rw [C₁_eq_sphere]
    refine (NyushiMath.inter_sphere_eq_singleton_iff ⟨O, 1⟩ _ Q).2
      ⟨?_, left_mem_affineSpan_pair ℝ Q P, ?_⟩
    · change Q ∈ Metric.sphere O 1
      rw [mem_sphere_iff_norm, O_eq, sub_zero, hQ]
    · refine affineSpan_le.2 ?_
      intro X hX
      rw [SetLike.mem_coe, EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub,
        vsub_eq_sub, O_eq, sub_zero, real_inner_comm]
      rcases hX with rfl | rfl
      · simp
      · rw [inner_sub_right, real_inner_self_eq_norm_sq, hQ, hPQ]
        norm_num

/-- 設定：点 P(p, q) から C₁ に引いた 2 本の接線 ℓ₁，ℓ₂ の接点がそれぞれ Q₁，Q₂。 -/
def Setting (p q : ℝ) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : Prop :=
  IsTangentFrom !₂[p, q] Q₁ ℓ₁ ∧ IsTangentFrom !₂[p, q] Q₂ ℓ₂ ∧ ℓ₁ ≠ ℓ₂

/-- p² + q² > 1 のとき，点 P(p, q) から C₁ に 2 本の接線を引くことができる。 -/
theorem exists_setting {p q : ℝ} (h : 1 < p ^ 2 + q ^ 2) :
    ∃ ℓ₁ ℓ₂ Q₁ Q₂, Setting p q ℓ₁ ℓ₂ Q₁ Q₂ := by
  -- 接点は ((p ∓ qs)/r, (q ± ps)/r)（r = p² + q²，s = √(r - 1)）
  set r := p ^ 2 + q ^ 2 with hr
  set s := √(r - 1) with hs
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s ^ 2 = r - 1 := Real.sq_sqrt (by linarith)
  have hP : 1 < ‖(!₂[p, q] : Plane)‖ := by
    have h2 := norm_P_sq p q
    nlinarith [norm_nonneg (!₂[p, q] : Plane)]
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      ‖(!₂[(p - σ * q * s) / r, (q + σ * p * s) / r] : Plane)‖ = 1 ∧
        ⟪(!₂[(p - σ * q * s) / r, (q + σ * p * s) / r] : Plane), !₂[p, q]⟫ = 1 := by
    intro σ hσ
    refine ⟨?_, ?_⟩
    · have h2 : ‖(!₂[(p - σ * q * s) / r, (q + σ * p * s) / r] : Plane)‖ ^ 2 = 1 := by
        rw [norm_sq_eq]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp
        linear_combination (p ^ 2 + q ^ 2) * s ^ 2 * hσ + (p ^ 2 + q ^ 2) * hss
      nlinarith [norm_nonneg (!₂[(p - σ * q * s) / r, (q + σ * p * s) / r] : Plane)]
    · rw [inner_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp
      ring
  obtain ⟨h₁, h₁'⟩ := key 1 (by norm_num)
  obtain ⟨h₂, h₂'⟩ := key (-1) (by norm_num)
  have t₁ := isTangentFrom_affineSpan hP h₁ h₁'
  have t₂ := isTangentFrom_affineSpan hP h₂ h₂'
  refine ⟨_, _, _, _, t₁, t₂, fun heq ↦ ?_⟩
  -- 2 本の接線の接点は異なる
  have h := t₁.2.2
  rw [heq, t₂.2.2, Set.singleton_eq_singleton_iff] at h
  have e0 := congrArg (fun X : Plane ↦ X 0) h
  have e1 := congrArg (fun X : Plane ↦ X 1) h
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at e0 e1
  field_simp at e0 e1
  have hq : q = 0 := by nlinarith
  have hp : p = 0 := by nlinarith
  have : r = 0 := by rw [hr, hp, hq]; ring
  linarith

/-- 直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ の和集合（四角形を囲む直線と線分）。 -/
noncomputable def boundary (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : Set Plane :=
  (ℓ₁ : Set Plane) ∪ ℓ₂ ∪ segment ℝ O Q₁ ∪ segment ℝ O Q₂

/-- 直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ で囲まれた四角形：これらの上にない点のうち，これらを横切らずに
行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def region (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : Set Plane :=
  closure {X | X ∉ boundary ℓ₁ ℓ₂ Q₁ Q₂ ∧
    Bornology.IsBounded (connectedComponentIn (boundary ℓ₁ ℓ₂ Q₁ Q₂)ᶜ X)}

/-- 四角形の面積 S。 -/
noncomputable def area (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : ℝ :=
  (volume (region ℓ₁ ℓ₂ Q₁ Q₂)).toReal

/-- 斜交座標で見た四角形：X = sOQ₁→ + tOQ₂→ と表すと，OP→ = α(OQ₁→ + OQ₂→)（α(1 + c) = 1，
c = OQ₁→·OQ₂→）で，X が直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ で囲まれた四角形（境界を含む）にあるのは
s ≥ 0，t ≥ 0，s + ct ≤ 1，cs + t ≤ 1 のとき（`NyushiMath.exists_coord_closure_enclosed_tangents_radii`）。 -/
theorem exists_coord_region {P Q₁ Q₂ : Plane} {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set Plane) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set Plane) = {X | ⟪Q₂, X⟫ = 1}) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∃ α : ℝ, (∀ x : ℝ × ℝ, e x = x.1 • Q₁ + x.2 • Q₂) ∧
      α * (1 + ⟪Q₁, Q₂⟫) = 1 ∧ P = α • Q₁ + α • Q₂ ∧
      ∀ x : ℝ × ℝ, e x ∈ region ℓ₁ ℓ₂ Q₁ Q₂ ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
        x.1 + ⟪Q₁, Q₂⟫ * x.2 ≤ 1 ∧ ⟪Q₁, Q₂⟫ * x.1 + x.2 ≤ 1 := by
  rw [region, boundary, O_eq]
  exact NyushiMath.exists_coord_closure_enclosed_tangents_radii hQ₁ hQ₂ hP₁ hP₂ hne hℓ₁ hℓ₂

/-- 四角形は対角線 OP で 2 つの三角形に分かれる：直線 ℓ₁，ℓ₂（OQᵢ→·OX→ = 1），線分 OQ₁，OQ₂ で
囲まれた四角形（境界を含む）は，三角形 OQ₁P と三角形 OPQ₂ を合わせたもの
（`NyushiMath.closure_enclosed_tangents_radii`）。 -/
theorem region_eq {P Q₁ Q₂ : Plane} {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set Plane) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set Plane) = {X | ⟪Q₂, X⟫ = 1}) :
    region ℓ₁ ℓ₂ Q₁ Q₂ = convexHull ℝ {O, Q₁, P} ∪ convexHull ℝ {O, P, Q₂} := by
  rw [region, boundary, O_eq]
  exact NyushiMath.closure_enclosed_tangents_radii hQ₁ hQ₂ hP₁ hP₂ hne hℓ₁ hℓ₂

/-- 直角三角形の面積：|OQ→| = 1，OQ→·OP→ = 1（OQ ⊥ PQ）のとき，三角形 OQP の面積は
½·OQ·PQ = ½√(OP² - 1)。 -/
theorem area_triangle_right {P Q : Plane} (hQ : ‖Q‖ = 1) (hPQ : ⟪Q, P⟫ = 1) :
    (volume (convexHull ℝ {O, Q, P})).toReal = √(‖P‖ ^ 2 - 1) / 2 := by
  rw [Set.insert_comm, NyushiMath.area_triangle_inner, O_eq, zero_sub, norm_neg, hQ,
    norm_sub_sq hQ hPQ, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hQ, hPQ]
  norm_num

/-- 2 つの三角形 OQ₁P，OPQ₂ の共通部分は直線 OP 上にあり，面積は 0。 -/
theorem volume_inter_triangles {P Q₁ Q₂ : Plane} (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1)
    (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hc : ⟪Q₁, Q₂⟫ < 1) :
    volume (convexHull ℝ {O, Q₁, P} ∩ convexHull ℝ {O, P, Q₂}) = 0 := by
  apply measure_mono_null (t := ((ℝ ∙ P : Submodule ℝ Plane) : Set Plane))
  · rintro X ⟨h1, h2⟩
    rw [O_eq, NyushiMath.mem_convexHull_triangle_zero_iff] at h1 h2
    obtain ⟨a, b, ha, hb, -, rfl⟩ := h1
    obtain ⟨a', b', ha', hb', -, h⟩ := h2
    -- OQ₁→ - OQ₂→ との内積を比べる
    have h' := congrArg (fun X ↦ ⟪Q₁ - Q₂, X⟫) h
    simp only [inner_add_right, inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
      hQ₁, hQ₂, hP₁, hP₂, real_inner_comm Q₁ Q₂] at h'
    have h0 : (a + b') * (1 - ⟪Q₁, Q₂⟫) = 0 := by linear_combination h'
    have ha0 : a = 0 := by
      linarith [(mul_eq_zero.1 h0).resolve_right (by linarith)]
    rw [ha0, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self P)
  · apply Measure.addHaar_submodule
    intro h
    have := finrank_span_le_card (R := ℝ) ({P} : Set Plane)
    rw [h, finrank_top, finrank_euclideanSpace_fin] at this
    simp at this

/-- (1) S = √(p² + q² - 1)。 -/
theorem part1 (p q : ℝ) (h : 1 < p ^ 2 + q ^ 2) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane)
    (hs : Setting p q ℓ₁ ℓ₂ Q₁ Q₂) : area ℓ₁ ℓ₂ Q₁ Q₂ = √(p ^ 2 + q ^ 2 - 1) := by
  obtain ⟨t₁, t₂, hne⟩ := hs
  have hP : 1 < ‖(!₂[p, q] : Plane)‖ := by
    nlinarith [norm_P_sq p q, norm_nonneg (!₂[p, q] : Plane)]
  -- 接線は接点における半径に垂直
  obtain ⟨hQ₁, -, -⟩ := isTangentFrom_perp t₁
  obtain ⟨hQ₂, -, -⟩ := isTangentFrom_perp t₂
  have hP₁ := inner_eq_one t₁
  have hP₂ := inner_eq_one t₂
  have hℓ₁ := coe_eq_of_isTangentFrom hP t₁
  have hℓ₂ := coe_eq_of_isTangentFrom hP t₂
  have hQne : Q₁ ≠ Q₂ := by
    rintro rfl
    exact hne (SetLike.coe_injective (hℓ₁.trans hℓ₂.symm))
  -- 四角形を 2 つの直角三角形 OQ₁P，OQ₂P に分ける
  have hcpt : ∀ A B C : Plane, IsCompact (convexHull ℝ {A, B, C}) :=
    fun A B C ↦ Set.Finite.isCompact_convexHull ℝ (Set.toFinite {A, B, C})
  rw [area, region_eq hQ₁ hQ₂ hP₁ hP₂ hQne hℓ₁ hℓ₂,
    measure_union₀ (hcpt _ _ _).isClosed.measurableSet.nullMeasurableSet
      (volume_inter_triangles hQ₁ hQ₂ hP₁ hP₂
        (NyushiMath.inner_lt_one_of_norm_eq_one hQ₁ hQ₂ hQne)),
    ENNReal.toReal_add (hcpt _ _ _).measure_lt_top.ne (hcpt _ _ _).measure_lt_top.ne,
    area_triangle_right hQ₁ hP₁, Set.pair_comm, area_triangle_right hQ₂ hP₂, norm_P_sq]
  ring

/-- 楕円 C₂: x²/2 + y²/3 = 1。 -/
def C₂ : Set Plane := {X | X 0 ^ 2 / 2 + X 1 ^ 2 / 3 = 1}

/-- (2) の対象：点 P(p, q) が C₂ の上を動くときの，(1) の四角形の面積 S のとりうる値。 -/
def areas : Set ℝ :=
  {S | ∃ p q ℓ₁ ℓ₂ Q₁ Q₂, !₂[p, q] ∈ C₂ ∧ Setting p q ℓ₁ ℓ₂ Q₁ Q₂ ∧ area ℓ₁ ℓ₂ Q₁ Q₂ = S}

/-- (2) S の最大値は √2，最小値は 1。 -/
theorem part2 : IsGreatest areas (√2) ∧ IsLeast areas 1 := by
  have hC : ∀ p q : ℝ, (!₂[p, q] : Plane) ∈ C₂ ↔ p ^ 2 / 2 + q ^ 2 / 3 = 1 := by
    intro p q
    simp [C₂]
  -- 楕円上の点 P では p² + q² ≥ 2 > 1 で，(1) から S = √(p² + q² - 1)
  have hmem : ∀ p q : ℝ, p ^ 2 / 2 + q ^ 2 / 3 = 1 → √(p ^ 2 + q ^ 2 - 1) ∈ areas := by
    intro p q h
    have h1 : 1 < p ^ 2 + q ^ 2 := by nlinarith [sq_nonneg p, sq_nonneg q]
    obtain ⟨ℓ₁, ℓ₂, Q₁, Q₂, hs⟩ := exists_setting h1
    exact ⟨p, q, ℓ₁, ℓ₂, Q₁, Q₂, (hC p q).2 h, hs, part1 p q h1 ℓ₁ ℓ₂ Q₁ Q₂ hs⟩
  have hval : ∀ S ∈ areas, ∃ p q : ℝ, p ^ 2 / 2 + q ^ 2 / 3 = 1 ∧ S = √(p ^ 2 + q ^ 2 - 1) := by
    rintro S ⟨p, q, ℓ₁, ℓ₂, Q₁, Q₂, hp, hs, rfl⟩
    have h := (hC p q).1 hp
    exact ⟨p, q, h, part1 p q (by nlinarith [sq_nonneg p, sq_nonneg q]) ℓ₁ ℓ₂ Q₁ Q₂ hs⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- P(0, ±√3) で最大値 √2
    have h := hmem 0 √3 (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    rw [Real.sq_sqrt (by norm_num)] at h
    norm_num at h
    exact h
  · rintro S hS
    obtain ⟨p, q, h, rfl⟩ := hval S hS
    -- q² = 3 - (3/2)p² より p² + q² - 1 = 2 - p²/2 ≤ 2
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p])
  · -- P(±√2, 0) で最小値 1
    have h := hmem √2 0 (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    rw [Real.sq_sqrt (by norm_num)] at h
    norm_num at h
    exact h
  · rintro S hS
    obtain ⟨p, q, h, rfl⟩ := hval S hS
    -- p² = 2 - (2/3)q² より p² + q² - 1 = 1 + q²/3 ≥ 1
    exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q]))

namespace Alt.Chord

/-- 四角形は接点を結ぶ弦 Q₁Q₂ で 2 つの三角形に分かれる：直線 ℓ₁，ℓ₂（OQᵢ→·OX→ = 1），
線分 OQ₁，OQ₂ で囲まれた四角形（境界を含む）は，三角形 OQ₁Q₂ と三角形 Q₁PQ₂ を合わせたもの。 -/
theorem region_eq {P Q₁ Q₂ : Plane} {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set Plane) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set Plane) = {X | ⟪Q₂, X⟫ = 1}) :
    region ℓ₁ ℓ₂ Q₁ Q₂ = convexHull ℝ {O, Q₁, Q₂} ∪ convexHull ℝ {Q₁, P, Q₂} := by
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := NyushiMath.inner_lt_one_of_norm_eq_one hQ₁ hQ₂ hne
  have hc₁ : -1 < ⟪Q₁, Q₂⟫ := NyushiMath.neg_one_lt_inner_of_inner_eq_one hQ₁ hQ₂ hP₁ hP₂
  obtain ⟨e, α, he, hα, hP, hreg⟩ := exists_coord_region hQ₁ hQ₂ hP₁ hP₂ hne hℓ₁ hℓ₂
  have hα0 : 0 < α := by nlinarith
  have h1c : 0 < 1 - ⟪Q₁, Q₂⟫ := by linarith
  ext X
  obtain ⟨x, rfl⟩ := e.surjective X
  rw [hreg, Set.mem_union, O_eq, NyushiMath.mem_convexHull_triangle_zero_iff,
    NyushiMath.mem_convexHull_triangle_iff, he, hP]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total (x.1 + x.2) 1 with h | h
    · -- s + t ≤ 1 なら三角形 OQ₁Q₂
      exact Or.inl ⟨x.1, x.2, h1, h2, h, rfl⟩
    · -- s + t ≥ 1 なら三角形 Q₁PQ₂
      right
      set A := (x.1 + x.2 - 1) / (α * (1 - ⟪Q₁, Q₂⟫)) with hA
      set B := (1 - x.1 - ⟪Q₁, Q₂⟫ * x.2) / (1 - ⟪Q₁, Q₂⟫) with hB
      have hA' : A * (α * (1 - ⟪Q₁, Q₂⟫)) = x.1 + x.2 - 1 := by
        rw [hA]; field_simp
      have hB' : B * (1 - ⟪Q₁, Q₂⟫) = 1 - x.1 - ⟪Q₁, Q₂⟫ * x.2 := by
        rw [hB]; field_simp
      have hAα : A * α * (1 - ⟪Q₁, Q₂⟫) = x.1 + x.2 - 1 := by rw [mul_assoc]; exact hA'
      have hA0 : 0 ≤ A := by
        rw [hA]; exact div_nonneg (by linarith) (by positivity)
      have hB0 : 0 ≤ B := by
        rw [hB]; exact div_nonneg (by linarith) h1c.le
      have hAB : A + B ≤ 1 := by
        have : (A + B - 1) * (1 - ⟪Q₁, Q₂⟫) = ⟪Q₁, Q₂⟫ * x.1 + x.2 - 1 := by
          linear_combination (1 + ⟪Q₁, Q₂⟫) * hAα + hB' - A * (1 - ⟪Q₁, Q₂⟫) * hα
        nlinarith
      refine ⟨A, B, hA0, hB0, hAB, ?_⟩
      have e1 : 1 - A + A * α - B = x.1 := by
        have : (1 - A + A * α - B - x.1) * (1 - ⟪Q₁, Q₂⟫) = 0 := by
          linear_combination (-⟪Q₁, Q₂⟫) * hAα - hB' + A * (1 - ⟪Q₁, Q₂⟫) * hα
        linarith [(mul_eq_zero.1 this).resolve_right h1c.ne']
      have e2 : A * α + B = x.2 := by
        have : (A * α + B - x.2) * (1 - ⟪Q₁, Q₂⟫) = 0 := by
          linear_combination hAα + hB'
        linarith [(mul_eq_zero.1 this).resolve_right h1c.ne']
      rw [← e1, ← e2]
      module
  · rintro (⟨a, b, ha, hb, hab, h⟩ | ⟨a, b, ha, hb, hab, h⟩)
    · have hx : x = (a, b) := e.injective (by rw [he, he, h])
      subst hx
      refine ⟨ha, hb, ?_, ?_⟩ <;> dsimp only <;> nlinarith
    · have hx : x = (1 - a + a * α - b, a * α + b) := e.injective (by
        rw [he, he, h]
        module)
      have ha' : a * α * (1 + ⟪Q₁, Q₂⟫) = a := by rw [mul_assoc, hα, mul_one]
      subst hx
      refine ⟨by nlinarith, by positivity, ?_, ?_⟩ <;> dsimp only <;> nlinarith

/-- 2 つの三角形 OQ₁Q₂，Q₁PQ₂ の共通部分は直線 Q₁Q₂ 上にあり，面積は 0。 -/
theorem volume_inter_triangles {P Q₁ Q₂ : Plane} {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane}
    (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set Plane) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set Plane) = {X | ⟪Q₂, X⟫ = 1}) :
    volume (convexHull ℝ {O, Q₁, Q₂} ∩ convexHull ℝ {Q₁, P, Q₂}) = 0 := by
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := NyushiMath.inner_lt_one_of_norm_eq_one hQ₁ hQ₂ hne
  obtain ⟨e, α, he, hα, hP, -⟩ := exists_coord_region hQ₁ hQ₂ hP₁ hP₂ hne hℓ₁ hℓ₂
  apply measure_mono_null (t := (line[ℝ, Q₁, Q₂] : Set Plane))
  · rintro X ⟨h1, h2⟩
    rw [O_eq, NyushiMath.mem_convexHull_triangle_zero_iff] at h1
    rw [NyushiMath.mem_convexHull_triangle_iff] at h2
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := h1
    obtain ⟨a', b', ha', hb', -, h⟩ := h2
    -- 斜交座標を比べると a + b = 1
    have hx : ((a, b) : ℝ × ℝ) = (1 - a' + a' * α - b', a' * α + b') := e.injective (by
      rw [he, he, h, hP]
      module)
    simp only [Prod.mk.injEq] at hx
    have hsum : a + b = 1 := by
      have : a' * α * (1 - ⟪Q₁, Q₂⟫) ≥ 0 := by
        have : 0 < α := by nlinarith [NyushiMath.neg_one_lt_inner_of_inner_eq_one hQ₁ hQ₂ hP₁ hP₂]
        have : 0 < 1 - ⟪Q₁, Q₂⟫ := by linarith
        positivity
      nlinarith
    have : a • Q₁ + b • Q₂ = AffineMap.lineMap Q₁ Q₂ b := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, show a = 1 - b by linarith]
      module
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair b Q₁ Q₂
  · apply Measure.addHaar_affineSubspace
    intro h
    have := congrArg AffineSubspace.direction h
    rw [direction_affineSpan, AffineSubspace.direction_top, vectorSpan_pair] at this
    have h' := finrank_span_le_card (R := ℝ) ({Q₁ -ᵥ Q₂} : Set Plane)
    rw [this, finrank_top, finrank_euclideanSpace_fin] at h'
    simp at h'

/-- 三角形 OQ₁Q₂ の面積は ½√(1 - c²)（c = OQ₁→·OQ₂→）。 -/
theorem area_triangle_O {Q₁ Q₂ : Plane} (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1) :
    (volume (convexHull ℝ {O, Q₁, Q₂})).toReal = √(1 - ⟪Q₁, Q₂⟫ ^ 2) / 2 := by
  rw [NyushiMath.area_triangle_inner, O_eq, sub_zero, sub_zero, hQ₁, hQ₂]
  norm_num

/-- 三角形 Q₁PQ₂ の面積は ½√(PQ₁²·Q₁Q₂² - (Q₁P→·Q₁Q₂→)²) = ½√((OP² - 1)(2 - 2c) - (1 - c)²)。 -/
theorem area_triangle_P {P Q₁ Q₂ : Plane} (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1)
    (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) :
    (volume (convexHull ℝ {Q₁, P, Q₂})).toReal =
      √((‖P‖ ^ 2 - 1) * (2 - 2 * ⟪Q₁, Q₂⟫) - (1 - ⟪Q₁, Q₂⟫) ^ 2) / 2 := by
  have h1 : ‖Q₂ - Q₁‖ ^ 2 = 2 - 2 * ⟪Q₁, Q₂⟫ := by
    rw [norm_sub_sq_real, hQ₁, hQ₂, real_inner_comm]
    ring
  have h2 : ⟪P - Q₁, Q₂ - Q₁⟫ = 1 - ⟪Q₁, Q₂⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, hQ₁,
      real_inner_comm Q₂ P, real_inner_comm Q₁ P, real_inner_comm Q₂ Q₁, hP₁, hP₂]
    ring
  rw [NyushiMath.area_triangle_inner, norm_sub_sq hQ₁ hP₁, h1, h2]

/-- OP² = 2/(1 + c)：OP→ = α(OQ₁→ + OQ₂→)，α(1 + c) = 1 から。 -/
theorem norm_sq_mul {P Q₁ Q₂ : Plane} (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1) {α : ℝ}
    (hα : α * (1 + ⟪Q₁, Q₂⟫) = 1) (hP : P = α • Q₁ + α • Q₂) :
    ‖P‖ ^ 2 * (1 + ⟪Q₁, Q₂⟫) = 2 := by
  rw [hP, ← smul_add, norm_smul, mul_pow, norm_add_sq_real, hQ₁, hQ₂, Real.norm_eq_abs, sq_abs]
  linear_combination 2 * (α * (1 + ⟪Q₁, Q₂⟫) + 1) * hα

/-- (1) 別解（接点を結ぶ弦で分割）：S = √(p² + q² - 1)。 -/
theorem part1 (p q : ℝ) (h : 1 < p ^ 2 + q ^ 2) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane)
    (hs : Setting p q ℓ₁ ℓ₂ Q₁ Q₂) : area ℓ₁ ℓ₂ Q₁ Q₂ = √(p ^ 2 + q ^ 2 - 1) := by
  obtain ⟨t₁, t₂, hne⟩ := hs
  have hP : 1 < ‖(!₂[p, q] : Plane)‖ := by
    nlinarith [norm_P_sq p q, norm_nonneg (!₂[p, q] : Plane)]
  obtain ⟨hQ₁, -, -⟩ := isTangentFrom_perp t₁
  obtain ⟨hQ₂, -, -⟩ := isTangentFrom_perp t₂
  have hP₁ := inner_eq_one t₁
  have hP₂ := inner_eq_one t₂
  have hℓ₁ := coe_eq_of_isTangentFrom hP t₁
  have hℓ₂ := coe_eq_of_isTangentFrom hP t₂
  have hQne : Q₁ ≠ Q₂ := by
    rintro rfl
    exact hne (SetLike.coe_injective (hℓ₁.trans hℓ₂.symm))
  have hc₁ := NyushiMath.neg_one_lt_inner_of_inner_eq_one hQ₁ hQ₂ hP₁ hP₂
  have hc₂ := NyushiMath.inner_lt_one_of_norm_eq_one hQ₁ hQ₂ hQne
  obtain ⟨-, α, -, hα, hPα, -⟩ := exists_coord_region hQ₁ hQ₂ hP₁ hP₂ hQne hℓ₁ hℓ₂
  have hρ := norm_sq_mul hQ₁ hQ₂ hα hPα
  -- 四角形を弦 Q₁Q₂ で 2 つの三角形 OQ₁Q₂，Q₁PQ₂ に分ける
  have hcpt : ∀ A B C : Plane, IsCompact (convexHull ℝ {A, B, C}) :=
    fun A B C ↦ Set.Finite.isCompact_convexHull ℝ (Set.toFinite {A, B, C})
  rw [area, region_eq hQ₁ hQ₂ hP₁ hP₂ hQne hℓ₁ hℓ₂,
    measure_union₀ (hcpt _ _ _).isClosed.measurableSet.nullMeasurableSet
      (volume_inter_triangles hQ₁ hQ₂ hP₁ hP₂ hQne hℓ₁ hℓ₂),
    ENNReal.toReal_add (hcpt _ _ _).measure_lt_top.ne (hcpt _ _ _).measure_lt_top.ne,
    area_triangle_O hQ₁ hQ₂, area_triangle_P hQ₁ hQ₂ hP₁ hP₂, ← norm_P_sq]
  -- u = √(OP² - 1) とおくと，2 つの面積は ½(1 + c)u，½(1 - c)u
  set c := ⟪Q₁, Q₂⟫
  set u := √(‖(!₂[p, q] : Plane)‖ ^ 2 - 1) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = ‖(!₂[p, q] : Plane)‖ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have e1 : √(1 - c ^ 2) = (1 + c) * u := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ (1 + c) * u)]
    congr 1
    linear_combination -(1 + c) * hρ - (1 + c) ^ 2 * hu2
  have e2 : √((‖(!₂[p, q] : Plane)‖ ^ 2 - 1) * (2 - 2 * c) - (1 - c) ^ 2) = (1 - c) * u := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ (1 - c) * u)]
    congr 1
    linear_combination (1 - c) * hρ - (1 - c) ^ 2 * hu2
  rw [e1, e2]
  ring

end Alt.Chord

end NyushiMath.Hokkaido.Y2025.Science.Problem02
