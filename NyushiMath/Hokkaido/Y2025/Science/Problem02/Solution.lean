module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.RegionBetween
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

/-- 斜交座標：|OQ₁→| = |OQ₂→| = 1，(OQ₁→·OQ₂→)² < 1 のとき，(s, t) ↦ s OQ₁→ + t OQ₂→ は
平面の座標を与える（線形同型）。 -/
theorem exists_coord {Q₁ Q₂ : Plane} (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1) (hc : ⟪Q₁, Q₂⟫ ^ 2 < 1) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∀ x : ℝ × ℝ, e x = x.1 • Q₁ + x.2 • Q₂ := by
  let f : (ℝ × ℝ) →ₗ[ℝ] Plane :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight Q₁ + (LinearMap.snd ℝ ℝ ℝ).smulRight Q₂
  have hf : ∀ x : ℝ × ℝ, f x = x.1 • Q₁ + x.2 • Q₂ := fun x ↦ rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hf] at hx
    have h1 := congrArg (fun X ↦ ⟪Q₁, X⟫) hx
    have h2 := congrArg (fun X ↦ ⟪Q₂, X⟫) hx
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hQ₁, hQ₂,
      inner_zero_right, real_inner_comm Q₁ Q₂] at h1 h2
    have h3 : x.2 * (1 - ⟪Q₁, Q₂⟫ ^ 2) = 0 := by linear_combination h2 - ⟪Q₁, Q₂⟫ * h1
    have hx2 : x.2 = 0 := (mul_eq_zero.1 h3).resolve_right (by linarith)
    have hx1 : x.1 = 0 := by rw [hx2] at h1; linarith
    exact Prod.ext hx1 hx2
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).toContinuousLinearEquiv, hf⟩

/-- 斜交座標で見た境界：直線 ℓᵢ が OQᵢ→·OX→ = 1 のとき，点 sOQ₁→ + tOQ₂→ が直線 ℓ₁，ℓ₂，
線分 OQ₁，OQ₂ の上にあるのは，それぞれ s + ct = 1，cs + t = 1，t = 0 かつ 0 ≤ s ≤ 1，
s = 0 かつ 0 ≤ t ≤ 1 のとき（c = OQ₁→·OQ₂→）。 -/
theorem preimage_boundary {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} {Q₁ Q₂ : Plane}
    (e : (ℝ × ℝ) ≃L[ℝ] Plane) (he : ∀ x : ℝ × ℝ, e x = x.1 • Q₁ + x.2 • Q₂) (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hℓ₁ : (ℓ₁ : Set Plane) = {X | ⟪Q₁, X⟫ = 1})
    (hℓ₂ : (ℓ₂ : Set Plane) = {X | ⟪Q₂, X⟫ = 1}) :
    e ⁻¹' boundary ℓ₁ ℓ₂ Q₁ Q₂ =
      {x | x.1 + ⟪Q₁, Q₂⟫ * x.2 = 1} ∪ {x | ⟪Q₁, Q₂⟫ * x.1 + x.2 = 1} ∪
        {x | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1} := by
  ext x
  have h1 : e x ∈ (ℓ₁ : Set Plane) ↔ x.1 + ⟪Q₁, Q₂⟫ * x.2 = 1 := by
    rw [hℓ₁, Set.mem_ofPred_eq, he, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hQ₁]
    ring_nf
  have h2 : e x ∈ (ℓ₂ : Set Plane) ↔ ⟪Q₁, Q₂⟫ * x.1 + x.2 = 1 := by
    rw [hℓ₂, Set.mem_ofPred_eq, he, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hQ₂, real_inner_comm Q₂ Q₁]
    ring_nf
  have h3 : e x ∈ segment ℝ O Q₁ ↔ x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1 := by
    rw [O_eq, segment_eq_image]
    constructor
    · rintro ⟨θ, hθ, hθx⟩
      have : x = (θ, 0) := e.injective (by rw [← hθx, he]; simp)
      subst this
      exact ⟨rfl, hθ.1, hθ.2⟩
    · rintro ⟨hx2, hx1, hx1'⟩
      exact ⟨x.1, ⟨hx1, hx1'⟩, by rw [he, hx2]; simp⟩
  have h4 : e x ∈ segment ℝ O Q₂ ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
    rw [O_eq, segment_eq_image]
    constructor
    · rintro ⟨θ, hθ, hθx⟩
      have : x = (0, θ) := e.injective (by rw [← hθx, he]; simp)
      subst this
      exact ⟨rfl, hθ.1, hθ.2⟩
    · rintro ⟨hx1, hx2, hx2'⟩
      exact ⟨x.2, ⟨hx2, hx2'⟩, by rw [he, hx1]; simp⟩
  simp only [boundary, Set.mem_preimage, Set.mem_union, h1, h2, h3, h4, Set.mem_ofPred_eq]

/-- 斜交座標で見た四角形（境界を含む）：-1 < c < 1，α(1 + c) = 1 のとき，2直線 s + ct = 1，
cs + t = 1 と線分 t = 0（0 ≤ s ≤ 1），s = 0（0 ≤ t ≤ 1）で囲まれた部分（境界を含む）は
s ≥ 0，t ≥ 0，s + ct ≤ 1，cs + t ≤ 1 の表す四角形（頂点 (0, 0)，(1, 0)，(α, α)，(0, 1)）。 -/
theorem closure_enclosed_kite {c α : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1) (hα : α * (1 + c) = 1) :
    closure {x : ℝ × ℝ | x ∉ {x : ℝ × ℝ | x.1 + c * x.2 = 1} ∪ {x | c * x.1 + x.2 = 1} ∪
        {x | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1} ∧
      Bornology.IsBounded (connectedComponentIn ({x : ℝ × ℝ | x.1 + c * x.2 = 1} ∪
        {x | c * x.1 + x.2 = 1} ∪ {x | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪
        {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1})ᶜ x)} =
      {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + c * x.2 ≤ 1 ∧ c * x.1 + x.2 ≤ 1} := by
  set S : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 + c * x.2 = 1} ∪ {x | c * x.1 + x.2 = 1} ∪
    {x | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1} with hS
  set K : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + c * x.2 ≤ 1 ∧ c * x.1 + x.2 ≤ 1}
    with hK
  set U : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + c * x.2 < 1 ∧ c * x.1 + x.2 < 1}
    with hU
  have hα0 : 0 < α := by nlinarith
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
      continuous_snd).inter ((isOpen_lt (f := fun x : ℝ × ℝ ↦ x.1 + c * x.2) (by fun_prop)
        continuous_const).inter
        (isOpen_lt (f := fun x : ℝ × ℝ ↦ c * x.1 + x.2) (by fun_prop) continuous_const)))
  have hKc : IsClosed K :=
    (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const
      continuous_snd).inter ((isClosed_le (f := fun x : ℝ × ℝ ↦ x.1 + c * x.2) (by fun_prop)
        continuous_const).inter
        (isClosed_le (f := fun x : ℝ × ℝ ↦ c * x.1 + x.2) (by fun_prop) continuous_const)))
  have hUK : U ⊆ K := fun x ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hUS : U ⊆ Sᶜ := by
    rintro x ⟨h1, h2, h3, h4⟩ (((h | h) | h) | h)
    · exact h3.ne h
    · exact h4.ne h
    · exact h2.ne' h.1
    · exact h1.ne' h.1
  have hSK : Sᶜ ∩ K ⊆ U := by
    rintro x ⟨hxS, h1, h2, h3, h4⟩
    refine ⟨h1.lt_of_ne fun h ↦ hxS (Or.inr ⟨h.symm, h2, ?_⟩),
      h2.lt_of_ne fun h ↦ hxS (Or.inl (Or.inr ⟨h.symm, h1, ?_⟩)),
      h3.lt_of_ne fun h ↦ hxS (Or.inl (Or.inl (Or.inl h))),
      h4.lt_of_ne fun h ↦ hxS (Or.inl (Or.inl (Or.inr h)))⟩
    · rw [← h] at h4; linarith
    · rw [← h] at h3; linarith
  -- 凸結合で不等式が保たれる
  have hcomb : ∀ {a b u v r : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u < r → v < r →
      a * u + b * v < r := by
    intro a b u v r ha hb hab hu hv
    rcases ha.eq_or_lt with h | h
    · subst h
      simp only [zero_add] at hab
      subst hab
      linarith
    · have : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_lt_mul_of_pos_left hu h, mul_le_mul_of_nonneg_left hv.le hb]
  have hUconv : Convex ℝ U := by
    rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
    simp only [hU, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hcomb ha hb hab (neg_lt_zero.2 hx1) (neg_lt_zero.2 hy1); linarith
    · have := hcomb ha hb hab (neg_lt_zero.2 hx2) (neg_lt_zero.2 hy2); linarith
    · have := hcomb ha hb hab hx3 hy3; linarith
    · have := hcomb ha hb hab hx4 hy4; linarith
  have hKconv : Convex ℝ K := by
    rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
    simp only [hK, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx4 ha, mul_le_mul_of_nonneg_left hy4 hb]
  have hUb : Bornology.IsBounded U := by
    refine (Metric.isBounded_Icc (0 : ℝ × ℝ) (2 * α, 2 * α)).subset ?_
    rintro x ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1.le, h2.le⟩, ⟨?_, ?_⟩⟩
    · change x.1 ≤ 2 * α
      nlinarith
    · change x.2 ≤ 2 * α
      nlinarith
  have hPK : ((α, α) : ℝ × ℝ) ∈ K := ⟨hα0.le, hα0.le, by linarith, by linarith⟩
  -- 囲まれた部分は四角形の内部 U
  have henc : {x | x ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)} = U := by
    ext x
    constructor
    · rintro ⟨hxS, hb⟩
      by_contra hxU
      have hxK : x ∉ K := fun hxK ↦ hxU (hSK ⟨hxS, hxK⟩)
      -- x から，(α, α) と反対の向きに伸びる半直線は S と交わらない
      have hv : ((x.1 - α, x.2 - α) : ℝ × ℝ) ≠ 0 := by
        intro h
        apply hxK
        have h1 : x.1 = α := by have := congrArg Prod.fst h; simp at this; linarith
        have h2 : x.2 = α := by have := congrArg Prod.snd h; simp at this; linarith
        rw [show x = (α, α) from Prod.ext h1 h2]
        exact hPK
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray hv (fun t ht hmem ↦ ?_) hb
      -- 半直線上の点 y は，(α, α) を K の点とする凸性から K の外にある
      have hy : (x.1 + t * (x.1 - α), x.2 + t * (x.2 - α)) ∉ K := by
        intro hyK
        apply hxK
        have hmem' := hKconv.add_smul_sub_mem hPK hyK (t := 1 / (1 + t))
          ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
        convert hmem' using 1
        ext <;> simp <;> field_simp <;> ring
      have hsegK₁ : ∀ y : ℝ × ℝ, y.2 = 0 ∧ 0 ≤ y.1 ∧ y.1 ≤ 1 → y ∈ K := by
        rintro y ⟨h1, h2, h3⟩
        refine ⟨h2, h1.ge, ?_, ?_⟩ <;> rw [h1] <;> nlinarith
      have hsegK₂ : ∀ y : ℝ × ℝ, y.1 = 0 ∧ 0 ≤ y.2 ∧ y.2 ≤ 1 → y ∈ K := by
        rintro y ⟨h1, h2, h3⟩
        refine ⟨h1.ge, h2, ?_, ?_⟩ <;> rw [h1] <;> nlinarith
      have hx1 : x.1 + c * x.2 ≠ 1 := fun h ↦ hxS (Or.inl (Or.inl (Or.inl h)))
      have hx2 : c * x.1 + x.2 ≠ 1 := fun h ↦ hxS (Or.inl (Or.inl (Or.inr h)))
      have ht1 : (1 + t) ≠ 0 := by positivity
      dsimp only at hmem
      rcases hmem with ((h | h) | h) | h
      · -- 直線 PX と ℓ₁ は P でしか交わらない
        have h' : (1 + t) * (x.1 + c * x.2 - 1) = 0 := by
          simp only [Set.mem_ofPred_eq] at h
          linear_combination h + t * hα
        exact hx1 (by linarith [(mul_eq_zero.1 h').resolve_left ht1])
      · have h' : (1 + t) * (c * x.1 + x.2 - 1) = 0 := by
          simp only [Set.mem_ofPred_eq] at h
          linear_combination h + t * hα
        exact hx2 (by linarith [(mul_eq_zero.1 h').resolve_left ht1])
      · exact hy (hsegK₁ _ h)
      · exact hy (hsegK₂ _ h)
    · intro hx
      refine ⟨hUS hx, ?_⟩
      rw [NyushiMath.connectedComponentIn_eq_of_isOpen hUo hKc hUK hUS hSK
        hUconv.isPreconnected hx]
      exact hUb
  rw [henc]
  -- U の閉包は K
  apply Set.Subset.antisymm (closure_minimal hUK hKc)
  rintro x ⟨h1, h2, h3, h4⟩
  -- x と U の点 (1/4, 1/4) を結ぶ線分（x を除く）は U に含まれる
  have hφ : Continuous fun θ : ℝ ↦ x + θ • (((1 / 4 : ℝ), (1 / 4 : ℝ)) - x) := by fun_prop
  have h0 : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hmaps : Set.MapsTo (fun θ : ℝ ↦ x + θ • (((1 / 4 : ℝ), (1 / 4 : ℝ)) - x))
      (Set.Ioc 0 1) U := by
    rintro θ ⟨hθ0, hθ1⟩
    have hθ : 0 ≤ 1 - θ := by linarith
    simp only [hU, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hθ h1]
    · nlinarith [mul_nonneg hθ h2]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hθ, mul_pos hθ0 (by linarith : (0 : ℝ) < 3 - c)]
    · nlinarith [mul_le_mul_of_nonneg_left h4 hθ, mul_pos hθ0 (by linarith : (0 : ℝ) < 3 - c)]
  simpa using map_mem_closure hφ h0 hmaps

/-- 異なる 2 つの接点について OQ₁→·OQ₂→ < 1。 -/
theorem inner_lt_one {Q₁ Q₂ : Plane} (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1) (hne : Q₁ ≠ Q₂) :
    ⟪Q₁, Q₂⟫ < 1 := by
  have h := norm_sub_sq_real Q₁ Q₂
  have hpos : 0 < ‖Q₁ - Q₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [hQ₁, hQ₂] at h
  nlinarith

/-- 2 つの接点について OQ₁→·OQ₂→ > -1（OQ₁→ + OQ₂→ と OP→ の内積は 2 で，OQ₁→ + OQ₂→ ≠ 0）。 -/
theorem neg_one_lt_inner {P Q₁ Q₂ : Plane} (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1)
    (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) : -1 < ⟪Q₁, Q₂⟫ := by
  have h := norm_add_sq_real Q₁ Q₂
  have hne' : Q₁ + Q₂ ≠ 0 := by
    intro h0
    have := congrArg (fun X ↦ ⟪X, P⟫) h0
    simp only [inner_add_left, inner_zero_left, hP₁, hP₂] at this
    norm_num at this
  have hpos : 0 < ‖Q₁ + Q₂‖ := norm_pos_iff.2 hne'
  rw [hQ₁, hQ₂] at h
  nlinarith

/-- 斜交座標で見た四角形：X = sOQ₁→ + tOQ₂→ と表すと，OP→ = α(OQ₁→ + OQ₂→)（α(1 + c) = 1，
c = OQ₁→·OQ₂→）で，X が直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ で囲まれた四角形（境界を含む）にあるのは
s ≥ 0，t ≥ 0，s + ct ≤ 1，cs + t ≤ 1 のとき。 -/
theorem exists_coord_region {P Q₁ Q₂ : Plane} {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set Plane) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set Plane) = {X | ⟪Q₂, X⟫ = 1}) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∃ α : ℝ, (∀ x : ℝ × ℝ, e x = x.1 • Q₁ + x.2 • Q₂) ∧
      α * (1 + ⟪Q₁, Q₂⟫) = 1 ∧ P = α • Q₁ + α • Q₂ ∧
      ∀ x : ℝ × ℝ, e x ∈ region ℓ₁ ℓ₂ Q₁ Q₂ ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
        x.1 + ⟪Q₁, Q₂⟫ * x.2 ≤ 1 ∧ ⟪Q₁, Q₂⟫ * x.1 + x.2 ≤ 1 := by
  -- c = OQ₁→·OQ₂→ は -1 < c < 1
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := inner_lt_one hQ₁ hQ₂ hne
  have hc₁ : -1 < ⟪Q₁, Q₂⟫ := neg_one_lt_inner hQ₁ hQ₂ hP₁ hP₂
  obtain ⟨e, he⟩ := exists_coord hQ₁ hQ₂ (by nlinarith)
  -- OP→ = α(OQ₁→ + OQ₂→)
  obtain ⟨y, hy⟩ := e.surjective P
  rw [he] at hy
  have hy1 : y.1 + ⟪Q₁, Q₂⟫ * y.2 = 1 := by
    rw [← hP₁, ← hy, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hQ₁]
    ring
  have hy2 : ⟪Q₁, Q₂⟫ * y.1 + y.2 = 1 := by
    rw [← hP₂, ← hy, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hQ₂, real_inner_comm Q₂ Q₁]
    ring
  have hyy : y.1 = y.2 := by
    have : (y.1 - y.2) * (1 - ⟪Q₁, Q₂⟫) = 0 := by linear_combination hy1 - hy2
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
  have hα : y.2 * (1 + ⟪Q₁, Q₂⟫) = 1 := by rw [hyy] at hy1; linarith
  refine ⟨e, y.2, he, hα, by rw [← hy, hyy], fun x ↦ ?_⟩
  rw [← Set.mem_preimage, region, NyushiMath.preimage_closure_enclosed e,
    preimage_boundary e he hQ₁ hQ₂ hℓ₁ hℓ₂, closure_enclosed_kite hc₁ hc₂ hα]
  rfl

/-- 四角形は対角線 OP で 2 つの三角形に分かれる：直線 ℓ₁，ℓ₂（OQᵢ→·OX→ = 1），線分 OQ₁，OQ₂ で
囲まれた四角形（境界を含む）は，三角形 OQ₁P と三角形 OPQ₂ を合わせたもの。 -/
theorem region_eq {P Q₁ Q₂ : Plane} {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set Plane) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set Plane) = {X | ⟪Q₂, X⟫ = 1}) :
    region ℓ₁ ℓ₂ Q₁ Q₂ = convexHull ℝ {O, Q₁, P} ∪ convexHull ℝ {O, P, Q₂} := by
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := inner_lt_one hQ₁ hQ₂ hne
  have hc₁ : -1 < ⟪Q₁, Q₂⟫ := neg_one_lt_inner hQ₁ hQ₂ hP₁ hP₂
  obtain ⟨e, α, he, hα, hP, hreg⟩ := exists_coord_region hQ₁ hQ₂ hP₁ hP₂ hne hℓ₁ hℓ₂
  have hα0 : 0 < α := by nlinarith
  ext X
  obtain ⟨x, rfl⟩ := e.surjective X
  rw [hreg, Set.mem_union, O_eq, NyushiMath.mem_convexHull_triangle_zero_iff,
    NyushiMath.mem_convexHull_triangle_zero_iff, he, hP]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total x.2 x.1 with h | h
    · -- t ≤ s なら三角形 OQ₁P
      left
      refine ⟨x.1 - x.2, x.2 * (1 + ⟪Q₁, Q₂⟫), by linarith, by nlinarith, by linarith, ?_⟩
      have : x.2 * (1 + ⟪Q₁, Q₂⟫) * α = x.2 := by
        rw [mul_assoc, mul_comm (1 + _), hα, mul_one]
      rw [smul_add, smul_smul, smul_smul, this]
      module
    · -- s ≤ t なら三角形 OPQ₂
      right
      refine ⟨x.1 * (1 + ⟪Q₁, Q₂⟫), x.2 - x.1, by nlinarith, by linarith, by linarith, ?_⟩
      have : x.1 * (1 + ⟪Q₁, Q₂⟫) * α = x.1 := by
        rw [mul_assoc, mul_comm (1 + _), hα, mul_one]
      rw [smul_add, smul_smul, smul_smul, this]
      module
  · rintro (⟨a, b, ha, hb, hab, h⟩ | ⟨a, b, ha, hb, hab, h⟩)
    · have hx : x = (a + b * α, b * α) := e.injective (by
        rw [he, he, h]
        simp only [smul_add, smul_smul]
        module)
      have hb' : b * α * (1 + ⟪Q₁, Q₂⟫) = b := by rw [mul_assoc, hα, mul_one]
      subst hx
      refine ⟨by positivity, by positivity, by linarith, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right hc₂.le ha]
    · have hx : x = (a * α, a * α + b) := e.injective (by
        rw [he, he, h]
        simp only [smul_add, smul_smul]
        module)
      have ha' : a * α * (1 + ⟪Q₁, Q₂⟫) = a := by rw [mul_assoc, hα, mul_one]
      subst hx
      refine ⟨by positivity, by positivity, ?_, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_right hc₂.le hb]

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
      (volume_inter_triangles hQ₁ hQ₂ hP₁ hP₂ (inner_lt_one hQ₁ hQ₂ hQne)),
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
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := inner_lt_one hQ₁ hQ₂ hne
  have hc₁ : -1 < ⟪Q₁, Q₂⟫ := neg_one_lt_inner hQ₁ hQ₂ hP₁ hP₂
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
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := inner_lt_one hQ₁ hQ₂ hne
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
        have : 0 < α := by nlinarith [neg_one_lt_inner hQ₁ hQ₂ hP₁ hP₂]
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
  have hc₁ := neg_one_lt_inner hQ₁ hQ₂ hP₁ hP₂
  have hc₂ := inner_lt_one hQ₁ hQ₂ hQne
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
