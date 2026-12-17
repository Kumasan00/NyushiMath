module

public import Mathlib
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.RegionBetween

/-!
# 2本の接線と2本の半径で囲まれた四角形

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 円外の点 P から引いた2本の接線と，2つの接点 Q₁，Q₂ への半径 OQ₁，OQ₂ で囲まれた四角形は，
  三角形 OQ₁P と三角形 OPQ₂ を合わせたもの（答案では「四角形 OQ₁PQ₂ = △OQ₁P + △OQ₂P」として
  暗黙に前提される）。

囲まれた部分は，境界の和集合 S の補集合の連結成分のうち有界なものに属する点全体の閉包で書く。
円は原点 O を中心とする単位円で，接点 Q における接線を ⟪Q, X⟫ = 1 で与える（接線が接点における
半径に垂直であることは `NyushiMath/Lib/Circle.lean` の `inter_sphere_eq_singleton_iff` で導く）。
証明では OQ₁→，OQ₂→ を基底とする斜交座標に直し，
四角形 s, t ≥ 0，s + ct ≤ 1，cs + t ≤ 1（c = OQ₁→·OQ₂→）の内部が補集合の連結成分になることを示す。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

variable {P Q₁ Q₂ : EuclideanSpace ℝ (Fin 2)} {ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}

/-- 斜交座標：|OQ₁→| = |OQ₂→| = 1，(OQ₁→·OQ₂→)² < 1 のとき，(s, t) ↦ s OQ₁→ + t OQ₂→ は
平面の座標を与える（線形同型）。 -/
theorem exists_coord_of_inner_sq_lt_one (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1)
    (hc : ⟪Q₁, Q₂⟫ ^ 2 < 1) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x : ℝ × ℝ, e x = x.1 • Q₁ + x.2 • Q₂ := by
  let f : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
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
theorem preimage_tangents_radii (e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (he : ∀ x : ℝ × ℝ, e x = x.1 • Q₁ + x.2 • Q₂) (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hℓ₁ : (ℓ₁ : Set _) = {X | ⟪Q₁, X⟫ = 1})
    (hℓ₂ : (ℓ₂ : Set _) = {X | ⟪Q₂, X⟫ = 1}) :
    e ⁻¹' ((ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ 0 Q₁ ∪ segment ℝ 0 Q₂) =
      {x | x.1 + ⟪Q₁, Q₂⟫ * x.2 = 1} ∪ {x | ⟪Q₁, Q₂⟫ * x.1 + x.2 = 1} ∪
        {x | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1} := by
  ext x
  have h1 : e x ∈ (ℓ₁ : Set _) ↔ x.1 + ⟪Q₁, Q₂⟫ * x.2 = 1 := by
    rw [hℓ₁, Set.mem_ofPred_eq, he, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hQ₁]
    ring_nf
  have h2 : e x ∈ (ℓ₂ : Set _) ↔ ⟪Q₁, Q₂⟫ * x.1 + x.2 = 1 := by
    rw [hℓ₂, Set.mem_ofPred_eq, he, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hQ₂, real_inner_comm Q₂ Q₁]
    ring_nf
  have h3 : e x ∈ segment ℝ 0 Q₁ ↔ x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1 := by
    rw [segment_eq_image]
    constructor
    · rintro ⟨θ, hθ, hθx⟩
      have : x = (θ, 0) := e.injective (by rw [← hθx, he]; simp)
      subst this
      exact ⟨rfl, hθ.1, hθ.2⟩
    · rintro ⟨hx2, hx1, hx1'⟩
      exact ⟨x.1, ⟨hx1, hx1'⟩, by rw [he, hx2]; simp⟩
  have h4 : e x ∈ segment ℝ 0 Q₂ ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
    rw [segment_eq_image]
    constructor
    · rintro ⟨θ, hθ, hθx⟩
      have : x = (0, θ) := e.injective (by rw [← hθx, he]; simp)
      subst this
      exact ⟨rfl, hθ.1, hθ.2⟩
    · rintro ⟨hx1, hx2, hx2'⟩
      exact ⟨x.2, ⟨hx2, hx2'⟩, by rw [he, hx1]; simp⟩
  simp only [Set.mem_preimage, Set.mem_union, h1, h2, h3, h4, Set.mem_ofPred_eq]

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
      refine not_isBounded_connectedComponentIn_of_ray hv (fun t ht hmem ↦ ?_) hb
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
      rw [connectedComponentIn_eq_of_isOpen hUo hKc hUK hUS hSK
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
theorem inner_lt_one_of_norm_eq_one (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1) (hne : Q₁ ≠ Q₂) :
    ⟪Q₁, Q₂⟫ < 1 := by
  have h := norm_sub_sq_real Q₁ Q₂
  have hpos : 0 < ‖Q₁ - Q₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [hQ₁, hQ₂] at h
  nlinarith

/-- 2 つの接点について OQ₁→·OQ₂→ > -1（OQ₁→ + OQ₂→ と OP→ の内積は 2 で，OQ₁→ + OQ₂→ ≠ 0）。 -/
theorem neg_one_lt_inner_of_inner_eq_one (hQ₁ : ‖Q₁‖ = 1) (hQ₂ : ‖Q₂‖ = 1)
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
theorem exists_coord_closure_enclosed_tangents_radii (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set _) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set _) = {X | ⟪Q₂, X⟫ = 1}) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), ∃ α : ℝ,
      (∀ x : ℝ × ℝ, e x = x.1 • Q₁ + x.2 • Q₂) ∧
      α * (1 + ⟪Q₁, Q₂⟫) = 1 ∧ P = α • Q₁ + α • Q₂ ∧
      ∀ x : ℝ × ℝ, e x ∈ closure {X | X ∉ (ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ 0 Q₁ ∪ segment ℝ 0 Q₂ ∧
          Bornology.IsBounded
            (connectedComponentIn ((ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ 0 Q₁ ∪ segment ℝ 0 Q₂)ᶜ X)} ↔
        0 ≤ x.1 ∧ 0 ≤ x.2 ∧
        x.1 + ⟪Q₁, Q₂⟫ * x.2 ≤ 1 ∧ ⟪Q₁, Q₂⟫ * x.1 + x.2 ≤ 1 := by
  -- c = OQ₁→·OQ₂→ は -1 < c < 1
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := inner_lt_one_of_norm_eq_one hQ₁ hQ₂ hne
  have hc₁ : -1 < ⟪Q₁, Q₂⟫ := neg_one_lt_inner_of_inner_eq_one hQ₁ hQ₂ hP₁ hP₂
  obtain ⟨e, he⟩ := exists_coord_of_inner_sq_lt_one hQ₁ hQ₂ (by nlinarith)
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
  rw [← Set.mem_preimage, preimage_closure_enclosed e,
    preimage_tangents_radii e he hQ₁ hQ₂ hℓ₁ hℓ₂, closure_enclosed_kite hc₁ hc₂ hα]
  rfl

/-- 2本の接線と2本の半径で囲まれた四角形は，2つの直角三角形の和：原点 O 中心の単位円の外の点 P
から引いた2本の接線 ℓ₁，ℓ₂（接点 Qᵢ における接線 OQᵢ→·OX→ = 1）と線分 OQ₁，OQ₂ で囲まれた
四角形（境界を含む）は，対角線 OP で分けた三角形 OQ₁P と三角形 OPQ₂ を合わせたもの。 -/
theorem closure_enclosed_tangents_radii (hQ₁ : ‖Q₁‖ = 1)
    (hQ₂ : ‖Q₂‖ = 1) (hP₁ : ⟪Q₁, P⟫ = 1) (hP₂ : ⟪Q₂, P⟫ = 1) (hne : Q₁ ≠ Q₂)
    (hℓ₁ : (ℓ₁ : Set _) = {X | ⟪Q₁, X⟫ = 1}) (hℓ₂ : (ℓ₂ : Set _) = {X | ⟪Q₂, X⟫ = 1}) :
    closure {X | X ∉ (ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ 0 Q₁ ∪ segment ℝ 0 Q₂ ∧
        Bornology.IsBounded
          (connectedComponentIn ((ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ 0 Q₁ ∪ segment ℝ 0 Q₂)ᶜ X)} =
      convexHull ℝ {0, Q₁, P} ∪ convexHull ℝ {0, P, Q₂} := by
  have hc₂ : ⟪Q₁, Q₂⟫ < 1 := inner_lt_one_of_norm_eq_one hQ₁ hQ₂ hne
  have hc₁ : -1 < ⟪Q₁, Q₂⟫ := neg_one_lt_inner_of_inner_eq_one hQ₁ hQ₂ hP₁ hP₂
  obtain ⟨e, α, he, hα, hP, hreg⟩ :=
    exists_coord_closure_enclosed_tangents_radii hQ₁ hQ₂ hP₁ hP₂ hne hℓ₁ hℓ₂
  have hα0 : 0 < α := by nlinarith
  ext X
  obtain ⟨x, rfl⟩ := e.surjective X
  rw [hreg, Set.mem_union, mem_convexHull_triangle_zero_iff,
    mem_convexHull_triangle_zero_iff, he, hP]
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

end NyushiMath
