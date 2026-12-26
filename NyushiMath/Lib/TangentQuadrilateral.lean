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
- この四角形は，OQ₁→，OQ₂→ を基底とする斜交座標 OX→ = sOQ₁→ + tOQ₂→ で
  s, t ≥ 0，s + ct ≤ 1，cs + t ≤ 1（c = cos ∠Q₁OQ₂）と表される（四角形をほかの分け方で扱うときに使う）。

囲まれた部分は，境界の和集合 S の補集合の連結成分のうち有界なものに属する点全体の閉包で書く。
円は中心 O，半径 r で，接点 Q における接線を OQ→·OX→ = r² で与える（接線が接点における
半径に垂直であることは `NyushiMath/Lib/Circle.lean` の `inter_sphere_eq_singleton_iff` で導く）。
c は OQ₁→·OQ₂→ = cr² で与える（原点中心の単位円なら c = OQ₁→·OQ₂→）。
証明では斜交座標に直し，四角形 s, t ≥ 0，s + ct ≤ 1，cs + t ≤ 1 の内部が補集合の連結成分に
なることを示す。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

variable {O P Q₁ Q₂ : EuclideanSpace ℝ (Fin 2)} {r c : ℝ}
  {ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}

/-- 斜交座標：|u| = |v| = r > 0，(u·v)² < r⁴（u，v が平行でない）のとき，(s, t) ↦ su + tv は
平面の座標を与える（線形同型）。 -/
private theorem exists_coord_of_inner_sq_lt {u v : EuclideanSpace ℝ (Fin 2)} (hr : 0 < r)
    (hu : ‖u‖ = r) (hv : ‖v‖ = r) (huv : ⟪u, v⟫ ^ 2 < r ^ 4) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ x : ℝ × ℝ, e x = x.1 • u + x.2 • v := by
  let f : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hf : ∀ x : ℝ × ℝ, f x = x.1 • u + x.2 • v := fun x ↦ rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hf] at hx
    have h1 := congrArg (fun X ↦ ⟪u, X⟫) hx
    have h2 := congrArg (fun X ↦ ⟪v, X⟫) hx
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hv,
      inner_zero_right, real_inner_comm u v] at h1 h2
    have h3 : x.2 * (r ^ 4 - ⟪u, v⟫ ^ 2) = 0 := by linear_combination r ^ 2 * h2 - ⟪u, v⟫ * h1
    have hx2 : x.2 = 0 := (mul_eq_zero.1 h3).resolve_right (by linarith)
    have h4 : x.1 * r ^ 2 = 0 := by rw [hx2] at h1; linear_combination h1
    have hx1 : x.1 = 0 := (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 hr.ne')
    exact Prod.ext hx1 hx2
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  exact ⟨(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).toContinuousLinearEquiv, hf⟩

/-- 斜交座標で見た境界：直線 ℓᵢ が OQᵢ→·OX→ = r² のとき，OX→ = sOQ₁→ + tOQ₂→ である点 X が
直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ の上にあるのは，それぞれ s + ct = 1，cs + t = 1，
t = 0 かつ 0 ≤ s ≤ 1，s = 0 かつ 0 ≤ t ≤ 1 のとき（OQ₁→·OQ₂→ = cr²）。 -/
private theorem preimage_tangents_radii (e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (he : ∀ x : ℝ × ℝ, e x = x.1 • (Q₁ - O) + x.2 • (Q₂ - O)) (hr : 0 < r)
    (hQ₁ : dist Q₁ O = r) (hQ₂ : dist Q₂ O = r) (hc : ⟪Q₁ - O, Q₂ - O⟫ = c * r ^ 2)
    (hℓ₁ : (ℓ₁ : Set _) = {X | ⟪Q₁ - O, X - O⟫ = r ^ 2})
    (hℓ₂ : (ℓ₂ : Set _) = {X | ⟪Q₂ - O, X - O⟫ = r ^ 2}) :
    (fun x ↦ e x + O) ⁻¹' ((ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ O Q₁ ∪ segment ℝ O Q₂) =
      {x | x.1 + c * x.2 = 1} ∪ {x | c * x.1 + x.2 = 1} ∪
        {x | x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1} ∪ {x | x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1} := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hn₁ : ⟪Q₁ - O, Q₁ - O⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hQ₁]
  have hn₂ : ⟪Q₂ - O, Q₂ - O⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hQ₂]
  have hc' : ⟪Q₂ - O, Q₁ - O⟫ = c * r ^ 2 := by rw [real_inner_comm, hc]
  ext x
  have h1 : e x + O ∈ (ℓ₁ : Set _) ↔ x.1 + c * x.2 = 1 := by
    rw [hℓ₁, Set.mem_ofPred_eq, add_sub_cancel_right, he, inner_add_right, inner_smul_right,
      inner_smul_right, hn₁, hc]
    constructor
    · intro h
      exact mul_right_cancel₀ hr2 (by linear_combination h)
    · intro h
      linear_combination r ^ 2 * h
  have h2 : e x + O ∈ (ℓ₂ : Set _) ↔ c * x.1 + x.2 = 1 := by
    rw [hℓ₂, Set.mem_ofPred_eq, add_sub_cancel_right, he, inner_add_right, inner_smul_right,
      inner_smul_right, hn₂, hc']
    constructor
    · intro h
      exact mul_right_cancel₀ hr2 (by linear_combination h)
    · intro h
      linear_combination r ^ 2 * h
  have h3 : e x + O ∈ segment ℝ O Q₁ ↔ x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 1 := by
    rw [segment_eq_image]
    constructor
    · rintro ⟨θ, hθ, hθx⟩
      have : x = (θ, 0) := e.injective (by
        rw [eq_sub_of_add_eq hθx.symm, he]
        simp only [zero_smul, add_zero]
        module)
      subst this
      exact ⟨rfl, hθ.1, hθ.2⟩
    · rintro ⟨hx2, hx1, hx1'⟩
      refine ⟨x.1, ⟨hx1, hx1'⟩, ?_⟩
      simp only [he, hx2, zero_smul, add_zero]
      module
  have h4 : e x + O ∈ segment ℝ O Q₂ ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
    rw [segment_eq_image]
    constructor
    · rintro ⟨θ, hθ, hθx⟩
      have : x = (0, θ) := e.injective (by
        rw [eq_sub_of_add_eq hθx.symm, he]
        simp only [zero_smul, zero_add]
        module)
      subst this
      exact ⟨rfl, hθ.1, hθ.2⟩
    · rintro ⟨hx1, hx2, hx2'⟩
      refine ⟨x.2, ⟨hx2, hx2'⟩, ?_⟩
      simp only [he, hx1, zero_smul, zero_add]
      module
  simp only [Set.mem_preimage, Set.mem_union, h1, h2, h3, h4, Set.mem_ofPred_eq]

/-- 斜交座標で見た四角形（境界を含む）：-1 < c < 1，α(1 + c) = 1 のとき，2直線 s + ct = 1，
cs + t = 1 と線分 t = 0（0 ≤ s ≤ 1），s = 0（0 ≤ t ≤ 1）で囲まれた部分（境界を含む）は
s ≥ 0，t ≥ 0，s + ct ≤ 1，cs + t ≤ 1 の表す四角形（頂点 (0, 0)，(1, 0)，(α, α)，(0, 1)）。 -/
private theorem closure_enclosed_kite {c α : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1)
    (hα : α * (1 + c) = 1) :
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

/-- 2つの接点について c = cos ∠Q₁OQ₂ > -1（OQ₁→ + OQ₂→ と OP→ の内積は 2r² で，
OQ₁→ + OQ₂→ ≠ 0）。 -/
theorem neg_one_lt_of_inner_eq_sq (hr : 0 < r) (hQ₁ : dist Q₁ O = r) (hQ₂ : dist Q₂ O = r)
    (hP₁ : ⟪Q₁ - O, P - O⟫ = r ^ 2) (hP₂ : ⟪Q₂ - O, P - O⟫ = r ^ 2)
    (hc : ⟪Q₁ - O, Q₂ - O⟫ = c * r ^ 2) : -1 < c := by
  have h := norm_add_sq_real (Q₁ - O) (Q₂ - O)
  have hne' : Q₁ - O + (Q₂ - O) ≠ 0 := by
    intro h0
    have := congrArg (fun X ↦ ⟪X, P - O⟫) h0
    simp only [inner_add_left, inner_zero_left, hP₁, hP₂] at this
    nlinarith [pow_pos hr 2]
  have hpos : 0 < ‖Q₁ - O + (Q₂ - O)‖ := norm_pos_iff.2 hne'
  rw [← dist_eq_norm Q₁ O, ← dist_eq_norm Q₂ O, hQ₁, hQ₂, hc] at h
  nlinarith [pow_pos hpos 2, pow_pos hr 2]

/-- 相異なる2つの接点について c = cos ∠Q₁OQ₂ < 1（|Q₁Q₂|² = 2r² - 2cr² > 0）。 -/
private theorem lt_one_of_ne (hQ₁ : dist Q₁ O = r) (hQ₂ : dist Q₂ O = r) (hne : Q₁ ≠ Q₂)
    (hc : ⟪Q₁ - O, Q₂ - O⟫ = c * r ^ 2) : c < 1 := by
  have h := norm_sub_sq_real (Q₁ - O) (Q₂ - O)
  have hpos : 0 < ‖Q₁ - O - (Q₂ - O)‖ := by
    rw [sub_sub_sub_cancel_right]
    exact norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [← dist_eq_norm Q₁ O, ← dist_eq_norm Q₂ O, hQ₁, hQ₂, hc] at h
  nlinarith [pow_pos hpos 2, sq_nonneg r]

/-- 斜交座標で見た四角形：OX→ = sOQ₁→ + tOQ₂→ と表すと，OP→ = α(OQ₁→ + OQ₂→)（α(1 + c) = 1，
OQ₁→·OQ₂→ = cr²）で，X が直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ で囲まれた四角形（境界を含む）にあるのは
s ≥ 0，t ≥ 0，s + ct ≤ 1，cs + t ≤ 1 のとき。 -/
theorem exists_coord_closure_enclosed_tangents_radii (hr : 0 < r) (hQ₁ : dist Q₁ O = r)
    (hQ₂ : dist Q₂ O = r) (hP₁ : ⟪Q₁ - O, P - O⟫ = r ^ 2) (hP₂ : ⟪Q₂ - O, P - O⟫ = r ^ 2)
    (hne : Q₁ ≠ Q₂) (hc : ⟪Q₁ - O, Q₂ - O⟫ = c * r ^ 2)
    (hℓ₁ : (ℓ₁ : Set _) = {X | ⟪Q₁ - O, X - O⟫ = r ^ 2})
    (hℓ₂ : (ℓ₂ : Set _) = {X | ⟪Q₂ - O, X - O⟫ = r ^ 2}) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), ∃ α : ℝ,
      (∀ x : ℝ × ℝ, e x = x.1 • (Q₁ - O) + x.2 • (Q₂ - O)) ∧
      α * (1 + c) = 1 ∧ P - O = α • (Q₁ - O) + α • (Q₂ - O) ∧
      ∀ x : ℝ × ℝ, e x + O ∈ closure {X | X ∉ (ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ O Q₁ ∪ segment ℝ O Q₂ ∧
          Bornology.IsBounded
            (connectedComponentIn ((ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ O Q₁ ∪ segment ℝ O Q₂)ᶜ X)} ↔
        0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + c * x.2 ≤ 1 ∧ c * x.1 + x.2 ≤ 1 := by
  -- c は -1 < c < 1
  have hc₂ : c < 1 := lt_one_of_ne hQ₁ hQ₂ hne hc
  have hc₁ : -1 < c := neg_one_lt_of_inner_eq_sq hr hQ₁ hQ₂ hP₁ hP₂ hc
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hn₁ : ⟪Q₁ - O, Q₁ - O⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hQ₁]
  have hn₂ : ⟪Q₂ - O, Q₂ - O⟫ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hQ₂]
  have hc' : ⟪Q₂ - O, Q₁ - O⟫ = c * r ^ 2 := by rw [real_inner_comm, hc]
  obtain ⟨e, he⟩ := exists_coord_of_inner_sq_lt hr (u := Q₁ - O) (v := Q₂ - O)
    (by rw [← dist_eq_norm, hQ₁]) (by rw [← dist_eq_norm, hQ₂])
    (by rw [hc]; nlinarith [mul_pos (show 0 < 1 - c ^ 2 by nlinarith) (pow_pos hr 4)])
  -- OP→ = α(OQ₁→ + OQ₂→)
  obtain ⟨y, hy⟩ := e.surjective (P - O)
  rw [he] at hy
  have hy1 : y.1 + c * y.2 = 1 := by
    have h := hP₁
    rw [← hy, inner_add_right, inner_smul_right, inner_smul_right, hn₁, hc] at h
    exact mul_right_cancel₀ hr2 (by linear_combination h)
  have hy2 : c * y.1 + y.2 = 1 := by
    have h := hP₂
    rw [← hy, inner_add_right, inner_smul_right, inner_smul_right, hn₂, hc'] at h
    exact mul_right_cancel₀ hr2 (by linear_combination h)
  have hyy : y.1 = y.2 := by
    have : (y.1 - y.2) * (1 - c) = 0 := by linear_combination hy1 - hy2
    linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
  have hα : y.2 * (1 + c) = 1 := by rw [hyy] at hy1; linarith
  refine ⟨e, y.2, he, hα, by rw [← hy, hyy], fun x ↦ ?_⟩
  rw [← Set.mem_preimage (f := fun x ↦ e x + O), preimage_add_closure_enclosed e O,
    preimage_tangents_radii e he hr hQ₁ hQ₂ hc hℓ₁ hℓ₂, closure_enclosed_kite hc₁ hc₂ hα]
  rfl

/-- 2本の接線と2本の半径で囲まれた四角形は，2つの直角三角形の和：中心 O，半径 r の円の外の点 P
から引いた2本の接線 ℓ₁，ℓ₂（接点 Qᵢ における接線 OQᵢ→·OX→ = r²）と線分 OQ₁，OQ₂ で囲まれた
四角形（境界を含む）は，対角線 OP で分けた三角形 OQ₁P と三角形 OPQ₂ を合わせたもの。 -/
theorem closure_enclosed_tangents_radii (hr : 0 < r) (hQ₁ : dist Q₁ O = r)
    (hQ₂ : dist Q₂ O = r) (hP₁ : ⟪Q₁ - O, P - O⟫ = r ^ 2) (hP₂ : ⟪Q₂ - O, P - O⟫ = r ^ 2)
    (hne : Q₁ ≠ Q₂) (hℓ₁ : (ℓ₁ : Set _) = {X | ⟪Q₁ - O, X - O⟫ = r ^ 2})
    (hℓ₂ : (ℓ₂ : Set _) = {X | ⟪Q₂ - O, X - O⟫ = r ^ 2}) :
    closure {X | X ∉ (ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ O Q₁ ∪ segment ℝ O Q₂ ∧
        Bornology.IsBounded
          (connectedComponentIn ((ℓ₁ : Set _) ∪ ℓ₂ ∪ segment ℝ O Q₁ ∪ segment ℝ O Q₂)ᶜ X)} =
      convexHull ℝ {O, Q₁, P} ∪ convexHull ℝ {O, P, Q₂} := by
  -- c = OQ₁→·OQ₂→/r²（= cos ∠Q₁OQ₂）とおく
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ⟪Q₁ - O, Q₂ - O⟫ = c * r ^ 2 :=
    ⟨⟪Q₁ - O, Q₂ - O⟫ / r ^ 2, (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).symm⟩
  have hc₂ : c < 1 := lt_one_of_ne hQ₁ hQ₂ hne hc
  have hc₁ : -1 < c := neg_one_lt_of_inner_eq_sq hr hQ₁ hQ₂ hP₁ hP₂ hc
  obtain ⟨e, α, he, hα, hP, hreg⟩ :=
    exists_coord_closure_enclosed_tangents_radii hr hQ₁ hQ₂ hP₁ hP₂ hne hc hℓ₁ hℓ₂
  have hα0 : 0 < α := by nlinarith
  ext X
  obtain ⟨x, hx⟩ := e.surjective (X - O)
  obtain rfl : X = e x + O := by rw [hx, sub_add_cancel]
  rw [hreg, Set.mem_union, mem_convexHull_triangle_iff, mem_convexHull_triangle_iff, he, hP]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total x.2 x.1 with h | h
    · -- t ≤ s なら三角形 OQ₁P
      left
      refine ⟨x.1 - x.2, x.2 * (1 + c), by linarith, by nlinarith, by linarith, ?_⟩
      have : x.2 * (1 + c) * α = x.2 := by
        rw [mul_assoc, mul_comm (1 + _), hα, mul_one]
      rw [smul_add, smul_smul, smul_smul, this]
      module
    · -- s ≤ t なら三角形 OPQ₂
      right
      refine ⟨x.1 * (1 + c), x.2 - x.1, by nlinarith, by linarith, by linarith, ?_⟩
      have : x.1 * (1 + c) * α = x.1 := by
        rw [mul_assoc, mul_comm (1 + _), hα, mul_one]
      rw [smul_add, smul_smul, smul_smul, this]
      module
  · rintro (⟨a, b, ha, hb, hab, h⟩ | ⟨a, b, ha, hb, hab, h⟩)
    · have hx' : x = (a + b * α, b * α) := e.injective (by
        rw [he, he]
        refine add_right_cancel (b := O) ?_
        rw [h]
        simp only [smul_add, smul_smul]
        module)
      have hb' : b * α * (1 + c) = b := by rw [mul_assoc, hα, mul_one]
      subst hx'
      refine ⟨by positivity, by positivity, by linarith, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right hc₂.le ha]
    · have hx' : x = (a * α, a * α + b) := e.injective (by
        rw [he, he]
        refine add_right_cancel (b := O) ?_
        rw [h]
        simp only [smul_add, smul_smul]
        module)
      have ha' : a * α * (1 + c) = a := by rw [mul_assoc, hα, mul_one]
      subst hx'
      refine ⟨by positivity, by positivity, ?_, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_right hc₂.le hb]

end NyushiMath
