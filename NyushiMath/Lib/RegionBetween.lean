module

public import Mathlib

/-!
# 2曲線で挟まれた領域（囲まれた部分の特定）

受験数学で公式として使われるが Mathlib に（その形では）ないもの。「曲線 C と直線 ℓ で囲まれた
部分」を，C と ℓ の和集合 S の補集合の連結成分のうち有界なもの（の和集合）として書いたとき，
それが連続な2曲線 y = u(x)，y = v(x) で挟まれた a < x < b の部分（Mathlib の `regionBetween`）に
一致することを示すための定理。

- 2曲線で挟まれた部分は連結かつ有界。
- S と交わらず，境界のうち S 上にない点を含まない2曲線で挟まれた部分は，Sᶜ の連結成分。
- S と交わらずにいくらでも遠くへ行く道（半直線）が出る点を含む Sᶜ の連結成分は有界でない。
- 以上をまとめて，囲まれた部分 = 2曲線で挟まれた部分。
-/

@[expose] public section

namespace NyushiMath

/-- 連続な2曲線 y = u(x)，y = v(x)（a < x < b で u < v）で挟まれた a < x < b の部分は連結。 -/
theorem isPreconnected_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x) :
    IsPreconnected (regionBetween u v (Set.Ioo a b)) := by
  have : regionBetween u v (Set.Ioo a b) =
      (fun q : ℝ × ℝ ↦ (q.1, u q.1 + q.2 * (v q.1 - u q.1))) '' (Set.Ioo a b ×ˢ Set.Ioo 0 1) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, h₁, h₂⟩
      have hd : 0 < v x - u x := by linarith
      refine ⟨(x, (y - u x) / (v x - u x)), ⟨hx, div_pos (by linarith) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]
        linarith
      · simp only [Prod.mk.injEq, true_and]
        rw [div_mul_cancel₀ _ hd.ne']
        ring
    · rintro ⟨⟨x', t⟩, ⟨hx, ht₀, ht₁⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hd := huv x' hx
      refine ⟨hx, ?_, ?_⟩
      · nlinarith
      · nlinarith
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- 連続な2曲線で挟まれた a < x < b の部分は有界。 -/
theorem isBounded_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (a b : ℝ) :
    Bornology.IsBounded (regionBetween u v (Set.Ioo a b)) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hv.continuousOn
  refine ((Metric.isBounded_Icc a b).prod (Metric.isBounded_Icc (-C₁) C₂)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
  have hx' := Set.Ioo_subset_Icc_self hx
  have e₁ := hC₁ x hx'
  have e₂ := hC₂ x hx'
  rw [Real.norm_eq_abs, abs_le] at e₁ e₂
  exact Set.mk_mem_prod hx' ⟨by linarith, by linarith⟩

/-- S 上の点を除いた集合で p を含む連結成分は，p を含む領域 R（連続な2曲線 y = u(x)，y = v(x) で
挟まれた a < x < b の部分）に一致する。ただし R は S と交わらず，R に境界を加えた部分のうち R に
入らない点はすべて S 上にあるとする。 -/
theorem connectedComponentIn_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    {p : ℝ × ℝ} (hp : p ∈ regionBetween u v (Set.Ioo a b)) :
    connectedComponentIn Sᶜ p = regionBetween u v (Set.Ioo a b) := by
  let K : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc a b ∧ q.2 ∈ Set.Icc (u q.1) (v q.1)}
  have hRo : IsOpen (regionBetween u v (Set.Ioo a b)) :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt (hu.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (hv.comp continuous_fst)))
  have hKc : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hu.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hv.comp continuous_fst)))
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hRo hKc.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 fun q hq ↦
        ⟨Set.Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩)
      (fun q hq ↦ by
        by_cases hqK : q ∈ K
        · exact Or.inl (hKS q hqK.1 hqK.2 (connectedComponentIn_subset _ _ hq))
        · exact Or.inr hqK)
      ⟨p, mem_connectedComponentIn (hRS hp), hp⟩
  · exact (isPreconnected_regionBetween hu hv huv).subset_connectedComponentIn hp hRS

/-- p から出る連続な道 φ(t)（t ≥ 0）が S と交わらず，いくらでも遠くへ行くならば，S 上の点を除いた
集合で p を含む連結成分は有界でない。 -/
theorem not_isBounded_connectedComponentIn_of_path {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (φ : ℝ → ℝ × ℝ) (hφ : Continuous φ) (h0 : φ 0 = p) (hS : ∀ t, 0 ≤ t → φ t ∈ Sᶜ)
    (hunb : ∀ C, ∃ t, 0 ≤ t ∧ (C < |(φ t).1| ∨ C < |(φ t).2|)) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  intro hb
  have hsub : φ '' Set.Ici 0 ⊆ connectedComponentIn Sᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ hφ.continuousOn
    · exact ⟨0, Set.mem_Ici.2 le_rfl, h0⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hS t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  obtain ⟨t, ht, hCt⟩ := hunb C
  have h := hC _ ⟨t, ht, rfl⟩
  have h₁ := norm_fst_le (φ t)
  have h₂ := norm_snd_le (φ t)
  rw [Real.norm_eq_abs] at h₁ h₂
  rcases hCt with hCt | hCt <;> linarith

/-- S 上にない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が S と交わらなければ，S 上の点を
除いた集合で p を含む連結成分は有界でない（`not_isBounded_connectedComponentIn_of_path` で
道が半直線の場合）。 -/
theorem not_isBounded_connectedComponentIn_of_ray {S : Set (ℝ × ℝ)} {p v : ℝ × ℝ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → (p.1 + t * v.1, p.2 + t * v.2) ∉ S) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  -- 成分 c ≠ 0 の向きには，座標 a + tc の絶対値がいくらでも大きくなる
  have key (C a c : ℝ) (hc : c ≠ 0) : ∃ t, 0 ≤ t ∧ C < |a + t * c| := by
    have hc' := abs_pos.2 hc
    refine ⟨(|C| + |a| + 1) / |c|, by positivity, ?_⟩
    have h₁ : |(|C| + |a| + 1) / |c| * c| = |C| + |a| + 1 := by
      rw [abs_mul, abs_div, abs_abs, abs_of_pos (by positivity : 0 < |C| + |a| + 1),
        div_mul_cancel₀ _ hc'.ne']
    have h₂ := abs_sub (a + (|C| + |a| + 1) / |c| * c) a
    rw [add_sub_cancel_left, h₁] at h₂
    linarith [le_abs_self C]
  refine not_isBounded_connectedComponentIn_of_path (fun t ↦ (p.1 + t * v.1, p.2 + t * v.2))
    (by fun_prop) (by simp) h (fun C ↦ ?_)
  rcases eq_or_ne v.1 0 with h₁ | h₁
  · obtain ⟨t, ht, hC⟩ := key C p.2 v.2 fun h₂ ↦ hv (Prod.ext h₁ h₂)
    exact ⟨t, ht, Or.inr hC⟩
  · obtain ⟨t, ht, hC⟩ := key C p.1 v.1 h₁
    exact ⟨t, ht, Or.inl hC⟩

/-- 2曲線で挟まれた領域（囲まれた部分の特定）：S 上にない点のうち，S を横切らずに行ける範囲
（Sᶜ の連結成分）が有界であるもの全体は，連続な2曲線 y = u(x)，y = v(x)（a < x < b で u < v）で
挟まれた a < x < b の部分 R に一致する。ただし R は S と交わらず，R に境界を加えた部分のうち R に
入らない点はすべて S 上にあり，R の外の S 上にない点を含む連結成分は有界でないとする。 -/
theorem enclosed_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    (hout : ∀ p, p ∉ S → p ∉ regionBetween u v (Set.Ioo a b) →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      regionBetween u v (Set.Ioo a b) := by
  ext p
  constructor
  · rintro ⟨hpS, hb⟩
    by_contra hR
    exact hout p hpS hR hb
  · intro hp
    refine ⟨hRS hp, ?_⟩
    rw [connectedComponentIn_eq_regionBetween hu hv huv hRS hKS hp]
    exact isBounded_regionBetween hu hv a b

end NyushiMath
