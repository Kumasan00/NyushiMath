module

public import Mathlib

/-!
# 集合の要素を小さい順に並べる

答案で暗黙に使われるが Mathlib に（その形では）ないもの。

- 要素が3個の集合は，小さい順に p < q < r と並べて {p, q, r} と書ける（「異なる3つの実数解を
  小さい順に α，β，γ とする」）。
- 小さい順に並べた3数は一意：a < b < c と a' < b' < c' が集合として等しければ a = a'，b = b'，c = c'。
- 大小関係の決まった組の個数：n 個の要素から a < b < c となる組 (a, b, c) を選ぶ仕方は ₙC₃ 通り。
  並べ替えで変わらない条件を満たす組のうち，互いに異なる組の個数は，a < b < c となる組の個数の 3! 倍。

Mathlib の `Set.encard_eq_three` は相異なる3元で {x, y, z} と書けることだけを与える。3元の大小の
場合分けと集合の等式の書き換えで示す。要素の個数は `Set.encard`（有限集合 s から選ぶ組は `Set.ncard`）
で書く。一意性に近い Mathlib の定理は `StrictMono.range_inj_of_wellFoundedLT`（`Fin 3 → α` などの狭義単調な写像）で，
3数の組の形はない。組の個数について，Mathlib には部分集合の個数 `Finset.card_powersetCard` と，
部分集合を小さい順に並べる `Finset.orderEmbOfFin` があるが，大小の決まった組の個数の形はない。
-/

@[expose] public section

namespace NyushiMath

/-- 要素が3個の集合を小さい順に並べる：全順序集合の部分集合 S の要素が3個なら，S は小さい順に
p < q < r と並べて {p, q, r} と書ける。 -/
theorem exists_lt_lt_of_encard_eq_three {α : Type*} [LinearOrder α] {S : Set α}
    (h : S.encard = 3) : ∃ p q r, p < q ∧ q < r ∧ S = {p, q, r} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 h
  rcases hxy.lt_or_gt with hxy | hxy <;> rcases hxz.lt_or_gt with hxz | hxz <;>
    rcases hyz.lt_or_gt with hyz | hyz
  -- 8通りのうち，z < x < y < z と y < x < z < y の2通りは起こらない。
  · exact ⟨x, y, z, hxy, hyz, rfl⟩
  · exact ⟨x, z, y, hxz, hyz, congrArg (insert x) (Set.pair_comm y z)⟩
  · exact absurd (hxy.trans hyz) (not_lt.2 hxz.le)
  · refine ⟨z, x, y, hxz, hxy, ?_⟩
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact ⟨y, x, z, hxy, hxz, Set.insert_comm x y {z}⟩
  · exact absurd (hxz.trans hyz) (not_lt.2 hxy.le)
  · refine ⟨y, z, x, hyz, hxz, ?_⟩
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · refine ⟨z, y, x, hyz, hxy, ?_⟩
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- 小さい順に並べた3数の一意性：a < b < c と a' < b' < c' が集合として等しければ（{a, b, c} =
{a', b', c'}），a = a'，b = b'，c = c'。最小のものどうし，最大のものどうしを比べる。 -/
theorem eq_of_lt_lt_of_set_eq {α : Type*} [LinearOrder α] {a b c a' b' c' : α} (hab : a < b)
    (hbc : b < c) (hab' : a' < b') (hbc' : b' < c')
    (h : ({a, b, c} : Set α) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have ha' : a' ∈ ({a, b, c} : Set α) := h ▸ by simp
  have hb' : b' ∈ ({a, b, c} : Set α) := h ▸ by simp
  have hc' : c' ∈ ({a, b, c} : Set α) := h ▸ by simp
  have ha : a ∈ ({a', b', c'} : Set α) := h.symm ▸ by simp
  have hc : c ∈ ({a', b', c'} : Set α) := h.symm ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb' hc' ha hc
  -- 最小のものどうし，最大のものどうしが等しく，残りも等しい。
  have h₁ : a = a' := by
    rcases ha with h | h | h <;> rcases ha' with h' | h' | h' <;> order
  have h₃ : c = c' := by
    rcases hc with h | h | h <;> rcases hc' with h' | h' | h' <;> order
  refine ⟨h₁, ?_, h₃⟩
  rcases hb' with h | h | h <;> order

/-- 大小関係の決まった組の個数：n 個の要素からなる集合 s の要素 a, b, c で a < b < c となる組
(a, b, c) の個数は ₙC₃（s から異なる3個を選ぶ選び方と，それを小さい順に並べた組が1対1に対応する）。 -/
theorem ncard_lt_lt_eq_choose {α : Type*} [LinearOrder α] (s : Finset α) :
    {t : α × α × α | t.1 ∈ s ∧ t.2.1 ∈ s ∧ t.2.2 ∈ s ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}.ncard =
      s.card.choose 3 := by
  rw [← Finset.card_powersetCard, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ ↦ {t.1, t.2.1, t.2.2}) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hab, hbc⟩
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    refine ⟨⟨ha, hb, hc⟩, Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨-, -, -, hab, hbc⟩ ⟨-, -, -, hab', hbc'⟩ h
    have h' : ({a, b, c} : Set α) = {a', b', c'} := by
      simpa using congrArg ((↑) : Finset α → Set α) h
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_lt_lt_of_set_eq hab hbc hab' hbc' h'
    rfl
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
    obtain ⟨p, q, r, hpq, hqr, hu'⟩ := exists_lt_lt_of_encard_eq_three
      (S := (u : Set α)) (by rw [Set.encard_coe_eq_coe_finsetCard, hu.2]; rfl)
    have hu'' : u = {p, q, r} := Finset.coe_injective (by simpa using hu')
    subst hu''
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hu
    exact ⟨(p, q, r), ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hpq, hqr⟩, rfl⟩

/-- 互いに異なる組は大小の決まった組の 3! 倍：並べ替えで変わらない条件 R（R a b c → R b a c，
R a b c → R a c b）について，R を満たし a, b, c が互いに異なる組 (a, b, c) の個数は，R を満たし
a < b < c となる組の個数の 6 倍（大小の順で6通りに分かれ，それぞれ a < b < c の組を並べ替えたもの）。
個数は無限のときも込めて `Set.encard` で書く。 -/
theorem encard_distinct_eq_six_mul {α : Type*} [LinearOrder α] (R : α → α → α → Prop)
    (h₁₂ : ∀ a b c, R a b c → R b a c) (h₂₃ : ∀ a b c, R a b c → R a c b) :
    {t : α × α × α | R t.1 t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}.encard =
      6 * {t : α × α × α | R t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}.encard := by
  set U := {t : α × α × α | R t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2} with hU
  -- R は a, b, c をどう並べ替えても変わらない。
  have e₁ : ∀ a b c, R a c b ↔ R a b c := fun a b c ↦ ⟨h₂₃ a c b, h₂₃ a b c⟩
  have e₂ : ∀ a b c, R b a c ↔ R a b c := fun a b c ↦ ⟨h₁₂ b a c, h₁₂ a b c⟩
  have e₃ : ∀ a b c, R b c a ↔ R a b c := fun a b c ↦ (e₁ b a c).trans (e₂ a b c)
  have e₄ : ∀ a b c, R c a b ↔ R a b c := fun a b c ↦ (e₂ a c b).trans (e₁ a b c)
  have e₅ : ∀ a b c, R c b a ↔ R a b c := fun a b c ↦ (e₂ b c a).trans (e₃ a b c)
  -- 互いに異なる組は，大小の順で6通りに分かれ，それぞれ U の組を並べ替えたもの。
  have heq : {t : α × α × α | R t.1 t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} =
      ((((U ∪ (fun t ↦ (t.1, t.2.2, t.2.1)) ⁻¹' U) ∪ (fun t ↦ (t.2.1, t.1, t.2.2)) ⁻¹' U) ∪
        (fun t ↦ (t.2.2, t.1, t.2.1)) ⁻¹' U) ∪ (fun t ↦ (t.2.1, t.2.2, t.1)) ⁻¹' U) ∪
        (fun t ↦ (t.2.2, t.2.1, t.1)) ⁻¹' U := by
    ext ⟨a, b, c⟩
    simp only [hU, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [e₁ a b c, e₂ a b c, e₃ a b c, e₄ a b c, e₅ a b c]
    constructor
    · rintro ⟨h, h₁, h₂, h₃⟩
      rcases h₁.lt_or_gt with h₁ | h₁ <;> rcases h₂.lt_or_gt with h₂ | h₂ <;>
        rcases h₃.lt_or_gt with h₃ | h₃ <;> first | order | tauto
    · rintro (((((⟨h, h', h''⟩ | ⟨h, h', h''⟩) | ⟨h, h', h''⟩) | ⟨h, h', h''⟩) | ⟨h, h', h''⟩) |
        ⟨h, h', h''⟩) <;> exact ⟨h, by order, by order, by order⟩
  have key (f g : α × α × α → α × α × α) (hgf : ∀ t, g (f t) = t) (hfg : ∀ t, f (g t) = t) :
      (f ⁻¹' U).encard = U.encard :=
    Set.encard_preimage_of_injective_subset_range (Function.LeftInverse.injective hgf)
      fun t _ ↦ ⟨g t, hfg t⟩
  rw [heq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq,
    Set.encard_union_eq, key _ (fun t ↦ (t.1, t.2.2, t.2.1)) (fun _ ↦ rfl) (fun _ ↦ rfl),
    key _ (fun t ↦ (t.2.1, t.1, t.2.2)) (fun _ ↦ rfl) (fun _ ↦ rfl),
    key _ (fun t ↦ (t.2.1, t.2.2, t.1)) (fun _ ↦ rfl) (fun _ ↦ rfl),
    key _ (fun t ↦ (t.2.2, t.1, t.2.1)) (fun _ ↦ rfl) (fun _ ↦ rfl),
    key _ (fun t ↦ (t.2.2, t.2.1, t.1)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  · ring
  all_goals
    refine Set.disjoint_left.2 ?_
    rintro ⟨a, b, c⟩ h₁ h₂
    simp only [hU, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at h₁ h₂
    casesm* _ ∨ _, _ ∧ _ <;> order

end NyushiMath
