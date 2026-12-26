module

public import Mathlib

/-!
# 凹凸の表から変曲点を読む

受験数学で（凹凸の表から変曲点を読むときに）暗黙に使われるが Mathlib に
（その形では）ないもの。

- 開区間で狭義に下に凸かつ狭義に上に凸な関数はない。
- c を中心とするある開区間で狭義に下に凸（上に凸）なら，c の右側・左側のどんな小区間でも
  狭義に上に凸（下に凸）でない。つまり c の左右で凹凸は入れ替わらない。
- 変曲点の左右で凹凸が入れ替わる：開区間 (u, v) で狭義に下に凸（上に凸）なら，その内部の点 c の
  左右で凹凸は入れ替わらない。つまり (u, v) の内部に変曲点はない。
- 逆に，c の左の区間 (u, c) と右の区間 (c, v) で凹凸が異なれば，c の左右で凹凸が入れ替わる（c は
  変曲点の x 座標）。
- 凹凸の表から変曲点の集合を読む：開集合 D が点 p（2点 p < q）で区切られ，区切られた部分ごとに凹凸が
  交互に入れ替わるなら，曲線 y = g(x) の D の部分の変曲点は (p, g(p))（と (q, g(q))）だけ。

下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。
-/

@[expose] public section

namespace NyushiMath

open Set

/-- 凹凸が一定な区間：空でない開区間 (u, v) で，狭義に下に凸かつ狭義に上に凸な関数はない
（区間内の2点の中点で，2つの不等式が逆向きになる）。 -/
private theorem not_strictConvexOn_and_strictConcaveOn {g : ℝ → ℝ} {u v : ℝ} (huv : u < v) :
    ¬(StrictConvexOn ℝ (Ioo u v) g ∧ StrictConcaveOn ℝ (Ioo u v) g) := by
  rintro ⟨h₁, h₂⟩
  have hx : u + (v - u) / 4 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hy : u + 3 * (v - u) / 4 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hne : u + (v - u) / 4 ≠ u + 3 * (v - u) / 4 := by
    intro h
    linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  exact lt_asymm (h₁.2 hx hy hne hhalf hhalf (by norm_num))
    (h₂.2 hx hy hne hhalf hhalf (by norm_num))

/-- c を中心とする開区間 (c - δ, c + δ) で狭義に下に凸なら，c の右側の区間 (c, c + ε) で狭義に
上に凸でない。一般形 `not_strictConvexOn_and_strictConcaveOn` を区間 (c, c + min δ ε) に使った
場合。 -/
private theorem not_strictConcaveOn_right_of_strictConvexOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (h : StrictConvexOn ℝ (Ioo (c - δ) (c + δ)) g) :
    ¬StrictConcaveOn ℝ (Ioo c (c + ε)) g := fun h' ↦
  not_strictConvexOn_and_strictConcaveOn (by linarith [lt_min hδ hε] : c < c + min δ ε)
    ⟨h.subset (Ioo_subset_Ioo (by linarith) (by linarith [min_le_left δ ε])) (convex_Ioo _ _),
      h'.subset (Ioo_subset_Ioo le_rfl (by linarith [min_le_right δ ε])) (convex_Ioo _ _)⟩

/-- c を中心とする開区間 (c - δ, c + δ) で狭義に下に凸なら，c の左側の区間 (c - ε, c) で狭義に
上に凸でない。一般形 `not_strictConvexOn_and_strictConcaveOn` を区間 (c - min δ ε, c) に使った
場合。 -/
private theorem not_strictConcaveOn_left_of_strictConvexOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (h : StrictConvexOn ℝ (Ioo (c - δ) (c + δ)) g) :
    ¬StrictConcaveOn ℝ (Ioo (c - ε) c) g := fun h' ↦
  not_strictConvexOn_and_strictConcaveOn (by linarith [lt_min hδ hε] : c - min δ ε < c)
    ⟨h.subset (Ioo_subset_Ioo (by linarith [min_le_left δ ε]) (by linarith)) (convex_Ioo _ _),
      h'.subset (Ioo_subset_Ioo (by linarith [min_le_right δ ε]) le_rfl) (convex_Ioo _ _)⟩

/-- c を中心とする開区間 (c - δ, c + δ) で狭義に上に凸なら，c の右側の区間 (c, c + ε) で狭義に
下に凸でない。一般形 `not_strictConvexOn_and_strictConcaveOn` を区間 (c, c + min δ ε) に使った
場合。 -/
private theorem not_strictConvexOn_right_of_strictConcaveOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (h : StrictConcaveOn ℝ (Ioo (c - δ) (c + δ)) g) :
    ¬StrictConvexOn ℝ (Ioo c (c + ε)) g := fun h' ↦
  not_strictConvexOn_and_strictConcaveOn (by linarith [lt_min hδ hε] : c < c + min δ ε)
    ⟨h'.subset (Ioo_subset_Ioo le_rfl (by linarith [min_le_right δ ε])) (convex_Ioo _ _),
      h.subset (Ioo_subset_Ioo (by linarith) (by linarith [min_le_left δ ε])) (convex_Ioo _ _)⟩

/-- c を中心とする開区間 (c - δ, c + δ) で狭義に上に凸なら，c の左側の区間 (c - ε, c) で狭義に
下に凸でない。一般形 `not_strictConvexOn_and_strictConcaveOn` を区間 (c - min δ ε, c) に使った
場合。 -/
private theorem not_strictConvexOn_left_of_strictConcaveOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (h : StrictConcaveOn ℝ (Ioo (c - δ) (c + δ)) g) :
    ¬StrictConvexOn ℝ (Ioo (c - ε) c) g := fun h' ↦
  not_strictConvexOn_and_strictConcaveOn (by linarith [lt_min hδ hε] : c - min δ ε < c)
    ⟨h'.subset (Ioo_subset_Ioo (by linarith [min_le_right δ ε]) le_rfl) (convex_Ioo _ _),
      h.subset (Ioo_subset_Ioo (by linarith [min_le_left δ ε]) (by linarith)) (convex_Ioo _ _)⟩

/-- 変曲点の左右で凹凸が入れ替わる：開区間 (u, v) で狭義に下に凸なら，その内部の点 c の左右で
凹凸は入れ替わらない（どんな ε > 0 についても，c - ε < x < c と c < x < c + ε の一方で狭義に
下に凸，他方で狭義に上に凸にはならない）。つまり (u, v) の内部に変曲点はない。(u, v) を c を
中心とする区間 (c - δ, c + δ)（δ = min (c - u) (v - c)）に縮め，
`not_strictConcaveOn_left_of_strictConvexOn`・`not_strictConcaveOn_right_of_strictConvexOn` に
渡す。 -/
theorem not_concavity_change_of_strictConvexOn {g : ℝ → ℝ} {u v c : ℝ} (hu : u < c) (hv : c < v)
    (h : StrictConvexOn ℝ (Ioo u v) g) :
    ¬∃ ε > 0,
      (StrictConvexOn ℝ (Ioo (c - ε) c) g ∧ StrictConcaveOn ℝ (Ioo c (c + ε)) g) ∨
        (StrictConcaveOn ℝ (Ioo (c - ε) c) g ∧ StrictConvexOn ℝ (Ioo c (c + ε)) g) := by
  rintro ⟨ε, hε, h' | h'⟩
  all_goals
    have hδ : 0 < min (c - u) (v - c) := lt_min (by linarith) (by linarith)
    have hc : StrictConvexOn ℝ (Ioo (c - min (c - u) (v - c)) (c + min (c - u) (v - c))) g :=
      h.subset (Ioo_subset_Ioo (by linarith [min_le_left (c - u) (v - c)])
        (by linarith [min_le_right (c - u) (v - c)])) (convex_Ioo _ _)
  · exact not_strictConcaveOn_right_of_strictConvexOn hδ hε hc h'.2
  · exact not_strictConcaveOn_left_of_strictConvexOn hδ hε hc h'.1

/-- 変曲点の左右で凹凸が入れ替わる：開区間 (u, v) で狭義に上に凸なら，その内部の点 c の左右で
凹凸は入れ替わらない（どんな ε > 0 についても，c - ε < x < c と c < x < c + ε の一方で狭義に
下に凸，他方で狭義に上に凸にはならない）。つまり (u, v) の内部に変曲点はない。(u, v) を c を
中心とする区間 (c - δ, c + δ)（δ = min (c - u) (v - c)）に縮め，
`not_strictConvexOn_left_of_strictConcaveOn`・`not_strictConvexOn_right_of_strictConcaveOn` に
渡す。 -/
theorem not_concavity_change_of_strictConcaveOn {g : ℝ → ℝ} {u v c : ℝ} (hu : u < c) (hv : c < v)
    (h : StrictConcaveOn ℝ (Ioo u v) g) :
    ¬∃ ε > 0,
      (StrictConvexOn ℝ (Ioo (c - ε) c) g ∧ StrictConcaveOn ℝ (Ioo c (c + ε)) g) ∨
        (StrictConcaveOn ℝ (Ioo (c - ε) c) g ∧ StrictConvexOn ℝ (Ioo c (c + ε)) g) := by
  rintro ⟨ε, hε, h' | h'⟩
  all_goals
    have hδ : 0 < min (c - u) (v - c) := lt_min (by linarith) (by linarith)
    have hc : StrictConcaveOn ℝ (Ioo (c - min (c - u) (v - c)) (c + min (c - u) (v - c))) g :=
      h.subset (Ioo_subset_Ioo (by linarith [min_le_left (c - u) (v - c)])
        (by linarith [min_le_right (c - u) (v - c)])) (convex_Ioo _ _)
  · exact not_strictConvexOn_left_of_strictConcaveOn hδ hε hc h'.1
  · exact not_strictConvexOn_right_of_strictConcaveOn hδ hε hc h'.2

/-- 凹凸が入れ替わる点は変曲点：c の左の区間 (u, c) と右の区間 (c, v) で凹凸が異なれば，c の左右で凹凸が
入れ替わる（ある ε > 0 について，c - ε < x < c と c < x < c + ε の一方で狭義に下に凸，他方で狭義に
上に凸）。`not_concavity_change_of_strictConvexOn`・`not_concavity_change_of_strictConcaveOn` と対に
なる形で，ε = min (c - u) (v - c) とする。 -/
theorem exists_concavity_change {g : ℝ → ℝ} {u v c : ℝ} (hu : u < c) (hv : c < v)
    (h : (StrictConvexOn ℝ (Ioo u c) g ∧ StrictConcaveOn ℝ (Ioo c v) g) ∨
      (StrictConcaveOn ℝ (Ioo u c) g ∧ StrictConvexOn ℝ (Ioo c v) g)) :
    ∃ ε > 0, (StrictConvexOn ℝ (Ioo (c - ε) c) g ∧ StrictConcaveOn ℝ (Ioo c (c + ε)) g) ∨
      (StrictConcaveOn ℝ (Ioo (c - ε) c) g ∧ StrictConvexOn ℝ (Ioo c (c + ε)) g) := by
  have h₁ : Ioo (c - min (c - u) (v - c)) c ⊆ Ioo u c :=
    Ioo_subset_Ioo (by linarith [min_le_left (c - u) (v - c)]) le_rfl
  have h₂ : Ioo c (c + min (c - u) (v - c)) ⊆ Ioo c v :=
    Ioo_subset_Ioo le_rfl (by linarith [min_le_right (c - u) (v - c)])
  exact ⟨_, lt_min (sub_pos.2 hu) (sub_pos.2 hv), h.imp
    (fun h ↦ ⟨h.1.subset h₁ (convex_Ioo _ _), h.2.subset h₂ (convex_Ioo _ _)⟩)
    fun h ↦ ⟨h.1.subset h₁ (convex_Ioo _ _), h.2.subset h₂ (convex_Ioo _ _)⟩⟩

/-- 開集合 s で狭義に下に凸，または狭義に上に凸なら，s の点 c の左右で凹凸は入れ替わらない（s に変曲点は
ない）。c を含み s に含まれる開区間に `not_concavity_change_of_strictConvexOn`・
`not_concavity_change_of_strictConcaveOn` を使う。 -/
private theorem not_concavity_change_of_isOpen {g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h : StrictConvexOn ℝ s g ∨ StrictConcaveOn ℝ s g) {c : ℝ} (hc : c ∈ s) :
    ¬∃ ε > 0,
      (StrictConvexOn ℝ (Ioo (c - ε) c) g ∧ StrictConcaveOn ℝ (Ioo c (c + ε)) g) ∨
        (StrictConcaveOn ℝ (Ioo (c - ε) c) g ∧ StrictConvexOn ℝ (Ioo c (c + ε)) g) := by
  obtain ⟨u, v, hv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hs.mem_nhds hc)
  rcases h with h | h
  · exact not_concavity_change_of_strictConvexOn hv.1 hv.2 (h.subset hsub (convex_Ioo _ _))
  · exact not_concavity_change_of_strictConcaveOn hv.1 hv.2 (h.subset hsub (convex_Ioo _ _))

/-- 凹凸の表から変曲点を読む（1点）：開集合 D の x < p の部分と x > p の部分（p ∈ D）で g の凹凸が
異なれば，曲線 y = g(x) の D の部分の変曲点（左右で凹凸が入れ替わる点）は (p, g(p)) だけ。 -/
theorem inflectionPoints_eq_singleton {g : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {p : ℝ}
    (hp : p ∈ D) (h : (StrictConvexOn ℝ (D ∩ Iio p) g ∧ StrictConcaveOn ℝ (D ∩ Ioi p) g) ∨
      (StrictConcaveOn ℝ (D ∩ Iio p) g ∧ StrictConvexOn ℝ (D ∩ Ioi p) g)) :
    {Q : ℝ × ℝ | Q.1 ∈ D ∧ Q.2 = g Q.1 ∧ ∃ ε > 0,
      (StrictConvexOn ℝ (Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Ioo Q.1 (Q.1 + ε)) g) ∨
        (StrictConcaveOn ℝ (Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Ioo Q.1 (Q.1 + ε)) g)} =
      {(p, g p)} := by
  ext ⟨a, b⟩
  simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, rfl, hc⟩
    rcases lt_trichotomy a p with hlt | rfl | hlt
    · exact absurd hc (not_concavity_change_of_isOpen (hD.inter isOpen_Iio)
        (h.imp And.left And.left) ⟨ha, hlt⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd hc (not_concavity_change_of_isOpen (hD.inter isOpen_Ioi)
        (h.symm.imp And.right And.right) ⟨ha, hlt⟩)
  · rintro ⟨rfl, rfl⟩
    obtain ⟨u, v, hv, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hD.mem_nhds hp)
    have h₁ : Ioo u a ⊆ D ∩ Iio a := fun x hx ↦ ⟨hs ⟨hx.1, hx.2.trans hv.2⟩, hx.2⟩
    have h₂ : Ioo a v ⊆ D ∩ Ioi a := fun x hx ↦ ⟨hs ⟨hv.1.trans hx.1, hx.2⟩, hx.1⟩
    exact ⟨hp, rfl, exists_concavity_change hv.1 hv.2 (h.imp
      (fun h ↦ ⟨h.1.subset h₁ (convex_Ioo _ _), h.2.subset h₂ (convex_Ioo _ _)⟩)
      fun h ↦ ⟨h.1.subset h₁ (convex_Ioo _ _), h.2.subset h₂ (convex_Ioo _ _)⟩)⟩

/-- 凹凸の表から変曲点を読む（2点）：開集合 D の x < p，p < x < q，x > q の部分（p, q ∈ D，p < q）で
g の凹凸が交互に入れ替わる（下に凸 → 上に凸 → 下に凸，またはその逆）なら，曲線 y = g(x) の D の部分の
変曲点（左右で凹凸が入れ替わる点）は (p, g(p))，(q, g(q)) の2点だけ。x < q の部分と x > p の部分に
`inflectionPoints_eq_singleton` を使う。 -/
theorem inflectionPoints_eq_pair {g : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {p q : ℝ} (hp : p ∈ D)
    (hq : q ∈ D) (hpq : p < q)
    (h : (StrictConvexOn ℝ (D ∩ Iio p) g ∧ StrictConcaveOn ℝ (D ∩ Ioo p q) g ∧
        StrictConvexOn ℝ (D ∩ Ioi q) g) ∨
      (StrictConcaveOn ℝ (D ∩ Iio p) g ∧ StrictConvexOn ℝ (D ∩ Ioo p q) g ∧
        StrictConcaveOn ℝ (D ∩ Ioi q) g)) :
    {Q : ℝ × ℝ | Q.1 ∈ D ∧ Q.2 = g Q.1 ∧ ∃ ε > 0,
      (StrictConvexOn ℝ (Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Ioo Q.1 (Q.1 + ε)) g) ∨
        (StrictConcaveOn ℝ (Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Ioo Q.1 (Q.1 + ε)) g)} =
      {(p, g p), (q, g q)} := by
  have e₁ : D ∩ Iio q ∩ Iio p = D ∩ Iio p := by grind
  have e₂ : D ∩ Iio q ∩ Ioi p = D ∩ Ioo p q := by grind
  have e₃ : D ∩ Ioi p ∩ Iio q = D ∩ Ioo p q := by grind
  have e₄ : D ∩ Ioi p ∩ Ioi q = D ∩ Ioi q := by grind
  have h₁ := inflectionPoints_eq_singleton (g := g) (hD.inter isOpen_Iio) (p := p) ⟨hp, hpq⟩
    (by rw [e₁, e₂]; exact h.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, h.2.1⟩)
  have h₂ := inflectionPoints_eq_singleton (g := g) (hD.inter isOpen_Ioi) (p := q) ⟨hq, hpq⟩
    (by rw [e₃, e₄]; exact h.symm.imp (fun h ↦ h.2) fun h ↦ h.2)
  rw [insert_eq, ← h₁, ← h₂]
  ext Q
  simp only [mem_union, mem_ofPred_eq, mem_inter_iff, mem_Iio, mem_Ioi]
  constructor
  · rintro ⟨hQ, h'⟩
    rcases lt_or_ge Q.1 q with hlt | hge
    · exact .inl ⟨⟨hQ, hlt⟩, h'⟩
    · exact .inr ⟨⟨hQ, hpq.trans_le hge⟩, h'⟩
  · rintro (⟨⟨hQ, -⟩, h'⟩ | ⟨⟨hQ, -⟩, h'⟩) <;> exact ⟨hQ, h'⟩

end NyushiMath
