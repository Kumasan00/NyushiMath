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

下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。
-/

@[expose] public section

namespace NyushiMath

open Set

/-- 凹凸が一定な区間：空でない開区間 (u, v) で，狭義に下に凸かつ狭義に上に凸な関数はない
（区間内の2点の中点で，2つの不等式が逆向きになる）。 -/
theorem not_strictConvexOn_and_strictConcaveOn {g : ℝ → ℝ} {u v : ℝ} (huv : u < v) :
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
theorem not_strictConcaveOn_right_of_strictConvexOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (h : StrictConvexOn ℝ (Ioo (c - δ) (c + δ)) g) :
    ¬StrictConcaveOn ℝ (Ioo c (c + ε)) g := fun h' ↦
  not_strictConvexOn_and_strictConcaveOn (by linarith [lt_min hδ hε] : c < c + min δ ε)
    ⟨h.subset (Ioo_subset_Ioo (by linarith) (by linarith [min_le_left δ ε])) (convex_Ioo _ _),
      h'.subset (Ioo_subset_Ioo le_rfl (by linarith [min_le_right δ ε])) (convex_Ioo _ _)⟩

/-- c を中心とする開区間 (c - δ, c + δ) で狭義に下に凸なら，c の左側の区間 (c - ε, c) で狭義に
上に凸でない。一般形 `not_strictConvexOn_and_strictConcaveOn` を区間 (c - min δ ε, c) に使った
場合。 -/
theorem not_strictConcaveOn_left_of_strictConvexOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (h : StrictConvexOn ℝ (Ioo (c - δ) (c + δ)) g) :
    ¬StrictConcaveOn ℝ (Ioo (c - ε) c) g := fun h' ↦
  not_strictConvexOn_and_strictConcaveOn (by linarith [lt_min hδ hε] : c - min δ ε < c)
    ⟨h.subset (Ioo_subset_Ioo (by linarith [min_le_left δ ε]) (by linarith)) (convex_Ioo _ _),
      h'.subset (Ioo_subset_Ioo (by linarith [min_le_right δ ε]) le_rfl) (convex_Ioo _ _)⟩

/-- c を中心とする開区間 (c - δ, c + δ) で狭義に上に凸なら，c の右側の区間 (c, c + ε) で狭義に
下に凸でない。一般形 `not_strictConvexOn_and_strictConcaveOn` を区間 (c, c + min δ ε) に使った
場合。 -/
theorem not_strictConvexOn_right_of_strictConcaveOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (h : StrictConcaveOn ℝ (Ioo (c - δ) (c + δ)) g) :
    ¬StrictConvexOn ℝ (Ioo c (c + ε)) g := fun h' ↦
  not_strictConvexOn_and_strictConcaveOn (by linarith [lt_min hδ hε] : c < c + min δ ε)
    ⟨h'.subset (Ioo_subset_Ioo le_rfl (by linarith [min_le_right δ ε])) (convex_Ioo _ _),
      h.subset (Ioo_subset_Ioo (by linarith) (by linarith [min_le_left δ ε])) (convex_Ioo _ _)⟩

/-- c を中心とする開区間 (c - δ, c + δ) で狭義に上に凸なら，c の左側の区間 (c - ε, c) で狭義に
下に凸でない。一般形 `not_strictConvexOn_and_strictConcaveOn` を区間 (c - min δ ε, c) に使った
場合。 -/
theorem not_strictConvexOn_left_of_strictConcaveOn {g : ℝ → ℝ} {c δ ε : ℝ} (hδ : 0 < δ)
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

end NyushiMath
