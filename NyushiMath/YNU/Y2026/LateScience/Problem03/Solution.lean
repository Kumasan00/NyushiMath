module

public import Mathlib
public import NyushiMath.YNU.Y2026.Common.OctahedronVectors.Solution
import NyushiMath.Lib.ConvexHull

/-!
# 横浜国立大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem03/README.md)

(1) は後期 文系 第2問 (2) と共通。設定と証明は `NyushiMath.YNU.Y2026.Common.OctahedronVectors` にある。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem03

open NyushiMath.YNU.Y2026.Common.OctahedronVectors

/-- 点 P は辺 BC を p : (1 - p) に内分する点（条件 (i)）。 -/
noncomputable def P (B C : Space) (p : ℝ) : Space := AffineMap.lineMap B C p

/-- 点 Q は辺 OA を 1 : 1 に内分する点（条件 (ii)）。 -/
noncomputable def Q (O A : Space) : Space := AffineMap.lineMap O A (1 / 2 : ℝ)

/-- 点 M は線分 PQ の中点。 -/
noncomputable def M (O A B C : Space) (p : ℝ) : Space := midpoint ℝ (P B C p) (Q O A)

/-- H は点 O と点 M を結ぶ直線と，三角形 ABE の周または内部との共有点。 -/
def IsH (O A B C E : Space) (p : ℝ) (H : Space) : Prop :=
  H ∈ line[ℝ, O, M O A B C p] ∧ H ∈ convexHull ℝ {A, B, E}

/-- (3) の対象：p のとりうる値の範囲。0 < p < 1 で，直線 OM が三角形 ABE の周または内部と
共有点をもつ p 全体。 -/
def pRange (O A B C E : Space) : Set ℝ :=
  {p | p ∈ Set.Ioo 0 1 ∧ ∃ H, IsH O A B C E p H}

/-- (4) の対象：p が (3) で求めた範囲を動くとき，点 H が描く図形。 -/
def locus (O A B C E : Space) : Set Space :=
  {X | ∃ p ∈ pRange O A B C E, IsH O A B C E p X}

/-- 条件 (i) より OP→ = (1 - p) b→ + p c→。 -/
theorem vec_OP (O B C : Space) (p : ℝ) : P B C p - O = (1 - p) • (B - O) + p • (C - O) := by
  rw [P, AffineMap.lineMap_apply_module]
  module

/-- 条件 (ii) より OQ→ = (1/2) a→。 -/
theorem vec_OQ (O A : Space) : Q O A - O = (1 / 2 : ℝ) • (A - O) := by
  rw [Q, AffineMap.lineMap_apply_module]
  module

/-- OM→ = (OP→ + OQ→)/2 = (1/4) a→ + ((1 - p)/2) b→ + (p/2) c→。 -/
theorem vec_OM (O A B C : Space) (p : ℝ) :
    M O A B C p - O = (1 / 4 : ℝ) • (A - O) + ((1 - p) / 2) • (B - O) + (p / 2) • (C - O) := by
  have hM : M O A B C p - O = (1 / 2 : ℝ) • ((P B C p - O) + (Q O A - O)) := by
    rw [M, midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [hM, vec_OP, vec_OQ]
  module

/-- 0 < p < 1 のとき O ≠ M で，直線 OM が定まる。 -/
theorem O_ne_M {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (_hp : p ∈ Set.Ioo 0 1) : O ≠ M O A B C p := by
  -- OM→ の a→ の係数は 1/4 ≠ 0
  intro hOM
  have h0 : (1 / 4 : ℝ) • (A - O) + ((1 - p) / 2) • (B - O) + (p / 2) • (C - O) = 0 := by
    rw [← vec_OM, ← hOM, sub_self]
  have := (coeff_eq_zero h h0).1
  norm_num at this

/-- (1) OE→ = α a→ + β b→ + γ c→（a→ = OA→，b→ = OB→，c→ = OC→）と表すとき，
(α, β, γ) = (1, 0, 1)。 -/
theorem part1 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) (α β γ : ℝ) :
    E - O = α • (A - O) + β • (B - O) + γ • (C - O) ↔ (α, β, γ) = (1, 0, 1) :=
  Common.OctahedronVectors.part1 h α β γ

/-- (2) OM→ = (1/4)a→ + ((1 - p)/2)b→ + (p/2)c→。 -/
theorem part2 {O A B C D E : Space} (_h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (_hp : p ∈ Set.Ioo 0 1) :
    M O A B C p - O = (1 / 4 : ℝ) • (A - O) + ((1 - p) / 2) • (B - O) + (p / 2) • (C - O) :=
  vec_OM O A B C p

/-- 点 H が直線 OX 上にある ⇔ OH→ = k OX→ となる実数 k がある（X = M で使う）。 -/
theorem mem_line_OM_iff {O X H : Space} : H ∈ line[ℝ, O, X] ↔ ∃ k : ℝ, H - O = k • (X - O) := by
  conv_lhs => rw [← vsub_vadd H O]
  rw [vadd_left_mem_affineSpan_pair]
  simp only [vsub_eq_sub, eq_comm]

/-- 点 H が三角形 ABE の周または内部にある ⇔ OH→ = λ OA→ + μ OB→ + (1 - λ - μ) OE→
（λ ≥ 0，μ ≥ 0，1 - λ - μ ≥ 0）と表される。 -/
theorem mem_triangle_ABE_iff {O A B E H : Space} :
    H ∈ convexHull ℝ {A, B, E} ↔ ∃ l μ : ℝ, 0 ≤ l ∧ 0 ≤ μ ∧ 0 ≤ 1 - l - μ ∧
      H - O = l • (A - O) + μ • (B - O) + (1 - l - μ) • (E - O) := by
  rw [NyushiMath.mem_convexHull_triangle_iff]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨1 - s - t, s, by linarith, hs, by linarith, by module⟩
  · rintro ⟨l, μ, hl, hμ, hlμ, hH⟩
    exact ⟨μ, 1 - l - μ, hμ, hlμ, by linarith, by linear_combination (norm := module) hH⟩

/-- k OM→ = λ a→ + μ b→ + (1 - λ - μ) OE→ ならば，OE→ = a→ + c→ を代入して a→，b→，c→ の係数を
比べると k/4 = 1 - μ，k(1 - p)/2 = μ，kp/2 = 1 - λ - μ で，k = 4/(3 - 2p)，
λ = (1 - 2p)/(3 - 2p)。 -/
theorem coeff_of_eq {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p k l μ : ℝ}
    (hp : p < 3 / 2)
    (he : k • (M O A B C p - O) = l • (A - O) + μ • (B - O) + (1 - l - μ) • (E - O)) :
    k = 4 / (3 - 2 * p) ∧ l = (1 - 2 * p) / (3 - 2 * p) := by
  rw [vec_OM, vec_OE h] at he
  obtain ⟨h₁, h₂, h₃⟩ := coeff_eq h (u := k / 4) (v := k * (1 - p) / 2) (w := k * p / 2)
    (u' := 1 - μ) (v' := μ) (w' := 1 - l - μ) (by linear_combination (norm := module) he)
  have hx : 3 - 2 * p ≠ 0 := by linarith
  constructor
  · rw [eq_div_iff hx]
    linarith
  · rw [eq_div_iff hx]
    linear_combination (3 - 2 * p) * h₃ - (3 - 2 * p) * h₁ + (1 - 2 * p) * (h₁ + h₂)

/-- 0 < p < 1 のとき，点 H が直線 OM と三角形 ABE の周または内部の共有点である ⇔
p ≤ 1/2 かつ OH→ = (a→ + 2(1 - p)b→ + 2p c→)/(3 - 2p)：k = 4/(3 - 2p)，
λ = (1 - 2p)/(3 - 2p)，μ = 2(1 - p)/(3 - 2p)，1 - λ - μ = 2p/(3 - 2p) で，λ ≥ 0 ⇔ p ≤ 1/2。 -/
theorem isH_iff {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) {H : Space} :
    IsH O A B C E p H ↔ p ≤ 1 / 2 ∧
      H - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O)) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hx : 0 < 3 - 2 * p := by linarith
  rw [IsH, mem_line_OM_iff, mem_triangle_ABE_iff (O := O)]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨l, μ, hl, -, -, hH⟩⟩
    obtain ⟨rfl, rfl⟩ := coeff_of_eq h (by linarith) (hk.symm.trans hH)
    refine ⟨?_, ?_⟩
    · -- λ = (1 - 2p)/(3 - 2p) ≥ 0
      rw [le_div_iff₀ hx] at hl
      linarith
    · rw [hk, vec_OM]
      match_scalars <;> field_simp <;> ring
  · rintro ⟨hp2, hH⟩
    have hl : 1 - (1 - 2 * p) / (3 - 2 * p) - 2 * (1 - p) / (3 - 2 * p) = 2 * p / (3 - 2 * p) := by
      field_simp
      ring
    refine ⟨⟨4 / (3 - 2 * p), ?_⟩, ⟨(1 - 2 * p) / (3 - 2 * p), 2 * (1 - p) / (3 - 2 * p),
      div_nonneg (by linarith) hx.le, div_nonneg (by linarith) hx.le, ?_, ?_⟩⟩
    · rw [hH, vec_OM]
      match_scalars <;> field_simp <;> ring
    · rw [hl]
      exact div_nonneg (by linarith) hx.le
    · rw [hH, hl, vec_OE h]
      match_scalars <;> field_simp <;> ring

/-- (3) OH→ = (a→ + 2(1 - p)b→ + 2p c→)/(3 - 2p) で，p のとりうる値の範囲は 0 < p ≤ 1/2。 -/
theorem part3 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ H, IsH O A B C E p H →
      H - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O))) ∧
      pRange O A B C E = Set.Ioc 0 (1 / 2) := by
  refine ⟨fun p hp H hH ↦ ((isH_iff h hp).1 hH).2, ?_⟩
  ext p
  rw [pRange, Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨hp, H, hH⟩
    exact ⟨hp.1, ((isH_iff h hp).1 hH).1⟩
  · rintro ⟨hp0, hp2⟩
    have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
    exact ⟨hp, _, (isH_iff h hp).2 ⟨hp2, add_sub_cancel_right _ O⟩⟩

/-- 点 X が図形 locus 上にある ⇔ 0 < p ≤ 1/2 をみたす p で OX→ = (a→ + 2(1 - p)b→ + 2p c→)/(3 - 2p)
となるものがある。 -/
theorem mem_locus_iff {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {X : Space} :
    X ∈ locus O A B C E ↔ ∃ p ∈ Set.Ioc (0 : ℝ) (1 / 2),
      X - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O)) := by
  rw [locus, Set.mem_ofPred_eq, (part3 h).2]
  constructor
  · rintro ⟨p, hp, hX⟩
    exact ⟨p, hp, ((isH_iff h ⟨hp.1, by linarith [hp.2]⟩).1 hX).2⟩
  · rintro ⟨p, hp, hX⟩
    exact ⟨p, hp, (isH_iff h ⟨hp.1, by linarith [hp.2]⟩).2 ⟨hp.2, hX⟩⟩

/-- BH→ = OH→ - OB→ = (a→ - b→ + 2p c→)/(3 - 2p)
= ((3 - 6p)/(3 - 2p))·(1/3) BA→ + (4p/(3 - 2p))·(1/2) BE→（BA→ = a→ - b→，BE→ = a→ + c→ - b→）。 -/
theorem vec_BH {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hx : 3 - 2 * p ≠ 0) {H : Space}
    (hH : H - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O))) :
    H - B = ((3 - 6 * p) / (3 - 2 * p)) • ((1 / 3 : ℝ) • (A - B)) +
      (4 * p / (3 - 2 * p)) • ((1 / 2 : ℝ) • (E - B)) := by
  rw [← sub_sub_sub_cancel_right H B O, ← sub_sub_sub_cancel_right A B O,
    ← sub_sub_sub_cancel_right E B O, hH, vec_OE h]
  match_scalars <;> field_simp <;> ring

/-- R を辺 BA を 1 : 2 に内分する点，S を辺 BE の中点とするとき，線分 RS を θ : (1 - θ) に
内分する点 X は BX→ = (1 - θ)·(1/3) BA→ + θ·(1/2) BE→。 -/
theorem lineMap_sub_B (A B E : Space) (θ : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap B A (1 / 3 : ℝ)) (midpoint ℝ B E) θ - B =
      (1 - θ) • ((1 / 3 : ℝ) • (A - B)) + θ • ((1 / 2 : ℝ) • (E - B)) := by
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, midpoint_eq_smul_add,
    invOf_eq_inv]
  module

/-- (3 - 6p)/(3 - 2p) + 4p/(3 - 2p) = 1 なので，H は辺 BA を 1 : 2 に内分する点 R と辺 BE の中点 S
を結ぶ線分を 4p/(3 - 2p) : (3 - 6p)/(3 - 2p) に内分する点。 -/
theorem eq_lineMap {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hx : 3 - 2 * p ≠ 0) {H : Space}
    (hH : H - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O))) :
    H = AffineMap.lineMap (AffineMap.lineMap B A (1 / 3 : ℝ)) (midpoint ℝ B E)
      (4 * p / (3 - 2 * p)) := by
  rw [← sub_left_inj (a := B), lineMap_sub_B, vec_BH h hx hH]
  congr 2
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hx]
  ring

/-- 辺 BA を 1 : 2 に内分する点 R と辺 BE の中点 S は異なる：OR→ = (1/3)a→ + (2/3)b→，
OS→ = (1/2)(a→ + b→ + c→) で c→ の係数が異なる。 -/
theorem R_ne_S {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    AffineMap.lineMap B A (1 / 3 : ℝ) ≠ midpoint ℝ B E := by
  intro hRS
  have e : AffineMap.lineMap B A (1 / 3 : ℝ) - O = midpoint ℝ B E - O := by rw [hRS]
  rw [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv] at e
  have hE := vec_OE h
  obtain ⟨-, -, h₃⟩ := coeff_eq h (u := 1 / 3) (v := 2 / 3) (w := 0) (u' := 1 / 2) (v' := 1 / 2)
    (w' := 1 / 2) (by linear_combination (norm := module) e + (1 / 2 : ℝ) • hE)
  norm_num at h₃

/-- 点 H が描く図形は，R から S への線分上の点で R を除いたもの：θ = 4p/(3 - 2p) は 0 < p ≤ 1/2 で
0 < θ ≤ 1 を動き，逆に 0 < θ ≤ 1 に対して p = 3θ/(2(2 + θ)) とおけば 0 < p ≤ 1/2，
4p/(3 - 2p) = θ。 -/
theorem locus_eq {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    locus O A B C E = AffineMap.lineMap (AffineMap.lineMap B A (1 / 3 : ℝ)) (midpoint ℝ B E) ''
      Set.Ioc (0 : ℝ) 1 := by
  ext X
  rw [mem_locus_iff h]
  constructor
  · rintro ⟨p, ⟨hp0, hp2⟩, hX⟩
    have hx : 0 < 3 - 2 * p := by linarith
    refine ⟨4 * p / (3 - 2 * p), ⟨div_pos (by linarith) hx, ?_⟩, (eq_lineMap h hx.ne' hX).symm⟩
    rw [div_le_one hx]
    linarith
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hθ2 : 0 < 2 + θ := by linarith
    set p := 3 * θ / (2 * (2 + θ)) with hp_def
    have hx : 3 - 2 * p = 6 / (2 + θ) := by
      rw [hp_def]
      field_simp
      ring
    have hx0 : 0 < 3 - 2 * p := by
      rw [hx]
      positivity
    have hθ : 4 * p / (3 - 2 * p) = θ := by
      rw [hx, hp_def]
      field_simp
      ring
    refine ⟨p, ⟨by positivity, ?_⟩, ?_⟩
    · rw [hp_def, div_le_iff₀ (by positivity)]
      linarith
    · set Y := (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O)) + O
      have hY : Y - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) +
          (2 * p) • (C - O)) := add_sub_cancel_right _ _
      rw [← hθ, ← eq_lineMap h hx0.ne' hY]
      exact hY

/-- 点 H が描く図形は，辺 BA を 1 : 2 に内分する点 R と辺 BE の中点 S を結ぶ線分から R を除いたもの
（R ≠ S なので，R から S への線分を θ : (1 - θ) に内分する点が R になるのは θ = 0 のときだけ）。 -/
theorem locus_eq_segment {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    locus O A B C E =
      segment ℝ (AffineMap.lineMap B A (1 / 3 : ℝ)) (midpoint ℝ B E) \
        {AffineMap.lineMap B A (1 / 3 : ℝ)} := by
  rw [locus_eq h, segment_eq_image_lineMap]
  ext X
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨⟨θ, ⟨hθ0.le, hθ1⟩, rfl⟩, ?_⟩
    rw [Set.mem_singleton_iff, AffineMap.lineMap_eq_left_iff, not_or]
    exact ⟨R_ne_S h, hθ0.ne'⟩
  · rintro ⟨⟨θ, ⟨hθ0, hθ1⟩, rfl⟩, hne⟩
    rw [Set.mem_singleton_iff, AffineMap.lineMap_eq_left_iff, not_or] at hne
    exact ⟨θ, ⟨lt_of_le_of_ne hθ0 (Ne.symm hne.2), hθ1⟩, rfl⟩

/-- |BA→| = AB = 1。 -/
theorem norm_BA {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : ‖A - B‖ = 1 := by
  rw [← dist_eq_norm]
  exact h.2.2.2.1

/-- |BE→| = EB = 1。 -/
theorem norm_BE {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : ‖E - B‖ = 1 := by
  rw [← dist_eq_norm]
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- 三角形 ABE は 1 辺 1 の正三角形なので，BA→・BE→ = 1・1・cos(π/3) = 1/2。 -/
theorem inner_BA_BE {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    inner ℝ (A - B) (E - B) = 1 / 2 :=
  inner_eq_half (norm_BA h) (norm_BE h) (by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm]
    exact h.2.2.2.2.2.2.2.2.2.2.2.1)

/-- |BA→| = |BE→| = 1，BA→・BE→ = 1/2 より
|BH→|² = ((1 - 2p)² + 4p² + 2p(1 - 2p))/(3 - 2p)² = (4p² - 2p + 1)/(3 - 2p)²。 -/
theorem dist_BH_sq {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hx : 3 - 2 * p ≠ 0) {H : Space}
    (hH : H - O = (1 / (3 - 2 * p)) • ((A - O) + (2 * (1 - p)) • (B - O) + (2 * p) • (C - O))) :
    dist B H ^ 2 = (4 * p ^ 2 - 2 * p + 1) / (3 - 2 * p) ^ 2 := by
  rw [dist_comm, dist_eq_norm, vec_BH h hx hH, smul_smul, smul_smul, norm_add_sq_real,
    norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, norm_BA h, norm_BE h,
    inner_BA_BE h, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp
  ring

/-- 3 - 2p = x とおくと (4p² - 2p + 1)/(3 - 2p)² = (x² - 5x + 7)/x² = 7(1/x - 5/14)² + 21/196。 -/
theorem BH_sq_eq {p : ℝ} (hx : 3 - 2 * p ≠ 0) :
    (4 * p ^ 2 - 2 * p + 1) / (3 - 2 * p) ^ 2 = 7 * (1 / (3 - 2 * p) - 5 / 14) ^ 2 + 21 / 196 := by
  obtain ⟨x, hx0, rfl⟩ : ∃ x : ℝ, x ≠ 0 ∧ p = (3 - x) / 2 := ⟨3 - 2 * p, hx, by ring⟩
  rw [show 3 - 2 * ((3 - x) / 2) = x by ring]
  field_simp
  ring

/-- (√21/14)² = 21/196。 -/
theorem sqrt21_div_sq : (√21 / 14) ^ 2 = 21 / 196 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- (4) 点 H が描く図形は，辺 BA を 1 : 2 に内分する点と辺 BE の中点を結ぶ線分から，辺 BA 上の
端点を除いたもの。線分 BH の長さの最小値は √21/14。 -/
theorem part4 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    locus O A B C E =
        segment ℝ (AffineMap.lineMap B A (1 / 3 : ℝ)) (midpoint ℝ B E) \
          {AffineMap.lineMap B A (1 / 3 : ℝ)} ∧
      IsLeast ((fun X ↦ dist B X) '' locus O A B C E) (√21 / 14) := by
  refine ⟨locus_eq_segment h, ?_, ?_⟩
  · -- p = 1/10 のとき BH = √21/14
    set H := (1 / (3 - 2 * (1 / 10 : ℝ))) • ((A - O) + (2 * (1 - 1 / 10 : ℝ)) • (B - O) +
      (2 * (1 / 10 : ℝ)) • (C - O)) + O
    have hH : H - O = (1 / (3 - 2 * (1 / 10 : ℝ))) • ((A - O) + (2 * (1 - 1 / 10 : ℝ)) • (B - O) +
        (2 * (1 / 10 : ℝ)) • (C - O)) := add_sub_cancel_right _ _
    refine ⟨H, (mem_locus_iff h).2 ⟨1 / 10, by norm_num, hH⟩, ?_⟩
    have hd : dist B H ^ 2 = (√21 / 14) ^ 2 := by
      rw [dist_BH_sq h (by norm_num) hH, sqrt21_div_sq]
      norm_num
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).1 hd
  · -- BH² = 7(1/(3 - 2p) - 5/14)² + 21/196 ≥ 21/196
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨p, ⟨hp0, hp2⟩, hXO⟩ := (mem_locus_iff h).1 hX
    have hx : 3 - 2 * p ≠ 0 := by linarith
    refine (sq_le_sq₀ (by positivity) dist_nonneg).1 ?_
    rw [sqrt21_div_sq, dist_BH_sq h hx hXO, BH_sq_eq hx]
    nlinarith [sq_nonneg (1 / (3 - 2 * p) - 5 / 14)]

namespace Alt.Perpendicular

/-! ### (4) 別解：垂線の足と三平方の定理

u→ = BA→，v→ = BE→（|u→| = |v→| = 1，u→・v→ = 1/2）とし，R から S への線分を θ : (1 - θ) に
内分する点を X とすると BX→ = (1 - θ)·(1/3)u→ + θ·(1/2)v→ = BR→ + θ RS→
（RS→ = (1/2)v→ - (1/3)u→）。B から直線 RS に下ろした垂線の足 F は θ = 1/7 の点で，
BX² = BF² + FX² ≥ BF² = 21/196。 -/

/-- θ = 1/7 の点 F について BF→ ⊥ RS→：BF→ = (2/7)u→ + (1/14)v→ と RS→ = (1/2)v→ - (1/3)u→ の
内積は 1/14 - 2/21 + 1/28 - 1/84 = 0。 -/
theorem inner_BF_RS {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 1 / 2) :
    inner ℝ ((1 - 1 / 7 : ℝ) • ((1 / 3 : ℝ) • u) + (1 / 7 : ℝ) • ((1 / 2 : ℝ) • v))
      ((1 / 2 : ℝ) • v - (1 / 3 : ℝ) • u) = 0 := by
  have hvu : inner ℝ v u = 1 / 2 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, hv, huv, hvu]
  norm_num

/-- BF² = |(2/7)u→ + (1/14)v→|² = 4/49 + 2·(2/7)·(1/14)·(1/2) + 1/196 = 21/196。 -/
theorem norm_BF_sq {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 1 / 2) :
    ‖(1 - 1 / 7 : ℝ) • ((1 / 3 : ℝ) • u) + (1 / 7 : ℝ) • ((1 / 2 : ℝ) • v)‖ ^ 2 = 21 / 196 := by
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs, hu, hv, huv]
  norm_num

/-- 三平方の定理：BX→ = BF→ + FX→，FX→ = (θ - 1/7) RS→ ⊥ BF→ より BX² = BF² + FX²
= 21/196 + |(θ - 1/7) RS→|²。 -/
theorem norm_sq_eq {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 1 / 2)
    (θ : ℝ) :
    ‖(1 - θ) • ((1 / 3 : ℝ) • u) + θ • ((1 / 2 : ℝ) • v)‖ ^ 2 =
      21 / 196 + ‖(θ - 1 / 7) • ((1 / 2 : ℝ) • v - (1 / 3 : ℝ) • u)‖ ^ 2 := by
  have e : (1 - θ) • ((1 / 3 : ℝ) • u) + θ • ((1 / 2 : ℝ) • v) =
      ((1 - 1 / 7 : ℝ) • ((1 / 3 : ℝ) • u) + (1 / 7 : ℝ) • ((1 / 2 : ℝ) • v)) +
        (θ - 1 / 7) • ((1 / 2 : ℝ) • v - (1 / 3 : ℝ) • u) := by
    module
  rw [e, ← norm_BF_sq hu hv huv, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real]
  rw [real_inner_smul_right, inner_BF_RS hu hv huv, mul_zero]

/-- (4) 別解（垂線の足）：点 H が描く図形は，辺 BA を 1 : 2 に内分する点と辺 BE の中点を結ぶ線分から，
辺 BA 上の端点を除いたもの。線分 BH の長さの最小値は，B から直線 RS に下ろした垂線の足
（θ = 1/7 で線分上）での √21/14。 -/
theorem part4 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    locus O A B C E =
        segment ℝ (AffineMap.lineMap B A (1 / 3 : ℝ)) (midpoint ℝ B E) \
          {AffineMap.lineMap B A (1 / 3 : ℝ)} ∧
      IsLeast ((fun X ↦ dist B X) '' locus O A B C E) (√21 / 14) := by
  have hBX (θ : ℝ) : dist B (AffineMap.lineMap (AffineMap.lineMap B A (1 / 3 : ℝ))
      (midpoint ℝ B E) θ) ^ 2 = 21 / 196 +
        ‖(θ - 1 / 7) • ((1 / 2 : ℝ) • (E - B) - (1 / 3 : ℝ) • (A - B))‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm, lineMap_sub_B, norm_sq_eq (norm_BA h) (norm_BE h) (inner_BA_BE h)]
  refine ⟨locus_eq_segment h, ?_, ?_⟩
  · -- 垂線の足 F（θ = 1/7）は図形上にあり，BF = √21/14
    refine ⟨_, by rw [locus_eq h]; exact ⟨1 / 7, by norm_num, rfl⟩, ?_⟩
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
    rw [hBX, sqrt21_div_sq, sub_self, zero_smul, norm_zero]
    norm_num
  · -- BX² = BF² + FX² ≥ BF²
    rintro _ ⟨X, hX, rfl⟩
    rw [locus_eq h] at hX
    obtain ⟨θ, -, rfl⟩ := hX
    refine (sq_le_sq₀ (by positivity) dist_nonneg).1 ?_
    rw [hBX, sqrt21_div_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Alt.Perpendicular

end NyushiMath.YNU.Y2026.LateScience.Problem03
