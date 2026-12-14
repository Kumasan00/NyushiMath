module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem01

/-- 座標空間。 -/
abbrev Space := ℝ × ℝ × ℝ

/-- 点 A(1/2, 0, 4)。 -/
noncomputable def A : Space := (1 / 2, 0, 4)

/-- 3 点 (0, 0, 2)，(1, 0, 3)，(0, 1, 3) を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space :=
  affineSpan ℝ ({(0, 0, 2), (1, 0, 3), (0, 1, 3)} : Set Space)

/-- Q は 2 点 A，P を通る直線と平面 z = 0 との交点：Q は直線 AP 上にあり，かつ平面 z = 0 上
（z 座標が 0）にある。 -/
def IsQ (P Q : Space) : Prop := Q ∈ line[ℝ, A, P] ∧ Q.2.2 = 0

/-- 平面 α 上の点 p は z = x + y + 2 を満たす（3 点 (0, 0, 2)，(1, 0, 3)，(0, 1, 3) はこの式を
満たし，その点を通る直線上の点もこの式を満たす）。 -/
theorem eq_of_mem_α {p : Space} (hp : p ∈ α) : p.2.2 = p.1 + p.2.1 + 2 := by
  refine affineSpan_induction hp ?_ ?_
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · rintro c ⟨u₁, u₂, u₃⟩ ⟨v₁, v₂, v₃⟩ ⟨w₁, w₂, w₃⟩ hu hv hw
    simp only [vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at hu hv hw ⊢
    linear_combination c * hu - c * hv + hw

/-- z = s + t + 2 を満たす点 (s, t, s + t + 2) は平面 α 上にある：
(0, 0, 2) + s((1, 0, 3) - (0, 0, 2)) + t((0, 1, 3) - (0, 0, 2)) と書ける。 -/
theorem mem_α (s t : ℝ) : ((s, t, s + t + 2) : Space) ∈ α := by
  have h₀ : ((0, 0, 2) : Space) ∈ α := subset_affineSpan ℝ _ (by simp)
  have h₁ : ((1, 0, 3) : Space) ∈ α := subset_affineSpan ℝ _ (by simp)
  have h₂ : ((0, 1, 3) : Space) ∈ α := subset_affineSpan ℝ _ (by simp)
  have hv : s • (((1, 0, 3) : Space) -ᵥ (0, 0, 2)) + t • (((0, 1, 3) : Space) -ᵥ (0, 0, 2)) ∈
      α.direction :=
    add_mem (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h₁ h₀))
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h₂ h₀))
  convert AffineSubspace.vadd_mem_of_mem_direction hv h₀ using 1
  simp only [vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul]
  ext <;> simp
  ring

/-- 直線 AP 上の点は，実数 r を用いて A + r(P - A) = (1/2 + r(s - 1/2), rt, 4 + r(u - 4))
と書ける。 -/
theorem exists_coords_of_mem_line {s t u : ℝ} {Q : Space} (hQ : Q ∈ line[ℝ, A, (s, t, u)]) :
    ∃ r : ℝ, Q.1 = 1 / 2 + r * (s - 1 / 2) ∧ Q.2.1 = r * t ∧ Q.2.2 = 4 + r * (u - 4) := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQ
  refine ⟨r, ?_, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply_module, A] <;> ring

/-- 実数 r に対し，点 (1/2 + r(s - 1/2), rt, 4 + r(u - 4)) は直線 AP 上にある。 -/
theorem mem_line_of_coords (s t u r : ℝ) :
    ((1 / 2 + r * (s - 1 / 2), r * t, 4 + r * (u - 4)) : Space) ∈ line[ℝ, A, (s, t, u)] := by
  convert AffineMap.lineMap_mem_affineSpan_pair r A ((s, t, u) : Space) using 1
  ext <;> simp [AffineMap.lineMap_apply_module, A] <;> ring

/-- P(s, t, u) が α 上の点で s + t ≠ 2 のとき，直線 AP と平面 z = 0 との交点 Q が存在する。 -/
theorem exists_isQ {s t u : ℝ} (hP : (s, t, u) ∈ α) (hst : s + t ≠ 2) :
    ∃ Q, IsQ (s, t, u) Q := by
  have hu : u = s + t + 2 := eq_of_mem_α hP
  have hd : s + t - 2 ≠ 0 := sub_ne_zero.2 hst
  set r := -4 / (s + t - 2) with hr
  refine ⟨_, mem_line_of_coords s t u r, ?_⟩
  change 4 + r * (u - 4) = 0
  rw [hu, hr]
  field_simp
  ring

/-- (1) P(s, t, u) が平面 α 上にあるとき，u = s + t + 2。 -/
theorem part1 {s t u : ℝ} (hP : (s, t, u) ∈ α) : u = s + t + 2 := by
  exact eq_of_mem_α hP

/-- Q = A + r(P - A) の z 座標が 0 であることから，r = -4/(s + t - 2)。 -/
theorem ratio_eq {s t u r : ℝ} (hu : u = s + t + 2) (hst : s + t ≠ 2)
    (hz : 4 + r * (u - 4) = 0) : r = -4 / (s + t - 2) := by
  have hd : s + t - 2 ≠ 0 := sub_ne_zero.2 hst
  rw [eq_div_iff hd]
  rw [hu] at hz
  linear_combination hz

/-- (2) P(s, t, u) が α 上の点で s + t ≠ 2 のとき，Q の x 座標は (-7s + t + 2)/(2(s + t - 2))，
y 座標は -4t/(s + t - 2)。 -/
theorem part2 {s t u : ℝ} (hP : (s, t, u) ∈ α) (hst : s + t ≠ 2) {Q : Space}
    (hQ : IsQ (s, t, u) Q) :
    Q.1 = (-7 * s + t + 2) / (2 * (s + t - 2)) ∧ Q.2.1 = -4 * t / (s + t - 2) := by
  have hu := part1 hP
  have hd : s + t - 2 ≠ 0 := sub_ne_zero.2 hst
  obtain ⟨r, hx, hy, hz⟩ := exists_coords_of_mem_line hQ.1
  have hr := ratio_eq hu hst (hz ▸ hQ.2)
  subst hr
  constructor
  · rw [hx]
    field_simp
    ring
  · rw [hy]
    ring

/-- s² + t² = 1 のとき，Q の座標 x = (-7s + t + 2)/(2(s + t - 2))，y = -4t/(s + t - 2) は
(x - 1/2)²/6 + (y - 2)²/12 = 1 を満たす。 -/
theorem on_ellipse {s t : ℝ} (h : s ^ 2 + t ^ 2 = 1) (hst : s + t ≠ 2) :
    ((-7 * s + t + 2) / (2 * (s + t - 2)) - 1 / 2) ^ 2 / 6 +
      (-4 * t / (s + t - 2) - 2) ^ 2 / 12 = 1 := by
  have hd : s + t - 2 ≠ 0 := sub_ne_zero.2 hst
  field_simp
  linear_combination 576 * h

/-- s² + t² = 1 のとき s + t ≠ 2（(s + t)² ≤ 2(s² + t²) = 2 < 4）。 -/
theorem add_ne_two {s t : ℝ} (h : s ^ 2 + t ^ 2 = 1) : s + t ≠ 2 := by
  intro hst
  nlinarith [sq_nonneg (s - t)]

/-- 楕円 (x - 1/2)²/6 + (y - 2)²/12 = 1 上では 2x + 2y + 7 ≠ 0（直線 AQ は α と平行でない）。 -/
theorem denom_ne_zero {x y : ℝ} (h : (x - 1 / 2) ^ 2 / 6 + (y - 2) ^ 2 / 12 = 1) :
    2 * x + 2 * y + 7 ≠ 0 := by
  intro hD
  have hy : y = -x - 7 / 2 := by linarith
  subst hy
  nlinarith [sq_nonneg (x + 3 / 2)]

/-- 楕円上の点 (x, y) に対し，直線 AQ と α の交点 P は s = (4x + y + 2)/(2x + 2y + 7)，
t = 3y/(2x + 2y + 7) で，s² + t² = 1 を満たす。 -/
theorem sq_add_sq_of_ellipse {x y : ℝ} (h : (x - 1 / 2) ^ 2 / 6 + (y - 2) ^ 2 / 12 = 1) :
    ((4 * x + y + 2) / (2 * x + 2 * y + 7)) ^ 2 + (3 * y / (2 * x + 2 * y + 7)) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (denom_ne_zero h))]
  linear_combination 72 * h

/-- (3) s，t が s² + t² = 1 を満たしながら動くときの Q の軌跡は，平面 z = 0 上の楕円
(x - 1/2)²/6 + (y - 2)²/12 = 1（全体）である。 -/
theorem part3 :
    {X : ℝ × ℝ | ∃ s t u, s ^ 2 + t ^ 2 = 1 ∧ (s, t, u) ∈ α ∧ s + t ≠ 2 ∧
      IsQ (s, t, u) (X.1, X.2, 0)} =
      {X | (X.1 - 1 / 2) ^ 2 / 6 + (X.2 - 2) ^ 2 / 12 = 1} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, t, u, h, hP, hst, hQ⟩
    obtain ⟨hx, hy⟩ := part2 hP hst hQ
    simp only at hx hy
    rw [hx, hy]
    exact on_ellipse h hst
  · intro h
    have hD : 2 * (x + y) + 7 ≠ 0 := by rw [mul_add]; exact denom_ne_zero h
    set s := (4 * x + y + 2) / (2 * x + 2 * y + 7) with hs
    set t := 3 * y / (2 * x + 2 * y + 7) with ht
    have h1 : s ^ 2 + t ^ 2 = 1 := sq_add_sq_of_ellipse h
    refine ⟨s, t, s + t + 2, h1, mem_α s t, add_ne_two h1, ?_, rfl⟩
    convert mem_line_of_coords s t (s + t + 2) ((2 * x + 2 * y + 7) / 3) using 1
    rw [hs, ht]
    ext <;> simp only <;> field_simp <;> ring

namespace Alt.Param

/-- 平面 α 上の点は，実数 a，b を用いて
(0, 0, 2) + a((1, 0, 3) - (0, 0, 2)) + b((0, 1, 3) - (0, 0, 2)) = (a, b, a + b + 2) と表せる。 -/
theorem exists_param {p : Space} (hp : p ∈ α) : ∃ a b : ℝ, p = (a, b, a + b + 2) := by
  have h₀ : ((0, 0, 2) : Space) ∈ ({(0, 0, 2), (1, 0, 3), (0, 1, 3)} : Set Space) := by simp
  have hS : ({(0, 0, 2), (1, 0, 3), (0, 1, 3)} : Set Space) \ {(0, 0, 2)} =
      {(1, 0, 3), (0, 1, 3)} := by
    rw [Set.insert_sdiff_of_mem _ (Set.mem_singleton _), Set.sdiff_singleton_eq_self]
    simp
  rw [α, ← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ h₀),
    direction_affineSpan, vectorSpan_eq_span_vsub_set_right_ne ℝ h₀, hS, Set.image_pair,
    Submodule.mem_span_pair] at hp
  obtain ⟨a, b, hab⟩ := hp
  refine ⟨a, b, ?_⟩
  obtain ⟨x, y, z⟩ := p
  simp only [vsub_eq_sub, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq] at hab
  obtain ⟨h₁, h₂, h₃⟩ := hab
  ext <;> simp <;> linarith

/-- (1) 別解（平面のパラメータ表示）：P(s, t, u) が平面 α 上にあるとき，u = s + t + 2。 -/
theorem part1 {s t u : ℝ} (hP : (s, t, u) ∈ α) : u = s + t + 2 := by
  obtain ⟨a, b, h⟩ := exists_param hP
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

end Alt.Param

end NyushiMath.Kyushu.Y2025.LateScience.Problem01
