module

public import Mathlib
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Vector
import NyushiMath.Lib.Volume
import NyushiMath.Lib.VolumeRatio

/-!
# 慶應義塾大学 2026年度入試 経済学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem05

open EuclideanGeometry MeasureTheory Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四角形 ABCD は 1 辺の長さが 1 の正方形：4 辺の長さがすべて 1 で，4 つの角がすべて直角。 -/
def IsUnitSquare (A B C D : Space) : Prop :=
  dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1 ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- 三角形 PQR は正三角形：3 辺の長さが等しい（長さは 0 でない）。 -/
def IsEquilateral (P Q R : Space) : Prop :=
  P ≠ Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R P

/-- 正四角錐 O-ABCD：底面 ABCD は 1 辺の長さが 1 の正方形で，4 つの側面 OAB，OBC，OCD，ODA は
正三角形。 -/
def IsPyramid (O A B C D : Space) : Prop :=
  IsUnitSquare A B C D ∧
    IsEquilateral O A B ∧ IsEquilateral O B C ∧ IsEquilateral O C D ∧ IsEquilateral O D A

/-- OB を t : (1 - t) に内分する点 E。 -/
noncomputable def E (O B : Space) (t : ℝ) : Space := AffineMap.lineMap O B t

/-- OD を (1 - t) : t に内分する点 F。 -/
noncomputable def F (O D : Space) (t : ℝ) : Space := AffineMap.lineMap O D (1 - t)

/-- ∠EAF = θ とするときの cos θ。 -/
noncomputable def cosθ (O A B D : Space) (t : ℝ) : ℝ := cos (∠ (E O B t) A (F O D t))

/-- (3)(4) の条件：0 < t < 1 の範囲で，cos θ の値は t のとき最大になる。 -/
def IsMaxAt (O A B D : Space) (t : ℝ) : Prop :=
  t ∈ Set.Ioo 0 1 ∧ ∀ s ∈ Set.Ioo (0 : ℝ) 1, cosθ O A B D s ≤ cosθ O A B D t

/-- G は，3 点 A，E，F の定める平面と直線 OC の交点（ただ1つの共有点）。 -/
def IsG (O A B C D : Space) (t : ℝ) (G : Space) : Prop :=
  (affineSpan ℝ {A, E O B t, F O D t} : Set Space) ∩ line[ℝ, O, C] = {G}

/-- 四角錐 O-AEGF の体積 V：5 頂点の凸包の体積。 -/
noncomputable def V (O A B D : Space) (t : ℝ) (G : Space) : ℝ :=
  (volume (convexHull ℝ {O, A, E O B t, G, F O D t})).toReal

/-- 正四角錐 O-ABCD が存在する：A(0, 0, 0)，B(1, 0, 0)，C(1, 1, 0)，D(0, 1, 0)，
O(1/2, 1/2, √2/2)。 -/
theorem exists_isPyramid : ∃ O A B C D, IsPyramid O A B C D := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨!₂[1 / 2, 1 / 2, √2 / 2], !₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
        vsub_eq_sub, vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three,
        NyushiMath.vec_inner_fin_three]
       norm_num)
    | (rw [Ne, NyushiMath.vec_eq_iff_fin_three]
       norm_num)
    | (simp only [NyushiMath.vec_dist_fin_three]
       norm_num [div_pow, h2])

/-- 側面が正三角形で AB = AD = 1 だから，OA = OB = OD = 1。 -/
theorem norm_eq_one {O A B C D : Space} (h : IsPyramid O A B C D) :
    ‖A - O‖ = 1 ∧ ‖B - O‖ = 1 ∧ ‖D - O‖ = 1 := by
  obtain ⟨⟨hAB, -, -, hDA, -⟩, ⟨-, h₁, h₂⟩, -, -, ⟨-, h₃, h₄⟩⟩ := h
  simp only [← dist_eq_norm]
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm, h₁, hAB]
  · rw [← h₂, hAB]
  · rw [dist_comm, h₃, hDA]

/-- 1 辺の長さが 1 の正三角形で，2 辺のなすベクトルの内積は 1/2。 -/
theorem inner_eq_half {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 1) :
    inner ℝ u v = 1 / 2 := by
  have h := norm_sub_sq_real u v
  rw [hu, hv, huv] at h
  linarith

/-- OA→ · OB→ = OA→ · OD→ = 1/2。また，∠DAB = 90° より BD² = 2 だから OB→ · OD→ = 0。 -/
theorem inner_eq {O A B C D : Space} (h : IsPyramid O A B C D) :
    inner ℝ (A - O) (B - O) = 1 / 2 ∧ inner ℝ (A - O) (D - O) = 1 / 2 ∧
      inner ℝ (B - O) (D - O) = 0 := by
  obtain ⟨hA, hB, hD⟩ := norm_eq_one h
  obtain ⟨⟨hAB, -, -, hDA, hang, -⟩, -⟩ := h
  rw [dist_comm, dist_eq_norm] at hAB
  rw [dist_eq_norm] at hDA
  have hBA : ‖(A - O) - (B - O)‖ = 1 := by rw [sub_sub_sub_cancel_right, norm_sub_rev, hAB]
  have hAD : ‖(A - O) - (D - O)‖ = 1 := by rw [sub_sub_sub_cancel_right, norm_sub_rev, hDA]
  refine ⟨inner_eq_half hA hB hBA, inner_eq_half hA hD hAD, ?_⟩
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, real_inner_comm] at hang
  have h₁ := norm_sub_sq_real (B - A) (D - A)
  have h₂ := norm_sub_sq_real (B - O) (D - O)
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  rw [hang, hAB, hDA] at h₁
  rw [hB, hD] at h₂
  linarith

/-- OA→，OB→，OD→ の 1 次結合どうしの内積。 -/
theorem inner_combination {O A B C D : Space} (h : IsPyramid O A B C D) (x y z x' y' z' : ℝ) :
    inner ℝ (x • (A - O) + y • (B - O) + z • (D - O))
        (x' • (A - O) + y' • (B - O) + z' • (D - O)) =
      x * x' + y * y' + z * z' + (x * y' + y * x') / 2 + (x * z' + z * x') / 2 := by
  obtain ⟨hA, hB, hD⟩ := norm_eq_one h
  obtain ⟨hAB, hAD, hBD⟩ := inner_eq h
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hA, hB, hD, hAB, hAD, hBD, real_inner_comm (A - O) (B - O),
    real_inner_comm (A - O) (D - O), real_inner_comm (B - O) (D - O)]
  ring

/-- 四角形 ABCD は正方形なので DC→ = AB→，つまり OC→ = -OA→ + OB→ + OD→。 -/
theorem OC_eq {O A B C D : Space} (h : IsPyramid O A B C D) :
    C - O = (-1 : ℝ) • (A - O) + (1 : ℝ) • (B - O) + (1 : ℝ) • (D - O) := by
  obtain ⟨⟨hAB, hBC, -, hDA, h₁, h₂, -, h₄⟩, -⟩ := h
  rw [dist_comm, dist_eq_norm] at hAB hBC
  rw [dist_eq_norm] at hDA
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub] at h₁ h₂ h₄
  -- AB→ = u，AD→ = v，BC→ = w とおくと，u ⊥ v，u ⊥ w，(u + w - v) ⊥ v。
  have h₅ : inner ℝ (C - B) (D - A) = 1 := by
    rw [show C - D = (B - A) + (C - B) - (D - A) by abel, ← neg_sub D A, inner_neg_right,
      inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, hDA, real_inner_comm, h₁] at h₄
    linarith
  -- よって |BC→ - AD→|² = 1 - 2 + 1 = 0。
  have h₆ : ‖(C - B) - (D - A)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h₅, hBC, hDA]
    norm_num
  have h₇ : (C - B) - (D - A) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₆)
  linear_combination (norm := module) h₇

/-- OA→，OB→，OD→ は 1 次独立（4 点 O，A，B，D は同一平面上にない）。 -/
theorem not_coplanar {O A B C D : Space} (h : IsPyramid O A B C D) :
    ¬ Coplanar ℝ ({O, A, B, D} : Set Space) := by
  rw [NyushiMath.not_coplanar_iff]
  simp only [vsub_eq_sub]
  intro x y z h₀
  have h₁ := inner_combination h x y z 1 0 0
  have h₂ := inner_combination h x y z 0 1 0
  have h₃ := inner_combination h x y z 0 0 1
  rw [h₀, inner_zero_left] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- AE→ = -OA→ + t OB→。 -/
theorem AE_eq (O A B D : Space) (t : ℝ) :
    E O B t - A = (-1 : ℝ) • (A - O) + t • (B - O) + (0 : ℝ) • (D - O) := by
  rw [E, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- AF→ = -OA→ + (1 - t) OD→。 -/
theorem AF_eq (O A B D : Space) (t : ℝ) :
    F O D t - A = (-1 : ℝ) • (A - O) + (0 : ℝ) • (B - O) + (1 - t) • (D - O) := by
  rw [F, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- |AE→|² = t² - t + 1 より |AE→| = √(t² - t + 1)。 -/
theorem norm_AE {O A B C D : Space} (h : IsPyramid O A B C D) (t : ℝ) :
    ‖E O B t - A‖ = √(t ^ 2 - t + 1) := by
  rw [norm_eq_sqrt_real_inner, AE_eq O A B D, inner_combination h]
  ring_nf

/-- 同様に |AF→| = √(t² - t + 1)。 -/
theorem norm_AF {O A B C D : Space} (h : IsPyramid O A B C D) (t : ℝ) :
    ‖F O D t - A‖ = √(t ^ 2 - t + 1) := by
  rw [norm_eq_sqrt_real_inner, AF_eq O A B D, inner_combination h]
  ring_nf

/-- AE→ · AF→ = 1/2。 -/
theorem inner_AE_AF {O A B C D : Space} (h : IsPyramid O A B C D) (t : ℝ) :
    inner ℝ (E O B t - A) (F O D t - A) = 1 / 2 := by
  rw [AE_eq O A B D, AF_eq O A B D, inner_combination h]
  ring

/-- cos θ = 1 / (2(t² - t + 1))。 -/
theorem cosθ_eq {O A B C D : Space} (h : IsPyramid O A B C D) (t : ℝ) :
    cosθ O A B D t = 1 / (2 * (t ^ 2 - t + 1)) := by
  have hpos : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
  rw [cosθ, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
    inner_AE_AF h, norm_AE h, norm_AF h, Real.mul_self_sqrt hpos.le, div_div]

/-- cos θ が最大になるのは t = 1/2 のとき。 -/
theorem isMaxAt_iff {O A B C D : Space} (h : IsPyramid O A B C D) (t : ℝ) :
    IsMaxAt O A B D t ↔ t = 1 / 2 := by
  have key (s : ℝ) : cosθ O A B D s ≤ cosθ O A B D (1 / 2) ∧
      (cosθ O A B D (1 / 2) ≤ cosθ O A B D s → s = 1 / 2) := by
    have hpos : 0 < s ^ 2 - s + 1 := by nlinarith [sq_nonneg (s - 1 / 2)]
    rw [cosθ_eq h, cosθ_eq h, div_le_div_iff₀ (by linarith) (by norm_num),
      div_le_div_iff₀ (by norm_num) (by linarith)]
    refine ⟨by nlinarith [sq_nonneg (s - 1 / 2)], fun hs ↦ ?_⟩
    have : (s - 1 / 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
  constructor
  · exact fun ht ↦ (key t).2 (ht.2 _ (by norm_num))
  · rintro rfl
    exact ⟨by norm_num, fun s _ ↦ (key s).1⟩

/-- t = 1/2 のとき，平面 AEF と直線 OC の共有点 X は OX→ = (1/3) OC→ を満たす点だけ。 -/
theorem mem_plane_inter_line_iff {O A B C D : Space} (h : IsPyramid O A B C D) (X : Space) :
    X ∈ (affineSpan ℝ {A, E O B (1 / 2), F O D (1 / 2)} : Set Space) ∩ line[ℝ, O, C] ↔
      X - O = (1 / 3 : ℝ) • (C - O) := by
  have hC := OC_eq h
  have hE := AE_eq O A B D (1 / 2)
  have hF := AF_eq O A B D (1 / 2)
  rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe,
    NyushiMath.mem_affineSpan_iff_exists_vsub_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [vsub_eq_sub]
  constructor
  · -- OX→ = OA→ + p AE→ + q AF→ = r OC→ の係数を比べると，r = 1/3。
    rintro ⟨⟨p, q, hpq⟩, r, rfl⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hpq ⊢
    have hc := NyushiMath.coeff_eq_of_not_coplanar (not_coplanar h)
      (x := 1 - p - q) (y := p / 2) (z := q / 2) (x' := -r) (y' := r) (z' := r) (by
        simp only [vsub_eq_sub]
        linear_combination (norm := module) -hpq + r • hC - p • hE - q • hF)
    obtain ⟨h₁, h₂, h₃⟩ := hc
    obtain rfl : r = 1 / 3 := by linarith
    module
  · intro hX
    refine ⟨⟨2 / 3, 2 / 3, ?_⟩, 1 / 3, ?_⟩
    · rw [hE, hF]
      linear_combination (norm := module) hX + (1 / 3 : ℝ) • hC
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hX]
      abel

/-- cos θ の値が最大になる t と，そのときの交点 G が存在する。 -/
theorem exists_isMaxAt_isG {O A B C D : Space} (h : IsPyramid O A B C D) :
    ∃ t G, IsMaxAt O A B D t ∧ IsG O A B C D t G := by
  refine ⟨1 / 2, (1 / 3 : ℝ) • (C - O) + O, (isMaxAt_iff h _).2 rfl, ?_⟩
  ext X
  rw [mem_plane_inter_line_iff h, Set.mem_singleton_iff, sub_eq_iff_eq_add]

/-- (1) |AE→| = √(t² - t + 1)，AE→ · AF→ = 1/2。 -/
theorem part1 {O A B C D : Space} (h : IsPyramid O A B C D) {t : ℝ} (_ht : t ∈ Set.Ioo 0 1) :
    ‖E O B t - A‖ = √(t ^ 2 - t + 1) ∧ inner ℝ (E O B t - A) (F O D t - A) = 1 / 2 :=
  ⟨norm_AE h t, inner_AE_AF h t⟩

/-- (2) cos θ の取りうる値の範囲は 1/2 < cos θ ≤ 2/3。 -/
theorem part2 {O A B C D : Space} (h : IsPyramid O A B C D) (c : ℝ) :
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, cosθ O A B D t = c) ↔ c ∈ Set.Ioc (1 / 2) (2 / 3) := by
  constructor
  · -- 0 < t < 1 より 3/4 ≤ t² - t + 1 < 1。
    rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    have h₁ : 3 / 4 ≤ t ^ 2 - t + 1 := by linarith [sq_nonneg (t - 1 / 2)]
    have h₂ : t ^ 2 - t + 1 < 1 := by linarith [mul_pos ht₀ (sub_pos.2 ht₁)]
    rw [cosθ_eq h]
    constructor
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
  · -- 逆に，(t - 1/2)² = 1/(2c) - 3/4 となる t が 0 < t < 1 にある。
    rintro ⟨hc₁, hc₂⟩
    have hc : 0 < c := by linarith
    have h₁ : 0 ≤ 1 / (2 * c) - 3 / 4 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have h₂ : 1 / (2 * c) - 3 / 4 < (1 / 2) ^ 2 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
      linarith
    have hs := Real.sq_sqrt h₁
    have hs₀ := Real.sqrt_nonneg (1 / (2 * c) - 3 / 4)
    have hs₁ := (Real.sqrt_lt' (by norm_num)).2 h₂
    refine ⟨1 / 2 + √(1 / (2 * c) - 3 / 4), ⟨by linarith, by linarith⟩, ?_⟩
    have hc₃ : 2 * (1 / (2 * c)) = 1 / c := by field_simp
    rw [cosθ_eq h, show 2 * ((1 / 2 + √(1 / (2 * c) - 3 / 4)) ^ 2 -
      (1 / 2 + √(1 / (2 * c) - 3 / 4)) + 1) = 1 / c by linear_combination 2 * hs + hc₃,
      one_div_one_div]

/-- cos θ が最大のとき，OG→ = (1/3) OC→。 -/
theorem OG_eq {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) : G - O = (1 / 3 : ℝ) • (C - O) := by
  obtain rfl := (isMaxAt_iff h t).1 ht
  exact (mem_plane_inter_line_iff h G).1 (hG.symm ▸ Set.mem_singleton G)

/-- (3) OG→ = α OA→ + β OB→ + γ OD→ と表すとき，α = -1/3，β = 1/3，γ = 1/3。 -/
theorem part3 {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) (α β γ : ℝ) :
    G - O = α • (A - O) + β • (B - O) + γ • (D - O) ↔ α = -1 / 3 ∧ β = 1 / 3 ∧ γ = 1 / 3 := by
  have hG' : G - O = (-1 / 3 : ℝ) • (A - O) + (1 / 3 : ℝ) • (B - O) + (1 / 3 : ℝ) • (D - O) := by
    rw [OG_eq h ht hG, OC_eq h]
    module
  rw [hG']
  constructor
  · intro he
    obtain ⟨h₁, h₂, h₃⟩ := NyushiMath.coeff_eq_of_not_coplanar (not_coplanar h) he
    exact ⟨h₁.symm, h₂.symm, h₃.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- 底面の中心（BD の中点）を H とすると，O と平面 ABD の距離は OH = √2/2。 -/
theorem infDist_O_plane_ABD {O A B C D : Space} (h : IsPyramid O A B C D) :
    Metric.infDist O (affineSpan ℝ {A, B, D}) = √2 / 2 := by
  set H : Space := (1 / 2 : ℝ) • (B - O) + (1 / 2 : ℝ) • (D - O) + O with hH
  have hOH : O - H = (0 : ℝ) • (A - O) + (-1 / 2 : ℝ) • (B - O) + (-1 / 2 : ℝ) • (D - O) := by
    rw [hH]
    module
  have hmem : H ∈ affineSpan ℝ {A, B, D} := by
    rw [NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
    refine ⟨1 / 2, 1 / 2, ?_⟩
    simp only [vsub_eq_sub, hH]
    module
  have hperp : O - H ∈ (affineSpan ℝ {A, B, D}).directionᗮ := by
    rw [NyushiMath.mem_orthogonal_direction_affineSpan_iff, vsub_eq_sub, vsub_eq_sub, hOH,
      show B - A = (-1 : ℝ) • (A - O) + (1 : ℝ) • (B - O) + (0 : ℝ) • (D - O) by module,
      show D - A = (-1 : ℝ) • (A - O) + (0 : ℝ) • (B - O) + (1 : ℝ) • (D - O) by module,
      inner_combination h, inner_combination h]
    norm_num
  rw [NyushiMath.infDist_affineSubspace_eq_dist hmem hperp, dist_eq_norm, norm_eq_sqrt_real_inner,
    hOH, inner_combination h, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- 四面体 OABD の体積は (1/3) · △ABD · OH = √2/12。 -/
theorem volume_OABD {O A B C D : Space} (h : IsPyramid O A B C D) :
    (volume (convexHull ℝ {O, A, B, D})).toReal = √2 / 12 := by
  rw [show ({O, A, B, D} : Set Space) = {A, B, D, O} by ext; simp; tauto,
    NyushiMath.volume_tetrahedron_base_height, infDist_O_plane_ABD h,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vsub_eq_sub, vsub_eq_sub,
    show B - A = (-1 : ℝ) • (A - O) + (1 : ℝ) • (B - O) + (0 : ℝ) • (D - O) by module,
    show D - A = (-1 : ℝ) • (A - O) + (0 : ℝ) • (B - O) + (1 : ℝ) • (D - O) by module,
    inner_combination h, inner_combination h, inner_combination h]
  norm_num
  ring

/-- 正四角錐の頂点の名前を付けかえて，O-CDAB とみてもよい。 -/
theorem IsPyramid.rotate {O A B C D : Space} (h : IsPyramid O A B C D) : IsPyramid O C D A B := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, i₁, i₂, i₃, i₄⟩ := h
  exact ⟨⟨h₃, h₄, h₁, h₂, h₇, h₈, h₅, h₆⟩, i₃, i₄, i₁, i₂⟩

/-- 頂点 X から出る 3 辺をそれぞれ a 倍，b 倍，c 倍にすると，四面体の体積は abc 倍。 -/
theorem volume_tetrahedron_scale {X P Q R L M N : Space} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hL : L - X = a • (P - X)) (hM : M - X = b • (Q - X))
    (hN : N - X = c • (R - X)) :
    (volume (convexHull ℝ {X, L, M, N})).toReal =
      a * b * c * (volume (convexHull ℝ {X, P, Q, R})).toReal := by
  have h := NyushiMath.addHaar_convexHull_insert_of_forall_sub_eq_smul (volume : Measure Space)
    finrank_euclideanSpace_fin X (A := ![P, Q, R]) (M := ![L, M, N]) (s := ![a, b, c])
    (by simp [Fin.forall_fin_succ, hL, hM, hN])
  have hr (x y z : Space) : Set.range ![x, y, z] = {x, y, z} := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [hr, hr] at h
  have habc : 0 ≤ a * b * c := by positivity
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  simp [Fin.prod_univ_three, abs_of_nonneg habc]

/-- 四面体 OBCD の体積も √2/12。 -/
theorem volume_OBCD {O A B C D : Space} (h : IsPyramid O A B C D) :
    (volume (convexHull ℝ {O, B, C, D})).toReal = √2 / 12 := by
  rw [← volume_OABD h.rotate]
  congr 3
  ext
  simp
  tauto

/-- OE→ = (1/2) OB→，OF→ = (1/2) OD→（t = 1/2 のとき）。 -/
theorem OE_eq_and_OF_eq (O B D : Space) :
    E O B (1 / 2) - O = (1 / 2 : ℝ) • (B - O) ∧ F O D (1 / 2) - O = (1 / 2 : ℝ) • (D - O) := by
  constructor
  · rw [E, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  · rw [F, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

/-- t = 1/2 のとき，四角形 AEGF の対角線 EF，GA は EF の中点で交わる。 -/
theorem diagonals_inter {O A B C D G : Space} (h : IsPyramid O A B C D)
    (hG : G - O = (1 / 3 : ℝ) • (C - O)) :
    (segment ℝ (E O B (1 / 2)) (F O D (1 / 2)) ∩ segment ℝ G A).Nonempty := by
  obtain ⟨hE, hF⟩ := OE_eq_and_OF_eq O B D
  rw [OC_eq h] at hG
  refine ⟨(1 / 2 : ℝ) • E O B (1 / 2) + (1 / 2 : ℝ) • F O D (1 / 2),
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩,
    ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  linear_combination (norm := module)
    (3 / 4 : ℝ) • hG - (1 / 2 : ℝ) • hE - (1 / 2 : ℝ) • hF

/-- 四面体 OEGF と OEFA は平面 OEF 上でしか重ならない。 -/
theorem inter_subset_plane_OEF {O A B C D G : Space} (h : IsPyramid O A B C D)
    (hG : G - O = (1 / 3 : ℝ) • (C - O)) :
    convexHull ℝ {O, E O B (1 / 2), G, F O D (1 / 2)} ∩
        convexHull ℝ {O, E O B (1 / 2), F O D (1 / 2), A} ⊆
      affineSpan ℝ {O, E O B (1 / 2), F O D (1 / 2)} := by
  obtain ⟨hE, hF⟩ := OE_eq_and_OF_eq O B D
  rw [OC_eq h] at hG
  rintro X ⟨hX₁, hX₂⟩
  rw [NyushiMath.mem_convexHull_tetrahedron_iff] at hX₁ hX₂
  obtain ⟨x, y, z, -, hy, -, -, hX₁⟩ := hX₁
  obtain ⟨x', y', z', -, -, hz', -, hX₂⟩ := hX₂
  rw [hE, hF, hG] at hX₁
  rw [hE, hF] at hX₂
  -- OA→ の係数を比べると -y/3 = z'（y ≥ 0，z' ≥ 0）だから z' = 0。
  obtain ⟨h₁, -, -⟩ := NyushiMath.coeff_eq_of_not_coplanar (not_coplanar h)
    (x := -y / 3) (y := x / 2 + y / 3) (z := y / 3 + z / 2)
    (x' := z') (y' := x' / 2) (z' := y' / 2) (by
      simp only [vsub_eq_sub]
      linear_combination (norm := module) hX₂ - hX₁)
  obtain rfl : z' = 0 := by linarith
  rw [SetLike.mem_coe, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  refine ⟨x', y', ?_⟩
  simp only [vsub_eq_sub]
  rw [hX₂, hE, hF]
  module

/-- (4) 四角錐 O-AEGF の体積は V = √2/36。 -/
theorem part4 {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) : V O A B D t G = √2 / 36 := by
  have hG' := OG_eq h ht hG
  obtain rfl := (isMaxAt_iff h t).1 ht
  obtain ⟨hE, hF⟩ := OE_eq_and_OF_eq O B D
  have hc₁ := (Set.toFinite
    ({O, E O B (1 / 2), G, F O D (1 / 2)} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  have hc₂ := (Set.toFinite
    ({O, E O B (1 / 2), F O D (1 / 2), A} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  -- V = [OEGF] + [OEFA] = (1/2)(1/3)(1/2)[OBCD] + (1/2)(1/2)[OBDA]。
  rw [V, show ({O, A, E O B (1 / 2), G, F O D (1 / 2)} : Set Space) =
      {O, E O B (1 / 2), G, F O D (1 / 2), A} by ext; simp; tauto,
    NyushiMath.convexHull_pyramid_eq_union (diagonals_inter h hG'),
    NyushiMath.volume_union_of_inter_subset_affineSpan_triple finrank_euclideanSpace_fin volume
      hc₁ hc₂ (inter_subset_plane_OEF h hG'),
    volume_tetrahedron_scale (by norm_num) (by norm_num) (by norm_num) hE hG' hF,
    volume_tetrahedron_scale (by norm_num) (by norm_num) zero_le_one hE hF
      (one_smul ℝ (A - O)).symm,
    volume_OBCD h, show ({O, B, D, A} : Set Space) = {O, A, B, D} by ext; simp; tauto,
    volume_OABD h]
  ring

/-- OA→ · OC→ = 0（OA ⊥ OC）。 -/
theorem Alt.inner_OA_OC {O A B C D : Space} (h : IsPyramid O A B C D) :
    inner ℝ (A - O) (C - O) = 0 := by
  have hA := inner_combination h 1 0 0 (-1) 1 1
  rw [OC_eq h]
  simpa only [one_smul, zero_smul, add_zero] using hA.trans (by norm_num)

namespace Alt.NormalVector

/-- OA→ + 3 OC→ は平面 AEF に垂直で，平面 AEF 上の点 X は (OA→ + 3 OC→) · OX→ = 1 を満たす。 -/
theorem inner_normal_eq_one {O A B C D X : Space} (h : IsPyramid O A B C D)
    (hX : X ∈ affineSpan ℝ {A, E O B (1 / 2), F O D (1 / 2)}) :
    inner ℝ ((A - O) + (3 : ℝ) • (C - O)) (X - O) = 1 := by
  rw [NyushiMath.mem_affineSpan_iff_exists_vsub_eq] at hX
  obtain ⟨p, q, hX⟩ := hX
  rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, AE_eq O A B D, AF_eq O A B D] at hX
  rw [OC_eq h, show X - O = (1 - p - q) • (A - O) + (p / 2) • (B - O) + (q / 2) • (D - O) by
      linear_combination (norm := module) hX,
    show (A - O) + (3 : ℝ) • ((-1 : ℝ) • (A - O) + (1 : ℝ) • (B - O) + (1 : ℝ) • (D - O)) =
      (-2 : ℝ) • (A - O) + (3 : ℝ) • (B - O) + (3 : ℝ) • (D - O) by module,
    inner_combination h]
  ring

/-- OG→ = r OC→ とおくと，OA→ · OC→ = 0，|OC→| = 1 より 3r = 1。 -/
theorem OG_eq {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) : G - O = (1 / 3 : ℝ) • (C - O) := by
  obtain rfl := (isMaxAt_iff h t).1 ht
  obtain ⟨hG₁, hG₂⟩ : G ∈ (affineSpan ℝ {A, E O B (1 / 2), F O D (1 / 2)} : Set Space) ∩
      line[ℝ, O, C] := hG.symm ▸ Set.mem_singleton G
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hG₂
  have hr' : G - O = r • (C - O) := by
    rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    abel
  have h₁ := inner_normal_eq_one h hG₁
  rw [hr', real_inner_smul_right, inner_add_left, real_inner_smul_left, inner_OA_OC h,
    real_inner_self_eq_norm_sq, (norm_eq_one h.rotate).1] at h₁
  rw [hr', show r = 1 / 3 by linarith]

/-- (3) 別解（法線ベクトル）：OG→ = α OA→ + β OB→ + γ OD→ と表すとき，α = -1/3，β = 1/3，
γ = 1/3。 -/
theorem part3 {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) (α β γ : ℝ) :
    G - O = α • (A - O) + β • (B - O) + γ • (D - O) ↔ α = -1 / 3 ∧ β = 1 / 3 ∧ γ = 1 / 3 := by
  have hG' : G - O = (-1 / 3 : ℝ) • (A - O) + (1 / 3 : ℝ) • (B - O) + (1 / 3 : ℝ) • (D - O) := by
    rw [OG_eq h ht hG, OC_eq h]
    module
  rw [hG']
  constructor
  · intro he
    obtain ⟨h₁, h₂, h₃⟩ := NyushiMath.coeff_eq_of_not_coplanar (not_coplanar h) he
    exact ⟨h₁.symm, h₂.symm, h₃.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end Alt.NormalVector

namespace Alt.Perpendicular

/-- EF の中点を M とすると，M は平面 OAG 上にあって EF ⊥ 平面 OAG だから，E，F と平面 OAG の
距離は EM = FM = (1/2) EF = √2/4。 -/
theorem infDist_plane_OAG {O A B C D G X : Space} (h : IsPyramid O A B C D)
    (hG : G - O = (1 / 3 : ℝ) • (C - O)) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hX : X - O = ((1 + ε) / 4) • (B - O) + ((1 - ε) / 4) • (D - O)) :
    Metric.infDist X (affineSpan ℝ {O, A, G}) = √2 / 4 := by
  rw [OC_eq h] at hG
  set M : Space := (1 / 4 : ℝ) • (B - O) + (1 / 4 : ℝ) • (D - O) + O with hM
  have hXM : X - M = (0 : ℝ) • (A - O) + (ε / 4) • (B - O) + (-ε / 4) • (D - O) := by
    rw [hM]
    linear_combination (norm := module) hX
  have hmem : M ∈ affineSpan ℝ {O, A, G} := by
    rw [NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
    refine ⟨1 / 4, 3 / 4, ?_⟩
    simp only [vsub_eq_sub, hM, hG]
    module
  have hperp : X - M ∈ (affineSpan ℝ {O, A, G}).directionᗮ := by
    have hA := inner_combination h 1 0 0 0 (ε / 4) (-ε / 4)
    have hG₁ := inner_combination h (-1) 1 1 0 (ε / 4) (-ε / 4)
    rw [NyushiMath.mem_orthogonal_direction_affineSpan_iff, vsub_eq_sub, vsub_eq_sub, hXM, hG,
      real_inner_smul_left, hG₁]
    refine ⟨?_, by ring⟩
    simpa only [one_smul, zero_smul, add_zero, zero_add] using hA.trans (by ring)
  rw [NyushiMath.infDist_affineSubspace_eq_dist hmem hperp, dist_eq_norm, norm_eq_sqrt_real_inner,
    hXM, inner_combination h, Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
  linear_combination hε / 8 - (1 / 16) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- OA ⊥ OG，OA = 1，OG = 1/3 より △OAG = 1/6 だから，平面 OAG との距離が √2/4 の点 X について，
四面体 OAGX の体積は (1/3) · (1/6) · (√2/4)。 -/
theorem volume_OAGX {O A B C D G X : Space} (h : IsPyramid O A B C D)
    (hG : G - O = (1 / 3 : ℝ) • (C - O))
    (hX : Metric.infDist X (affineSpan ℝ {O, A, G}) = √2 / 4) :
    (volume (convexHull ℝ {O, A, G, X})).toReal = 1 / 3 * (1 / 6) * (√2 / 4) := by
  have hAG : inner ℝ (A - O) (G - O) = 0 := by
    rw [hG, real_inner_smul_right, inner_OA_OC h, mul_zero]
  have hG₁ : ‖G - O‖ = 1 / 3 := by
    rw [hG, norm_smul, (norm_eq_one h.rotate).1]
    norm_num
  rw [NyushiMath.volume_tetrahedron_base_height, hX, vsub_eq_sub, vsub_eq_sub, hAG, hG₁,
    (norm_eq_one h).1, show (1 : ℝ) ^ 2 * (1 / 3) ^ 2 - 0 ^ 2 = (1 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- 四面体 OAEG と OAGF は平面 OAG 上でしか重ならない。 -/
theorem inter_subset_plane_OAG {O A B C D G : Space} (h : IsPyramid O A B C D)
    (hG : G - O = (1 / 3 : ℝ) • (C - O)) :
    convexHull ℝ {O, A, E O B (1 / 2), G} ∩ convexHull ℝ {O, A, G, F O D (1 / 2)} ⊆
      affineSpan ℝ {O, A, G} := by
  obtain ⟨hE, hF⟩ := OE_eq_and_OF_eq O B D
  have hG' := hG
  rw [OC_eq h] at hG'
  rintro X ⟨hX₁, hX₂⟩
  rw [NyushiMath.mem_convexHull_tetrahedron_iff] at hX₁ hX₂
  obtain ⟨x, y, z, -, hy, -, -, hX₁⟩ := hX₁
  obtain ⟨x', y', z', -, -, hz', -, hX₂⟩ := hX₂
  have hX₁' := hX₁
  rw [hE, hG'] at hX₁
  rw [hF, hG'] at hX₂
  -- OB→，OD→ の係数を比べると y/2 = -z'/2（y ≥ 0，z' ≥ 0）だから y = 0。
  obtain ⟨-, h₂, h₃⟩ := NyushiMath.coeff_eq_of_not_coplanar (not_coplanar h)
    (x := x - z / 3) (y := y / 2 + z / 3) (z := z / 3)
    (x' := x' - y' / 3) (y' := y' / 3) (z' := y' / 3 + z' / 2) (by
      simp only [vsub_eq_sub]
      linear_combination (norm := module) hX₂ - hX₁)
  obtain rfl : y = 0 := by linarith
  rw [SetLike.mem_coe, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  refine ⟨x, z, ?_⟩
  simp only [vsub_eq_sub]
  linear_combination (norm := module) hX₁'

/-- (4) 別解（EF ⊥ 平面 OAG）：四角錐 O-AEGF の体積は V = (1/3) · △OAG · EF = √2/36。 -/
theorem part4 {O A B C D G : Space} {t : ℝ} (h : IsPyramid O A B C D) (ht : IsMaxAt O A B D t)
    (hG : IsG O A B C D t G) : V O A B D t G = √2 / 36 := by
  have hG' := OG_eq h ht hG
  obtain rfl := (isMaxAt_iff h t).1 ht
  obtain ⟨hE, hF⟩ := OE_eq_and_OF_eq O B D
  have hdE := infDist_plane_OAG h hG' (X := E O B (1 / 2)) (ε := 1) (by norm_num) (by
    rw [hE]
    module)
  have hdF := infDist_plane_OAG h hG' (X := F O D (1 / 2)) (ε := -1) (by norm_num) (by
    rw [hF]
    module)
  have hc₁ := (Set.toFinite
    ({O, A, E O B (1 / 2), G} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  have hc₂ := (Set.toFinite
    ({O, A, G, F O D (1 / 2)} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  have hdiag : (segment ℝ A G ∩ segment ℝ (E O B (1 / 2)) (F O D (1 / 2))).Nonempty := by
    rw [Set.inter_comm, segment_symm ℝ A G]
    exact diagonals_inter h hG'
  rw [V, NyushiMath.convexHull_pyramid_eq_union hdiag,
    NyushiMath.volume_union_of_inter_subset_affineSpan_triple finrank_euclideanSpace_fin volume
      hc₁ hc₂ (inter_subset_plane_OAG h hG'),
    show ({O, A, E O B (1 / 2), G} : Set Space) = {O, A, G, E O B (1 / 2)} by ext; simp; tauto,
    volume_OAGX h hG' hdE, volume_OAGX h hG' hdF]
  ring

end Alt.Perpendicular

end NyushiMath.Keio.Y2026.Economics.Problem05
