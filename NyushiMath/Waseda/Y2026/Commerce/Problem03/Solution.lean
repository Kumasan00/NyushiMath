module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.MeanInequality

/-!
# 早稲田大学 2026年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Commerce/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Commerce.Problem03

open Affine MeasureTheory RealInnerProductSpace

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 底面を含む平面：O を通り，直線 OP に垂直な平面（V は直円錐なので，頂点 P と底面の中心 O を結ぶ直線は
底面に垂直）。 -/
noncomputable def basePlane (O P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' O (ℝ ∙ (P - O))ᗮ

/-- 円 S：底面を含む平面上の，O を中心とする半径 1 の円。 -/
def S (O P : Space) : Set Space := {X | X ∈ basePlane O P ∧ dist X O = 1}

/-- 直円錐 V：頂点 P と，円 S の周および内部の点 Y を結ぶ線分の和集合。 -/
def V (O P : Space) : Set Space :=
  {X | ∃ Y ∈ basePlane O P, dist Y O ≤ 1 ∧ X ∈ segment ℝ P Y}

/-- 設定：P は底面の中心 O と異なり，円 S の周上の 4 点 A，B，C，D は AB = CD = 2，AB ⊥ CD をみたし，
PA = 6。 -/
def Setting (O P A B C D : Space) : Prop :=
  P ≠ O ∧ (A ∈ S O P ∧ B ∈ S O P ∧ C ∈ S O P ∧ D ∈ S O P) ∧
    (dist A B = 2 ∧ dist C D = 2) ∧ ⟪B - A, D - C⟫ = 0 ∧ dist P A = 6

/-- α は，直線 CD を含み，PA と平行な（PA の方向を含む）平面。 -/
def IsAlpha (P A C D : Space) (α : AffineSubspace ℝ Space) : Prop :=
  Module.finrank ℝ α.direction = 2 ∧ line[ℝ, C, D] ≤ α ∧ A - P ∈ α.direction

/-- β は，円 S と平行な平面で，V との共通部分が半径 r の円（周と内部）となるもの β_r（底面を含む平面は
r = 1 の場合として含める）。 -/
def IsBeta (O P : Space) (r : ℝ) (β : AffineSubspace ℝ Space) : Prop :=
  β ∥ basePlane O P ∧ 0 < r ∧
    ∃ Q ∈ β, (β : Set Space) ∩ V O P = {X | X ∈ β ∧ dist X Q ≤ r}

/-- α と β の交線と V の共通部分が線分 XY（X ≠ Y）。 -/
def IsSection (O P : Space) (α β : AffineSubspace ℝ Space) (X Y : Space) : Prop :=
  X ≠ Y ∧ ((α ⊓ β : AffineSubspace ℝ Space) : Set Space) ∩ V O P = segment ℝ X Y

/-- α_t：線分 AB を t : (1 - t) に内分する点を通り，α と平行な平面。 -/
noncomputable def alphaT (A B : Space) (α : AffineSubspace ℝ Space) (t : ℝ) :
    AffineSubspace ℝ Space :=
  AffineSubspace.mk' (AffineMap.lineMap A B t) α.direction

/-- 座標の導入：O を原点とし，OA→，OC→，OP→ の方向に座標軸をとる。O + x OA→ + y OC→ + z OP→ を，座標が
(x, y, z) の点とよぶ（z は底面からの高さと OP の比で，底面が z = 0，P が z = 1）。 -/
noncomputable def pt (O P A C : Space) (x y z : ℝ) : Space :=
  O + x • (A - O) + y • (C - O) + z • (P - O)

/-- 円 S の周上の点 X は，|OX→| = 1，OX ⊥ OP をみたす。 -/
theorem inner_radius {O P X : Space} (hX : X ∈ S O P) :
    ‖X - O‖ = 1 ∧ ⟪X - O, P - O⟫ = 0 := by
  obtain ⟨h₁, h₂⟩ := hX
  rw [basePlane, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_left] at h₁
  exact ⟨by rw [← dist_eq_norm, h₂], h₁⟩

/-- 長さ 2 の弦は直径だから，O は両端の中点：円 S の周上の X，Y が XY = 2 をみたすとき，
OY→ = -OX→。 -/
theorem eq_neg_of_dist_eq_two {O P X Y : Space} (hX : X ∈ S O P) (hY : Y ∈ S O P)
    (h : dist X Y = 2) : Y - O = -(X - O) := by
  have h₁ := parallelogram_law_with_norm ℝ (X - O) (Y - O)
  rw [(inner_radius hX).1, (inner_radius hY).1, sub_sub_sub_cancel_right, ← dist_eq_norm X Y,
    h] at h₁
  have h₂ : ‖(X - O) + (Y - O)‖ = 0 := by nlinarith [norm_nonneg ((X - O) + (Y - O))]
  exact (neg_eq_of_add_eq_zero_right (norm_eq_zero.1 h₂)).symm

/-- 直円錐の高さは OP = √(6² - 1²) = √35。 -/
theorem norm_sq_height {O P A B C D : Space} (h : Setting O P A B C D) : ‖P - O‖ ^ 2 = 35 := by
  obtain ⟨-, ⟨hA, -, -, -⟩, -, -, hPA⟩ := h
  obtain ⟨h₁, h₂⟩ := inner_radius hA
  have h₃ := norm_sub_sq_real (P - O) (A - O)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hPA, real_inner_comm, h₂, h₁] at h₃
  linarith

/-- 直径 AB，CD は垂直だから OA ⊥ OC。 -/
theorem inner_OA_OC {O P A B C D : Space} (h : Setting O P A B C D) : ⟪A - O, C - O⟫ = 0 := by
  obtain ⟨-, ⟨hA, hB, hC, hD⟩, ⟨hAB, hCD⟩, hort, -⟩ := h
  have h₁ := eq_neg_of_dist_eq_two hA hB hAB
  have h₂ := eq_neg_of_dist_eq_two hC hD hCD
  rw [← sub_sub_sub_cancel_right B A O, ← sub_sub_sub_cancel_right D C O, h₁, h₂] at hort
  generalize A - O = a, C - O = c at *
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right] at hort
  linarith

/-- 座標軸は互いに垂直で，ベクトル x OA→ + y OC→ + z OP→ の内積は xx' + yy' + 35zz'。 -/
theorem inner_comb {O P A B C D : Space} (h : Setting O P A B C D) (x y z x' y' z' : ℝ) :
    ⟪x • (A - O) + y • (C - O) + z • (P - O), x' • (A - O) + y' • (C - O) + z' • (P - O)⟫ =
      x * x' + y * y' + 35 * z * z' := by
  have h₁ := norm_sq_height h
  have h₂ := inner_OA_OC h
  obtain ⟨-, ⟨hA, -, hC, -⟩, -⟩ := h
  obtain ⟨h₃, h₄⟩ := inner_radius hA
  obtain ⟨h₅, h₆⟩ := inner_radius hC
  generalize A - O = a, C - O = c, P - O = p at *
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm a c, real_inner_comm a p, real_inner_comm c p, h₁,
    h₂, h₃, h₄, h₅, h₆]
  ring

/-- 2点の差の成分。 -/
theorem pt_sub_pt (O P A C : Space) (x y z x' y' z' : ℝ) : pt O P A C x y z - pt O P A C x' y' z' =
    (x - x') • (A - O) + (y - y') • (C - O) + (z - z') • (P - O) := by
  unfold pt
  module

/-- 2点間の距離の2乗は (x - x')² + (y - y')² + 35(z - z')²。 -/
theorem dist_sq_pt {O P A B C D : Space} (h : Setting O P A B C D) (x y z x' y' z' : ℝ) :
    dist (pt O P A C x y z) (pt O P A C x' y' z') ^ 2 =
      (x - x') ^ 2 + (y - y') ^ 2 + 35 * (z - z') ^ 2 := by
  rw [dist_eq_norm, pt_sub_pt, ← real_inner_self_eq_norm_sq, inner_comb h]
  ring

/-- 空間の点は座標で表せる。 -/
theorem exists_eq_pt {O P A B C D : Space} (h : Setting O P A B C D) (X : Space) :
    ∃ x y z, X = pt O P A C x y z := by
  have h₁ := norm_sq_height h
  have h₂ := inner_OA_OC h
  obtain ⟨hPO, ⟨hA, -, hC, -⟩, -⟩ := h
  obtain ⟨h₃, h₄⟩ := inner_radius hA
  obtain ⟨h₅, h₆⟩ := inner_radius hC
  have hli : LinearIndependent ℝ ![A - O, C - O, P - O] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) ?_ ?_
    · intro i
      fin_cases i
      · exact norm_ne_zero_iff.1 (by simp [h₃])
      · exact norm_ne_zero_iff.1 (by simp [h₅])
      · exact sub_ne_zero.2 hPO
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | assumption
        | rwa [real_inner_comm]
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb := b.sum_repr (X - O)
  simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.sum_univ_three] at hb
  exact ⟨_, _, _, (eq_add_of_sub_eq' hb.symm).trans (by rw [pt, add_assoc O, add_assoc O]; rfl)⟩

/-- 座標は点によって1通りに定まる。 -/
theorem pt_inj {O P A B C D : Space} (h : Setting O P A B C D) {x y z x' y' z' : ℝ} :
    pt O P A C x y z = pt O P A C x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  refine ⟨fun he ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h₁ := dist_sq_pt h x y z x' y' z'
  rw [he, dist_self] at h₁
  refine ⟨?_, ?_, ?_⟩ <;> refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_) <;>
    nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y'), sq_nonneg (z - z')]

/-- 底面に平行なベクトルは z 成分が 0 のもの。 -/
theorem comb_mem_base_iff {O P A B C D : Space} (h : Setting O P A B C D) (x y z : ℝ) :
    x • (A - O) + y • (C - O) + z • (P - O) ∈ (ℝ ∙ (P - O))ᗮ ↔ z = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
    show ⟪x • (A - O) + y • (C - O) + z • (P - O), P - O⟫ = 35 * z by
      simpa using inner_comb h x y z 0 0 1]
  constructor <;> intro <;> linarith

/-- 底面を含む平面は z = 0。 -/
theorem pt_mem_basePlane_iff {O P A B C D : Space} (h : Setting O P A B C D) (x y z : ℝ) :
    pt O P A C x y z ∈ basePlane O P ↔ z = 0 := by
  rw [basePlane, AffineSubspace.mem_mk', vsub_eq_sub, ← comb_mem_base_iff h x y z]
  congr! 1
  unfold pt
  module

/-- 直円錐 V は 0 ≦ z ≦ 1，x² + y² ≦ (1 - z)²（底面と相似な，高さ z での断面は半径 1 - z の円）。 -/
theorem pt_mem_V_iff {O P A B C D : Space} (h : Setting O P A B C D) (x y z : ℝ) :
    pt O P A C x y z ∈ V O P ↔ (0 ≤ z ∧ z ≤ 1) ∧ x ^ 2 + y ^ 2 ≤ (1 - z) ^ 2 := by
  have hO : O = pt O P A C 0 0 0 := by unfold pt; module
  constructor
  · rintro ⟨Y, hY, hYO, a, s, ha, hs, has, hX⟩
    obtain ⟨u, v, w, rfl⟩ := exists_eq_pt h Y
    obtain rfl := (pt_mem_basePlane_iff h u v w).1 hY
    have h₁ : u ^ 2 + v ^ 2 ≤ 1 := by
      have h₂ := dist_sq_pt h u v 0 0 0 0
      rw [← hO] at h₂
      nlinarith [dist_nonneg (x := pt O P A C u v 0) (y := O)]
    have h₂ : pt O P A C (s * u) (s * v) a = pt O P A C x y z := by
      rw [← hX]
      obtain rfl : a = 1 - s := by linarith
      unfold pt
      module
    obtain ⟨rfl, rfl, rfl⟩ := (pt_inj h).1 h₂
    refine ⟨⟨ha, by linarith⟩, ?_⟩
    rw [show 1 - a = s by linarith]
    nlinarith [sq_nonneg s]
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    rcases h₁.eq_or_lt with rfl | h₁
    · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      subst hx hy
      refine ⟨O, AffineSubspace.self_mem_mk' _ _, by simp, ?_⟩
      rw [show pt O P A C 0 0 1 = P by unfold pt; module]
      exact left_mem_segment ℝ _ _
    · have hs : 0 < 1 - z := by linarith
      refine ⟨pt O P A C (x / (1 - z)) (y / (1 - z)) 0, (pt_mem_basePlane_iff h _ _ _).2 rfl, ?_,
        z, 1 - z, h₀, hs.le, by ring, ?_⟩
      · refine (sq_le_sq₀ dist_nonneg zero_le_one).1 ?_
        have h₄ := dist_sq_pt h (x / (1 - z)) (y / (1 - z)) 0 0 0 0
        rw [← hO] at h₄
        rw [h₄]
        have h₃ : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 ≤ 1 := by
          rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
          exact h₂
        linarith
      · have hx : (1 - z) * (x / (1 - z)) = x := mul_div_cancel₀ _ hs.ne'
        have hy : (1 - z) * (y / (1 - z)) = y := mul_div_cancel₀ _ hs.ne'
        conv_rhs => rw [← hx, ← hy]
        unfold pt
        module

/-- α に平行なベクトルは，x + z = 0 をみたすもの（α は CD と PA の方向を含む）。 -/
theorem comb_mem_direction_iff {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) (x y z : ℝ) :
    x • (A - O) + y • (C - O) + z • (P - O) ∈ α.direction ↔ x + z = 0 := by
  obtain ⟨hrank, hCD, hPA⟩ := hα
  have hC : C - O ∈ α.direction := by
    have h₁ := AffineSubspace.vsub_mem_direction (hCD (left_mem_affineSpan_pair ℝ C D))
      (hCD (right_mem_affineSpan_pair ℝ C D))
    have h₂ := eq_neg_of_dist_eq_two h.2.1.2.2.1 h.2.1.2.2.2 h.2.2.1.2
    rw [vsub_eq_sub, ← sub_sub_sub_cancel_right C D O, h₂] at h₁
    convert α.direction.smul_mem (1 / 2 : ℝ) h₁ using 1
    module
  have hdiag (s t : ℝ) : t • (C - O) + s • (A - P) ∈ α.direction :=
    add_mem (Submodule.smul_mem _ _ hC) (Submodule.smul_mem _ _ hPA)
  constructor
  · intro hv
    by_contra hne
    -- x + z ≠ 0 なら OA→ も α に平行で，すべてのベクトルが α に平行になってしまう。
    have hA : A - O ∈ α.direction := by
      have h₁ := α.direction.smul_mem (x + z)⁻¹ (sub_mem hv (hdiag (-z) y))
      rwa [show x • (A - O) + y • (C - O) + z • (P - O) - (y • (C - O) + (-z) • (A - P)) =
        (x + z) • (A - O) by module, inv_smul_smul₀ hne] at h₁
    have htop : α.direction = ⊤ := by
      refine eq_top_iff.2 fun v _ ↦ ?_
      obtain ⟨u, v', w, hu⟩ := exists_eq_pt h (O + v)
      rw [show v = (u + w) • (A - O) + (v' • (C - O) + (-w) • (A - P)) by
        rw [← add_sub_cancel_left O v, hu]
        unfold pt
        module]
      exact add_mem (Submodule.smul_mem _ _ hA) (hdiag _ _)
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hrank
    norm_num at hrank
  · intro hxz
    obtain rfl : z = -x := by linarith
    convert hdiag x y using 1
    module

/-- 線分 AB を t : (1 - t) に内分する点の座標は (1 - 2t, 0, 0)。 -/
theorem lineMap_eq_pt {O P A B C D : Space} (h : Setting O P A B C D) (t : ℝ) :
    AffineMap.lineMap A B t = pt O P A C (1 - 2 * t) 0 0 := by
  have h₁ := eq_neg_of_dist_eq_two h.2.1.1 h.2.1.2.1 h.2.2.1.1
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← sub_sub_sub_cancel_right B A O, h₁]
  unfold pt
  module

/-- 平面 α_t は x + z = 1 - 2t。 -/
theorem pt_mem_alphaT_iff {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) (t x y z : ℝ) :
    pt O P A C x y z ∈ alphaT A B α t ↔ x + z = 1 - 2 * t := by
  rw [alphaT, AffineSubspace.mem_mk', vsub_eq_sub, lineMap_eq_pt h, pt_sub_pt,
    comb_mem_direction_iff h hα]
  constructor <;> intro <;> linarith

/-- 平面 α は CD の中点 O を通り，x + z = 0。 -/
theorem pt_mem_alpha_iff {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) (x y z : ℝ) :
    pt O P A C x y z ∈ α ↔ x + z = 0 := by
  have hO : O ∈ α := by
    have h₁ := hα.2.1 (AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) C D)
    have h₂ := eq_neg_of_dist_eq_two h.2.1.2.2.1 h.2.1.2.2.2 h.2.2.1.2
    rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← sub_sub_sub_cancel_right D C O, h₂,
      show (1 / 2 : ℝ) • (-(C - O) - (C - O)) + C = O by module] at h₁
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hO, vsub_eq_sub,
    ← comb_mem_direction_iff h hα x y z]
  congr! 1
  unfold pt
  module

/-- β_r は平面 z = 1 - r（0 < r ≦ 1）。底面に平行な平面 z = k と V の共通部分は，中心が直線 OP 上にある
半径 1 - k の円（周と内部）だから，r = 1 - k。 -/
theorem pt_mem_beta_iff {O P A B C D : Space} {β : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) {r : ℝ} (hβ : IsBeta O P r β) :
    (0 < r ∧ r ≤ 1) ∧ ∀ x y z, pt O P A C x y z ∈ β ↔ z = 1 - r := by
  obtain ⟨hpar, hr, Q, hQ, hdisk⟩ := hβ
  obtain ⟨a, b, k, rfl⟩ := exists_eq_pt h Q
  have hmem (x y z : ℝ) : pt O P A C x y z ∈ β ↔ z = k := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hQ, vsub_eq_sub, pt_sub_pt,
      hpar.direction_eq, basePlane, AffineSubspace.direction_mk', comb_mem_base_iff h, sub_eq_zero]
  -- 平面 z = k 上で，中心が原点で半径 1 - k の円と，中心 (a, b) で半径 r の円が一致する。
  have hiff (x y : ℝ) : ((0 ≤ k ∧ k ≤ 1) ∧ x ^ 2 + y ^ 2 ≤ (1 - k) ^ 2) ↔
      (x - a) ^ 2 + (y - b) ^ 2 ≤ r ^ 2 := by
    have h₁ : pt O P A C x y k ∈ β ∧ pt O P A C x y k ∈ V O P ↔
        pt O P A C x y k ∈ β ∧ dist (pt O P A C x y k) (pt O P A C a b k) ≤ r :=
      Set.ext_iff.1 hdisk _
    rw [hmem, pt_mem_V_iff h,
      ← sq_le_sq₀ dist_nonneg hr.le, dist_sq_pt h] at h₁
    simpa using h₁
  obtain ⟨⟨hk₀, hk₁⟩, -⟩ := (hiff a b).2 (by nlinarith)
  -- 直径の両端が他方の円に入ることから，半径が等しい。
  have h₁ := ((hiff (a + r) b).2 (by nlinarith)).2
  have h₂ := ((hiff (a - r) b).2 (by nlinarith)).2
  have h₃ := (hiff (1 - k) 0).1 ⟨⟨hk₀, hk₁⟩, by nlinarith⟩
  have h₄ := (hiff (-(1 - k)) 0).1 ⟨⟨hk₀, hk₁⟩, by nlinarith⟩
  have hrk : r = 1 - k := by
    refine (pow_left_inj₀ hr.le (by linarith) two_ne_zero).1 ?_
    nlinarith [sq_nonneg a, sq_nonneg b]
  exact ⟨⟨hr, by linarith⟩, fun x y z ↦ by rw [hmem, hrk, sub_sub_cancel]⟩

/-- α と β_r の交線と V の共通部分：β_r での断面で，半径 r の円を直線 x = -(1 - r) で切った弦
y² ≦ r² - (1 - r)² = 2r - 1。 -/
theorem pt_mem_section_iff {O P A B C D : Space} {α β : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {r : ℝ} (hr : 0 < r ∧ r ≤ 1)
    (hβ : ∀ x y z, pt O P A C x y z ∈ β ↔ z = 1 - r) (x y z : ℝ) :
    pt O P A C x y z ∈ ((α ⊓ β : AffineSubspace ℝ Space) : Set Space) ∩ V O P ↔
      x = -(1 - r) ∧ z = 1 - r ∧ y ^ 2 ≤ 2 * r - 1 := by
  rw [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_inf_iff, pt_mem_alpha_iff h hα, hβ,
    pt_mem_V_iff h]
  constructor
  · rintro ⟨⟨h₁, rfl⟩, -, h₂⟩
    obtain rfl : x = -(1 - r) := by linarith
    exact ⟨rfl, rfl, by linarith⟩
  · rintro ⟨rfl, rfl, h₁⟩
    exact ⟨⟨by ring, rfl⟩, ⟨by linarith, by linarith⟩, by linarith⟩

/-- y 軸に平行な線分上の点。 -/
theorem pt_mem_segment_iff {O P A B C D : Space} (h : Setting O P A B C D) {a b y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) (x y z : ℝ) :
    pt O P A C x y z ∈ segment ℝ (pt O P A C a y₁ b) (pt O P A C a y₂ b) ↔
      x = a ∧ z = b ∧ y₁ ≤ y ∧ y ≤ y₂ := by
  have hcomb {u v : ℝ} (huv : u + v = 1) : u • pt O P A C a y₁ b + v • pt O P A C a y₂ b =
      pt O P A C a (u * y₁ + v * y₂) b := by
    obtain rfl : u = 1 - v := by linarith
    unfold pt
    module
  have hseg : (u : ℝ) → u ∈ segment ℝ y₁ y₂ ↔ y₁ ≤ u ∧ u ≤ y₂ := fun u ↦ by
    rw [segment_eq_Icc hy, Set.mem_Icc]
  rw [← hseg]
  constructor
  · rintro ⟨u, v, hu, hv, huv, he⟩
    rw [hcomb huv, pt_inj h] at he
    exact ⟨he.1.symm, he.2.2.symm, u, v, hu, hv, huv, he.2.1⟩
  · rintro ⟨rfl, rfl, u, v, hu, hv, huv, rfl⟩
    exact ⟨u, v, hu, hv, huv, hcomb huv⟩

/-- 設定をみたす配置には，平面 α がとれる：O を通り，35 OA→ + OP→ に垂直な平面。 -/
theorem exists_isAlpha {O P A B C D : Space} (h : Setting O P A B C D) :
    ∃ α, IsAlpha P A C D α := by
  have hinner (x y z : ℝ) : ⟪x • (A - O) + y • (C - O) + z • (P - O),
      (35 : ℝ) • (A - O) + (0 : ℝ) • (C - O) + (1 : ℝ) • (P - O)⟫ = 35 * (x + z) := by
    rw [inner_comb h]
    ring
  set n := (35 : ℝ) • (A - O) + (0 : ℝ) • (C - O) + (1 : ℝ) • (P - O) with hn
  have hn₀ : n ≠ 0 := by
    intro h₀
    have h₁ := hinner 1 0 0
    rw [h₀, inner_zero_right] at h₁
    norm_num at h₁
  have hmem (x y z : ℝ) (hxz : x + z = 0) :
      x • (A - O) + y • (C - O) + z • (P - O) ∈ (ℝ ∙ n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hinner, hxz, mul_zero]
  refine ⟨AffineSubspace.mk' O (ℝ ∙ n)ᗮ, ?_, ?_, ?_⟩
  · have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
    rw [AffineSubspace.direction_mk']
    exact Submodule.finrank_orthogonal_span_singleton hn₀
  · have h₂ := eq_neg_of_dist_eq_two h.2.1.2.2.1 h.2.1.2.2.2 h.2.2.1.2
    rw [affineSpan_le]
    rintro X (rfl | rfl) <;> rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    · simpa using hmem 0 1 0 (by norm_num)
    · rw [h₂]
      simpa using hmem 0 (-1) 0 (by norm_num)
  · rw [AffineSubspace.direction_mk']
    convert hmem 1 0 (-1) (by norm_num) using 1
    module

/-- 設定をみたす配置と平面 α が存在する。 -/
theorem exists_setting :
    ∃ (O P A B C D : Space) (α : AffineSubspace ℝ Space), Setting O P A B C D ∧
      IsAlpha P A C D α := by
  let O : Space := !₂[0, 0, 0]
  let P : Space := !₂[0, 0, √35]
  let A : Space := !₂[1, 0, 0]
  let B : Space := !₂[-1, 0, 0]
  let C : Space := !₂[0, 1, 0]
  let D : Space := !₂[0, -1, 0]
  have h35 : √35 ^ 2 = 35 := Real.sq_sqrt (by norm_num)
  have hS (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) : !₂[x, y, 0] ∈ S O P := by
    refine ⟨?_, ?_⟩
    · rw [basePlane, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp [NyushiMath.inner_eq_fin_three, O, P]
    · rw [NyushiMath.vec_dist_fin_three]
      simp [hxy]
  have h : Setting O P A B C D := by
    refine ⟨fun h₀ ↦ ?_, ⟨hS _ _ (by norm_num), hS _ _ (by norm_num), hS _ _ (by norm_num),
      hS _ _ (by norm_num)⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · have h₁ : √35 = 0 := (NyushiMath.vec_eq_iff_fin_three.1 h₀).2.2
      rw [h₁] at h35
      norm_num at h35
    · rw [NyushiMath.vec_dist_fin_three, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
      norm_num
    · rw [NyushiMath.vec_dist_fin_three, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
      norm_num
    · simp [NyushiMath.inner_eq_fin_three, A, B, C, D]
    · rw [NyushiMath.vec_dist_fin_three, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
      linarith
  obtain ⟨α, hα⟩ := exists_isAlpha h
  exact ⟨O, P, A, B, C, D, α, h, hα⟩

/-- 1/2 < r ≦ 1 のとき，β_r が存在し，α と β_r の交線と V の共通部分は線分となる。 -/
theorem exists_isSection {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {r : ℝ} (hr : r ∈ Set.Ioc (1 / 2) 1) :
    ∃ β X Y, IsBeta O P r β ∧ IsSection O P α β X Y := by
  obtain ⟨hr₀, hr₁⟩ := hr
  have hr' : 0 < r ∧ r ≤ 1 := ⟨by linarith, hr₁⟩
  -- β_r は，O_r(0, 0, 1 - r) を通り底面に平行な平面。
  have hβ (x y z : ℝ) : pt O P A C x y z ∈
      AffineSubspace.mk' (pt O P A C 0 0 (1 - r)) (ℝ ∙ (P - O))ᗮ ↔ z = 1 - r := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, pt_sub_pt, comb_mem_base_iff h, sub_eq_zero]
  have hs : 0 < √(2 * r - 1) := Real.sqrt_pos.2 (by linarith)
  refine ⟨AffineSubspace.mk' (pt O P A C 0 0 (1 - r)) (ℝ ∙ (P - O))ᗮ,
    pt O P A C (-(1 - r)) (-√(2 * r - 1)) (1 - r), pt O P A C (-(1 - r)) (√(2 * r - 1)) (1 - r),
    ⟨?_, hr'.1, pt O P A C 0 0 (1 - r), AffineSubspace.self_mem_mk' _ _, ?_⟩, ?_, ?_⟩
  · refine AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.2 ⟨?_, ?_⟩
    · rw [basePlane, AffineSubspace.direction_mk', AffineSubspace.direction_mk']
    · exact iff_of_false
        ((AffineSubspace.nonempty_iff_ne_bot _).1 ⟨_, AffineSubspace.self_mem_mk' _ _⟩)
        ((AffineSubspace.nonempty_iff_ne_bot _).1 ⟨O, AffineSubspace.self_mem_mk' _ _⟩)
  · ext X
    obtain ⟨x, y, z, rfl⟩ := exists_eq_pt h X
    change pt O P A C x y z ∈ AffineSubspace.mk' _ _ ∧ pt O P A C x y z ∈ V O P ↔
      pt O P A C x y z ∈ AffineSubspace.mk' _ _ ∧ dist (pt O P A C x y z) _ ≤ r
    rw [hβ, pt_mem_V_iff h,
      ← sq_le_sq₀ dist_nonneg hr'.1.le, dist_sq_pt h]
    refine and_congr_right ?_
    rintro rfl
    constructor
    · rintro ⟨-, h₁⟩
      linarith
    · intro h₁
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rw [Ne, pt_inj h]
    rintro ⟨-, h₁, -⟩
    linarith
  · ext X
    obtain ⟨x, y, z, rfl⟩ := exists_eq_pt h X
    rw [pt_mem_section_iff h hα hr' hβ, pt_mem_segment_iff h (by linarith),
      Real.sq_le (by linarith)]

/-- y₁ ≦ y ≦ y₂ が弦 y² ≦ c と一致すれば，端は y = ±√c。 -/
theorem ends_of_chord {c y₁ y₂ : ℝ} (hc : 0 ≤ c) (h : ∀ y, (y₁ ≤ y ∧ y ≤ y₂) ↔ y ^ 2 ≤ c) :
    y₁ = -√c ∧ y₂ = √c := by
  have h₁ := (h (-√c)).2 (by rw [neg_sq, Real.sq_sqrt hc])
  have h₂ := (h (√c)).2 (Real.sq_sqrt hc).le
  have h₃ := Real.abs_le_sqrt ((h y₁).1 ⟨le_rfl, h₁.1.trans h₁.2⟩)
  have h₄ := Real.abs_le_sqrt ((h y₂).1 ⟨h₁.1.trans h₁.2, le_rfl⟩)
  rw [abs_le] at h₃ h₄
  exact ⟨le_antisymm h₁.1 h₃.1, le_antisymm h₄.2 h₂.2⟩

/-- (1) α と β_r の交線と V の共通部分が線分 XY となるとき，その長さは l = 2√(2r - 1)，直線 XY と点 O の距離は
d = 6(1 - r)。 -/
theorem part1 {O P A B C D : Space} {α β : AffineSubspace ℝ Space} {r : ℝ} {X Y : Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) (hβ : IsBeta O P r β)
    (hXY : IsSection O P α β X Y) :
    dist X Y = 2 * √(2 * r - 1) ∧
      Metric.infDist O (line[ℝ, X, Y] : Set Space) = 6 * (1 - r) := by
  obtain ⟨hr, hβ'⟩ := pt_mem_beta_iff h hβ
  obtain ⟨-, hsec⟩ := hXY
  obtain ⟨x₁, y₁, z₁, rfl⟩ := exists_eq_pt h X
  obtain ⟨x₂, y₂, z₂, rfl⟩ := exists_eq_pt h Y
  have hmem (x y z : ℝ) := pt_mem_section_iff h hα hr hβ' x y z
  rw [hsec] at hmem
  obtain ⟨rfl, rfl, h₁⟩ := (hmem _ _ _).1 (left_mem_segment ℝ _ _)
  obtain ⟨rfl, rfl, h₂⟩ := (hmem _ _ _).1 (right_mem_segment ℝ _ _)
  have hr₀ : 0 ≤ 2 * r - 1 := (sq_nonneg y₁).trans h₁
  obtain ⟨hsum, hdiff⟩ : y₁ + y₂ = 0 ∧ (y₂ - y₁) ^ 2 = 4 * (2 * r - 1) := by
    have hsq := Real.sq_sqrt hr₀
    rcases le_total y₁ y₂ with hle | hle
    · obtain ⟨rfl, rfl⟩ := ends_of_chord hr₀ fun y ↦ by
        simpa [pt_mem_segment_iff h hle] using hmem (-(1 - r)) y (1 - r)
      exact ⟨by ring, by linarith⟩
    · rw [segment_symm] at hmem
      obtain ⟨rfl, rfl⟩ := ends_of_chord hr₀ fun y ↦ by
        simpa [pt_mem_segment_iff h hle] using hmem (-(1 - r)) y (1 - r)
      exact ⟨by ring, by linarith⟩
  constructor
  · refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [dist_sq_pt h, mul_pow, Real.sq_sqrt hr₀]
    linarith
  · -- 弦の中点 M(-(1 - r), 0, 1 - r) について OM ⊥ XY だから d = OM。
    have hO : O = pt O P A C 0 0 0 := by unfold pt; module
    have hM : pt O P A C (-(1 - r)) 0 (1 - r) ∈
        line[ℝ, pt O P A C (-(1 - r)) y₁ (1 - r), pt O P A C (-(1 - r)) y₂ (1 - r)] := by
      convert AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) _ _ using 1
      obtain rfl : y₂ = -y₁ := by linarith
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      unfold pt
      module
    have hort : ⟪O - pt O P A C (-(1 - r)) 0 (1 - r),
        pt O P A C (-(1 - r)) y₂ (1 - r) - pt O P A C (-(1 - r)) y₁ (1 - r)⟫ = 0 := by
      have h₃ := inner_comb h (0 - -(1 - r)) (0 - 0) (0 - (1 - r)) (-(1 - r) - -(1 - r)) (y₂ - y₁)
        (1 - r - (1 - r))
      rw [← pt_sub_pt, ← pt_sub_pt, ← hO] at h₃
      rw [h₃]
      ring
    rw [NyushiMath.infDist_line_eq_dist hM hort]
    refine (pow_left_inj₀ dist_nonneg (by linarith [hr.2]) two_ne_zero).1 ?_
    have h₃ := dist_sq_pt h 0 0 0 (-(1 - r)) 0 (1 - r)
    rw [← hO] at h₃
    rw [h₃]
    ring

/-- α_t 上に，AB を t : (1 - t) に内分する点 E を原点とし，OC→ の方向に u 軸，AP→ の方向に v 軸をとる。
点 (u, v) を通る β_r は v = 6(1 - r) をみたし，そこでの弦は u² ≦ r² - (r - 2t)² = 4t(r - t) だから，
α_t と V の共通部分は，放物線 v = 6(1 - t) - (3/(2t))u² と u 軸で囲まれた図形となる。 -/
theorem mem_alphaT_inter_V_iff {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (u v : ℝ) :
    pt O P A C (1 - 2 * t) 0 0 + u • (C - O) + v • ((1 / 6 : ℝ) • (P - A)) ∈
        (alphaT A B α t : Set Space) ∩ V O P ↔
      u ∈ Set.Icc (-(2 * √(t * (1 - t)))) (2 * √(t * (1 - t))) ∧
        v ∈ Set.Icc 0 (6 * (1 - t) - 3 / (2 * t) * u ^ 2) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  obtain ⟨r, rfl⟩ : ∃ r, v = 6 * (1 - r) := ⟨1 - v / 6, by ring⟩
  have hpos : 0 ≤ t * (1 - t) := mul_nonneg ht₀.le (by linarith)
  have hu : u ∈ Set.Icc (-(2 * √(t * (1 - t)))) (2 * √(t * (1 - t))) ↔ u ^ 2 ≤ 4 * t * (1 - t) := by
    rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg u) (by positivity), sq_abs, mul_pow,
      Real.sq_sqrt hpos]
    ring_nf
  have hv : 6 * (1 - r) ≤ 6 * (1 - t) - 3 / (2 * t) * u ^ 2 ↔ u ^ 2 ≤ 4 * t * (r - t) := by
    rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  rw [show pt O P A C (1 - 2 * t) 0 0 + u • (C - O) + (6 * (1 - r)) • ((1 / 6 : ℝ) • (P - A)) =
      pt O P A C (r - 2 * t) u (1 - r) by unfold pt; module, Set.mem_inter_iff, SetLike.mem_coe,
    pt_mem_alphaT_iff h hα, pt_mem_V_iff h, hu, Set.mem_Icc, hv]
  constructor
  · rintro ⟨-, ⟨hr₁, -⟩, h₁⟩
    have h₂ : u ^ 2 ≤ 4 * t * (r - t) := by linarith
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)), by linarith, h₂⟩
  · rintro ⟨-, hr₁, h₁⟩
    have h₂ : 0 ≤ r - t := nonneg_of_mul_nonneg_right ((sq_nonneg u).trans h₁) (by positivity)
    exact ⟨by ring, ⟨by linarith, by linarith⟩, by linarith⟩

/-- α_t と V の共通部分の面積は，1/6公式より S(t) = (1/6)(3/(2t))(4√(t(1 - t)))³ = 16√(t(1 - t)³)。 -/
theorem area_section {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (μHE[2] ((alphaT A B α t : Set Space) ∩ V O P)).toReal = 16 * √(t * (1 - t) ^ 3) := by
  have ht' := ht
  obtain ⟨ht₀, ht₁⟩ := ht'
  have hpos : 0 ≤ t * (1 - t) := mul_nonneg ht₀.le (by linarith)
  have horth : Orthonormal ℝ ![C - O, (1 / 6 : ℝ) • (P - A)] := by
    have h₁ : ‖(1 / 6 : ℝ) • (P - A)‖ = 1 := by
      rw [norm_smul, ← dist_eq_norm, h.2.2.2.2]
      norm_num
    have h₂ : ⟪C - O, (1 / 6 : ℝ) • (P - A)⟫ = 0 := by
      have h₃ := inner_comb h 0 1 0 (-(1 / 6)) 0 (1 / 6)
      rw [show (1 / 6 : ℝ) • (P - A) =
        (-(1 / 6) : ℝ) • (A - O) + (0 : ℝ) • (C - O) + (1 / 6 : ℝ) • (P - O) by module]
      simpa using h₃
    rw [orthonormal_vecCons_iff]
    refine ⟨(inner_radius h.2.1.2.2.1).1, fun i ↦ ?_, ?_⟩
    · fin_cases i
      exact h₂
    · rw [orthonormal_vecCons_iff]
      exact ⟨h₁, fun i ↦ i.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  have hsub : (alphaT A B α t : Set Space) ∩ V O P ⊆
      (AffineSubspace.mk' (pt O P A C (1 - 2 * t) 0 0)
        (Submodule.span ℝ {C - O, (1 / 6 : ℝ) • (P - A)}) : Set Space) := by
    rintro X ⟨hX, -⟩
    obtain ⟨x, y, z, rfl⟩ := exists_eq_pt h X
    rw [SetLike.mem_coe, pt_mem_alphaT_iff h hα] at hX
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
    refine ⟨y, 6 * z, ?_⟩
    obtain rfl : x = 1 - 2 * t - z := by linarith
    unfold pt
    module
  rw [NyushiMath.euclideanHausdorffMeasure_two_eq_volume_coord horth hsub]
  simp only [mem_alphaT_inter_V_iff h hα ht]
  have hsq : √(t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt hpos
  rw [NyushiMath.area_between_sub_mul_sub (u := fun _ ↦ 0)
    (v := fun u ↦ 6 * (1 - t) - 3 / (2 * t) * u ^ 2) (k := 3 / (2 * t)) (by positivity)
    (by linarith [Real.sqrt_nonneg (t * (1 - t))]) (by fun_prop) (by fun_prop) fun u _ ↦ by
      have h₁ : 3 / (2 * t) * (4 * (t * (1 - t))) = 6 * (1 - t) := by
        field_simp
        ring
      linear_combination -h₁ - 3 / (2 * t) * 4 * hsq]
  rw [show t * (1 - t) ^ 3 = t * (1 - t) * (1 - t) ^ 2 by ring, Real.sqrt_mul hpos,
    Real.sqrt_sq (by linarith)]
  field_simp
  linear_combination 96 * hsq

/-- f(t) = t(1 - t)³ は，f'(t) = (1 - t)²(1 - 4t) より 0 < t < 1 の範囲で t = 1/4 のとき最大となる。 -/
theorem f_le {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    t * (1 - t) ^ 3 ≤ 1 / 4 * (1 - 1 / 4) ^ 3 := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x * (1 - x) ^ 3) ((1 - x) ^ 2 * (1 - 4 * x)) x := by
    refine ((hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_sub 1).pow 3)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have h₁ : StrictMonoOn (fun x : ℝ ↦ x * (1 - x) ^ 3) (Set.Icc 0 (1 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_pos (pow_pos (by linarith [hx.2]) 2) (by linarith [hx.2])
  have h₂ : StrictAntiOn (fun x : ℝ ↦ x * (1 - x) ^ 3) (Set.Icc (1 / 4) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_neg_of_pos_of_neg (pow_pos (by linarith [hx.2]) 2) (by linarith [hx.1])
  rcases eq_or_ne t (1 / 4) with rfl | hne
  · exact le_rfl
  · exact (NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc h₁ h₂ (by norm_num)
      (Set.Ioo_subset_Icc_self ht) hne).le

/-- t = 1/4 のとき S(t) = 16√(27/256) = 3√3。 -/
theorem area_quarter : 16 * √(1 / 4 * (1 - 1 / 4) ^ 3) = 3 * √3 := by
  rw [show (1 / 4 * (1 - 1 / 4) ^ 3 : ℝ) = (3 / 16) ^ 2 * 3 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- (2) 0 < t < 1 のとき，α_t と V の共通部分の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）の
最大値は 3√3。 -/
theorem part2 {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) :
    IsGreatest ((fun t ↦ (μHE[2] ((alphaT A B α t : Set Space) ∩ V O P)).toReal) '' Set.Ioo 0 1)
      (3 * √3) := by
  refine ⟨⟨1 / 4, by norm_num, ?_⟩, ?_⟩
  · exact (area_section h hα (by norm_num)).trans area_quarter
  · rintro _ ⟨t, ht, rfl⟩
    refine (area_section h hα ht).trans_le ?_
    rw [← area_quarter]
    gcongr 16 * √?_
    exact f_le ht

namespace Alt.AMGM

/-- 3t，1 - t，1 - t，1 - t の和は 3 で一定だから，相加平均と相乗平均の関係より
3t(1 - t)³ ≦ (3/4)⁴（等号は 3t = 1 - t，つまり t = 1/4 のとき）。 -/
theorem f_le {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    t * (1 - t) ^ 3 ≤ 1 / 4 * (1 - 1 / 4) ^ 3 := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have h := NyushiMath.prod_le_sum_div_card_pow (s := Finset.univ)
    (x := ![3 * t, 1 - t, 1 - t, 1 - t]) Finset.univ_nonempty fun i _ ↦ by
      fin_cases i <;> simp <;> linarith
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin,
    Matrix.cons_val] at h
  rw [show 3 * t + (1 - t) + (1 - t) + (1 - t) = 3 by ring] at h
  norm_num at h ⊢
  linarith

/-- (2) 別解（相加平均と相乗平均の関係）：0 < t < 1 のとき，α_t と V の共通部分の面積（2 次元の
ユークリッド Hausdorff 測度 `μHE[2]`）の最大値は 3√3。面積 16√(t(1 - t)³) の最大値を，微分せずに
求める。 -/
theorem part2 {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) :
    IsGreatest ((fun t ↦ (μHE[2] ((alphaT A B α t : Set Space) ∩ V O P)).toReal) '' Set.Ioo 0 1)
      (3 * √3) := by
  refine ⟨⟨1 / 4, by norm_num, ?_⟩, ?_⟩
  · exact (area_section h hα (by norm_num)).trans area_quarter
  · rintro _ ⟨t, ht, rfl⟩
    refine (area_section h hα ht).trans_le ?_
    rw [← area_quarter]
    gcongr 16 * √?_
    exact f_le ht

end Alt.AMGM

namespace Alt.Projection

/-- 底面に平行な平面 ⟪m, X⟫ = 0（m = OP→/√35 は底面の単位法線ベクトル）への正射影 X - ⟪m, X⟫ m で，
点 (x, y, z) は，O の正射影から x OA→ + y OC→ だけ進んだ点に移る。 -/
theorem proj_pt {O P A B C D : Space} (h : Setting O P A B C D) (x y z : ℝ) :
    pt O P A C x y z - ⟪(√35)⁻¹ • (P - O), pt O P A C x y z⟫ • (√35)⁻¹ • (P - O) =
      O - ⟪(√35)⁻¹ • (P - O), O⟫ • (√35)⁻¹ • (P - O) + y • (C - O) + x • (A - O) := by
  have hs : (√35)⁻¹ * (√35)⁻¹ = (1 / 35 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have h₁ : ⟪P - O, pt O P A C x y z⟫ = ⟪P - O, O⟫ + 35 * z := by
    have h₂ := inner_comb h 0 0 1 x y z
    rw [show (0 : ℝ) • (A - O) + (0 : ℝ) • (C - O) + (1 : ℝ) • (P - O) = P - O by module] at h₂
    rw [show pt O P A C x y z = O + (x • (A - O) + y • (C - O) + z • (P - O)) by unfold pt; module,
      inner_add_right, h₂]
    ring
  simp only [real_inner_smul_left, h₁, smul_smul, mul_right_comm _ _ (√35)⁻¹, hs]
  unfold pt
  module

/-- α_t と V の共通部分の底面への正射影は，放物線 y² = 4t(x + t) と直線 x = 1 - 2t で囲まれた図形：
点 (x, y, z) は，z = 1 - 2t - x で，x² + y² ≦ (1 - z)² = (x + 2t)² をみたす。 -/
theorem exists_mem_section_iff {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (x y : ℝ) :
    (∃ z, pt O P A C x y z ∈ (alphaT A B α t : Set Space) ∩ V O P) ↔
      y ∈ Set.Icc (-(2 * √(t * (1 - t)))) (2 * √(t * (1 - t))) ∧
        x ∈ Set.Icc (1 / (4 * t) * y ^ 2 - t) (1 - 2 * t) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hpos : 0 ≤ t * (1 - t) := mul_nonneg ht₀.le (by linarith)
  have hy : y ∈ Set.Icc (-(2 * √(t * (1 - t)))) (2 * √(t * (1 - t))) ↔ y ^ 2 ≤ 4 * t * (1 - t) := by
    rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg y) (by positivity), sq_abs, mul_pow,
      Real.sq_sqrt hpos]
    ring_nf
  have hx : 1 / (4 * t) * y ^ 2 - t ≤ x ↔ y ^ 2 ≤ 4 * t * (x + t) := by
    rw [sub_le_iff_le_add, one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm (x + t)]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, pt_mem_alphaT_iff h hα, pt_mem_V_iff h, hy,
    Set.mem_Icc, hx]
  constructor
  · rintro ⟨z, hz, ⟨hz₀, -⟩, h₁⟩
    obtain rfl : z = 1 - 2 * t - x := by linarith
    have h₂ : y ^ 2 ≤ 4 * t * (x + t) := by linarith
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)), h₂, by linarith⟩
  · rintro ⟨-, h₁, h₂⟩
    have h₃ : 0 ≤ x + t := nonneg_of_mul_nonneg_right ((sq_nonneg y).trans h₁) (by positivity)
    exact ⟨1 - 2 * t - x, by ring, ⟨by linarith, by linarith⟩, by linarith⟩

/-- α_t と V の共通部分の底面への正射影の面積は，1/6公式より (1/6)(1/(4t))(4√(t(1 - t)))³ =
(8/3)√(t(1 - t)³)。 -/
theorem area_shadow {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (μHE[2] ((fun X ↦ X - ⟪(√35)⁻¹ • (P - O), X⟫ • (√35)⁻¹ • (P - O)) ''
      ((alphaT A B α t : Set Space) ∩ V O P))).toReal = 8 / 3 * √(t * (1 - t) ^ 3) := by
  have ht' := ht
  obtain ⟨ht₀, ht₁⟩ := ht'
  have hpos : 0 ≤ t * (1 - t) := mul_nonneg ht₀.le (by linarith)
  have horth : Orthonormal ℝ ![C - O, A - O] := by
    simp [orthonormal_vecCons_iff, (inner_radius h.2.1.1).1, (inner_radius h.2.1.2.2.1).1,
      real_inner_comm (A - O), inner_OA_OC h]
  have hsub : (fun X ↦ X - ⟪(√35)⁻¹ • (P - O), X⟫ • (√35)⁻¹ • (P - O)) ''
      ((alphaT A B α t : Set Space) ∩ V O P) ⊆
      (AffineSubspace.mk' (O - ⟪(√35)⁻¹ • (P - O), O⟫ • (√35)⁻¹ • (P - O))
        (Submodule.span ℝ {C - O, A - O}) : Set Space) := by
    rintro _ ⟨X, -, rfl⟩
    obtain ⟨x, y, z, rfl⟩ := exists_eq_pt h X
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
    refine ⟨y, x, ?_⟩
    beta_reduce
    rw [proj_pt h]
    abel
  have hset (w : ℝ × ℝ) : O - ⟪(√35)⁻¹ • (P - O), O⟫ • (√35)⁻¹ • (P - O) + w.1 • (C - O) +
      w.2 • (A - O) ∈ (fun X ↦ X - ⟪(√35)⁻¹ • (P - O), X⟫ • (√35)⁻¹ • (P - O)) ''
        ((alphaT A B α t : Set Space) ∩ V O P) ↔
      ∃ z, pt O P A C w.2 w.1 z ∈ (alphaT A B α t : Set Space) ∩ V O P := by
    constructor
    · rintro ⟨X, hX, he⟩
      obtain ⟨x, y, z, rfl⟩ := exists_eq_pt h X
      beta_reduce at he
      rw [proj_pt h, add_assoc, add_assoc, add_right_inj] at he
      obtain ⟨h₁, h₂⟩ := horth.linearIndependent.eq_of_pair he
      exact ⟨z, by rwa [← h₁, ← h₂]⟩
    · rintro ⟨z, hz⟩
      exact ⟨_, hz, proj_pt h _ _ _⟩
  rw [NyushiMath.euclideanHausdorffMeasure_two_eq_volume_coord horth hsub]
  simp only [hset, exists_mem_section_iff h hα ht]
  have hsq : √(t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt hpos
  rw [NyushiMath.area_between_sub_mul_sub (u := fun y ↦ 1 / (4 * t) * y ^ 2 - t)
    (v := fun _ ↦ 1 - 2 * t) (k := 1 / (4 * t)) (by positivity)
    (by linarith [Real.sqrt_nonneg (t * (1 - t))]) (by fun_prop) (by fun_prop) fun y _ ↦ by
      have h₁ : 1 / (4 * t) * (4 * (t * (1 - t))) = 1 - t := by
        field_simp
      linear_combination -h₁ - 1 / (4 * t) * 4 * hsq]
  rw [show t * (1 - t) ^ 3 = t * (1 - t) * (1 - t) ^ 2 by ring, Real.sqrt_mul hpos,
    Real.sqrt_sq (by linarith)]
  field_simp
  linear_combination 192 * hsq

/-- α_t と底面のなす角を φ とすると，φ は母線 PA と底面のなす角に等しく cos φ = OA/PA = 1/6 だから，
α_t と V の共通部分の面積は，底面への正射影の面積の 6 倍で S(t) = 16√(t(1 - t)³)。 -/
theorem area_section {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    (μHE[2] ((alphaT A B α t : Set Space) ∩ V O P)).toReal = 16 * √(t * (1 - t) ^ 3) := by
  have : Fact (Module.finrank ℝ Space = 3) := ⟨by simp⟩
  have hs : √35 ^ 2 = (35 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 < √35 := by positivity
  -- 底面の単位法線ベクトル m = OP→/√35，α_t の単位法線ベクトル n = (35 OA→ + OP→)/(6√35)
  have hm : ‖(√35)⁻¹ • (P - O)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_one₀ hs₀.ne',
      ← sq_eq_sq₀ hs₀.le (norm_nonneg _), hs, norm_sq_height h]
  set n := (35 / (6 * √35)) • (A - O) + (0 : ℝ) • (C - O) + (1 / (6 * √35)) • (P - O) with hn_def
  have hn : ‖n‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hn_def,
      inner_comb h]
    field_simp
    rw [hs]
    norm_num
  have hmn : ⟪(√35)⁻¹ • (P - O), n⟫ = 1 / 6 := by
    have h₁ := inner_comb h 0 0 (√35)⁻¹ (35 / (6 * √35)) 0 (1 / (6 * √35))
    rw [show (0 : ℝ) • (A - O) + (0 : ℝ) • (C - O) + (√35)⁻¹ • (P - O) = (√35)⁻¹ • (P - O) by
      module] at h₁
    rw [hn_def, h₁]
    field_simp
    rw [hs]
    norm_num
  have hK : (alphaT A B α t : Set Space) ∩ V O P ⊆
      {X | ⟪n, X⟫ = ⟪n, O⟫ + 35 / (6 * √35) * (1 - 2 * t)} := by
    rintro X ⟨hX, -⟩
    obtain ⟨x, y, z, rfl⟩ := exists_eq_pt h X
    rw [SetLike.mem_coe, pt_mem_alphaT_iff h hα] at hX
    rw [Set.mem_ofPred_eq, show pt O P A C x y z =
      O + (x • (A - O) + y • (C - O) + z • (P - O)) by unfold pt; module, inner_add_right, hn_def,
      inner_comb h, ← hX]
    ring
  have h₁ := congrArg ENNReal.toReal
    (NyushiMath.euclideanHausdorffMeasure_orthogonalProjection_plane hm hn hK)
  rw [area_shadow h hα ht, hmn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by norm_num)] at h₁
  linarith

/-- (2) 別解（正射影）：0 < t < 1 のとき，α_t と V の共通部分の面積（2 次元のユークリッド Hausdorff 測度
`μHE[2]`）の最大値は 3√3。面積を，底面への正射影の面積から求める。 -/
theorem part2 {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) :
    IsGreatest ((fun t ↦ (μHE[2] ((alphaT A B α t : Set Space) ∩ V O P)).toReal) '' Set.Ioo 0 1)
      (3 * √3) := by
  refine ⟨⟨1 / 4, by norm_num, ?_⟩, ?_⟩
  · exact (area_section h hα (by norm_num)).trans area_quarter
  · rintro _ ⟨t, ht, rfl⟩
    refine (area_section h hα ht).trans_le ?_
    rw [← area_quarter]
    gcongr 16 * √?_
    exact f_le ht

end Alt.Projection

end NyushiMath.Waseda.Y2026.Commerce.Problem03
