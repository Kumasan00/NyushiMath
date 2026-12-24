module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Vector

/-!
# 日本医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem02

open Real (cos sin cos_sq_add_sin_sq sin_add cos_pi_div_four sin_pi_div_four sin_neg
  sin_pi_div_two neg_one_le_sin)
open scoped RealInnerProductSpace

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(1, 2, 4)。 -/
def A : Space := !₂[1, 2, 4]

/-- 点 B(3, 1, 2)。 -/
def B : Space := !₂[3, 1, 2]

/-- 点 C(-1, 2, 5)。 -/
def C : Space := !₂[-1, 2, 5]

/-- 点 D(2, 4, 1)。 -/
def D : Space := !₂[2, 4, 1]

/-- 3 点 A，B，C を通る平面 π。 -/
noncomputable def π : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 平面 π は点 A を通る（空でない）。 -/
instance : Nonempty π := ⟨A, subset_affineSpan ℝ _ (by simp)⟩

/-- 点 E：平面 π に関して点 D と対称な点。 -/
noncomputable def E : Space := EuclideanGeometry.reflection π D

/-- 点 G：△BCD の重心（OG→ = (OB→ + OC→ + OD→)/3）。 -/
noncomputable def G : Space := (1 / 3 : ℝ) • (B + C + D)

/-- 球面 S：E を中心とし，G を通る球面（半径は EG）。 -/
noncomputable def S : Set Space := Metric.sphere E (dist G E)

/-- 円 K：S と π との交わり。 -/
noncomputable def K : Set Space := S ∩ π

/-- 問3 の対象：K は中心 c，半径 r の円（c は π 上の点，r は正で，K は π 上の点で c からの距離が
r であるもの全体）。 -/
def IsCenterRadius (c : Space) (r : ℝ) : Prop :=
  c ∈ π ∧ 0 < r ∧ K = {P | P ∈ π ∧ dist P c = r}

/-- 3 点 A，B，C は一直線上にない（A，B，C を通る平面はただ1つに定まる）。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  rw [NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub, LinearIndependent.pair_iff]
  intro s t h
  -- s AB→ + t AC→ = (2s - 2t, -s, -2s + t)
  replace h := h.symm
  simp only [A, B, C, vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.eq_vec_iff_fin_three, PiLp.zero_apply] at h
  obtain ⟨h₁, h₂, -⟩ := h
  constructor <;> linarith

/-- 問1 平面 π の方程式は x - 2y + 2z - 5 = 0。 -/
theorem part1 : (π : Set Space) = {P | P 0 - 2 * P 1 + 2 * P 2 - 5 = 0} := by
  ext P
  rw [SetLike.mem_coe, Set.mem_ofPred_eq, π, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  -- s AB→ + t AC→ = (2s - 2t, -s, -2s + t)
  simp only [A, B, C, vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.eq_vec_iff_fin_three, PiLp.sub_apply,
    Matrix.cons_val]
  constructor
  · rintro ⟨s, t, h₀, h₁, h₂⟩
    linarith
  · intro h
    exact ⟨2 - P 1, 2 - P 1 - (P 0 - 1) / 2, by ring, by ring, by linarith⟩

/-- 点 H(3, 2, 3)：D，E から平面 π に下ろした垂線の足。 -/
def H : Space := !₂[3, 2, 3]

/-- 点が π 上にあることの方程式による言い換え（問1）。 -/
theorem mem_π_iff {P : Space} : P ∈ π ↔ P 0 - 2 * P 1 + 2 * P 2 - 5 = 0 := by
  rw [← SetLike.mem_coe, part1, Set.mem_ofPred_eq]

/-- 点 D から平面 π に下ろした垂線の足は H(3, 2, 3)：D を通り法線ベクトル (1, -2, 2) に平行な直線上の点
(2 + t, 4 - 2t, 1 + 2t) が π 上にあるのは t = 1 のとき。 -/
theorem orthogonalProjection_D : (EuclideanGeometry.orthogonalProjection π D : Space) = H := by
  rw [EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  refine ⟨mem_π_iff.2 (by simp only [H, Matrix.cons_val]; norm_num), ?_⟩
  -- HD→ = (-1, 2, -2) は AB→ = (2, -1, -2)，AC→ = (-2, 0, 1) と垂直
  rw [π, NyushiMath.mem_orthogonal_direction_affineSpan_iff]
  simp only [A, B, C, D, H, vsub_eq_sub, NyushiMath.vec_sub_fin_three,
    NyushiMath.vec_inner_fin_three]
  norm_num

/-- 問2 E の座標は (4, 0, 5)。 -/
theorem part2 : E = !₂[4, 0, 5] := by
  -- DE→ = 2 DH→ より OE→ = OH→ + DH→
  rw [E, EuclideanGeometry.reflection_apply', orthogonalProjection_D, H, D, vsub_eq_sub,
    vadd_eq_add, NyushiMath.vec_sub_fin_three, NyushiMath.vec_add_fin_three]
  norm_num

/-- 重心 G の座標は (4/3, 7/3, 8/3)。 -/
theorem G_eq : G = !₂[4 / 3, 7 / 3, 8 / 3] := by
  rw [G, B, C, D, NyushiMath.vec_add_fin_three, NyushiMath.vec_add_fin_three,
    NyushiMath.vec_smul_fin_three]
  norm_num

/-- 球面 S の半径 EG の2乗は 18。 -/
theorem dist_G_E_sq : dist G E ^ 2 = 18 := by
  rw [NyushiMath.dist_sq_eq_fin_three, G_eq, part2]
  simp only [Matrix.cons_val]
  norm_num

/-- π 上の点 P に対して EP² = EH² + HP² = 9 + HP²（EH ⊥ π と三平方の定理）。 -/
theorem dist_E_sq {P : Space} (hP : P ∈ π) : dist P E ^ 2 = 9 + dist P H ^ 2 := by
  rw [mem_π_iff] at hP
  rw [NyushiMath.dist_sq_eq_fin_three, NyushiMath.dist_sq_eq_fin_three, part2, H]
  simp only [Matrix.cons_val]
  linear_combination -2 * hP

/-- K は π 上の点で H からの距離が 3 であるもの全体（HP² = 18 - 9 = 9）。 -/
theorem mem_K_iff {P : Space} : P ∈ K ↔ P ∈ π ∧ dist P H = 3 := by
  rw [K, S, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
  refine and_congr_right fun hP ↦ ?_
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_G_E_sq, dist_E_sq hP,
    ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  constructor <;> intro h <;> linarith

/-- 点が K 上にあることの座標による言い換え。 -/
theorem mem_K_iff_coord {P : Space} : P ∈ K ↔
    P 0 - 2 * P 1 + 2 * P 2 - 5 = 0 ∧ (P 0 - 3) ^ 2 + (P 1 - 2) ^ 2 + (P 2 - 3) ^ 2 = 9 := by
  rw [mem_K_iff, mem_π_iff, ← Metric.mem_sphere,
    NyushiMath.mem_sphere_iff_fin_three (by norm_num : (0 : ℝ) ≤ 3)]
  simp only [H, Matrix.cons_val]
  norm_num

/-- K の中心はただ1つ：π 上の点 c が K 上のすべての点から等距離にあれば c = H。K の2本の直径の両端
H ± (2, 2, 1)，H ± (2, -1, -2) から c までの距離を比べると，Hc→ は (2, 2, 1)，(2, -1, -2) と
垂直で，π の法線ベクトル (1, -2, 2) とも垂直だから 0→。 -/
theorem eq_H_of_dist_eq {c : Space} {r : ℝ} (hc : c ∈ π) (h : ∀ P ∈ K, dist P c = r) : c = H := by
  have key (x y z : ℝ) (h₁ : x - 2 * y + 2 * z - 5 = 0)
      (h₂ : (x - 3) ^ 2 + (y - 2) ^ 2 + (z - 3) ^ 2 = 9) :
      (x - c 0) ^ 2 + (y - c 1) ^ 2 + (z - c 2) ^ 2 = r ^ 2 := by
    rw [← h !₂[x, y, z] (mem_K_iff_coord.2 ⟨h₁, h₂⟩), NyushiMath.dist_sq_eq_fin_three]
    simp only [Matrix.cons_val]
  have h₁ := key 5 4 4 (by norm_num) (by norm_num)
  have h₂ := key 1 0 2 (by norm_num) (by norm_num)
  have h₃ := key 5 1 1 (by norm_num) (by norm_num)
  have h₄ := key 1 3 5 (by norm_num) (by norm_num)
  rw [mem_π_iff] at hc
  rw [H, NyushiMath.eq_vec_iff_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- 問3 K の中心は (3, 2, 3)，半径は 3。 -/
theorem part3 (c : Space) (r : ℝ) : IsCenterRadius c r ↔ c = !₂[3, 2, 3] ∧ r = 3 := by
  constructor
  · rintro ⟨hc, -, hK⟩
    have hdist : ∀ P ∈ K, dist P c = r := fun P hP ↦ (hK ▸ hP : P ∈ {P | P ∈ π ∧ dist P c = r}).2
    have hcH := eq_H_of_dist_eq hc hdist
    refine ⟨hcH, ?_⟩
    -- K 上の点 (5, 4, 4) をとると，半径は 3
    have hP : !₂[5, 4, 4] ∈ K := mem_K_iff_coord.2
      (by simp only [Matrix.cons_val]; norm_num)
    rw [← hdist _ hP, hcH]
    exact (mem_K_iff.1 hP).2
  · rintro ⟨rfl, rfl⟩
    refine ⟨mem_π_iff.2 (by simp only [Matrix.cons_val]; norm_num),
      by norm_num, ?_⟩
    ext P
    exact mem_K_iff

/-- 点 I(5/3, 5/3, 10/3)：G から平面 π に下ろした垂線の足（(4/3 + t, 7/3 - 2t, 8/3 + 2t) が π 上に
あるのは t = 1/3 のとき）。 -/
noncomputable def I : Space := !₂[5 / 3, 5 / 3, 10 / 3]

/-- π 上の点 P に対して GP² = GI² + IP² = 1 + IP²（GI ⊥ π と三平方の定理）。 -/
theorem dist_G_sq {P : Space} (hP : P ∈ π) : dist G P ^ 2 = 1 + dist I P ^ 2 := by
  rw [mem_π_iff] at hP
  rw [NyushiMath.dist_sq_eq_fin_three, NyushiMath.dist_sq_eq_fin_three, G_eq, I]
  simp only [Matrix.cons_val]
  linear_combination 2 / 3 * hP

/-- HI = √2（I は K の内部にある）。 -/
theorem dist_I_H : dist I H = √2 := by
  rw [I, H, NyushiMath.vec_dist_fin_three]
  norm_num

/-- K 上の点 P に対して IP ≧ HP - HI = 3 - √2。 -/
theorem le_dist_I {P : Space} (hP : P ∈ K) : 3 - √2 ≤ dist I P := by
  have h := dist_triangle P I H
  rw [(mem_K_iff.1 hP).2, dist_I_H, dist_comm P I] at h
  linarith

/-- 最小を与える点 P₀(3 - 2√2, 2 - √2/2, 3 + √2/2)：半直線 HI と K の交点
（OP₀→ = OH→ + (3/√2) HI→）。 -/
noncomputable def P₀ : Space := !₂[3 - 2 * √2, 2 - √2 / 2, 3 + √2 / 2]

/-- P₀ は K 上の点。 -/
theorem P₀_mem_K : P₀ ∈ K := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mem_K_iff_coord]
  simp only [P₀, Matrix.cons_val]
  exact ⟨by ring, by linear_combination 9 / 2 * h2⟩

/-- IP₀ = 3 - √2。 -/
theorem dist_I_P₀ : dist I P₀ = 3 - √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √2 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
  rw [← sq_eq_sq₀ dist_nonneg (sub_nonneg.2 h3), NyushiMath.dist_sq_eq_fin_three]
  simp only [I, P₀, Matrix.cons_val]
  linear_combination 7 / 2 * h2

/-- 問4 点 P が K 上を動くとき，(d_P)² = GP² の最小値は 12 - 6√2。 -/
theorem part4 : IsLeast ((fun P ↦ dist G P ^ 2) '' K) (12 - 6 * √2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √2 ≤ 3 := Real.sqrt_le_iff.2 (by norm_num)
  -- 1 + (3 - √2)² = 12 - 6√2
  have hmin : 12 - 6 * √2 = 1 + (3 - √2) ^ 2 := by linear_combination -h2
  rw [hmin]
  constructor
  · exact ⟨P₀, P₀_mem_K, by simp only [dist_G_sq (mem_K_iff.1 P₀_mem_K).1, dist_I_P₀]⟩
  · rintro _ ⟨P, hP, rfl⟩
    simp only [dist_G_sq (mem_K_iff.1 hP).1]
    gcongr
    exact le_dist_I hP

namespace Alt.Parametrization

/-- K の媒介変数表示：π 上の互いに垂直な長さ 3 のベクトル (2, 2, 1)，(2, -1, -2) を用いて，K 上の点は
OP→ = OH→ + cos θ (2, 2, 1) + sin θ (2, -1, -2) と表せる（逆にこの形の点は K 上にある）。 -/
theorem mem_K_iff_exists {P : Space} : P ∈ K ↔ ∃ θ : ℝ, P =
    !₂[3 + 2 * cos θ + 2 * sin θ, 2 + 2 * cos θ - sin θ, 3 + cos θ - 2 * sin θ] := by
  simp only [mem_K_iff_coord, NyushiMath.eq_vec_iff_fin_three]
  constructor
  · rintro ⟨h₁, h₂⟩
    -- HP→ と (2, 2, 1)，(2, -1, -2) の内積を 9 で割ったものが cos θ，sin θ
    obtain ⟨θ, -, hc, hs⟩ := NyushiMath.exists_cos_sin_Ico
      (x := (2 * (P 0 - 3) + 2 * (P 1 - 2) + (P 2 - 3)) / 9)
      (y := (2 * (P 0 - 3) - (P 1 - 2) - 2 * (P 2 - 3)) / 9)
      (by linear_combination h₂ / 9 - (P 0 - 2 * P 1 + 2 * P 2 - 5) / 81 * h₁) 0
    exact ⟨θ, by linarith, by linarith, by linarith⟩
  · rintro ⟨θ, h₀, h₁, h₂⟩
    rw [h₀, h₁, h₂]
    exact ⟨by ring, by linear_combination 9 * cos_sq_add_sin_sq θ⟩

/-- K 上の点 P を θ で表すと GP² = 12 + 6√2 sin(θ + π/4)。 -/
theorem dist_G_sq_eq (θ : ℝ) :
    dist G !₂[3 + 2 * cos θ + 2 * sin θ, 2 + 2 * cos θ - sin θ, 3 + cos θ - 2 * sin θ] ^ 2 =
      12 + 6 * √2 * sin (θ + Real.pi / 4) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [NyushiMath.dist_sq_eq_fin_three, G_eq, sin_add, cos_pi_div_four, sin_pi_div_four]
  simp only [Matrix.cons_val]
  linear_combination 9 * cos_sq_add_sin_sq θ - 3 * (cos θ + sin θ) * h2

/-- 問4 別解（媒介変数表示）：点 P が K 上を動くとき，(d_P)² = GP² の最小値は 12 - 6√2。 -/
theorem part4 : IsLeast ((fun P ↦ dist G P ^ 2) '' K) (12 - 6 * √2) := by
  constructor
  · -- θ + π/4 = -π/2 のとき sin(θ + π/4) = -1
    refine ⟨_, mem_K_iff_exists.2 ⟨-(Real.pi / 2) - Real.pi / 4, rfl⟩, ?_⟩
    simp only [dist_G_sq_eq, sub_add_cancel, sin_neg, sin_pi_div_two]
    ring
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨θ, rfl⟩ := mem_K_iff_exists.1 hP
    simp only [dist_G_sq_eq]
    nlinarith [neg_one_le_sin (θ + Real.pi / 4), Real.sqrt_nonneg 2]

end Alt.Parametrization

namespace Alt.CauchySchwarz

/-- K 上の点 P に対して GP² = GH² + HP² - 2 HG→・HP→ = 12 - 2 HI→・HP→
（GI ⊥ π より HG→・HP→ = HI→・HP→）。 -/
theorem dist_G_sq_eq {P : Space} (hP : P ∈ K) : dist G P ^ 2 = 12 - 2 * ⟪I - H, P - H⟫ := by
  obtain ⟨h₁, h₂⟩ := mem_K_iff_coord.1 hP
  rw [NyushiMath.dist_sq_eq_fin_three, NyushiMath.inner_eq_fin_three, G_eq, I, H]
  simp only [PiLp.sub_apply, Matrix.cons_val]
  linear_combination h₂ + 2 / 3 * h₁

/-- 問4 別解（内積の評価）：点 P が K 上を動くとき，(d_P)² = GP² の最小値は 12 - 6√2。
|HI→・HP→| ≦ HI・HP = 3√2 を使う。 -/
theorem part4 : IsLeast ((fun P ↦ dist G P ^ 2) '' K) (12 - 6 * √2) := by
  constructor
  · refine ⟨P₀, P₀_mem_K, ?_⟩
    beta_reduce
    rw [dist_G_sq_eq P₀_mem_K]
    simp only [NyushiMath.inner_eq_fin_three, I, H, P₀, PiLp.sub_apply, Matrix.cons_val]
    ring
  · rintro _ ⟨P, hP, rfl⟩
    simp only [dist_G_sq_eq hP]
    have h := real_inner_le_norm (I - H) (P - H)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_I_H, (mem_K_iff.1 hP).2] at h
    linarith

end Alt.CauchySchwarz

end NyushiMath.NMS.Y2026.Medicine.Problem02
