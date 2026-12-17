module

public import Mathlib
import NyushiMath.Lib.Circle

/-!
# 千葉大学 2025年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem03

open EuclideanGeometry RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(0, 2)。 -/
noncomputable def A : Plane := !₂[0, 2]

/-- 点 B(-√3, -1)。 -/
noncomputable def B : Plane := !₂[-√3, -1]

/-- 点 C(√3, -1)。 -/
noncomputable def C : Plane := !₂[√3, -1]

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 円 S は三角形 ABC の内接円：3辺 AB，BC，CA のそれぞれに，その辺上の点で接する（辺を含む
直線との共有点がただ1つで，それが辺上にある）。 -/
def IsIncircle (S : Sphere Plane) : Prop :=
  (∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Plane) ∩ S = {Q}) ∧
    (∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Plane) ∩ S = {Q}) ∧
    (∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Plane) ∩ S = {Q})

/-- 接点で半径に垂直な直線は接線：Q が円 S 上にあって直線 XY 上にあり，中心と Q を結ぶ半径が
XY に垂直ならば，直線 XY と S の共有点は Q だけである。 -/
theorem inter_eq_singleton_of_inner_eq_zero {X Y Q : Plane} {S : Sphere Plane} (hQS : Q ∈ S)
    (hQ : Q ∈ line[ℝ, X, Y]) (h : ⟪Y - X, Q - S.center⟫ = 0) :
    (line[ℝ, X, Y] : Set Plane) ∩ S = {Q} := by
  rw [NyushiMath.inter_sphere_eq_singleton_iff]
  refine ⟨hQS, hQ, fun x hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := mem_vectorSpan_pair_rev.1
    (direction_affineSpan (k := ℝ) ({X, Y} : Set Plane) ▸ AffineSubspace.vsub_mem_direction hx hQ)
  rw [Sphere.mem_orthRadius_iff_inner_left, ← hr, inner_smul_left]
  simp only [vsub_eq_sub, h, mul_zero]

/-- 三角形 ABC の内接円が存在する。 -/
theorem exists_isIncircle : ∃ S, IsIncircle S := by
  -- 原点 O を中心とする半径 1 の円は，3辺に各辺の中点で接する
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key (X Y : Plane) (hd : dist (AffineMap.lineMap X Y (1 / 2 : ℝ)) O = 1)
      (hi : ⟪Y - X, AffineMap.lineMap X Y (1 / 2 : ℝ) - O⟫ = 0) :
      ∃ Q ∈ segment ℝ X Y, (line[ℝ, X, Y] : Set Plane) ∩ (⟨O, 1⟩ : Sphere Plane) = {Q} := by
    refine ⟨_, ?_, inter_eq_singleton_of_inner_eq_zero (mem_sphere.2 hd)
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _) hi⟩
    rw [segment_eq_image_lineMap]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  refine ⟨⟨O, 1⟩, key A B ?_ ?_, key B C ?_ ?_, key C A ?_ ?_⟩ <;>
    simp [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_two, A, B, C, O,
      AffineMap.lineMap_apply_module, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Real.dist_eq, sq_abs]
  · linear_combination (1 / 4) * hs
  · linear_combination (1 / 2) * hs
  · ring
  · ring
  · linear_combination (1 / 4) * hs
  · linear_combination (-1 / 2) * hs

/-- 円 S が辺 XY に辺上の点 Q で接するとき，Q = X + t(Y - X)（0 ≤ t ≤ 1）は S 上にあり，
中心と Q を結ぶ半径は辺 XY に垂直である。 -/
theorem exists_tangent_point {X Y : Plane} {S : Sphere Plane}
    (h : ∃ Q ∈ segment ℝ X Y, (line[ℝ, X, Y] : Set Plane) ∩ S = {Q}) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (AffineMap.lineMap X Y t) S.center = S.radius ∧
      ⟪Y - X, AffineMap.lineMap X Y t - S.center⟫ = 0 := by
  obtain ⟨Q, hQ, hS⟩ := h
  rw [segment_eq_image_lineMap] at hQ
  obtain ⟨t, ht, rfl⟩ := hQ
  have hT := (NyushiMath.inter_sphere_eq_singleton_iff S _ _).1 hS
  refine ⟨t, ht, mem_sphere.1 hT.mem_sphere, ?_⟩
  have hX := hT.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ X Y)
  have hY := hT.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ X Y)
  rw [vsub_eq_sub, vsub_eq_sub] at hX hY
  rw [show Y - X = (Y - AffineMap.lineMap X Y t) - (X - AffineMap.lineMap X Y t) by abel,
    inner_sub_left, hX, hY, sub_zero]

/-- 内接円が辺 BC に接することから，中心 (x₀, y₀) と半径 r について (y₀ + 1)² = r²，r ≥ 0。 -/
theorem side_BC {S : Sphere Plane}
    (h : ∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Plane) ∩ S = {Q}) :
    (S.center 1 + 1) ^ 2 = S.radius ^ 2 ∧ 0 ≤ S.radius := by
  obtain ⟨t, -, hd, hp⟩ := exists_tangent_point h
  have hr : 0 ≤ S.radius := hd ▸ dist_nonneg
  refine ⟨?_, hr⟩
  rw [← hd, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, B, C, AffineMap.lineMap_apply_module,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Real.dist_eq, sq_abs] at hp ⊢
  linear_combination (-(-((1 - t) * √3) + t * √3 - S.center 0)) * hp

/-- 内接円が辺 AB に接することから，中心 (x₀, y₀) と半径 r について (√3x₀ - y₀ + 2)² = 4r²，
接点が辺上にあることから -6 ≤ √3x₀ + 3y₀ ≤ 6。 -/
theorem side_AB {S : Sphere Plane}
    (h : ∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Plane) ∩ S = {Q}) :
    (√3 * S.center 0 - S.center 1 + 2) ^ 2 = 4 * S.radius ^ 2 ∧
      -6 ≤ √3 * S.center 0 + 3 * S.center 1 ∧ √3 * S.center 0 + 3 * S.center 1 ≤ 6 := by
  obtain ⟨t, ⟨ht₀, ht₁⟩, hd, hp⟩ := exists_tangent_point h
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← hd, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [B, A, AffineMap.lineMap_apply_module, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sub,
    Matrix.sub_cons, Matrix.head_cons, sub_zero, Matrix.tail_cons, sub_self, Matrix.zero_empty,
    Pi.star_apply, star_trivial, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_zero,
    mul_neg, zero_add, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, Real.dist_eq,
    sq_abs] at hp ⊢
  have h12 : 12 * t + √3 * S.center 0 + 3 * S.center 1 - 6 = 0 := by
    linear_combination hp - t * hs
  have hy : S.center 1 = (6 - 12 * t - √3 * S.center 0) / 3 := by linarith
  refine ⟨?_, by linarith, by linarith⟩
  rw [hy]
  linear_combination (-4 * t ^ 2 + 4 / 3 * S.center 0 ^ 2) * hs

/-- 内接円が辺 CA に接することから，中心 (x₀, y₀) と半径 r について (-√3x₀ - y₀ + 2)² = 4r²，
接点が辺上にあることから -6 ≤ -√3x₀ + 3y₀ ≤ 6。 -/
theorem side_CA {S : Sphere Plane}
    (h : ∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Plane) ∩ S = {Q}) :
    (-√3 * S.center 0 - S.center 1 + 2) ^ 2 = 4 * S.radius ^ 2 ∧
      -6 ≤ -√3 * S.center 0 + 3 * S.center 1 ∧ -√3 * S.center 0 + 3 * S.center 1 ≤ 6 := by
  obtain ⟨t, ⟨ht₀, ht₁⟩, hd, hp⟩ := exists_tangent_point h
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← hd, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [A, C, AffineMap.lineMap_apply_module, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sub,
    Matrix.sub_cons, Matrix.head_cons, zero_sub, Matrix.tail_cons, sub_neg_eq_add, sub_self,
    Matrix.zero_empty, Pi.star_apply, star_trivial, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, mul_zero, add_zero, mul_neg, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, neg_sub, neg_mul, Real.dist_eq, sq_abs,
    le_neg_add_iff_add_le, add_neg_le_iff_le_add, neg_add_le_iff_le_add] at hp ⊢
  have h12 : 12 * t + √3 * S.center 0 - 3 * S.center 1 - 6 = 0 := by
    linear_combination hp + (1 - t) * hs
  have hy : S.center 1 = (12 * t - 6 + √3 * S.center 0) / 3 := by linarith
  refine ⟨?_, by linarith, by linarith⟩
  rw [hy]
  linear_combination (-4 * (1 - t) ^ 2 + 4 / 3 * S.center 0 ^ 2) * hs

/-- 三角形 ABC の内接円は，原点 O を中心とする半径 1 の円である。 -/
theorem center_radius_of_isIncircle {S : Sphere Plane} (hS : IsIncircle S) :
    S.center = O ∧ S.radius = 1 := by
  obtain ⟨hAB, hBC, hCA⟩ := hS
  obtain ⟨h₁, hr⟩ := side_BC hBC
  obtain ⟨h₂, h₂l, h₂u⟩ := side_AB hAB
  obtain ⟨h₃, h₃l, h₃u⟩ := side_CA hCA
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  -- 2辺 AB，CA への距離が等しいことから √3x₀(2 - y₀) = 0
  have hx : √3 * S.center 0 * (2 - S.center 1) = 0 := by linear_combination (h₂ - h₃) / 4
  -- y₀ = 2 のときも，接点が辺上にあることから √3x₀ = 0
  have hx' : √3 * S.center 0 = 0 := by
    rcases mul_eq_zero.1 hx with h | h
    · exact h
    · linarith
  have hx₀ : S.center 0 = 0 := (mul_eq_zero.1 hx').resolve_left hs0.ne'
  -- 辺 BC への距離と比べて 3y₀(y₀ + 4) = 0 で，y₀ ≥ -2 から y₀ = 0
  rw [hx₀] at h₂ h₂l
  have hy : 3 * S.center 1 * (S.center 1 + 4) = 0 := by linear_combination 4 * h₁ - h₂
  have hy₀ : S.center 1 = 0 := by
    rcases mul_eq_zero.1 hy with h | h
    · linarith
    · linarith
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simpa [O] using hx₀
    · simpa [O] using hy₀
  · rw [hy₀] at h₁
    nlinarith

/-- 点 P は円 S 上にあり，2点 D，E は PB→ = AD→，PO→ = CE→ を満たす。 -/
def Setting (S : Sphere Plane) (P D E : Plane) : Prop :=
  P ∈ S ∧ B -ᵥ P = D -ᵥ A ∧ O -ᵥ P = E -ᵥ C

/-- 円 S 上の各点 P に対して，PB→ = AD→，PO→ = CE→ を満たす D，E がとれる。 -/
theorem exists_setting {S : Sphere Plane} {P : Plane} (hP : P ∈ S) : ∃ D E, Setting S P D E :=
  ⟨(B -ᵥ P) +ᵥ A, (O -ᵥ P) +ᵥ C, hP, (vadd_vsub _ _).symm, (vadd_vsub _ _).symm⟩

/-- 内接円 S 上の点 P の座標 (p, q) は p² + q² = 1 を満たす（逆も成り立つ）。 -/
theorem mem_iff {S : Sphere Plane} (hS : IsIncircle S) {P : Plane} :
    P ∈ S ↔ P 0 ^ 2 + P 1 ^ 2 = 1 := by
  obtain ⟨hc, hr⟩ := center_radius_of_isIncircle hS
  rw [mem_sphere, hc, hr, EuclideanSpace.dist_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_two, O, Real.dist_eq, sq_abs]

/-- P(p, q) のとき，PD→ = AD→ - AP→ = PB→ - OP→ + OA→ = OB→ - 2OP→ + OA→ = (-√3 - 2p, 1 - 2q)。 -/
theorem PD_eq {S : Sphere Plane} {P D E : Plane} (h : Setting S P D E) :
    D -ᵥ P = !₂[-√3 - 2 * P 0, 1 - 2 * P 1] := by
  have hD : D = (B - P) + A := by
    rw [← vsub_eq_sub B P, h.2.1, vsub_eq_sub, sub_add_cancel]
  rw [hD, vsub_eq_sub]
  ext i
  fin_cases i <;> simp [A, B] <;> ring

/-- P(p, q) のとき，PE→ = CE→ - CP→ = PO→ - OP→ + OC→ = -2OP→ + OC→ = (√3 - 2p, -1 - 2q)。 -/
theorem PE_eq {S : Sphere Plane} {P D E : Plane} (h : Setting S P D E) :
    E -ᵥ P = !₂[√3 - 2 * P 0, -1 - 2 * P 1] := by
  have hE : E = (O - P) + C := by
    rw [← vsub_eq_sub O P, h.2.2, vsub_eq_sub, sub_add_cancel]
  rw [hE, vsub_eq_sub]
  ext i
  fin_cases i <;> simp [O, C] <;> ring

/-- (1) P が三角形 ABC の内接円 S 上にあるとき，PD→ と PE→ の内積は点 P の位置によらず 0
である。 -/
theorem part1 {S : Sphere Plane} (hS : IsIncircle S) {P D E : Plane} (h : Setting S P D E) :
    ⟪D -ᵥ P, E -ᵥ P⟫ = 0 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hP := (mem_iff hS).1 h.1
  rw [PD_eq h, PE_eq h]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  linear_combination 4 * hP - hs

/-- (2) の対象：点 P が円 S 上を1周するときの，線分 DE の中点 M の軌跡。 -/
def locus (S : Sphere Plane) : Set Plane :=
  {M | ∃ P D E, Setting S P D E ∧ M = midpoint ℝ D E}

/-- P(p, q) のとき，OM→ = (OD→ + OE→)/2 = {(OP→ + PD→) + (OP→ + PE→)}/2 = (-p, -q)。 -/
theorem OM_eq {S : Sphere Plane} {P D E : Plane} (h : Setting S P D E) :
    midpoint ℝ D E = !₂[-P 0, -P 1] := by
  have hD : D = P + (D -ᵥ P) := by rw [vsub_eq_sub, add_sub_cancel]
  have hE : E = P + (E -ᵥ P) := by rw [vsub_eq_sub, add_sub_cancel]
  rw [hD, hE, PD_eq h, PE_eq h, midpoint_eq_smul_add]
  ext i
  fin_cases i <;> simp <;> ring

/-- (2) 点 P が三角形 ABC の内接円 S 上を1周するとき，M の軌跡は原点を中心とする半径1の円周
である。 -/
theorem part2 {S : Sphere Plane} (hS : IsIncircle S) : locus S = Metric.sphere O 1 := by
  ext M
  rw [Metric.mem_sphere, EuclideanSpace.dist_eq, Real.sqrt_eq_one]
  simp only [O, Real.dist_eq, sq_abs, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    sub_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨P, D, E, h, rfl⟩
    have hP := (mem_iff hS).1 h.1
    rw [OM_eq h]
    simp
    linarith
  · intro hM
    have hP : (!₂[-M 0, -M 1] : Plane) ∈ S := (mem_iff hS).2 (by simp; linarith)
    obtain ⟨D, E, h⟩ := exists_setting hP
    refine ⟨_, D, E, h, ?_⟩
    rw [OM_eq h]
    ext i
    fin_cases i <;> simp

namespace Alt.Vector

/-- 原点 O は零ベクトル。 -/
theorem O_eq_zero : O = 0 := by
  ext i
  fin_cases i <;> simp [O]

/-- 原点 O は三角形 ABC の重心なので，OA→ + OB→ + OC→ = 0→。 -/
theorem add_add_eq_zero : A + B + C = 0 := by
  ext i
  fin_cases i <;> norm_num [A, B, C]

/-- OB→・OC→ = -2。 -/
theorem inner_B_C : ⟪B, C⟫ = -2 := by
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [B, C, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, star_trivial]
  linear_combination (-1) * hs

/-- OA→・OC→ = -2。 -/
theorem inner_A_C : ⟪A, C⟫ = -2 := by
  simp [A, C, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-- 内接円は原点 O を中心とする半径 1 の円なので，P が内接円上にあることは |OP→| = 1 と同値。 -/
theorem mem_iff_norm_eq_one {S : Sphere Plane} (hS : IsIncircle S) {P : Plane} :
    P ∈ S ↔ ‖P‖ = 1 := by
  obtain ⟨hc, hr⟩ := center_radius_of_isIncircle hS
  rw [mem_sphere, hc, hr, O_eq_zero, dist_zero_right]

/-- PB→ = AD→ より OD→ = OA→ + OB→ - OP→ で，PD→ = OA→ + OB→ - 2OP→。 -/
theorem vsub_D_eq {S : Sphere Plane} {P D E : Plane} (h : Setting S P D E) :
    D -ᵥ P = A + B - (2 : ℝ) • P := by
  have hD : D = (B - P) + A := by
    rw [← vsub_eq_sub B P, h.2.1, vsub_eq_sub, sub_add_cancel]
  rw [hD, vsub_eq_sub, two_smul]
  abel

/-- PO→ = CE→ より OE→ = OC→ - OP→ で，PE→ = OC→ - 2OP→。 -/
theorem vsub_E_eq {S : Sphere Plane} {P D E : Plane} (h : Setting S P D E) :
    E -ᵥ P = C - (2 : ℝ) • P := by
  have hE : E = (O - P) + C := by
    rw [← vsub_eq_sub O P, h.2.2, vsub_eq_sub, sub_add_cancel]
  rw [hE, O_eq_zero, vsub_eq_sub, two_smul]
  abel

/-- (1) 別解（ベクトル）：P が三角形 ABC の内接円 S 上にあるとき，PD→ と PE→ の内積は点 P の位置
によらず 0 である。 -/
theorem part1 {S : Sphere Plane} (hS : IsIncircle S) {P D E : Plane} (h : Setting S P D E) :
    ⟪D -ᵥ P, E -ᵥ P⟫ = 0 := by
  -- PD→・PE→ = (OA→ + OB→)・OC→ - 2(OA→ + OB→ + OC→)・OP→ + 4|OP→|²
  have hexp : ⟪A + B - (2 : ℝ) • P, C - (2 : ℝ) • P⟫ =
      ⟪A, C⟫ + ⟪B, C⟫ - 2 * ⟪A + B + C, P⟫ + 4 * ‖P‖ ^ 2 := by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm P,
      RCLike.conj_to_real]
    ring
  rw [vsub_D_eq h, vsub_E_eq h, hexp, add_add_eq_zero, inner_zero_left,
    (mem_iff_norm_eq_one hS).1 h.1, inner_A_C, inner_B_C]
  norm_num

/-- OM→ = (OD→ + OE→)/2 = (OA→ + OB→ + OC→)/2 - OP→ = -OP→。 -/
theorem midpoint_eq {S : Sphere Plane} {P D E : Plane} (h : Setting S P D E) :
    midpoint ℝ D E = -P := by
  have hD : D = P + (D -ᵥ P) := by rw [vsub_eq_sub, add_sub_cancel]
  have hE : E = P + (E -ᵥ P) := by rw [vsub_eq_sub, add_sub_cancel]
  rw [hD, hE, vsub_D_eq h, vsub_E_eq h, midpoint_eq_smul_add,
    show P + (A + B - (2 : ℝ) • P) + (P + (C - (2 : ℝ) • P)) = A + B + C - (2 : ℝ) • P by
      rw [two_smul]; abel,
    add_add_eq_zero, zero_sub, smul_neg, smul_smul]
  norm_num

/-- (2) 別解（ベクトル）：点 P が三角形 ABC の内接円 S 上を1周するとき，M の軌跡は原点を中心と
する半径1の円周である。 -/
theorem part2 {S : Sphere Plane} (hS : IsIncircle S) : locus S = Metric.sphere O 1 := by
  ext M
  rw [Metric.mem_sphere, O_eq_zero, dist_zero_right]
  constructor
  · rintro ⟨P, D, E, h, rfl⟩
    rw [midpoint_eq h, norm_neg, ← mem_iff_norm_eq_one hS]
    exact h.1
  · intro hM
    have hP : -M ∈ S := (mem_iff_norm_eq_one hS).2 (by rw [norm_neg, hM])
    obtain ⟨D, E, h⟩ := exists_setting hP
    exact ⟨-M, D, E, h, by rw [midpoint_eq h, neg_neg]⟩

end Alt.Vector

end NyushiMath.Chiba.Y2025.General.Problem03
