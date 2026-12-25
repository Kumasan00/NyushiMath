module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Vector

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem02

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ベクトル m→ = (-6, 2, 5)。 -/
noncomputable def m : Space := !₂[-6, 2, 5]

/-- 原点を通り，ベクトル m→ に平行な直線 ℓ。 -/
def ℓ : Set Space := {X | ∃ t : ℝ, X = t • m}

/-- 点 A(-10, 0, 14)。 -/
noncomputable def A : Space := !₂[-10, 0, 14]

/-- 点 B(8, -1, -3)。 -/
noncomputable def B : Space := !₂[8, -1, -3]

/-- H は点 P から直線 ℓ におろした垂線と ℓ との交点：H は ℓ 上にあり，PH→ ⊥ m→。 -/
def IsFoot (P H : Space) : Prop := H ∈ ℓ ∧ inner ℝ (H - P) m = 0

/-- |m→|² = 65。 -/
theorem inner_m_m : inner ℝ m m = (65 : ℝ) := by
  rw [m, NyushiMath.vec_inner_fin_three]
  norm_num

/-- 点 P から直線 ℓ におろした垂線と ℓ との交点 H は，OH→ = s m→ とおくと PH→·m→ = 0 から
65s = OP→·m→ で定まる。 -/
theorem isFoot_iff {P H : Space} : IsFoot P H ↔ ∃ s : ℝ, H = s • m ∧ 65 * s = inner ℝ P m := by
  constructor
  · rintro ⟨⟨s, rfl⟩, h⟩
    rw [inner_sub_left, real_inner_smul_left, inner_m_m] at h
    exact ⟨s, rfl, by linarith⟩
  · rintro ⟨s, rfl, h⟩
    refine ⟨⟨s, rfl⟩, ?_⟩
    rw [inner_sub_left, real_inner_smul_left, inner_m_m]
    linarith

/-- 点 P から直線 ℓ におろした垂線と ℓ との交点がただ1つ存在する。 -/
theorem existsUnique_isFoot (P : Space) : ∃! H, IsFoot P H := by
  refine ⟨(inner ℝ P m / 65) • m, isFoot_iff.2 ⟨_, rfl, by ring⟩, fun H hH ↦ ?_⟩
  obtain ⟨s, rfl, hs⟩ := isFoot_iff.1 hH
  rw [← hs, mul_div_cancel_left₀ s (by norm_num : (65 : ℝ) ≠ 0)]

/-- 点 A からおろした垂線と ℓ との交点 C は，65s = 130 より s = 2 なので C(-12, 4, 10)。 -/
theorem foot_A {C : Space} (hC : IsFoot A C) : C = !₂[-12, 4, 10] := by
  obtain ⟨s, rfl, hs⟩ := isFoot_iff.1 hC
  rw [A, m, NyushiMath.vec_inner_fin_three] at hs
  obtain rfl : s = 2 := by linarith
  rw [m, NyushiMath.vec_smul_fin_three]
  norm_num

/-- 点 B からおろした垂線と ℓ との交点 D は，65t = -65 より t = -1 なので D(6, -2, -5)。 -/
theorem foot_B {D : Space} (hD : IsFoot B D) : D = !₂[6, -2, -5] := by
  obtain ⟨t, rfl, ht⟩ := isFoot_iff.1 hD
  rw [B, m, NyushiMath.vec_inner_fin_three] at ht
  obtain rfl : t = -1 := by linarith
  rw [m, NyushiMath.vec_smul_fin_three]
  norm_num

/-- AC→ = (-2, 4, -4)。 -/
theorem vec_AC : (!₂[-12, 4, 10] : Space) - A = !₂[-2, 4, -4] := by
  rw [A, NyushiMath.vec_sub_fin_three]
  norm_num

/-- BD→ = (-2, -1, -2)。 -/
theorem vec_BD : (!₂[6, -2, -5] : Space) - B = !₂[-2, -1, -2] := by
  rw [B, NyushiMath.vec_sub_fin_three]
  norm_num

/-- (1) C(-12, 4, 10)，D(6, -2, -5) で，|AC→| = 6，|BD→| = 3。 -/
theorem part1 {C D : Space} (hC : IsFoot A C) (hD : IsFoot B D) :
    C = !₂[-12, 4, 10] ∧ D = !₂[6, -2, -5] ∧ ‖C - A‖ = 6 ∧ ‖D - B‖ = 3 := by
  obtain rfl := foot_A hC
  obtain rfl := foot_B hD
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [vec_AC, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), NyushiMath.norm_sq_eq_fin_three]
    norm_num
  · rw [vec_BD, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), NyushiMath.norm_sq_eq_fin_three]
    norm_num

/-- AB→ = (18, -1, -17)。 -/
theorem vec_AB : B - A = !₂[18, -1, -17] := by
  rw [A, B, NyushiMath.vec_sub_fin_three]
  norm_num

/-- AD→ = (16, -2, -19)。 -/
theorem vec_AD : (!₂[6, -2, -5] : Space) - A = !₂[16, -2, -19] := by
  rw [A, NyushiMath.vec_sub_fin_three]
  norm_num

/-- AB→ = (18, -1, -17) と AC→ = (-2, 4, -4) は平行でなく，3点 A，B，C は同一直線上にない。 -/
theorem linearIndependent_AB_AC :
    LinearIndependent ℝ ![B - A, (!₂[-12, 4, 10] : Space) - A] := by
  rw [LinearIndependent.pair_iff, vec_AB, vec_AC]
  intro s t h
  have h0 := congr($h 0)
  have h1 := congr($h 1)
  simp at h0 h1
  constructor <;> linarith

/-- (2) 4点 A，B，C，D は同一平面上にない。 -/
theorem part2 {C D : Space} (hC : IsFoot A C) (hD : IsFoot B D) :
    ¬ Coplanar ℝ ({A, B, C, D} : Set Space) := by
  obtain rfl := foot_A hC
  obtain rfl := foot_B hD
  intro h
  -- AD→ = s AB→ + t AC→ とおくと，成分の連立方程式に解がない
  obtain ⟨s, t, hst⟩ := NyushiMath.exists_eq_add_of_coplanar h linearIndependent_AB_AC
  simp only [vsub_eq_sub] at hst
  rw [vec_AB, vec_AC, vec_AD, NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three] at hst
  obtain ⟨h₁, h₂, h₃⟩ := hst
  linarith

/-- (3) の線分の長さの和 AP + BP。 -/
noncomputable def distSum (P : Space) : ℝ := dist A P + dist B P

/-- (3) の対象：P が ℓ 上を動くとき，AP + BP を最小にする点 P 全体。 -/
def minimizers : Set Space := {P | P ∈ ℓ ∧ IsLeast (distSum '' ℓ) (distSum P)}

/-- 点 B' を DB'→ = (1/2) AC→ となるようにとる（AC→ と同じ向きで，DB' = BD = 3）。
D(6, -2, -5)，AC→ = (-2, 4, -4) より B'(5, 0, -7)。 -/
noncomputable def B' : Space := !₂[5, 0, -7]

/-- ℓ 上の点は tm→ = (-6t, 2t, 5t)。 -/
theorem smul_m (t : ℝ) : t • m = !₂[t * -6, t * 2, t * 5] := by
  rw [m, NyushiMath.vec_smul_fin_three]

/-- t = 0 のとき，tm→ は原点 O を表す。 -/
theorem zero_smul_m : (0 : ℝ) • m = !₂[0, 0, 0] := by
  rw [smul_m]
  simp

/-- ℓ 上の点 P に対して BP = B'P。 -/
theorem dist_B'_eq {P : Space} (hP : P ∈ ℓ) : dist B' P = dist B P := by
  obtain ⟨t, rfl⟩ := hP
  rw [smul_m, B, B', NyushiMath.vec_dist_fin_three, NyushiMath.vec_dist_fin_three]
  ring_nf

/-- AB' = 3√74。 -/
theorem dist_A_B' : dist A B' = 3 * √74 := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), NyushiMath.dist_sq_eq_fin_three, mul_pow,
    Real.sq_sqrt (by norm_num)]
  simp [A, B']
  norm_num

/-- ℓ 上の点 P が線分 AB' 上にあるなら，P は原点 O（CD を 2 : 1 に内分する点）。 -/
theorem eq_origin_of_wbtw {P : Space} (hP : P ∈ ℓ) (h : Wbtw ℝ A P B') : P = !₂[0, 0, 0] := by
  obtain ⟨t, rfl⟩ := hP
  obtain ⟨r, -, hr⟩ := h
  -- A と B' の y 座標はともに 0 なので，線分上の点の y 座標 2t も 0
  have h1 : t = 0 := by simpa [AffineMap.lineMap_apply, A, B', m] using congr($hr 1)
  rw [h1, zero_smul_m]

/-- 原点 O は ℓ 上にある。 -/
theorem origin_mem : (!₂[0, 0, 0] : Space) ∈ ℓ := ⟨0, zero_smul_m.symm⟩

/-- OA = 2√74。 -/
theorem norm_A : ‖A‖ = 2 * √74 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), NyushiMath.norm_sq_eq_fin_three, mul_pow,
    Real.sq_sqrt (by norm_num)]
  simp [A]
  norm_num

/-- OB = √74。 -/
theorem norm_B : ‖B‖ = √74 := by
  rw [NyushiMath.norm_eq_fin_three]
  simp [B]
  norm_num

/-- P = O のとき AP + BP = 2√74 + √74 = 3√74。 -/
theorem distSum_origin : distSum !₂[0, 0, 0] = 3 * √74 := by
  rw [distSum, ← zero_smul_m, zero_smul, dist_zero_right, dist_zero_right, norm_A, norm_B]
  ring

/-- ℓ 上でつねに AP + BP ≧ 3√74 であり，等号が成り立つのが P = O のときに限るなら，最小値は 3√74 で，
そのときの点 P は O だけである。 -/
theorem isLeast_and_minimizers_eq (hle : ∀ P ∈ ℓ, 3 * √74 ≤ distSum P)
    (heq : ∀ P ∈ ℓ, distSum P = 3 * √74 → P = !₂[0, 0, 0]) :
    IsLeast (distSum '' ℓ) (3 * √74) ∧ minimizers = {!₂[0, 0, 0]} := by
  have hmin : IsLeast (distSum '' ℓ) (3 * √74) :=
    ⟨⟨_, origin_mem, distSum_origin⟩, by rintro _ ⟨P, hP, rfl⟩; exact hle P hP⟩
  refine ⟨hmin, Set.ext fun P ↦ ⟨fun ⟨hP, h⟩ ↦ heq P hP (h.unique hmin), ?_⟩⟩
  rintro rfl
  exact ⟨origin_mem, distSum_origin ▸ hmin⟩

/-- (3) AP + BP の最小値は 3√74 で，そのときの点 P は (0, 0, 0) だけである。 -/
theorem part3 : IsLeast (distSum '' ℓ) (3 * √74) ∧ minimizers = {!₂[0, 0, 0]} := by
  -- AP + BP = AP + B'P ≧ AB'（等号は P が線分 AB' 上にあるとき）
  refine isLeast_and_minimizers_eq (fun P hP ↦ ?_) (fun P hP h ↦ eq_origin_of_wbtw hP ?_)
  · rw [distSum, ← dist_B'_eq hP, ← dist_A_B', dist_comm B']
    exact dist_triangle A P B'
  · rw [distSum, ← dist_B'_eq hP, ← dist_A_B', dist_comm B'] at h
    exact dist_add_dist_eq_iff.1 h

namespace Alt.Orthogonal

/-- C，D は ℓ 上の異なる2点で，CD→ = -3m→。 -/
theorem vec_CD : (!₂[6, -2, -5] : Space) - !₂[-12, 4, 10] = (-3 : ℝ) • m := by
  rw [smul_m, NyushiMath.vec_sub_fin_three]
  norm_num

/-- BD→ = x AC→ となる実数 x は存在しない。 -/
theorem not_parallel (x : ℝ) :
    (!₂[6, -2, -5] : Space) - B ≠ x • (!₂[-12, 4, 10] - A) := by
  rw [vec_AC, vec_BD, NyushiMath.vec_smul_fin_three, Ne, NyushiMath.vec_eq_iff_fin_three]
  rintro ⟨h₁, h₂, -⟩
  linarith

/-- (2) 別解（垂直条件）：4点 A，B，C，D は同一平面上にない。同一平面上にあれば
BD→ = x AC→ + y m→ とおけるが，m→ との内積から y = 0 となり，BD→ ∥ AC→ となって矛盾する。 -/
theorem part2 {C D : Space} (hC : IsFoot A C) (hD : IsFoot B D) :
    ¬ Coplanar ℝ ({A, B, C, D} : Set Space) := by
  have hCm := hC.2
  have hDm := hD.2
  obtain rfl := foot_A hC
  obtain rfl := foot_B hD
  intro h
  rw [show ({A, B, !₂[-12, 4, 10], !₂[6, -2, -5]} : Set Space) =
    {!₂[-12, 4, 10], A, !₂[6, -2, -5], B} by ext; simp; tauto] at h
  -- AC→ ⊥ m→ なので，CA→ と CD→ は1次独立
  have hi : LinearIndependent ℝ
      ![A - (!₂[-12, 4, 10] : Space), !₂[6, -2, -5] - !₂[-12, 4, 10]] := by
    have hAC : A - (!₂[-12, 4, 10] : Space) ≠ 0 := by
      rw [← neg_sub, vec_AC, neg_ne_zero]
      intro h0
      simpa using congr($h0 0)
    have hCD : (-3 : ℝ) • m ≠ 0 :=
      smul_ne_zero (by norm_num) (inner_self_ne_zero (𝕜 := ℝ).1 (by rw [inner_m_m]; norm_num))
    have h0 : inner ℝ (A - (!₂[-12, 4, 10] : Space)) ((-3 : ℝ) • m) = 0 := by
      rw [← neg_sub, inner_neg_left, real_inner_smul_right, hCm]
      norm_num
    rw [vec_CD]
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  obtain ⟨s, u, hsu⟩ := NyushiMath.exists_eq_add_of_coplanar h hi
  simp only [vsub_eq_sub] at hsu
  -- BD→ = s AC→ + 3(u - 1) m→
  have hBD : (!₂[6, -2, -5] : Space) - B = s • (!₂[-12, 4, 10] - A) + (3 * (u - 1)) • m := by
    have := vec_CD
    linear_combination (norm := module) (1 - u) • this - hsu
  have hy : 3 * (u - 1) = 0 := by
    rw [hBD, inner_add_left, real_inner_smul_left, real_inner_smul_left, hCm, inner_m_m] at hDm
    linarith
  rw [hy, zero_smul, add_zero] at hBD
  exact not_parallel s hBD

end Alt.Orthogonal

namespace Alt.Determinant

/-- (2) 別解（行列式）：4点 A，B，C，D は同一平面上にない。AB→，AC→，AD→ を並べた行列式が 0 でない。 -/
theorem part2 {C D : Space} (hC : IsFoot A C) (hD : IsFoot B D) :
    ¬ Coplanar ℝ ({A, B, C, D} : Set Space) := by
  obtain rfl := foot_A hC
  obtain rfl := foot_B hD
  rw [NyushiMath.not_coplanar_iff_linearIndependent]
  simp only [vsub_eq_sub]
  rw [vec_AB, vec_AC, vec_AD]
  have hdet : (!![18, -1, -17; -2, 4, -4; 16, -2, -19] : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp
    norm_num
  have h := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  refine LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ?_
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Alt.Determinant

namespace Alt.CauchySchwarz

/-- AP→·AO→ ≦ AP·AO より，P = tm→ のとき 148 - 65t ≦ √74 AP。 -/
theorem le_dist_A (t : ℝ) : 148 - 65 * t ≤ √74 * dist A (t • m) := by
  have h := real_inner_le_norm (A - t • m) A
  rw [← dist_eq_norm, norm_A, smul_m, A, NyushiMath.vec_sub_fin_three,
    NyushiMath.vec_inner_fin_three] at h
  rw [smul_m, A]
  linarith

/-- BP→·BO→ ≦ BP·BO より，P = tm→ のとき 74 + 65t ≦ √74 BP。 -/
theorem le_dist_B (t : ℝ) : 74 + 65 * t ≤ √74 * dist B (t • m) := by
  have h := real_inner_le_norm (B - t • m) B
  rw [← dist_eq_norm, norm_B, smul_m, B, NyushiMath.vec_sub_fin_three,
    NyushiMath.vec_inner_fin_three] at h
  rw [smul_m, B]
  linarith

/-- AP→·AO→ ≦ AP·AO の等号は AP→ と AO→ が同じ向きのときに成り立ち，P = tm→ では t = 0 に限る。 -/
theorem eq_zero_of_eq {t : ℝ} (h : √74 * dist A (t • m) = 148 - 65 * t) : t = 0 := by
  have h' : inner ℝ (A - t • m) A = ‖A - t • m‖ * ‖A‖ := by
    rw [← dist_eq_norm, norm_A,
      show dist A (t • m) * (2 * √74) = 2 * (√74 * dist A (t • m)) by ring, h, smul_m, A,
      NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  -- |AO→| AP→ = |AP→| AO→ の y 成分を比べる
  have h1 := congr($(inner_eq_norm_mul_iff_real.1 h') 1)
  rw [norm_A] at h1
  simpa [A, m] using h1

/-- (3) 別解（内積と大きさの不等式）：AP + BP の最小値は 3√74 で，そのときの点 P は (0, 0, 0)
だけである。AP→·AO→ ≦ AP·AO と BP→·BO→ ≦ BP·BO を加えると t が消える。 -/
theorem part3 : IsLeast (distSum '' ℓ) (3 * √74) ∧ minimizers = {!₂[0, 0, 0]} := by
  have h74 : 0 < √74 := Real.sqrt_pos.2 (by norm_num)
  have hsq : √74 * √74 = 74 := Real.mul_self_sqrt (by norm_num)
  refine isLeast_and_minimizers_eq ?_ ?_
  · rintro _ ⟨t, rfl⟩
    refine le_of_mul_le_mul_left ?_ h74
    rw [distSum]
    linarith [le_dist_A t, le_dist_B t]
  · rintro _ ⟨t, rfl⟩ h
    have h' : √74 * dist A (t • m) + √74 * dist B (t • m) = 222 := by
      rw [← mul_add, ← distSum, h]
      linarith
    rw [eq_zero_of_eq (le_antisymm (by linarith [le_dist_B t]) (le_dist_A t)), zero_smul_m]

end Alt.CauchySchwarz

namespace Alt.Derivative

/-- P = tm→ のとき AP + BP = √(65(t - 2)² + 36) + √(65(t + 1)² + 9)。 -/
theorem distSum_smul (t : ℝ) :
    distSum (t • m) = √(65 * (t - 2) ^ 2 + 36) + √(65 * (t + 1) ^ 2 + 9) := by
  rw [distSum, smul_m, A, B, NyushiMath.vec_dist_fin_three, NyushiMath.vec_dist_fin_three]
  ring_nf

/-- c > 0 のとき，√(65(t - a)² + c) の導関数は 65(t - a)/√(65(t - a)² + c)。 -/
theorem hasDerivAt_sqrt {c : ℝ} (hc : 0 < c) (a t : ℝ) :
    HasDerivAt (fun t ↦ √(65 * (t - a) ^ 2 + c))
      (65 * (t - a) / √(65 * (t - a) ^ 2 + c)) t := by
  have hpos : 0 < 65 * (t - a) ^ 2 + c := by positivity
  have h : HasDerivAt (fun t ↦ 65 * (t - a) ^ 2 + c) (2 * (65 * (t - a))) t := by
    convert (((hasDerivAt_id' t).sub_const a).fun_pow 2).const_mul 65 |>.add_const c using 1
    push_cast
    ring
  convert h.sqrt hpos.ne' using 1
  rw [mul_div_mul_left _ _ two_ne_zero]

/-- f(t) = AP + BP（P = tm→）の導関数は
f'(t) = 65(t - 2)/√(65(t - 2)² + 36) + 65(t + 1)/√(65(t + 1)² + 9)。 -/
theorem hasDerivAt_distSum (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ distSum (t • m))
      (65 * (t - 2) / √(65 * (t - 2) ^ 2 + 36) + 65 * (t + 1) / √(65 * (t + 1) ^ 2 + 9)) t := by
  simp only [distSum_smul]
  have h := (hasDerivAt_sqrt (by norm_num : (0 : ℝ) < 36) 2 t).fun_add
    (hasDerivAt_sqrt (by norm_num : (0 : ℝ) < 9) (-1) t)
  simpa only [sub_neg_eq_add] using h

/-- t < 0 のとき f'(t) < 0。-1 < t < 0 では，(t + 1)/√(65(t + 1)² + 9) < (2 - t)/√(65(t - 2)² + 36)
を，分母を払って2乗した 4(t + 1)² < (2 - t)² から示す。 -/
theorem deriv_neg {t : ℝ} (ht : t < 0) :
    65 * (t - 2) / √(65 * (t - 2) ^ 2 + 36) + 65 * (t + 1) / √(65 * (t + 1) ^ 2 + 9) < 0 := by
  have h₁ : 0 < √(65 * (t - 2) ^ 2 + 36) := Real.sqrt_pos.2 (by positivity)
  have h₂ : 0 < √(65 * (t + 1) ^ 2 + 9) := Real.sqrt_pos.2 (by positivity)
  rw [div_add_div _ _ h₁.ne' h₂.ne']
  refine div_neg_of_neg_of_pos ?_ (mul_pos h₁ h₂)
  rcases le_or_gt t (-1) with h | h
  · nlinarith [mul_pos (by linarith : 0 < 2 - t) h₂, mul_nonneg h₁.le (by linarith : 0 ≤ -(t + 1))]
  · have key : (t + 1) * √(65 * (t - 2) ^ 2 + 36) < (2 - t) * √(65 * (t + 1) ^ 2 + 9) := by
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) h₂.le) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    linarith

/-- t > 0 のとき f'(t) > 0。0 < t < 2 では，(2 - t)/√(65(t - 2)² + 36) < (t + 1)/√(65(t + 1)² + 9)
を，分母を払って2乗した (2 - t)² < 4(t + 1)² から示す。 -/
theorem deriv_pos {t : ℝ} (ht : 0 < t) :
    0 < 65 * (t - 2) / √(65 * (t - 2) ^ 2 + 36) + 65 * (t + 1) / √(65 * (t + 1) ^ 2 + 9) := by
  have h₁ : 0 < √(65 * (t - 2) ^ 2 + 36) := Real.sqrt_pos.2 (by positivity)
  have h₂ : 0 < √(65 * (t + 1) ^ 2 + 9) := Real.sqrt_pos.2 (by positivity)
  rw [div_add_div _ _ h₁.ne' h₂.ne']
  refine div_pos ?_ (mul_pos h₁ h₂)
  rcases le_or_gt 2 t with h | h
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t - 2) h₂.le, mul_pos h₁ (by linarith : 0 < t + 1)]
  · have key : (2 - t) * √(65 * (t + 1) ^ 2 + 9) < (t + 1) * √(65 * (t - 2) ^ 2 + 36) := by
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) h₁.le) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    linarith

/-- 増減表から，t ≠ 0 のとき f(t) > f(0) = 3√74。 -/
theorem lt_distSum {t : ℝ} (ht : t ≠ 0) : 3 * √74 < distSum (t • m) := by
  have hcont : Continuous fun t : ℝ ↦ distSum (t • m) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_distSum t).continuousAt
  have h₁ : StrictAntiOn (fun t : ℝ ↦ distSum (t • m)) (Set.Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) hcont.continuousOn fun t ht ↦ by
      rw [interior_Iic] at ht
      rw [(hasDerivAt_distSum t).deriv]
      exact deriv_neg ht
  have h₂ : StrictMonoOn (fun t : ℝ ↦ distSum (t • m)) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hasDerivAt_distSum t).deriv]
      exact deriv_pos ht
  rw [← distSum_origin, ← zero_smul_m]
  exact NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.univ) (by simpa using h₁)
    (by simpa using h₂) (Set.mem_univ 0) (Set.mem_univ t) ht

/-- (3) 別解（微分）：AP + BP の最小値は 3√74 で，そのときの点 P は (0, 0, 0) だけである。
P = tm→ とおき，AP + BP を t の関数とみて増減を調べる。 -/
theorem part3 : IsLeast (distSum '' ℓ) (3 * √74) ∧ minimizers = {!₂[0, 0, 0]} := by
  refine isLeast_and_minimizers_eq ?_ ?_
  · rintro _ ⟨t, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht
    · rw [zero_smul_m, distSum_origin]
    · exact (lt_distSum ht).le
  · rintro _ ⟨t, rfl⟩ h
    rcases eq_or_ne t 0 with rfl | ht
    · exact zero_smul_m
    · exact absurd h (lt_distSum ht).ne'

end Alt.Derivative

end NyushiMath.OMPU.Y2025.Medicine.Problem02
