module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Sphere

/-!
# 九州大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem01

open EuclideanGeometry MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0)，A(4, 0)，B(0, 3)。 -/
noncomputable def O : Plane := !₂[0, 0]
@[inherit_doc O] noncomputable def A : Plane := !₂[4, 0]
@[inherit_doc O] noncomputable def B : Plane := !₂[0, 3]

/-- x 軸：点 (0, 0) と (1, 0) を通る直線。 -/
noncomputable def xAxis : AffineSubspace ℝ Plane := line[ℝ, !₂[0, 0], !₂[1, 0]]

/-- y 軸：点 (0, 0) と (0, 1) を通る直線。 -/
noncomputable def yAxis : AffineSubspace ℝ Plane := line[ℝ, !₂[0, 0], !₂[0, 1]]

/-- 円 C₁ の条件：直線 AB と x 軸および y 軸に接し，中心は直線 AB に関して点 O と反対側にある。 -/
def IsC₁ (C₁ : Sphere Plane) : Prop :=
  ((line[ℝ, A, B] : Set Plane) ∩ C₁).encard = 1 ∧ ((xAxis : Set Plane) ∩ C₁).encard = 1 ∧
    ((yAxis : Set Plane) ∩ C₁).encard = 1 ∧ line[ℝ, A, B].SOppSide O C₁.center

/-- 座標平面の2点の距離の2乗は，座標の差の2乗の和。 -/
theorem dist_sq_eq (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- A ≠ B。 -/
theorem A_ne_B : A ≠ B := by
  intro h
  have := congrArg (· 0) h
  simp [A, B] at this

/-- 直線 AB の方程式は 3x + 4y - 12 = 0。 -/
theorem mem_lineAB_iff {X : Plane} : X ∈ line[ℝ, A, B] ↔ 3 * X 0 + 4 * X 1 - 12 = 0 := by
  rw [← SetLike.mem_coe, NyushiMath.coe_affineSpan_pair_eq A_ne_B, Set.mem_ofPred_eq]
  simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-- 円が直線 AB，x 軸，y 軸に接するので，中心 (p, q) とこれらの直線の距離が半径 r に等しい：
|3p + 4q - 12|/5 = r，|q| = r，|p| = r。 -/
theorem abs_eq_radius {C₁ : Sphere Plane} (hAB : ((line[ℝ, A, B] : Set Plane) ∩ C₁).encard = 1)
    (hx : ((xAxis : Set Plane) ∩ C₁).encard = 1) (hy : ((yAxis : Set Plane) ∩ C₁).encard = 1) :
    |3 * C₁.center 0 + 4 * C₁.center 1 - 12| = 5 * C₁.radius ∧ |C₁.center 1| = C₁.radius ∧
      |C₁.center 0| = C₁.radius := by
  have h₀₁ : (!₂[0, 0] : Plane) ≠ !₂[1, 0] := by
    intro h
    have := congrArg (· 0) h
    simp at this
  have h₀₂ : (!₂[0, 0] : Plane) ≠ !₂[0, 1] := by
    intro h
    have := congrArg (· 1) h
    simp at this
  rw [NyushiMath.encard_inter_affineSpan_pair_eq_one_iff C₁ A_ne_B] at hAB
  rw [xAxis, NyushiMath.encard_inter_affineSpan_pair_eq_one_iff C₁ h₀₁] at hx
  rw [yAxis, NyushiMath.encard_inter_affineSpan_pair_eq_one_iff C₁ h₀₂] at hy
  simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hAB hx hy
  norm_num at hAB hx hy
  rw [show 3 * (C₁.center 0 - 4) + 4 * C₁.center 1 = 3 * C₁.center 0 + 4 * C₁.center 1 - 12 by
    ring] at hAB
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · exact hx
  · exact hy

/-- 点 X が直線 AB に関して原点 O と反対側にある（直線上にない）ならば，3X₀ + 4X₁ - 12 > 0
（O では 3·0 + 4·0 - 12 < 0 なので，反対側では正）。 -/
theorem pos_of_sOppSide {X : Plane} (h : line[ℝ, A, B].SOppSide O X) :
    0 < 3 * X 0 + 4 * X 1 - 12 := by
  obtain ⟨⟨p₁, hp₁, p₂, hp₂, hray⟩, hO, hX⟩ := h
  rw [mem_lineAB_iff] at hp₁ hp₂ hX
  rcases hray with h0 | h0 | ⟨a, b, ha, hb, hab⟩
  · exact absurd (by rw [vsub_eq_zero_iff_eq.1 h0]; exact (mem_lineAB_iff).2 hp₁) hO
  · exact absurd (by rw [← vsub_eq_zero_iff_eq.1 h0]; exact hp₂) hX
  · have h0 := congrArg (· 0) hab
    have h1 := congrArg (· 1) hab
    simp only [O, Fin.isValue, vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] at h0 h1
    have key : b * (3 * X 0 + 4 * X 1 - 12) = 12 * a := by
      linear_combination 3 * h0 + 4 * h1 + a * hp₁ + b * hp₂
    have : 0 < b * (3 * X 0 + 4 * X 1 - 12) := by rw [key]; positivity
    exact pos_of_mul_pos_right this hb.le

/-- (1) の解答：中心を (p, q)，半径を r とすると |p| = |q| = r，中心は直線 AB に関して O と
反対側にあるので 3p + 4q - 12 = 5r。p，q の符号で場合を分けると p = q = r = 6 のときだけ
成り立つ。 -/
theorem center_radius {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) :
    C₁.center = !₂[6, 6] ∧ C₁.radius = 6 := by
  obtain ⟨hAB, hx, hy, hO⟩ := hC₁
  obtain ⟨h₁, h₂, h₃⟩ := abs_eq_radius hAB hx hy
  have hpos := pos_of_sOppSide hO
  rw [abs_of_pos hpos] at h₁
  obtain ⟨hc₀, hc₁, hr⟩ : C₁.center 0 = 6 ∧ C₁.center 1 = 6 ∧ C₁.radius = 6 := by
    rcases abs_cases (C₁.center 0) with ⟨e₀, s₀⟩ | ⟨e₀, s₀⟩ <;>
      rcases abs_cases (C₁.center 1) with ⟨e₁, s₁⟩ | ⟨e₁, s₁⟩ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨?_, hr⟩
  ext i
  fin_cases i
  · simpa using hc₀
  · simpa using hc₁

/-- 円 C₁ の方程式は (x - 6)² + (y - 6)² = 36。 -/
theorem coe_eq {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) :
    (C₁ : Set Plane) = {X | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} := by
  obtain ⟨hc, hr⟩ := center_radius hC₁
  ext X
  rw [hc, hr, NyushiMath.mem_sphere_iff_fin_two (by norm_num)]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_ofPred_eq]
  norm_num

/-- 条件を満たす円 C₁ が存在する（中心 (6, 6)，半径 6 の円）。 -/
theorem exists_isC₁ : ∃ C₁ : Sphere Plane, IsC₁ C₁ := by
  have h₀₁ : (!₂[0, 0] : Plane) ≠ !₂[1, 0] := by
    intro h
    have := congrArg (· 0) h
    simp at this
  have h₀₂ : (!₂[0, 0] : Plane) ≠ !₂[0, 1] := by
    intro h
    have := congrArg (· 1) h
    simp at this
  refine ⟨⟨!₂[6, 6], 6⟩, ?_, ?_, ?_, ?_⟩
  · rw [NyushiMath.encard_inter_affineSpan_pair_eq_one_iff _ A_ne_B]
    simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · rw [xAxis, NyushiMath.encard_inter_affineSpan_pair_eq_one_iff _ h₀₁]
    norm_num
  · rw [yAxis, NyushiMath.encard_inter_affineSpan_pair_eq_one_iff _ h₀₂]
    norm_num
  · -- O と (6, 6) を結ぶ線分上の点 (12/7, 12/7) が直線 AB 上にある
    refine Sbtw.sOppSide_of_notMem_of_mem (y := AffineMap.lineMap O !₂[6, 6] (2 / 7 : ℝ))
      ?_ ?_ ?_
    · rw [sbtw_lineMap_iff]
      refine ⟨?_, by norm_num, by norm_num⟩
      intro h
      have := congrArg (· 0) h
      simp [O] at this
    · rw [mem_lineAB_iff]
      simp [O]
    · rw [mem_lineAB_iff]
      simp only [AffineMap.lineMap_apply_module, O, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      norm_num

/-- 円 C₁ と直線 AB との接点 P が存在する。 -/
theorem exists_P {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) :
    ∃ P, (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P} :=
  Set.encard_eq_one.mp hC₁.1

/-- 円 C₁ 上に PQ = 12 となる点 Q が存在する（PQ は直径）。 -/
theorem exists_Q {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P : Plane}
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) : ∃ Q ∈ C₁, dist P Q = 12 := by
  -- P と中心 (6, 6) に関して対称な点 (12 - x, 12 - y) をとる
  have hc := coe_eq hC₁
  have hPc : P ∈ (C₁ : Set Plane) := (Set.singleton_subset_iff.mp hP.ge).2
  rw [hc, Set.mem_ofPred_eq] at hPc
  refine ⟨!₂[12 - P 0, 12 - P 1], ?_, ?_⟩
  · rw [← Sphere.mem_coe, hc, Set.mem_ofPred_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hPc
  · rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_sq_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination 4 * hPc

/-- (2) の解答：接点 P は中心 (6, 6) から直線 AB に下ろした垂線の足なので，ベクトル (P - 中心) は
直線 AB の方向 (-4, 3) に垂直：-4(x - 6) + 3(y - 6) = 0。 -/
theorem perp_AB {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P : Plane}
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) : -4 * (P 0 - 6) + 3 * (P 1 - 6) = 0 := by
  -- 接線は接点を通る半径に垂直
  replace hP := (NyushiMath.inter_sphere_eq_singleton_iff _ _ _).mp hP
  have hA := hP.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
  have hB := hP.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ A B)
  rw [(center_radius hC₁).1] at hA hB
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, A, B] at hA hB
  linear_combination hB - hA

/-- (2) の解答：垂線 -4(x - 6) + 3(y - 6) = 0 と直線 AB: 3x + 4y - 12 = 0 の交点として
P(12/5, 6/5)。 -/
theorem eq_P {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P : Plane}
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) : P = !₂[12 / 5, 6 / 5] := by
  have h₁ := perp_AB hC₁ hP
  have h₂ := mem_lineAB_iff.1 (Set.singleton_subset_iff.mp hP.ge).1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linarith
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith

/-- (3) の解答：半径 6 の円で長さ 12 の弦は直径なので，PQ の中点は中心 (6, 6)。 -/
theorem add_eq_twelve {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P Q : Plane} (hP : P ∈ C₁)
    (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) : P 0 + Q 0 = 12 ∧ P 1 + Q 1 = 12 := by
  have hc := coe_eq hC₁
  have hP' : P ∈ (C₁ : Set Plane) := Sphere.mem_coe.2 hP
  have hQ' : Q ∈ (C₁ : Set Plane) := Sphere.mem_coe.2 hQ
  rw [hc, Set.mem_ofPred_eq] at hP' hQ'
  have hd := dist_sq_eq P Q
  rw [hPQ] at hd
  -- |(P - 中心) + (Q - 中心)|² = 2·36 + 2·36 - 12² = 0
  have h : (P 0 + Q 0 - 12) ^ 2 + (P 1 + Q 1 - 12) ^ 2 = 0 := by
    linear_combination 2 * hP' + 2 * hQ' + hd
  obtain ⟨h₀, h₁⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
  constructor
  · linarith [pow_eq_zero_iff two_ne_zero |>.1 h₀]
  · linarith [pow_eq_zero_iff two_ne_zero |>.1 h₁]

/-- (3) の解答：Q は中心 (6, 6) に関して P(12/5, 6/5) と対称な点 (48/5, 54/5)。 -/
theorem eq_Q {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P Q : Plane}
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) :
    Q = !₂[48 / 5, 54 / 5] := by
  obtain ⟨h₀, h₁⟩ := add_eq_twelve hC₁ (Set.singleton_subset_iff.mp hP.ge).2 hQ hPQ
  rw [eq_P hC₁ hP] at h₀ h₁
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h₀ h₁
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linarith
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith

/-- 放物線 C₂: y = a(x - s)² + t。 -/
def C₂ (a s t : ℝ) : Set Plane := {X | X 1 = a * (X 0 - s) ^ 2 + t}

/-- 円 C₁ と放物線 C₂ で囲まれた領域：平面から C₁ と C₂ を除いた集合の連結成分のうち，有界なものの閉包全体
（囲まれた領域は境界を含む）。 -/
def parts (C₁ : Sphere Plane) (a s t : ℝ) : Set (Set Plane) :=
  {U | ∃ p ∈ ((C₁ : Set Plane) ∪ C₂ a s t)ᶜ,
    Bornology.IsBounded (connectedComponentIn ((C₁ : Set Plane) ∪ C₂ a s t)ᶜ p) ∧
      U = closure (connectedComponentIn ((C₁ : Set Plane) ∪ C₂ a s t)ᶜ p)}

/-- 放物線 C₂（s，t は Q の x 座標，y 座標）が点 P を通るような定数 a が存在する。 -/
theorem exists_a {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P Q : Plane}
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) :
    ∃ a, P ∈ C₂ a (Q 0) (Q 1) := by
  refine ⟨-5 / 27, ?_⟩
  rw [eq_P hC₁ hP, eq_Q hC₁ hP hQ hPQ]
  simp only [C₂, Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- (1) 円 C₁ の方程式は (x - 6)² + (y - 6)² = 36。 -/
theorem part1 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) :
    (C₁ : Set Plane) = {X | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} := by
  exact coe_eq hC₁

/-- (2) 円 C₁ と直線 AB との接点は P(12/5, 6/5)。 -/
theorem part2 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) (P : Plane)
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) : P = !₂[12 / 5, 6 / 5] := by
  exact eq_P hC₁ hP

/-- (3) 円 C₁ 上の PQ = 12 となる点は Q(48/5, 54/5)。 -/
theorem part3 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) (P Q : Plane)
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) :
    Q = !₂[48 / 5, 54 / 5] := by
  exact eq_Q hC₁ hP hQ hPQ

/-! ### (4)

a = -5/27 のとき放物線 C₂ は y = f(x)，f(x) = -(5/27)(x - 48/5)² + 54/5。以下の docstring では
この f を使う。 -/

/-- (4) の解答：放物線 y = a(x - 48/5)² + 54/5 が P(12/5, 6/5) を通るので a = -5/27。 -/
theorem eq_a {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P Q : Plane}
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) {a : ℝ}
    (ha : P ∈ C₂ a (Q 0) (Q 1)) : a = -5 / 27 := by
  rw [eq_P hC₁ hP, eq_Q hC₁ hP hQ hPQ] at ha
  simp only [C₂, Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at ha
  linarith

/-- 放物線 C₂ と直径 PQ（直線 y = 4x/3 - 2）の高さの差は，P，Q の x 座標で 0 になる2次式：
f(x) - (4x/3 - 2) = -(5/27)(x - 12/5)(x - 48/5)。 -/
theorem sub_line (x : ℝ) :
    -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - (4 / 3 * x - 2) =
      -5 / 27 * (x - 12 / 5) * (x - 48 / 5) := by
  ring

/-- 放物線上の点 (x, f(x)) で円の方程式の左辺から 36 を引いた値の因数分解：
(x - 6)² + (f(x) - 6)² - 36 = (25/729)(x - 12/5)(x - 48/5){(x - 66/5)² + 81/5}。 -/
theorem circle_sub_on_parabola (x : ℝ) :
    (x - 6) ^ 2 + (-5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - 6) ^ 2 - 36 =
      25 / 729 * (x - 12 / 5) * (x - 48 / 5) * ((x - 66 / 5) ^ 2 + 81 / 5) := by
  ring

/-- 交点は P，Q だけ：12/5 < x < 48/5 では放物線上の点 (x, f(x)) は円の内部にある。 -/
theorem parabola_lt_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (12 / 5) (48 / 5)) :
    (x - 6) ^ 2 + (-5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - 6) ^ 2 < 36 := by
  have h := circle_sub_on_parabola x
  have : 25 / 729 * (x - 12 / 5) * (x - 48 / 5) * ((x - 66 / 5) ^ 2 + 81 / 5) < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by nlinarith [hx.1]) (by linarith [hx.2])) (by positivity)
  linarith

/-- 交点は P，Q だけ：x ≤ 12/5 または 48/5 ≤ x では放物線上の点 (x, f(x)) は円の周上または外部に
ある。 -/
theorem le_parabola_of_notMem_Ioo {x : ℝ} (hx : x ≤ 12 / 5 ∨ 48 / 5 ≤ x) :
    36 ≤ (x - 6) ^ 2 + (-5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - 6) ^ 2 := by
  have h := circle_sub_on_parabola x
  have : 0 ≤ 25 / 729 * (x - 12 / 5) * (x - 48 / 5) * ((x - 66 / 5) ^ 2 + 81 / 5) := by
    rcases hx with hx | hx
    · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (by positivity)
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-- 円の内部の点 (x, y) で 48/5 ≤ x ならば，y < f(x)（その範囲で放物線は円の上方の外部にある）。 -/
theorem lt_parabola_of_ge {x y : ℝ} (hd : (x - 6) ^ 2 + (y - 6) ^ 2 < 36) (hx : 48 / 5 ≤ x) :
    y < -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 := by
  have h := le_parabola_of_notMem_Ioo (Or.inr hx)
  have hx12 : x < 12 := by nlinarith
  have hf : 0 ≤ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - 6 := by nlinarith
  nlinarith

/-- 円の周上または内部の点 (x, y) で 48/5 < x ならば，y < f(x)。 -/
theorem lt_parabola_of_gt {x y : ℝ} (hd : (x - 6) ^ 2 + (y - 6) ^ 2 ≤ 36) (hx : 48 / 5 < x) :
    y < -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 := by
  have h := circle_sub_on_parabola x
  have hpos : 0 < 25 / 729 * (x - 12 / 5) * (x - 48 / 5) * ((x - 66 / 5) ^ 2 + 81 / 5) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hx12 : x ≤ 12 := by nlinarith
  have hf : 0 ≤ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - 6 := by nlinarith
  nlinarith

/-- 円の周上または内部の点 (x, y) が直径 PQ（直線 y = 4x/3 - 2）上または下側にあれば 12/5 ≤ x
（下側の半円は P より左に出ない）。 -/
theorem ge_of_le_line {x y : ℝ} (hd : (x - 6) ^ 2 + (y - 6) ^ 2 ≤ 36)
    (hy : y ≤ 4 / 3 * x - 2) : 12 / 5 ≤ x := by
  by_contra hx
  have hx' : x < 12 / 5 := not_le.1 hx
  nlinarith

/-- c より小さい2数の重み a，b（a, b ≥ 0，a + b = 1）の平均も c より小さい。 -/
theorem combo_lt {u v c a b : ℝ} (hu : u < c) (hv : v < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * u + b * v < c := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    linarith
  · have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_pos ha' (sub_pos.2 hu), mul_nonneg hb (sub_nonneg.2 hv.le)]

/-- 放物線 y = f(x) は上に凸：a, b ≥ 0，a + b = 1 のとき，y₁ < f(x₁)，y₂ < f(x₂) ならば
ay₁ + by₂ < f(ax₁ + bx₂)（f(ax₁ + bx₂) - {af(x₁) + bf(x₂)} = (5/27)ab(x₁ - x₂)² ≥ 0）。 -/
theorem lt_parabola_combo {x₁ y₁ x₂ y₂ a b : ℝ} (h₁ : y₁ < -5 / 27 * (x₁ - 48 / 5) ^ 2 + 54 / 5)
    (h₂ : y₂ < -5 / 27 * (x₂ - 48 / 5) ^ 2 + 54 / 5) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * y₁ + b * y₂ < -5 / 27 * (a * x₁ + b * x₂ - 48 / 5) ^ 2 + 54 / 5 := by
  have hf : -5 / 27 * (a * x₁ + b * x₂ - 48 / 5) ^ 2 + 54 / 5 =
      a * (-5 / 27 * (x₁ - 48 / 5) ^ 2 + 54 / 5) + b * (-5 / 27 * (x₂ - 48 / 5) ^ 2 + 54 / 5) +
        5 / 27 * a * b * (x₁ - x₂) ^ 2 := by
    rw [show b = 1 - a by linarith]
    ring
  have := combo_lt (sub_neg.2 h₁) (sub_neg.2 h₂) ha hb hab
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ - x₂))]

/-- 円の内部：a, b ≥ 0，a + b = 1 のとき，(x₁, y₁)，(x₂, y₂) が円 (x - 6)² + (y - 6)² < 36 の
内部にあれば (ax₁ + bx₂, ay₁ + by₂) も内部にある。 -/
theorem disk_combo {x₁ y₁ x₂ y₂ a b : ℝ} (h₁ : (x₁ - 6) ^ 2 + (y₁ - 6) ^ 2 < 36)
    (h₂ : (x₂ - 6) ^ 2 + (y₂ - 6) ^ 2 < 36) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x₁ + b * x₂ - 6) ^ 2 + (a * y₁ + b * y₂ - 6) ^ 2 < 36 := by
  have hq : (a * x₁ + b * x₂ - 6) ^ 2 + (a * y₁ + b * y₂ - 6) ^ 2 =
      a * ((x₁ - 6) ^ 2 + (y₁ - 6) ^ 2) + b * ((x₂ - 6) ^ 2 + (y₂ - 6) ^ 2) -
        a * b * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    rw [show b = 1 - a by linarith]
    ring
  have := combo_lt h₁ h₂ ha hb hab
  nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x₁ - x₂)) (sq_nonneg (y₁ - y₂)))]

/-- 円の内部で放物線より下の部分は凸（円の内部も，上に凸な放物線の下側も凸）なので連結。 -/
theorem isPreconnected_lower :
    IsPreconnected {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      X 1 < -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5} := by
  refine Convex.isPreconnected ?_
  rintro X ⟨hX₁, hX₂⟩ Y ⟨hY₁, hY₂⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨disk_combo hX₁ hY₁ ha hb hab, lt_parabola_combo hX₂ hY₂ ha hb hab⟩

/-- 円の内部で放物線より上の部分は，連続な2曲線 y = max(f(x), 6 - √(36 - (x - 6)²)) と
y = 6 + √(36 - (x - 6)²)（円の下半分と上半分）で挟まれた 0 < x < 48/5 の部分。 -/
theorem upper_eq :
    {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 < X 1} =
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ''
      regionBetween (fun x ↦ max (-5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5) (6 - √(36 - (x - 6) ^ 2)))
        (fun x ↦ 6 + √(36 - (x - 6) ^ 2)) (Set.Ioo 0 (48 / 5)) := by
  ext X
  constructor
  · rintro ⟨hd, hf⟩
    have hs : |X 1 - 6| < √(36 - (X 0 - 6) ^ 2) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
      linarith
    rw [abs_lt] at hs
    refine ⟨(X 0, X 1), ⟨⟨by nlinarith, ?_⟩, max_lt hf (by linarith), by linarith⟩, ?_⟩
    · by_contra hx
      exact absurd hf (not_lt.2 (lt_parabola_of_ge hd (not_lt.1 hx)).le)
    · ext i
      fin_cases i <;> simp
  · rintro ⟨⟨x, y⟩, ⟨hx, hlo, hhi⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hlo hhi ⊢
    rw [max_lt_iff] at hlo
    have hs : |y - 6| < √(36 - (x - 6) ^ 2) := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs] at hs
    exact ⟨by linarith, hlo.1⟩

/-- 円の内部で放物線より上の部分は連結：0 < x < 48/5 で f(x) < 6 + √(36 - (x - 6)²)
（その範囲で放物線は円の上半分より下）なので，2曲線で挟まれた部分として連結。 -/
theorem isPreconnected_upper :
    IsPreconnected {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 < X 1} := by
  rw [upper_eq]
  refine (NyushiMath.isPreconnected_regionBetween (by fun_prop) (by fun_prop) ?_).image _
    (by fun_prop)
  intro x hx
  have hA : 0 < 36 - (x - 6) ^ 2 := by nlinarith [hx.1, hx.2]
  have hs := Real.sqrt_pos.2 hA
  refine max_lt ?_ (by linarith)
  by_cases hf : -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 ≤ 6
  · linarith
  · push Not at hf
    have hx' : x ∈ Set.Ioo (12 / 5) (48 / 5) := ⟨by nlinarith, hx.2⟩
    have h := parabola_lt_of_mem_Ioo hx'
    have : -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - 6 < √(36 - (x - 6) ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]
      linarith
    linarith

/-- 円 C₁ と放物線 C₂ の和集合の上にない点 X は，(X₀ - 6)² + (X₁ - 6)² ≠ 36 かつ X₁ ≠ f(X₀) を
満たす点。 -/
theorem mem_compl_iff {X : Plane} :
    X ∈ ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ ↔
      (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≠ 36 ∧ X 1 ≠ -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 := by
  simp [C₂]

/-- 円の内部で放物線より上の部分の点 p について，p を含む連結成分はこの部分自身。 -/
theorem connectedComponentIn_upper {p : Plane}
    (hp : p ∈ {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 < X 1}) :
    connectedComponentIn
        ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ p =
      {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
        -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 < X 1} := by
  have hU : IsOpen {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 < X 1} := by
    rw [Set.ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hK : IsClosed {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
      -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 ≤ X 1} := by
    rw [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  refine NyushiMath.connectedComponentIn_eq_of_isOpen hU hK (fun X hX ↦ ⟨hX.1.le, hX.2.le⟩)
    (fun X hX ↦ mem_compl_iff.2 ⟨hX.1.ne, hX.2.ne'⟩) (fun X ⟨hX, hK⟩ ↦ ?_) isPreconnected_upper hp
  rw [mem_compl_iff] at hX
  exact ⟨lt_of_le_of_ne hK.1 hX.1, lt_of_le_of_ne hK.2 (Ne.symm hX.2)⟩

/-- 円の内部で放物線より下の部分の点 p について，p を含む連結成分はこの部分自身。 -/
theorem connectedComponentIn_lower {p : Plane}
    (hp : p ∈ {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      X 1 < -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5}) :
    connectedComponentIn
        ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ p =
      {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
        X 1 < -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5} := by
  have hU : IsOpen {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      X 1 < -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5} := by
    rw [Set.ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hK : IsClosed {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
      X 1 ≤ -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5} := by
    rw [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  refine NyushiMath.connectedComponentIn_eq_of_isOpen hU hK (fun X hX ↦ ⟨hX.1.le, hX.2.le⟩)
    (fun X hX ↦ mem_compl_iff.2 ⟨hX.1.ne, hX.2.ne⟩) (fun X ⟨hX, hK⟩ ↦ ?_) isPreconnected_lower hp
  rw [mem_compl_iff] at hX
  exact ⟨lt_of_le_of_ne hK.1 hX.1, lt_of_le_of_ne hK.2 hX.2⟩

/-- S 上にない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が S と交わらなければ，S 上の点を
除いた集合で p を含む連結成分は有界でない。 -/
theorem not_isBounded_of_ray {S : Set Plane} {p v : Plane} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → p + t • v ∉ S) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  intro hb
  have hsub : (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 ⊆ connectedComponentIn Sᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ (by fun_prop)
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have ht : 0 ≤ (|C| + ‖p‖ + 1) / ‖v‖ := by positivity
  have h₁ := hC _ ⟨_, ht, rfl⟩
  have h₂ : ‖((|C| + ‖p‖ + 1) / ‖v‖) • v‖ = |C| + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ hv'.ne']
  have h₃ : ‖((|C| + ‖p‖ + 1) / ‖v‖) • v‖ ≤ ‖p + ((|C| + ‖p‖ + 1) / ‖v‖) • v‖ + ‖p‖ := by
    calc ‖((|C| + ‖p‖ + 1) / ‖v‖) • v‖ = ‖(p + ((|C| + ‖p‖ + 1) / ‖v‖) • v) - p‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  simp only at h₁
  linarith [le_abs_self C]

/-- 円の外部で放物線より上の点 p を含む連結成分は有界でない：x ≤ 6 なら左向き（f は増加），
x > 6 なら上向きの半直線が円とも放物線とも交わらない。 -/
theorem not_isBounded_of_above {p : Plane} (hp : 36 < (p 0 - 6) ^ 2 + (p 1 - 6) ^ 2)
    (hf : -5 / 27 * (p 0 - 48 / 5) ^ 2 + 54 / 5 < p 1) :
    ¬ Bornology.IsBounded (connectedComponentIn
      ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ p) := by
  rcases le_or_gt (p 0) 6 with h6 | h6
  · -- 左向きの半直線
    have hv : (!₂[-1, 0] : Plane) ≠ 0 := by
      intro h
      have := congrArg (· 0) h
      simp at this
    refine not_isBounded_of_ray hv fun t ht ↦ ?_
    rw [Set.notMem_compl_iff.symm.not, not_not, mem_compl_iff]
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · nlinarith [mul_nonneg ht (sub_nonneg.2 h6)]
    · nlinarith [mul_nonneg ht (sub_nonneg.2 h6)]
  · -- 上向きの半直線（y < 6 なら x > 12）
    have hv : (!₂[0, 1] : Plane) ≠ 0 := by
      intro h
      have := congrArg (· 1) h
      simp at this
    refine not_isBounded_of_ray hv fun t ht ↦ ?_
    rw [Set.notMem_compl_iff.symm.not, not_not, mem_compl_iff]
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rcases le_or_gt 6 (p 1) with hy | hy
      · nlinarith
      · have : 12 < p 0 := by nlinarith
        nlinarith
    · linarith

/-- 円の外部で放物線より下，y > 6 の点 (x, y) は x > 6 にある。 -/
theorem six_lt_of_below {p : Plane} (hp : 36 < (p 0 - 6) ^ 2 + (p 1 - 6) ^ 2) (h6 : 6 < p 1)
    (hf : p 1 < -5 / 27 * (p 0 - 48 / 5) ^ 2 + 54 / 5) : 6 < p 0 := by
  by_contra hx
  have hx' : p 0 ≤ 6 := not_lt.1 hx
  -- f(x) > 6 より x > 3，また x ≤ 6 では f(x) ≤ f(6) = 42/5
  have h₃ : 3 < p 0 := by nlinarith
  have hf6 : -5 / 27 * (p 0 - 48 / 5) ^ 2 + 54 / 5 ≤ 42 / 5 := by nlinarith
  nlinarith

/-- 円の外部で放物線より下，6 < x ≤ 12，y > 6 の点 p（円の上方で放物線の下の細い部分）を含む
連結成分は有界でない：p から中心と p を結ぶ線分に垂直な向き（右下向き）に x = 13 の点 Y まで進み，
Y から下向きの半直線をとる。 -/
theorem not_isBounded_of_sliver {p : Plane} (hp : 36 < (p 0 - 6) ^ 2 + (p 1 - 6) ^ 2)
    (hx₁ : 6 < p 0) (hx₂ : p 0 ≤ 12) (h6 : 6 < p 1)
    (hf : p 1 < -5 / 27 * (p 0 - 48 / 5) ^ 2 + 54 / 5) :
    ¬ Bornology.IsBounded (connectedComponentIn
      ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ p) := by
  set k := (p 0 - 6) * (13 - p 0) / (p 1 - 6) with hk_def
  have hk : k * (p 1 - 6) = (p 0 - 6) * (13 - p 0) := div_mul_cancel₀ _ (by linarith)
  -- Y(13, y - k) は放物線の下にある
  have hY : p 1 - k < -5 / 27 * (13 - 48 / 5) ^ 2 + 54 / 5 := by
    have key : (p 1 - 6) * (p 1 - 6 - 359 / 135) < (p 0 - 6) * (7 - (p 0 - 6)) := by
      have ha : 0 < p 0 - 6 := by linarith
      have ha6 : p 0 - 6 ≤ 6 := by linarith
      have hb : 0 < p 1 - 6 := by linarith
      have hB : p 1 - 6 < 24 / 5 - 5 / 27 * ((p 0 - 6) - 18 / 5) ^ 2 := by linarith
      rcases le_or_gt (p 1 - 6) (359 / 135) with h | h
      · nlinarith
      · have hB' : (p 1 - 6) * (p 1 - 6 - 359 / 135) <
            (24 / 5 - 5 / 27 * ((p 0 - 6) - 18 / 5) ^ 2) *
              (24 / 5 - 5 / 27 * ((p 0 - 6) - 18 / 5) ^ 2 - 359 / 135) := by nlinarith
        nlinarith [mul_nonneg ha.le (sub_nonneg.2 ha6), sq_nonneg ((p 0 - 6) - 18 / 5),
          mul_nonneg (mul_nonneg ha.le (sub_nonneg.2 ha6)) (sq_nonneg ((p 0 - 6) - 18 / 5))]
    have : (p 1 - (-5 / 27 * (13 - 48 / 5) ^ 2 + 54 / 5)) * (p 1 - 6) < k * (p 1 - 6) := by
      rw [hk]
      linear_combination key
    exact sub_lt_comm.1 (lt_of_mul_lt_mul_right this (by linarith) |> fun h ↦ by linarith)
  set Y : Plane := !₂[13, p 1 - k]
  -- 線分 pY は円とも放物線とも交わらない
  have hseg : segment ℝ p Y ⊆
      ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rw [mem_compl_iff]
    simp only [Y, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · -- (Y - p) ⊥ (p - 中心) なので，中心からの距離は p より大きい
      have hq : (a * p 0 + b * 13 - 6) ^ 2 + (a * p 1 + b * (p 1 - k) - 6) ^ 2 =
          (p 0 - 6) ^ 2 + (p 1 - 6) ^ 2 + b ^ 2 * ((13 - p 0) ^ 2 + k ^ 2) := by
        rw [show a = 1 - b by linarith]
        linear_combination (-2 * b) * hk
      rw [hq]
      exact (lt_of_lt_of_le hp (le_add_of_nonneg_right (by positivity))).ne'
    · exact (lt_parabola_combo hf hY ha hb hab).ne
  have hYc : Y ∈ connectedComponentIn
      ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ p :=
    (convex_segment p Y).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ p Y) hseg
      (right_mem_segment ℝ p Y)
  rw [connectedComponentIn_eq hYc]
  -- Y から下向きの半直線
  have hv : (!₂[0, -1] : Plane) ≠ 0 := by
    intro h
    have := congrArg (· 1) h
    simp at this
  refine not_isBounded_of_ray hv fun t ht ↦ ?_
  rw [Set.notMem_compl_iff.symm.not, not_not, mem_compl_iff]
  simp only [Y, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · nlinarith [sq_nonneg (p 1 - k + t * -1 - 6)]
  · linarith

/-- 円の外部で放物線より下の点 p を含む連結成分は有界でない：y ≤ 6 または x > 12 なら下向きの
半直線，そうでなければ `not_isBounded_of_sliver`。 -/
theorem not_isBounded_of_below {p : Plane} (hp : 36 < (p 0 - 6) ^ 2 + (p 1 - 6) ^ 2)
    (hf : p 1 < -5 / 27 * (p 0 - 48 / 5) ^ 2 + 54 / 5) :
    ¬ Bornology.IsBounded (connectedComponentIn
      ({X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} ∪ C₂ (-5 / 27) (48 / 5) (54 / 5))ᶜ p) := by
  have hv : (!₂[0, -1] : Plane) ≠ 0 := by
    intro h
    have := congrArg (· 1) h
    simp at this
  by_cases hdown : p 1 ≤ 6 ∨ 12 < p 0
  · refine not_isBounded_of_ray hv fun t ht ↦ ?_
    rw [Set.notMem_compl_iff.symm.not, not_not, mem_compl_iff]
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rcases hdown with h | h
      · nlinarith
      · nlinarith
    · linarith
  · push Not at hdown
    exact not_isBounded_of_sliver hp (six_lt_of_below hp hdown.1 hf) hdown.2 hdown.1 hf

/-- 円の内部の点は中心 (6, 6) からの距離が 6 より小さい。 -/
theorem dist_lt_of_lt {X : Plane} (h : (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36) :
    dist X !₂[6, 6] < 6 := by
  have hd := dist_sq_eq X !₂[6, 6]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hd
  nlinarith [dist_nonneg (x := X) (y := !₂[6, 6])]

/-- 円の内部の点 (x₁, y₁) と，円の周上または内部の点 (x₂, y₂) を結ぶ線分の点は，(x₂, y₂) を除いて
円の内部にある。 -/
theorem disk_combo_of_le {x₁ y₁ x₂ y₂ a b : ℝ} (h₁ : (x₁ - 6) ^ 2 + (y₁ - 6) ^ 2 < 36)
    (h₂ : (x₂ - 6) ^ 2 + (y₂ - 6) ^ 2 ≤ 36) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a * x₁ + b * x₂ - 6) ^ 2 + (a * y₁ + b * y₂ - 6) ^ 2 < 36 := by
  have hq : (a * x₁ + b * x₂ - 6) ^ 2 + (a * y₁ + b * y₂ - 6) ^ 2 =
      a * ((x₁ - 6) ^ 2 + (y₁ - 6) ^ 2) + b * ((x₂ - 6) ^ 2 + (y₂ - 6) ^ 2) -
        a * b * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    rw [show b = 1 - a by linarith]
    ring
  have h₃ : 0 ≤ a * b * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by positivity
  nlinarith [mul_lt_mul_of_pos_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb.le]

/-- 放物線より上の部分に境界を含めたもの：閉包は，円の周上または内部で放物線上または上側の部分。
その部分のどの点 X も，点 (24/5, 11) と X を結ぶ線分上の点（X を除いて，円の内部で放物線より上に
ある）の極限になる。 -/
theorem closure_upper :
    closure {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
      -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 < X 1} =
      {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
        -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 ≤ X 1} := by
  refine Set.Subset.antisymm (closure_minimal (fun X hX ↦ ⟨hX.1.le, hX.2.le⟩) ?_) ?_
  · rw [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  · rintro X ⟨hd, hf⟩
    refine closure_mono ?_
      (segment_subset_closure_openSegment (right_mem_segment ℝ !₂[24 / 5, 11] X))
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Set.mem_ofPred_eq, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨disk_combo_of_le (by norm_num) hd ha hb hab, ?_⟩
    -- 0 ≤ x ≤ 48/5 なので (x - 24/5)² ≤ (24/5)²
    have hx₀ : 0 ≤ X 0 := by nlinarith
    have hx₁ : X 0 ≤ 48 / 5 := by
      by_contra hx
      exact absurd hf (not_le.2 (lt_parabola_of_gt hd (not_le.1 hx)))
    have hsq : (24 / 5 - X 0) ^ 2 ≤ (24 / 5) ^ 2 := by nlinarith
    -- f(a·24/5 + bx) = af(24/5) + bf(x) + (5/27)ab(24/5 - x)² < 11a + by
    have he : -5 / 27 * (a * (24 / 5) + b * X 0 - 48 / 5) ^ 2 + 54 / 5 =
        a * (-5 / 27 * (24 / 5 - 48 / 5) ^ 2 + 54 / 5) +
          b * (-5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5) +
            5 / 27 * a * b * (24 / 5 - X 0) ^ 2 := by
      rw [show b = 1 - a by linarith]
      ring
    have h₁ : b * (-5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5) ≤ b * X 1 :=
      mul_le_mul_of_nonneg_left hf hb.le
    have h₂ : 5 / 27 * a * b * (24 / 5 - X 0) ^ 2 ≤ 5 / 27 * a * (24 / 5) ^ 2 := by
      calc 5 / 27 * a * b * (24 / 5 - X 0) ^ 2 ≤ 5 / 27 * a * 1 * (24 / 5) ^ 2 := by
            gcongr
            linarith
        _ = 5 / 27 * a * (24 / 5) ^ 2 := by ring
    rw [he]
    linarith

/-- 放物線より下の部分に境界を含めたもの：閉包は，円の周上または内部で放物線上または下側の部分。
その部分のどの点 X も，中心 (6, 6) と X を結ぶ線分上の点（X を除いて，円の内部で放物線より下に
ある）の極限になる。 -/
theorem closure_lower :
    closure {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
        X 1 < -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5} =
      {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
        X 1 ≤ -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5} := by
  refine Set.Subset.antisymm (closure_minimal (fun X hX ↦ ⟨hX.1.le, hX.2.le⟩) ?_) ?_
  · rw [Set.ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  · rintro X ⟨hd, hf⟩
    refine closure_mono ?_ (segment_subset_closure_openSegment (right_mem_segment ℝ !₂[6, 6] X))
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Set.mem_ofPred_eq, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨disk_combo_of_le (by norm_num) hd ha hb hab, ?_⟩
    have he : -5 / 27 * (a * 6 + b * X 0 - 48 / 5) ^ 2 + 54 / 5 =
        a * (-5 / 27 * (6 - 48 / 5) ^ 2 + 54 / 5) +
          b * (-5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5) + 5 / 27 * a * b * (6 - X 0) ^ 2 := by
      rw [show b = 1 - a by linarith]
      ring
    have h₁ : b * X 1 ≤ b * (-5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5) :=
      mul_le_mul_of_nonneg_left hf hb.le
    have h₂ : 0 ≤ 5 / 27 * a * b * (6 - X 0) ^ 2 := by positivity
    rw [he]
    linarith

/-- 円 C₁ と放物線 C₂ で囲まれた領域は，円の周上または内部で，放物線上または上側の部分と，放物線上
または下側の部分の2つ：円の内部の点を含む連結成分は，円の内部で放物線より上の部分か下の部分で，
円の外部の点を含む連結成分は有界でない。 -/
theorem parts_eq {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) :
    parts C₁ (-5 / 27) (48 / 5) (54 / 5) =
      {{X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
          -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 ≤ X 1},
        {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
          X 1 ≤ -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5}} := by
  ext U
  unfold parts
  rw [coe_eq hC₁, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, hb, rfl⟩
    rw [mem_compl_iff] at hp
    rcases lt_trichotomy ((p 0 - 6) ^ 2 + (p 1 - 6) ^ 2) 36 with hd | hd | hd
    · rcases lt_or_gt_of_ne hp.2 with hf | hf
      · exact Or.inr (by rw [connectedComponentIn_lower ⟨hd, hf⟩, closure_lower])
      · exact Or.inl (by rw [connectedComponentIn_upper ⟨hd, hf⟩, closure_upper])
    · exact absurd hd hp.1
    · rcases lt_or_gt_of_ne hp.2 with hf | hf
      · exact absurd hb (not_isBounded_of_below hd hf)
      · exact absurd hb (not_isBounded_of_above hd hf)
  · rintro (rfl | rfl)
    · have hp : (!₂[6, 11] : Plane) ∈ {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
          -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 < X 1} := by
        simp only [Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        norm_num
      refine ⟨_, mem_compl_iff.2 ⟨hp.1.ne, hp.2.ne'⟩, ?_, ?_⟩
      · rw [connectedComponentIn_upper hp]
        exact (Metric.isBounded_ball (x := (!₂[6, 6] : Plane)) (r := 6)).subset
          fun X hX ↦ dist_lt_of_lt hX.1
      · rw [connectedComponentIn_upper hp, closure_upper]
    · have hp : (!₂[6, 6] : Plane) ∈ {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 < 36 ∧
          X 1 < -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5} := by
        simp only [Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        norm_num
      refine ⟨_, mem_compl_iff.2 ⟨hp.1.ne, hp.2.ne⟩, ?_, ?_⟩
      · rw [connectedComponentIn_lower hp]
        exact (Metric.isBounded_ball (x := (!₂[6, 6] : Plane)) (r := 6)).subset
          fun X hX ↦ dist_lt_of_lt hX.1
      · rw [connectedComponentIn_lower hp, closure_lower]

/-! #### 面積

以下の図形は境界を含む。図形を2つに分けたときに両方に含まれる境界の線分・放物線の弧の面積は 0。 -/

/-- 円 C₁ の面積は 36π。 -/
theorem volume_disk :
    volume {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36} = ENNReal.ofReal (36 * π) := by
  have : {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36} =
      (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' Metric.closedBall !₂[6, 6] 6 := by
    ext p
    have hd := dist_sq_eq !₂[p.1, p.2] !₂[6, 6]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hd
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall]
    constructor
    · intro h
      nlinarith [dist_nonneg (x := (!₂[p.1, p.2] : Plane)) (y := !₂[6, 6])]
    · intro h
      nlinarith [dist_nonneg (x := (!₂[p.1, p.2] : Plane)) (y := !₂[6, 6])]
  rw [this, NyushiMath.volume_preimage_toLp_fin_two, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- 円 C₁ の部分の面積は有限。 -/
theorem volume_ne_top {s : Set (ℝ × ℝ)}
    (hs : ∀ p ∈ s, (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36) : volume s ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_disk]; exact ENNReal.ofReal_ne_top)
    (measure_mono (show s ⊆ {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36} from hs))

/-- 円 C₁ の部分 s，t（t は可測）の共通部分の面積が 0 ならば，s ∪ t の面積は s と t の面積の和。 -/
theorem volume_union {s t : Set (ℝ × ℝ)} (hm : MeasurableSet t)
    (hs : ∀ p ∈ s, (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36)
    (ht : ∀ p ∈ t, (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36) (h₀ : volume (s ∩ t) = 0) :
    (volume (s ∪ t)).toReal = (volume s).toReal + (volume t).toReal := by
  rw [measure_union₀ hm.nullMeasurableSet h₀,
    ENNReal.toReal_add (volume_ne_top hs) (volume_ne_top ht)]

/-- 直径 PQ（直線 y = 4x/3 - 2）で円を分けた2つの半円の面積は等しい：中心 (6, 6) に関する
対称移動で入れ替わる。 -/
theorem volume_half_lower :
    volume {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ p.2 ≤ 4 / 3 * p.1 - 2} =
      volume {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ 4 / 3 * p.1 - 2 ≤ p.2} := by
  have hm : MeasurableSet
      {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ 4 / 3 * p.1 - 2 ≤ p.2} := by
    rw [Set.ofPred_and]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  rw [← ((volume : Measure (ℝ × ℝ)).measurePreserving_sub_left ((12, 12) : ℝ × ℝ)).measure_preimage
    hm.nullMeasurableSet]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.fst_sub, Prod.snd_sub]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

/-- 半円の面積は 18π（円の面積 36π の半分）。 -/
theorem volume_half_upper :
    (volume {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ 4 / 3 * p.1 - 2 ≤ p.2}).toReal =
      18 * π := by
  have hm : MeasurableSet
      {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ p.2 ≤ 4 / 3 * p.1 - 2} := by
    rw [Set.ofPred_and]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hunion := volume_union
    (s := {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ 4 / 3 * p.1 - 2 ≤ p.2})
    hm (fun p hp ↦ hp.1) (fun p hp ↦ hp.1)
    (measure_mono_null (fun p hp ↦ le_antisymm hp.2.2 hp.1.2)
      (NyushiMath.volume_graph (g := fun x ↦ 4 / 3 * x - 2) (by fun_prop)))
  have heq : {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ 4 / 3 * p.1 - 2 ≤ p.2} ∪
      {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ p.2 ≤ 4 / 3 * p.1 - 2} =
      {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36} := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left, le_total, and_true]
  rw [heq, volume_disk, volume_half_lower, ENNReal.toReal_ofReal (by positivity)] at hunion
  linarith

/-- 放物線 C₂ と直径 PQ で囲まれた部分 E（12/5 ≤ x ≤ 48/5，4x/3 - 2 ≤ y ≤ f(x)）の面積は，
1/6公式により (5/27)·(48/5 - 12/5)³/6 = 288/25。 -/
theorem volume_lens :
    (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (12 / 5) (48 / 5) ∧
      p.2 ∈ Set.Icc (4 / 3 * p.1 - 2) (-5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5)}).toReal =
        288 / 25 := by
  rw [NyushiMath.area_between (f := fun x ↦ 4 / 3 * x - 2)
    (g := fun x ↦ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5) (by fun_prop) (by fun_prop) (by norm_num)
    (by fun_prop : Continuous _).integrableOn_Icc (by fun_prop : Continuous _).integrableOn_Icc
    (fun x hx ↦ by
      have := sub_line x
      nlinarith [hx.1, hx.2])]
  simp only [sub_line, mul_assoc]
  rw [intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub]
  norm_num

/-- E は可測。 -/
theorem measurableSet_lens :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc (12 / 5) (48 / 5) ∧
      p.2 ∈ Set.Icc (4 / 3 * p.1 - 2) (-5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5)} :=
  measurableSet_region_between_cc (f := fun x ↦ 4 / 3 * x - 2)
    (g := fun x ↦ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5) (by fun_prop) (by fun_prop) measurableSet_Icc

/-- 12/5 ≤ x ≤ 48/5 で直径 PQ と放物線の間にある点 (x, y) は円の周上または内部にある（直径上の点
(x, 4x/3 - 2) と放物線上の点 (x, f(x)) がともに周上または内部にある）。 -/
theorem disk_of_mem_lens {x y : ℝ} (hx : x ∈ Set.Icc (12 / 5) (48 / 5))
    (h₁ : 4 / 3 * x - 2 ≤ y) (h₂ : y ≤ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5) :
    (x - 6) ^ 2 + (y - 6) ^ 2 ≤ 36 := by
  have hL : (x - 6) ^ 2 + (4 / 3 * x - 2 - 6) ^ 2 ≤ 36 := by nlinarith [hx.1, hx.2]
  have hF : (x - 6) ^ 2 + (-5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 - 6) ^ 2 ≤ 36 := by
    have h := circle_sub_on_parabola x
    have : 25 / 729 * (x - 12 / 5) * (x - 48 / 5) * ((x - 66 / 5) ^ 2 + 81 / 5) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])) (by positivity)
    linarith
  -- (y - 6)² は y について下に凸なので，両端の値の大きいほう以下
  rcases le_total y 6 with hy | hy
  · nlinarith
  · nlinarith

/-- 円の周上または内部で放物線上または上側の点は，直径 PQ 上または上側にある。 -/
theorem line_le_of_parabola_le {x y : ℝ} (hd : (x - 6) ^ 2 + (y - 6) ^ 2 ≤ 36)
    (hf : -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 ≤ y) : 4 / 3 * x - 2 ≤ y := by
  by_contra hl
  have hl' := not_le.1 hl
  have hx := ge_of_le_line hd hl'.le
  have h := sub_line x
  have hx' : 48 / 5 < x := by
    by_contra hx'
    nlinarith [not_lt.1 hx']
  exact absurd hf (not_le.2 (lt_parabola_of_gt hd hx'))

/-- 円の周上または内部で直径 PQ 上または下側の点は，放物線上または下側にある。 -/
theorem le_parabola_of_le_line {x y : ℝ} (hd : (x - 6) ^ 2 + (y - 6) ^ 2 ≤ 36)
    (hl : y ≤ 4 / 3 * x - 2) : y ≤ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5 := by
  have hx := ge_of_le_line hd hl
  rcases le_or_gt x (48 / 5) with hx' | hx'
  · have h := sub_line x
    nlinarith
  · exact (lt_parabola_of_gt hd hx').le

/-- 4x/3 - 2 ≤ y ≤ f(x) となる点 (x, y) は 12/5 ≤ x ≤ 48/5 にある。 -/
theorem mem_Icc_of_between {x y : ℝ} (h₁ : 4 / 3 * x - 2 ≤ y)
    (h₂ : y ≤ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5) : x ∈ Set.Icc (12 / 5) (48 / 5) := by
  have h := sub_line x
  have : (x - 12 / 5) * (x - 48 / 5) ≤ 0 := by nlinarith
  constructor
  · by_contra hx
    nlinarith [not_le.1 hx]
  · by_contra hx
    nlinarith [not_le.1 hx]

/-- 放物線より上の部分の面積：直径 PQ より上の半円は，この部分と E を合わせたものなので
18π - 288/25。 -/
theorem volume_upper_prod :
    (volume {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧
      -5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5 ≤ p.2}).toReal = 18 * π - 288 / 25 := by
  have hunion := volume_union
    (s := {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧
      -5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5 ≤ p.2})
    measurableSet_lens (fun p hp ↦ hp.1) (fun p hp ↦ disk_of_mem_lens hp.1 hp.2.1 hp.2.2)
    (measure_mono_null (fun p hp ↦ le_antisymm hp.2.2.2 hp.1.2)
      (NyushiMath.volume_graph (g := fun x ↦ -5 / 27 * (x - 48 / 5) ^ 2 + 54 / 5) (by fun_prop)))
  have heq : {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧
        -5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5 ≤ p.2} ∪
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (12 / 5) (48 / 5) ∧
        p.2 ∈ Set.Icc (4 / 3 * p.1 - 2) (-5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5)} =
      {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ 4 / 3 * p.1 - 2 ≤ p.2} := by
    ext p
    constructor
    · rintro (⟨hd, hf⟩ | ⟨hx, h₁, h₂⟩)
      · exact ⟨hd, line_le_of_parabola_le hd hf⟩
      · exact ⟨disk_of_mem_lens hx h₁ h₂, h₁⟩
    · rintro ⟨hd, hl⟩
      rcases le_total (-5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5) p.2 with h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr ⟨mem_Icc_of_between hl h, hl, h⟩
  rw [heq, volume_half_upper, volume_lens] at hunion
  linarith

/-- 放物線より下の部分の面積：直径 PQ より下の半円と E を合わせたものなので 18π + 288/25。 -/
theorem volume_lower_prod :
    (volume {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧
      p.2 ≤ -5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5}).toReal = 18 * π + 288 / 25 := by
  have hunion := volume_union
    (s := {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ p.2 ≤ 4 / 3 * p.1 - 2})
    measurableSet_lens (fun p hp ↦ hp.1) (fun p hp ↦ disk_of_mem_lens hp.1 hp.2.1 hp.2.2)
    (measure_mono_null (fun p hp ↦ le_antisymm hp.1.2 hp.2.2.1)
      (NyushiMath.volume_graph (g := fun x ↦ 4 / 3 * x - 2) (by fun_prop)))
  have heq : {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧ p.2 ≤ 4 / 3 * p.1 - 2} ∪
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (12 / 5) (48 / 5) ∧
        p.2 ∈ Set.Icc (4 / 3 * p.1 - 2) (-5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5)} =
      {p : ℝ × ℝ | (p.1 - 6) ^ 2 + (p.2 - 6) ^ 2 ≤ 36 ∧
        p.2 ≤ -5 / 27 * (p.1 - 48 / 5) ^ 2 + 54 / 5} := by
    ext p
    constructor
    · rintro (⟨hd, hl⟩ | ⟨hx, h₁, h₂⟩)
      · exact ⟨hd, le_parabola_of_le_line hd hl⟩
      · exact ⟨disk_of_mem_lens hx h₁ h₂, h₂⟩
    · rintro ⟨hd, hf⟩
      rcases le_total p.2 (4 / 3 * p.1 - 2) with h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr ⟨mem_Icc_of_between h hf, h, hf⟩
  rw [heq, volume_half_lower, volume_half_upper, volume_lens] at hunion
  exact hunion

/-- 放物線より上の部分の面積は 18π - 288/25（平面の点 (x, y) を `ℝ × ℝ` の元とみなした
`volume_upper_prod`）。 -/
theorem volume_upper :
    (volume {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
      -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5 ≤ X 1}).toReal = 18 * π - 288 / 25 := by
  rw [← NyushiMath.volume_preimage_toLp_fin_two]
  exact volume_upper_prod

/-- 放物線より下の部分の面積は 18π + 288/25（平面の点 (x, y) を `ℝ × ℝ` の元とみなした
`volume_lower_prod`）。 -/
theorem volume_lower :
    (volume {X : Plane | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 ≤ 36 ∧
      X 1 ≤ -5 / 27 * (X 0 - 48 / 5) ^ 2 + 54 / 5}).toReal = 18 * π + 288 / 25 := by
  rw [← NyushiMath.volume_preimage_toLp_fin_two]
  exact volume_lower_prod

/-- (4) a = -5/27 であり，円 C₁ と放物線 C₂ で囲まれた領域の面積は 18π - 288/25（小さい方）と
18π + 288/25（大きい方）。 -/
theorem part4 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) (P Q : Plane)
    (hP : (line[ℝ, A, B] : Set Plane) ∩ C₁ = {P}) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) (a : ℝ)
    (ha : P ∈ C₂ a (Q 0) (Q 1)) :
    a = -5 / 27 ∧
      (fun U ↦ (volume U).toReal) '' parts C₁ a (Q 0) (Q 1) =
        {18 * π - 288 / 25, 18 * π + 288 / 25} := by
  have ha' := eq_a hC₁ hP hQ hPQ ha
  refine ⟨ha', ?_⟩
  rw [ha', eq_Q hC₁ hP hQ hPQ]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [parts_eq hC₁, Set.image_pair, volume_upper, volume_lower]

end NyushiMath.Kyushu.Y2026.LateScience.Problem01
