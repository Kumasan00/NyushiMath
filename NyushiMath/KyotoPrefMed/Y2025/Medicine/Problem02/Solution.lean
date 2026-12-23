module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 京都府立医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem02

open MeasureTheory

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 問題の設定：4点 A，B，C，D は同一平面上になく，|CA→| = √5，|CB→| = 2，CA→·CB→ = DA→·DB→，
AB→·CD→ = 0 を満たす。 -/
def Setting (A B C D : Space) : Prop :=
  ¬ Coplanar ℝ ({A, B, C, D} : Set Space) ∧
    ‖A - C‖ = √5 ∧ ‖B - C‖ = 2 ∧
    inner ℝ (A - C) (B - C) = inner ℝ (A - D) (B - D) ∧
    inner ℝ (B - A) (D - C) = 0

/-- x = |CD→|。 -/
noncomputable def x (C D : Space) : ℝ := ‖D - C‖

/-- S：△ACD と △BCD（それぞれ3頂点の凸包）の面積（2次元のユークリッド Hausdorff 測度 `μHE[2]`）
の和。 -/
noncomputable def S (A B C D : Space) : ℝ :=
  (μHE[2] (convexHull ℝ {A, C, D})).toReal + (μHE[2] (convexHull ℝ {B, C, D})).toReal

/-- (2) の対象：4点 A，B，C，D が設定を満たして動くとき，x のとりうる値全体。 -/
def xRange : Set ℝ := {t | ∃ A B C D, Setting A B C D ∧ x C D = t}

/-- (3) の対象：4点 A，B，C，D が設定を満たして動くとき，S を最大にする x の値全体。 -/
def maximizers : Set ℝ :=
  {t | ∃ A B C D, Setting A B C D ∧ x C D = t ∧
    ∀ A' B' C' D', Setting A' B' C' D' → S A' B' C' D' ≤ S A B C D}

/-- (4) の設定：x は (3) で求めた値 4√5/3（(3) の答えを代入）で，線分 AB は3点 B，C，D を通る平面に
垂直である。 -/
def Setting₄ (A B C D : Space) : Prop :=
  Setting A B C D ∧ x C D = 4 * √5 / 3 ∧
    line[ℝ, A, B].direction ⟂ (affineSpan ℝ {B, C, D}).direction

/-- 四面体 ABCD（4点 A，B，C，D の凸包）の体積。 -/
noncomputable def tetraVolume (A B C D : Space) : ℝ :=
  (volume (convexHull ℝ ({A, B, C, D} : Set Space))).toReal

/-- (4) の設定を満たす4点が存在する：A(0, 0, 1)，B(0, 0, 0)，C(4/3, 2√5/3, 0)，D(4/3, -2√5/3, 0)。 -/
theorem exists_setting₄ : ∃ A B C D, Setting₄ A B C D := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : √5 ≠ 0 := by positivity
  refine ⟨!₂[0, 0, 1], !₂[0, 0, 0], !₂[4 / 3, 2 * √5 / 3, 0], !₂[4 / 3, -(2 * √5 / 3), 0],
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- p AB→ + q AC→ + r AD→ = 0 を成分で書くと q + r = 0，q - r = 0，p + q + r = 0。
    refine NyushiMath.not_coplanar_iff.2 fun p q r h ↦ ?_
    simp only [vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three] at h
    have e₀ := congrArg (fun v : Space ↦ v.ofLp 0) h
    have e₁ := congrArg (fun v : Space ↦ v.ofLp 1) h
    have e₂ := congrArg (fun v : Space ↦ v.ofLp 2) h
    simp at e₀ e₁ e₂
    have h₁ : q - r = 0 := mul_right_cancel₀ h5' (by linarith)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three]
    congr 1
    simp
    linear_combination 4 / 9 * h5
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    simp
    linear_combination 4 / 9 * h5
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · rw [x, NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    simp
    ring
  · rw [NyushiMath.isOrtho_line_affineSpan_iff]
    simp only [vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    constructor <;> ring

/-- 問題の設定を満たす4点が存在する（(4) の設定を満たすものをとればよい）。 -/
theorem exists_setting : ∃ A B C D, Setting A B C D :=
  let ⟨A, B, C, D, h⟩ := exists_setting₄
  ⟨A, B, C, D, h.1⟩

/-- (1) △ABD と △ABC の余弦定理（|AB→|² の2通りの表し方）と CA→·CB→ = DA→·DB→ から
|DA→|² + |DB→|² = 9。 -/
theorem sq_add_sq_eq {A B C D : Space} (h : Setting A B C D) :
    ‖A - D‖ ^ 2 + ‖B - D‖ ^ 2 = 9 := by
  obtain ⟨-, hA, hB, hinner, -⟩ := h
  have h₁ := norm_sub_sq_real (A - D) (B - D)
  have h₂ := norm_sub_sq_real (A - C) (B - C)
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  rw [hA, hB, Real.sq_sqrt (by norm_num)] at h₂
  linarith

/-- (1) AB→·CD→ = 0 から AB→·AD→ = AB→·AC→ で，これを余弦定理で辺の長さに直すと
|DA→|² - |DB→|² = 1。 -/
theorem sq_sub_sq_eq {A B C D : Space} (h : Setting A B C D) :
    ‖A - D‖ ^ 2 - ‖B - D‖ ^ 2 = 1 := by
  obtain ⟨-, hA, hB, -, hperp⟩ := h
  have hperp' : inner ℝ (B - A) (D - A) = inner ℝ (B - A) (C - A) := by
    rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right, hperp]
  have h₁ := norm_sub_sq_real (B - A) (D - A)
  have h₂ := norm_sub_sq_real (B - A) (C - A)
  rw [sub_sub_sub_cancel_right, norm_sub_rev D A] at h₁
  rw [sub_sub_sub_cancel_right, norm_sub_rev C A, hA, hB, Real.sq_sqrt (by norm_num)] at h₂
  linarith

/-- (1) |DA→| = √5，|DB→| = 2。 -/
theorem part1 {A B C D : Space} (h : Setting A B C D) : ‖A - D‖ = √5 ∧ ‖B - D‖ = 2 := by
  have h₁ := sq_add_sq_eq h
  have h₂ := sq_sub_sq_eq h
  constructor
  · rw [← Real.sqrt_sq (norm_nonneg (A - D))]
    congr 1
    linarith
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num)]
    linarith

/-- (2) △BCD が成立することから 0 < x < 4。 -/
theorem x_mem_Ioo {A B C D : Space} (h : Setting A B C D) : x C D ∈ Set.Ioo 0 4 := by
  have hBD := (part1 h).2
  obtain ⟨hcop, -, hBC, -, -⟩ := h
  have hind : AffineIndependent ℝ ![B, C, D] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact fun hcol ↦ hcop (hcol.coplanar_insert A)
  obtain ⟨h₁, h₂, -⟩ := NyushiMath.dist_lt_add_of_affineIndependent hind
  rw [dist_comm C D, dist_comm D B, dist_eq_norm, dist_eq_norm, dist_eq_norm, hBC, hBD] at h₁
  rw [dist_comm C D, dist_comm D B, dist_eq_norm, dist_eq_norm, dist_eq_norm, hBC, hBD] at h₂
  exact ⟨by rw [x]; linarith, by rw [x]; linarith⟩

/-- (2) 0 < t < 4 なら，CD = t を共通の底辺とする二等辺三角形 ACD（AC = AD = √5）と
BCD（BC = BD = 2）を垂直な平面上にとって，設定を満たす4点ができる。 -/
theorem exists_setting_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 4) :
    ∃ A B C D, Setting A B C D ∧ x C D = t := by
  obtain ⟨h0, h4⟩ := ht
  have ha : 0 < 5 - (t / 2) ^ 2 := by nlinarith
  have hb : 0 < 4 - (t / 2) ^ 2 := by nlinarith
  have ha' := Real.sq_sqrt ha.le
  have hb' := Real.sq_sqrt hb.le
  have ha₀ := (Real.sqrt_pos.2 ha).ne'
  have hb₀ := (Real.sqrt_pos.2 hb).ne'
  refine ⟨!₂[0, 0, √(5 - (t / 2) ^ 2)], !₂[0, √(4 - (t / 2) ^ 2), 0], !₂[-(t / 2), 0, 0],
    !₂[t / 2, 0, 0], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- p AB→ + q AC→ + r AD→ = 0 を成分で書くと r - q = 0，p = 0，p + q + r = 0。
    refine NyushiMath.not_coplanar_iff.2 fun p q r h ↦ ?_
    simp only [vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three] at h
    have e₀ : p * (0 - 0) + q * (-(t / 2) - 0) + r * (t / 2 - 0) = 0 :=
      congrArg (fun v : Space ↦ v.ofLp 0) h
    have e₁ : p * (√(4 - (t / 2) ^ 2) - 0) + q * (0 - 0) + r * (0 - 0) = 0 :=
      congrArg (fun v : Space ↦ v.ofLp 1) h
    have e₂ : p * (0 - √(5 - (t / 2) ^ 2)) + q * (0 - √(5 - (t / 2) ^ 2)) +
        r * (0 - √(5 - (t / 2) ^ 2)) = 0 := congrArg (fun v : Space ↦ v.ofLp 2) h
    have h₀ : r - q = 0 := mul_right_cancel₀ h0.ne' (by linarith)
    have h₁ : p = 0 := mul_right_cancel₀ hb₀ (by linarith)
    have h₂ : p + q + r = 0 := mul_right_cancel₀ ha₀ (by linarith)
    exact ⟨h₁, by linarith, by linarith⟩
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three]
    congr 1
    simp only [Matrix.cons_val]
    linear_combination ha'
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    simp only [Matrix.cons_val]
    linear_combination hb'
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · rw [x, NyushiMath.vec_sub_fin_three, NyushiMath.norm_eq_fin_three,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) h0.le]
    simp only [Matrix.cons_val]
    ring

/-- (2) x のとりうる値の範囲は 0 < x < 4。 -/
theorem part2 : xRange = Set.Ioo 0 4 := by
  ext t
  constructor
  · rintro ⟨A, B, C, D, h, rfl⟩
    exact x_mem_Ioo h
  · exact exists_setting_of_mem_Ioo

/-- (3) PC = PD = r の二等辺三角形 PCD の面積は，高さが √(r² - (CD/2)²) なので
(CD/2)√(r² - (CD/2)²)。 -/
theorem area_isosceles {P C D : Space} {r : ℝ} (hC : ‖P - C‖ = r) (hD : ‖P - D‖ = r) :
    (μHE[2] (convexHull ℝ {P, C, D})).toReal = x C D / 2 * √(r ^ 2 - (x C D / 2) ^ 2) := by
  have hx : 0 ≤ x C D := norm_nonneg _
  -- PC = PD から CP→·CD→ = CD²/2。
  have hin : inner ℝ (P - C) (D - C) = x C D ^ 2 / 2 := by
    have := norm_sub_sq_real (P - C) (D - C)
    rw [sub_sub_sub_cancel_right, hC, hD] at this
    rw [x]
    linarith
  rw [Set.insert_comm, NyushiMath.area_triangle_inner_hausdorff, hC, hin, ← x,
    show r ^ 2 * x C D ^ 2 - (x C D ^ 2 / 2) ^ 2 = x C D ^ 2 * (r ^ 2 - (x C D / 2) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  ring

/-- (3) t = x/2 とおいたときの S：t(√(5 - t²) + √(4 - t²))。 -/
noncomputable def g (t : ℝ) : ℝ := t * (√(5 - t ^ 2) + √(4 - t ^ 2))

/-- (3) t = x/2 とおくと S = t(√(5 - t²) + √(4 - t²))。 -/
theorem S_eq {A B C D : Space} (h : Setting A B C D) : S A B C D = g (x C D / 2) := by
  obtain ⟨hA, hB⟩ := part1 h
  rw [S, area_isosceles h.2.1 hA, area_isosceles h.2.2.1 hB, Real.sq_sqrt (by norm_num), g]
  norm_num
  ring

/-- (3) 0 < t < 2 で
dS/dt = ((5 - 2t²)√(4 - t²) + (4 - 2t²)√(5 - t²)) / (√(5 - t²)√(4 - t²))。 -/
theorem deriv_g {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    deriv g t = ((5 - 2 * t ^ 2) * √(4 - t ^ 2) + (4 - 2 * t ^ 2) * √(5 - t ^ 2)) /
      (√(5 - t ^ 2) * √(4 - t ^ 2)) := by
  have ha : 0 < 5 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hb : 0 < 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ha₀ := (Real.sqrt_pos.2 ha).ne'
  have hb₀ := (Real.sqrt_pos.2 hb).ne'
  have ha' := Real.sq_sqrt ha.le
  have hb' := Real.sq_sqrt hb.le
  have h₁ := (((hasDerivAt_id t).pow 2).const_sub 5).sqrt ha.ne'
  have h₂ := (((hasDerivAt_id t).pow 2).const_sub 4).sqrt hb.ne'
  refine ((hasDerivAt_id t).mul (h₁.add h₂)).deriv.trans ?_
  simp only [id, Pi.add_apply, Pi.pow_apply]
  field_simp
  push_cast
  linear_combination 2 * √(4 - t ^ 2) * ha' + 2 * √(5 - t ^ 2) * hb'

/-- (3) dS/dt の分子の符号：0 < t < 2√5/3 で正（(5 - 2t²)²(4 - t²) と (4 - 2t²)²(5 - t²) の
大小は 20 - 9t² の符号で決まる）。 -/
theorem numerator_pos {t : ℝ} (ht : t ^ 2 < 20 / 9) :
    0 < (5 - 2 * t ^ 2) * √(4 - t ^ 2) + (4 - 2 * t ^ 2) * √(5 - t ^ 2) := by
  have ha' := Real.sq_sqrt (show 0 ≤ 5 - t ^ 2 by linarith)
  have hb' := Real.sq_sqrt (show 0 ≤ 4 - t ^ 2 by linarith)
  have h₁ : 0 < (5 - 2 * t ^ 2) * √(4 - t ^ 2) :=
    mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
  suffices (2 * t ^ 2 - 4) * √(5 - t ^ 2) < (5 - 2 * t ^ 2) * √(4 - t ^ 2) by linarith
  refine lt_of_pow_lt_pow_left₀ 2 h₁.le ?_
  rw [mul_pow, mul_pow, ha', hb']
  linarith

/-- (3) dS/dt の分子の符号：2√5/3 < t < 2 で負。 -/
theorem numerator_neg {t : ℝ} (ht : 20 / 9 < t ^ 2) (ht' : t ^ 2 < 4) :
    (5 - 2 * t ^ 2) * √(4 - t ^ 2) + (4 - 2 * t ^ 2) * √(5 - t ^ 2) < 0 := by
  have ha' := Real.sq_sqrt (show 0 ≤ 5 - t ^ 2 by linarith)
  have hb' := Real.sq_sqrt (show 0 ≤ 4 - t ^ 2 by linarith)
  have h₁ : 0 < (2 * t ^ 2 - 4) * √(5 - t ^ 2) :=
    mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
  suffices (5 - 2 * t ^ 2) * √(4 - t ^ 2) < (2 * t ^ 2 - 4) * √(5 - t ^ 2) by linarith
  refine lt_of_pow_lt_pow_left₀ 2 h₁.le ?_
  rw [mul_pow, mul_pow, ha', hb']
  linarith

/-- (3) 増減表から，0 < t < 2 で S は t = 2√5/3 のときだけ最大になる。 -/
theorem g_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) (hne : t ≠ 2 * √5 / 3) :
    g t < g (2 * √5 / 3) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 * √5 / 3 := by positivity
  have hsq : (2 * √5 / 3) ^ 2 = 20 / 9 := by linear_combination 4 / 9 * h5
  have hlt : 2 * √5 / 3 < 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hsq]; norm_num)
  have hc : Continuous g := by unfold g; fun_prop
  have hden {s : ℝ} (hs : s ^ 2 < 4) : 0 < √(5 - s ^ 2) * √(4 - s ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))
  refine NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc (a := 0) (c := 2)
    (strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun s hs ↦ ?_)
    (strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun s hs ↦ ?_)
    ⟨hpos.le, hlt.le⟩ ⟨ht.1.le, ht.2.le⟩ hne
  · rw [interior_Icc] at hs
    have hs' : s ^ 2 < 20 / 9 := hsq ▸ pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
    rw [deriv_g ⟨hs.1, hs.2.trans hlt⟩]
    exact div_pos (numerator_pos hs') (hden (by linarith))
  · rw [interior_Icc] at hs
    have hs₁ : 20 / 9 < s ^ 2 := hsq ▸ pow_lt_pow_left₀ hs.1 hpos.le two_ne_zero
    have hs₂ : s ^ 2 < 4 := by nlinarith [hs.1, hs.2]
    rw [deriv_g ⟨hpos.trans hs.1, hs.2⟩]
    exact div_neg_of_neg_of_pos (numerator_neg hs₁ hs₂) (hden hs₂)

/-- (3) 0 < t < 2 で t(√(5 - t²) + √(4 - t²)) が t = 2√5/3 のときだけ最大になるなら，(2) の範囲で
S を最大にする x = 2t は 4√5/3 だけ。 -/
theorem maximizers_eq_of_g_lt
    (hg : ∀ t ∈ Set.Ioo (0 : ℝ) 2, t ≠ 2 * √5 / 3 → g t < g (2 * √5 / 3)) :
    maximizers = {4 * √5 / 3} := by
  have hhalf : 4 * √5 / 3 / 2 = 2 * √5 / 3 := by ring
  have hmem {A B C D : Space} (h : Setting A B C D) : x C D / 2 ∈ Set.Ioo (0 : ℝ) 2 := by
    obtain ⟨h₁, h₂⟩ := x_mem_Ioo h
    exact ⟨by linarith, by linarith⟩
  -- x = 4√5/3 となる4点。
  obtain ⟨A₀, B₀, C₀, D₀, h₀⟩ := exists_setting₄
  have hS₀ : S A₀ B₀ C₀ D₀ = g (2 * √5 / 3) := by rw [S_eq h₀.1, h₀.2.1, hhalf]
  ext t
  constructor
  · rintro ⟨A, B, C, D, h, rfl, hmax⟩
    by_contra hne
    have hlt := hg _ (hmem h) fun he ↦ hne (by
      rw [Set.mem_singleton_iff]
      linarith)
    have := hmax _ _ _ _ h₀.1
    rw [hS₀, S_eq h] at this
    linarith
  · rintro rfl
    refine ⟨A₀, B₀, C₀, D₀, h₀.1, h₀.2.1, fun A B C D h ↦ ?_⟩
    rw [hS₀, S_eq h]
    rcases eq_or_ne (x C D / 2) (2 * √5 / 3) with he | he
    · rw [he]
    · exact (hg _ (hmem h) he).le

/-- (3) S を最大にする x の値は 4√5/3（だけ）。 -/
theorem part3 : maximizers = {4 * √5 / 3} :=
  maximizers_eq_of_g_lt fun _ ↦ g_lt

/-- (4) AB が平面 BCD に垂直なので，△ABC の三平方の定理から AB = 1。 -/
theorem norm_AB_eq {A B C D : Space} (h : Setting₄ A B C D) : ‖A - B‖ = 1 := by
  obtain ⟨⟨-, hA, hB, -, -⟩, -, hperp⟩ := h
  have h₁ := (NyushiMath.isOrtho_line_affineSpan_iff.1 hperp).1
  rw [vsub_eq_sub, vsub_eq_sub] at h₁
  have h₂ := norm_sub_sq_real (B - A) (B - C)
  rw [sub_sub_sub_cancel_left, norm_sub_rev C A, hA, hB, norm_sub_rev B A, ← neg_sub C B,
    inner_neg_right, h₁, Real.sq_sqrt (by norm_num)] at h₂
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num)]
  linarith

/-- (4) 底面 △BCD の面積は 8√5/9。 -/
theorem area_BCD_eq {A B C D : Space} (h : Setting₄ A B C D) :
    (μHE[2] (convexHull ℝ {B, C, D})).toReal = 8 * √5 / 9 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [area_isosceles h.1.2.2.1 (part1 h.1).2, h.2.1,
    show (2 : ℝ) ^ 2 - (4 * √5 / 3 / 2) ^ 2 = (4 / 3) ^ 2 by linear_combination -4 / 9 * h5,
    Real.sqrt_sq (by norm_num)]
  ring

/-- (4) AB が平面 BCD に垂直なので，A と平面 BCD の距離（四面体の高さ）は AB。 -/
theorem infDist_eq {A B C D : Space} (h : Setting₄ A B C D) :
    Metric.infDist A (affineSpan ℝ {B, C, D}) = ‖A - B‖ := by
  have hB : B ∈ affineSpan ℝ {B, C, D} := subset_affineSpan ℝ _ (by simp)
  rw [← dist_eq_norm]
  refine NyushiMath.infDist_affineSubspace_eq_dist hB ?_
  rw [Submodule.mem_orthogonal']
  exact fun v hv ↦ h.2.2.inner_eq (AffineSubspace.vsub_mem_direction
    (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B)) hv

/-- (4) x = 4√5/3 で，線分 AB が3点 B，C，D を通る平面に垂直であるとき，四面体 ABCD の体積は
8√5/27。 -/
theorem part4 {A B C D : Space} (h : Setting₄ A B C D) : tetraVolume A B C D = 8 * √5 / 27 := by
  have hset : ({A, B, C, D} : Set Space) = {B, C, D, A} := by
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have harea := area_BCD_eq h
  rw [NyushiMath.area_triangle_inner_hausdorff] at harea
  rw [tetraVolume, hset, NyushiMath.volume_tetrahedron_base_height, infDist_eq h, norm_AB_eq h]
  simp only [vsub_eq_sub]
  linear_combination 1 / 3 * harea

namespace Alt.DotProduct

/-- (1) 別解（内積の計算）：C を始点とするベクトルで条件を書き直すと
CA→·CD→ = CB→·CD→ = |CD→|²/2。 -/
theorem inner_eq {A B C D : Space} (h : Setting A B C D) :
    inner ℝ (A - C) (D - C) = ‖D - C‖ ^ 2 / 2 ∧ inner ℝ (B - C) (D - C) = ‖D - C‖ ^ 2 / 2 := by
  obtain ⟨-, -, -, hinner, hperp⟩ := h
  -- CA→·CB→ = (CA→ - CD→)·(CB→ - CD→) を展開する。
  rw [← sub_sub_sub_cancel_right A D C, ← sub_sub_sub_cancel_right B D C,
    inner_sub_left (A - C) (D - C), inner_sub_right (A - C) (B - C),
    inner_sub_right (D - C) (B - C),
    real_inner_comm (B - C) (D - C), real_inner_self_eq_norm_sq] at hinner
  rw [← sub_sub_sub_cancel_right B A C, inner_sub_left] at hperp
  exact ⟨by linarith, by linarith⟩

/-- (1) 別解（内積の計算）：|DA→| = √5，|DB→| = 2。CA→·CD→ = |CD→|²/2 から
|DA→|² = |CA→|² - 2 CA→·CD→ + |CD→|² = |CA→|²，B についても同じ。 -/
theorem part1 {A B C D : Space} (h : Setting A B C D) : ‖A - D‖ = √5 ∧ ‖B - D‖ = 2 := by
  obtain ⟨h₁, h₂⟩ := inner_eq h
  have key {P : Space} (hP : inner ℝ (P - C) (D - C) = ‖D - C‖ ^ 2 / 2) : ‖P - D‖ = ‖P - C‖ := by
    have := norm_sub_sq_real (P - C) (D - C)
    rw [sub_sub_sub_cancel_right, hP] at this
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith
  exact ⟨(key h₁).trans h.2.1, (key h₂).trans h.2.2.1⟩

end Alt.DotProduct

namespace Alt.AdditionFormula

/-- (3) 別解（加法定理）：sin α = t/√5，sin β = t/2 となる鋭角 α，β をとると
S = 2√5 sin(α + β)，cos(α + β) = √(1 - t²/5)√(1 - t²/4) - (t/√5)(t/2)。 -/
theorem exists_angle {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) :
    ∃ θ : ℝ, g t = 2 * √5 * Real.sin θ ∧
      Real.cos θ = √(1 - t ^ 2 / 5) * √(1 - t ^ 2 / 4) - t / √5 * (t / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 < √5 := by positivity
  have h2 : 2 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hα : Real.sin (Real.arcsin (t / √5)) = t / √5 :=
    Real.sin_arcsin ((by norm_num : (-1 : ℝ) ≤ 0).trans (div_pos ht.1 h50).le)
      ((div_le_one h50).2 (by linarith [ht.2]))
  have hβ : Real.sin (Real.arcsin (t / 2)) = t / 2 :=
    Real.sin_arcsin (by linarith [ht.1]) (by linarith [ht.2])
  have hα' : Real.cos (Real.arcsin (t / √5)) = √(1 - t ^ 2 / 5) := by
    rw [Real.cos_arcsin, div_pow, h5]
  have hβ' : Real.cos (Real.arcsin (t / 2)) = √(1 - t ^ 2 / 4) := by
    rw [Real.cos_arcsin, div_pow]
    norm_num
  have ha : √(5 - t ^ 2) = √5 * √(1 - t ^ 2 / 5) := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  have hb : √(4 - t ^ 2) = 2 * √(1 - t ^ 2 / 4) := by
    rw [show 4 - t ^ 2 = 2 ^ 2 * (1 - t ^ 2 / 4) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨Real.arcsin (t / √5) + Real.arcsin (t / 2), ?_, ?_⟩
  · rw [Real.sin_add, hα, hβ, hα', hβ', g, ha, hb]
    field_simp
    ring
  · rw [Real.cos_add, hα, hβ, hα', hβ']

/-- (3) 別解（加法定理）：S = 2√5 sin(α + β) ≦ 2√5 で，等号は cos(α + β) = 0，すなわち
(1 - t²/5)(1 - t²/4) = t⁴/20 から t = 2√5/3 のときだけ。 -/
theorem g_lt {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 2) (hne : t ≠ 2 * √5 / 3) : g t < 2 * √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht4 : t ^ 2 < 4 := by nlinarith [ht.1, ht.2]
  obtain ⟨θ, hg, hcos⟩ := exists_angle ht
  have hsin : Real.sin θ ≠ 1 := by
    intro h
    have hc : Real.cos θ = 0 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [h] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [hc] at hcos
    have hsq : (1 - t ^ 2 / 5) * (1 - t ^ 2 / 4) = t ^ 2 / 5 * (t ^ 2 / 4) := by
      calc _ = (√(1 - t ^ 2 / 5) * √(1 - t ^ 2 / 4)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        _ = (t / √5 * (t / 2)) ^ 2 := by rw [sub_eq_zero.1 hcos.symm]
        _ = _ := by
            rw [mul_pow, div_pow, h5]
            ring
    refine hne ((sq_eq_sq₀ ht.1.le (by positivity)).1 ?_)
    linear_combination -20 / 9 * hsq - 4 / 9 * h5
  rw [hg]
  exact mul_lt_of_lt_one_right (by positivity) (lt_of_le_of_ne (Real.sin_le_one θ) hsin)

/-- (3) 別解（加法定理）：t = 2√5/3 のとき S = 2√5。 -/
theorem g_eq : g (2 * √5 / 3) = 2 * √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [g, show 5 - (2 * √5 / 3) ^ 2 = (5 / 3) ^ 2 by linear_combination -4 / 9 * h5,
    show 4 - (2 * √5 / 3) ^ 2 = (4 / 3) ^ 2 by linear_combination -4 / 9 * h5,
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- (3) 別解（加法定理）：S を最大にする x の値は 4√5/3（だけ）。 -/
theorem part3 : maximizers = {4 * √5 / 3} :=
  maximizers_eq_of_g_lt fun _ ht hne ↦ (g_lt ht hne).trans_eq g_eq.symm

end Alt.AdditionFormula

end NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem02
