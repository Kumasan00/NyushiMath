module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Triangle

/-!
# 横浜国立大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Humanities.Problem02

open MeasureTheory Real

/-- 直線 ℓ: y = √3x + k。 -/
def ℓ (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = √3 * p.1 + k}

/-- 円 (x - 1)² + y² = 1（C₁ はこの円の一部）。 -/
def circle₁ : Set (ℝ × ℝ) := {p | (p.1 - 1) ^ 2 + p.2 ^ 2 = 1}

/-- 曲線 C₁：円 (x - 1)² + y² = 1 のうち y ≥ 0 をみたす部分。 -/
def C₁ : Set (ℝ × ℝ) := {p | p ∈ circle₁ ∧ 0 ≤ p.2}

/-- 曲線 C₂: y = x² の式。 -/
def g (x : ℝ) : ℝ := x ^ 2

/-- 曲線 C₂: y = x²。 -/
def C₂ : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- C₂ の x = t における接線：点 (t, g(t)) を通り，傾きが微分係数 g'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv g t * (X.1 - t) + g t}

/-- (1) の条件：ℓ が y > 0 の範囲で C₁ に接し，接点が A：A は C₁ 上の y > 0 の点で，ℓ と
（C₁ を含む）円 (x - 1)² + y² = 1 の共有点は A だけ。 -/
def IsTangentC₁ (k : ℝ) (A : ℝ × ℝ) : Prop := A ∈ C₁ ∧ 0 < A.2 ∧ ℓ k ∩ circle₁ = {A}

/-- (2) の条件：ℓ が C₂ に接し，接点が B：ℓ は C₂ の x = t における接線で，B = (t, g(t))。 -/
def IsTangentC₂ (k : ℝ) (B : ℝ × ℝ) : Prop := ∃ t, ℓ k = tangent t ∧ B = (t, g t)

/-- 原点 O。 -/
def O : ℝ × ℝ := (0, 0)

/-- 点 A(1 - √3/2, 1/2)（(1) の答えを代入）。 -/
noncomputable def A : ℝ × ℝ := (1 - √3 / 2, 1 / 2)

/-- 点 B(√3/2, 3/4)（(2) の答えを代入）。 -/
noncomputable def B : ℝ × ℝ := (√3 / 2, 3 / 4)

/-- O と A を結ぶ C₁ 上の部分：x 座標が O と A の x 座標の間にある C₁ の点全体。 -/
noncomputable def arcOA : Set (ℝ × ℝ) := {p | p ∈ C₁ ∧ p.1 ∈ Set.Icc O.1 A.1}

/-- B と O を結ぶ C₂ 上の部分：x 座標が O と B の x 座標の間にある C₂ の点全体。 -/
noncomputable def arcBO : Set (ℝ × ℝ) := {p | p ∈ C₂ ∧ p.1 ∈ Set.Icc O.1 B.1}

/-- 図形の境界：O と A を結ぶ C₁ 上の部分，線分 AB，B と O を結ぶ C₂ 上の部分の和集合。 -/
noncomputable def boundary : Set (ℝ × ℝ) := arcOA ∪ segment ℝ A B ∪ arcBO

/-- (3) の図形：O と A を結ぶ C₁ 上の部分，線分 AB，B と O を結ぶ C₂ 上の部分で囲まれた図形。
境界上にない点のうち，境界を横切らずに行ける範囲（境界の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
noncomputable def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

/-- 円 (x - 1)² + y² = 1 を中心 (1, 0)，半径 1 の円の方程式の形に書き直したもの。 -/
theorem circle₁_eq : circle₁ = {Z : ℝ × ℝ | (Z.1 - 1) ^ 2 + (Z.2 - 0) ^ 2 = 1 ^ 2} := by
  ext Z
  simp only [circle₁, Set.mem_ofPred_eq, sub_zero, one_pow]

/-- ℓ と円が P だけを共有するのは，中心 (1, 0) と ℓ の距離 |√3 + k|/2 が半径 1 に等しく，P が中心
から ℓ に下ろした垂線の足 (1 - √3(√3 + k)/4, (√3 + k)/4) のとき。 -/
theorem inter_circle₁_eq_singleton_iff (k : ℝ) (P : ℝ × ℝ) :
    ℓ k ∩ circle₁ = {P} ↔
      |√3 + k| / 2 = 1 ∧ P = (1 - √3 * (√3 + k) / 4, (√3 + k) / 4) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : √(√3 ^ 2 + 1) = 2 := by
    rw [h3, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [circle₁_eq]
  refine (NyushiMath.inter_circle_eq_singleton_iff_slope √3 k 1 0 zero_le_one P).trans ?_
  rw [h4, h3]
  norm_num

/-- (1) ℓ が y > 0 の範囲で C₁ に接するのは k = 2 - √3 のときで，接点は A(1 - √3/2, 1/2)。 -/
theorem part1 :
    {q : ℝ × (ℝ × ℝ) | IsTangentC₁ q.1 q.2} = {(2 - √3, (1 - √3 / 2, 1 / 2))} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext ⟨k, P⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsTangentC₁]
  constructor
  · rintro ⟨-, hpos, hI⟩
    obtain ⟨hd, rfl⟩ := (inter_circle₁_eq_singleton_iff k P).1 hI
    -- 接点の y 座標 (√3 + k)/4 が正だから √3 + k = 2
    have hk0 : 0 < √3 + k := by
      simp only at hpos
      linarith
    rw [abs_of_pos hk0] at hd
    have hk : k = 2 - √3 := by linarith
    subst hk
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨?_, by norm_num⟩, by norm_num, ?_⟩
    · simp only [circle₁, Set.mem_ofPred_eq]
      nlinarith
    · refine (inter_circle₁_eq_singleton_iff _ _).2 ⟨?_, ?_⟩
      · norm_num
      · refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- y = x² の微分係数：g'(t) = 2t。 -/
theorem deriv_g (t : ℝ) : deriv g t = 2 * t := by
  unfold g
  simp

/-- ℓ が C₂ の x = t における接線に一致するのは，傾きについて √3 = 2t，y 切片について k = -t² の
とき。 -/
theorem ℓ_eq_tangent_iff (k t : ℝ) : ℓ k = tangent t ↔ √3 = 2 * t ∧ k = -t ^ 2 := by
  simp only [tangent, deriv_g, g]
  constructor
  · intro h
    -- 2点 (0, k)，(1, √3 + k) が接線上にある
    have h₀ : ((0 : ℝ), k) ∈ ℓ k := by simp [ℓ]
    have h₁ : ((1 : ℝ), √3 + k) ∈ ℓ k := by simp [ℓ]
    rw [h] at h₀ h₁
    simp only [Set.mem_ofPred_eq] at h₀ h₁
    constructor <;> nlinarith
  · rintro ⟨hs, hk⟩
    ext X
    simp only [ℓ, Set.mem_ofPred_eq, hs, hk]
    constructor <;> intro h <;> linear_combination h

/-- (2) ℓ が C₂ に接するのは k = -3/4 のときで，接点は B(√3/2, 3/4)。 -/
theorem part2 :
    {q : ℝ × (ℝ × ℝ) | IsTangentC₂ q.1 q.2} = {(-3 / 4, (√3 / 2, 3 / 4))} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext ⟨k, P⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsTangentC₂]
  constructor
  · rintro ⟨t, h, rfl⟩
    obtain ⟨hs, hk⟩ := (ℓ_eq_tangent_iff k t).1 h
    have ht : t = √3 / 2 := by linarith
    subst ht
    simp only [g, Prod.mk.injEq]
    refine ⟨?_, trivial, ?_⟩ <;> nlinarith
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨√3 / 2, (ℓ_eq_tangent_iff _ _).2 ⟨by ring, by nlinarith⟩, ?_⟩
    simp only [g, Prod.mk.injEq, true_and]
    nlinarith

/-- 1 < √3 < 2。 -/
theorem one_lt_sqrt_three_lt_two : 1 < √3 ∧ √3 < 2 := by
  constructor
  · rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) = √(2 ^ 2) by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- 円の y ≥ 0 の部分の高さは A の x 座標で 1/2：√(1 - (1 - √3/2 - 1)²) = 1/2。 -/
theorem sqrt_at_A : √(1 - (1 - √3 / 2 - 1) ^ 2) = 1 / 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show 1 - (1 - √3 / 2 - 1) ^ 2 = (1 / 2 : ℝ) ^ 2 by nlinarith,
    Real.sqrt_sq (by norm_num)]

/-- 弧 OA は 0 ≤ x ≤ 1 - √3/2 で y = √(1 - (x - 1)²) の部分。 -/
theorem mem_arcOA_iff (p : ℝ × ℝ) :
    p ∈ arcOA ↔ p.1 ∈ Set.Icc 0 (1 - √3 / 2) ∧ p.2 = √(1 - (p.1 - 1) ^ 2) := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  simp only [arcOA, C₁, circle₁, O, A, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hc, hy⟩, hx⟩
    refine ⟨hx, ?_⟩
    rw [show 1 - (p.1 - 1) ^ 2 = p.2 ^ 2 by linarith, Real.sqrt_sq hy]
  · rintro ⟨hx, hy⟩
    -- 0 ≤ x ≤ 2 だから根号の中は 0 以上
    have hr : 0 ≤ 1 - (p.1 - 1) ^ 2 := by nlinarith
    refine ⟨⟨?_, hy ▸ Real.sqrt_nonneg _⟩, hx⟩
    rw [hy, Real.sq_sqrt hr]
    ring

/-- 線分 AB は 1 - √3/2 ≤ x ≤ √3/2 で y = (√3 + 1)x/8 + (9 - √3)/16 の部分。 -/
theorem mem_segment_AB_iff (p : ℝ × ℝ) :
    p ∈ segment ℝ A B ↔
      p.1 ∈ Set.Icc (1 - √3 / 2) (√3 / 2) ∧ p.2 = (√3 + 1) / 8 * p.1 + (9 - √3) / 16 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √3 := one_lt_sqrt_three_lt_two.1
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    simp only [A, B, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith [hθ.1]
    · nlinarith [hθ.2]
    · linear_combination (1 / 16 - θ / 8) * h3
  · rintro ⟨hx, hy⟩
    -- θ = (x - (1 - √3/2))/(√3 - 1)
    have hd : 0 < √3 - 1 := by linarith
    refine ⟨(p.1 - (1 - √3 / 2)) / (√3 - 1),
      ⟨div_nonneg (by linarith [hx.1]) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [A, B, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      field_simp
      ring
    · simp only [A, B, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [hy]
      field_simp
      linear_combination (128 - 256 * p.1) * h3

/-- 弧 BO は 0 ≤ x ≤ √3/2 で y = x² の部分。 -/
theorem mem_arcBO_iff (p : ℝ × ℝ) : p ∈ arcBO ↔ p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 = p.1 ^ 2 := by
  simp only [arcBO, C₂, g, O, B, Set.mem_ofPred_eq]
  exact and_comm

/-- 境界は，0 ≤ x ≤ √3/2 で，下側の y = x² と，上側の（x ≤ 1 - √3/2 では弧 OA，それより右では
線分 AB）y = v(x) の部分。 -/
theorem mem_boundary_iff (p : ℝ × ℝ) : p ∈ boundary ↔ p.1 ∈ Set.Icc 0 (√3 / 2) ∧
    (p.2 = p.1 ^ 2 ∨ p.2 = if p.1 ≤ 1 - √3 / 2 then √(1 - (p.1 - 1) ^ 2)
      else (√3 + 1) / 8 * p.1 + (9 - √3) / 16) := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  simp only [boundary, Set.mem_union, mem_arcOA_iff, mem_segment_AB_iff, mem_arcBO_iff,
    Set.mem_Icc]
  constructor
  · rintro ((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩)
    · exact ⟨⟨hx.1, by linarith [hx.2]⟩, Or.inr (by rw [ite_eq_left hx.2, hy])⟩
    · refine ⟨⟨by linarith [hx.1], hx.2⟩, Or.inr ?_⟩
      split_ifs with h
      · -- x = 1 - √3/2 では，弧 OA と線分 AB はともに高さ 1/2
        have he : p.1 = 1 - √3 / 2 := le_antisymm h hx.1
        rw [hy, he, sqrt_at_A]
        linear_combination (-1 / 16 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      · exact hy
    · exact ⟨hx, Or.inl hy⟩
  · rintro ⟨hx, hy | hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · split_ifs at hy with h
      · exact Or.inl (Or.inl ⟨⟨hx.1, h⟩, hy⟩)
      · exact Or.inl (Or.inr ⟨⟨(not_le.1 h).le, hx.2⟩, hy⟩)

/-- 上側の境界 y = v(x) は連続（x = 1 - √3/2 で弧 OA と線分 AB の高さが 1/2 で一致する）。 -/
theorem continuous_upper : Continuous fun x : ℝ ↦ if x ≤ 1 - √3 / 2 then √(1 - (x - 1) ^ 2)
    else (√3 + 1) / 8 * x + (9 - √3) / 16 := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  rw [hx, sqrt_at_A]
  linear_combination (1 / 16 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- 0 < x < √3/2 では，放物線 y = x² は上側の境界より下にある。 -/
theorem sq_lt_upper {x : ℝ} (hx : x ∈ Set.Ioo 0 (√3 / 2)) :
    x ^ 2 < if x ≤ 1 - √3 / 2 then √(1 - (x - 1) ^ 2)
      else (√3 + 1) / 8 * x + (9 - √3) / 16 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  split_ifs with h
  · -- 0 < x < 1 で x⁴ < 2x - x²
    rw [Real.lt_sqrt (by positivity)]
    have hx1 : x < 1 := by linarith
    nlinarith [hx.1, mul_pos hx.1 hx.1, mul_pos (mul_pos hx.1 hx.1) hx.1]
  · -- (√3 + 1)x/8 + (9 - √3)/16 - x² = (√3/2 - x)(x - (1 - 3√3)/8)
    have hc : (1 - 3 * √3) / 8 < x := by linarith [hx.1]
    have := mul_pos (sub_pos.2 hx.2) (sub_pos.2 hc)
    nlinarith

/-- 図形は 0 ≤ x ≤ √3/2，x² ≤ y ≤ v(x) の部分。 -/
theorem region_eq : region = {p | p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 ∈ Set.Icc (p.1 ^ 2)
    (if p.1 ≤ 1 - √3 / 2 then √(1 - (p.1 - 1) ^ 2) else (√3 + 1) / 8 * p.1 + (9 - √3) / 16)} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  refine NyushiMath.closure_enclosed_arcs (u := fun x ↦ x ^ 2) (by fun_prop) continuous_upper
    mem_boundary_iff (by positivity) (fun x hx ↦ sq_lt_upper hx) ?_ ?_
  · -- O で一致
    simp only [ite_eq_left (show (0 : ℝ) ≤ 1 - √3 / 2 by linarith)]
    norm_num
  · -- B で一致
    simp only [ite_eq_right (show ¬ (√3 / 2 ≤ 1 - √3 / 2) by linarith)]
    linear_combination (3 / 16 : ℝ) * h3

/-- 弧 OA の下の面積：∫_0^{1-√3/2} √(1 - (x - 1)²) dx = π/12 - √3/8（中心角 π/6 の扇形から
直角三角形を除いた部分（中心角 π/3 の弓形の半分）。 -/
theorem integral_arc : ∫ x in (0 : ℝ)..1 - √3 / 2, √(1 - (x - 1) ^ 2) = π / 12 - √3 / 8 := by
  -- s = 1 - x と置換して ∫_{√3/2}^1 √(1 - s²) ds
  have h₁ := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - √3 / 2)
    (fun s : ℝ ↦ √(1 - s ^ 2)) 1
  have h₂ : (fun x : ℝ ↦ √(1 - (x - 1) ^ 2)) = fun x ↦ √(1 - (1 - x) ^ 2) := by
    funext x
    ring_nf
  have h₃ := NyushiMath.integral_sqrt_one_sub_sq_cos (φ := π / 6)
    ⟨by positivity, by linarith [pi_pos]⟩
  rw [cos_pi_div_six, sin_pi_div_six, intervalIntegral.integral_const_mul] at h₃
  rw [h₂, h₁]
  simp only [sub_zero, sub_sub_cancel]
  linarith

/-- 線分 AB の下の面積（台形）：∫_{1-√3/2}^{√3/2} ((√3 + 1)x/8 + (9 - √3)/16) dx = 5(√3 - 1)/8。 -/
theorem integral_segment :
    ∫ x in 1 - √3 / 2..√3 / 2, ((√3 + 1) / 8 * x + (9 - √3) / 16) = 5 * (√3 - 1) / 8 := by
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ (√3 + 1) / 8 * x).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- 放物線の下の面積：∫_0^{√3/2} x² dx = √3/8。 -/
theorem integral_parabola : ∫ x in (0 : ℝ)..√3 / 2, x ^ 2 = √3 / 8 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [integral_pow]
  linear_combination (√3 / 24 : ℝ) * h3

/-- (3) 囲まれた図形の面積は π/12 + (3√3 - 5)/8。 -/
theorem part3 : (volume region).toReal = π / 12 + (3 * √3 - 5) / 8 := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  have ha : (0 : ℝ) ≤ 1 - √3 / 2 := by linarith
  have hab : 1 - √3 / 2 ≤ √3 / 2 := by linarith
  have hv := continuous_upper
  set v := fun x : ℝ ↦ if x ≤ 1 - √3 / 2 then √(1 - (x - 1) ^ 2)
    else (√3 + 1) / 8 * x + (9 - √3) / 16 with hv_def
  -- 0 ≤ x ≤ √3/2 で x² ≤ v(x)
  have hle : ∀ x ∈ Set.Icc 0 (√3 / 2), x ^ 2 ≤ v x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      simp [hv_def, ha]
    rcases eq_or_lt_of_le hx.2 with h' | h'
    · rw [h']
      simp only [hv_def, ite_eq_right (show ¬ (√3 / 2 ≤ 1 - √3 / 2) by linarith)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    exact (sq_lt_upper ⟨h, h'⟩).le
  have hsq : Continuous fun x : ℝ ↦ x ^ 2 := by fun_prop
  -- 面積は ∫_0^{√3/2} (v(x) - x²) dx
  have harea := NyushiMath.area_between (f := fun x ↦ x ^ 2) (g := v) (a := 0) (b := √3 / 2)
    hsq.measurable hv.measurable (by positivity) hsq.integrableOn_Icc hv.integrableOn_Icc hle
  rw [region_eq]
  refine harea.trans ?_
  -- ∫_0^{√3/2} v(x) dx を x = 1 - √3/2 で弧 OA の部分と線分 AB の部分に分ける
  have hOA : ∫ x in (0 : ℝ)..1 - √3 / 2, v x = ∫ x in (0 : ℝ)..1 - √3 / 2, √(1 - (x - 1) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le ha] at hx
    simp only [hv_def, ite_eq_left hx.2]
  have hAB : ∫ x in 1 - √3 / 2..√3 / 2, v x =
      ∫ x in 1 - √3 / 2..√3 / 2, ((√3 + 1) / 8 * x + (9 - √3) / 16) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    simp only [hv_def]
    split_ifs with h
    · have he : x = 1 - √3 / 2 := le_antisymm h hx.1
      rw [he, sqrt_at_A]
      linear_combination (1 / 16 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    · rfl
  rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (hsq.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 - √3 / 2)
      (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    hOA, hAB, integral_arc, integral_segment, integral_parabola]
  ring

namespace Alt.Sector

open Pointwise in
/-- (3) の別解で使う：O'(1, 0) を中心とする半径 1，中心角 π/6 の扇形 O'OA（O' からの距離が 1 以下で，
O' から見た偏角が 5π/6 以上 π 以下の点全体）の面積は π · 1² · (π/6)/(2π) = π/12。 -/
theorem volume_sector :
    (volume {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
      p = (1 + ρ * cos θ, ρ * sin θ)}).toReal = π / 12 := by
  -- O' を原点に移す平行移動で，原点を中心とする扇形に帰着する
  have h : {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
      p = (1 + ρ * cos θ, ρ * sin θ)} = ((1 : ℝ), (0 : ℝ)) +ᵥ
        {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
          p = (ρ * cos θ, ρ * sin θ)} := by
    ext p
    simp only [Set.mem_vadd_set, Set.mem_ofPred_eq, vadd_eq_add]
    constructor
    · rintro ⟨ρ, hρ, θ, hθ, rfl⟩
      exact ⟨_, ⟨ρ, hρ, θ, hθ, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨ρ, hρ, θ, hθ, rfl⟩, rfl⟩
      exact ⟨ρ, hρ, θ, hθ, by simp⟩
  have hpi := pi_pos
  rw [h, measure_vadd, NyushiMath.volume_sector zero_le_one (by linarith) (by linarith),
    ENNReal.toReal_ofReal (by nlinarith)]
  ring

/-- (3) の別解で使う：△ABO' の面積は (5√3 - 4)/16。O'A→ = (-√3/2, 1/2)，O'B→ = (√3/2 - 1, 3/4)
から ½|(-√3/2)(3/4) - (√3/2 - 1)(1/2)| で求める（模範解答では，O' を通る直線 AO' と B の距離
(5√3 - 4)/8 と AO' = 1 から求めている）。 -/
theorem volume_triangle :
    (volume (convexHull ℝ {A, B, ((1 : ℝ), (0 : ℝ))})).toReal = (5 * √3 - 4) / 16 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  rw [NyushiMath.area_triangle]
  simp only [A, B]
  rw [show (√3 / 2 - (1 - √3 / 2)) * (0 - 1 / 2) - (1 - (1 - √3 / 2)) * (3 / 4 - 1 / 2) =
    -((5 * √3 - 4) / 8) by ring, abs_neg, abs_of_pos (by linarith)]
  ring

/-- (3) の別解で使う：線分 OO'，線分 O'B，B と O を結ぶ C₂ 上の部分で囲まれた図形 D の面積は
3/8 - √3/16。B から x 軸に下ろした垂線で，0 ≤ x ≤ √3/2，0 ≤ y ≤ x² の部分と三角形 B(√3/2, 0)O' に
分けて，√3/8 + ½(1 - √3/2)(3/4) と求める。 -/
theorem volume_D :
    (volume ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 ∈ Set.Icc 0 (p.1 ^ 2)} ∪
      convexHull ℝ {B, (√3 / 2, 0), ((1 : ℝ), (0 : ℝ))})).toReal = 3 / 8 - √3 / 16 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  have hsq : Continuous fun x : ℝ ↦ x ^ 2 := by fun_prop
  -- 放物線の下の部分はコンパクト
  have hK : IsCompact {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 ∈ Set.Icc 0 (p.1 ^ 2)} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      (NyushiMath.isBounded_between continuous_const hsq 0 (√3 / 2))
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hsq.comp continuous_fst)))
  -- 三角形は x ≥ √3/2 の側にある
  have hT : convexHull ℝ {B, (√3 / 2, 0), ((1 : ℝ), (0 : ℝ))} ⊆ {p : ℝ × ℝ | √3 / 2 ≤ p.1} := by
    refine convexHull_min ?_ ?_
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · simp [B]
      · simp
      · simp only [Set.mem_ofPred_eq]
        linarith
    · exact (convex_Ici _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  rw [NyushiMath.volume_union_of_inter_subset_line hK
      ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)) (a := 1) (b := 0) (Or.inl one_ne_zero)
      (√3 / 2)
      fun p hp ↦ by
        simp only [Set.mem_ofPred_eq, one_mul, zero_mul, add_zero]
        exact le_antisymm hp.1.1.2 (hT hp.2),
    NyushiMath.area_between measurable_const hsq.measurable (by positivity)
      (integrableOn_const (by simp)) hsq.integrableOn_Icc fun x _ ↦ sq_nonneg x,
    NyushiMath.area_triangle]
  simp only [B]
  rw [intervalIntegral.integral_sub (hsq.intervalIntegrable _ _) intervalIntegrable_const,
    integral_parabola, intervalIntegral.integral_const, smul_eq_mul, mul_zero, sub_zero,
    show (√3 / 2 - √3 / 2) * (0 - 3 / 4) - (1 - √3 / 2) * (0 - 3 / 4) = 3 / 4 * (1 - √3 / 2)
      by ring, abs_of_pos (by nlinarith)]
  ring

/-- (3) の別解で使う：囲まれた図形と D を合わせると，扇形 O'OA と △ABO' を合わせたものになり，
どちらの合わせ方も重なりは面積 0 の線（弧 BO，線分 AO'）だけだから，
（図形の面積）+（D の面積）=（扇形 O'OA の面積）+（△ABO' の面積）。 -/
theorem area_add_D :
    (volume region).toReal +
      (volume ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 ∈ Set.Icc 0 (p.1 ^ 2)} ∪
        convexHull ℝ {B, (√3 / 2, 0), ((1 : ℝ), (0 : ℝ))})).toReal =
      (volume {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
        p = (1 + ρ * cos θ, ρ * sin θ)}).toReal +
      (volume (convexHull ℝ {A, B, ((1 : ℝ), (0 : ℝ))})).toReal := by
  sorry

/-- (3) 別解（扇形と三角形）：囲まれた図形の面積は
（扇形 O'OA の面積）+（△ABO' の面積）-（D の面積）= π/12 + (3√3 - 5)/8。 -/
theorem part3 : (volume region).toReal = π / 12 + (3 * √3 - 5) / 8 := by
  have h := area_add_D
  rw [volume_D, volume_sector, volume_triangle] at h
  linarith

end Alt.Sector

end NyushiMath.YNU.Y2026.Humanities.Problem02
