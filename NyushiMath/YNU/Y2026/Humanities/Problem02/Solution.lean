module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Circle
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Graph
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Sphere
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
  -- 接線は y = 2tx - t²
  rw [show tangent t = {X : ℝ × ℝ | X.2 = 2 * t * X.1 + -t ^ 2} by
    ext X
    simp only [tangent, deriv_g, g, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h]
  exact NyushiMath.line_eq_line_iff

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
  -- 円 (x - 1)² + y² = 1 の y ≥ 0 の部分は y = √(1 - (x - 1)²)
  have h := NyushiMath.circle_upper_iff (a := 1) (b := 0) (r := 1) (x := p.1) (y := p.2)
  simp only [sub_zero, one_pow, zero_add] at h
  simp only [arcOA, C₁, circle₁, O, A, Set.mem_ofPred_eq, Set.mem_Icc, h]
  constructor
  · rintro ⟨⟨-, hy⟩, hx⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    -- 0 ≤ x ≤ 2 だから (x - 1)² ≤ 1
    exact ⟨⟨by nlinarith, hy⟩, hx⟩

/-- 線分 AB は 1 - √3/2 ≤ x ≤ √3/2 で y = (√3 + 1)x/8 + (9 - √3)/16 の部分。 -/
theorem mem_segment_AB_iff (p : ℝ × ℝ) :
    p ∈ segment ℝ A B ↔
      p.1 ∈ Set.Icc (1 - √3 / 2) (√3 / 2) ∧ p.2 = (√3 + 1) / 8 * p.1 + (9 - √3) / 16 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √3 := one_lt_sqrt_three_lt_two.1
  -- A，B はともに直線 y = (√3 + 1)x/8 + (9 - √3)/16 上にある
  rw [NyushiMath.segment_eq_of_snd_eq (m := (√3 + 1) / 8) (k := (9 - √3) / 16)
    (by simp only [A]; linear_combination (1 / 16) * h3)
    (by simp only [B]; linear_combination (-1 / 16) * h3),
    Set.mem_ofPred_eq, Set.uIcc_of_le (by simp only [A, B]; linarith)]
  rfl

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

/-- 0 ≤ x ≤ √3/2 では，放物線 y = x² は上側の境界以下にある（O，B では一致する）。 -/
theorem sq_le_upper {x : ℝ} (hx : x ∈ Set.Icc 0 (√3 / 2)) :
    x ^ 2 ≤ if x ≤ 1 - √3 / 2 then √(1 - (x - 1) ^ 2)
      else (√3 + 1) / 8 * x + (9 - √3) / 16 := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h
    simp [show (0 : ℝ) ≤ 1 - √3 / 2 by linarith]
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · rw [h', ite_eq_right (show ¬ (√3 / 2 ≤ 1 - √3 / 2) by linarith)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  exact (sq_lt_upper ⟨h, h'⟩).le

/-- 図形は 0 ≤ x ≤ √3/2，x² ≤ y ≤ v(x) の部分。 -/
theorem region_eq : region = {p | p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 ∈ Set.Icc (p.1 ^ 2)
    (if p.1 ≤ 1 - √3 / 2 then √(1 - (p.1 - 1) ^ 2) else (√3 + 1) / 8 * p.1 + (9 - √3) / 16)} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  refine NyushiMath.closure_enclosed_arcs (u := fun x ↦ x ^ 2) (by fun_prop)
    continuous_upper.continuousOn mem_boundary_iff (by positivity) (fun x hx ↦ sq_lt_upper hx) ?_ ?_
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
  have hle : ∀ x ∈ Set.Icc 0 (√3 / 2), x ^ 2 ≤ v x := fun _ ↦ sq_le_upper
  have hsq : Continuous fun x : ℝ ↦ x ^ 2 := by fun_prop
  -- 面積は ∫_0^{√3/2} (v(x) - x²) dx
  have harea := NyushiMath.area_between (f := fun x ↦ x ^ 2) (g := v) (a := 0) (b := √3 / 2)
      (by positivity) hsq.integrableOn_Icc hv.integrableOn_Icc hle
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

/-- (3) の別解で使う：O'(1, 0) を中心とする半径 1，中心角 π/6 の扇形 O'OA（O' からの距離が 1 以下で，
O' から見た偏角が 5π/6 以上 π 以下の点全体）の面積は π · 1² · (π/6)/(2π) = π/12。 -/
theorem volume_sector :
    (volume {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
      p = (1 + ρ * cos θ, ρ * sin θ)}).toReal = π / 12 := by
  have hpi := pi_pos
  have h := NyushiMath.volume_sector_center (1, 0) zero_le_one (α := 5 * π / 6) (β := π)
    (by linarith) (by linarith)
  simp only [zero_add] at h
  rw [h, ENNReal.toReal_ofReal (by nlinarith)]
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
  have hK : IsCompact {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 ∈ Set.Icc 0 (p.1 ^ 2)} :=
    NyushiMath.isCompact_between continuousOn_const hsq.continuousOn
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
    NyushiMath.area_between (by positivity)
      (integrableOn_const (by simp)) hsq.integrableOn_Icc fun x _ ↦ sq_nonneg x,
    NyushiMath.area_triangle]
  simp only [B]
  rw [intervalIntegral.integral_sub (hsq.intervalIntegrable _ _) intervalIntegrable_const,
    integral_parabola, intervalIntegral.integral_const, smul_eq_mul, mul_zero, sub_zero,
    show (√3 / 2 - √3 / 2) * (0 - 3 / 4) - (1 - √3 / 2) * (0 - 3 / 4) = 3 / 4 * (1 - √3 / 2)
      by ring, abs_of_pos (by nlinarith)]
  ring

/-- (3) の別解で使う：扇形 O'OA は，円の周と内部のうち y ≥ 0 で，直線 AO' : x + √3y = 1 の
下側（境界を含む）にある部分。 -/
theorem mem_sector_iff (p : ℝ × ℝ) :
    p ∈ {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
      p = (1 + ρ * cos θ, ρ * sin θ)} ↔
      (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2 ∧ p.1 + √3 * p.2 ≤ 1 := by
  have hpi := pi_pos
  have h := NyushiMath.sector_eq_disk_inter_halfPlanes (1, 0) zero_le_one (α := 5 * π / 6)
    (β := π) (by linarith) (by linarith)
  simp only [zero_add, sub_zero, one_pow, cos_pi, sin_pi,
    show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_six,
    sin_pi_div_six] at h
  rw [show 5 * π / 6 = π - π / 6 by ring, h, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linarith, by linarith⟩

/-- (3) の別解で使う：△ABO' は，直線 AO' : x + √3y = 1 の上側，直線 AB の下側，直線 O'B の左側
（いずれも境界を含む）の共通部分。 -/
theorem mem_triangle_iff (p : ℝ × ℝ) :
    p ∈ convexHull ℝ {A, B, ((1 : ℝ), (0 : ℝ))} ↔
      1 ≤ p.1 + √3 * p.2 ∧ p.2 ≤ (√3 + 1) / 8 * p.1 + (9 - √3) / 16 ∧
        (1 - √3 / 2) * p.2 ≤ 3 / 4 * (1 - p.1) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  have hΔ : 0 < (5 * √3 - 4) / 8 := by linarith
  have hw : 0 < √3 - 1 := by linarith
  rw [NyushiMath.mem_convexHull_triangle_iff_cross (Δ := -((5 * √3 - 4) / 8))
    (by simp only [A, B]; ring) (by linarith)]
  simp only [A, B, neg_mul, ← mul_neg, mul_nonneg_iff_of_pos_left hΔ]
  constructor
  · rintro ⟨g1, g2, g3⟩
    refine ⟨by linarith, ?_, by linarith⟩
    refine le_of_mul_le_mul_left ?_ hw
    linear_combination g3 + (1 / 16 - p.1 / 8) * h3
  · rintro ⟨g1, g2, g3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left g2 hw.le
    linear_combination this + (p.1 / 8 - 1 / 16) * h3

/-- (3) の別解で使う：三角形 B(√3/2, 0)O' は，x ≥ √3/2，y ≥ 0 で，直線 O'B の左側（境界を含む）に
ある部分。 -/
theorem mem_right_triangle_iff (p : ℝ × ℝ) :
    p ∈ convexHull ℝ {B, (√3 / 2, 0), ((1 : ℝ), (0 : ℝ))} ↔
      √3 / 2 ≤ p.1 ∧ 0 ≤ p.2 ∧ (1 - √3 / 2) * p.2 ≤ 3 / 4 * (1 - p.1) := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  have hw : 0 < 1 - √3 / 2 := by linarith
  have hΔ : 0 < 3 / 4 * (1 - √3 / 2) := by linarith
  rw [NyushiMath.mem_convexHull_triangle_iff_cross (Δ := 3 / 4 * (1 - √3 / 2))
    (by simp only [B]; ring) hΔ.ne']
  simp only [B, mul_nonneg_iff_of_pos_left hΔ]
  constructor
  · rintro ⟨g1, g2, g3⟩
    exact ⟨by linarith, nonneg_of_mul_nonneg_right (by linarith) hw, by linarith⟩
  · rintro ⟨g1, g2, g3⟩
    exact ⟨by linarith [mul_nonneg hw.le g2], by linarith, by linarith⟩

/-- (3) の別解で使う：囲まれた図形と D の和集合は，扇形 O'OA と △ABO' の和集合に等しい。 -/
theorem region_union_D :
    region ∪ ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (√3 / 2) ∧ p.2 ∈ Set.Icc 0 (p.1 ^ 2)} ∪
        convexHull ℝ {B, (√3 / 2, 0), ((1 : ℝ), (0 : ℝ))}) =
      {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
        p = (1 + ρ * cos θ, ρ * sin θ)} ∪ convexHull ℝ {A, B, ((1 : ℝ), (0 : ℝ))} := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  rw [region_eq]
  ext ⟨x, y⟩
  rw [Set.mem_union, Set.mem_union, Set.mem_union, mem_sector_iff, mem_triangle_iff,
    mem_right_triangle_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  -- 囲まれた図形と，D の放物線の下の部分を合わせると 0 ≤ x ≤ √3/2，0 ≤ y ≤ v(x) の部分
  rw [← or_assoc]
  have hlow : (((0 ≤ x ∧ x ≤ √3 / 2) ∧ x ^ 2 ≤ y ∧ y ≤ if x ≤ 1 - √3 / 2 then √(1 - (x - 1) ^ 2)
      else (√3 + 1) / 8 * x + (9 - √3) / 16) ∨ (0 ≤ x ∧ x ≤ √3 / 2) ∧ 0 ≤ y ∧ y ≤ x ^ 2) ↔
      (0 ≤ x ∧ x ≤ √3 / 2) ∧ 0 ≤ y ∧ y ≤ if x ≤ 1 - √3 / 2 then √(1 - (x - 1) ^ 2)
        else (√3 + 1) / 8 * x + (9 - √3) / 16 := by
    constructor
    · rintro (⟨hx, hy1, hy2⟩ | ⟨hx, hy1, hy2⟩)
      · exact ⟨hx, (sq_nonneg x).trans hy1, hy2⟩
      · exact ⟨hx, hy1, hy2.trans (sq_le_upper hx)⟩
    · rintro ⟨hx, hy1, hy2⟩
      rcases le_total (x ^ 2) y with h | h
      · exact Or.inl ⟨hx, h, hy2⟩
      · exact Or.inr ⟨hx, hy1, h⟩
  rw [hlow]
  constructor
  · rintro (⟨⟨hx0, hx1⟩, hy0, hy⟩ | ⟨hx, hy0, hy⟩)
    · split_ifs at hy with hxa
      · -- x ≤ 1 - √3/2 のとき，円の内部で y ≤ 1/2 だから扇形の点
        have hd := (Real.le_sqrt hy0 (by nlinarith)).1 hy
        have hy' : y ≤ 1 / 2 := by nlinarith
        exact Or.inl ⟨by linarith, hy0, by nlinarith⟩
      · -- 1 - √3/2 < x ≤ √3/2 のとき，直線 AO' の下側なら扇形，上側なら三角形の点
        rcases le_total (x + √3 * y) 1 with h | h
        · refine Or.inl ⟨?_, hy0, h⟩
          have : (√3 * y) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          nlinarith
        · exact Or.inr ⟨h, hy, by nlinarith⟩
    · have hy' : y ≤ 3 / 4 := by nlinarith
      rcases le_total (x + √3 * y) 1 with h | h
      · refine Or.inl ⟨?_, hy0, h⟩
        have : (√3 * y) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
      · exact Or.inr ⟨h, by nlinarith, hy⟩
  · rintro (⟨hd, hy0, h⟩ | ⟨h, hy, hB⟩)
    · have hx0 : 0 ≤ x := by nlinarith
      have hx1 : x ≤ 1 := by nlinarith
      rcases le_total x (√3 / 2) with hx | hx
      · refine Or.inl ⟨⟨hx0, hx⟩, hy0, ?_⟩
        split_ifs with hxa
        · exact Real.le_sqrt_of_sq_le (by linarith)
        · nlinarith
      · refine Or.inr ⟨hx, hy0, ?_⟩
        nlinarith
    · -- 三角形の点は 1 - √3/2 ≤ x ≤ 1，y ≥ 0 を満たす
      have hx1 : x ≤ 1 := by nlinarith
      have hy0 : 0 ≤ y := by nlinarith
      have hxa : 1 - √3 / 2 ≤ x := by nlinarith
      rcases le_total x (√3 / 2) with hx | hx
      · refine Or.inl ⟨⟨by linarith, hx⟩, hy0, ?_⟩
        split_ifs with hxa'
        · obtain rfl : x = 1 - √3 / 2 := le_antisymm hxa' hxa
          rw [sqrt_at_A]
          linarith
        · exact hy
      · exact Or.inr ⟨hx, hy0, hB⟩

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
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨h1, h2⟩ := one_lt_sqrt_three_lt_two
  have hsq : Continuous fun x : ℝ ↦ x ^ 2 := by fun_prop
  have hK : IsCompact region := by
    rw [region_eq]
    exact NyushiMath.isCompact_between hsq.continuousOn continuous_upper.continuousOn
  have hD := (NyushiMath.isCompact_between (a := 0) (b := √3 / 2)
    (continuousOn_const (c := (0 : ℝ))) hsq.continuousOn).union
    ((Set.toFinite {B, (√3 / 2, 0), ((1 : ℝ), (0 : ℝ))}).isCompact_convexHull (𝕜 := ℝ))
  -- 扇形は長方形 0 ≤ ρ ≤ 1，5π/6 ≤ θ ≤ π の連続写像による像なのでコンパクト
  have hS : IsCompact {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ θ ∈ Set.Icc (5 * π / 6) π,
      p = (1 + ρ * cos θ, ρ * sin θ)} := by
    convert (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (5 * π / 6) π)).image
      (f := fun q : ℝ × ℝ ↦ (1 + q.1 * cos q.2, q.1 * sin q.2)) (by fun_prop) using 1
    ext p
    constructor
    · rintro ⟨ρ, hρ, θ, hθ, rfl⟩
      exact ⟨(ρ, θ), ⟨hρ, hθ⟩, rfl⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
      exact ⟨ρ, hρ, θ, hθ, rfl⟩
  have hT : IsCompact (convexHull ℝ {A, B, ((1 : ℝ), (0 : ℝ))}) :=
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  -- 図形と D の重なりは放物線 y = x² の上，扇形と三角形の重なりは直線 AO' の上にある
  rw [← NyushiMath.volume_union_of_inter_subset_graph hK hD hsq.measurable MeasurableSet.univ,
    ← NyushiMath.volume_union_of_inter_subset_line hS hT (a := 1) (b := √3) (Or.inl one_ne_zero) 1,
    region_union_D]
  · rintro p ⟨hp, hp'⟩
    have g1 := ((mem_sector_iff p).1 hp).2.2
    have g2 := ((mem_triangle_iff p).1 hp').1
    simp only [Set.mem_ofPred_eq, one_mul]
    exact le_antisymm g1 g2
  · rintro p ⟨hp, hp'⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rw [region_eq] at hp
    obtain ⟨⟨hx0, hx1⟩, hy1, hy2⟩ := hp
    rcases hp' with hp' | hp'
    · exact le_antisymm hp'.2.2 hy1
    · -- 三角形の部分とは点 B でしか重ならない
      have hx : p.1 = √3 / 2 := le_antisymm hx1 ((mem_right_triangle_iff p).1 hp').1
      rw [hx, ite_eq_right (show ¬ (√3 / 2 ≤ 1 - √3 / 2) by linarith)] at hy2
      rw [hx] at hy1 ⊢
      exact le_antisymm (by nlinarith) hy1

/-- (3) 別解（扇形と三角形）：囲まれた図形の面積は
（扇形 O'OA の面積）+（△ABO' の面積）-（D の面積）= π/12 + (3√3 - 5)/8。 -/
theorem part3 : (volume region).toReal = π / 12 + (3 * √3 - 5) / 8 := by
  have h := area_add_D
  rw [volume_D, volume_sector, volume_triangle] at h
  linarith

end Alt.Sector

end NyushiMath.YNU.Y2026.Humanities.Problem02
