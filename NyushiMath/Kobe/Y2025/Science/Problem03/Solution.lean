module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 神戸大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem03

open MeasureTheory Real

/-- 曲線 C：媒介変数 θ を用いて x = sin θ，y = cos θ + |sin θ|（0 ≤ θ ≤ 2π）で表される点
(x, y) 全体。 -/
noncomputable def C : Set (ℝ × ℝ) := (fun θ ↦ (sin θ, cos θ + |sin θ|)) '' Set.Icc 0 (2 * π)

/-- 曲線 C で囲まれた部分：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）
が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ p)}

/-- C は y 軸に関して対称：θ を 2π - θ に替えると，x = sin θ は符号だけが変わり，
y = cos θ + |sin θ| は変わらない。 -/
theorem neg_mem_C {x y : ℝ} (h : (x, y) ∈ C) : (-x, y) ∈ C := by
  obtain ⟨θ, ⟨h₀, h₁⟩, he⟩ := h
  simp only [Prod.mk.injEq] at he
  refine ⟨2 * π - θ, ⟨by linarith, by linarith⟩, ?_⟩
  dsimp only
  rw [sin_two_pi_sub, cos_two_pi_sub, abs_neg, ← he.1, ← he.2]

/-- C の点は，c = cos θ とおくと x² + c² = 1，y = |x| + c を満たす点 (x, y) 全体：
x = sin θ のとき |sin θ| = |x| で，逆に x² + c² = 1 なら sin θ = x，cos θ = c となる θ が
0 ≤ θ ≤ 2π にとれる（x ≥ 0 なら θ = arccos c，x < 0 なら θ = 2π - arccos c）。 -/
theorem mem_C_iff_exists {x y : ℝ} : (x, y) ∈ C ↔ ∃ c, x ^ 2 + c ^ 2 = 1 ∧ y = |x| + c := by
  constructor
  · rintro ⟨θ, -, he⟩
    simp only [Prod.mk.injEq] at he
    exact ⟨cos θ, by rw [← he.1, sin_sq_add_cos_sq], by rw [← he.1, ← he.2, add_comm]⟩
  · rintro ⟨c, hc, rfl⟩
    have hc₁ : -1 ≤ c := by nlinarith
    have hc₂ : c ≤ 1 := by nlinarith
    -- sin (arccos c) = √(1 - c²) = √(x²) = |x|
    have hs : sin (arccos c) = |x| := by
      rw [sin_arccos, show 1 - c ^ 2 = x ^ 2 by linarith, sqrt_sq_eq_abs]
    have hπ := arccos_le_pi c
    have h0 := arccos_nonneg c
    rcases le_or_gt 0 x with hx | hx
    · refine ⟨arccos c, ⟨h0, by linarith [pi_pos]⟩, ?_⟩
      dsimp only
      rw [cos_arccos hc₁ hc₂, hs, abs_abs, abs_of_nonneg hx, add_comm]
    · refine ⟨2 * π - arccos c, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only
      rw [sin_two_pi_sub, cos_two_pi_sub, cos_arccos hc₁ hc₂, hs, abs_neg, abs_abs,
        abs_of_neg hx, neg_neg, add_comm]

/-- C は -1 ≤ x ≤ 1 における2曲線 y = |x| + √(1 - x²)，y = |x| - √(1 - x²) からなる：
x² + c² = 1 のとき c = ±√(1 - x²)。 -/
theorem mem_C_iff {x y : ℝ} :
    (x, y) ∈ C ↔ x ∈ Set.Icc (-1) 1 ∧ (y = |x| + √(1 - x ^ 2) ∨ y = |x| - √(1 - x ^ 2)) := by
  rw [mem_C_iff_exists]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h : √(1 - x ^ 2) = |c| := by rw [show 1 - x ^ 2 = c ^ 2 by linarith, sqrt_sq_eq_abs]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [h]
    rcases abs_choice c with h' | h'
    · exact Or.inl (by rw [h'])
    · exact Or.inr (by rw [h']; ring)
  · rintro ⟨⟨hx₁, hx₂⟩, h | h⟩
    · -- 1 - x² ≥ 0 だから (√(1 - x²))² = 1 - x²
      refine ⟨√(1 - x ^ 2), ?_, h⟩
      rw [sq_sqrt (by nlinarith)]
      ring
    · refine ⟨-√(1 - x ^ 2), ?_, by rw [h]; ring⟩
      rw [neg_sq, sq_sqrt (by nlinarith)]
      ring

/-- 2曲線 y = |x| ± √(1 - x²)（-1 ≤ x ≤ 1）が一致するのは √(1 - x²) = 0，すなわち x = ±1 のとき。 -/
theorem upper_eq_lower_iff {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |x| + √(1 - x ^ 2) = |x| - √(1 - x ^ 2) ↔ x = -1 ∨ x = 1 := by
  have h₀ : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  constructor
  · intro h
    have h' : √(1 - x ^ 2) = 0 := by linarith
    rw [sqrt_eq_zero h₀] at h'
    have : (x + 1) * (x - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- a = |x|，b = √(1 - x²)（-1 ≤ x ≤ 1）とおくと a² + b² = 1 だから，
(a + b)² + (a - b)² = 2(a² + b²) = 2。 -/
theorem upper_sq_add_sq {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    (|x| + √(1 - x ^ 2)) ^ 2 + (|x| - √(1 - x ^ 2)) ^ 2 = 2 := by
  have h₀ : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have := sq_sqrt h₀
  have := sq_abs x
  nlinarith

/-- 上側の曲線は -1 ≤ x ≤ 1 で y ≤ √2：(a + b)² = 2 - (a - b)² ≤ 2（a = |x|，b = √(1 - x²)）。 -/
theorem upper_le_sqrt_two {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : |x| + √(1 - x ^ 2) ≤ √2 := by
  have h := upper_sq_add_sq hx
  apply abs_le_of_sq_le_sq' _ (sqrt_nonneg 2) |>.2
  rw [sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (|x| - √(1 - x ^ 2))]

/-- 上側の曲線が y = √2 に達するのは (a - b)² = 0，すなわち |x| = √(1 - x²)，x = ±1/√2 のとき。 -/
theorem upper_eq_sqrt_two_iff {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |x| + √(1 - x ^ 2) = √2 ↔ x = -(1 / √2) ∨ x = 1 / √2 := by
  have h₀ : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt zero_le_two, one_pow]
  constructor
  · intro h
    have h' := upper_sq_add_sq hx
    rw [h, sq_sqrt zero_le_two] at h'
    -- |x| = √(1 - x²) だから x² = 1 - x²
    have he : |x| = √(1 - x ^ 2) := by nlinarith [sq_nonneg (|x| - √(1 - x ^ 2))]
    have hx2 : x ^ 2 = (1 / √2) ^ 2 := by
      have : x ^ 2 = 1 - x ^ 2 := by
        calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
          _ = 1 - x ^ 2 := by rw [he, sq_sqrt h₀]
      rw [hs]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro h
    have hx2 : x ^ 2 = 1 / 2 := by rcases h with rfl | rfl <;> simp
    have habs : |x| = 1 / √2 := by rcases h with rfl | rfl <;> simp
    rw [hx2, habs, show (1 : ℝ) - 1 / 2 = (1 / √2) ^ 2 by rw [hs]; norm_num,
      sqrt_sq (by positivity)]
    field_simp
    rw [sq_sqrt zero_le_two]
    norm_num

/-- -1 ≤ x ≤ 1 のとき √(1 - x²) ≤ 1：√(1 - x²) ≥ 0 で (√(1 - x²))² = 1 - x² ≤ 1。 -/
theorem sqrt_one_sub_sq_le_one {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : √(1 - x ^ 2) ≤ 1 := by
  have h₀ : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  nlinarith [sq_sqrt h₀, sqrt_nonneg (1 - x ^ 2), sq_nonneg x]

/-- 下側の曲線は -1 ≤ x ≤ 1 で y ≥ -1：|x| ≥ 0，√(1 - x²) ≤ 1。 -/
theorem neg_one_le_lower {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : -1 ≤ |x| - √(1 - x ^ 2) := by
  linarith [abs_nonneg x, sqrt_one_sub_sq_le_one hx]

/-- 下側の曲線が y = -1 となるのは x = 0 のときだけ：等号には |x| = 0 が要る。 -/
theorem lower_eq_neg_one_iff {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |x| - √(1 - x ^ 2) = -1 ↔ x = 0 := by
  constructor
  · intro h
    have h' := sqrt_one_sub_sq_le_one hx
    exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg x))
  · rintro rfl
    norm_num

/-- (1) C は y 軸に関して対称で，-1 ≤ x ≤ 1 における上側の曲線 y = |x| + √(1 - x²) と下側の曲線
y = |x| - √(1 - x²) からなり，両者は x = ±1 の点 (-1, 1)，(1, 1) でつながる。上側は (0, 1) を
通り，x = ±1/√2 で最高点 (±1/√2, √2) に達する。下側は x = 0 で最も低くなり，その点は (0, -1)。 -/
theorem part1 :
    let upper : ℝ → ℝ := fun x ↦ |x| + √(1 - x ^ 2)
    let lower : ℝ → ℝ := fun x ↦ |x| - √(1 - x ^ 2)
    (∀ x y, (x, y) ∈ C ↔ (-x, y) ∈ C) ∧
      C = {p | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 = upper p.1} ∪
        {p | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 = lower p.1} ∧
      {x ∈ Set.Icc (-1) 1 | upper x = lower x} = {-1, 1} ∧ upper (-1) = 1 ∧ upper 1 = 1 ∧
      upper 0 = 1 ∧
      {x ∈ Set.Icc (-1) 1 | IsMaxOn upper (Set.Icc (-1) 1) x} = {-(1 / √2), 1 / √2} ∧
      upper (1 / √2) = √2 ∧
      {x ∈ Set.Icc (-1) 1 | IsMinOn lower (Set.Icc (-1) 1) x} = {0} ∧ lower 0 = -1 := by
  intro upper lower
  have h1 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_le_sqrt (by norm_num)
  have hmem : 1 / √2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(by positivity : (0 : ℝ) ≤ 1 / √2)],
      (div_le_one (by positivity)).2 h1⟩
  have hmax : upper (1 / √2) = √2 := (upper_eq_sqrt_two_iff hmem).2 (Or.inr rfl)
  refine ⟨fun x y ↦ ⟨neg_mem_C, fun h ↦ by simpa using neg_mem_C h⟩, ?_, ?_, by norm_num [upper],
    by norm_num [upper], by norm_num [upper], ?_, hmax, ?_, by norm_num [lower]⟩
  · -- C は上側の曲線と下側の曲線からなる
    ext ⟨x, y⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rw [mem_C_iff, and_or_left]
  · -- 2曲線は x = ±1 でつながる
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, h⟩
      exact (upper_eq_lower_iff hx).1 h
    · intro h
      have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by rcases h with rfl | rfl <;> norm_num
      exact ⟨hx, (upper_eq_lower_iff hx).2 h⟩
  · -- 上側の曲線の最大値は √2 で，x = ±1/√2 でとる
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, isMaxOn_iff]
    constructor
    · rintro ⟨hx, h⟩
      exact (upper_eq_sqrt_two_iff hx).1
        (le_antisymm (upper_le_sqrt_two hx) (hmax ▸ h _ hmem))
    · intro h
      have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases h with rfl | rfl
        · exact ⟨neg_le_neg hmem.2, by linarith [hmem.1, hmem.2]⟩
        · exact hmem
      refine ⟨hx, fun y hy ↦ ?_⟩
      change upper y ≤ upper x
      rw [show upper x = √2 from (upper_eq_sqrt_two_iff hx).2 h]
      exact upper_le_sqrt_two hy
  · -- 下側の曲線の最小値は -1 で，x = 0 でとる
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isMinOn_iff]
    constructor
    · rintro ⟨hx, h⟩
      have h0 : lower x ≤ -1 := by simpa [lower] using h 0 (by norm_num)
      exact (lower_eq_neg_one_iff hx).1 (le_antisymm h0 (neg_one_le_lower hx))
    · rintro rfl
      refine ⟨by norm_num, fun y hy ↦ ?_⟩
      change lower 0 ≤ lower y
      rw [show lower 0 = -1 by norm_num [lower]]
      exact neg_one_le_lower hy

/-- 曲線 C で囲まれた部分（境界を含む）は，-1 ≤ x ≤ 1，|x| - √(1 - x²) ≤ y ≤ |x| + √(1 - x²) の
表す図形：C は x = ±1 でつながる2つの弧からなる閉曲線（`NyushiMath.closure_enclosed_arcs`）。 -/
theorem region_eq : region = {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧
    p.2 ∈ Set.Icc (|p.1| - √(1 - p.1 ^ 2)) (|p.1| + √(1 - p.1 ^ 2))} := by
  unfold region
  refine NyushiMath.closure_enclosed_arcs (u := fun x ↦ |x| - √(1 - x ^ 2))
    (v := fun x ↦ |x| + √(1 - x ^ 2)) (by fun_prop) (by fun_prop) (fun q ↦ ?_) (by norm_num)
    (fun x hx ↦ ?_) (by norm_num) (by norm_num)
  · obtain ⟨x, y⟩ := q
    rw [mem_C_iff, or_comm]
  · -- -1 < x < 1 では √(1 - x²) > 0
    have h : 0 < √(1 - x ^ 2) := sqrt_pos.2 (by nlinarith [hx.1, hx.2])
    linarith

/-- 面積は上下の曲線の差の積分：S = ∫_{-1}^1 {(|x| + √(1 - x²)) - (|x| - √(1 - x²))} dx。 -/
theorem area_eq_integral : (volume region).toReal =
    ∫ x in (-1 : ℝ)..1, ((|x| + √(1 - x ^ 2)) - (|x| - √(1 - x ^ 2))) := by
  have hu : Continuous fun x : ℝ ↦ |x| + √(1 - x ^ 2) := by fun_prop
  have hl : Continuous fun x : ℝ ↦ |x| - √(1 - x ^ 2) := by fun_prop
  rw [region_eq]
  exact NyushiMath.area_between hl.measurable hu.measurable (by norm_num)
    hl.integrableOn_Icc hu.integrableOn_Icc (fun x _ ↦ by linarith [sqrt_nonneg (1 - x ^ 2)])

/-- C の y 軸対称性から，S = 2(∫_0^1 (|x| + √(1 - x²)) dx - ∫_0^1 (|x| - √(1 - x²)) dx)。 -/
theorem area_eq_two_mul : (volume region).toReal =
    2 * ((∫ x in (0 : ℝ)..1, (|x| + √(1 - x ^ 2))) - ∫ x in (0 : ℝ)..1, (|x| - √(1 - x ^ 2))) := by
  have hu : Continuous fun x : ℝ ↦ |x| + √(1 - x ^ 2) := by fun_prop
  have hl : Continuous fun x : ℝ ↦ |x| - √(1 - x ^ 2) := by fun_prop
  rw [area_eq_integral,
    NyushiMath.integral_of_even (f := fun x ↦ (|x| + √(1 - x ^ 2)) - (|x| - √(1 - x ^ 2)))
      (fun x ↦ by simp) ((hu.sub hl).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hl.intervalIntegrable _ _)]

/-- x = sin θ（0 ≤ θ ≤ π/2）と置換すると，∫_0^1 (|x| + √(1 - x²)) dx = ∫_0^{π/2} y (dx/dθ) dθ
= ∫_0^{π/2} (cos θ + sin θ) cos θ dθ（0 ≤ θ ≤ π/2 では cos θ ≥ 0 だから √(1 - sin²θ) = cos θ）。 -/
theorem integral_upper : ∫ x in (0 : ℝ)..1, (|x| + √(1 - x ^ 2)) =
    ∫ θ in (0 : ℝ)..(π / 2), (cos θ + sin θ) * cos θ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2) (f := sin)
    (f' := cos) (g := fun x ↦ |x| + √(1 - x ^ 2)) (fun x _ ↦ hasDerivAt_sin x)
    continuous_cos.continuousOn (by fun_prop)
  rw [sin_zero, sin_pi_div_two] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [Set.uIcc_of_le (by positivity)] at hθ
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos, hθ.2])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  simp only [Function.comp]
  rw [abs_of_nonneg hs, ← cos_sq', sqrt_sq hc]
  ring

/-- x = sin θ（π/2 ≤ θ ≤ π）と置換すると，∫_0^1 (|x| - √(1 - x²)) dx = ∫_π^{π/2} y (dx/dθ) dθ
= ∫_π^{π/2} (cos θ + sin θ) cos θ dθ（π/2 ≤ θ ≤ π では cos θ ≤ 0 だから √(1 - sin²θ) = -cos θ）。 -/
theorem integral_lower : ∫ x in (0 : ℝ)..1, (|x| - √(1 - x ^ 2)) =
    ∫ θ in π..(π / 2), (cos θ + sin θ) * cos θ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := π) (b := π / 2) (f := sin)
    (f' := cos) (g := fun x ↦ |x| - √(1 - x ^ 2)) (fun x _ ↦ hasDerivAt_sin x)
    continuous_cos.continuousOn (by fun_prop)
  rw [sin_pi, sin_pi_div_two] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [Set.uIcc_of_ge (by linarith [pi_pos])] at hθ
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos, hθ.1]) hθ.2
  have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos, hθ.2])
  simp only [Function.comp]
  rw [abs_of_nonneg hs, ← cos_sq', sqrt_sq_eq_abs, abs_of_nonpos hc]
  ring

/-- ∫_0^π (cos θ + sin θ) cos θ dθ = ∫_0^π cos²θ dθ + ∫_0^π sin θ cos θ dθ = π/2 + 0 = π/2。 -/
theorem integral_cos_add_sin_mul_cos : ∫ θ in (0 : ℝ)..π, (cos θ + sin θ) * cos θ = π / 2 := by
  have h : (fun θ ↦ (cos θ + sin θ) * cos θ) = fun θ ↦ cos θ ^ 2 + sin θ * cos θ := by
    ext θ
    ring
  rw [h, intervalIntegral.integral_add (f := fun θ ↦ cos θ ^ 2) (g := fun θ ↦ sin θ * cos θ)
      ((continuous_cos.pow 2).intervalIntegrable _ _)
      ((continuous_sin.mul continuous_cos).intervalIntegrable _ _),
    integral_cos_sq, integral_sin_mul_cos₁]
  simp

/-- (2) 曲線 C で囲まれた部分の面積は π。 -/
theorem part2 : (volume region).toReal = π := by
  -- S = 2(∫_0^{π/2} - ∫_π^{π/2}) (cos θ + sin θ) cos θ dθ = 2∫_0^π (cos θ + sin θ) cos θ dθ
  have hi (a b : ℝ) : IntervalIntegrable (fun θ ↦ (cos θ + sin θ) * cos θ) volume a b :=
    (by fun_prop : Continuous fun θ ↦ (cos θ + sin θ) * cos θ).intervalIntegrable _ _
  rw [area_eq_two_mul, integral_upper, integral_lower, intervalIntegral.integral_symm (π / 2) π,
    sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    integral_cos_add_sin_mul_cos]
  ring

namespace Alt.UnitCircle

/-- (2) 別解（単位円の面積）：上下の曲線の差は 2√(1 - x²) で，単位円の上半分と下半分の差と同じだから，
面積は ∫_{-1}^1 2√(1 - x²) dx = 2 · π/2 = π（単位円の面積）。 -/
theorem part2 : (volume region).toReal = π := by
  have h : (fun x : ℝ ↦ (|x| + √(1 - x ^ 2)) - (|x| - √(1 - x ^ 2))) =
      fun x ↦ 2 * √(1 - x ^ 2) := by
    ext x
    ring
  rw [area_eq_integral, h, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

end Alt.UnitCircle

end NyushiMath.Kobe.Y2025.Science.Problem03
