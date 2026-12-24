module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Triangle

/-!
# 慶應義塾大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem01

open MeasureTheory Real

/-- (1) とる値の範囲が α ≦ X ≦ β で，確率密度関数が f である連続型確率変数 X の期待値
m = E(X) = ∫_α^β x f(x) dx。 -/
noncomputable def expectation (α β : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in α..β, x * f x

/-- (1) とる値の範囲が α ≦ X ≦ β で，確率密度関数が f である連続型確率変数 X の分散
V(X) = ∫_α^β (x - m)² f(x) dx（m = E(X)）。 -/
noncomputable def variance (α β : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in α..β, (x - expectation α β f) ^ 2 * f x

/-- (1) 確率密度関数が f である連続型確率変数 X が s ≦ X ≦ t となる確率 ∫_s^t f(x) dx
（s，t は X のとる値の範囲にあるとする）。 -/
noncomputable def prob (f : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ x in s..t, f x

/-- (1) の Y の確率密度関数 g(y) = sin 2y（Y のとる値の範囲 0 ≦ y ≦ π/2 でだけ使う）。 -/
noncomputable def g (y : ℝ) : ℝ := sin (2 * y)

/-- (1) の確率の計算：∫_s^t sin 2y dy = [-(1/2) cos 2y]_s^t。 -/
theorem prob_g (s t : ℝ) : prob g s t = -(cos (2 * t) / 2) + cos (2 * s) / 2 := by
  simp only [prob, g]
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ sin x) two_ne_zero, integral_sin,
    smul_eq_mul]
  ring

/-- (1) の g は 0 ≦ y ≦ π/2 で確かに確率密度関数である（g(y) ≧ 0 で，全確率は 1）。 -/
theorem g_density : (∀ y ∈ Set.Icc 0 (π / 2), 0 ≤ g y) ∧ prob g 0 (π / 2) = 1 := by
  refine ⟨fun y hy ↦ sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2]), ?_⟩
  rw [prob_g, mul_div_cancel₀ π two_ne_zero, mul_zero, cos_pi, cos_zero]
  norm_num

/-- (1) (あ) π/4 ≦ Y ≦ 3π/8 となる確率は √2/4。 -/
theorem prob_g_eq : prob g (π / 4) (3 * π / 8) = √2 / 4 := by
  rw [prob_g, show 2 * (3 * π / 8) = π - π / 4 by ring, show 2 * (π / 4) = π / 2 by ring,
    cos_pi_sub, cos_pi_div_four, cos_pi_div_two]
  ring

/-- (1) (い) 部分積分により E(Y) = ∫_0^{π/2} y sin 2y dy = π/4。 -/
theorem expectation_g : expectation 0 (π / 2) g = π / 4 := by
  simp only [expectation, g]
  rw [NyushiMath.integral_mul_sin_mul two_ne_zero, mul_div_cancel₀ π two_ne_zero, mul_zero,
    sin_pi, cos_pi, sin_zero]
  ring

/-- (1) 分散の公式 V(X) = E(X²) - E(X)²（確率密度関数 f は連続で，全確率は 1）。 -/
theorem variance_eq {α β : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (h : ∫ x in α..β, f x = 1) :
    variance α β f = (∫ x in α..β, x ^ 2 * f x) - expectation α β f ^ 2 := by
  have hm : ∫ x in α..β, x * f x = expectation α β f := rfl
  rw [variance]
  generalize expectation α β f = m at hm ⊢
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntervalIntegrable u volume α β :=
    hu.intervalIntegrable _ _
  calc ∫ x in α..β, (x - m) ^ 2 * f x
      = ∫ x in α..β, (x ^ 2 * f x - 2 * m * (x * f x) + m ^ 2 * f x) := by
        congr 1 with x
        ring
    _ = (∫ x in α..β, x ^ 2 * f x) - 2 * m * m + m ^ 2 * 1 := by
        rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
          intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hm, h]
    _ = _ := by ring

/-- (1) 部分積分をくり返して E(Y²) = ∫_0^{π/2} y² sin 2y dy = π²/8 - 1/2。 -/
theorem integral_sq_mul_g : ∫ y in 0..π / 2, y ^ 2 * g y = π ^ 2 / 8 - 1 / 2 := by
  have hv (y : ℝ) : HasDerivAt (fun y ↦ -(cos (2 * y) / 2)) (g y) y := by
    have hl : HasDerivAt (fun y ↦ 2 * y) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    convert (hl.cos.div_const 2).fun_neg using 1
    rw [g]
    ring
  have hu (y : ℝ) : HasDerivAt (fun y ↦ y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hg : Continuous g := by unfold g; fun_prop
  -- [-(1/2) y² cos 2y] + ∫ y cos 2y dy
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ ↦ hu y) (fun y _ ↦ hv y)
    ((by fun_prop : Continuous fun y : ℝ ↦ 2 * y).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  have h : ∫ y in 0..π / 2, 2 * y * -(cos (2 * y) / 2) = -∫ y in 0..π / 2, y * cos (2 * y) := by
    rw [← intervalIntegral.integral_neg]
    congr 1 with y
    ring
  rw [h, NyushiMath.integral_mul_cos_mul two_ne_zero, mul_div_cancel₀ π two_ne_zero, mul_zero,
    sin_pi, cos_pi, cos_zero]
  ring

/-- (1) (あ) π/4 ≦ Y ≦ 3π/8 となる確率は √2/4，(い) E(Y) = π/4，(う) V(Y) = π²/16 - 1/2。 -/
theorem part1 :
    prob g (π / 4) (3 * π / 8) = √2 / 4 ∧ expectation 0 (π / 2) g = π / 4 ∧
      variance 0 (π / 2) g = π ^ 2 / 16 - 1 / 2 := by
  refine ⟨prob_g_eq, expectation_g, ?_⟩
  rw [variance_eq (by unfold g; fun_prop) g_density.2, integral_sq_mul_g, expectation_g]
  ring

/-- (2) の区間 A = [3(a + 1), 3(a + 2)]。 -/
def A (a : ℝ) : Set ℝ := Set.Icc (3 * (a + 1)) (3 * (a + 2))

/-- (2) の区間 B = [a³ - 4a, a³ - 4a + 2(a - 1)² + 1]。 -/
def B (a : ℝ) : Set ℝ := Set.Icc (a ^ 3 - 4 * a) (a ^ 3 - 4 * a + 2 * (a - 1) ^ 2 + 1)

/-- (2) A，B のどちらにも属する要素がある ⟺ B の左端 ≦ A の右端 かつ A の左端 ≦ B の右端。 -/
theorem exists_mem_iff (a : ℝ) :
    (∃ x, x ∈ A a ∧ x ∈ B a) ↔
      a ^ 3 - 4 * a ≤ 3 * (a + 2) ∧ 3 * (a + 1) ≤ a ^ 3 - 4 * a + 2 * (a - 1) ^ 2 + 1 := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h3.trans h2, h1.trans h4⟩
  · rintro ⟨h1, h2⟩
    -- 左端の大きいほうが共通の要素になる。
    exact ⟨max (3 * (a + 1)) (a ^ 3 - 4 * a),
      ⟨le_max_left _ _, max_le (by linarith) h1⟩,
      ⟨le_max_right _ _, max_le h2 (by linarith [sq_nonneg (a - 1)])⟩⟩

/-- (2) B の左端 ≦ A の右端 ⟺ (a + 1)(a + 2)(a - 3) ≦ 0 ⟺ a ≦ -2 または -1 ≦ a ≦ 3。 -/
theorem left_B_le_right_A_iff (a : ℝ) :
    a ^ 3 - 4 * a ≤ 3 * (a + 2) ↔ a ≤ -2 ∨ (-1 ≤ a ∧ a ≤ 3) := by
  have hf : a ^ 3 - 4 * a ≤ 3 * (a + 2) ↔ (a + 1) * (a + 2) * (a - 3) ≤ 0 := by
    rw [← sub_nonpos]
    ring_nf
  rw [hf]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨h2, h3⟩ := hc
    refine h.not_gt ?_
    rcases lt_or_ge a (-1) with h1 | h1
    · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        (by linarith)
    · have := h3 h1
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · rintro (h | ⟨h1, h3⟩)
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
        (by linarith)

/-- (2) A の左端 ≦ B の右端 ⟺ a(a² + 2a - 11) ≧ 0 ⟺ -1 - 2√3 ≦ a ≦ 0 または -1 + 2√3 ≦ a。 -/
theorem left_A_le_right_B_iff (a : ℝ) :
    3 * (a + 1) ≤ a ^ 3 - 4 * a + 2 * (a - 1) ^ 2 + 1 ↔
      (-1 - 2 * √3 ≤ a ∧ a ≤ 0) ∨ -1 + 2 * √3 ≤ a := by
  have hs : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h1s : 1 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have hf : 3 * (a + 1) ≤ a ^ 3 - 4 * a + 2 * (a - 1) ^ 2 + 1 ↔
      0 ≤ a * (a - (-1 - 2 * √3)) * (a - (-1 + 2 * √3)) := by
    rw [← sub_nonneg]
    have : a * (a - (-1 - 2 * √3)) * (a - (-1 + 2 * √3)) =
        a ^ 3 - 4 * a + 2 * (a - 1) ^ 2 + 1 - 3 * (a + 1) := by
      linear_combination (-4 * a) * hs
    rw [this]
  rw [hf]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨h0, h2⟩ := hc
    refine h.not_gt ?_
    rcases lt_or_ge a (-1 - 2 * √3) with h1 | h1
    · exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (by linarith)
    · have := h0 h1
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  · rintro (⟨h1, h0⟩ | h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)) (by linarith)
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- (2) A，B のどちらにも属する要素があるための必要十分条件は，
(え)(お) -1 - 2√3 ≦ a ≦ -2，または (か)(き) -1 ≦ a ≦ 0，または (く)(け) -1 + 2√3 ≦ a ≦ 3。 -/
theorem part2 (a : ℝ) :
    (∃ x, x ∈ A a ∧ x ∈ B a) ↔
      (-1 - 2 * √3 ≤ a ∧ a ≤ -2) ∨ (-1 ≤ a ∧ a ≤ 0) ∨ (-1 + 2 * √3 ≤ a ∧ a ≤ 3) := by
  have hs : 0 ≤ √3 := sqrt_nonneg 3
  rw [exists_mem_iff, left_B_le_right_A_iff, left_A_le_right_B_iff]
  constructor
  · rintro ⟨h | ⟨h1, h3⟩, ⟨h4, h0⟩ | h5⟩
    · exact Or.inl ⟨h4, h⟩
    · linarith
    · exact Or.inr (Or.inl ⟨h1, h0⟩)
    · exact Or.inr (Or.inr ⟨h5, h3⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h2, Or.inl ⟨h1, by linarith⟩⟩
    · exact ⟨Or.inr ⟨h1, by linarith⟩, Or.inl ⟨by linarith, h2⟩⟩
    · exact ⟨Or.inr ⟨by linarith, h2⟩, Or.inr h1⟩

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四角形 KLMN（頂点はこの順）は平行四辺形である：3点 K，L，N は同一直線上になく，KL→ = NM→。 -/
def IsParallelogram (K L M N : Space) : Prop :=
  ¬ Collinear ℝ {K, L, N} ∧ L - K = M - N

/-- (3) の点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- (3) の点 P(0, 1, -1)。 -/
def P : Space := !₂[0, 1, -1]

/-- (3) の点 Q(1, c, d)。 -/
def Q (c d : ℝ) : Space := !₂[1, c, d]

/-- (3) の点 R(1, b, 1/b)。 -/
noncomputable def R (b : ℝ) : Space := !₂[1, b, 1 / b]

/-- (3) の条件：b は 0 でない実数で，四角形 OPQR は平行四辺形である。 -/
def Setting (b c d : ℝ) : Prop := b ≠ 0 ∧ IsParallelogram O P (Q c d) (R b)

/-- (3) 0 でないどの実数 b に対しても，OPQR が平行四辺形になる c，d がある。 -/
theorem exists_setting {b : ℝ} (hb : b ≠ 0) : ∃ c d, Setting b c d := by
  refine ⟨b + 1, 1 / b - 1, hb, fun h ↦ ?_, ?_⟩
  · -- O，P，R が同一直線上にあれば，方向ベクトル v の x 成分は P から 0，R から 0 でない。
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := O) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv P (by simp)
    obtain ⟨s, hs⟩ := hv (R b) (by simp)
    have h0 : 0 = r * v 0 := by simpa [O, P] using congrArg (· 0) hr
    have h1 : 1 = r * v 1 := by simpa [O, P] using congrArg (· 1) hr
    have h2 : 1 = s * v 0 := by simpa [O, R] using congrArg (· 0) hs
    rcases mul_eq_zero.1 h0.symm with h | h
    · rw [h, zero_mul] at h1
      exact one_ne_zero h1
    · rw [h, mul_zero] at h2
      exact one_ne_zero h2
  · ext i
    fin_cases i <;> simp [O, P, Q, R]

/-- (3) の平行四辺形 OPQR の面積 S(b)：4頂点の凸包の面積（2次元のユークリッド Hausdorff 測度
`μHE[2]`）。c，d は `Setting b c d` を満たすものをとる。 -/
noncomputable def area (b c d : ℝ) : ℝ := (μHE[2] (convexHull ℝ {O, P, Q c d, R b})).toReal

/-- (3) (こ)(さ) OP→ = RQ→ の成分を比べて c = b + 1，d = 1/b - 1。 -/
theorem c_d_eq {b c d : ℝ} (h : Setting b c d) : c = b + 1 ∧ d = 1 / b - 1 := by
  have h2 : P - O = Q c d - R b := h.2.2
  rw [P, O, Q, R, NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three,
    NyushiMath.vec_eq_iff_fin_three] at h2
  exact ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩

/-- (3) (し) S(b) = √(|OP→|²|OR→|² - (OP→·OR→)²) = √(b² + 1/b² + 4)。 -/
theorem area_eq {b c d : ℝ} (h : Setting b c d) : area b c d = √(b ^ 2 + 1 / b ^ 2 + 4) := by
  have hb : b ≠ 0 := h.1
  rw [area, NyushiMath.area_parallelogram_inner_hausdorff _ _ _ _ h.2.2]
  simp only [P, O, R, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three,
    NyushiMath.norm_sq_eq_fin_three]
  congr 1
  simp only [Matrix.cons_val]
  field_simp
  ring

/-- (3) 相加平均と相乗平均の関係により S(b) ≧ √6。 -/
theorem sqrt_six_le {b : ℝ} (hb : b ≠ 0) : √6 ≤ √(b ^ 2 + 1 / b ^ 2 + 4) := by
  apply sqrt_le_sqrt
  have h := two_mul_le_add_sq b (1 / b)
  rw [mul_assoc, mul_one_div_cancel hb, one_div_pow] at h
  linarith

/-- (3) (こ) c = b + 1，(さ) d = 1/b - 1，(し) S(b) = √(b² + 1/b² + 4)，
(す) b が 0 でないすべての実数を動くとき，S(b) の最小値は √6。 -/
theorem part3 :
    (∀ b c d, Setting b c d →
      c = b + 1 ∧ d = 1 / b - 1 ∧ area b c d = √(b ^ 2 + 1 / b ^ 2 + 4)) ∧
      IsLeast {S | ∃ b c d, Setting b c d ∧ area b c d = S} (√6) := by
  refine ⟨fun b c d h ↦ ⟨(c_d_eq h).1, (c_d_eq h).2, area_eq h⟩, ?_, ?_⟩
  · -- 等号は b = 1 などで成り立つ。
    obtain ⟨c, d, h⟩ := exists_setting one_ne_zero
    refine ⟨1, c, d, h, ?_⟩
    rw [area_eq h]
    norm_num
  · rintro _ ⟨b, c, d, h, rfl⟩
    rw [area_eq h]
    exact sqrt_six_le h.1

namespace Alt.Symmetry

/-- 確率密度関数のグラフの対称軸 y = π/4 を原点に移すと g(t + π/4) = cos 2t（偶関数）。 -/
theorem g_add (t : ℝ) : g (t + π / 4) = cos (2 * t) := by
  rw [g, show 2 * (t + π / 4) = 2 * t + π / 2 by ring, sin_add_pi_div_two]

/-- 置換 y = t + π/4：∫_0^{π/2} h(y) dy = ∫_{-π/4}^{π/4} h(t + π/4) dt。 -/
theorem integral_shift (h : ℝ → ℝ) :
    ∫ y in 0..π / 2, h y = ∫ t in -(π / 4)..π / 4, h (t + π / 4) := by
  rw [intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

/-- t cos 2t は奇関数だから E(Y) - π/4 = ∫_{-π/4}^{π/4} t cos 2t dt = 0。 -/
theorem expectation_g : expectation 0 (π / 2) g = π / 4 := by
  have h1 : ∫ t in -(π / 4)..π / 4, cos (2 * t) = 1 := by
    have h := g_density.2
    rw [prob, integral_shift] at h
    simpa only [g_add] using h
  have h0 : ∫ t in -(π / 4)..π / 4, t * cos (2 * t) = 0 :=
    NyushiMath.integral_of_odd (fun t ↦ by rw [mul_neg, cos_neg, neg_mul]) _
  rw [expectation, integral_shift]
  simp only [g_add, add_mul]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    h0, h1]
  ring

/-- 部分積分により V(Y) = ∫_{-π/4}^{π/4} t² cos 2t dt = π²/16 - 1/2。 -/
theorem variance_g : variance 0 (π / 2) g = π ^ 2 / 16 - 1 / 2 := by
  have hv (t : ℝ) : HasDerivAt (fun t ↦ sin (2 * t) / 2) (cos (2 * t)) t := by
    have hl : HasDerivAt (fun t ↦ 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    simpa using hl.sin.div_const 2
  have hu (t : ℝ) : HasDerivAt (fun t ↦ t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  rw [variance, expectation_g, integral_shift]
  simp only [g_add, add_sub_cancel_right]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ ↦ hu t) (fun t _ ↦ hv t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h : ∫ t in -(π / 4)..π / 4, 2 * t * (sin (2 * t) / 2) =
      ∫ t in -(π / 4)..π / 4, t * sin (2 * t) := by
    congr 1 with t
    ring
  rw [h, NyushiMath.integral_mul_sin_mul two_ne_zero, mul_neg, sin_neg, cos_neg,
    show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, cos_pi_div_two]
  ring

/-- (1) 別解（対称性）：g のグラフは直線 y = π/4 に関して対称だから，y = t + π/4 と置換すると，
E(Y) は奇関数の積分から，V(Y) は t² cos 2t の積分から求まる。 -/
theorem part1 :
    prob g (π / 4) (3 * π / 8) = √2 / 4 ∧ expectation 0 (π / 2) g = π / 4 ∧
      variance 0 (π / 2) g = π ^ 2 / 16 - 1 / 2 :=
  ⟨prob_g_eq, expectation_g, variance_g⟩

end Alt.Symmetry

namespace Alt.CrossProduct

open Matrix

/-- 平行四辺形 KLMN の面積は，外積の大きさ |KL→ × KN→|
（ラグランジュの恒等式 |u|²|v|² - (u·v)² = |u × v|²）。 -/
theorem area_eq_cross (K L M N : Space) (h : L - K = M - N) :
    (μHE[2] (convexHull ℝ {K, L, M, N})).toReal =
      ‖(WithLp.toLp 2 ((L - K).ofLp ⨯₃ (N - K).ofLp) : Space)‖ := by
  rw [NyushiMath.area_parallelogram_inner_hausdorff _ _ _ _ h, NyushiMath.norm_sq_eq_fin_three,
    NyushiMath.norm_sq_eq_fin_three, NyushiMath.inner_eq_fin_three, NyushiMath.norm_eq_fin_three]
  congr 1
  simp only [cross_apply, Matrix.cons_val]
  ring

/-- OP→ × OR→ = (b + 1/b, -1, -1) だから S(b) = √((b + 1/b)² + 2)。 -/
theorem area_eq {b c d : ℝ} (h : Setting b c d) : area b c d = √((b + 1 / b) ^ 2 + 2) := by
  rw [area, area_eq_cross _ _ _ _ h.2.2, NyushiMath.norm_eq_fin_three]
  congr 1
  simp [cross_apply, O, P, R]
  ring

/-- (3) 別解（外積）：面積を外積の大きさ |OP→ × OR→| で求める。 -/
theorem part3 :
    (∀ b c d, Setting b c d →
      c = b + 1 ∧ d = 1 / b - 1 ∧ area b c d = √(b ^ 2 + 1 / b ^ 2 + 4)) ∧
      IsLeast {S | ∃ b c d, Setting b c d ∧ area b c d = S} (√6) := by
  have hS {b c d : ℝ} (h : Setting b c d) : area b c d = √(b ^ 2 + 1 / b ^ 2 + 4) := by
    have hb : b ≠ 0 := h.1
    rw [area_eq h]
    congr 1
    field_simp
    ring
  refine ⟨fun b c d h ↦ ⟨(c_d_eq h).1, (c_d_eq h).2, hS h⟩, ?_, ?_⟩
  · obtain ⟨c, d, h⟩ := exists_setting one_ne_zero
    refine ⟨1, c, d, h, ?_⟩
    rw [hS h]
    norm_num
  · rintro _ ⟨b, c, d, h, rfl⟩
    rw [hS h]
    exact sqrt_six_le h.1

end Alt.CrossProduct

end NyushiMath.Keio.Y2026.Medicine.Problem01
