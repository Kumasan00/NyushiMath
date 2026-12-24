module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 慶應義塾大学 2026年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Commerce/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Commerce.Problem03

open Affine

/-- f(x) = x³ - 6x² + 8x + 16。 -/
def f (x : ℝ) : ℝ := x ^ 3 - 6 * x ^ 2 + 8 * x + 16

/-- 関数 φ のグラフ y = φ(x)。 -/
def graph (φ : ℝ → ℝ) : Set (ℝ × ℝ) := {X | X.2 = φ X.1}

/-- 曲線 C: y = f(x)。 -/
def C : Set (ℝ × ℝ) := graph f

/-- 直線 l：点 (4, 16) における C の接線。点 (4, 16) を通り，方向ベクトルが (1, f'(4)) の直線。 -/
noncomputable def l : AffineSubspace ℝ (ℝ × ℝ) :=
  AffineSubspace.mk' (4, 16) (ℝ ∙ ((1, deriv f 4) : ℝ × ℝ))

/-- 設定：直線 l の方程式は y = g(x)。直線 m は方程式が y = h(x) で，l と平行であり，原点を通る。 -/
def Setting (g h : ℝ → ℝ) : Prop :=
  (l : Set (ℝ × ℝ)) = graph g ∧
    ∃ m : AffineSubspace ℝ (ℝ × ℝ), (m : Set (ℝ × ℝ)) = graph h ∧ l ∥ m ∧ (0, 0) ∈ m

/-- (ii) の条件：曲線 C と直線 m: y = h(x) の交点の x 座標の全体は，小さい順に x₁，x₂，x₃。 -/
def IsX (h : ℝ → ℝ) (x₁ x₂ x₃ : ℝ) : Prop :=
  x₁ < x₂ ∧ x₂ < x₃ ∧ Prod.fst '' (C ∩ graph h) = {x₁, x₂, x₃}

/-- 点 (4, 16) は C 上にある。 -/
theorem mem_C : ((4, 16) : ℝ × ℝ) ∈ C := by
  change (16 : ℝ) = 4 ^ 3 - 6 * 4 ^ 2 + 8 * 4 + 16
  norm_num

/-- f'(x) = 3x² - 12x + 8。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (3 * x ^ 2 - 12 * x + 8) x := by
  have h := (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 6)).add
    ((hasDerivAt_id x).const_mul 8)).add_const 16
  exact h.congr_deriv (by norm_num; ring)

/-- 接線 l の傾きは f'(4) = 8。 -/
theorem deriv_f_four : deriv f 4 = 8 := by
  rw [(hasDerivAt_f 4).deriv]
  norm_num

/-- 点 (a, b) を通り，方向ベクトルが (1, k) の直線の方程式は y = k(x - a) + b。 -/
theorem mem_mk'_iff (a b k x y : ℝ) :
    (x, y) ∈ AffineSubspace.mk' (a, b) (ℝ ∙ ((1, k) : ℝ × ℝ)) ↔ y = k * (x - a) + b := by
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  simp only [vsub_eq_sub, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨c, h₁, h₂⟩
    linear_combination k * h₁ - h₂
  · intro h
    exact ⟨x - a, by ring, by linear_combination -h⟩

/-- l の方程式は y = 8(x - 4) + 16 = 8x - 16。 -/
theorem mem_l_iff (x y : ℝ) : (x, y) ∈ l ↔ y = 8 * x - 16 := by
  rw [l, deriv_f_four, mem_mk'_iff, show 8 * (x - 4) + 16 = 8 * x - 16 by ring]

/-- l と平行で原点を通る直線 m の方程式は y = 8x。 -/
theorem mem_m_iff {m : AffineSubspace ℝ (ℝ × ℝ)} (hm : l ∥ m) (h₀ : (0, 0) ∈ m) (x y : ℝ) :
    (x, y) ∈ m ↔ y = 8 * x := by
  rw [← AffineSubspace.mk'_eq h₀, ← hm.direction_eq, l, AffineSubspace.direction_mk', deriv_f_four,
    mem_mk'_iff, sub_zero, add_zero]

/-- 設定を満たす g，h が存在する。 -/
theorem exists_setting : ∃ g h, Setting g h := by
  refine ⟨fun x ↦ 8 * x - 16, fun x ↦ 8 * x, Set.ext fun ⟨x, y⟩ ↦ mem_l_iff x y, ?_⟩
  have hm : l ∥ AffineSubspace.mk' (0, 0) l.direction := by
    rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot,
      AffineSubspace.direction_mk']
    refine ⟨rfl, iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)⟩
    · exact AffineSubspace.notMem_bot ℝ _ _ (h ▸ (mem_l_iff 4 16).2 (by norm_num))
    · exact AffineSubspace.notMem_bot ℝ _ _ (h ▸ AffineSubspace.self_mem_mk' (0, 0) l.direction)
  have h₀ := AffineSubspace.self_mem_mk' ((0, 0) : ℝ × ℝ) l.direction
  exact ⟨_, Set.ext fun ⟨x, y⟩ ↦ mem_m_iff hm h₀ x y, hm, h₀⟩

/-- 直線 m は原点を通る傾き 8 の直線なので，h(x) = 8x。 -/
theorem h_eq {g h : ℝ → ℝ} (hgh : Setting g h) (x : ℝ) : h x = 8 * x := by
  obtain ⟨-, m, hm, hlm, h₀⟩ := hgh
  have hx : (x, h x) ∈ (m : Set (ℝ × ℝ)) := hm ▸ (rfl : h x = h x)
  exact (mem_m_iff hlm h₀ x (h x)).1 hx

/-- 交点の x 座標の方程式 f(x) = 8x は x³ - 6x² + 16 = (x - 2)(x² - 4x - 8) = 0 となり，
その解は x = 2 - 2√3，2，2 + 2√3。 -/
theorem f_eq_iff (x : ℝ) : f x = 8 * x ↔ x = 2 - 2 * √3 ∨ x = 2 ∨ x = 2 + 2 * √3 := by
  have h₃ : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hf : f x - 8 * x = (x - 2) * ((x - (2 - 2 * √3)) * (x - (2 + 2 * √3))) := by
    rw [f]
    linear_combination (4 * x - 8) * h₃
  rw [← sub_eq_zero, hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

/-- C と直線 m の交点の x 座標の全体は {2 - 2√3, 2, 2 + 2√3}。 -/
theorem fst_image_inter {g h : ℝ → ℝ} (hgh : Setting g h) :
    Prod.fst '' (C ∩ graph h) = {2 - 2 * √3, 2, 2 + 2 * √3} := by
  ext x
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ← f_eq_iff, ← h_eq hgh]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h₁, h₂⟩, rfl⟩
    exact h₁.symm.trans h₂
  · intro hx
    exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩

/-- (ii) の x₁，x₂，x₃ が存在する（C と m の交点はちょうど 3 つある）。 -/
theorem exists_isX {g h : ℝ → ℝ} (hgh : Setting g h) : ∃ x₁ x₂ x₃, IsX h x₁ x₂ x₃ := by
  have h₃ : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  exact ⟨2 - 2 * √3, 2, 2 + 2 * √3, by linarith, by linarith, fst_image_inter hgh⟩

/-- (i) (43)(44)(45) g(x) = 8x - 16。 -/
theorem part1 {g h : ℝ → ℝ} (hgh : Setting g h) (x : ℝ) : g x = 8 * x - 16 := by
  have hx : (x, g x) ∈ (l : Set (ℝ × ℝ)) := hgh.1 ▸ (rfl : g x = g x)
  exact (mem_l_iff x (g x)).1 hx

/-- 小さい順に並べた 3 数は，集合として等しければそれぞれ等しい。 -/
theorem eq_of_insert_eq {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') (h : ({a, b, c} : Set ℝ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have ha : a ∈ ({a', b', c'} : Set ℝ) := h ▸ by simp
  have hb : b ∈ ({a', b', c'} : Set ℝ) := h ▸ by simp
  have hc : c ∈ ({a', b', c'} : Set ℝ) := h ▸ by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; linarith)

/-- (ii) (46)(47)(48) x₁ = 2 - 2√3，(49) x₂ = 2，(50)(51)(52) x₃ = 2 + 2√3，
(53)(54) f(x₂) = 16。 -/
theorem part2 {g h : ℝ → ℝ} (hgh : Setting g h) {x₁ x₂ x₃ : ℝ} (hx : IsX h x₁ x₂ x₃) :
    x₁ = 2 - 2 * √3 ∧ x₂ = 2 ∧ x₃ = 2 + 2 * √3 ∧ f x₂ = 16 := by
  obtain ⟨h₁₂, h₂₃, hx⟩ := hx
  have h₃ : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_insert_eq h₁₂ h₂₃ (by linarith) (by linarith)
    (hx.symm.trans (fst_image_inter hgh))
  exact ⟨rfl, rfl, rfl, by rw [f]; norm_num⟩

/-- 定積分の計算：∫_a^b (x³ - 6x² + cx + d) dx = [x⁴/4 - 2x³ + cx²/2 + dx]_a^b。 -/
theorem integral_cubic (a b c d : ℝ) : ∫ x in a..b, (x ^ 3 - 6 * x ^ 2 + c * x + d) =
    (b ^ 4 / 4 - 2 * b ^ 3 + c * b ^ 2 / 2 + d * b) -
      (a ^ 4 / 4 - 2 * a ^ 3 + c * a ^ 2 / 2 + d * a) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  · norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- (iii) (55)(56) f(x) - g(x) の 2 から 4 までの定積分は 12。 -/
theorem part3 {g h : ℝ → ℝ} (hgh : Setting g h) : ∫ x in 2..4, (f x - g x) = 12 := by
  have h (x : ℝ) : f x - g x = x ^ 3 - 6 * x ^ 2 + 0 * x + 32 := by
    rw [part1 hgh, f]
    ring
  simp only [h]
  rw [integral_cubic]
  norm_num

/-- x ≧ 2 のとき |g(x)| = g(x) = 8x - 16。 -/
theorem abs_g_of_two_le {g h : ℝ → ℝ} (hgh : Setting g h) {x : ℝ} (hx : 2 ≤ x) :
    |g x| = 8 * x - 16 := by
  rw [part1 hgh, abs_of_nonneg (by linarith)]

/-- x ≦ 2 のとき |g(x)| = -g(x) = 16 - 8x。 -/
theorem abs_g_of_le_two {g h : ℝ → ℝ} (hgh : Setting g h) {x : ℝ} (hx : x ≤ 2) :
    |g x| = 16 - 8 * x := by
  rw [part1 hgh, abs_of_nonpos (by linarith), neg_sub]

/-- f(x) = |g(x)| の解は x = 4，0。x ≧ 2 のとき (x - 4)²(x + 2) = 0 から x = 4，
x < 2 のとき x(x² - 6x + 16) = 0 から x = 0。 -/
theorem f_eq_abs_g_iff {g h : ℝ → ℝ} (hgh : Setting g h) (x : ℝ) :
    f x = |g x| ↔ x = 4 ∨ x = 0 := by
  constructor
  · intro hx
    rcases le_or_gt 2 x with h₂ | h₂
    · rw [abs_g_of_two_le hgh h₂, f] at hx
      have h₀ : (x - 4) ^ 2 * (x + 2) = 0 := by linear_combination hx
      have := pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h₀).resolve_right (by linarith))
      exact Or.inl (by linarith)
    · rw [abs_g_of_le_two hgh h₂.le, f] at hx
      have h₀ : x * ((x - 3) ^ 2 + 7) = 0 := by linear_combination hx
      exact Or.inr ((mul_eq_zero.1 h₀).resolve_right (by positivity))
  · rintro (rfl | rfl)
    · rw [abs_g_of_two_le hgh (by norm_num), f]
      norm_num
    · rw [abs_g_of_le_two hgh (by norm_num), f]
      norm_num

/-- y = |g(x)| のグラフと C の共有点は (4, 16)，(0, 16)。 -/
theorem graph_abs_inter_C {g h : ℝ → ℝ} (hgh : Setting g h) :
    graph (fun x ↦ |g x|) ∩ C = {(4, 16), (0, 16)} := by
  have h₄ : f 4 = 16 := by rw [f]; norm_num
  have h₀ : f 0 = 16 := by rw [f]; norm_num
  ext ⟨x, y⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁ : y = |g x|, h₂ : y = f x⟩
    rcases (f_eq_abs_g_iff hgh x).1 (h₂.symm.trans h₁) with rfl | rfl
    · exact Or.inl ⟨rfl, h₂.trans h₄⟩
    · exact Or.inr ⟨rfl, h₂.trans h₀⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h₄.symm.trans ((f_eq_abs_g_iff hgh 4).2 (Or.inl rfl)), h₄.symm⟩
    · exact ⟨h₀.symm.trans ((f_eq_abs_g_iff hgh 0).2 (Or.inr rfl)), h₀.symm⟩

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- g は連続。 -/
theorem continuous_g {g h : ℝ → ℝ} (hgh : Setting g h) : Continuous g := by
  rw [funext (part1 hgh)]
  fun_prop

/-- (iv) y = |g(x)| のグラフと C の共有点は (4, 16) と (ア) (0, 16) の 2 つで，
(イ) f(x) - |g(x)| の 0 から 4 までの定積分は 32。 -/
theorem part4 {g h : ℝ → ℝ} (hgh : Setting g h) :
    graph (fun x ↦ |g x|) ∩ C = {(4, 16), (0, 16)} ∧ ∫ x in 0..4, (f x - |g x|) = 32 := by
  refine ⟨graph_abs_inter_C hgh, ?_⟩
  have hc : Continuous fun x ↦ f x - |g x| := continuous_f.sub (continuous_g hgh).abs
  have h₁ : ∫ x in 0..2, (f x - |g x|) = 20 := by
    have h : ∫ x in 0..2, (f x - |g x|) = ∫ x in 0..2, (x ^ 3 - 6 * x ^ 2 + 16 * x + 0) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [abs_g_of_le_two hgh hx.2, f]
      ring
    rw [h, integral_cubic]
    norm_num
  have h₂ : ∫ x in 2..4, (f x - |g x|) = 12 := by
    rw [← part3 hgh]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [abs_g_of_two_le hgh hx.1]
    rw [part1 hgh]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 2)
    (hc.intervalIntegrable 2 4), h₁, h₂]
  norm_num

/-- (v) (ウ) f(x) - h(x) の 0 から 2 までの定積分は 20。 -/
theorem part5 {g h : ℝ → ℝ} (hgh : Setting g h) : ∫ x in 0..2, (f x - h x) = 20 := by
  have h (x : ℝ) : f x - h x = x ^ 3 - 6 * x ^ 2 + 0 * x + 16 := by
    rw [h_eq hgh, f]
    ring
  simp only [h]
  rw [integral_cubic]
  norm_num

namespace Alt.Translation

/-- C の変曲点 (2, 16) は m 上にあり，u = x - 2 とおくと f(x) - h(x) は
奇関数 u³ - 12u になる。 -/
theorem f_sub_h_eq {g h : ℝ → ℝ} (hgh : Setting g h) (x : ℝ) :
    f x - h x = (x - 2) ^ 3 - 12 * (x - 2) := by
  rw [h_eq hgh, f]
  ring

/-- (ii) 別解（平行移動）：(46)(47)(48) x₁ = 2 - 2√3，(49) x₂ = 2，(50)(51)(52) x₃ = 2 + 2√3，
(53)(54) f(x₂) = 16。交点の x 座標は 2 に関して対称で，x₂ = 2，x₁ + x₃ = 4 となる。 -/
theorem part2 {g h : ℝ → ℝ} (hgh : Setting g h) {x₁ x₂ x₃ : ℝ} (hx : IsX h x₁ x₂ x₃) :
    x₁ = 2 - 2 * √3 ∧ x₂ = 2 ∧ x₃ = 2 + 2 * √3 ∧ f x₂ = 16 := by
  obtain ⟨h₁₂, h₂₃, hx⟩ := hx
  have hmem (x : ℝ) : (x - 2) ^ 3 - 12 * (x - 2) = 0 ↔ x = x₁ ∨ x = x₂ ∨ x = x₃ := by
    rw [← f_sub_h_eq hgh, sub_eq_zero]
    change _ ↔ x ∈ ({x₁, x₂, x₃} : Set ℝ)
    rw [← hx]
    exact ⟨fun h ↦ ⟨(x, f x), ⟨rfl, h⟩, rfl⟩,
      fun ⟨_, ⟨h₁, h₂⟩, h⟩ ↦ h ▸ h₁.symm.trans h₂⟩
  -- 解の全体は x ↦ 4 - x で不変なので，小さい順の 3 つは逆順に移る
  have hsymm {x : ℝ} (h : x = x₁ ∨ x = x₂ ∨ x = x₃) :
      4 - x = x₁ ∨ 4 - x = x₂ ∨ 4 - x = x₃ :=
    (hmem _).1 (by linear_combination -(hmem x).2 h)
  have h₂ : x₂ = 2 := by
    rcases hsymm (.inl rfl) with h₁ | h₁ | h₁ <;>
      rcases hsymm (.inr (.inl rfl)) with h₂ | h₂ | h₂ <;>
      rcases hsymm (.inr (.inr rfl)) with h₃ | h₃ | h₃ <;> linarith
  subst h₂
  -- x ≠ 2 の解は (x - 2)² = 12 を満たす
  have hsq {x : ℝ} (h : x = x₁ ∨ x = 2 ∨ x = x₃) (hne : x - 2 ≠ 0) :
      (x - 2) ^ 2 = (2 * √3) ^ 2 := by
    have h₀ : (x - 2) * ((x - 2) ^ 2 - 12) = 0 := by linear_combination (hmem x).2 h
    have h₃ : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (mul_eq_zero.1 h₀).resolve_left hne - 4 * h₃
  have h₃ : 0 ≤ 2 * √3 := by positivity
  have e₁ := (pow_left_inj₀ (by linarith : 0 ≤ 2 - x₁) h₃ two_ne_zero).1
    (by linear_combination hsq (.inl rfl) (by linarith))
  have e₃ := (pow_left_inj₀ (by linarith : 0 ≤ x₃ - 2) h₃ two_ne_zero).1
    (hsq (.inr (.inr rfl)) (by linarith))
  exact ⟨by linarith, rfl, by linarith, by rw [f]; norm_num⟩

/-- (iii) 別解（平行移動）：(55)(56) f(x) - g(x) の 2 から 4 までの定積分は 12。接点の x 座標 4 が
重解なので f(x) - g(x) = (x - 4)²(x + 2) = (x - 4)³ + 6(x - 4)² と書き，u = x - 4 で積分する。 -/
theorem part3 {g h : ℝ → ℝ} (hgh : Setting g h) : ∫ x in 2..4, (f x - g x) = 12 := by
  have h (x : ℝ) : f x - g x = (x - 4) ^ 3 + 6 * (x - 4) ^ 2 := by
    rw [part1 hgh, f]
    ring
  simp only [h]
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 3 + 6 * u ^ 2) 4,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- (v) 別解（平行移動）：(ウ) f(x) - h(x) の 0 から 2 までの定積分は 20。
f(x) - h(x) = (x - 2)³ - 12(x - 2) を u = x - 2 で積分する。 -/
theorem part5 {g h : ℝ → ℝ} (hgh : Setting g h) : ∫ x in 0..2, (f x - h x) = 20 := by
  simp only [f_sub_h_eq hgh]
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 3 - 12 * u) 2,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow, integral_id]
  · norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end Alt.Translation

namespace Alt.Symmetry

/-- C は点 (2, 16) に関して対称なので，f(x) の 0 から 4 までの定積分は，横 4，縦 16 の長方形の
面積 64 に等しい。 -/
theorem integral_f : ∫ x in 0..4, f x = 64 := by
  have h₁ : ∫ x in 0..4, f (4 - x) = ∫ x in 0..4, f x := by
    rw [intervalIntegral.integral_comp_sub_left f 4]
    norm_num
  have h₂ : ∫ x in 0..4, (f x + f (4 - x)) = 128 := by
    have h (x : ℝ) : f x + f (4 - x) = 32 := by
      rw [f, f]
      ring
    simp only [h]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [intervalIntegral.integral_add (continuous_f.intervalIntegrable _ _)
    ((continuous_f.comp' (by fun_prop)).intervalIntegrable _ _), h₁] at h₂
  linarith

/-- |g(x)| の 0 から 4 までの定積分は 32（底辺 2，高さ 16 の直角三角形 2 つの面積の和）。 -/
theorem integral_abs_g {g h : ℝ → ℝ} (hgh : Setting g h) : ∫ x in 0..4, |g x| = 32 := by
  rw [NyushiMath.integral_abs_of_nonpos_of_nonneg (c := 2) (by norm_num) (by norm_num)
    ((continuous_g hgh).intervalIntegrable _ _) (fun x hx ↦ by rw [part1 hgh]; linarith [hx.2])
    fun x hx ↦ by rw [part1 hgh]; linarith [hx.1]]
  have h (a b : ℝ) : ∫ x in a..b, g x = 4 * (b - 2) ^ 2 - 4 * (a - 2) ^ 2 := by
    simp only [part1 hgh]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h, h]
  norm_num

/-- (iv) 別解（対称性）：y = |g(x)| のグラフと C の共有点は (4, 16) と (ア) (0, 16) の 2 つで，
(イ) f(x) - |g(x)| の 0 から 4 までの定積分は 32。C の対称性から ∫ f = 64，三角形の面積から
∫ |g| = 32 とし，差をとる。 -/
theorem part4 {g h : ℝ → ℝ} (hgh : Setting g h) :
    graph (fun x ↦ |g x|) ∩ C = {(4, 16), (0, 16)} ∧ ∫ x in 0..4, (f x - |g x|) = 32 := by
  refine ⟨graph_abs_inter_C hgh, ?_⟩
  rw [intervalIntegral.integral_sub (continuous_f.intervalIntegrable _ _)
    ((continuous_g hgh).abs.intervalIntegrable _ _), integral_f, integral_abs_g hgh]
  norm_num

end Alt.Symmetry

end NyushiMath.Keio.Y2026.Commerce.Problem03
