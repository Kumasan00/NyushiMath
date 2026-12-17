module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 大阪大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem02

/-- 関数 f(x) = x³ + 3px² + 3mx。 -/
def f (p m x : ℝ) : ℝ := x ^ 3 + 3 * p * x ^ 2 + 3 * m * x

/-- 条件：f は x = α で極大値をとり，x = β で極小値をとる。 -/
def Cond (p m α β : ℝ) : Prop := IsLocalMax (f p m) α ∧ IsLocalMin (f p m) β

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

open Filter Topology

/-- f'(x) = 3(x² + 2px + m)。 -/
theorem hasDerivAt_f (p m x : ℝ) :
    HasDerivAt (f p m) (3 * (x ^ 2 + 2 * p * x + m)) x := by
  have h := ((hasDerivAt_pow 3 x).add ((hasDerivAt_pow 2 x).const_mul (3 * p))).add
    ((hasDerivAt_id x).const_mul (3 * m))
  convert h using 1
  · funext y
    simp [f]
  · simp
    ring

/-- f が x で極値をとるならば f'(x) = 0 なので，(x + p)² = p² - m。 -/
theorem sq_add_eq_of_isLocalExtr {p m x : ℝ} (h : IsLocalExtr (f p m) x) :
    (x + p) ^ 2 = p ^ 2 - m := by
  have := h.hasDerivAt_eq_zero (hasDerivAt_f p m x)
  linarith

/-- s² = p² - m のとき，f(x) - f(-p - s) = (x + p + s)²(x + p - 2s)。 -/
theorem f_sub_f_neg_sub {p m s : ℝ} (hD : s ^ 2 = p ^ 2 - m) (x : ℝ) :
    f p m x - f p m (-p - s) = (x + p + s) ^ 2 * (x + p - 2 * s) := by
  have hm : m = p ^ 2 - s ^ 2 := by linarith
  subst hm
  unfold f
  ring

/-- s² = p² - m のとき，f(x) - f(-p + s) = (x + p - s)²(x + p + 2s)。 -/
theorem f_sub_f_neg_add {p m s : ℝ} (hD : s ^ 2 = p ^ 2 - m) (x : ℝ) :
    f p m x - f p m (-p + s) = (x + p - s) ^ 2 * (x + p + 2 * s) := by
  have hm : m = p ^ 2 - s ^ 2 := by linarith
  subst hm
  unfold f
  ring

/-- s ≥ 0，s² = p² - m のとき，f は x = -p + s で極大値をとらない（直後で f が増える）。 -/
theorem not_isLocalMax_neg_add {p m s : ℝ} (hs : 0 ≤ s) (hD : s ^ 2 = p ^ 2 - m) :
    ¬ IsLocalMax (f p m) (-p + s) := by
  intro h
  have h₁ : ∀ᶠ x in 𝓝[>] (-p + s), f p m x ≤ f p m (-p + s) :=
    h.filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hx'⟩ := (h₁.and eventually_mem_nhdsWithin).exists
  have hx' : -p + s < x := hx'
  have h₂ := f_sub_f_neg_add hD x
  have h₃ : 0 < (x + p - s) ^ 2 * (x + p + 2 * s) :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  linarith

/-- s ≥ 0，s² = p² - m のとき，f は x = -p - s で極小値をとらない（直前で f が減る）。 -/
theorem not_isLocalMin_neg_sub {p m s : ℝ} (hs : 0 ≤ s) (hD : s ^ 2 = p ^ 2 - m) :
    ¬ IsLocalMin (f p m) (-p - s) := by
  intro h
  have h₁ : ∀ᶠ x in 𝓝[<] (-p - s), f p m (-p - s) ≤ f p m x :=
    h.filter_mono nhdsWithin_le_nhds
  obtain ⟨x, hx, hx'⟩ := (h₁.and eventually_mem_nhdsWithin).exists
  have hx' : x < -p - s := hx'
  have h₂ := f_sub_f_neg_sub hD x
  have h₃ : 0 < (x + p + s) ^ 2 * (-(x + p - 2 * s)) :=
    mul_pos (by nlinarith) (by linarith)
  linarith

/-- 極値をとる x は f'(x) = 0 の解 -p ± √(p² - m) で，極大は α = -p - √(p² - m)，
極小は β = -p + √(p² - m)。 -/
theorem alpha_beta_eq {p m α β : ℝ} (h : Cond p m α β) :
    0 ≤ p ^ 2 - m ∧ α = -p - √(p ^ 2 - m) ∧ β = -p + √(p ^ 2 - m) := by
  obtain ⟨hα, hβ⟩ := h
  have hα₁ := sq_add_eq_of_isLocalExtr (Or.inr hα)
  have hβ₁ := sq_add_eq_of_isLocalExtr (Or.inl hβ)
  have hD : 0 ≤ p ^ 2 - m := hα₁ ▸ sq_nonneg _
  set s := √(p ^ 2 - m)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s ^ 2 = p ^ 2 - m := Real.sq_sqrt hD
  refine ⟨hD, ?_, ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hα₁.trans hs₂.symm) with h' | h'
    · exact absurd (by rwa [show α = -p + s by linarith] at hα)
        (not_isLocalMax_neg_add hs hs₂)
    · linarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hβ₁.trans hs₂.symm) with h' | h'
    · linarith
    · exact absurd (by rwa [show β = -p - s by linarith] at hβ)
        (not_isLocalMin_neg_sub hs hs₂)

/-- f(α) - f(β) = ∫_β^α f'(x) dx = ∫_β^α 3(x² + 2px + m) dx。 -/
theorem f_sub_f_eq_integral (p m α β : ℝ) :
    f p m α - f p m β = ∫ x in β..α, 3 * (x ^ 2 + 2 * p * x + m) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_f p m x)
    ((by fun_prop : Continuous fun x : ℝ ↦ 3 * (x ^ 2 + 2 * p * x + m)).intervalIntegrable _ _)]

/-- s² = p² - m のとき，x² + 2px + m = (x - (-p + s))(x - (-p - s))。 -/
theorem quad_eq {p m s : ℝ} (hD : s ^ 2 = p ^ 2 - m) (x : ℝ) :
    x ^ 2 + 2 * p * x + m = (x - (-p + s)) * (x - (-p - s)) := by
  have hm : m = p ^ 2 - s ^ 2 := by linarith
  subst hm
  ring

/-- (1) f(α) - f(β) = 4(p² - m)^{3/2}。 -/
theorem part1 (p m α β : ℝ) (h : Cond p m α β) :
    f p m α - f p m β = 4 * (p ^ 2 - m) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hD, rfl, rfl⟩ := alpha_beta_eq h
  rw [f_sub_f_eq_integral]
  simp_rw [quad_eq (Real.sq_sqrt hD)]
  rw [intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub,
    show 3 * (-((-p - √(p ^ 2 - m)) - (-p + √(p ^ 2 - m))) ^ 3 / 6) =
      4 * √(p ^ 2 - m) ^ 3 by ring,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD]
  norm_num

/-- s² = p² - m のとき，f(-p - s) - f(-p + s) = 4s³。 -/
theorem f_neg_sub_sub_f_neg_add {p m s : ℝ} (hD : s ^ 2 = p ^ 2 - m) :
    f p m (-p - s) - f p m (-p + s) = 4 * s ^ 3 := by
  rw [f_sub_f_neg_add hD]
  ring

/-- s > 0，s² = p² - m のとき，f は x = -p - s で極大値をとる。 -/
theorem isLocalMax_neg_sub {p m s : ℝ} (hs : 0 < s) (hD : s ^ 2 = p ^ 2 - m) :
    IsLocalMax (f p m) (-p - s) := by
  filter_upwards [Iio_mem_nhds (by linarith : -p - s < -p + 2 * s)] with x hx
  have hx : x < -p + 2 * s := hx
  have h₁ := f_sub_f_neg_sub hD x
  have h₂ : 0 ≤ (x + p + s) ^ 2 * (-(x + p - 2 * s)) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- s > 0，s² = p² - m のとき，f は x = -p + s で極小値をとる。 -/
theorem isLocalMin_neg_add {p m s : ℝ} (hs : 0 < s) (hD : s ^ 2 = p ^ 2 - m) :
    IsLocalMin (f p m) (-p + s) := by
  filter_upwards [Ioi_mem_nhds (by linarith : -p - 2 * s < -p + s)] with x hx
  have hx : -p - 2 * s < x := hx
  have h₁ := f_sub_f_neg_add hD x
  have h₂ : 0 ≤ (x + p - s) ^ 2 * (x + p + 2 * s) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- m < p² ならば，f が x = α で極大値，x = β で極小値をとるような α，β が存在する：
s = √(p² - m) として α = -p - s，β = -p + s。 -/
theorem exists_cond {p m : ℝ} (h : m < p ^ 2) : ∃ α β, Cond p m α β := by
  have hs : 0 < √(p ^ 2 - m) := Real.sqrt_pos.2 (by linarith)
  have hD : √(p ^ 2 - m) ^ 2 = p ^ 2 - m := Real.sq_sqrt (by linarith)
  exact ⟨_, _, isLocalMax_neg_sub hs hD, isLocalMin_neg_add hs hD⟩

/-- f(α) - f(β) = 4 ならば p² - m = 1。 -/
theorem sub_eq_one {p m α β : ℝ} (h : Cond p m α β) (h₄ : f p m α - f p m β = 4) :
    p ^ 2 - m = 1 := by
  obtain ⟨hD, rfl, rfl⟩ := alpha_beta_eq h
  have hs₂ := Real.sq_sqrt hD
  rw [f_neg_sub_sub_f_neg_add hs₂] at h₄
  have hs : √(p ^ 2 - m) = 1 :=
    (pow_eq_one_iff_of_nonneg (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0)).1 (by linarith)
  rw [← hs₂, hs, one_pow]

/-- p² - m = 1 のとき，f は x = -p - 1 で極大値，x = -p + 1 で極小値をとり，
f(-p - 1) - f(-p + 1) = 4。 -/
theorem cond_of_sub_eq_one {p m : ℝ} (h : p ^ 2 - m = 1) :
    Cond p m (-p - 1) (-p + 1) ∧ f p m (-p - 1) - f p m (-p + 1) = 4 := by
  have hD : (1 : ℝ) ^ 2 = p ^ 2 - m := by rw [h, one_pow]
  refine ⟨⟨isLocalMax_neg_sub one_pos hD, isLocalMin_neg_add one_pos hD⟩, ?_⟩
  rw [f_neg_sub_sub_f_neg_add hD]
  norm_num

/-- f''(x) = 6(x + p)：f'(x) = 3(x² + 2px + m) の導関数。 -/
theorem hasDerivAt_deriv_f (p m x : ℝ) : HasDerivAt (deriv (f p m)) (6 * (x + p)) x := by
  have h : deriv (f p m) = fun y ↦ 3 * (y ^ 2 + 2 * p * y + m) :=
    funext fun y ↦ (hasDerivAt_f p m y).deriv
  rw [h]
  have h' :=
    (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul (2 * p))).add_const m).const_mul 3
  convert h' using 1
  · funext y
    simp
  · simp
    ring

/-- f の第2次導関数は f''(x) = 6(x + p)。 -/
theorem deriv2_f (p m x : ℝ) : deriv^[2] (f p m) x = 6 * (x + p) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, (hasDerivAt_deriv_f p m x).deriv]

/-- x > -p では f''(x) = 6(x + p) > 0 なので，f は下に凸。 -/
theorem strictConvexOn_Ioi (p m : ℝ) : StrictConvexOn ℝ (Set.Ioi (-p)) (f p m) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi _)
    (fun x _ ↦ (hasDerivAt_f p m x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx : -p < x := hx
  rw [deriv2_f]
  linarith

/-- x < -p では f''(x) = 6(x + p) < 0 なので，f は上に凸。 -/
theorem strictConcaveOn_Iio (p m : ℝ) : StrictConcaveOn ℝ (Set.Iio (-p)) (f p m) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Iio _)
    (fun x _ ↦ (hasDerivAt_f p m x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx : x < -p := hx
  rw [deriv2_f]
  linarith

/-- 空でない開区間で，下に凸かつ上に凸であることはない。 -/
theorem not_strictConvexOn_and_strictConcaveOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h₁ : StrictConvexOn ℝ (Set.Ioo a b) g) (h₂ : StrictConcaveOn ℝ (Set.Ioo a b) g) : False := by
  have hx : (3 * a + b) / 4 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hy : (a + 3 * b) / 4 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hxy : (3 * a + b) / 4 ≠ (a + 3 * b) / 4 := by intro h; linarith
  have := h₁.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have := h₂.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  linarith

/-- 変曲点の x 座標は f''(x) = 0 の解 -p。 -/
theorem fst_eq_of_isInflectionPoint {p m : ℝ} {Q : ℝ × ℝ} (h : IsInflectionPoint (f p m) Q) :
    Q.1 = -p := by
  obtain ⟨-, ε, hε, h⟩ := h
  rcases lt_trichotomy Q.1 (-p) with hQ | hQ | hQ
  · exfalso
    rcases h with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact not_strictConvexOn_and_strictConcaveOn (by linarith) h₁
        ((strictConcaveOn_Iio p m).subset (fun x hx ↦ hx.2.trans hQ) (convex_Ioo _ _))
    · exact not_strictConvexOn_and_strictConcaveOn (lt_min (by linarith) hQ)
        (h₂.subset (fun x hx ↦ ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩) (convex_Ioo _ _))
        ((strictConcaveOn_Iio p m).subset (fun x hx ↦ hx.2.trans_le (min_le_right _ _))
          (convex_Ioo _ _))
  · exact hQ
  · exfalso
    rcases h with ⟨-, h₂⟩ | ⟨h₁, -⟩
    · exact not_strictConvexOn_and_strictConcaveOn (by linarith)
        ((strictConvexOn_Ioi p m).subset (fun x hx ↦ hQ.trans hx.1) (convex_Ioo _ _)) h₂
    · exact not_strictConvexOn_and_strictConcaveOn (max_lt (by linarith) hQ)
        ((strictConvexOn_Ioi p m).subset (fun x hx ↦ (le_max_right _ _).trans_lt hx.1)
          (convex_Ioo _ _))
        (h₁.subset (fun x hx ↦ ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩) (convex_Ioo _ _))

/-- 点 (-p, f(-p)) は曲線 y = f(x) の変曲点（x < -p で上に凸，x > -p で下に凸）。 -/
theorem isInflectionPoint_neg (p m : ℝ) : IsInflectionPoint (f p m) (-p, f p m (-p)) := by
  refine ⟨rfl, 1, one_pos, Or.inr ⟨?_, ?_⟩⟩
  · exact (strictConcaveOn_Iio p m).subset (fun x hx ↦ hx.2) (convex_Ioo _ _)
  · exact (strictConvexOn_Ioi p m).subset (fun x hx ↦ hx.1) (convex_Ioo _ _)

/-- (2) p, m が f(α) - f(β) = 4 を満たしながら動くとき，曲線 y = f(x) の変曲点の軌跡は
曲線 y = x³ - 3x。 -/
theorem part2 :
    {Q : ℝ × ℝ | ∃ p m α β, Cond p m α β ∧ f p m α - f p m β = 4 ∧
      IsInflectionPoint (f p m) Q} = {Q | Q.2 = Q.1 ^ 3 - 3 * Q.1} := by
  ext ⟨X, Y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, m, α, β, hc, h₄, hQ⟩
    have hD := sub_eq_one hc h₄
    have hX : X = -p := fst_eq_of_isInflectionPoint hQ
    have hY : Y = f p m X := hQ.1
    rw [hY, hX]
    unfold f
    linear_combination (3 * p) * hD
  · intro hY
    have hD : (-X) ^ 2 - (X ^ 2 - 1) = 1 := by ring
    obtain ⟨hc, h₄⟩ := cond_of_sub_eq_one hD
    refine ⟨-X, X ^ 2 - 1, _, _, hc, h₄, ?_⟩
    have h := isInflectionPoint_neg (-X) (X ^ 2 - 1)
    convert h using 2
    · ring
    · rw [hY]
      unfold f
      ring

namespace Alt.Factorization

/-- (1) 別解（因数分解）：f(α) - f(β) = 4(p² - m)^{3/2}。 -/
theorem part1 (p m α β : ℝ) (h : Cond p m α β) :
    f p m α - f p m β = 4 * (p ^ 2 - m) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hD, rfl, rfl⟩ := alpha_beta_eq h
  rw [f_neg_sub_sub_f_neg_add (Real.sq_sqrt hD), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hD]
  norm_num

end Alt.Factorization

namespace Alt.Chord

/-- x > -p では f は下に凸：0 < a < 1，x ≠ y のとき，弦の不等式の差を因数分解して
a f(x) + (1 - a) f(y) - f(ax + (1 - a)y)
= a(1 - a)(x - y)²((1 + a)(x + p) + (2 - a)(y + p)) > 0。 -/
theorem strictConvexOn_Ioi (p m : ℝ) : StrictConvexOn ℝ (Set.Ioi (-p)) (f p m) := by
  refine ⟨convex_Ioi _, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx : -p < x := hx
  have hy : -p < y := hy
  obtain rfl : b = 1 - a := by linarith
  have key : a * f p m x + (1 - a) * f p m y - f p m (a * x + (1 - a) * y) =
      a * (1 - a) * (x - y) ^ 2 * ((1 + a) * (x + p) + (2 - a) * (y + p)) := by
    unfold f
    ring
  have h₁ : 0 < a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (pow_pos (abs_pos.2 (sub_ne_zero.2 hxy)) 2 |>.trans_eq
      (sq_abs _))
  have h₂ : 0 < (1 + a) * (x + p) + (2 - a) * (y + p) := by
    have := mul_pos (by linarith : (0 : ℝ) < 1 + a) (by linarith : 0 < x + p)
    have := mul_pos (by linarith : (0 : ℝ) < 2 - a) (by linarith : 0 < y + p)
    linarith
  simp only [smul_eq_mul]
  nlinarith [mul_pos h₁ h₂]

/-- x < -p では f は上に凸：0 < a < 1，x ≠ y のとき，弦の不等式の差を因数分解して
a f(x) + (1 - a) f(y) - f(ax + (1 - a)y)
= a(1 - a)(x - y)²((1 + a)(x + p) + (2 - a)(y + p)) < 0。 -/
theorem strictConcaveOn_Iio (p m : ℝ) : StrictConcaveOn ℝ (Set.Iio (-p)) (f p m) := by
  refine ⟨convex_Iio _, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hx : x < -p := hx
  have hy : y < -p := hy
  obtain rfl : b = 1 - a := by linarith
  have key : a * f p m x + (1 - a) * f p m y - f p m (a * x + (1 - a) * y) =
      a * (1 - a) * (x - y) ^ 2 * ((1 + a) * (x + p) + (2 - a) * (y + p)) := by
    unfold f
    ring
  have h₁ : 0 < a * (1 - a) * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (pow_pos (abs_pos.2 (sub_ne_zero.2 hxy)) 2 |>.trans_eq
      (sq_abs _))
  have h₂ : 0 < -((1 + a) * (x + p) + (2 - a) * (y + p)) := by
    have := mul_pos (by linarith : (0 : ℝ) < 1 + a) (by linarith : 0 < -(x + p))
    have := mul_pos (by linarith : (0 : ℝ) < 2 - a) (by linarith : 0 < -(y + p))
    linarith
  simp only [smul_eq_mul]
  nlinarith [mul_pos h₁ h₂]

/-- 変曲点の x 座標は -p（x < -p で上に凸，x > -p で下に凸であることを弦の不等式で示した
ものから）。 -/
theorem fst_eq_of_isInflectionPoint {p m : ℝ} {Q : ℝ × ℝ} (h : IsInflectionPoint (f p m) Q) :
    Q.1 = -p := by
  obtain ⟨-, ε, hε, h⟩ := h
  rcases lt_trichotomy Q.1 (-p) with hQ | hQ | hQ
  · exfalso
    rcases h with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact not_strictConvexOn_and_strictConcaveOn (by linarith) h₁
        ((strictConcaveOn_Iio p m).subset (fun x hx ↦ hx.2.trans hQ) (convex_Ioo _ _))
    · exact not_strictConvexOn_and_strictConcaveOn (lt_min (by linarith) hQ)
        (h₂.subset (fun x hx ↦ ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩) (convex_Ioo _ _))
        ((strictConcaveOn_Iio p m).subset (fun x hx ↦ hx.2.trans_le (min_le_right _ _))
          (convex_Ioo _ _))
  · exact hQ
  · exfalso
    rcases h with ⟨-, h₂⟩ | ⟨h₁, -⟩
    · exact not_strictConvexOn_and_strictConcaveOn (by linarith)
        ((strictConvexOn_Ioi p m).subset (fun x hx ↦ hQ.trans hx.1) (convex_Ioo _ _)) h₂
    · exact not_strictConvexOn_and_strictConcaveOn (max_lt (by linarith) hQ)
        ((strictConvexOn_Ioi p m).subset (fun x hx ↦ (le_max_right _ _).trans_lt hx.1)
          (convex_Ioo _ _))
        (h₁.subset (fun x hx ↦ ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩) (convex_Ioo _ _))

/-- 点 (-p, f(-p)) は曲線 y = f(x) の変曲点（x < -p で上に凸，x > -p で下に凸であることを
弦の不等式で示したものから）。 -/
theorem isInflectionPoint_neg (p m : ℝ) : IsInflectionPoint (f p m) (-p, f p m (-p)) := by
  refine ⟨rfl, 1, one_pos, Or.inr ⟨?_, ?_⟩⟩
  · exact (strictConcaveOn_Iio p m).subset (fun x hx ↦ hx.2) (convex_Ioo _ _)
  · exact (strictConvexOn_Ioi p m).subset (fun x hx ↦ hx.1) (convex_Ioo _ _)

/-- (2) 別解（弦の不等式）：p, m が f(α) - f(β) = 4 を満たしながら動くとき，
曲線 y = f(x) の変曲点の軌跡は曲線 y = x³ - 3x。 -/
theorem part2 :
    {Q : ℝ × ℝ | ∃ p m α β, Cond p m α β ∧ f p m α - f p m β = 4 ∧
      IsInflectionPoint (f p m) Q} = {Q | Q.2 = Q.1 ^ 3 - 3 * Q.1} := by
  ext ⟨X, Y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, m, α, β, hc, h₄, hQ⟩
    have hD := sub_eq_one hc h₄
    have hX : X = -p := fst_eq_of_isInflectionPoint hQ
    have hY : Y = f p m X := hQ.1
    rw [hY, hX]
    unfold f
    linear_combination (3 * p) * hD
  · intro hY
    have hD : (-X) ^ 2 - (X ^ 2 - 1) = 1 := by ring
    obtain ⟨hc, h₄⟩ := cond_of_sub_eq_one hD
    refine ⟨-X, X ^ 2 - 1, _, _, hc, h₄, ?_⟩
    have h := isInflectionPoint_neg (-X) (X ^ 2 - 1)
    convert h using 2
    · ring
    · rw [hY]
      unfold f
      ring

end Alt.Chord

end NyushiMath.Osaka.Y2025.Science.Problem02
