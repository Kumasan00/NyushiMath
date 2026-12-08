module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = kx²e^(-x)。 -/
noncomputable def f (k x : ℝ) : ℝ := k * x ^ 2 * exp (-x)

/-- 曲線 y = h(x) の x = t における接線：点 (t, h(t)) を通り，傾きが微分係数 h'(t) の直線。 -/
noncomputable def tangent (h : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv h t * (X.1 - t) + h t}

/-- 直線 y = x。 -/
def line : Set (ℝ × ℝ) := {X | X.2 = X.1}

/-- 条件：曲線 y = f(x) が直線 y = x に接している（直線 y = x が，曲線のある点における接線である）。 -/
def IsTangent (k : ℝ) : Prop := ∃ t, tangent (f k) t = line

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 曲線 y = f(x)。 -/
def curve (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = f k p.1}

/-- 曲線 y = f(x) と直線 y = x で囲まれた部分：曲線上にも直線上にもない点のうち，曲線と直線を
横切らずに行ける範囲（曲線と直線の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（面積は変わらない）。 -/
def enclosed (k : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∉ curve k ∪ line ∧ Bornology.IsBounded (connectedComponentIn (curve k ∪ line)ᶜ p)}

/-- 囲まれた部分の面積 S。 -/
noncomputable def area (k : ℝ) : ℝ := (volume (enclosed k)).toReal

/-- f(x) = kx²e^(-x) は連続。 -/
theorem continuous_f (k : ℝ) : Continuous (f k) := by
  unfold f
  fun_prop

/-- f の導関数は f'(x) = k(2x - x²)e^(-x)。 -/
theorem hasDerivAt_f (k x : ℝ) : HasDerivAt (f k) (k * (2 * x - x ^ 2) * exp (-x)) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul k).mul (hasDerivAt_neg x).exp
  convert h using 1
  · funext y
    simp [f]
  · push_cast
    ring

/-- f' の導関数は f''(x) = k(x² - 4x + 2)e^(-x)。 -/
theorem hasDerivAt_deriv_f (k x : ℝ) :
    HasDerivAt (fun x ↦ k * (2 * x - x ^ 2) * exp (-x)) (k * (x ^ 2 - 4 * x + 2) * exp (-x)) x := by
  have h := ((((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_pow 2 x)).const_mul k).mul
    (hasDerivAt_neg x).exp
  convert h using 1
  · funext y
    simp
  · simp only [id, Pi.sub_apply]
    push_cast
    ring

/-- f'(x) = k(2x - x²)e^(-x)。 -/
theorem deriv_f (k : ℝ) : deriv (f k) = fun x ↦ k * (2 * x - x ^ 2) * exp (-x) :=
  funext fun x ↦ (hasDerivAt_f k x).deriv

/-- f''(x) = k(x² - 4x + 2)e^(-x)。 -/
theorem deriv2_f (k x : ℝ) : deriv^[2] (f k) x = k * (x ^ 2 - 4 * x + 2) * exp (-x) := by
  rw [Function.iterate_succ_apply, Function.iterate_one, deriv_f, (hasDerivAt_deriv_f k x).deriv]

/-- k = e のとき f(x) = x²e^(1-x)。 -/
theorem f_exp_one (x : ℝ) : f (exp 1) x = x ^ 2 * exp (1 - x) := by
  rw [f, sub_eq_add_neg, exp_add]
  ring

/-- 曲線 y = h(x) の x = t における接線が直線 y = x と一致するのは，h'(t) = 1 かつ h(t) = t の
とき。 -/
theorem tangent_eq_line_iff (h : ℝ → ℝ) (t : ℝ) :
    tangent h t = line ↔ deriv h t = 1 ∧ h t = t := by
  constructor
  · intro he
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ tangent h t := he ▸ (rfl : (0 : ℝ) = 0)
    have h1 : ((1 : ℝ), (1 : ℝ)) ∈ tangent h t := he ▸ (rfl : (1 : ℝ) = 1)
    simp only [tangent, Set.mem_ofPred_eq] at h0 h1
    have hd : deriv h t = 1 := by linarith
    refine ⟨hd, ?_⟩
    rw [hd] at h0
    linarith
  · rintro ⟨hd, hv⟩
    ext X
    simp only [tangent, line, Set.mem_ofPred_eq, hd, hv]
    ring_nf

/-- f(t) = t かつ f'(t) = 1 ならば t = 1，k = e。 -/
theorem eq_one_and_eq_exp_one {k t : ℝ}
    (hd : k * (2 * t - t ^ 2) * exp (-t) = 1) (hv : k * t ^ 2 * exp (-t) = t) :
    t = 1 ∧ k = exp 1 := by
  -- u = kte^(-t) とおくと，f(t) = tu，f'(t) = u(2 - t)
  set u := k * t * exp (-t) with hu
  have ht : t ≠ 0 := by
    rintro rfl
    norm_num at hd
  have hu1 : u = 1 := by
    have : t * (u - 1) = 0 := by rw [hu]; linear_combination hv
    have := (mul_eq_zero.1 this).resolve_left ht
    linarith
  have ht1 : t = 1 := by
    have : u * (2 - t) = 1 := by rw [hu]; linear_combination hd
    rw [hu1] at this
    linarith
  refine ⟨ht1, ?_⟩
  rw [hu, ht1] at hu1
  have : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  calc k = k * 1 * exp (-1) * exp 1 := by rw [mul_assoc (k * 1), this]; ring
    _ = exp 1 := by rw [hu1, one_mul]

/-- (1) 曲線 y = f(x) が直線 y = x に接するのは k = e のときに限る。 -/
theorem part1 (k : ℝ) (hk : 0 < k) : IsTangent k ↔ k = exp 1 := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hd, hv⟩ := (tangent_eq_line_iff _ t).1 ht
    rw [(hasDerivAt_f k t).deriv] at hd
    exact (eq_one_and_eq_exp_one hd hv).2
  · rintro rfl
    refine ⟨1, (tangent_eq_line_iff _ 1).2 ⟨?_, ?_⟩⟩
    · rw [(hasDerivAt_f _ 1).deriv, show (2 : ℝ) * 1 - 1 ^ 2 = 1 by norm_num, mul_one,
        ← exp_add]
      norm_num
    · rw [f_exp_one]
      norm_num

/-- k > 0 のとき，x < 0 で f'(x) < 0 だから，f は x ≤ 0 で減少する。 -/
theorem strictAntiOn_Iic {k : ℝ} (hk : 0 < k) : StrictAntiOn (f k) (Set.Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 0) (continuous_f k).continuousOn
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv_f]
  have : 2 * x - x ^ 2 < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk this) (exp_pos _)

/-- k > 0 のとき，0 < x < 2 で f'(x) > 0 だから，f は 0 ≤ x ≤ 2 で増加する。 -/
theorem strictMonoOn_Icc {k : ℝ} (hk : 0 < k) : StrictMonoOn (f k) (Set.Icc 0 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 2) (continuous_f k).continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f]
  have : 0 < 2 * x - x ^ 2 := by nlinarith
  positivity

/-- k > 0 のとき，x > 2 で f'(x) < 0 だから，f は x ≥ 2 で減少する。 -/
theorem strictAntiOn_Ici {k : ℝ} (hk : 0 < k) : StrictAntiOn (f k) (Set.Ici 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 2) (continuous_f k).continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f]
  have : 2 * x - x ^ 2 < 0 := by nlinarith
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk this) (exp_pos _)

/-- x² - 4x + 2 = (x - (2 - √2))(x - (2 + √2))。 -/
theorem quad_eq (x : ℝ) : x ^ 2 - 4 * x + 2 = (x - (2 - √2)) * (x - (2 + √2)) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination this

/-- k > 0 のとき，x < 2 - √2 で f''(x) > 0 だから，f はそこで下に凸。 -/
theorem strictConvexOn_Iio {k : ℝ} (hk : 0 < k) : StrictConvexOn ℝ (Set.Iio (2 - √2)) (f k) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Iio _) (continuous_f k).continuousOn
  intro x hx
  rw [Set.mem_Iio] at hx
  have hs := Real.sqrt_nonneg 2
  rw [deriv2_f, quad_eq]
  have : 0 < (x - (2 - √2)) * (x - (2 + √2)) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  positivity

/-- k > 0 のとき，2 - √2 < x < 2 + √2 で f''(x) < 0 だから，f はそこで上に凸。 -/
theorem strictConcaveOn_Ioo {k : ℝ} (hk : 0 < k) :
    StrictConcaveOn ℝ (Set.Ioo (2 - √2) (2 + √2)) (f k) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) (continuous_f k).continuousOn
  intro x hx
  rw [Set.mem_Ioo] at hx
  rw [deriv2_f, quad_eq]
  have : (x - (2 - √2)) * (x - (2 + √2)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk this) (exp_pos _)

/-- k > 0 のとき，x > 2 + √2 で f''(x) > 0 だから，f はそこで下に凸。 -/
theorem strictConvexOn_Ioi {k : ℝ} (hk : 0 < k) : StrictConvexOn ℝ (Set.Ioi (2 + √2)) (f k) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _) (continuous_f k).continuousOn
  intro x hx
  rw [Set.mem_Ioi] at hx
  have hs := Real.sqrt_nonneg 2
  rw [deriv2_f, quad_eq]
  have : 0 < (x - (2 - √2)) * (x - (2 + √2)) := mul_pos (by linarith) (by linarith)
  positivity

/-- 開区間 (u, v)（u < v）で狭義に下に凸かつ狭義に上に凸な関数はない。 -/
theorem false_of_strictConvexOn_of_strictConcaveOn {g : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (h₁ : StrictConvexOn ℝ (Set.Ioo u v) g) (h₂ : StrictConcaveOn ℝ (Set.Ioo u v) g) : False := by
  have hx : u + (v - u) / 4 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hy : u + 3 * (v - u) / 4 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hne : u + (v - u) / 4 ≠ u + 3 * (v - u) / 4 := by
    intro h
    linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  exact lt_asymm (h₁.2 hx hy hne hhalf hhalf (by norm_num))
    (h₂.2 hx hy hne hhalf hhalf (by norm_num))

/-- 変曲点の x 座標 a を中心とする開区間 (a - δ, a + δ) で，曲線が狭義に下に凸になることはない。 -/
theorem false_of_isInflectionPoint_of_strictConvexOn {g : ℝ → ℝ} {Q : ℝ × ℝ}
    (hQ : IsInflectionPoint g Q) {δ : ℝ} (hδ : 0 < δ)
    (h : StrictConvexOn ℝ (Set.Ioo (Q.1 - δ) (Q.1 + δ)) g) : False := by
  obtain ⟨-, ε, hε, h' | h'⟩ := hQ
  · -- 右側 (a, a + min ε δ) で下に凸かつ上に凸
    have hm : 0 < min ε δ := lt_min hε hδ
    exact false_of_strictConvexOn_of_strictConcaveOn (by linarith : Q.1 < Q.1 + min ε δ)
      (h.subset (Set.Ioo_subset_Ioo (by linarith) (by linarith [min_le_right ε δ]))
        (convex_Ioo _ _))
      (h'.2.subset (Set.Ioo_subset_Ioo le_rfl (by linarith [min_le_left ε δ])) (convex_Ioo _ _))
  · -- 左側 (a - min ε δ, a) で下に凸かつ上に凸
    have hm : 0 < min ε δ := lt_min hε hδ
    exact false_of_strictConvexOn_of_strictConcaveOn (by linarith : Q.1 - min ε δ < Q.1)
      (h.subset (Set.Ioo_subset_Ioo (by linarith [min_le_right ε δ]) (by linarith))
        (convex_Ioo _ _))
      (h'.1.subset (Set.Ioo_subset_Ioo (by linarith [min_le_left ε δ]) le_rfl) (convex_Ioo _ _))

/-- 変曲点の x 座標 a を中心とする開区間 (a - δ, a + δ) で，曲線が狭義に上に凸になることはない。 -/
theorem false_of_isInflectionPoint_of_strictConcaveOn {g : ℝ → ℝ} {Q : ℝ × ℝ}
    (hQ : IsInflectionPoint g Q) {δ : ℝ} (hδ : 0 < δ)
    (h : StrictConcaveOn ℝ (Set.Ioo (Q.1 - δ) (Q.1 + δ)) g) : False := by
  obtain ⟨-, ε, hε, h' | h'⟩ := hQ
  · -- 左側 (a - min ε δ, a) で下に凸かつ上に凸
    have hm : 0 < min ε δ := lt_min hε hδ
    exact false_of_strictConvexOn_of_strictConcaveOn (by linarith : Q.1 - min ε δ < Q.1)
      (h'.1.subset (Set.Ioo_subset_Ioo (by linarith [min_le_left ε δ]) le_rfl) (convex_Ioo _ _))
      (h.subset (Set.Ioo_subset_Ioo (by linarith [min_le_right ε δ]) (by linarith))
        (convex_Ioo _ _))
  · -- 右側 (a, a + min ε δ) で下に凸かつ上に凸
    have hm : 0 < min ε δ := lt_min hε hδ
    exact false_of_strictConvexOn_of_strictConcaveOn (by linarith : Q.1 < Q.1 + min ε δ)
      (h'.2.subset (Set.Ioo_subset_Ioo le_rfl (by linarith [min_le_left ε δ])) (convex_Ioo _ _))
      (h.subset (Set.Ioo_subset_Ioo (by linarith) (by linarith [min_le_right ε δ]))
        (convex_Ioo _ _))

/-- k > 0 のとき，曲線 y = f(x) の変曲点は x = 2 ± √2 の2点：x 座標がそれ以外の点では，その点の
まわりで凹凸が一定（x < 2 - √2，2 - √2 < x < 2 + √2，x > 2 + √2 のいずれかの中）で，x = 2 ± √2 の
左右では凹凸が入れ替わる。 -/
theorem inflectionPoints_eq {k : ℝ} (hk : 0 < k) :
    {Q | IsInflectionPoint (f k) Q} = {(2 - √2, f k (2 - √2)), (2 + √2, f k (2 + √2))} := by
  have hs : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hQ
    have hb : b = f k a := hQ.1
    subst hb
    suffices ha : a = 2 - √2 ∨ a = 2 + √2 by
      rcases ha with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    by_contra hne
    push Not at hne
    obtain ⟨h₁, h₂⟩ := hne
    rcases lt_or_gt_of_ne h₁ with h₁ | h₁
    · -- a < 2 - √2
      refine false_of_isInflectionPoint_of_strictConvexOn hQ (δ := 2 - √2 - a) (by linarith)
        ((strictConvexOn_Iio hk).subset ?_ (convex_Ioo _ _))
      intro x hx
      simp only [Set.mem_Ioo] at hx
      simp only [Set.mem_Iio]
      linarith [hx.2]
    rcases lt_or_gt_of_ne h₂ with h₂ | h₂
    · -- 2 - √2 < a < 2 + √2
      refine false_of_isInflectionPoint_of_strictConcaveOn hQ
        (δ := min (a - (2 - √2)) (2 + √2 - a)) (lt_min (by linarith) (by linarith))
        ((strictConcaveOn_Ioo hk).subset ?_ (convex_Ioo _ _))
      intro x hx
      simp only [Set.mem_Ioo] at hx ⊢
      constructor
      · linarith [hx.1, min_le_left (a - (2 - √2)) (2 + √2 - a)]
      · linarith [hx.2, min_le_right (a - (2 - √2)) (2 + √2 - a)]
    · -- a > 2 + √2
      refine false_of_isInflectionPoint_of_strictConvexOn hQ (δ := a - (2 + √2)) (by linarith)
        ((strictConvexOn_Ioi hk).subset ?_ (convex_Ioo _ _))
      intro x hx
      simp only [Set.mem_Ioo] at hx
      simp only [Set.mem_Ioi]
      linarith [hx.1]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · -- x = 2 - √2：左で下に凸，右で上に凸
      refine ⟨rfl, √2, hs, Or.inl ⟨?_, ?_⟩⟩
      · exact (strictConvexOn_Iio hk).subset Set.Ioo_subset_Iio_self (convex_Ioo _ _)
      · exact (strictConcaveOn_Ioo hk).subset (Set.Ioo_subset_Ioo le_rfl (by linarith))
          (convex_Ioo _ _)
    · -- x = 2 + √2：左で上に凸，右で下に凸
      refine ⟨rfl, √2, hs, Or.inr ⟨?_, ?_⟩⟩
      · exact (strictConcaveOn_Ioo hk).subset (Set.Ioo_subset_Ioo (by linarith) le_rfl)
          (convex_Ioo _ _)
      · exact (strictConvexOn_Ioi hk).subset Set.Ioo_subset_Ioi_self (convex_Ioo _ _)

/-- 変曲点の y 座標：f(2 - √2) = (6 - 4√2)e^(-1 + √2)（k = e）。 -/
theorem f_two_sub_sqrt_two : f (exp 1) (2 - √2) = (6 - 4 * √2) * exp (-1 + √2) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [f_exp_one]
  congr 1
  · linear_combination this
  · ring_nf

/-- 変曲点の y 座標：f(2 + √2) = (6 + 4√2)e^(-1 - √2)（k = e）。 -/
theorem f_two_add_sqrt_two : f (exp 1) (2 + √2) = (6 + 4 * √2) * exp (-1 - √2) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [f_exp_one]
  congr 1
  · linear_combination this
  · ring_nf

/-- 変曲点の y 座標の比較：f(β)/f(α) = (6 + 4√2)e^(-1-√2)/((6 - 4√2)e^(-1+√2)) = (17 + 12√2)/e^(2√2)
で，17 + 12√2 > 17 + 12 × 1.4 = 33.8，e^(2√2) < 3³ = 27 だから
(6 - 4√2)e^(-1 + √2) < (6 + 4√2)e^(-1 - √2)。 -/
theorem inflection_y_lt : (6 - 4 * √2) * exp (-1 + √2) < (6 + 4 * √2) * exp (-1 - √2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs1 : 1.4 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : √2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  -- 6 + 4√2 = (17 + 12√2)(6 - 4√2)，e^(-1+√2) = e^(2√2) e^(-1-√2)
  have h6 : 6 + 4 * √2 = (17 + 12 * √2) * (6 - 4 * √2) := by linear_combination 48 * hs
  have he : exp (-1 + √2) = exp (2 * √2) * exp (-1 - √2) := by
    rw [← exp_add]
    ring_nf
  have h17 : 33.8 < 17 + 12 * √2 := by linarith
  have h3 : exp (2 * √2) < 3 ^ 3 := by
    calc exp (2 * √2) < exp 3 := exp_lt_exp.2 (by linarith)
      _ = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      _ < 3 ^ 3 := by gcongr; exact exp_one_lt_three
  have h : exp (2 * √2) < 17 + 12 * √2 := by linarith
  rw [he, h6]
  have := mul_lt_mul_of_pos_right h
    (mul_pos (by linarith : (0 : ℝ) < 6 - 4 * √2) (exp_pos (-1 - √2)))
  linarith

/-- x → ∞ のとき f(x) = k · x²e^(-x) → 0（x²/e^x → 0 を用いる）。 -/
theorem tendsto_f_atTop (k : ℝ) : Tendsto (f k) atTop (𝓝 0) := by
  have : f k = fun x ↦ k * (x ^ 2 * exp (-x)) := by
    funext x
    unfold f
    ring
  rw [this]
  simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul k

/-- k > 0 のとき，x ≤ -1 では f(x) ≥ k · (-x) だから，x → -∞ のとき f(x) → ∞。 -/
theorem tendsto_f_atBot {k : ℝ} (hk : 0 < k) : Tendsto (f k) atBot atTop := by
  refine tendsto_atTop_mono' atBot ?_ (tendsto_neg_atBot_atTop.const_mul_atTop hk)
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have he : 1 ≤ exp (-x) := one_le_exp (by linarith)
  have h1 : -x ≤ x ^ 2 := by nlinarith
  have h2 : x ^ 2 ≤ x ^ 2 * exp (-x) := le_mul_of_one_le_right (sq_nonneg x) he
  change k * -x ≤ k * x ^ 2 * exp (-x)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hk.le

/-- (2) f(x) = x²e^(1-x) であり，f は x ≤ 0 で減少，0 ≤ x ≤ 2 で増加，x ≥ 2 で減少し，
x = 0 で極小値 0，x = 2 で極大値 4/e をとる。x < 2 - √2，x > 2 + √2 で下に凸，
2 - √2 < x < 2 + √2 で上に凸であり，変曲点は (2 - √2, (6 - 4√2)e^(-1 + √2)) と
(2 + √2, (6 + 4√2)e^(-1 - √2)) の2点で，y 座標は (6 - 4√2)e^(-1 + √2) < (6 + 4√2)e^(-1 - √2)。
x → ∞ で f(x) → 0（漸近線 y = 0），x → -∞ で f(x) → ∞。 -/
theorem part2 (k : ℝ) (hk : 0 < k) (h : IsTangent k) :
    (∀ x, f k x = x ^ 2 * exp (1 - x)) ∧
      StrictAntiOn (f k) (Set.Iic 0) ∧ StrictMonoOn (f k) (Set.Icc 0 2) ∧
      StrictAntiOn (f k) (Set.Ici 2) ∧
      IsLocalMin (f k) 0 ∧ f k 0 = 0 ∧ IsLocalMax (f k) 2 ∧ f k 2 = 4 / exp 1 ∧
      StrictConvexOn ℝ (Set.Iio (2 - √2)) (f k) ∧
      StrictConcaveOn ℝ (Set.Ioo (2 - √2) (2 + √2)) (f k) ∧
      StrictConvexOn ℝ (Set.Ioi (2 + √2)) (f k) ∧
      {Q | IsInflectionPoint (f k) Q} =
        {(2 - √2, (6 - 4 * √2) * exp (-1 + √2)), (2 + √2, (6 + 4 * √2) * exp (-1 - √2))} ∧
      (6 - 4 * √2) * exp (-1 + √2) < (6 + 4 * √2) * exp (-1 - √2) ∧
      Tendsto (f k) atTop (𝓝 0) ∧ Tendsto (f k) atBot atTop := by
  obtain rfl := (part1 k hk).1 h
  refine ⟨f_exp_one, strictAntiOn_Iic hk, strictMonoOn_Icc hk, strictAntiOn_Ici hk, ?_, ?_, ?_, ?_,
    strictConvexOn_Iio hk, strictConcaveOn_Ioo hk, strictConvexOn_Ioi hk, ?_, inflection_y_lt,
    tendsto_f_atTop _, tendsto_f_atBot hk⟩
  · -- x = 0 の左で減少，右で増加
    exact isLocalMin_of_anti_mono (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 2)
      ((strictAntiOn_Iic hk).antitoneOn.mono Set.Ioc_subset_Iic_self)
      ((strictMonoOn_Icc hk).monotoneOn.mono Set.Ico_subset_Icc_self)
  · simp [f]
  · -- x = 2 の左で増加，右で減少
    exact isLocalMax_of_mono_anti (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
      ((strictMonoOn_Icc hk).monotoneOn.mono Set.Ioc_subset_Icc_self)
      ((strictAntiOn_Ici hk).antitoneOn.mono Set.Ico_subset_Ici_self)
  · rw [f_exp_one, div_eq_mul_inv, ← exp_neg]
    norm_num
  · rw [inflectionPoints_eq hk, f_two_sub_sqrt_two, f_two_add_sqrt_two]

/-- k ≥ 0 のとき f(x) ≥ 0。 -/
theorem f_nonneg {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : 0 ≤ f k x := by
  unfold f
  positivity

/-- x > 0，x ≠ 1 のとき，e^(x-1) > x（接線 y = x の上側）より f(x) = x · xe^(1-x) < x（k = e）。 -/
theorem f_lt_self {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : f (exp 1) x < x := by
  have h₁ : x < exp (x - 1) := by
    have := add_one_lt_exp (sub_ne_zero.2 hx1)
    linarith
  have h₂ : exp (x - 1) * exp (1 - x) = 1 := by
    rw [← exp_add]
    norm_num
  have h₃ : x * exp (1 - x) < 1 := by
    have := mul_lt_mul_of_pos_right h₁ (exp_pos (1 - x))
    linarith
  rw [f_exp_one]
  have := mul_lt_mul_of_pos_left h₃ hx
  linarith

/-- x ≥ 0 のとき f(x) ≤ x（k = e）。 -/
theorem f_le_self {x : ℝ} (hx : 0 ≤ x) : f (exp 1) x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [f]
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [f_exp_one]
    norm_num
  · exact (f_lt_self hx hx1).le

/-- x ≥ 1 で f(x) - x は減少する（x > 1 で (f(x) - x)' = x(2 - x)e^(1-x) - 1 < 0）（k = e）。 -/
theorem strictAntiOn_f_sub_self : StrictAntiOn (fun x ↦ f (exp 1) x - x) (Set.Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1) ((continuous_f _).sub continuous_id).continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [((hasDerivAt_f _ x).sub (hasDerivAt_id x)).deriv]
  have he : exp 1 * exp (-x) = exp (1 - x) := by
    rw [← exp_add]
    ring_nf
  have he1 : exp (1 - x) < 1 := (exp_lt_exp.2 (by linarith : 1 - x < 0)).trans_eq exp_zero
  have he0 := exp_pos (1 - x)
  -- x(2 - x) ≤ 1，0 < e^(1-x) < 1
  have hq : 2 * x - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
  have : exp 1 * (2 * x - x ^ 2) * exp (-x) = (2 * x - x ^ 2) * exp (1 - x) := by
    rw [← he]
    ring
  rw [this]
  nlinarith [mul_nonneg (sub_nonneg.2 hq) he0.le]

/-- 曲線上にも直線上にもない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が曲線とも直線とも
交わらなければ，p を含む連結成分は有界でない。 -/
theorem not_isBounded_of_ray {k : ℝ} {p v : ℝ × ℝ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → (p.1 + t * v.1, p.2 + t * v.2) ∉ curve k ∪ line) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve k ∪ line)ᶜ p) := by
  intro hb
  have hray (t : ℝ) : p + t • v = (p.1 + t * v.1, p.2 + t * v.2) := by ext <;> simp
  have hsub : (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 ⊆ connectedComponentIn (curve k ∪ line)ᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ (by fun_prop)
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      change p + t • v ∉ curve k ∪ line
      rw [hray]
      exact h t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hp : ‖p‖ ≤ C := by simpa using hC _ ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩
  have ht : 0 ≤ (C + ‖p‖ + 1) / ‖v‖ := div_nonneg (by linarith [norm_nonneg p]) hv'.le
  have h₁ := hC _ ⟨_, ht, rfl⟩
  have h₂ := norm_sub_le (p + ((C + ‖p‖ + 1) / ‖v‖) • v) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hv'.ne'] at h₂
  linarith

/-- k = e のとき，囲まれた部分は 0 < x < 1，f(x) < y < x の部分。 -/
theorem enclosed_eq : enclosed (exp 1) = regionBetween (f (exp 1)) id (Set.Ioo 0 1) := by
  have he : (0 : ℝ) ≤ exp 1 := (exp_pos 1).le
  have hf1 : f (exp 1) 1 = 1 := by rw [f_exp_one]; norm_num
  have hf0 : f (exp 1) 0 = 0 := by simp [f]
  ext ⟨x, y⟩
  simp only [enclosed, regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo, id]
  constructor
  · rintro ⟨hpc, hb⟩
    by_contra hR
    have hc : y ≠ f (exp 1) x := fun h ↦ hpc (Or.inl h)
    have hl : y ≠ x := fun h ↦ hpc (Or.inr h)
    rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hl with hl | hl
    · -- 曲線と直線より下：下向きの半直線
      refine not_isBounded_of_ray (v := (0, -1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · exact absurd hq (by change ¬ (y + -t = f (exp 1) x); intro; linarith)
      · exact absurd hq (by change ¬ (y + -t = x); intro; linarith)
    · -- x < y < f(x)：x < 0 で，左向きの半直線
      have hx : x < 0 := by
        by_contra hx
        push Not at hx
        linarith [f_le_self hx]
      refine not_isBounded_of_ray (v := (-1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y = f (exp 1) (x + -t) at hq
        have : f (exp 1) x ≤ f (exp 1) (x + -t) :=
          (strictAntiOn_Iic (exp_pos 1)).antitoneOn (Set.mem_Iic.2 (by linarith))
            (Set.mem_Iic.2 hx.le) (by linarith)
        linarith
      · change y = x + -t at hq
        linarith
    · -- f(x) < y < x：x > 1 で，傾き 1 の右上向きの半直線
      have hx0 : 0 < x := by
        by_contra hx
        push Not at hx
        linarith [f_nonneg he x]
      have hx1 : 1 < x := by
        by_contra hx
        push Not at hx
        rcases eq_or_lt_of_le hx with rfl | hx
        · rw [hf1] at hc
          linarith
        · exact hR ⟨⟨hx0, hx⟩, hc, hl⟩
      refine not_isBounded_of_ray (v := (1, 1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_one] at hq
      rcases hq with hq | hq
      · change y + t = f (exp 1) (x + t) at hq
        have : f (exp 1) (x + t) - (x + t) ≤ f (exp 1) x - x :=
          strictAntiOn_f_sub_self.antitoneOn (Set.mem_Ici.2 hx1.le)
            (Set.mem_Ici.2 (by linarith)) (by linarith)
        linarith
      · change y + t = x + t at hq
        linarith
    · -- 曲線と直線より上：上向きの半直線
      refine not_isBounded_of_ray (v := (0, 1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + t = f (exp 1) x at hq
        linarith
      · change y + t = x at hq
        linarith
  · rintro ⟨⟨hx0, hx1⟩, hyc, hyl⟩
    have hpc : (x, y) ∉ curve (exp 1) ∪ line := by
      rintro (h | h)
      · change y = f (exp 1) x at h
        linarith
      · change y = x at h
        linarith
    let R : Set (ℝ × ℝ) := {q | (0 < q.1 ∧ q.1 < 1) ∧ f (exp 1) q.1 < q.2 ∧ q.2 < q.1}
    let K : Set (ℝ × ℝ) := {q | (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ f (exp 1) q.1 ≤ q.2 ∧ q.2 ≤ q.1}
    have hc := continuous_f (exp 1)
    have hRo : IsOpen R :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt (hc.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_fst))
    have hKc : IsClosed K :=
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le (hc.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_fst))
    -- K のうち R に入らない点（境界）は曲線上または直線上にある
    have hKR : ∀ q ∈ K, q ∉ curve (exp 1) ∪ line → q ∈ R := by
      rintro ⟨a, b⟩ ⟨⟨ha0, ha1⟩, hbc, hbl⟩ hq
      simp only at ha0 ha1 hbc hbl
      have hc' : b ≠ f (exp 1) a := fun h ↦ hq (Or.inl h)
      have hl' : b ≠ a := fun h ↦ hq (Or.inr h)
      rcases eq_or_lt_of_le ha0 with rfl | ha0
      · rw [hf0] at hbc
        exact absurd (le_antisymm hbl hbc) hl'
      rcases eq_or_lt_of_le ha1 with rfl | ha1
      · rw [hf1] at hbc
        exact absurd (le_antisymm hbl hbc) hl'
      exact ⟨⟨ha0, ha1⟩, lt_of_le_of_ne hbc hc'.symm, lt_of_le_of_ne hbl hl'⟩
    have hsub : connectedComponentIn (curve (exp 1) ∪ line)ᶜ (x, y) ⊆ R :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hRo hKc.isOpen_compl
        (Set.disjoint_compl_right_iff_subset.2 fun q hq ↦
          ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2.1.le, hq.2.2.le⟩)
        (fun q hq ↦ by
          by_cases hqK : q ∈ K
          · exact Or.inl (hKR q hqK (connectedComponentIn_subset _ _ hq))
          · exact Or.inr hqK)
        ⟨(x, y), mem_connectedComponentIn hpc, ⟨hx0, hx1⟩, hyc, hyl⟩
    refine ⟨hpc, ((Metric.isBounded_Icc (0 : ℝ) 1).prod
      (Metric.isBounded_Icc (0 : ℝ) 1)).subset (hsub.trans ?_)⟩
    rintro ⟨a, b⟩ ⟨⟨ha0, ha1⟩, hbc, hbl⟩
    simp only at ha0 ha1 hbc hbl
    exact ⟨⟨ha0.le, ha1.le⟩, (f_nonneg he a).trans hbc.le, by linarith⟩

/-- 部分積分を2回用いて ∫_0^1 x²e^(1-x) dx = [-x²e^(1-x)]_0^1 + ∫_0^1 2xe^(1-x) dx
= [-(x² + 2x)e^(1-x)]_0^1 + ∫_0^1 2e^(1-x) dx = [-(x² + 2x + 2)e^(1-x)]_0^1 = 2e - 5（k = e）。 -/
theorem integral_f : ∫ x in (0 : ℝ)..1, f (exp 1) x = 2 * exp 1 - 5 := by
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ -exp (1 - x)) (exp (1 - x)) x := by
    intro x _
    convert ((hasDerivAt_id x).const_sub 1).exp.neg using 1
    · funext y
      simp
    · simp
  have hce : Continuous fun x : ℝ ↦ exp (1 - x) := by fun_prop
  -- 1回目：u = x²，v = -e^(1-x)
  have h₁ : ∫ x in (0 : ℝ)..1, x ^ 2 * exp (1 - x) =
      1 ^ 2 * -exp (1 - 1) - 0 ^ 2 * -exp (1 - 0) - ∫ x in (0 : ℝ)..1, 2 * x * -exp (1 - x) := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ ?_) hv
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable _ _)
      (hce.intervalIntegrable _ _)
    convert hasDerivAt_pow 2 x using 1
    push_cast
    ring
  -- 2回目：u = 2x，v = -e^(1-x)
  have h₂ : ∫ x in (0 : ℝ)..1, 2 * x * exp (1 - x) =
      2 * 1 * -exp (1 - 1) - 2 * 0 * -exp (1 - 0) - ∫ x in (0 : ℝ)..1, 2 * -exp (1 - x) := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ ?_) hv
      (continuous_const.intervalIntegrable _ _) (hce.intervalIntegrable _ _)
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  -- ∫_0^1 2e^(1-x) dx = [-2e^(1-x)]_0^1
  have h₃ : ∫ x in (0 : ℝ)..1, 2 * exp (1 - x) = 2 * -exp (1 - 1) - 2 * -exp (1 - 0) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hv
      (hce.intervalIntegrable _ _)]
    ring
  have hf : (fun x ↦ f (exp 1) x) = fun x ↦ x ^ 2 * exp (1 - x) := funext f_exp_one
  simp only [mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add] at h₁ h₂
  rw [hf, h₁, h₂, h₃]
  norm_num
  ring

/-- (3) 曲線 y = f(x) と直線 y = x で囲まれた部分の面積は S = 11/2 - 2e。 -/
theorem part3 (k : ℝ) (hk : 0 < k) (h : IsTangent k) : area k = 11 / 2 - 2 * exp 1 := by
  obtain rfl := (part1 k hk).1 h
  have hc := continuous_f (exp 1)
  rw [area, enclosed_eq, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    (continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo
    (fun x hx ↦ f_le_self hx.1.le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.sub_apply, id]
  -- S = △OAB - ∫_0^1 x²e^(1-x) dx = 1/2 - (2e - 5)
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), integral_id,
    integral_f, ENNReal.toReal_ofReal] <;>
  linarith [exp_one_lt_d9]

namespace Alt.TangentLine

/-- 接線 y = h'(t)(x - t) + h(t) = h'(t)x + (h(t) - th'(t)) が直線 y = x と一致するのは，傾きが 1
かつ y 切片が 0 のとき。 -/
theorem tangent_eq_line_iff_intercept (h : ℝ → ℝ) (t : ℝ) :
    tangent h t = line ↔ deriv h t = 1 ∧ h t - t * deriv h t = 0 := by
  rw [tangent_eq_line_iff]
  constructor
  · rintro ⟨hd, hv⟩
    refine ⟨hd, ?_⟩
    rw [hd, hv]
    ring
  · rintro ⟨hd, hv⟩
    rw [hd] at hv
    exact ⟨hd, by linarith⟩

/-- y 切片 f(t) - tf'(t) は kt²(t - 1)e^(-t) と因数分解できる。 -/
theorem intercept_eq (k t : ℝ) :
    f k t - t * (k * (2 * t - t ^ 2) * exp (-t)) = k * t ^ 2 * (t - 1) * exp (-t) := by
  unfold f
  ring

/-- k ≠ 0 のとき，y 切片が 0 となる接点は t = 0 または t = 1。 -/
theorem eq_zero_or_eq_one {k t : ℝ} (hk : k ≠ 0)
    (h : f k t - t * (k * (2 * t - t ^ 2) * exp (-t)) = 0) : t = 0 ∨ t = 1 := by
  rw [intercept_eq] at h
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hk
      · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h)
    · exact Or.inr (by linarith)
  · exact absurd h (exp_pos _).ne'

/-- 接点 t = 1 での傾きの条件 f'(1) = ke^(-1) = 1 より k = e。 -/
theorem eq_exp_one_of_slope {k : ℝ} (hd : k * (2 * 1 - 1 ^ 2) * exp (-1) = 1) : k = exp 1 := by
  have he : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  calc k = k * (2 * 1 - 1 ^ 2) * (exp (-1) * exp 1) := by rw [he]; ring
    _ = exp 1 := by rw [← mul_assoc, hd, one_mul]

/-- (1) 別解（接線の方程式）：曲線 y = f(x) が直線 y = x に接するのは k = e のときに限る。 -/
theorem part1 (k : ℝ) (hk : 0 < k) : IsTangent k ↔ k = exp 1 := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hd, hb⟩ := (tangent_eq_line_iff_intercept _ t).1 ht
    rw [(hasDerivAt_f k t).deriv] at hd hb
    rcases eq_zero_or_eq_one hk.ne' hb with rfl | rfl
    · -- t = 0 では傾き f'(0) = 0 ≠ 1
      norm_num at hd
    · exact eq_exp_one_of_slope hd
  · rintro rfl
    refine ⟨1, (tangent_eq_line_iff_intercept _ 1).2 ⟨?_, ?_⟩⟩
    · rw [(hasDerivAt_f _ 1).deriv, show (2 : ℝ) * 1 - 1 ^ 2 = 1 by norm_num, mul_one,
        ← exp_add]
      norm_num
    · rw [(hasDerivAt_f _ 1).deriv, intercept_eq]
      norm_num

end Alt.TangentLine

namespace Alt.UndeterminedCoefficients

/-- (ax² + bx + c)e^(1-x) の導関数は (-ax² + (2a - b)x + (b - c))e^(1-x)。 -/
theorem hasDerivAt_quad_mul_exp (a b c x : ℝ) :
    HasDerivAt (fun x ↦ (a * x ^ 2 + b * x + c) * exp (1 - x))
      ((-a * x ^ 2 + (2 * a - b) * x + (b - c)) * exp (1 - x)) x := by
  have h₁ : HasDerivAt (fun x ↦ a * x ^ 2 + b * x + c) (a * (2 * x) + b) x := by
    convert (((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const c
      using 1
    · funext y
      rfl
    · push_cast
      ring
  have h₂ : HasDerivAt (fun x ↦ exp (1 - x)) (-exp (1 - x)) x := by
    convert ((hasDerivAt_id x).const_sub 1).exp using 1
    · rfl
    · rw [id_eq, mul_neg_one]
  convert h₁.mul h₂ using 1
  ring

/-- 係数が -a = 1，2a - b = 0，b - c = 0 を満たせば，(ax² + bx + c)e^(1-x) の導関数は x²e^(1-x)
（係数比較）。 -/
theorem hasDerivAt_of_coeff {a b c : ℝ} (ha : -a = 1) (hb : 2 * a - b = 0) (hc : b - c = 0)
    (x : ℝ) :
    HasDerivAt (fun x ↦ (a * x ^ 2 + b * x + c) * exp (1 - x)) (x ^ 2 * exp (1 - x)) x := by
  convert hasDerivAt_quad_mul_exp a b c x using 1
  rw [ha, hb, hc]
  ring

/-- 係数比較で得た a = -1，b = -2，c = -2 より，-(x² + 2x + 2)e^(1-x) を原始関数として
∫_0^1 x²e^(1-x) dx = -5 + 2e（k = e）。 -/
theorem integral_f : ∫ x in (0 : ℝ)..1, f (exp 1) x = 2 * exp 1 - 5 := by
  have hf : (fun x ↦ f (exp 1) x) = fun x ↦ x ^ 2 * exp (1 - x) := funext f_exp_one
  rw [hf, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_of_coeff (a := -1) (b := -2) (c := -2) (by norm_num) (by norm_num)
      (by norm_num) x)
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * exp (1 - x)).intervalIntegrable _ _)]
  simp only [sub_self, exp_zero, sub_zero]
  ring

/-- (3) 別解（未定係数法）：曲線 y = f(x) と直線 y = x で囲まれた部分の面積は S = 11/2 - 2e。 -/
theorem part3 (k : ℝ) (hk : 0 < k) (h : IsTangent k) : area k = 11 / 2 - 2 * exp 1 := by
  obtain rfl := (part1 k hk).1 h
  have hc := continuous_f (exp 1)
  rw [area, enclosed_eq, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    (continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo
    (fun x hx ↦ f_le_self hx.1.le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.sub_apply, id]
  -- S = △OAB - ∫_0^1 x²e^(1-x) dx = 1/2 - (2e - 5)
  rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), integral_id,
    integral_f, ENNReal.toReal_ofReal] <;>
  linarith [exp_one_lt_d9]

end Alt.UndeterminedCoefficients

end NyushiMath.Tohoku.Y2025.LateScience.Problem04
