module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem05

open Filter Topology Real

/-- 関数 fₙ(x) = e^(-x)xⁿ（n は正の整数）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := exp (-x) * x ^ n

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 正の実数 r に対する aₙ = ∫₀^r fₙ(x) dx（(3) の記法で aₙ(r)）。 -/
noncomputable def a (n : ℕ) (r : ℝ) : ℝ := ∫ x in 0..r, f n x

/-- fₙ(x) = e^(-x)xⁿ は連続。 -/
theorem continuous_f (n : ℕ) : Continuous (f n) := by
  unfold f
  fun_prop

/-- n ≥ 1 のとき，fₙ の導関数は fₙ'(x) = e^(-x)x^(n-1)(n - x)。 -/
theorem hasDerivAt_f {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (f n) (exp (-x) * x ^ (n - 1) * (n - x)) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (hasDerivAt_neg x).exp.mul (hasDerivAt_pow (m + 1) x)
  convert h using 1
  · funext y
    simp only [f, Pi.mul_apply]
  · simp only [add_tsub_cancel_right]
    push_cast
    ring

/-- n ≥ 2 のとき，fₙ' の導関数は fₙ''(x) = e^(-x)x^(n-2)(x² - 2nx + n(n - 1))。 -/
theorem hasDerivAt_deriv_f {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ exp (-x) * x ^ (n - 1) * (n - x))
      (exp (-x) * x ^ (n - 2) * (x ^ 2 - 2 * n * x + n * (n - 1))) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := ((hasDerivAt_neg x).exp.mul (hasDerivAt_pow (m + 1) x)).mul
    ((hasDerivAt_id x).const_sub ((m + 2 : ℕ) : ℝ))
  convert h using 1
  · funext y
    simp only [Pi.mul_apply, id, show m + 2 - 1 = m + 1 by omega]
  · simp only [Pi.mul_apply, id, add_tsub_cancel_right]
    push_cast
    ring

/-- n ≥ 1 のとき，fₙ'(x) = e^(-x)x^(n-1)(n - x)。 -/
theorem deriv_f {n : ℕ} (hn : 1 ≤ n) :
    deriv (f n) = fun x : ℝ ↦ exp (-x) * x ^ (n - 1) * (n - x) :=
  funext fun x ↦ (hasDerivAt_f hn x).deriv

/-- n ≥ 2 のとき，fₙ''(x) = e^(-x)x^(n-2)(x² - 2nx + n(n - 1))。 -/
theorem deriv2_f {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    deriv^[2] (f n) x = exp (-x) * x ^ (n - 2) * (x ^ 2 - 2 * n * x + n * (n - 1)) := by
  rw [Function.iterate_succ_apply, Function.iterate_one, deriv_f (by omega),
    (hasDerivAt_deriv_f hn x).deriv]

/-- n ≥ 1 のとき，0 < x < n で fₙ'(x) > 0 だから，fₙ は 0 ≤ x ≤ n で増加する。 -/
theorem strictMonoOn_Icc {n : ℕ} (hn : 1 ≤ n) : StrictMonoOn (f n) (Set.Icc 0 n) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_f n).continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f hn]
  have h₁ : 0 < x ^ (n - 1) := pow_pos hx.1 _
  have h₂ : 0 < (n : ℝ) - x := sub_pos.2 hx.2
  positivity

/-- n ≥ 1 のとき，x > n で fₙ'(x) < 0 だから，fₙ は x ≥ n で減少する。 -/
theorem strictAntiOn_Ici {n : ℕ} (hn : 1 ≤ n) : StrictAntiOn (f n) (Set.Ici n) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_f n).continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f hn]
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg n) hx
  have h₁ : 0 < x ^ (n - 1) := pow_pos hx0 _
  exact mul_neg_of_pos_of_neg (mul_pos (exp_pos _) h₁) (sub_neg.2 hx)

/-- fₙ(n) = nⁿ/eⁿ。 -/
theorem f_self (n : ℕ) : f n n = (n : ℝ) ^ n / exp n := by
  rw [f, exp_neg]
  ring

/-- n ≥ 1 のとき，増減表より，x > 0 の範囲での fₙ(x) の最大値は fₙ(n) = nⁿ/eⁿ。 -/
theorem isGreatest_f {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (f n '' Set.Ioi 0) ((n : ℝ) ^ n / exp n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← f_self]
  refine ⟨⟨n, hn0, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_Ioi] at hx
  rcases le_total x n with h | h
  · exact (strictMonoOn_Icc hn).monotoneOn ⟨hx.le, h⟩ ⟨hn0.le, le_rfl⟩ h
  · exact (strictAntiOn_Ici hn).antitoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h

/-- x² - 2nx + n(n - 1) = (x - (n - √n))(x - (n + √n))。 -/
theorem quad_eq (n : ℕ) (x : ℝ) :
    x ^ 2 - 2 * n * x + n * (n - 1) = (x - (n - √n)) * (x - (n + √n)) := by
  have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  linear_combination this

/-- n ≥ 2 のとき 0 < √n < n。 -/
theorem sqrt_pos_and_lt {n : ℕ} (hn : 2 ≤ n) : 0 < √(n : ℝ) ∧ √(n : ℝ) < n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.sqrt_pos.2 (by linarith), (Real.sqrt_lt' (by linarith)).2 ?_⟩
  nlinarith

/-- n ≥ 2 のとき，0 < x < n - √n で fₙ''(x) > 0 だから，fₙ はそこで下に凸。 -/
theorem strictConvexOn_Ioo {n : ℕ} (hn : 2 ≤ n) :
    StrictConvexOn ℝ (Set.Ioo 0 ((n : ℝ) - √n)) (f n) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) (continuous_f n).continuousOn
  intro x hx
  rw [Set.mem_Ioo] at hx
  obtain ⟨hs, -⟩ := sqrt_pos_and_lt hn
  rw [deriv2_f hn, quad_eq]
  have h₁ : 0 < x ^ (n - 2) := pow_pos hx.1 _
  have h₂ : 0 < (x - (n - √n)) * (x - (n + √n)) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  positivity

/-- n ≥ 2 のとき，n - √n < x < n + √n で fₙ''(x) < 0 だから，fₙ はそこで上に凸。 -/
theorem strictConcaveOn_Ioo {n : ℕ} (hn : 2 ≤ n) :
    StrictConcaveOn ℝ (Set.Ioo ((n : ℝ) - √n) (n + √n)) (f n) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) (continuous_f n).continuousOn
  intro x hx
  rw [Set.mem_Ioo] at hx
  obtain ⟨-, hs⟩ := sqrt_pos_and_lt hn
  rw [deriv2_f hn, quad_eq]
  have h₁ : 0 < x ^ (n - 2) := pow_pos (by linarith) _
  have h₂ : (x - (n - √n)) * (x - (n + √n)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos (exp_pos _) h₁) h₂

/-- n ≥ 2 のとき，x > n + √n で fₙ''(x) > 0 だから，fₙ はそこで下に凸。 -/
theorem strictConvexOn_Ioi {n : ℕ} (hn : 2 ≤ n) :
    StrictConvexOn ℝ (Set.Ioi ((n : ℝ) + √n)) (f n) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _) (continuous_f n).continuousOn
  intro x hx
  rw [Set.mem_Ioi] at hx
  obtain ⟨hs, -⟩ := sqrt_pos_and_lt hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [deriv2_f hn, quad_eq]
  have h₁ : 0 < x ^ (n - 2) := pow_pos (by linarith) _
  have h₂ : 0 < (x - (n - √n)) * (x - (n + √n)) := mul_pos (by linarith) (by linarith)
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

/-- n ≥ 2 のとき，曲線 y = fₙ(x) の x > 0 の部分の変曲点の x 座標は n ± √n：x 座標がそれ以外の
正の数である点では，その点のまわりで凹凸が一定（0 < x < n - √n，n - √n < x < n + √n，x > n + √n の
いずれかの中）で，x = n ± √n の左右では凹凸が入れ替わる。 -/
theorem fst_image_inflectionPoints {n : ℕ} (hn : 2 ≤ n) :
    Prod.fst '' {Q | 0 < Q.1 ∧ IsInflectionPoint (f n) Q} = {(n : ℝ) - √n, (n : ℝ) + √n} := by
  obtain ⟨hs, hsn⟩ := sqrt_pos_and_lt hn
  ext c
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q, ⟨hpos, hQ⟩, rfl⟩
    by_contra hne
    push Not at hne
    obtain ⟨h₁, h₂⟩ := hne
    rcases lt_or_gt_of_ne h₁ with h₁ | h₁
    · -- 0 < a < n - √n
      refine false_of_isInflectionPoint_of_strictConvexOn hQ
        (δ := min Q.1 ((n : ℝ) - √n - Q.1)) (lt_min hpos (by linarith))
        ((strictConvexOn_Ioo hn).subset ?_ (convex_Ioo _ _))
      intro x hx
      simp only [Set.mem_Ioo] at hx ⊢
      constructor
      · linarith [hx.1, min_le_left Q.1 ((n : ℝ) - √n - Q.1)]
      · linarith [hx.2, min_le_right Q.1 ((n : ℝ) - √n - Q.1)]
    rcases lt_or_gt_of_ne h₂ with h₂ | h₂
    · -- n - √n < a < n + √n
      refine false_of_isInflectionPoint_of_strictConcaveOn hQ
        (δ := min (Q.1 - ((n : ℝ) - √n)) ((n : ℝ) + √n - Q.1))
        (lt_min (by linarith) (by linarith))
        ((strictConcaveOn_Ioo hn).subset ?_ (convex_Ioo _ _))
      intro x hx
      simp only [Set.mem_Ioo] at hx ⊢
      constructor
      · linarith [hx.1, min_le_left (Q.1 - ((n : ℝ) - √n)) ((n : ℝ) + √n - Q.1)]
      · linarith [hx.2, min_le_right (Q.1 - ((n : ℝ) - √n)) ((n : ℝ) + √n - Q.1)]
    · -- a > n + √n
      refine false_of_isInflectionPoint_of_strictConvexOn hQ (δ := Q.1 - ((n : ℝ) + √n))
        (by linarith) ((strictConvexOn_Ioi hn).subset ?_ (convex_Ioo _ _))
      intro x hx
      simp only [Set.mem_Ioo] at hx
      simp only [Set.mem_Ioi]
      linarith [hx.1]
  · rintro (rfl | rfl)
    · -- x = n - √n：左で下に凸，右で上に凸
      refine ⟨((n : ℝ) - √n, f n ((n : ℝ) - √n)), ⟨by simpa using hsn, rfl,
        min ((n : ℝ) - √n) √n, lt_min (by linarith) hs, Or.inl ⟨?_, ?_⟩⟩, rfl⟩
      · exact (strictConvexOn_Ioo hn).subset
          (Set.Ioo_subset_Ioo (by simp only; linarith [min_le_left ((n : ℝ) - √n) √n]) le_rfl)
          (convex_Ioo _ _)
      · exact (strictConcaveOn_Ioo hn).subset
          (Set.Ioo_subset_Ioo le_rfl (by simp only; linarith [min_le_right ((n : ℝ) - √n) √n]))
          (convex_Ioo _ _)
    · -- x = n + √n：左で上に凸，右で下に凸
      refine ⟨((n : ℝ) + √n, f n ((n : ℝ) + √n)), ⟨by simp only; linarith, rfl, √n, hs,
        Or.inr ⟨?_, ?_⟩⟩, rfl⟩
      · exact (strictConcaveOn_Ioo hn).subset
          (Set.Ioo_subset_Ioo (by simp only; linarith) le_rfl) (convex_Ioo _ _)
      · exact (strictConvexOn_Ioi hn).subset Set.Ioo_subset_Ioi_self (convex_Ioo _ _)

/-- (1) n ≥ 2 のとき，x > 0 の範囲での fₙ(x) の最大値は nⁿ/eⁿ で，そのグラフ（x > 0 の部分）の
変曲点の x 座標は n - √n，n + √n。 -/
theorem part1 {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (f n '' Set.Ioi 0) ((n : ℝ) ^ n / exp n) ∧
      Prod.fst '' {Q | 0 < Q.1 ∧ IsInflectionPoint (f n) Q} = {(n : ℝ) - √n, (n : ℝ) + √n} := by
  exact ⟨isGreatest_f (by omega), fst_image_inflectionPoints hn⟩

/-- ∫₀^r e^(-x) dx = 1 - e^(-r)（a の定義で n = 0 としたもの）。 -/
theorem a_zero (r : ℝ) : a 0 r = 1 - exp (-r) := by
  simp only [a, f, pow_zero, mul_one]
  rw [intervalIntegral.integral_comp_neg (fun x ↦ exp x), integral_exp, neg_zero, exp_zero]

/-- 部分積分により a_{n+1} = (n + 1)aₙ - e^(-r)r^(n+1)（n ≥ 0，aₙ の定義を n = 0 にも広げる）。 -/
theorem a_succ (n : ℕ) (r : ℝ) :
    a (n + 1) r = ((n : ℝ) + 1) * a n r - exp (-r) * r ^ (n + 1) := by
  have hu (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
    simpa using hasDerivAt_pow (n + 1) x
  have hv (x : ℝ) : HasDerivAt (fun x : ℝ ↦ -exp (-x)) (exp (-x)) x := by
    convert (hasDerivAt_neg x).exp.neg using 1
    ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := r)
    (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h₁ : a (n + 1) r = ∫ x in 0..r, x ^ (n + 1) * exp (-x) := by
    simp only [a, f, mul_comm]
  have h₂ : (∫ x in 0..r, ((n : ℝ) + 1) * x ^ n * -exp (-x)) = -(((n : ℝ) + 1) * a n r) := by
    rw [a, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [f]
    ring
  rw [h₁, h, h₂]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul]
  ring

/-- a₁ = 1 - (r + 1)e^(-r)。 -/
theorem a_one (r : ℝ) : a 1 r = 1 - (r + 1) * exp (-r) := by
  have h := a_succ 0 r
  rw [a_zero] at h
  rw [h]
  push_cast
  ring

/-- (2) 数列 {aₙ} の漸化式は a₁ = 1 - (r + 1)e^(-r)，a_{n+1} = (n + 1)aₙ - e^(-r)r^(n+1)
(n = 1, 2, 3, …)。 -/
theorem part2 {r : ℝ} (_hr : 0 < r) :
    a 1 r = 1 - (r + 1) * exp (-r) ∧
      ∀ n : ℕ, 1 ≤ n → a (n + 1) r = ((n : ℝ) + 1) * a n r - exp (-r) * r ^ (n + 1) := by
  exact ⟨a_one r, fun n _ ↦ a_succ n r⟩

/-- x → ∞ のとき fₙ(x) → 0（問題文が証明なしに用いてよいとする事実）。 -/
theorem tendsto_f (n : ℕ) : Tendsto (f n) atTop (𝓝 0) := by
  have h : f n = fun x ↦ x ^ n * exp (-x) := by
    funext x
    rw [f, mul_comm]
  rw [h]
  exact Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n

/-- r → ∞ のとき a₁(r) = 1 - re^(-r) - e^(-r) → 1。 -/
theorem tendsto_a_one : Tendsto (fun r ↦ a 1 r) atTop (𝓝 1) := by
  have h : (fun r ↦ a 1 r) = fun r ↦ 1 - f 1 r - f 0 r := by
    funext r
    rw [a_one, f, f]
    ring
  rw [h]
  simpa using (tendsto_const_nhds.sub (tendsto_f 1)).sub (tendsto_f 0)

/-- r → ∞ のとき aₙ(r) → L ならば，漸化式より a_{n+1}(r) → (n + 1)L。 -/
theorem tendsto_a_succ {n : ℕ} {L : ℝ} (h : Tendsto (fun r ↦ a n r) atTop (𝓝 L)) :
    Tendsto (fun r ↦ a (n + 1) r) atTop (𝓝 (((n : ℝ) + 1) * L)) := by
  have h' : (fun r ↦ a (n + 1) r) = fun r ↦ ((n : ℝ) + 1) * a n r - f (n + 1) r := by
    funext r
    rw [a_succ, f]
  rw [h']
  simpa using (h.const_mul ((n : ℝ) + 1)).sub (tendsto_f (n + 1))

/-- (3) r → ∞ のとき aₙ(r) → n!。 -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r ↦ a n r) atTop (𝓝 (n.factorial : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using tendsto_a_one
  | succ n _ ih =>
    have h := tendsto_a_succ ih
    rwa [show ((n : ℝ) + 1) * (n.factorial : ℝ) = ((n + 1).factorial : ℝ) by
      rw [Nat.factorial_succ]; push_cast; ring] at h

namespace Alt.ExpInequality

/-- n ≥ 1，x > 0 のとき，不等式 1 + t ≤ e^t で t = x/n - 1 とすると x/n ≤ e^(x/n - 1) だから，
両辺を n 乗して fₙ(x) = e^(-x)xⁿ ≤ nⁿ/eⁿ。 -/
theorem f_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) : f n x ≤ (n : ℝ) ^ n / exp n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : x / n ≤ exp (x / n - 1) := by
    have := Real.add_one_le_exp (x / n - 1)
    linarith
  have h₂ : (x / n) ^ n ≤ exp (x - n) := by
    have h := pow_le_pow_left₀ (div_pos hx hn0).le h₁ n
    rwa [← Real.exp_natCast_mul, mul_sub, mul_div_cancel₀ _ hn0.ne', mul_one] at h
  calc f n x = exp (-x) * ((x / n) ^ n * n ^ n) := by
        rw [f, div_pow, div_mul_cancel₀ _ (pow_pos hn0 n).ne']
    _ ≤ exp (-x) * (exp (x - n) * n ^ n) := by gcongr
    _ = (n : ℝ) ^ n / exp n := by
        rw [← mul_assoc, ← exp_add, show -x + (x - n) = -(n : ℝ) by ring, exp_neg]
        ring

/-- (1) 別解（不等式 1 + t ≤ e^t）：n ≥ 2 のとき，x > 0 の範囲での fₙ(x) の最大値は nⁿ/eⁿ で，
そのグラフ（x > 0 の部分）の変曲点の x 座標は n - √n，n + √n。 -/
theorem part1 {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (f n '' Set.Ioi 0) ((n : ℝ) ^ n / exp n) ∧
      Prod.fst '' {Q | 0 < Q.1 ∧ IsInflectionPoint (f n) Q} = {(n : ℝ) - √n, (n : ℝ) + √n} := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨⟨⟨n, hn0, f_self n⟩, ?_⟩, fst_image_inflectionPoints hn⟩
  rintro _ ⟨x, hx, rfl⟩
  exact f_le (by omega) hx

end Alt.ExpInequality

namespace Alt.Telescoping

/-- 漸化式の両辺を (n + 1)! で割ると a_{n+1}/(n + 1)! = aₙ/n! - f_{n+1}(r)/(n + 1)!。 -/
theorem a_succ_div_factorial (n : ℕ) (r : ℝ) :
    a (n + 1) r / (n + 1).factorial = a n r / n.factorial - f (n + 1) r / (n + 1).factorial := by
  have h₁ : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h₂ : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [a_succ, f, Nat.factorial_succ]
  push_cast
  field_simp

/-- 上の式を n について足し合わせて aₙ(r)/n! = 1 - e^(-r) - f₁(r)/1! - f₂(r)/2! - ⋯ - fₙ(r)/n!。 -/
theorem a_div_factorial (n : ℕ) (r : ℝ) :
    a n r / n.factorial = 1 - exp (-r) - ∑ k ∈ Finset.Icc 1 n, f k r / k.factorial := by
  induction n with
  | zero => simp [a_zero]
  | succ n ih =>
    rw [a_succ_div_factorial, ih, Finset.sum_Icc_succ_top (by omega)]
    ring

/-- aₙ(r) = n!(1 - e^(-r) - f₁(r)/1! - f₂(r)/2! - ⋯ - fₙ(r)/n!)。 -/
theorem a_eq (n : ℕ) (r : ℝ) :
    a n r = n.factorial * (1 - exp (-r) - ∑ k ∈ Finset.Icc 1 n, f k r / k.factorial) := by
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← a_div_factorial, mul_div_cancel₀ _ h]

/-- (3) 別解（漸化式を (n + 1)! で割って和をとる）：r → ∞ のとき aₙ(r) → n!。 -/
theorem part3 {n : ℕ} (_hn : 1 ≤ n) :
    Tendsto (fun r ↦ a n r) atTop (𝓝 (n.factorial : ℝ)) := by
  have h₁ : Tendsto (fun r : ℝ ↦ f 0 r) atTop (𝓝 0) := tendsto_f 0
  have h₂ : Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, f k r / k.factorial) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 n, 0 / (k.factorial : ℝ))) :=
    tendsto_finsetSum _ fun k _ ↦ (tendsto_f k).div_const _
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁).sub h₂ |>.const_mul (n.factorial : ℝ)
  simp only [zero_div, Finset.sum_const_zero, sub_zero, mul_one] at h
  refine h.congr fun r ↦ ?_
  rw [a_eq, f, pow_zero, mul_one]

end Alt.Telescoping

namespace Alt.Gamma

/-- ガンマ関数の積分表示 Γ(n + 1) = ∫₀^∞ e^(-x)xⁿ dx が収束すること：fₙ は x > 0 で可積分。 -/
theorem integrableOn_f (n : ℕ) : MeasureTheory.IntegrableOn (f n) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [f, add_sub_cancel_right, rpow_natCast]

/-- ∫₀^∞ fₙ(x) dx = Γ(n + 1) = n!。 -/
theorem integral_Ioi_f (n : ℕ) : ∫ x in Set.Ioi 0, f n x = n.factorial := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [f, add_sub_cancel_right, rpow_natCast]

/-- (3) 別解（ガンマ関数）：r → ∞ のとき aₙ(r) → n!。 -/
theorem part3 {n : ℕ} (_hn : 1 ≤ n) :
    Tendsto (fun r ↦ a n r) atTop (𝓝 (n.factorial : ℝ)) := by
  rw [← integral_Ioi_f]
  exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_f n) tendsto_id

end Alt.Gamma

end NyushiMath.Chiba.Y2026.General.Problem05
