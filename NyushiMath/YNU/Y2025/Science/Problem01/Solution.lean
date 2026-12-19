module

public import Mathlib
import NyushiMath.Lib.Convexity
import NyushiMath.Lib.LocalExtremum

/-!
# 横浜国立大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem01

open Filter Topology Real

/-- 関数 f(x) = cos x/(2 + sin x)（0 < x < 2π で考える。分母は 2 + sin x ≥ 1 > 0）。 -/
noncomputable def f (x : ℝ) : ℝ := cos x / (2 + sin x)

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 分母は正：2 + sin x ≥ 1 > 0。 -/
theorem denom_pos (x : ℝ) : 0 < 2 + sin x := by
  linarith [neg_one_le_sin x]

/-- 商の微分により f'(x) = (-2 sin x - 1)/(2 + sin x)²。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f ((-2 * sin x - 1) / (2 + sin x) ^ 2) x := by
  have h := (hasDerivAt_cos x).div ((hasDerivAt_sin x).const_add 2) (denom_pos x).ne'
  refine h.congr_deriv ?_
  congr 1
  linear_combination -(sin_sq_add_cos_sq x)

/-- f' の式：f'(x) = (-2 sin x - 1)/(2 + sin x)²。 -/
theorem deriv_f : deriv f = fun x ↦ (-2 * sin x - 1) / (2 + sin x) ^ 2 :=
  funext fun x ↦ (hasDerivAt_f x).deriv

/-- f' を微分して f''(x) = -2 cos x (1 - sin x)/(2 + sin x)³。 -/
theorem hasDerivAt_deriv_f (x : ℝ) :
    HasDerivAt (deriv f) (-(2 * cos x * (1 - sin x)) / (2 + sin x) ^ 3) x := by
  have hd := denom_pos x
  have h1 : HasDerivAt (fun y ↦ -2 * sin y - 1) (-2 * cos x) x := by
    simpa using ((hasDerivAt_sin x).const_mul (-2)).sub_const 1
  have h2 : HasDerivAt (fun y ↦ (2 + sin y) ^ 2) (2 * (2 + sin x) * cos x) x := by
    simpa using ((hasDerivAt_sin x).const_add 2).fun_pow 2
  rw [deriv_f]
  refine (h1.div h2 (pow_pos hd 2).ne').congr_deriv ?_
  field_simp
  ring

/-- f'' の式：f''(x) = -2 cos x (1 - sin x)/(2 + sin x)³。 -/
theorem deriv2_f (x : ℝ) :
    deriv^[2] f x = -(2 * cos x * (1 - sin x)) / (2 + sin x) ^ 3 := by
  rw [Function.iterate_succ_apply, Function.iterate_one]
  exact (hasDerivAt_deriv_f x).deriv

/-- f はすべての実数で微分可能。 -/
theorem differentiable_f : Differentiable ℝ f :=
  fun x ↦ (hasDerivAt_f x).differentiableAt

/-- f は連続。 -/
theorem continuous_f : Continuous f :=
  differentiable_f.continuous

/-- sin x + 1/2 = sin x - sin(-π/6) を和積の公式で積にする：
sin x + 1/2 = 2 sin((x + π/6)/2) cos((x - π/6)/2)。 -/
theorem sin_add_half (x : ℝ) :
    sin x + 1 / 2 = 2 * sin ((x + π / 6) / 2) * cos ((x - π / 6) / 2) := by
  have h := sin_sub_sin x (-(π / 6))
  rw [sin_neg, sin_pi_div_six] at h
  rw [show x + π / 6 = x - -(π / 6) by ring, show x - π / 6 = x + -(π / 6) by ring, ← h]
  ring

/-- 0 < x < 7π/6 で sin x > -1/2。 -/
theorem neg_half_lt_sin_of_lt {x : ℝ} (hx : x ∈ Set.Ioo 0 (7 * π / 6)) : -(1 / 2) < sin x := by
  obtain ⟨h₁, h₂⟩ := hx
  have hs : 0 < sin ((x + π / 6) / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hc : 0 < cos ((x - π / 6) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have := sin_add_half x
  nlinarith [mul_pos hs hc]

/-- 7π/6 < x < 11π/6 で sin x < -1/2。 -/
theorem sin_lt_neg_half {x : ℝ} (hx : x ∈ Set.Ioo (7 * π / 6) (11 * π / 6)) :
    sin x < -(1 / 2) := by
  obtain ⟨h₁, h₂⟩ := hx
  have hs : 0 < sin ((x + π / 6) / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hc : cos ((x - π / 6) / 2) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  have := sin_add_half x
  nlinarith [mul_neg_of_pos_of_neg hs hc]

/-- 11π/6 < x < 2π で sin x > -1/2。 -/
theorem neg_half_lt_sin_of_gt {x : ℝ} (hx : x ∈ Set.Ioo (11 * π / 6) (2 * π)) :
    -(1 / 2) < sin x := by
  obtain ⟨h₁, h₂⟩ := hx
  have hs : sin ((x + π / 6) / 2) < 0 := by
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  have hc : cos ((x - π / 6) / 2) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])
  have := sin_add_half x
  nlinarith [mul_pos_of_neg_of_neg hs hc]

/-- f' の符号：sin x > -1/2 なら f'(x) < 0。 -/
theorem deriv_f_neg {x : ℝ} (hx : -(1 / 2) < sin x) : deriv f x < 0 := by
  rw [deriv_f]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (denom_pos x) 2)

/-- f' の符号：sin x < -1/2 なら f'(x) > 0。 -/
theorem deriv_f_pos {x : ℝ} (hx : sin x < -(1 / 2)) : 0 < deriv f x := by
  rw [deriv_f]
  exact div_pos (by linarith) (pow_pos (denom_pos x) 2)

/-- f は 0 ≤ x ≤ 7π/6 で減少。 -/
theorem strictAntiOn_f_Icc_left : StrictAntiOn f (Set.Icc 0 (7 * π / 6)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    exact deriv_f_neg (neg_half_lt_sin_of_lt hx)

/-- f は 7π/6 ≤ x ≤ 11π/6 で増加。 -/
theorem strictMonoOn_f_Icc : StrictMonoOn f (Set.Icc (7 * π / 6) (11 * π / 6)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_f.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    exact deriv_f_pos (sin_lt_neg_half hx)

/-- f は 11π/6 ≤ x ≤ 2π で減少。 -/
theorem strictAntiOn_f_Icc_right : StrictAntiOn f (Set.Icc (11 * π / 6) (2 * π)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    exact deriv_f_neg (neg_half_lt_sin_of_gt hx)

/-- cos x ≠ 0 なら sin x < 1（sin² x + cos² x = 1 より）。 -/
theorem one_sub_sin_pos {x : ℝ} (hx : cos x ≠ 0) : 0 < 1 - sin x := by
  have h := sin_sq_add_cos_sq x
  have hc : 0 < cos x ^ 2 := by positivity
  nlinarith [sin_le_one x, neg_one_le_sin x]

/-- f'' の符号：cos x > 0 なら f''(x) < 0。 -/
theorem deriv2_f_neg {x : ℝ} (hx : 0 < cos x) : deriv^[2] f x < 0 := by
  rw [deriv2_f]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by linarith) (one_sub_sin_pos hx.ne')))
    (pow_pos (denom_pos x) 3)

/-- f'' の符号：cos x < 0 なら f''(x) > 0。 -/
theorem deriv2_f_pos {x : ℝ} (hx : cos x < 0) : 0 < deriv^[2] f x := by
  rw [deriv2_f]
  have := mul_neg_of_neg_of_pos (by linarith : 2 * cos x < 0) (one_sub_sin_pos hx.ne)
  exact div_pos (by linarith) (pow_pos (denom_pos x) 3)

/-- 0 < x < π/2 で上に凸。 -/
theorem strictConcaveOn_left : StrictConcaveOn ℝ (Set.Ioo 0 (π / 2)) f :=
  strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) continuous_f.continuousOn fun x hx ↦
    deriv2_f_neg (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩)

/-- π/2 < x < 3π/2 で下に凸。 -/
theorem strictConvexOn_mid : StrictConvexOn ℝ (Set.Ioo (π / 2) (3 * π / 2)) f :=
  strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) continuous_f.continuousOn fun x hx ↦
    deriv2_f_pos (cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2]))

/-- 3π/2 < x < 2π で上に凸。 -/
theorem strictConcaveOn_right : StrictConcaveOn ℝ (Set.Ioo (3 * π / 2) (2 * π)) f :=
  strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) continuous_f.continuousOn fun x hx ↦
    deriv2_f_neg (by
      rw [← cos_sub_two_pi]
      exact cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩)

/-- f(7π/6) = (-√3/2)/(3/2) = -√3/3。 -/
theorem f_seven_pi_div_six : f (7 * π / 6) = -(√3 / 3) := by
  have hc : cos (7 * π / 6) = -(√3 / 2) := by
    rw [show 7 * π / 6 = π / 6 + π by ring, cos_add_pi, cos_pi_div_six]
  have hs : sin (7 * π / 6) = -(1 / 2) := by
    rw [show 7 * π / 6 = π / 6 + π by ring, sin_add_pi, sin_pi_div_six]
  rw [f, hc, hs]
  ring

/-- f(11π/6) = (√3/2)/(3/2) = √3/3。 -/
theorem f_eleven_pi_div_six : f (11 * π / 6) = √3 / 3 := by
  have hc : cos (11 * π / 6) = √3 / 2 := by
    rw [show 11 * π / 6 = -(π / 6) + 2 * π by ring, cos_add_two_pi, cos_neg, cos_pi_div_six]
  have hs : sin (11 * π / 6) = -(1 / 2) := by
    rw [show 11 * π / 6 = -(π / 6) + 2 * π by ring, sin_add_two_pi, sin_neg, sin_pi_div_six]
  rw [f, hc, hs]
  ring

/-- x = 7π/6 で極小：左の区間 [0, 7π/6] で減少，右の区間 [7π/6, 11π/6] で増加。 -/
theorem isLocalMin_f : IsLocalMin f (7 * π / 6) := by
  have hs : Set.Ioo 0 (11 * π / 6) ∈ 𝓝 (7 * π / 6) :=
    Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos])
  filter_upwards [hs] with y hy
  rcases le_total y (7 * π / 6) with h | h
  · exact strictAntiOn_f_Icc_left.antitoneOn ⟨hy.1.le, h⟩
      ⟨by linarith [pi_pos], le_rfl⟩ h
  · exact strictMonoOn_f_Icc.monotoneOn ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h, hy.2.le⟩ h

/-- x = 11π/6 で極大：左の区間 [7π/6, 11π/6] で増加，右の区間 [11π/6, 2π] で減少。 -/
theorem isLocalMax_f : IsLocalMax f (11 * π / 6) := by
  have hs : Set.Ioo (7 * π / 6) (2 * π) ∈ 𝓝 (11 * π / 6) :=
    Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos])
  filter_upwards [hs] with y hy
  rcases le_total y (11 * π / 6) with h | h
  · exact strictMonoOn_f_Icc.monotoneOn ⟨hy.1.le, h⟩ ⟨by linarith [pi_pos], le_rfl⟩ h
  · exact strictAntiOn_f_Icc_right.antitoneOn ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h, hy.2.le⟩ h

/-- x = 7π/6 は極大でない：右側の区間 [7π/6, 11π/6] で増加する。 -/
theorem not_isLocalMax_seven_pi_div_six : ¬IsLocalMax f (7 * π / 6) := by
  refine NyushiMath.not_isLocalMax_of_right ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith [pi_pos] : 7 * π / 6 < 11 * π / 6)] with y hy
  exact strictMonoOn_f_Icc ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hy.1.le, hy.2.le⟩ hy.1

/-- x = 11π/6 は極小でない：右側の区間 [11π/6, 2π] で減少する。 -/
theorem not_isLocalMin_eleven_pi_div_six : ¬IsLocalMin f (11 * π / 6) := by
  refine NyushiMath.not_isLocalMin_of_right ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith [pi_pos] : 11 * π / 6 < 2 * π)] with y hy
  exact strictAntiOn_f_Icc_right ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hy.1.le, hy.2.le⟩ hy.1

/-- 極小となるのは x = 7π/6 だけ（増減表より）。 -/
theorem localMin_set : {x ∈ Set.Ioo 0 (2 * π) | IsLocalMin f x} = {7 * π / 6} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hm⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨h₀, h⟩ strictAntiOn_f_Icc_left hm
    rcases lt_trichotomy x (11 * π / 6) with h' | rfl | h'
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn ⟨h, h'⟩ strictMonoOn_f_Icc hm
    · exact not_isLocalMin_eleven_pi_div_six hm
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨h', h₁⟩ strictAntiOn_f_Icc_right hm
  · rintro rfl
    exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, isLocalMin_f⟩

/-- 極大となるのは x = 11π/6 だけ（増減表より）。 -/
theorem localMax_set : {x ∈ Set.Ioo 0 (2 * π) | IsLocalMax f x} = {11 * π / 6} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hm⟩
    by_contra hne
    rcases lt_trichotomy x (7 * π / 6) with h | rfl | h
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h₀, h⟩ strictAntiOn_f_Icc_left hm
    · exact not_isLocalMax_seven_pi_div_six hm
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn ⟨h, h'⟩ strictMonoOn_f_Icc hm
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h', h₁⟩ strictAntiOn_f_Icc_right hm
  · rintro rfl
    exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, isLocalMax_f⟩

/-- 変曲点の x 座標 a を含む開区間 (u, v) で，曲線が狭義に下に凸になることはない。 -/
theorem false_of_isInflectionPoint_of_strictConvexOn {g : ℝ → ℝ} {Q : ℝ × ℝ}
    (hQ : IsInflectionPoint g Q) {u v : ℝ} (hu : u < Q.1) (hv : Q.1 < v)
    (h : StrictConvexOn ℝ (Set.Ioo u v) g) : False := by
  have hδ : 0 < min (Q.1 - u) (v - Q.1) := lt_min (by linarith) (by linarith)
  have h' : StrictConvexOn ℝ
      (Set.Ioo (Q.1 - min (Q.1 - u) (v - Q.1)) (Q.1 + min (Q.1 - u) (v - Q.1))) g :=
    h.subset (Set.Ioo_subset_Ioo (by linarith [min_le_left (Q.1 - u) (v - Q.1)])
      (by linarith [min_le_right (Q.1 - u) (v - Q.1)])) (convex_Ioo _ _)
  obtain ⟨-, ε, hε, h'' | h''⟩ := hQ
  · exact NyushiMath.not_strictConcaveOn_right_of_strictConvexOn hδ hε h' h''.2
  · exact NyushiMath.not_strictConcaveOn_left_of_strictConvexOn hδ hε h' h''.1

/-- 変曲点の x 座標 a を含む開区間 (u, v) で，曲線が狭義に上に凸になることはない。 -/
theorem false_of_isInflectionPoint_of_strictConcaveOn {g : ℝ → ℝ} {Q : ℝ × ℝ}
    (hQ : IsInflectionPoint g Q) {u v : ℝ} (hu : u < Q.1) (hv : Q.1 < v)
    (h : StrictConcaveOn ℝ (Set.Ioo u v) g) : False := by
  have hδ : 0 < min (Q.1 - u) (v - Q.1) := lt_min (by linarith) (by linarith)
  have h' : StrictConcaveOn ℝ
      (Set.Ioo (Q.1 - min (Q.1 - u) (v - Q.1)) (Q.1 + min (Q.1 - u) (v - Q.1))) g :=
    h.subset (Set.Ioo_subset_Ioo (by linarith [min_le_left (Q.1 - u) (v - Q.1)])
      (by linarith [min_le_right (Q.1 - u) (v - Q.1)])) (convex_Ioo _ _)
  obtain ⟨-, ε, hε, h'' | h''⟩ := hQ
  · exact NyushiMath.not_strictConvexOn_left_of_strictConcaveOn hδ hε h' h''.1
  · exact NyushiMath.not_strictConvexOn_right_of_strictConcaveOn hδ hε h' h''.2

/-- 変曲点は (π/2, 0)，(3π/2, 0)：x = π/2, 3π/2 の左右で凹凸が入れ替わり，それ以外の点では
そのまわりで凹凸が一定。 -/
theorem inflection_set :
    {Q | Q.1 ∈ Set.Ioo 0 (2 * π) ∧ IsInflectionPoint f Q} = {(π / 2, 0), (3 * π / 2, 0)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hQ⟩
    have hb : b = f a := hQ.1
    suffices ha : a = π / 2 ∨ a = 3 * π / 2 by
      rcases ha with rfl | rfl
      · exact Or.inl ⟨rfl, by simp [hb, f]⟩
      · refine Or.inr ⟨rfl, ?_⟩
        rw [hb, f, show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]
        simp
    by_contra ha
    push Not at ha
    rcases lt_or_gt_of_ne ha.1 with h | h
    · exact false_of_isInflectionPoint_of_strictConcaveOn hQ h₀ h strictConcaveOn_left
    rcases lt_or_gt_of_ne ha.2 with h' | h'
    · exact false_of_isInflectionPoint_of_strictConvexOn hQ h h' strictConvexOn_mid
    · exact false_of_isInflectionPoint_of_strictConcaveOn hQ h' h₁ strictConcaveOn_right
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by simp [f], π / 2, by
        linarith [pi_pos], Or.inr ⟨?_, ?_⟩⟩
      · exact strictConcaveOn_left.subset (Set.Ioo_subset_Ioo (by simp) le_rfl) (convex_Ioo _ _)
      · exact strictConvexOn_mid.subset (Set.Ioo_subset_Ioo le_rfl (by linarith [pi_pos]))
          (convex_Ioo _ _)
    · refine ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_, π / 2, by
        linarith [pi_pos], Or.inl ⟨?_, ?_⟩⟩
      · rw [f, show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two]
        simp
      · exact strictConvexOn_mid.subset (Set.Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl)
          (convex_Ioo _ _)
      · exact strictConcaveOn_right.subset
          (Set.Ioo_subset_Ioo le_rfl (by linarith [pi_pos])) (convex_Ioo _ _)

/-- x → +0 で f(x) → f(0) = 1/2（f は連続）。 -/
theorem tendsto_f_zero : Tendsto f (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h : f 0 = 1 / 2 := by norm_num [f]
  rw [← h]
  exact continuous_f.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- x → 2π - 0 で f(x) → f(2π) = 1/2（f は連続）。 -/
theorem tendsto_f_two_pi : Tendsto f (𝓝[<] (2 * π)) (𝓝 (1 / 2)) := by
  have h : f (2 * π) = 1 / 2 := by norm_num [f]
  rw [← h]
  exact continuous_f.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- (1) 0 < x < 2π で，f は 0 < x < 7π/6 で減少，7π/6 < x < 11π/6 で増加，11π/6 < x < 2π で
減少し，極小となるのは x = 7π/6 だけで極小値は -√3/3，極大となるのは x = 11π/6 だけで極大値は
√3/3。C は 0 < x < π/2 と 3π/2 < x < 2π で上に凸，π/2 < x < 3π/2 で下に凸で，変曲点は
(π/2, 0)，(3π/2, 0) の 2 点。x → +0，x → 2π - 0 で f(x) → 1/2。 -/
theorem part1 :
    StrictAntiOn f (Set.Ioo 0 (7 * π / 6)) ∧
      StrictMonoOn f (Set.Ioo (7 * π / 6) (11 * π / 6)) ∧
      StrictAntiOn f (Set.Ioo (11 * π / 6) (2 * π)) ∧
      {x ∈ Set.Ioo 0 (2 * π) | IsLocalMin f x} = {7 * π / 6} ∧ f (7 * π / 6) = -(√3 / 3) ∧
      {x ∈ Set.Ioo 0 (2 * π) | IsLocalMax f x} = {11 * π / 6} ∧ f (11 * π / 6) = √3 / 3 ∧
      StrictConcaveOn ℝ (Set.Ioo 0 (π / 2)) f ∧
      StrictConvexOn ℝ (Set.Ioo (π / 2) (3 * π / 2)) f ∧
      StrictConcaveOn ℝ (Set.Ioo (3 * π / 2) (2 * π)) f ∧
      {Q | Q.1 ∈ Set.Ioo 0 (2 * π) ∧ IsInflectionPoint f Q} = {(π / 2, 0), (3 * π / 2, 0)} ∧
      Tendsto f (𝓝[>] 0) (𝓝 (1 / 2)) ∧ Tendsto f (𝓝[<] (2 * π)) (𝓝 (1 / 2)) := by
  refine ⟨strictAntiOn_f_Icc_left.mono Set.Ioo_subset_Icc_self,
    strictMonoOn_f_Icc.mono Set.Ioo_subset_Icc_self,
    strictAntiOn_f_Icc_right.mono Set.Ioo_subset_Icc_self, localMin_set, f_seven_pi_div_six,
    localMax_set, f_eleven_pi_div_six, strictConcaveOn_left, strictConvexOn_mid,
    strictConcaveOn_right, inflection_set, tendsto_f_zero, tendsto_f_two_pi⟩

/-- 部分積分により x log x - x は log x の原始関数の 1 つで，1 ≤ t のとき
∫₁ᵗ log((x + 1)/x) dx = ∫₁ᵗ (log(x + 1) - log x) dx = (t + 1) log(t + 1) - t log t - 2 log 2。 -/
theorem integral_eq {t : ℝ} (ht : 1 ≤ t) :
    ∫ x in 1..t, log ((x + 1) / x) = (t + 1) * log (t + 1) - t * log t - 2 * log 2 := by
  have hc₁ : ContinuousOn (fun x : ℝ ↦ log (x + 1)) (Set.uIcc 1 t) := by
    refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
    rw [Set.uIcc_of_le ht] at hx
    linarith [hx.1]
  have hc₂ : ContinuousOn (fun x : ℝ ↦ log x) (Set.uIcc 1 t) := by
    refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
    rw [Set.uIcc_of_le ht] at hx
    linarith [hx.1]
  have h : ∫ x in 1..t, log ((x + 1) / x) = ∫ x in 1..t, (log (x + 1) - log x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le ht] at hx
    exact log_div (by linarith [hx.1]) (by linarith [hx.1])
  rw [h, intervalIntegral.integral_sub hc₁.intervalIntegrable hc₂.intervalIntegrable,
    intervalIntegral.integral_comp_add_right (fun x ↦ log x), integral_log, integral_log]
  norm_num
  ring

/-- 1 ≤ t のとき，極限をとる式は (t + 1) log(1 + 1/t) - 2 log 2 = t log(1 + 1/t) + log(1 + 1/t) - 2 log 2。 -/
theorem integral_sub_log_eq {t : ℝ} (ht : 1 ≤ t) :
    (∫ x in 1..t, log ((x + 1) / x)) - log t =
      t * log (1 + 1 / t) + log (1 + 1 / t) - 2 * log 2 := by
  have ht0 : 0 < t := by linarith
  have h : log (1 + 1 / t) = log (t + 1) - log t := by
    rw [show 1 + 1 / t = (t + 1) / t by field_simp, log_div (by linarith) ht0.ne']
  rw [integral_eq ht, h]
  ring

/-- (2) t → ∞ のとき ∫₁ᵗ log((x + 1)/x) dx - log t → 1 - 2 log 2。 -/
theorem part2 :
    Tendsto (fun t : ℝ ↦ (∫ x in 1..t, log ((x + 1) / x)) - log t) atTop
      (𝓝 (1 - 2 * log 2)) := by
  have h₁ : Tendsto (fun t : ℝ ↦ log (1 + 1 / t)) atTop (𝓝 (log (1 + 0))) := by
    refine ((continuousAt_log (by norm_num)).tendsto).comp ?_
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have h := ((tendsto_mul_log_one_add_div_atTop 1).add h₁).sub_const (2 * log 2)
  rw [add_zero, log_one, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact (integral_sub_log_eq ht).symm

end NyushiMath.YNU.Y2025.Science.Problem01
