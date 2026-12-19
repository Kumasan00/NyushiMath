module

public import Mathlib
import NyushiMath.Lib.LocalExtremum

/-!
# 神戸大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem05

open Real Set

/-- 関数 f(x) = a sin x + sin 2x（定義域 0 < x < 2π は主定理で `Ioo 0 (2 * π)` に制限する）。 -/
noncomputable def f (a x : ℝ) : ℝ := a * sin x + sin (2 * x)

/-- (2) の対象：0 < x < 2π のうち，f(x) が極大となる x 全体。 -/
def localMaxPoints (a : ℝ) : Set ℝ := {x ∈ Ioo 0 (2 * π) | IsLocalMax (f a) x}

/-- f'(x) = a cos x + 2 cos 2x = 4cos²x + a cos x - 2。 -/
theorem hasDerivAt_f (a x : ℝ) : HasDerivAt (f a) (4 * cos x ^ 2 + a * cos x - 2) x := by
  have h := ((hasDerivAt_sin x).const_mul a).add
    ((hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2))
  convert h using 1
  · rfl
  · rw [cos_two_mul]
    ring

/-- f は連続。 -/
theorem continuous_f (a : ℝ) : Continuous (f a) := by
  unfold f
  fun_prop

/-- g(t) = 4t² + at - 2 は 4(t - (-a + √(a² + 32))/8)(t - (-a - √(a² + 32))/8) と因数分解される。 -/
theorem quad_eq (a t : ℝ) :
    4 * t ^ 2 + a * t - 2 =
      4 * (t - (-a + √(a ^ 2 + 32)) / 8) * (t - (-a - √(a ^ 2 + 32)) / 8) := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + 32 by positivity)
  linear_combination (1 / 16 : ℝ) * hs

/-- g(t) = 0 の解は t = (-a ± √(a² + 32))/8。 -/
theorem quad_eq_zero_iff (a t : ℝ) :
    4 * t ^ 2 + a * t - 2 = 0 ↔
      t = (-a + √(a ^ 2 + 32)) / 8 ∨ t = (-a - √(a ^ 2 + 32)) / 8 := by
  rw [quad_eq]
  simp [sub_eq_zero]

/-- a ≧ 0 のとき，0 < (-a + √(a² + 32))/8 < 1。 -/
theorem root_pos_mem {a : ℝ} (ha : 0 ≤ a) :
    0 < (-a + √(a ^ 2 + 32)) / 8 ∧ (-a + √(a ^ 2 + 32)) / 8 < 1 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + 32 by positivity)
  have hs0 := sqrt_nonneg (a ^ 2 + 32)
  constructor <;> nlinarith

/-- a ≧ 0 のとき，(-a - √(a² + 32))/8 < 0。 -/
theorem root_neg_neg {a : ℝ} (ha : 0 ≤ a) : (-a - √(a ^ 2 + 32)) / 8 < 0 := by
  have := sqrt_pos.2 (show (0 : ℝ) < a ^ 2 + 32 by positivity)
  linarith

/-- a ≧ 0 のとき，-1 ≦ (-a - √(a² + 32))/8 となるのは a ≦ 2 のとき。 -/
theorem neg_one_le_root_neg_iff {a : ℝ} (ha : 0 ≤ a) :
    -1 ≤ (-a - √(a ^ 2 + 32)) / 8 ↔ a ≤ 2 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + 32 by positivity)
  have hs0 := sqrt_nonneg (a ^ 2 + 32)
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- a ≧ 0 のとき，-1 < (-a - √(a² + 32))/8 となるのは a < 2 のとき。 -/
theorem neg_one_lt_root_neg_iff {a : ℝ} (ha : 0 ≤ a) :
    -1 < (-a - √(a ^ 2 + 32)) / 8 ↔ a < 2 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ a ^ 2 + 32 by positivity)
  have hs0 := sqrt_nonneg (a ^ 2 + 32)
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- g(c) = 0，-1 ≦ c < 1 なら，b = arccos c は 0 < b < 2π，f'(b) = 0，cos b = c を満たす。 -/
theorem exists_of_root {a c : ℝ} (hc : 4 * c ^ 2 + a * c - 2 = 0) (hc₁ : -1 ≤ c) (hc₂ : c < 1) :
    ∃ b ∈ Ioo 0 (2 * π), HasDerivAt (f a) 0 b ∧ cos b = c := by
  have hcos := cos_arccos hc₁ hc₂.le
  refine ⟨arccos c, ⟨arccos_pos.2 hc₂, by linarith [arccos_le_pi c, pi_pos]⟩, ?_, hcos⟩
  have h := hasDerivAt_f a (arccos c)
  rwa [hcos, hc] at h

/-- 0 < x < 2π で cos x = c なら，x = arccos c または x = 2π - arccos c。 -/
theorem eq_arccos_or_of_cos_eq {x c : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (h : cos x = c) :
    x = arccos c ∨ x = 2 * π - arccos c := by
  rcases le_or_gt x π with hxπ | hxπ
  · left
    rw [← h, arccos_cos hx.1.le hxπ]
  · right
    rw [← h, ← cos_two_pi_sub, arccos_cos (by linarith [hx.2]) (by linarith)]
    ring

/-- cos x > (-a + √(a² + 32))/8 なら f'(x) > 0。 -/
theorem deriv_f_pos_of_gt {a x : ℝ} (ha : 0 ≤ a) (h : (-a + √(a ^ 2 + 32)) / 8 < cos x) :
    0 < deriv (f a) x := by
  rw [(hasDerivAt_f a x).deriv, quad_eq]
  have := (root_pos_mem ha).1
  have := root_neg_neg ha
  have : 0 < cos x - (-a + √(a ^ 2 + 32)) / 8 := by linarith
  have : 0 < cos x - (-a - √(a ^ 2 + 32)) / 8 := by linarith
  positivity

/-- (-a - √(a² + 32))/8 < cos x < (-a + √(a² + 32))/8 なら f'(x) < 0。 -/
theorem deriv_f_neg_of_mem {a x : ℝ} (h₁ : (-a - √(a ^ 2 + 32)) / 8 < cos x)
    (h₂ : cos x < (-a + √(a ^ 2 + 32)) / 8) : deriv (f a) x < 0 := by
  rw [(hasDerivAt_f a x).deriv, quad_eq]
  have : cos x - (-a + √(a ^ 2 + 32)) / 8 < 0 := by linarith
  have : 0 < cos x - (-a - √(a ^ 2 + 32)) / 8 := by linarith
  nlinarith

/-- cos x < (-a - √(a² + 32))/8 なら f'(x) > 0。 -/
theorem deriv_f_pos_of_lt {a x : ℝ} (ha : 0 ≤ a) (h : cos x < (-a - √(a ^ 2 + 32)) / 8) :
    0 < deriv (f a) x := by
  rw [(hasDerivAt_f a x).deriv, quad_eq]
  have := (root_pos_mem ha).1
  have := root_neg_neg ha
  have : cos x - (-a + √(a ^ 2 + 32)) / 8 < 0 := by linarith
  have : cos x - (-a - √(a ^ 2 + 32)) / 8 < 0 := by linarith
  nlinarith

/-- θ₁ = arccos((-a + √(a² + 32))/8) で f は極大（0 < x < θ₁ で f' > 0，θ₁ < x < π/2 で
f' < 0）。 -/
theorem isLocalMax_θ₁ {a : ℝ} (ha : 0 ≤ a) :
    IsLocalMax (f a) (arccos ((-a + √(a ^ 2 + 32)) / 8)) := by
  obtain ⟨hp₀, hp₁⟩ := root_pos_mem ha
  have hq := root_neg_neg ha
  set p := (-a + √(a ^ 2 + 32)) / 8
  have hcos : cos (arccos p) = p := cos_arccos (by linarith) hp₁.le
  have hθ₀ : 0 < arccos p := arccos_pos.2 hp₁
  have hθ₁ : arccos p < π / 2 := arccos_lt_pi_div_two.2 hp₀
  have hd (x : ℝ) (s : Set ℝ) : DifferentiableWithinAt ℝ (f a) s x :=
    (hasDerivAt_f a x).differentiableAt.differentiableWithinAt
  refine isLocalMax_of_deriv_Ioo hθ₀ hθ₁ (continuous_f a).continuousAt (fun x _ ↦ hd x _)
    (fun x _ ↦ hd x _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · refine (deriv_f_pos_of_gt ha ?_).le
    refine lt_of_eq_of_lt hcos.symm ?_
    exact cos_lt_cos_of_nonneg_of_le_pi hx.1.le (arccos_le_pi p) hx.2
  · refine (deriv_f_neg_of_mem ?_ ?_).le
    · linarith [cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩]
    · refine lt_of_lt_of_eq ?_ hcos
      exact cos_lt_cos_of_nonneg_of_le_pi hθ₀.le (by linarith [hx.2]) hx.1

/-- a < 2 のとき，φ₂ = 2π - arccos((-a - √(a² + 32))/8) で f は極大（π < x < φ₂ で f' > 0，
φ₂ < x < 3π/2 で f' < 0）。 -/
theorem isLocalMax_φ₂ {a : ℝ} (ha : 0 ≤ a) (ha2 : a < 2) :
    IsLocalMax (f a) (2 * π - arccos ((-a - √(a ^ 2 + 32)) / 8)) := by
  have hp₀ := (root_pos_mem ha).1
  have hq := root_neg_neg ha
  have hq₁ := (neg_one_lt_root_neg_iff ha).2 ha2
  set q := (-a - √(a ^ 2 + 32)) / 8
  have hcos : cos (arccos q) = q := cos_arccos hq₁.le (by linarith)
  have hφ₀ : π / 2 < arccos q := pi_div_two_lt_arccos.2 hq
  have hφ₁ : arccos q < π := arccos_lt_pi.2 hq₁
  have hd (x : ℝ) (s : Set ℝ) : DifferentiableWithinAt ℝ (f a) s x :=
    (hasDerivAt_f a x).differentiableAt.differentiableWithinAt
  refine isLocalMax_of_deriv_Ioo (a := π) (c := π + π / 2) (by linarith) (by linarith)
    (continuous_f a).continuousAt (fun x _ ↦ hd x _) (fun x _ ↦ hd x _) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · refine (deriv_f_pos_of_lt ha ?_).le
    rw [← cos_two_pi_sub]
    refine lt_of_lt_of_eq ?_ hcos
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1])
      (by linarith [hx.2])
  · refine (deriv_f_neg_of_mem ?_ ?_).le
    · rw [← cos_two_pi_sub]
      refine lt_of_eq_of_lt hcos.symm ?_
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1])
        (by linarith [hx.1])
    · linarith [cos_neg_of_pi_div_two_lt_of_lt (x := x) (by linarith [hx.1]) hx.2]

/-- θ₂ = 2π - arccos((-a + √(a² + 32))/8) で f は極大でない（3π/2 ≦ x ≦ θ₂ で f は減少）。 -/
theorem not_isLocalMax_θ₂ {a : ℝ} (ha : 0 ≤ a) :
    ¬IsLocalMax (f a) (2 * π - arccos ((-a + √(a ^ 2 + 32)) / 8)) := by
  obtain ⟨hp₀, hp₁⟩ := root_pos_mem ha
  have hq := root_neg_neg ha
  set p := (-a + √(a ^ 2 + 32)) / 8
  have hcos : cos (arccos p) = p := cos_arccos (by linarith) hp₁.le
  have hθ₀ : 0 < arccos p := arccos_pos.2 hp₁
  have hθ₁ : arccos p < π / 2 := arccos_lt_pi_div_two.2 hp₀
  have hanti : StrictAntiOn (f a) (Icc (π + π / 2) (2 * π - arccos p)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_f a).continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    refine deriv_f_neg_of_mem ?_ ?_
    · rw [← cos_two_pi_sub]
      linarith [cos_pos_of_mem_Ioo (x := 2 * π - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    · rw [← cos_two_pi_sub]
      refine lt_of_lt_of_eq ?_ hcos
      exact cos_lt_cos_of_nonneg_of_le_pi hθ₀.le (by linarith [hx.1]) (by linarith [hx.2])
  refine NyushiMath.not_isLocalMax_of_left ?_
  filter_upwards [Ioo_mem_nhdsLT (show π + π / 2 < 2 * π - arccos p by linarith)] with y hy
  exact hanti ⟨hy.1.le, hy.2.le⟩ ⟨by linarith, le_rfl⟩ hy.2

/-- a ≦ 2 のとき，φ₁ = arccos((-a - √(a² + 32))/8) で f は極大でない（π/2 ≦ x ≦ φ₁ で f は
減少）。 -/
theorem not_isLocalMax_φ₁ {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) :
    ¬IsLocalMax (f a) (arccos ((-a - √(a ^ 2 + 32)) / 8)) := by
  have hp₀ := (root_pos_mem ha).1
  have hq := root_neg_neg ha
  have hq₁ := (neg_one_le_root_neg_iff ha).2 ha2
  set q := (-a - √(a ^ 2 + 32)) / 8
  have hcos : cos (arccos q) = q := cos_arccos hq₁ (by linarith)
  have hφ₀ : π / 2 < arccos q := pi_div_two_lt_arccos.2 hq
  have hanti : StrictAntiOn (f a) (Icc (π / 2) (arccos q)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_f a).continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    refine deriv_f_neg_of_mem ?_ ?_
    · refine lt_of_eq_of_lt hcos.symm ?_
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hx.1, pi_pos]) (arccos_le_pi q) hx.2
    · linarith [cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, arccos_le_pi q, pi_pos])]
  refine NyushiMath.not_isLocalMax_of_left ?_
  filter_upwards [Ioo_mem_nhdsLT hφ₀] with y hy
  exact hanti ⟨hy.1.le, hy.2.le⟩ ⟨hφ₀.le, le_rfl⟩ hy.2

/-- 0 < x < 2π で f が x で極大なら，cos x は g(t) = 0 の解。 -/
theorem quad_cos_eq_zero_of_mem {a x : ℝ} (hx : x ∈ localMaxPoints a) :
    4 * cos x ^ 2 + a * cos x - 2 = 0 :=
  hx.2.hasDerivAt_eq_zero (hasDerivAt_f a x)

/-- 0 ≦ a < 2 のとき，f が極大となる x は θ₁ と φ₂。 -/
theorem localMaxPoints_eq_of_lt {a : ℝ} (ha : 0 ≤ a) (ha2 : a < 2) :
    localMaxPoints a = {arccos ((-a + √(a ^ 2 + 32)) / 8),
      2 * π - arccos ((-a - √(a ^ 2 + 32)) / 8)} := by
  obtain ⟨hp₀, hp₁⟩ := root_pos_mem ha
  have hq := root_neg_neg ha
  have hq₁ := (neg_one_lt_root_neg_iff ha).2 ha2
  ext x
  constructor
  · intro hx
    rcases (quad_eq_zero_iff a _).1 (quad_cos_eq_zero_of_mem hx) with h | h
    · rcases eq_arccos_or_of_cos_eq hx.1 h with rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx.2 (not_isLocalMax_θ₂ ha)
    · rcases eq_arccos_or_of_cos_eq hx.1 h with rfl | rfl
      · exact absurd hx.2 (not_isLocalMax_φ₁ ha ha2.le)
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨arccos_pos.2 hp₁, by linarith [arccos_lt_pi_div_two.2 hp₀, pi_pos]⟩,
        isLocalMax_θ₁ ha⟩
    · refine ⟨⟨by linarith [arccos_le_pi ((-a - √(a ^ 2 + 32)) / 8), pi_pos], ?_⟩,
        isLocalMax_φ₂ ha ha2⟩
      linarith [pi_div_two_lt_arccos.2 hq, pi_pos]

/-- a ≧ 2 のとき，f が極大となる x は θ₁ のみ。 -/
theorem localMaxPoints_eq_of_ge {a : ℝ} (ha2 : 2 ≤ a) :
    localMaxPoints a = {arccos ((-a + √(a ^ 2 + 32)) / 8)} := by
  have ha : 0 ≤ a := by linarith
  obtain ⟨hp₀, hp₁⟩ := root_pos_mem ha
  ext x
  constructor
  · intro hx
    rcases (quad_eq_zero_iff a _).1 (quad_cos_eq_zero_of_mem hx) with h | h
    · rcases eq_arccos_or_of_cos_eq hx.1 h with rfl | rfl
      · rfl
      · exact absurd hx.2 (not_isLocalMax_θ₂ ha)
    · -- cos x ≧ -1 より a ≦ 2，よって a = 2 で cos x = -1，x = π = φ₁
      have ha2' : a ≤ 2 := (neg_one_le_root_neg_iff ha).1 (h ▸ neg_one_le_cos x)
      have hπ : arccos ((-a - √(a ^ 2 + 32)) / 8) = π :=
        arccos_eq_pi.2 (not_lt.1 fun h' ↦ absurd ((neg_one_lt_root_neg_iff ha).1 h') (by linarith))
      have hxφ : x = arccos ((-a - √(a ^ 2 + 32)) / 8) := by
        rcases eq_arccos_or_of_cos_eq hx.1 h with h' | h'
        · exact h'
        · rw [h', hπ]
          ring
      exact absurd (hxφ ▸ hx.2) (not_isLocalMax_φ₁ ha ha2')
  · rintro rfl
    exact ⟨⟨arccos_pos.2 hp₁, by linarith [arccos_lt_pi_div_two.2 hp₀, pi_pos]⟩,
      isLocalMax_θ₁ ha⟩

/-- (1) a ≧ 0，0 < b < 2π，f'(b) = 0 のとき，0 ≦ a ≦ 2 なら cos b = (-a ± √(a² + 32))/8，
a > 2 なら cos b = (-a + √(a² + 32))/8（いずれの値も実際にとられる）。 -/
theorem part1 (a : ℝ) (ha : 0 ≤ a) (c : ℝ) :
    (∃ b ∈ Ioo 0 (2 * π), HasDerivAt (f a) 0 b ∧ cos b = c) ↔
      (a ≤ 2 ∧ (c = (-a + √(a ^ 2 + 32)) / 8 ∨ c = (-a - √(a ^ 2 + 32)) / 8)) ∨
        (2 < a ∧ c = (-a + √(a ^ 2 + 32)) / 8) := by
  constructor
  · rintro ⟨b, hb, hd, rfl⟩
    rcases (quad_eq_zero_iff a _).1 ((hasDerivAt_f a b).unique hd) with h | h
    · by_cases ha2 : a ≤ 2
      · exact Or.inl ⟨ha2, Or.inl h⟩
      · exact Or.inr ⟨not_le.1 ha2, h⟩
    · exact Or.inl ⟨(neg_one_le_root_neg_iff ha).1 (h ▸ neg_one_le_cos b), Or.inr h⟩
  · have hp := root_pos_mem ha
    have hq := root_neg_neg ha
    rintro (⟨ha2, rfl | rfl⟩ | ⟨_, rfl⟩)
    · exact exists_of_root ((quad_eq_zero_iff a _).2 (Or.inl rfl)) (by linarith) hp.2
    · exact exists_of_root ((quad_eq_zero_iff a _).2 (Or.inr rfl))
        ((neg_one_le_root_neg_iff ha).2 ha2) (by linarith)
    · exact exists_of_root ((quad_eq_zero_iff a _).2 (Or.inl rfl)) (by linarith) hp.2

/-- (2) a ≧ 0 のとき，f(x) が極大となる x の個数は，0 ≦ a < 2 なら 2 個，a ≧ 2 なら 1 個。 -/
theorem part2 (a : ℝ) (ha : 0 ≤ a) :
    (a < 2 → (localMaxPoints a).encard = 2) ∧ (2 ≤ a → (localMaxPoints a).encard = 1) := by
  refine ⟨fun ha2 ↦ ?_, fun ha2 ↦ ?_⟩
  · rw [localMaxPoints_eq_of_lt ha ha2]
    refine encard_pair (ne_of_lt ?_)
    linarith [arccos_lt_pi_div_two.2 (root_pos_mem ha).1,
      arccos_lt_pi.2 ((neg_one_lt_root_neg_iff ha).2 ha2), pi_pos]
  · rw [localMaxPoints_eq_of_ge ha2, encard_singleton]

end NyushiMath.Kobe.Y2026.LateScience.Problem05
