module

public import Mathlib

/-!
# 大阪大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Humanities.Problem03

open Set

/-- 関数 f(x) = 4ax³ + (1 - a)/a - 6∫_{x-1}^{x} (t² + t) dt。 -/
noncomputable def f (a x : ℝ) : ℝ :=
  4 * a * x ^ 3 + (1 - a) / a - 6 * ∫ t in (x - 1)..x, (t ^ 2 + t)

/-- 定積分の計算：∫_{x-1}^{x} (t² + t) dt = x² - 1/6。 -/
theorem integral_eq (x : ℝ) : ∫ t in (x - 1)..x, (t ^ 2 + t) = x ^ 2 - 1 / 6 := by
  rw [intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _)]
  simp only [integral_pow, integral_id]
  ring

/-- 整理すると f(x) = 4ax³ - 6x² + 1/a。 -/
theorem f_eq {a : ℝ} (ha : a ≠ 0) : f a = fun x ↦ 4 * a * x ^ 3 - 6 * x ^ 2 + 1 / a := by
  funext x
  rw [f, integral_eq]
  field_simp
  ring

/-- f'(x) = 12x(ax - 1)。 -/
theorem hasDerivAt_f {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (f a) (12 * x * (a * x - 1)) x := by
  rw [f_eq ha]
  have := (((hasDerivAt_pow 3 x).const_mul (4 * a)).sub
    ((hasDerivAt_pow 2 x).const_mul 6)).add_const (1 / a)
  convert this using 1
  ring

/-- a > 0 のとき，f は 0 ≤ x ≤ 1/a で減少する。 -/
theorem antitoneOn_f {a : ℝ} (ha : 0 < a) : AntitoneOn (f a) (Icc 0 (1 / a)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_f ha.ne' x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f ha.ne' x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f ha.ne' x).deriv]
  have h1 : a * x < 1 := by
    have := hx.2
    rw [lt_div_iff₀ ha] at this
    linarith
  nlinarith [hx.1]

/-- a > 0 のとき，f は x ≥ 1/a で増加する。 -/
theorem monotoneOn_f {a : ℝ} (ha : 0 < a) : MonotoneOn (f a) (Ici (1 / a)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ ↦ (hasDerivAt_f ha.ne' x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f ha.ne' x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_f ha.ne' x).deriv]
  have h1 : 1 < a * x := by
    have := hx.out
    rw [div_lt_iff₀ ha] at this
    linarith
  have h0 : 0 < x := by
    have := hx.out
    have : 0 < 1 / a := by positivity
    linarith
  nlinarith

/-- 0 < a ≤ 1 のとき，f は 0 ≤ x ≤ 1 で減少し，最小値は f(1)。 -/
theorem isLeast_of_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IsLeast (f a '' Icc 0 1) (f a 1) := by
  have h1 : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact antitoneOn_f ha ⟨hx.1, hx.2.trans h1⟩ ⟨zero_le_one, h1⟩ hx.2

/-- a > 1 のとき，極小点 x = 1/a が 0 ≤ x ≤ 1 にあり，最小値は f(1/a)。 -/
theorem isLeast_of_one_lt {a : ℝ} (ha1 : 1 < a) :
    IsLeast (f a '' Icc 0 1) (f a (1 / a)) := by
  have ha : 0 < a := by linarith
  have h1 : 1 / a ≤ 1 := by rw [div_le_iff₀ ha]; linarith
  have h0 : 0 ≤ 1 / a := by positivity
  refine ⟨⟨1 / a, ⟨h0, h1⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x (1 / a) with h | h
  · exact antitoneOn_f ha ⟨hx.1, h⟩ ⟨h0, le_rfl⟩ h
  · exact monotoneOn_f ha (le_refl (1 / a)) h h

/-- a > 0 のとき，f(x) の 0 ≤ x ≤ 1 における最小値が存在する。 -/
theorem exists_isLeast {a : ℝ} (ha : 0 < a) : ∃ m, IsLeast (f a '' Icc 0 1) m := by
  rcases le_or_gt a 1 with ha1 | ha1
  · exact ⟨_, isLeast_of_le_one ha ha1⟩
  · exact ⟨_, isLeast_of_one_lt ha1⟩

/-- f(1) = (4a² - 6a + 1)/a。 -/
theorem f_one {a : ℝ} (ha : 0 < a) : f a 1 = (4 * a ^ 2 - 6 * a + 1) / a := by
  rw [f_eq ha.ne']
  field_simp

/-- f(1/a) = (a - 2)/a²。 -/
theorem f_inv {a : ℝ} (ha : 0 < a) : f a (1 / a) = (a - 2) / a ^ 2 := by
  rw [f_eq ha.ne']
  field_simp
  ring

/-- a ≤ 1 のとき，4a² - 6a + 1 > 0 となるのは a < (3 - √5)/4 のとき。 -/
theorem quad_pos_iff {a : ℝ} (ha1 : a ≤ 1) :
    0 < 4 * a ^ 2 - 6 * a + 1 ↔ a < (3 - √5) / 4 := by
  have h5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs : 1 < √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfac : 4 * a ^ 2 - 6 * a + 1 = 4 * ((3 - √5) / 4 - a) * ((3 + √5) / 4 - a) := by
    ring_nf
    rw [h5]
    ring
  have hpos : 0 < (3 + √5) / 4 - a := by linarith
  rw [hfac]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    have : 0 < (3 - √5) / 4 - a := by linarith
    positivity

/-- f(x) の 0 ≤ x ≤ 1 における最小値が正となるような a の範囲は
0 < a < (3 - √5)/4 または 2 < a。 -/
theorem main (a : ℝ) (ha : 0 < a) :
    (∃ m, IsLeast (f a '' Icc 0 1) m ∧ 0 < m) ↔ a ∈ Ioo 0 ((3 - √5) / 4) ∪ Ioi 2 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have hL := isLeast_of_le_one ha ha1
    have : (∃ m, IsLeast (f a '' Icc 0 1) m ∧ 0 < m) ↔ 0 < f a 1 :=
      ⟨fun ⟨m, hm, hm0⟩ ↦ hL.unique hm ▸ hm0, fun h ↦ ⟨_, hL, h⟩⟩
    rw [this, f_one ha, div_pos_iff_of_pos_right ha, quad_pos_iff ha1]
    simp only [mem_union, mem_Ioo, mem_Ioi]
    constructor
    · intro h
      exact Or.inl ⟨ha, h⟩
    · rintro (h | h)
      · exact h.2
      · linarith
  · have hL := isLeast_of_one_lt ha1
    have : (∃ m, IsLeast (f a '' Icc 0 1) m ∧ 0 < m) ↔ 0 < f a (1 / a) :=
      ⟨fun ⟨m, hm, hm0⟩ ↦ hL.unique hm ▸ hm0, fun h ↦ ⟨_, hL, h⟩⟩
    rw [this, f_inv ha, div_pos_iff_of_pos_right (by positivity), sub_pos]
    simp only [mem_union, mem_Ioo, mem_Ioi]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · linarith [h.2, Real.sqrt_nonneg 5]
      · exact h

end NyushiMath.Osaka.Y2026.Humanities.Problem03
