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

namespace Alt.Separation

/-- 最小値は存在する（連続関数の最大値・最小値の定理）ので，最小値が正であることは，
0 ≤ x ≤ 1 のすべての x で f(x) > 0 であることと同値。 -/
theorem exists_isLeast_pos_iff {a : ℝ} (ha : 0 < a) :
    (∃ m, IsLeast (f a '' Icc 0 1) m ∧ 0 < m) ↔ ∀ x ∈ Icc (0 : ℝ) 1, 0 < f a x := by
  have hc : Continuous (f a) := by rw [f_eq ha.ne']; fun_prop
  obtain ⟨m, hm⟩ :=
    (isCompact_Icc.image hc).exists_isLeast ((nonempty_Icc.2 zero_le_one).image _)
  constructor
  · rintro ⟨m, hm, hm0⟩ x hx
    exact hm0.trans_le (hm.2 ⟨x, hx, rfl⟩)
  · intro h
    obtain ⟨x, hx, hxm⟩ := hm.1
    exact ⟨m, hm, hxm ▸ h x hx⟩

/-- u = ax とおくと，a²f(x) = 4u³ - 6u² + a。 -/
theorem sq_mul_f {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a ^ 2 * f a x = 4 * (a * x) ^ 3 - 6 * (a * x) ^ 2 + a := by
  rw [f_eq ha.ne']
  field_simp

/-- 文字定数の分離：0 ≤ x ≤ 1 のすべての x で f(x) > 0 であることは，
0 ≤ u ≤ a のすべての u で 6u² - 4u³ < a であることと同値。 -/
theorem forall_pos_iff {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < f a x) ↔ ∀ u ∈ Icc 0 a, 6 * u ^ 2 - 4 * u ^ 3 < a := by
  constructor
  · intro h u hu
    have hx : u / a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 ha.le, (div_le_one ha).2 hu.2⟩
    have h1 := sq_mul_f ha (u / a)
    rw [mul_div_cancel₀ u ha.ne'] at h1
    have h2 := mul_pos (pow_pos ha 2) (h _ hx)
    linarith
  · intro h x hx
    have hu : a * x ∈ Icc 0 a := ⟨mul_nonneg ha.le hx.1, mul_le_of_le_one_right ha.le hx.2⟩
    have h1 := h _ hu
    have h2 := sq_mul_f ha x
    have h3 : 0 < a ^ 2 * f a x := by linarith
    exact pos_of_mul_pos_right h3 (by positivity)

/-- h(u) = 6u² - 4u³ の導関数は 12u(1 - u)。 -/
theorem hasDerivAt_h (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 6 * u ^ 2 - 4 * u ^ 3) (12 * u * (1 - u)) u := by
  have := ((hasDerivAt_pow 2 u).const_mul 6).sub ((hasDerivAt_pow 3 u).const_mul 4)
  convert this using 1
  push_cast
  ring

/-- h(u) = 6u² - 4u³ は 0 ≤ u ≤ 1 で増加する。 -/
theorem monotoneOn_h : MonotoneOn (fun u : ℝ ↦ 6 * u ^ 2 - 4 * u ^ 3) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun u _ ↦ (hasDerivAt_h u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_h u).differentiableAt.differentiableWithinAt)
  intro u hu
  rw [interior_Icc] at hu
  rw [(hasDerivAt_h u).deriv]
  have := hu.1
  have := hu.2
  have : 0 ≤ 1 - u := by linarith
  positivity

/-- h(u) = 6u² - 4u³ は u ≥ 1 で減少する。 -/
theorem antitoneOn_h : AntitoneOn (fun u : ℝ ↦ 6 * u ^ 2 - 4 * u ^ 3) (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun u _ ↦ (hasDerivAt_h u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_h u).differentiableAt.differentiableWithinAt)
  intro u hu
  rw [interior_Ici] at hu
  rw [(hasDerivAt_h u).deriv]
  have h1 : 1 < u := hu.out
  nlinarith

/-- 0 < a ≤ 1 のとき，h は 0 ≤ u ≤ a で増加するので，
「0 ≤ u ≤ a のすべての u で h(u) < a」は h(a) < a と同値。 -/
theorem forall_lt_iff_of_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (∀ u ∈ Icc 0 a, 6 * u ^ 2 - 4 * u ^ 3 < a) ↔ 6 * a ^ 2 - 4 * a ^ 3 < a := by
  refine ⟨fun h ↦ h a ⟨ha.le, le_rfl⟩, fun h u hu ↦ ?_⟩
  exact (monotoneOn_h ⟨hu.1, hu.2.trans ha1⟩ ⟨ha.le, ha1⟩ hu.2).trans_lt h

/-- a > 1 のとき，h は 0 ≤ u ≤ 1 で増加，u ≥ 1 で減少するので，
「0 ≤ u ≤ a のすべての u で h(u) < a」は h(1) = 2 < a と同値。 -/
theorem forall_lt_iff_of_one_lt {a : ℝ} (ha1 : 1 < a) :
    (∀ u ∈ Icc 0 a, 6 * u ^ 2 - 4 * u ^ 3 < a) ↔ 2 < a := by
  constructor
  · intro h
    have := h 1 ⟨zero_le_one, ha1.le⟩
    norm_num at this
    exact this
  · intro _ u hu
    have : 6 * u ^ 2 - 4 * u ^ 3 ≤ 6 * 1 ^ 2 - 4 * 1 ^ 3 := by
      rcases le_total u 1 with h | h
      · exact monotoneOn_h ⟨hu.1, h⟩ ⟨zero_le_one, le_rfl⟩ h
      · exact antitoneOn_h (le_refl (1 : ℝ)) h h
    linarith

/-- 別解（文字定数の分離）：f(x) の 0 ≤ x ≤ 1 における最小値が正となるような a の範囲は
0 < a < (3 - √5)/4 または 2 < a。 -/
theorem main (a : ℝ) (ha : 0 < a) :
    (∃ m, IsLeast (f a '' Icc 0 1) m ∧ 0 < m) ↔ a ∈ Ioo 0 ((3 - √5) / 4) ∪ Ioi 2 := by
  rw [exists_isLeast_pos_iff ha, forall_pos_iff ha]
  simp only [mem_union, mem_Ioo, mem_Ioi]
  rcases le_or_gt a 1 with ha1 | ha1
  · rw [forall_lt_iff_of_le_one ha ha1, ← quad_pos_iff ha1]
    have : 6 * a ^ 2 - 4 * a ^ 3 < a ↔ 0 < 4 * a ^ 2 - 6 * a + 1 := by
      rw [← mul_pos_iff_of_pos_left ha]
      constructor <;> intro h <;> linarith
    rw [this]
    constructor
    · exact fun h ↦ Or.inl ⟨ha, h⟩
    · rintro (h | h)
      · exact h.2
      · linarith
  · rw [forall_lt_iff_of_one_lt ha1]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · linarith [h.2, Real.sqrt_nonneg 5]
      · exact h

end Alt.Separation

namespace Alt.Factorization

/-- 0 < a ≤ 1，0 ≤ x ≤ 1 のとき，
f(x) - f(1) = 2(1 - x){3(x + 1) - 2a(x² + x + 1)} ≥ 0。 -/
theorem f_one_le {a x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    f a 1 ≤ f a x := by
  have hfac : f a x - f a 1 = 2 * (1 - x) * (3 * (x + 1) - 2 * a * (x ^ 2 + x + 1)) := by
    rw [f_eq ha.ne']
    ring
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 ≤ 3 * (x + 1) - 2 * a * (x ^ 2 + x + 1) := by
    have : 2 * a * (x ^ 2 + x + 1) ≤ 2 * (x ^ 2 + x + 1) := by nlinarith [hx.1]
    nlinarith [hx.1, hx.2]
  have : 0 ≤ f a x - f a 1 := by rw [hfac]; positivity
  linarith

/-- a > 0，x ≥ 0 のとき，f(x) - f(1/a) = 2(ax - 1)²(2ax + 1)/a² ≥ 0。 -/
theorem f_inv_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : f a (1 / a) ≤ f a x := by
  have hfac : f a x - f a (1 / a) = 2 * (a * x - 1) ^ 2 * (2 * a * x + 1) / a ^ 2 := by
    rw [f_eq ha.ne']
    field_simp
    ring
  have : 0 ≤ f a x - f a (1 / a) := by rw [hfac]; positivity
  linarith

/-- 0 < a ≤ 1 のとき，0 ≤ x ≤ 1 における最小値は f(1)。 -/
theorem isLeast_of_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IsLeast (f a '' Icc 0 1) (f a 1) := by
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact f_one_le ha ha1 hx

/-- a > 1 のとき，0 ≤ 1/a ≤ 1 なので，0 ≤ x ≤ 1 における最小値は f(1/a)。 -/
theorem isLeast_of_one_lt {a : ℝ} (ha1 : 1 < a) :
    IsLeast (f a '' Icc 0 1) (f a (1 / a)) := by
  have ha : 0 < a := by linarith
  have h1 : 1 / a ≤ 1 := by rw [div_le_iff₀ ha]; linarith
  have h0 : 0 ≤ 1 / a := by positivity
  refine ⟨⟨1 / a, ⟨h0, h1⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact f_inv_le ha hx.1

/-- 別解（因数分解による評価）：f(x) の 0 ≤ x ≤ 1 における最小値が正となるような a の範囲は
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

end Alt.Factorization

end NyushiMath.Osaka.Y2026.Humanities.Problem03
