module

public import Mathlib

/-!
# 大阪大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem03

open Complex ComplexConjugate

/-- 実数 a と複素数 z に対して f(z) = {(1 - ai)z + (1 + ai) z̄}/2。 -/
noncomputable def f (a : ℝ) (z : ℂ) : ℂ := ((1 - a * I) * z + (1 + a * I) * conj z) / 2

/-- z = x + yi とおくと f(z) = x + ay。 -/
theorem f_eq (a : ℝ) (z : ℂ) : f a z = ((z.re + a * z.im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [f]
  ring

/-- (1) f(z) は実数である。 -/
theorem part1 (a : ℝ) (z : ℂ) : (f a z).im = 0 := by
  rw [f_eq]
  simp

/-- f(i) = a。 -/
theorem f_I (a : ℝ) : f a I = a := by
  rw [f_eq]
  simp

/-- 条件式は {f(z) - 2}{f(z) - a} = 0、すなわち x + ay = 2 または x + ay = a と同値。 -/
theorem cond_iff (a : ℝ) (z : ℂ) :
    f a z * (f a z - f a I - 2) = -2 * f a I ↔
      z.re + a * z.im = 2 ∨ z.re + a * z.im = a := by
  rw [f_I, f_eq]
  constructor
  · intro h
    have h' : ((z.re + a * z.im - 2) * (z.re + a * z.im - a) : ℝ) = 0 := by
      have : (((z.re + a * z.im - 2) * (z.re + a * z.im - a) : ℝ) : ℂ) = 0 := by
        push_cast at h ⊢
        linear_combination h
      exact_mod_cast this
    rcases mul_eq_zero.1 h' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · rw [h]; push_cast; ring
    · rw [h]; ring

/-- 単位円と直線 x + ay = c の共有点は，ax - y = e とおくことで
e² = 1 + a² - c² の実数解 e と1対1に対応する。 -/
theorem encard_circle_line (a c : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c}.encard =
      {e : ℝ | e ^ 2 = 1 + a ^ 2 - c ^ 2}.encard := by
  have hs : (0 : ℝ) < 1 + a ^ 2 := by positivity
  set φ : ℂ → ℝ := fun z => a * z.re - z.im with hφ
  have hinj : Set.InjOn φ {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c} := by
    rintro z ⟨-, hz⟩ w ⟨-, hw⟩ h
    simp only [hφ] at h
    have h1 : (1 + a ^ 2) * z.re = (1 + a ^ 2) * w.re := by
      linear_combination hz - hw + a * h
    have h2 : (1 + a ^ 2) * z.im = (1 + a ^ 2) * w.im := by
      linear_combination a * (hz - hw) - h
    apply Complex.ext
    · exact mul_left_cancel₀ hs.ne' h1
    · exact mul_left_cancel₀ hs.ne' h2
  rw [← hinj.encard_image]
  congr 1
  ext e
  simp only [Set.mem_image, Set.mem_ofPred_eq, hφ]
  constructor
  · rintro ⟨z, ⟨hn, hz⟩, rfl⟩
    have hn2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at this
      nlinarith
    rw [← hz]
    nlinarith
  · intro he
    refine ⟨⟨(c + a * e) / (1 + a ^ 2), (a * c - e) / (1 + a ^ 2)⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
      field_simp
      nlinarith
    · simp only
      field_simp
      ring
    · simp only
      field_simp
      ring

/-- e² = d の実数解は d > 0 のとき2個。 -/
theorem encard_sq_eq_of_pos {d : ℝ} (hd : 0 < d) : {e : ℝ | e ^ 2 = d}.encard = 2 := by
  have : {e : ℝ | e ^ 2 = d} = {√d, -√d} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← Real.sq_sqrt hd.le, sq_eq_sq_iff_eq_or_eq_neg]
    rw [Real.sq_sqrt hd.le]
  rw [this, Set.encard_pair]
  have := Real.sqrt_pos.2 hd
  linarith

/-- e² = 0 の実数解は1個。 -/
theorem encard_sq_eq_zero : {e : ℝ | e ^ 2 = 0}.encard = 1 := by
  have : {e : ℝ | e ^ 2 = 0} = {0} := by
    ext e
    simp
  rw [this, Set.encard_singleton]

/-- e² = d の実数解は d < 0 のとき0個。 -/
theorem encard_sq_eq_of_neg {d : ℝ} (hd : d < 0) : {e : ℝ | e ^ 2 = d}.encard = 0 := by
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro e he
  have : 0 ≤ e ^ 2 := sq_nonneg e
  simp only [Set.mem_ofPred_eq] at he
  linarith

/-- 直線 x + ay = a と単位円の共有点は2個。 -/
theorem encard_line_a (a : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = a}.encard = 2 := by
  rw [encard_circle_line]
  apply encard_sq_eq_of_pos
  linarith

/-- (2) の対象：|z| = 1 かつ f(z){f(z) - f(i) - 2} = -2f(i) となる複素数 z の個数 N(a)。 -/
noncomputable def N (a : ℝ) : ℕ∞ :=
  {z : ℂ | ‖z‖ = 1 ∧ f a z * (f a z - f a I - 2) = -2 * f a I}.encard

/-- N(a) は単位円と2直線 x + ay = 2，x + ay = a の共有点の個数。 -/
theorem N_eq (a : ℝ) :
    N a = ({z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = 2} ∪
      {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = a}).encard := by
  unfold N
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, cond_iff]
  tauto

/-- a ≠ 2 のとき2直線 x + ay = 2，x + ay = a は共有点をもたない。 -/
theorem disjoint_lines {a : ℝ} (ha : a ≠ 2) :
    Disjoint {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = 2}
      {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = a} := by
  rw [Set.disjoint_left]
  rintro z ⟨-, h1⟩ ⟨-, h2⟩
  exact ha (h2.symm.trans h1)

/-- (2) N(a) は，|a| < √3 または a = 2 のとき 2，a = ±√3 のとき 3，
|a| > √3 かつ a ≠ 2 のとき 4。 -/
theorem part2 (a : ℝ) :
    N a = if |a| < √3 ∨ a = 2 then 2 else if |a| = √3 then 3 else 4 := by
  rw [N_eq]
  by_cases h2 : a = 2
  · subst h2
    rw [Set.union_self, ite_eq_left (Or.inr rfl)]
    exact encard_line_a 2
  rw [Set.encard_union_eq (disjoint_lines h2), encard_line_a, encard_circle_line]
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have habs : |a| ^ 2 = a ^ 2 := sq_abs a
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  rcases lt_trichotomy |a| (√3) with h | h | h
  · rw [ite_eq_left (Or.inl h), encard_sq_eq_of_neg (by nlinarith [abs_nonneg a])]
    rfl
  · rw [ite_eq_right (by rintro (h' | h') <;> [linarith; exact h2 h']), ite_eq_left h]
    have : 1 + a ^ 2 - 2 ^ 2 = 0 := by rw [← habs, h, h3]; norm_num
    rw [this, encard_sq_eq_zero]
    rfl
  · rw [ite_eq_right (by rintro (h' | h') <;> [linarith; exact h2 h']), ite_eq_right h.ne']
    rw [encard_sq_eq_of_pos (by nlinarith [abs_nonneg a])]
    rfl

end NyushiMath.Osaka.Y2026.Science.Problem03
