module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Trigonometric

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


/-- 単位円と直線 x + ay = c の共有点の個数は，原点と直線の距離 d = |c|/√(1 + a²) について
d < 1 なら2個，d = 1 なら1個，d > 1 なら0個。 -/
theorem encard_circle_line (a c : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c}.encard =
      if |c| / √(1 + a ^ 2) < 1 then 2 else if |c| / √(1 + a ^ 2) = 1 then 1 else 0 := by
  -- 複素数 z = x + yi と座標平面の点 (x, y) を対応させる。
  have h : {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c} = equivRealProd ⁻¹'
      ({Z | 1 * Z.1 + a * Z.2 + -c = 0} ∩ {Z | (Z.1 - 0) ^ 2 + (Z.2 - 0) ^ 2 = 1 ^ 2}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, equivRealProd_apply,
      Complex.norm_def, Real.sqrt_eq_one, normSq_apply, sub_zero, one_mul, add_neg_eq_zero,
      one_pow, ← pow_two]
    tauto
  rw [h, Set.encard_preimage_of_bijective equivRealProd.bijective,
    NyushiMath.encard_inter_circle (Or.inl one_ne_zero) _ _ _ zero_le_one]
  simp

/-- 原点と直線 x + ay = a の距離 |a|/√(1 + a²) は 1 より小さい。 -/
theorem dist_line_a_lt_one (a : ℝ) : |a| / √(1 + a ^ 2) < 1 := by
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_lt_one hs, Real.lt_sqrt (abs_nonneg a), sq_abs]
  linarith

/-- 直線 x + ay = a と単位円の共有点は2個。 -/
theorem encard_line_a (a : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = a}.encard = 2 := by
  rw [encard_circle_line, ite_eq_left (dist_line_a_lt_one a)]

/-- √4 = 2。 -/
theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- 原点と直線 x + ay = 2 の距離について 2/√(1 + a²) < 1 ⇔ |a| > √3。 -/
theorem dist_line_two_lt_one_iff (a : ℝ) : 2 / √(1 + a ^ 2) < 1 ↔ √3 < |a| := by
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_lt_one hs, ← sqrt_four, Real.sqrt_lt_sqrt_iff (by norm_num), ← Real.sqrt_sq_eq_abs,
    Real.sqrt_lt_sqrt_iff (by norm_num)]
  constructor <;> intro h <;> linarith

/-- 原点と直線 x + ay = 2 の距離について 2/√(1 + a²) = 1 ⇔ |a| = √3。 -/
theorem dist_line_two_eq_one_iff (a : ℝ) : 2 / √(1 + a ^ 2) = 1 ↔ |a| = √3 := by
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_eq_one_iff_eq hs.ne', ← sqrt_four, Real.sqrt_inj (by norm_num) (by positivity),
    ← Real.sqrt_sq_eq_abs, Real.sqrt_inj (sq_nonneg a) (by norm_num)]
  constructor <;> intro h <;> linarith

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
  rw [Set.encard_union_eq (disjoint_lines h2), encard_line_a, encard_circle_line, abs_two]
  rcases lt_trichotomy |a| (√3) with h | h | h
  · rw [ite_eq_right (fun h' ↦ h.not_gt ((dist_line_two_lt_one_iff a).1 h')),
      ite_eq_right (fun h' ↦ h.ne ((dist_line_two_eq_one_iff a).1 h')), ite_eq_left (Or.inl h)]
    rfl
  · rw [ite_eq_right (fun h' ↦ h.not_gt ((dist_line_two_lt_one_iff a).1 h')),
      ite_eq_left ((dist_line_two_eq_one_iff a).2 h),
      ite_eq_right (by rintro (h' | h') <;> [exact h'.ne h; exact h2 h']), ite_eq_left h]
    rfl
  · rw [ite_eq_left ((dist_line_two_lt_one_iff a).2 h),
      ite_eq_right (by rintro (h' | h') <;> [exact h'.not_gt h; exact h2 h']), ite_eq_right h.ne']
    rfl

namespace Alt.Conjugate

/-- f(z) の共役は f(z) 自身：a は実数なので 1 - ai と 1 + ai は互いに共役。 -/
theorem conj_f (a : ℝ) (z : ℂ) : conj (f a z) = f a z := by
  simp only [f, map_div₀, map_add, map_mul, map_sub, map_one, conj_ofReal, conj_I,
    conj_conj, map_ofNat]
  ring

/-- (1) 別解（共役複素数）：f(z) は実数である。 -/
theorem part1 (a : ℝ) (z : ℂ) : (f a z).im = 0 :=
  Complex.conj_eq_iff_im.1 (conj_f a z)

end Alt.Conjugate

namespace Alt.Rotation

/-- w = (1 - ai)z とおく（原点のまわりの回転と拡大）と，Re w = x + ay，|w|² = (1 + a²)|z|² なので，
z が単位円と直線 x + ay = c の共有点であるのは，Re w = c かつ (Im w)² = 1 + a² - c² のとき。 -/
theorem norm_eq_one_and_iff (a c : ℝ) (z : ℂ) :
    (‖z‖ = 1 ∧ z.re + a * z.im = c) ↔
      ((1 - a * I) * z).re = c ∧ ((1 - a * I) * z).im ^ 2 = 1 + a ^ 2 - c ^ 2 := by
  have hs : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hre : ((1 - a * I) * z).re = z.re + a * z.im := by simp
  have him : ((1 - a * I) * z).im = z.im - a * z.re := by simp; ring
  -- |w|² = (Re w)² + (Im w)² = (1 + a²)|z|²
  have hw : (z.re + a * z.im) ^ 2 + (z.im - a * z.re) ^ 2 =
      (1 + a ^ 2) * (z.re ^ 2 + z.im ^ 2) := by ring
  rw [NyushiMath.norm_eq_iff_complex zero_le_one, one_pow, hre, him, and_comm]
  refine and_congr_right fun hc ↦ ?_
  rw [hc] at hw
  constructor <;> intro h
  · rw [h] at hw
    linarith
  · exact mul_left_cancel₀ hs.ne' (by linarith)

/-- 単位円と直線 x + ay = c の共有点 z は，w = (1 - ai)z とおくと，e = Im w により
e² = 1 + a² - c² の実数解 e と1対1に対応する（w = c + ei，z = w/(1 - ai)）。 -/
theorem encard_circle_line (a c : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c}.encard =
      {e : ℝ | e ^ 2 = 1 + a ^ 2 - c ^ 2}.encard := by
  have hu : (1 - a * I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg re h
  simp only [norm_eq_one_and_iff]
  have hinj : Set.InjOn (fun z : ℂ ↦ ((1 - a * I) * z).im)
      {z : ℂ | ((1 - a * I) * z).re = c ∧ ((1 - a * I) * z).im ^ 2 = 1 + a ^ 2 - c ^ 2} :=
    fun z hz w hw h ↦ mul_left_cancel₀ hu (Complex.ext (hz.1.trans hw.1.symm) h)
  rw [← hinj.encard_image]
  congr 1
  ext e
  constructor
  · rintro ⟨z, ⟨-, hz⟩, rfl⟩
    exact hz
  · intro he
    have hz : (1 - a * I) * ((⟨c, e⟩ : ℂ) / (1 - a * I)) = ⟨c, e⟩ := mul_div_cancel₀ _ hu
    exact ⟨⟨c, e⟩ / (1 - a * I), ⟨by rw [hz], by rw [hz]; exact he⟩, by simp only [hz]⟩

/-- e² = d の実数解は d > 0 のとき2個，d = 0 のとき1個，d < 0 のとき0個。 -/
theorem encard_sq_eq (d : ℝ) :
    {e : ℝ | e ^ 2 = d}.encard = if 0 < d then 2 else if d = 0 then 1 else 0 := by
  simpa using NyushiMath.encard_mul_sq_eq one_pos d

/-- 直線 x + ay = a と単位円の共有点は2個。 -/
theorem encard_line_a (a : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = a}.encard = 2 := by
  rw [encard_circle_line, encard_sq_eq, ite_eq_left (by linarith)]

/-- (2) 別解（w = (1 - ai)z とおく）：共有点の個数は (Im w)² = 1 + a² - c² の実数解の個数に等しい。
N(a) は，|a| < √3 または a = 2 のとき 2，a = ±√3 のとき 3，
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
  · rw [ite_eq_left (Or.inl h), encard_sq_eq, ite_eq_right (by nlinarith [abs_nonneg a]),
      ite_eq_right (by nlinarith [abs_nonneg a])]
    rfl
  · rw [ite_eq_right (by rintro (h' | h') <;> [linarith; exact h2 h']), ite_eq_left h]
    have : 1 + a ^ 2 - 2 ^ 2 = 0 := by rw [← habs, h, h3]; norm_num
    rw [this, encard_sq_eq, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (by rintro (h' | h') <;> [linarith; exact h2 h']), ite_eq_right h.ne',
      encard_sq_eq, ite_eq_left (by nlinarith [abs_nonneg a])]
    rfl

end Alt.Rotation

namespace Alt.Trigonometric

/-- 単位円上の z = cos θ + i sin θ（0 ≤ θ < 2π）について
f(z) = cos θ + a sin θ = √(1 + a²) sin(θ + α) なので，|z| = 1 かつ x + ay = c となる z の個数は，
sin φ = c/√(1 + a²)（φ = θ + α，α ≤ φ < α + 2π）となる φ の個数に等しい。 -/
theorem encard_circle_line (a c : ℝ) :
    ∃ α : ℝ, {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c}.encard =
      {φ ∈ Set.Ico α (α + 2 * Real.pi) | Real.sin φ = c / √(1 + a ^ 2)}.encard := by
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨α, -, -, -, -, hα⟩ := NyushiMath.exists_sin_add a 1 (Or.inr one_ne_zero)
  rw [one_pow, add_comm (a ^ 2)] at hα
  refine ⟨α, ?_⟩
  rw [NyushiMath.encard_norm_eq_one_eq_encard_Ico (fun z ↦ z.re + a * z.im = c) 0,
    ← (add_left_injective α).encard_image]
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_image, add_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_zero, add_im, mul_im, zero_add, add_zero, Set.mem_Ico]
  rw [eq_div_iff hs.ne']
  constructor
  · rintro ⟨θ, ⟨⟨h₁, h₂⟩, hθ⟩, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hα θ]⟩
  · rintro ⟨⟨h₁, h₂⟩, hφ⟩
    have h := hα (φ - α)
    rw [sub_add_cancel] at h
    exact ⟨φ - α, ⟨⟨by linarith, by linarith⟩, by linarith⟩, sub_add_cancel φ α⟩

/-- 直線 x + ay = a と単位円の共有点は2個：|a/√(1 + a²)| < 1 なので sin φ = a/√(1 + a²) の解は2個。 -/
theorem encard_line_a (a : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = a}.encard = 2 := by
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨α, hα⟩ := encard_circle_line a a
  rw [hα]
  apply NyushiMath.encard_sin_eq_of_abs_lt_one
  rw [abs_div, abs_of_pos hs]
  exact dist_line_a_lt_one a

/-- (2) 別解（三角関数の合成）：N(a) は，|a| < √3 または a = 2 のとき 2，a = ±√3 のとき 3，
|a| > √3 かつ a ≠ 2 のとき 4。 -/
theorem part2 (a : ℝ) :
    N a = if |a| < √3 ∨ a = 2 then 2 else if |a| = √3 then 3 else 4 := by
  rw [N_eq]
  by_cases h2 : a = 2
  · subst h2
    rw [Set.union_self, ite_eq_left (Or.inr rfl)]
    exact encard_line_a 2
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hk : |2 / √(1 + a ^ 2)| = 2 / √(1 + a ^ 2) := abs_of_pos (div_pos two_pos hs)
  obtain ⟨α, hα⟩ := encard_circle_line a 2
  rw [Set.encard_union_eq (disjoint_lines h2), encard_line_a, hα]
  rcases lt_trichotomy |a| (√3) with h | h | h
  · have h1 : 1 < |2 / √(1 + a ^ 2)| := by
      rw [hk]
      rcases lt_trichotomy (2 / √(1 + a ^ 2)) 1 with h' | h' | h'
      · exact absurd ((dist_line_two_lt_one_iff a).1 h') h.not_gt
      · exact absurd ((dist_line_two_eq_one_iff a).1 h') h.ne
      · exact h'
    -- |sin φ| ≤ 1 なので解はない
    have h0 : {φ ∈ Set.Ico α (α + 2 * Real.pi) | Real.sin φ = 2 / √(1 + a ^ 2)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun φ hφ ↦
        (Real.abs_sin_le_one φ).not_gt (hφ.2 ▸ h1)
    rw [h0, Set.encard_empty, ite_eq_left (Or.inl h)]
    rfl
  · have h1 : |2 / √(1 + a ^ 2)| = 1 := by
      rw [hk]
      exact (dist_line_two_eq_one_iff a).2 h
    rw [NyushiMath.encard_sin_eq_of_abs_eq_one h1,
      ite_eq_right (by rintro (h' | h') <;> [exact h'.ne h; exact h2 h']), ite_eq_left h]
    rfl
  · have h1 : |2 / √(1 + a ^ 2)| < 1 := by
      rw [hk]
      exact (dist_line_two_lt_one_iff a).2 h
    rw [NyushiMath.encard_sin_eq_of_abs_lt_one h1,
      ite_eq_right (by rintro (h' | h') <;> [exact h'.not_gt h; exact h2 h']),
      ite_eq_right h.ne']
    rfl

end Alt.Trigonometric

end NyushiMath.Osaka.Y2026.Science.Problem03
