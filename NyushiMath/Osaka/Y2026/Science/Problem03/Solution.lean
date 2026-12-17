module

public import Mathlib
import NyushiMath.Lib.Circle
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
  -- 複素数 z と座標平面の点 (x, y) を対応させる。
  set φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun X ↦ ⟨X 0, X 1⟩ with hφ
  have hinj : Function.Injective φ := by
    intro X Y h
    simp only [hφ, Complex.mk.injEq] at h
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have himage : {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c} =
      φ '' (Metric.sphere 0 1 ∩ {X : EuclideanSpace ℝ (Fin 2) | 1 * X 0 + a * X 1 + -c = 0}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨hz, hl⟩
      refine ⟨!₂[z.re, z.im], ⟨?_, ?_⟩, ?_⟩
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ← hz, Complex.norm_def,
          Complex.normSq_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Real.norm_eq_abs, sq_abs]
        ring_nf
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
      · simp [hφ]
    · rintro ⟨X, ⟨hX, hl⟩, rfl⟩
      refine ⟨?_, by simp only [hφ]; linarith⟩
      rw [← hX, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def,
        Complex.normSq_apply]
      simp only [hφ, Real.norm_eq_abs, sq_abs]
      ring_nf
  rw [himage, hinj.encard_image, NyushiMath.encard_sphere_inter_line 0 (Or.inl one_ne_zero)]
  simp only [PiLp.zero_apply, mul_zero, zero_add, one_pow, abs_neg]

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

namespace Alt.Bijection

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

/-- (2) 別解（共有点と実数解の対応）：N(a) は，|a| < √3 または a = 2 のとき 2，a = ±√3 のとき 3，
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

end Alt.Bijection

namespace Alt.Trigonometric

/-- 偏角を表す角 θ（2π を法とする）と単位円上の点 cos θ + i sin θ は1対1に対応する：
|z| = 1 となる z を z = cos θ + i sin θ と表すと，条件 P を満たす z の個数は
P(cos θ + i sin θ) を満たす θ の個数に等しい。 -/
theorem encard_circle_eq_encard_angle (P : ℂ → Prop) :
    {z : ℂ | ‖z‖ = 1 ∧ P z}.encard = {θ : Real.Angle | P (θ.cos + θ.sin * I)}.encard := by
  have hinj : Function.Injective (fun θ : Real.Angle ↦ (θ.cos + θ.sin * I : ℂ)) := by
    intro θ ψ h
    simp only at h
    rw [← Real.Angle.arg_toCircle θ, ← Real.Angle.arg_toCircle ψ, Real.Angle.coe_toCircle,
      Real.Angle.coe_toCircle, h]
  rw [← hinj.encard_image]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hz, hP⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    -- θ として z の偏角をとる。
    have hθ : (((arg z : Real.Angle).cos + (arg z : Real.Angle).sin * I : ℂ)) = z := by
      rw [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.cos_arg hz0, Complex.sin_arg, hz]
      apply Complex.ext <;> simp
    exact ⟨arg z, by rw [hθ]; exact hP, hθ⟩
  · rintro ⟨θ, hP, rfl⟩
    refine ⟨?_, hP⟩
    rw [← Real.Angle.coe_toCircle]
    exact Circle.norm_coe _

/-- 三角関数の合成：cos α = a/√(1 + a²)，sin α = 1/√(1 + a²) となる α により，
cos θ + a sin θ = √(1 + a²) sin(θ + α)。 -/
theorem exists_sin_add (a : ℝ) :
    ∃ α : ℝ, ∀ θ : Real.Angle, θ.cos + a * θ.sin = √(1 + a ^ 2) * (θ + α).sin := by
  obtain ⟨α, -, -, -, -, h⟩ := NyushiMath.exists_sin_add a 1 (Or.inr one_ne_zero)
  refine ⟨α, fun θ ↦ ?_⟩
  induction θ using Real.Angle.induction_on with
  | h x =>
    rw [← Real.Angle.coe_add, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.Angle.sin_coe,
      add_comm (1 : ℝ), ← one_pow 2, ← h x]
    ring

/-- 単位円上の z = cos θ + i sin θ について f(z) = cos θ + a sin θ = √(1 + a²) sin(θ + α) なので，
|z| = 1 かつ x + ay = c となる z の個数は，sin φ = c/√(1 + a²) となる角 φ の個数に等しい。 -/
theorem encard_circle_line (a c : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = c}.encard =
      {φ : Real.Angle | φ.sin = c / √(1 + a ^ 2)}.encard := by
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [encard_circle_eq_encard_angle (fun z ↦ z.re + a * z.im = c)]
  obtain ⟨α, hα⟩ := exists_sin_add a
  -- φ = θ + α とおく。
  rw [← (add_left_injective (α : Real.Angle)).encard_image]
  congr 1
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_image, add_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_zero, add_im, mul_im, zero_add, add_zero]
  rw [eq_div_iff hs.ne']
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [← hθ, hα]
    ring
  · intro hφ
    refine ⟨φ - α, ?_, sub_add_cancel φ α⟩
    rw [hα, sub_add_cancel, ← hφ]
    ring

/-- |k| ≤ 1 のとき，sin φ = k となる角 φ は φ = arcsin k または φ = π - arcsin k。 -/
theorem sin_eq_iff {k : ℝ} (hk : |k| ≤ 1) (φ : Real.Angle) :
    φ.sin = k ↔ φ = (Real.arcsin k : ℝ) ∨ φ = (Real.pi - Real.arcsin k : ℝ) := by
  rw [abs_le] at hk
  conv_lhs => rw [← Real.sin_arcsin hk.1 hk.2, ← Real.Angle.sin_coe]
  rw [Real.Angle.sin_eq_iff_eq_or_add_eq_pi, Real.Angle.coe_sub, eq_sub_iff_add_eq]

/-- sin φ = k となる角 φ は |k| < 1 なら2個。 -/
theorem encard_sin_eq_of_abs_lt_one {k : ℝ} (hk : |k| < 1) :
    {φ : Real.Angle | φ.sin = k}.encard = 2 := by
  have : {φ : Real.Angle | φ.sin = k} = {((Real.arcsin k : ℝ) : Real.Angle),
      ((Real.pi - Real.arcsin k : ℝ) : Real.Angle)} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact sin_eq_iff hk.le φ
  rw [this, Set.encard_pair]
  -- cos(Real.arcsin k) = √(1 - k²) > 0 と cos(Real.pi - Real.arcsin k) < 0 は異なる。
  intro h
  have hc := congrArg Real.Angle.cos h
  rw [Real.Angle.cos_coe, Real.Angle.cos_coe, Real.cos_pi_sub, Real.cos_arcsin] at hc
  have hpos : 0 < √(1 - k ^ 2) := by
    apply Real.sqrt_pos.2
    nlinarith [abs_nonneg k, sq_abs k]
  linarith

/-- sin φ = k となる角 φ は |k| = 1 なら1個（φ = arcsin k = ±π/2）。 -/
theorem encard_sin_eq_of_abs_eq_one {k : ℝ} (hk : |k| = 1) :
    {φ : Real.Angle | φ.sin = k}.encard = 1 := by
  have : {φ : Real.Angle | φ.sin = k} = {((Real.arcsin k : ℝ) : Real.Angle)} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [sin_eq_iff hk.le]
    -- k = ±1 では Real.pi - Real.arcsin k と Real.arcsin k は同じ角。
    have h : ((Real.pi - Real.arcsin k : ℝ) : Real.Angle) = (Real.arcsin k : ℝ) := by
      rcases abs_eq (zero_le_one) |>.1 hk with rfl | rfl
      · rw [Real.arcsin_one]
        congr 1
        ring
      · rw [Real.arcsin_neg_one, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
        exact ⟨1, by push_cast; ring⟩
    rw [h, or_self]
  rw [this, Set.encard_singleton]

/-- sin φ = k となる角 φ は |k| > 1 なら0個。 -/
theorem encard_sin_eq_of_one_lt_abs {k : ℝ} (hk : 1 < |k|) :
    {φ : Real.Angle | φ.sin = k}.encard = 0 := by
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro φ hφ
  simp only [Set.mem_ofPred_eq] at hφ
  induction φ using Real.Angle.induction_on with
  | h x =>
    rw [Real.Angle.sin_coe] at hφ
    have := Real.abs_sin_le_one x
    rw [hφ] at this
    linarith

/-- 直線 x + ay = a と単位円の共有点は2個：|a/√(1 + a²)| < 1 なので sin φ = a/√(1 + a²) の解は2個。 -/
theorem encard_line_a (a : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ z.re + a * z.im = a}.encard = 2 := by
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [encard_circle_line]
  apply encard_sin_eq_of_abs_lt_one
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
  rw [Set.encard_union_eq (disjoint_lines h2), encard_line_a, encard_circle_line]
  rcases lt_trichotomy |a| (√3) with h | h | h
  · have h1 : 1 < |2 / √(1 + a ^ 2)| := by
      rw [hk]
      rcases lt_trichotomy (2 / √(1 + a ^ 2)) 1 with h' | h' | h'
      · exact absurd ((dist_line_two_lt_one_iff a).1 h') h.not_gt
      · exact absurd ((dist_line_two_eq_one_iff a).1 h') h.ne
      · exact h'
    rw [encard_sin_eq_of_one_lt_abs h1, ite_eq_left (Or.inl h)]
    rfl
  · have h1 : |2 / √(1 + a ^ 2)| = 1 := by
      rw [hk]
      exact (dist_line_two_eq_one_iff a).2 h
    rw [encard_sin_eq_of_abs_eq_one h1,
      ite_eq_right (by rintro (h' | h') <;> [exact h'.ne h; exact h2 h']), ite_eq_left h]
    rfl
  · have h1 : |2 / √(1 + a ^ 2)| < 1 := by
      rw [hk]
      exact (dist_line_two_lt_one_iff a).2 h
    rw [encard_sin_eq_of_abs_lt_one h1,
      ite_eq_right (by rintro (h' | h') <;> [exact h'.not_gt h; exact h2 h']),
      ite_eq_right h.ne']
    rfl

end Alt.Trigonometric

end NyushiMath.Osaka.Y2026.Science.Problem03
