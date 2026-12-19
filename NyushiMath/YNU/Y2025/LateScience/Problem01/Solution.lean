module

public import Mathlib
import NyushiMath.Lib.LocalExtremum

/-!
# 横浜国立大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem01/README.md)

y = f(x) は関数のグラフなので，y = k との共有点は f(x) = k をみたす x（0 < x < √2）と
1対1に対応する。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem01

/-- 関数 f(x) = a√(2 - x²) + x√(2 - a²)（0 < x < √2 で考える）。 -/
noncomputable def f (a x : ℝ) : ℝ := a * √(2 - x ^ 2) + x * √(2 - a ^ 2)

/-- 0 < a < √2 のとき，c = √(2 - a²) は 0 < c < √2 をみたし，c² = 2 - a²。 -/
theorem c_facts {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    0 < √(2 - a ^ 2) ∧ √(2 - a ^ 2) < √2 ∧ √(2 - a ^ 2) ^ 2 = 2 - a ^ 2 := by
  have h2 : a ^ 2 < 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by nlinarith),
    Real.sq_sqrt (by linarith)⟩

/-- f は連続。 -/
theorem continuous_f (a : ℝ) : Continuous (f a) := by
  unfold f
  fun_prop

/-- 0 < x < √2 で f'(x) = -ax/√(2 - x²) + √(2 - a²)。 -/
theorem hasDerivAt_f (a : ℝ) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < √2) :
    HasDerivAt (f a) (-(a * x) / √(2 - x ^ 2) + √(2 - a ^ 2)) x := by
  have hx2 : 0 < 2 - x ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  have h1 : HasDerivAt (fun y ↦ √(2 - y ^ 2)) ((-(2 * x)) / (2 * √(2 - x ^ 2))) x := by
    have := ((hasDerivAt_pow 2 x).const_sub 2).sqrt hx2.ne'
    convert this using 2
    push_cast
    ring
  have h2 : HasDerivAt (fun y ↦ a * √(2 - y ^ 2) + y * √(2 - a ^ 2))
      (a * ((-(2 * x)) / (2 * √(2 - x ^ 2))) + 1 * √(2 - a ^ 2)) x :=
    (h1.const_mul a).add ((hasDerivAt_id' x).mul_const √(2 - a ^ 2))
  have hs : 0 < √(2 - x ^ 2) := Real.sqrt_pos.2 hx2
  have heq : -(a * x) / √(2 - x ^ 2) + √(2 - a ^ 2) =
      a * ((-(2 * x)) / (2 * √(2 - x ^ 2))) + 1 * √(2 - a ^ 2) := by
    field_simp
  rw [heq]
  exact h2

/-- 0 < x < √(2 - a²) のとき f'(x) > 0。 -/
theorem deriv_f_pos_of_lt {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) (hx₀ : 0 < x)
    (hx : x < √(2 - a ^ 2)) : 0 < -(a * x) / √(2 - x ^ 2) + √(2 - a ^ 2) := by
  obtain ⟨hc, hc2, hcsq⟩ := c_facts ha₀ ha₁
  have hx2 : x ^ 2 < 2 - a ^ 2 := by nlinarith
  have hs : 0 < √(2 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hssq : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  -- ax < √(2 - a²)√(2 - x²) を2乗して比べる
  have key : a * x < √(2 - a ^ 2) * √(2 - x ^ 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, hcsq, hssq]
    nlinarith
  rw [neg_div, neg_add_eq_sub, sub_pos, div_lt_iff₀ hs]
  exact key

/-- √(2 - a²) < x < √2 のとき f'(x) < 0。 -/
theorem deriv_f_neg_of_gt {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) (hx : √(2 - a ^ 2) < x)
    (hx₁ : x < √2) : -(a * x) / √(2 - x ^ 2) + √(2 - a ^ 2) < 0 := by
  obtain ⟨hc, hc2, hcsq⟩ := c_facts ha₀ ha₁
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hx2 : 2 - a ^ 2 < x ^ 2 := by nlinarith
  have hs : 0 < √(2 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hssq : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  -- √(2 - a²)√(2 - x²) < ax を2乗して比べる
  have key : √(2 - a ^ 2) * √(2 - x ^ 2) < a * x := by
    refine lt_of_pow_lt_pow_left₀ 2 (by nlinarith) ?_
    rw [mul_pow, mul_pow, hcsq, hssq]
    nlinarith
  rw [neg_div, neg_add_eq_sub, sub_neg, lt_div_iff₀ hs]
  exact key

/-- f は 0 ≤ x ≤ √(2 - a²) で増加する。 -/
theorem strictMonoOn_f {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    StrictMonoOn (f a) (Set.Icc 0 √(2 - a ^ 2)) := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_f a).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f a hx.1 (hx.2.trans hc2)).deriv]
  exact deriv_f_pos_of_lt ha₀ ha₁ hx.1 hx.2

/-- f は √(2 - a²) ≤ x ≤ √2 で減少する。 -/
theorem strictAntiOn_f {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    StrictAntiOn (f a) (Set.Icc √(2 - a ^ 2) √2) := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_f a).continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f a (hc.trans hx.1) hx.2).deriv]
  exact deriv_f_neg_of_gt ha₀ ha₁ hx.1 hx.2

/-- f(√(2 - a²)) = 2。 -/
theorem f_c {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) : f a √(2 - a ^ 2) = 2 := by
  obtain ⟨-, -, hcsq⟩ := c_facts ha₀ ha₁
  unfold f
  rw [hcsq, show 2 - (2 - a ^ 2) = a ^ 2 by ring, Real.sqrt_sq ha₀.le]
  linear_combination hcsq

/-- f(0) = √2 a。 -/
theorem f_zero (a : ℝ) : f a 0 = √2 * a := by
  simp [f, mul_comm]

/-- f(√2) = √(4 - 2a²)。 -/
theorem f_sqrt_two (a : ℝ) : f a √2 = √(4 - 2 * a ^ 2) := by
  unfold f
  rw [Real.sq_sqrt (by norm_num), sub_self, Real.sqrt_zero, mul_zero, zero_add,
    ← Real.sqrt_mul (by norm_num)]
  congr 1
  ring

/-- 0 < x < √(2 - a²) のとき √2 a < f(x) < 2。 -/
theorem f_mem_of_lt {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) (hx : x ∈ Set.Ioo 0 √(2 - a ^ 2)) :
    f a x ∈ Set.Ioo (√2 * a) 2 := by
  obtain ⟨hc, -, -⟩ := c_facts ha₀ ha₁
  have hm := strictMonoOn_f ha₀ ha₁
  refine ⟨?_, ?_⟩
  · rw [← f_zero a]
    exact hm ⟨le_rfl, hc.le⟩ (Set.Ioo_subset_Icc_self hx) hx.1
  · rw [← f_c ha₀ ha₁]
    exact hm (Set.Ioo_subset_Icc_self hx) ⟨hc.le, le_rfl⟩ hx.2

/-- √(2 - a²) < x < √2 のとき √(4 - 2a²) < f(x) < 2。 -/
theorem f_mem_of_gt {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) (hx : x ∈ Set.Ioo √(2 - a ^ 2) √2) :
    f a x ∈ Set.Ioo √(4 - 2 * a ^ 2) 2 := by
  obtain ⟨-, hc2, -⟩ := c_facts ha₀ ha₁
  have hm := strictAntiOn_f ha₀ ha₁
  refine ⟨?_, ?_⟩
  · rw [← f_sqrt_two a]
    exact hm (Set.Ioo_subset_Icc_self hx) ⟨hc2.le, le_rfl⟩ hx.2
  · rw [← f_c ha₀ ha₁]
    exact hm ⟨le_rfl, hc2.le⟩ (Set.Ioo_subset_Icc_self hx) hx.1

/-- 増減表より，f は x = √(2 - a²) で極大となる。 -/
theorem isLocalMax_f_c {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    IsLocalMax (f a) √(2 - a ^ 2) := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  exact isLocalMax_of_mono_anti hc hc2
    ((strictMonoOn_f ha₀ ha₁).monotoneOn.mono Set.Ioc_subset_Icc_self)
    ((strictAntiOn_f ha₀ ha₁).antitoneOn.mono Set.Ico_subset_Icc_self)

/-- 増減表より，x = √(2 - a²) は極小でない（左側で f の値が小さい）。 -/
theorem not_isLocalMin_f_c {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    ¬IsLocalMin (f a) √(2 - a ^ 2) := by
  obtain ⟨hc, -, -⟩ := c_facts ha₀ ha₁
  refine NyushiMath.not_isLocalMin_of_left ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with y hy
  rw [f_c ha₀ ha₁]
  exact (f_mem_of_lt ha₀ ha₁ hy).2

/-- (1) 0 < x < √2 で，f が極大となるのは x = √(2 - a²) だけで極大値は 2，極小となる x はない。 -/
theorem part1 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < √2) :
    {x ∈ Set.Ioo 0 √2 | IsLocalMax (f a) x} = {√(2 - a ^ 2)} ∧ f a √(2 - a ^ 2) = 2 ∧
      {x ∈ Set.Ioo 0 √2 | IsLocalMin (f a) x} = ∅ := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  refine ⟨?_, f_c ha₀ ha₁, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hmax⟩
      rcases lt_trichotomy x √(2 - a ^ 2) with hxc | hxc | hxc
      · exact absurd hmax
          (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨hx.1, hxc⟩ (strictMonoOn_f ha₀ ha₁))
      · exact hxc
      · exact absurd hmax
          (NyushiMath.not_isLocalMax_of_strictAntiOn ⟨hxc, hx.2⟩ (strictAntiOn_f ha₀ ha₁))
    · rintro rfl
      exact ⟨⟨hc, hc2⟩, isLocalMax_f_c ha₀ ha₁⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hmin
    rcases lt_trichotomy x √(2 - a ^ 2) with hxc | rfl | hxc
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn ⟨hx.1, hxc⟩ (strictMonoOn_f ha₀ ha₁) hmin
    · exact not_isLocalMin_f_c ha₀ ha₁ hmin
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨hxc, hx.2⟩ (strictAntiOn_f ha₀ ha₁) hmin

/-- √2 a < k < 2 なら，f(x) = k となる x が 0 < x < √(2 - a²) にある（中間値の定理）。 -/
theorem exists_of_lt {a k : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) (hk : k ∈ Set.Ioo (√2 * a) 2) :
    ∃ x ∈ Set.Ioo 0 √(2 - a ^ 2), f a x = k := by
  obtain ⟨hc, -, -⟩ := c_facts ha₀ ha₁
  have := intermediate_value_Ioo hc.le (continuous_f a).continuousOn
  rw [f_zero, f_c ha₀ ha₁] at this
  exact this hk

/-- √(4 - 2a²) < k < 2 なら，f(x) = k となる x が √(2 - a²) < x < √2 にある（中間値の定理）。 -/
theorem exists_of_gt {a k : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2)
    (hk : k ∈ Set.Ioo √(4 - 2 * a ^ 2) 2) : ∃ x ∈ Set.Ioo √(2 - a ^ 2) √2, f a x = k := by
  obtain ⟨-, hc2, -⟩ := c_facts ha₀ ha₁
  have := intermediate_value_Ioo' hc2.le (continuous_f a).continuousOn
  rw [f_sqrt_two, f_c ha₀ ha₁] at this
  exact this hk

/-- √2 a < 2，√(4 - 2a²) < 2。 -/
theorem endpoints_lt_two {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    √2 * a < 2 ∧ √(4 - 2 * a ^ 2) < 2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by nlinarith [Real.sqrt_nonneg 2], ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]
  nlinarith

/-- 増減表と f(0) = √2 a，f(√2) = √(4 - 2a²) より，グラフと y = k の共有点がただ1つ
⇔ k = 2，または √2 a < k ≤ √(4 - 2a²)，または √(4 - 2a²) < k ≤ √2 a。 -/
theorem encard_eq_one_iff {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) (k : ℝ) :
    {x ∈ Set.Ioo 0 √2 | f a x = k}.encard = 1 ↔
      k = 2 ∨ (√2 * a < k ∧ k ≤ √(4 - 2 * a ^ 2)) ∨ (√(4 - 2 * a ^ 2) < k ∧ k ≤ √2 * a) := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  obtain ⟨hu2, hv2⟩ := endpoints_lt_two ha₀ ha₁
  have hm := strictMonoOn_f ha₀ ha₁
  have ha := strictAntiOn_f ha₀ ha₁
  rw [Set.encard_eq_one]
  constructor
  · rintro ⟨x, hS⟩
    have hx : x ∈ {x ∈ Set.Ioo 0 √2 | f a x = k} := hS ▸ rfl
    have huniq : ∀ y ∈ {x ∈ Set.Ioo 0 √2 | f a x = k}, y = x := fun y hy ↦ by
      rw [hS] at hy
      exact hy
    obtain ⟨hx0, rfl⟩ := hx
    rcases lt_trichotomy x √(2 - a ^ 2) with hxc | rfl | hxc
    · -- 共有点が増加の部分にあるとき，減少の部分には共有点がない
      have hk := f_mem_of_lt ha₀ ha₁ ⟨hx0.1, hxc⟩
      refine Or.inr (Or.inl ⟨hk.1, not_lt.1 fun hv ↦ ?_⟩)
      obtain ⟨y, hy, hfy⟩ := exists_of_gt ha₀ ha₁ ⟨hv, hk.2⟩
      have := huniq y ⟨⟨hc.trans hy.1, hy.2⟩, hfy⟩
      linarith [hy.1]
    · exact Or.inl (f_c ha₀ ha₁)
    · -- 共有点が減少の部分にあるとき，増加の部分には共有点がない
      have hk := f_mem_of_gt ha₀ ha₁ ⟨hxc, hx0.2⟩
      refine Or.inr (Or.inr ⟨hk.1, not_lt.1 fun hu ↦ ?_⟩)
      obtain ⟨y, hy, hfy⟩ := exists_of_lt ha₀ ha₁ ⟨hu, hk.2⟩
      have := huniq y ⟨⟨hy.1, hy.2.trans hc2⟩, hfy⟩
      linarith [hy.2]
  · rintro (rfl | ⟨hu, hv⟩ | ⟨hv, hu⟩)
    · -- k = 2 のとき，共有点は x = √(2 - a²) だけ
      refine ⟨√(2 - a ^ 2), Set.ext fun y ↦ ⟨fun ⟨hy, hfy⟩ ↦ ?_, ?_⟩⟩
      · rcases lt_trichotomy y √(2 - a ^ 2) with hyc | hyc | hyc
        · exact absurd hfy (f_mem_of_lt ha₀ ha₁ ⟨hy.1, hyc⟩).2.ne
        · exact hyc
        · exact absurd hfy (f_mem_of_gt ha₀ ha₁ ⟨hyc, hy.2⟩).2.ne
      · rintro rfl
        exact ⟨⟨hc, hc2⟩, f_c ha₀ ha₁⟩
    · -- √2 a < k ≤ √(4 - 2a²) のとき，共有点は増加の部分の1点だけ
      obtain ⟨x, hx, hfx⟩ := exists_of_lt ha₀ ha₁ ⟨hu, hv.trans_lt hv2⟩
      refine ⟨x, Set.ext fun y ↦ ⟨fun ⟨hy, hfy⟩ ↦ ?_, ?_⟩⟩
      · rcases lt_trichotomy y √(2 - a ^ 2) with hyc | hyc | hyc
        · exact hm.injOn ⟨hy.1.le, hyc.le⟩ (Set.Ioo_subset_Icc_self hx) (hfy.trans hfx.symm)
        · rw [hyc, f_c ha₀ ha₁] at hfy
          linarith
        · linarith [(f_mem_of_gt ha₀ ha₁ ⟨hyc, hy.2⟩).1]
      · rintro rfl
        exact ⟨⟨hx.1, hx.2.trans hc2⟩, hfx⟩
    · -- √(4 - 2a²) < k ≤ √2 a のとき，共有点は減少の部分の1点だけ
      obtain ⟨x, hx, hfx⟩ := exists_of_gt ha₀ ha₁ ⟨hv, hu.trans_lt hu2⟩
      refine ⟨x, Set.ext fun y ↦ ⟨fun ⟨hy, hfy⟩ ↦ ?_, ?_⟩⟩
      · rcases lt_trichotomy y √(2 - a ^ 2) with hyc | hyc | hyc
        · linarith [(f_mem_of_lt ha₀ ha₁ ⟨hy.1, hyc⟩).1]
        · rw [hyc, f_c ha₀ ha₁] at hfy
          linarith
        · exact ha.injOn ⟨hyc.le, hy.2.le⟩ (Set.Ioo_subset_Icc_self hx) (hfy.trans hfx.symm)
      · rintro rfl
        exact ⟨⟨hc.trans hx.1, hx.2⟩, hfx⟩

/-- √2 a < √(4 - 2a²) ⇔ a < 1（両辺を2乗して比べる）。 -/
theorem sqrt_two_mul_lt_iff {a : ℝ} (ha₀ : 0 < a) :
    √2 * a < √(4 - 2 * a ^ 2) ↔ a < 1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show √2 * a = √(2 * a ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha₀.le]]
  rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- √(4 - 2a²) < √2 a ⇔ 1 < a（両辺を2乗して比べる）。 -/
theorem sqrt_lt_sqrt_two_mul_iff {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    √(4 - 2 * a ^ 2) < √2 * a ↔ 1 < a := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ha2 : a ^ 2 < 2 := by nlinarith
  rw [show √2 * a = √(2 * a ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha₀.le]]
  rw [Real.sqrt_lt_sqrt_iff (by nlinarith)]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- (2) y = f(x)（0 < x < √2）のグラフと直線 y = k の共有点がただ1つであるのは，
0 < a < 1 のとき √2 a < k ≤ √(4 - 2a²) または k = 2，a = 1 のとき k = 2，
1 < a < √2 のとき √(4 - 2a²) < k ≤ √2 a または k = 2。 -/
theorem part2 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < √2) (k : ℝ) :
    {x ∈ Set.Ioo 0 √2 | f a x = k}.encard = 1 ↔
      (a < 1 ∧ (√2 * a < k ∧ k ≤ √(4 - 2 * a ^ 2) ∨ k = 2)) ∨
      (a = 1 ∧ k = 2) ∨
      (1 < a ∧ (√(4 - 2 * a ^ 2) < k ∧ k ≤ √2 * a ∨ k = 2)) := by
  rw [encard_eq_one_iff ha₀ ha₁ k]
  have hlt := sqrt_two_mul_lt_iff ha₀
  have hgt := sqrt_lt_sqrt_two_mul_iff ha₀ ha₁
  constructor
  · rintro (rfl | ⟨hu, hv⟩ | ⟨hv, hu⟩)
    · rcases lt_trichotomy a 1 with h | h | h
      · exact Or.inl ⟨h, Or.inr rfl⟩
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · exact Or.inr (Or.inr ⟨h, Or.inr rfl⟩)
    · exact Or.inl ⟨hlt.1 (hu.trans_le hv), Or.inl ⟨hu, hv⟩⟩
    · exact Or.inr (Or.inr ⟨hgt.1 (hv.trans_le hu), Or.inl ⟨hv, hu⟩⟩)
  · rintro (⟨-, ⟨hu, hv⟩ | rfl⟩ | ⟨-, rfl⟩ | ⟨-, ⟨hv, hu⟩ | rfl⟩)
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hv, hu⟩)
    · exact Or.inl rfl

namespace Alt.Trigonometric

open Real

/-- √(1 - (y/√2)²) = √(2 - y²)/√2（根号の中を通分する）。 -/
theorem sqrt_one_sub_sq_div (y : ℝ) : √(1 - (y / √2) ^ 2) = √(2 - y ^ 2) / √2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num), show 1 - y ^ 2 / 2 = (2 - y ^ 2) / 2 by ring,
    Real.sqrt_div' _ (by norm_num)]

/-- 0 ≤ y ≤ √2 のとき -1 ≤ y/√2 ≤ 1。 -/
theorem div_sqrt_two_mem {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ √2) :
    -1 ≤ y / √2 ∧ y / √2 ≤ 1 := by
  have hs2 : 0 < √2 := by positivity
  exact ⟨by linarith [div_nonneg hy₀ hs2.le], (div_le_one hs2).2 hy₁⟩

/-- x = √2 sin θ，a = √2 sin α（0 ≤ θ, α ≤ π/2）とおくと，f(x) = 2 sin(θ + α)（三角関数の合成）。 -/
theorem f_eq_two_mul_sin {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) (hx₀ : 0 ≤ x) (hx₁ : x ≤ √2) :
    f a x = 2 * sin (arcsin (x / √2) + arcsin (a / √2)) := by
  obtain ⟨hx, hx'⟩ := div_sqrt_two_mem hx₀ hx₁
  obtain ⟨ha, ha'⟩ := div_sqrt_two_mem ha₀.le ha₁.le
  have hs2 : 0 < √2 := by positivity
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [sin_add, sin_arcsin hx hx', sin_arcsin ha ha', cos_arcsin, cos_arcsin,
    sqrt_one_sub_sq_div, sqrt_one_sub_sq_div]
  unfold f
  field_simp
  rw [h2]
  ring

/-- arcsin(√(2 - a²)/√2) = π/2 - arcsin(a/√2)（x = √(2 - a²) のとき θ + α = π/2）。 -/
theorem arcsin_c {a : ℝ} (ha₀ : 0 < a) :
    arcsin (√(2 - a ^ 2) / √2) = π / 2 - arcsin (a / √2) := by
  have hs2 : 0 < √2 := by positivity
  rw [← sqrt_one_sub_sq_div, ← arccos_eq_arcsin (div_nonneg ha₀.le hs2.le),
    arccos_eq_pi_div_two_sub_arcsin]

/-- f(√(2 - a²)) = 2 sin(π/2) = 2。 -/
theorem f_c {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) : f a √(2 - a ^ 2) = 2 := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  rw [f_eq_two_mul_sin ha₀ ha₁ hc.le hc2.le, arcsin_c ha₀, sub_add_cancel, sin_pi_div_two,
    mul_one]

/-- 0 ≤ x ≤ √(2 - a²) で θ + α は α から π/2 まで増加し，sin も増加するので f は増加する。 -/
theorem strictMonoOn_f {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    StrictMonoOn (f a) (Set.Icc 0 √(2 - a ^ 2)) := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  have hs2 : 0 < √2 := by positivity
  -- θ + α ∈ [-π/2, π/2]
  have hmem : ∀ x ∈ Set.Icc 0 √(2 - a ^ 2),
      arcsin (x / √2) + arcsin (a / √2) ∈ Set.Icc (-(π / 2)) (π / 2) := fun x hx ↦ by
    have h₁ : 0 ≤ arcsin (x / √2) := arcsin_nonneg.2 (div_nonneg hx.1 hs2.le)
    have h₂ : arcsin (x / √2) ≤ arcsin (√(2 - a ^ 2) / √2) :=
      monotone_arcsin (div_le_div_of_nonneg_right hx.2 hs2.le)
    rw [arcsin_c ha₀] at h₂
    constructor <;> linarith [arcsin_nonneg.2 (div_nonneg ha₀.le hs2.le)]
  intro x hx y hy hxy
  have hxy' : arcsin (x / √2) < arcsin (y / √2) := by
    obtain ⟨hx₁, hx₂⟩ := div_sqrt_two_mem hx.1 (hx.2.trans hc2.le)
    obtain ⟨hy₁, hy₂⟩ := div_sqrt_two_mem hy.1 (hy.2.trans hc2.le)
    exact strictMonoOn_arcsin ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ (div_lt_div_of_pos_right hxy hs2)
  rw [f_eq_two_mul_sin ha₀ ha₁ hx.1 (hx.2.trans hc2.le),
    f_eq_two_mul_sin ha₀ ha₁ hy.1 (hy.2.trans hc2.le)]
  exact mul_lt_mul_of_pos_left (strictMonoOn_sin (hmem x hx) (hmem y hy) (by linarith)) two_pos

/-- √(2 - a²) ≤ x ≤ √2 で θ + α は π/2 から π/2 + α まで増加し，sin は減少するので
f は減少する。 -/
theorem strictAntiOn_f {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < √2) :
    StrictAntiOn (f a) (Set.Icc √(2 - a ^ 2) √2) := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  have hs2 : 0 < √2 := by positivity
  -- θ + α - π/2 ∈ [0, π]
  have hmem : ∀ x ∈ Set.Icc √(2 - a ^ 2) √2,
      arcsin (x / √2) + arcsin (a / √2) - π / 2 ∈ Set.Icc 0 π := fun x hx ↦ by
    have h₂ : arcsin (√(2 - a ^ 2) / √2) ≤ arcsin (x / √2) :=
      monotone_arcsin (div_le_div_of_nonneg_right hx.1 hs2.le)
    rw [arcsin_c ha₀] at h₂
    constructor <;> linarith [arcsin_le_pi_div_two (x / √2), arcsin_le_pi_div_two (a / √2),
      pi_pos]
  intro x hx y hy hxy
  have hxy' : arcsin (x / √2) < arcsin (y / √2) := by
    obtain ⟨hx₁, hx₂⟩ := div_sqrt_two_mem (hc.le.trans hx.1) hx.2
    obtain ⟨hy₁, hy₂⟩ := div_sqrt_two_mem (hc.le.trans hy.1) hy.2
    exact strictMonoOn_arcsin ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ (div_lt_div_of_pos_right hxy hs2)
  rw [f_eq_two_mul_sin ha₀ ha₁ (hc.le.trans hx.1) hx.2,
    f_eq_two_mul_sin ha₀ ha₁ (hc.le.trans hy.1) hy.2, ← cos_sub_pi_div_two,
    ← cos_sub_pi_div_two]
  exact mul_lt_mul_of_pos_left (strictAntiOn_cos (hmem x hx) (hmem y hy) (by linarith)) two_pos

/-- (1) 別解（三角関数の合成）：x = √2 sin θ，a = √2 sin α とおくと f(x) = 2 sin(θ + α) で，
θ + α = π/2 となる x = √(2 - a²) で極大値 2 をとり，極小となる x はない。 -/
theorem part1 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < √2) :
    {x ∈ Set.Ioo 0 √2 | IsLocalMax (f a) x} = {√(2 - a ^ 2)} ∧ f a √(2 - a ^ 2) = 2 ∧
      {x ∈ Set.Ioo 0 √2 | IsLocalMin (f a) x} = ∅ := by
  obtain ⟨hc, hc2, -⟩ := c_facts ha₀ ha₁
  have hm := strictMonoOn_f ha₀ ha₁
  have ha := strictAntiOn_f ha₀ ha₁
  refine ⟨?_, f_c ha₀ ha₁, ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hmax⟩
      rcases lt_trichotomy x √(2 - a ^ 2) with hxc | hxc | hxc
      · exact absurd hmax (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨hx.1, hxc⟩ hm)
      · exact hxc
      · exact absurd hmax (NyushiMath.not_isLocalMax_of_strictAntiOn ⟨hxc, hx.2⟩ ha)
    · rintro rfl
      exact ⟨⟨hc, hc2⟩, isLocalMax_of_mono_anti hc hc2
        (hm.monotoneOn.mono Set.Ioc_subset_Icc_self) (ha.antitoneOn.mono Set.Ico_subset_Icc_self)⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hmin
    rcases lt_trichotomy x √(2 - a ^ 2) with hxc | rfl | hxc
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn ⟨hx.1, hxc⟩ hm hmin
    · refine NyushiMath.not_isLocalMin_of_left ?_ hmin
      filter_upwards [Ioo_mem_nhdsLT hc] with y hy
      exact hm ⟨hy.1.le, hy.2.le⟩ ⟨hc.le, le_rfl⟩ hy.2
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨hxc, hx.2⟩ ha hmin

end Alt.Trigonometric

end NyushiMath.YNU.Y2025.LateScience.Problem01
