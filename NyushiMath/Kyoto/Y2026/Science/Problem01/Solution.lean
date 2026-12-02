module

public import Mathlib
import NyushiMath.Lib.IntermediateValue

/-!
# 京都大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem01/README.md)

実数の組 (a, k) を `ℝ × ℝ` の点 (a, k) と同一視して図示する。
y = f(x) は関数のグラフなので，y = k との共有点は f(x) = k をみたす x と1対1に対応する。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem01

/-- f(x) = 1 / (x² (log(a/x))²)（0 < x < 1 で考える）。 -/
noncomputable def f (a x : ℝ) : ℝ := 1 / (x ^ 2 * Real.log (a / x) ^ 2)

/-- 条件：a > 1，y = f(x)（0 < x < 1）と y = k のグラフの共有点がちょうど2個。 -/
def Cond (a k : ℝ) : Prop := 1 < a ∧ {x | x ∈ Set.Ioo 0 1 ∧ f a x = k}.ncard = 2

/-- g(x) = x log(a/x) とおくと f(x) = 1/g(x)²。 -/
theorem f_eq (a x : ℝ) : f a x = 1 / (x * Real.log (a / x)) ^ 2 := by
  unfold f
  ring

/-- g(x) = x log(a/x) = x log a - x log x（x = 0 でも両辺 0）。 -/
theorem mul_log_div_eq {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    x * Real.log (a / x) = x * Real.log a - x * Real.log x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.log_div ha hx]
    ring

/-- g(x) = x log(a/x) は（x = 0 で 0 とみて）連続。 -/
theorem continuous_g {a : ℝ} (ha : a ≠ 0) : Continuous fun x ↦ x * Real.log (a / x) := by
  simp_rw [mul_log_div_eq ha]
  exact (continuous_id.mul continuous_const).sub Real.continuous_mul_log

/-- 0 < x < 1，a > 1 のとき g(x) = x log(a/x) > 0。 -/
theorem g_pos {a x : ℝ} (ha : 1 < a) (hx : x ∈ Set.Ioo 0 1) : 0 < x * Real.log (a / x) := by
  refine mul_pos hx.1 (Real.log_pos ?_)
  rw [one_lt_div hx.1]
  linarith [hx.2]

/-- g'(x) = log(a/e) - log x（x > 0）。 -/
theorem hasDerivAt_g {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun x ↦ x * Real.log (a / x)) (Real.log (a / Real.exp 1) - Real.log x) x := by
  simp_rw [mul_log_div_eq ha.ne']
  have := ((hasDerivAt_id x).mul_const (Real.log a)).sub (Real.hasDerivAt_mul_log hx.ne')
  have h' : Real.log (a / Real.exp 1) - Real.log x = 1 * Real.log a - (Real.log x + 1) := by
    rw [Real.log_div ha.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [h']
  exact this

/-- 0 ≤ x ≤ a/e で g は単調増加。 -/
theorem g_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun x ↦ x * Real.log (a / x)) (Set.Icc 0 (a / Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_g ha.ne').continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_g ha hx.1).deriv, sub_pos]
  exact Real.log_lt_log hx.1 hx.2

/-- x ≥ a/e で g は単調減少。 -/
theorem g_strictAntiOn {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun x ↦ x * Real.log (a / x)) (Set.Ici (a / Real.exp 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_g ha.ne').continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := lt_trans (div_pos ha (Real.exp_pos 1)) hx
  rw [(hasDerivAt_g ha hx0).deriv, sub_neg]
  exact Real.log_lt_log (div_pos ha (Real.exp_pos 1)) hx

/-- g(a/e) = a/e（極大値）。 -/
theorem g_a_div_e {a : ℝ} (ha : 0 < a) :
    (a / Real.exp 1) * Real.log (a / (a / Real.exp 1)) = a / Real.exp 1 := by
  rw [div_div_cancel₀ ha.ne', Real.log_exp, mul_one]

/-- 0 < x, y < 1 で f(x) = f(y) ならば g(x) = g(y)。 -/
theorem g_eq_of_f_eq {a x y : ℝ} (ha : 1 < a) (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (h : f a x = f a y) : x * Real.log (a / x) = y * Real.log (a / y) := by
  rw [f_eq, f_eq, one_div, one_div, inv_inj] at h
  exact (pow_left_inj₀ (g_pos ha hx).le (g_pos ha hy).le two_ne_zero).1 h

/-- (i) a ≥ e のとき，f は 0 < x < 1 で単調なので共有点はちょうど2個にならない。 -/
theorem ncard_ne_two_of_exp_le {a k : ℝ} (ha : 1 < a) (hae : Real.exp 1 ≤ a) :
    {x | x ∈ Set.Ioo 0 1 ∧ f a x = k}.ncard ≠ 2 := by
  intro h
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.1 h
  have hx : x ∈ {x | x ∈ Set.Ioo 0 1 ∧ f a x = k} := hs ▸ Or.inl rfl
  have hy : y ∈ {x | x ∈ Set.Ioo 0 1 ∧ f a x = k} := hs ▸ Or.inr rfl
  have h1 : 1 ≤ a / Real.exp 1 := (one_le_div (Real.exp_pos 1)).2 hae
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc 0 (a / Real.exp 1) :=
    fun z hz ↦ ⟨hz.1.le, hz.2.le.trans h1⟩
  exact hxy ((g_strictMonoOn (by linarith)).injOn (hsub hx.1) (hsub hy.1)
    (g_eq_of_f_eq ha hx.1 hy.1 (hx.2.trans hy.2.symm)))

/-- (ii) 1 < a < e で共有点が2個あれば，g(x) = 1/√k が log a < 1/√k < a/e をみたし，
(e/a)² < k < 1/(log a)²。 -/
theorem bounds_of_ncard_eq_two {a k : ℝ} (ha : 1 < a)
    (h : {x | x ∈ Set.Ioo 0 1 ∧ f a x = k}.ncard = 2) :
    (Real.exp 1 / a) ^ 2 < k ∧ k < 1 / Real.log a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have he0 := Real.exp_pos 1
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.1 h
  have hx : x ∈ {x | x ∈ Set.Ioo 0 1 ∧ f a x = k} := hs ▸ Or.inl rfl
  have hy : y ∈ {x | x ∈ Set.Ioo 0 1 ∧ f a x = k} := hs ▸ Or.inr rfl
  -- x < y としてよい
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm (by rw [hs, Set.pair_comm]) hy hx
      (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  have hgxy := g_eq_of_f_eq ha hx.1 hy.1 (hx.2.trans hy.2.symm)
  -- y > a/e（さもなくば g の単射性に反する）
  have hy' : a / Real.exp 1 < y := by
    by_contra hle
    push Not at hle
    exact hxy ((g_strictMonoOn ha0).injOn ⟨hx.1.1.le, hlt.le.trans hle⟩ ⟨hy.1.1.le, hle⟩ hgxy)
  set c := y * Real.log (a / y) with hc
  have hk : k = 1 / c ^ 2 := by rw [← hy.2, f_eq]
  -- log a = g(1) < c < g(a/e) = a/e
  have hc1 : c < a / Real.exp 1 := by
    have := (g_strictAntiOn ha0) le_rfl hy'.le hy'
    simp only at this
    rwa [g_a_div_e ha0] at this
  have hc2 : Real.log a < c := by
    have := (g_strictAntiOn ha0) hy'.le (hy'.le.trans hy.1.2.le) hy.1.2
    simpa using this
  have hla : 0 < Real.log a := Real.log_pos ha
  have hcpos : 0 < c := hla.trans hc2
  rw [hk]
  constructor
  · rw [show (Real.exp 1 / a) ^ 2 = 1 / (a / Real.exp 1) ^ 2 by field_simp]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hc1 (by linarith) two_ne_zero)
  · exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hc2 hla.le two_ne_zero)

/-- (ii) 1 < a < e，(e/a)² < k < 1/(log a)² のとき，c = 1/√k は log a < c < a/e をみたし，
g(x) = c は 0 < x < a/e と a/e < x < 1 にちょうど1つずつ解をもつ。 -/
theorem ncard_eq_two {a k : ℝ} (ha : 1 < a) (hae : a < Real.exp 1)
    (hk1 : (Real.exp 1 / a) ^ 2 < k) (hk2 : k < 1 / Real.log a ^ 2) :
    {x | x ∈ Set.Ioo 0 1 ∧ f a x = k}.ncard = 2 := by
  have ha0 : 0 < a := by linarith
  have he0 := Real.exp_pos 1
  have hla : 0 < Real.log a := Real.log_pos ha
  have hk0 : 0 < k := lt_of_le_of_lt (by positivity) hk1
  have hae1 : a / Real.exp 1 < 1 := (div_lt_one he0).2 hae
  have hsk : 0 < √k := Real.sqrt_pos.2 hk0
  set c := 1 / √k with hc
  have hkc : k = 1 / c ^ 2 := by
    rw [hc, div_pow, Real.sq_sqrt hk0.le]
    simp
  -- log a < c < a/e
  have hc1 : c < a / Real.exp 1 := by
    rw [hc, ← one_div_div (Real.exp 1) a]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    exact (Real.lt_sqrt (by positivity)).2 hk1
  have hc2 : Real.log a < c := by
    rw [hc, ← one_div_one_div (Real.log a)]
    refine one_div_lt_one_div_of_lt hsk ?_
    rw [Real.sqrt_lt' (by positivity), div_pow, one_pow]
    exact hk2
  have hcpos : 0 < c := hla.trans hc2
  -- g は [0, a/e] で増加，[a/e, 1] で減少し，g(0) = 0 < c < a/e = g(a/e)，g(1) = log a < c
  -- なので，中間値の定理と単調性より g(x) = c は各区間にただ1つずつ解 x₁, x₂ をもつ
  have hg0 : (0 : ℝ) * Real.log (a / 0) = 0 := zero_mul _
  have hg1 : (1 : ℝ) * Real.log (a / 1) = Real.log a := by simp
  have hge := g_a_div_e ha0
  obtain ⟨x₁, hx₁⟩ := NyushiMath.existsUnique_eq_of_strictMonoOn (c := c) (by positivity)
    (continuous_g ha0.ne').continuousOn (g_strictMonoOn ha0)
    (by rw [hg0]; exact hcpos.le) (by rw [hge]; exact hc1.le)
  obtain ⟨x₂, hx₂⟩ := NyushiMath.existsUnique_eq_of_strictAntiOn (c := c) hae1.le
    (continuous_g ha0.ne').continuousOn ((g_strictAntiOn ha0).mono Set.Icc_subset_Ici_self)
    (by rw [hge]; exact hc1.le) (by rw [hg1]; exact hc2.le)
  obtain ⟨⟨h₁0, h₁e⟩, hgx₁⟩ := (hx₁ x₁).2 rfl
  obtain ⟨⟨h₂e, h₂1⟩, hgx₂⟩ := (hx₂ x₂).2 rfl
  -- 端点では g ≠ c なので，x₁ ∈ (0, a/e)，x₂ ∈ (a/e, 1)
  have hx₁0 : 0 < x₁ := h₁0.lt_of_ne (by rintro rfl; linarith)
  have hx₁e : x₁ < a / Real.exp 1 := h₁e.lt_of_ne (by rintro rfl; linarith)
  have hx₂e : a / Real.exp 1 < x₂ := h₂e.lt_of_ne (by rintro rfl; linarith)
  have hx₂1 : x₂ < 1 := h₂1.lt_of_ne (by rintro rfl; linarith)
  have hx₁' : x₁ ∈ Set.Ioo 0 1 := ⟨hx₁0, hx₁e.trans hae1⟩
  have hx₂' : x₂ ∈ Set.Ioo 0 1 := ⟨lt_trans (by positivity) hx₂e, hx₂1⟩
  have hfx₁ : f a x₁ = k := by rw [f_eq, hgx₁, hkc]
  have hfx₂ : f a x₂ = k := by rw [f_eq, hgx₂, hkc]
  have hs : {x | x ∈ Set.Ioo 0 1 ∧ f a x = k} = {x₁, x₂} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hfx⟩
      have hgx := (g_eq_of_f_eq ha hx hx₁' (hfx.trans hfx₁.symm)).trans hgx₁
      rcases le_total x (a / Real.exp 1) with hle | hle
      · exact Or.inl ((hx₁ x).1 ⟨⟨hx.1.le, hle⟩, hgx⟩)
      · exact Or.inr ((hx₂ x).1 ⟨⟨hle, hx.2.le⟩, hgx⟩)
    · rintro (rfl | rfl)
      · exact ⟨hx₁', hfx₁⟩
      · exact ⟨hx₂', hfx₂⟩
  rw [hs, Set.ncard_pair (hx₁e.trans hx₂e).ne]

/-- 共有点がちょうど2個となる (a, k) の集合は，1 < a < e かつ (e/a)² < k < 1/(log a)² の部分である。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} =
      {p | 1 < p.1 ∧ p.1 < Real.exp 1 ∧
        (Real.exp 1 / p.1) ^ 2 < p.2 ∧ p.2 < 1 / Real.log p.1 ^ 2} := by
  ext ⟨a, k⟩
  simp only [Set.mem_ofPred_eq, Cond]
  constructor
  · rintro ⟨ha, h⟩
    have hae : a < Real.exp 1 := by
      by_contra hle
      exact ncard_ne_two_of_exp_le ha (not_lt.1 hle) h
    exact ⟨ha, hae, bounds_of_ncard_eq_two ha h⟩
  · rintro ⟨ha, hae, hk1, hk2⟩
    exact ⟨ha, ncard_eq_two ha hae hk1 hk2⟩

end NyushiMath.Kyoto.Y2026.Science.Problem01
