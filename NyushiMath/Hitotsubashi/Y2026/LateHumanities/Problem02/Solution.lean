module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem02

/-- 実数 x についての命題「x² - 2x - a ≤ 0 ⇒ x² - 2ax - 1 ≥ 0」が真。 -/
def Cond (a : ℝ) : Prop :=
  ∀ x : ℝ, x ^ 2 - 2 * x - a ≤ 0 → 0 ≤ x ^ 2 - 2 * a * x - 1

/-- 命題が真なら a ≤ 0：前件は (x - 1)² ≤ a + 1 で，a ≥ -1 なので x = 1 は前件を満たす。
後件に代入して -2a ≥ 0。 -/
theorem nonpos_of_cond {a : ℝ} (ha : -1 ≤ a) (h : Cond a) : a ≤ 0 := by
  have := h 1 (by linarith)
  linarith

/-- t = √(a + 1)（a ≥ -1）とおくと，前件 x² - 2x - a ≤ 0 の解は 1 - t ≤ x ≤ 1 + t。 -/
theorem antecedent_iff {a x : ℝ} (ha : -1 ≤ a) :
    x ^ 2 - 2 * x - a ≤ 0 ↔ 1 - √(a + 1) ≤ x ∧ x ≤ 1 + √(a + 1) := by
  have h0 : 0 ≤ a + 1 := by linarith
  have hsq := Real.sq_sqrt h0
  have hnn := Real.sqrt_nonneg (a + 1)
  have key : x ^ 2 - 2 * x - a = (x - 1) ^ 2 - √(a + 1) ^ 2 := by rw [hsq]; ring
  rw [key, sub_nonpos]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' h hnn
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact sq_le_sq' (by linarith) (by linarith)

/-- -1 ≤ a ≤ 0 のとき，t = √(a + 1) は t ≤ 1 を満たす（t² = a + 1 ≤ 1）。 -/
theorem sqrt_le_one {a : ℝ} (ha : -1 ≤ a) (ha0 : a ≤ 0) : √(a + 1) ≤ 1 := by
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ a + 1)
  have hnn := Real.sqrt_nonneg (a + 1)
  nlinarith

/-- -1 ≤ a ≤ 0 のとき，g(x) = x² - 2ax - 1 = (x - a)² - a² - 1 は x ≥ 1 - t（≥ 0 ≥ a）で
増加するので，前件の区間では g(x) ≥ g(1 - t)。 -/
theorem g_left_le {a x : ℝ} (ha : -1 ≤ a) (ha0 : a ≤ 0) (hx : 1 - √(a + 1) ≤ x) :
    (1 - √(a + 1)) ^ 2 - 2 * a * (1 - √(a + 1)) - 1 ≤ x ^ 2 - 2 * a * x - 1 := by
  have ht := sqrt_le_one ha ha0
  have h1 : 0 ≤ 1 - √(a + 1) - a := by linarith
  have h2 : 0 ≤ x - (1 - √(a + 1)) := by linarith
  nlinarith [mul_nonneg h2 (by linarith : 0 ≤ x + (1 - √(a + 1)) - 2 * a)]

/-- -1 ≤ a ≤ 0 のとき，命題が真 ⟺ g(1 - t) ≥ 0（g は前件の区間で増加し，左端 1 - t も区間に属する）。 -/
theorem cond_iff_left {a : ℝ} (ha : -1 ≤ a) (ha0 : a ≤ 0) :
    Cond a ↔ 0 ≤ (1 - √(a + 1)) ^ 2 - 2 * a * (1 - √(a + 1)) - 1 := by
  constructor
  · intro h
    apply h
    rw [antecedent_iff ha]
    constructor
    · exact le_rfl
    · linarith [Real.sqrt_nonneg (a + 1)]
  · intro h x hx
    rw [antecedent_iff ha] at hx
    exact h.trans (g_left_le ha ha0 hx.1)

/-- a = t² - 1 を代入すると g(1 - t) = 2t³ - t² - 4t + 2 = (2t - 1)(t² - 2)。 -/
theorem g_left_eq {a : ℝ} (ha : -1 ≤ a) :
    (1 - √(a + 1)) ^ 2 - 2 * a * (1 - √(a + 1)) - 1 =
      (2 * √(a + 1) - 1) * (√(a + 1) ^ 2 - 2) := by
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ a + 1)
  linear_combination 2 * (1 - √(a + 1)) * hsq

/-- 0 ≤ t ≤ 1 では t² - 2 < 0 なので，(2t - 1)(t² - 2) ≥ 0 ⟺ t ≤ 1/2。 -/
theorem factor_nonneg_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (2 * t - 1) * (t ^ 2 - 2) ↔ t ≤ 1 / 2 := by
  have hneg : t ^ 2 - 2 < 0 := by nlinarith
  constructor
  · intro h
    by_contra! ht
    nlinarith
  · intro h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hneg.le

/-- t = √(a + 1) ≤ 1/2 ⟺ a ≤ -3/4。 -/
theorem sqrt_le_half_iff {a : ℝ} (ha : -1 ≤ a) : √(a + 1) ≤ 1 / 2 ↔ a ≤ -3 / 4 := by
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ a + 1)
  have hnn := Real.sqrt_nonneg (a + 1)
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- 命題が真となる a（a ≥ -1）の値の範囲は -1 ≤ a ≤ -3/4。 -/
theorem main (a : ℝ) (ha : -1 ≤ a) : Cond a ↔ a ∈ Set.Icc (-1) (-3 / 4) := by
  constructor
  · intro h
    have ha0 := nonpos_of_cond ha h
    have h' := (cond_iff_left ha ha0).1 h
    rw [g_left_eq ha, factor_nonneg_iff (Real.sqrt_nonneg _) (sqrt_le_one ha ha0)] at h'
    exact ⟨ha, (sqrt_le_half_iff ha).1 h'⟩
  · rintro ⟨-, h⟩
    have ha0 : a ≤ 0 := by linarith
    rw [cond_iff_left ha ha0, g_left_eq ha,
      factor_nonneg_iff (Real.sqrt_nonneg _) (sqrt_le_one ha ha0)]
    exact (sqrt_le_half_iff ha).2 h

namespace Alt.Counterexample

/-- 命題が真なら a ≤ -3/4：a > -3/4 とすると x = 1/2 は x² - 2x - a = -3/4 - a ≤ 0 を満たすが，
x² - 2ax - 1 = -3/4 - a < 0 となり反例になる。 -/
theorem le_of_cond {a : ℝ} (h : Cond a) : a ≤ -3 / 4 := by
  by_contra! hlt
  have := h (1 / 2) (by linarith)
  linarith

/-- a ≤ -3/4 のとき，x² - 2x - a ≤ 0 を満たす x は (x - 1/2)(x - 3/2) ≤ 0 より x ≥ 1/2。 -/
theorem half_le_of_le {a x : ℝ} (ha : a ≤ -3 / 4) (hx : x ^ 2 - 2 * x - a ≤ 0) :
    1 / 2 ≤ x := by
  nlinarith

/-- a ≤ -3/4 のとき命題は真：x ≥ 1/2 より
x² - 2ax - 1 ≥ x² + (3/2)x - 1 = (x + 2)(x - 1/2) ≥ 0。 -/
theorem cond_of_le {a : ℝ} (ha : a ≤ -3 / 4) : Cond a := by
  intro x hx
  have hx' := half_le_of_le ha hx
  nlinarith

/-- 別解（反例）：命題が真となる a（a ≥ -1）の値の範囲は -1 ≤ a ≤ -3/4。 -/
theorem main (a : ℝ) (ha : -1 ≤ a) : Cond a ↔ a ∈ Set.Icc (-1) (-3 / 4) :=
  ⟨fun h => ⟨ha, le_of_cond h⟩, fun h => cond_of_le h.2⟩

end Alt.Counterexample

namespace Alt.SetInclusion

/-- 後件 x² - 2ax - 1 ≥ 0 の解は x ≤ a - √(a² + 1) または x ≥ a + √(a² + 1)
（x² - 2ax - 1 = (x - a)² - (√(a² + 1))²）。 -/
theorem consequent_iff {a x : ℝ} :
    0 ≤ x ^ 2 - 2 * a * x - 1 ↔ x ≤ a - √(a ^ 2 + 1) ∨ a + √(a ^ 2 + 1) ≤ x := by
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + 1)
  have hnn := Real.sqrt_nonneg (a ^ 2 + 1)
  have key : x ^ 2 - 2 * a * x - 1 = (x - a) ^ 2 - √(a ^ 2 + 1) ^ 2 := by rw [hsq]; ring
  rw [key, sub_nonneg, sq_le_sq, abs_of_nonneg hnn, le_abs]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- 後件の解の端点について a - √(a² + 1) < 0 < a + √(a² + 1)（x = 0 は後件を満たさない）。 -/
theorem sub_sqrt_neg_and_add_sqrt_pos (a : ℝ) :
    a - √(a ^ 2 + 1) < 0 ∧ 0 < a + √(a ^ 2 + 1) := by
  have h0 : ¬ (0 ≤ (0 : ℝ) ^ 2 - 2 * a * 0 - 1) := by norm_num
  rw [consequent_iff] at h0
  push Not at h0
  exact h0

/-- 前件の解 P = [1 - t, 1 + t] が後件の解 Q に含まれる ⟺ 1 - t ≥ a + √(a² + 1)
（t = √(a + 1)）。P は正の数 1 を含む区間で，Q は 0 を含まないので，P は Q の左側
（-∞, a - √(a² + 1)] には収まらない。 -/
theorem cond_iff_endpoint {a : ℝ} (ha : -1 ≤ a) :
    Cond a ↔ a + √(a ^ 2 + 1) ≤ 1 - √(a + 1) := by
  obtain ⟨hl, hr⟩ := sub_sqrt_neg_and_add_sqrt_pos a
  have hnn := Real.sqrt_nonneg (a + 1)
  constructor
  · intro h
    have hleft := h (1 - √(a + 1)) ((antecedent_iff ha).2 ⟨le_rfl, by linarith⟩)
    rcases consequent_iff.1 hleft with h1 | h1
    · -- 左端が Q の左側にあると，0 ∈ P だが 0 ∉ Q
      have h0 := h 0 ((antecedent_iff ha).2 ⟨by linarith, by linarith⟩)
      rcases consequent_iff.1 h0 with h2 | h2 <;> linarith
    · exact h1
  · intro h x hx
    rw [antecedent_iff ha] at hx
    exact consequent_iff.2 (Or.inr (h.trans hx.1))

/-- a = t² - 1（t = √(a + 1)）を代入すると，1 - t ≥ a + √(a² + 1) は
2 - t - t² ≥ √(t⁴ - 2t² + 2) になる。 -/
theorem endpoint_iff {a : ℝ} (ha : -1 ≤ a) :
    a + √(a ^ 2 + 1) ≤ 1 - √(a + 1) ↔
      √(√(a + 1) ^ 4 - 2 * √(a + 1) ^ 2 + 2) ≤ 2 - √(a + 1) - √(a + 1) ^ 2 := by
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ a + 1)
  have e : a ^ 2 + 1 = √(a + 1) ^ 4 - 2 * √(a + 1) ^ 2 + 2 := by
    have : √(a + 1) ^ 4 = (√(a + 1) ^ 2) ^ 2 := by ring
    rw [this, hsq]; ring
  rw [e]
  constructor <;> intro h <;> linarith

/-- t ≥ 0 で 2 - t - t² = (1 - t)(t + 2) ≥ 0 なら t ≤ 1。 -/
theorem le_one_of_nonneg {t : ℝ} (ht : 0 ≤ t) (h : 0 ≤ 2 - t - t ^ 2) : t ≤ 1 := by
  nlinarith

/-- 平方の差は (2 - t - t²)² - (t⁴ - 2t² + 2) = (2t - 1)(t² - 2)。 -/
theorem sq_sub_eq (t : ℝ) :
    (2 - t - t ^ 2) ^ 2 - (t ^ 4 - 2 * t ^ 2 + 2) = (2 * t - 1) * (t ^ 2 - 2) := by
  ring

/-- t ≥ 0 のとき，2 - t - t² ≥ √(t⁴ - 2t² + 2) ⟺ t ≤ 1/2：右辺 ≥ 0 から 0 ≤ t ≤ 1 で，
この範囲で平方すると (2t - 1)(t² - 2) ≥ 0。 -/
theorem sqrt_le_iff {t : ℝ} (ht : 0 ≤ t) :
    √(t ^ 4 - 2 * t ^ 2 + 2) ≤ 2 - t - t ^ 2 ↔ t ≤ 1 / 2 := by
  rw [Real.sqrt_le_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have ht1 := le_one_of_nonneg ht h0
    rw [← factor_nonneg_iff ht ht1, ← sq_sub_eq]
    linarith
  · intro h
    have ht1 : t ≤ 1 := by linarith
    have h0 : 0 ≤ 2 - t - t ^ 2 := by nlinarith
    have h1 := (factor_nonneg_iff ht ht1).2 h
    rw [← sq_sub_eq] at h1
    exact ⟨h0, by linarith⟩

/-- 別解（解集合の包含）：命題が真となる a（a ≥ -1）の値の範囲は -1 ≤ a ≤ -3/4。 -/
theorem main (a : ℝ) (ha : -1 ≤ a) : Cond a ↔ a ∈ Set.Icc (-1) (-3 / 4) := by
  rw [cond_iff_endpoint ha, endpoint_iff ha, sqrt_le_iff (Real.sqrt_nonneg _),
    sqrt_le_half_iff ha]
  exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩

end Alt.SetInclusion

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem02
