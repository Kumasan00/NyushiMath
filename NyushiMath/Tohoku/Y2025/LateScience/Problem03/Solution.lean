module

public import Mathlib
import NyushiMath.Lib.Graph

/-!
# 東北大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem03/README.md)

xy 平面の点と ab 平面の点 (a, b) をどちらも `ℝ × ℝ` の点と同一視する。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem03

/-- 放物線 y = (x - a)² - b。 -/
def parabola (a b : ℝ) : Set (ℝ × ℝ) := {X | X.2 = (X.1 - a) ^ 2 - b}

/-- 求める対象：0 ≤ a ≤ 1 を満たし，放物線 y = (x - a)² - b が線分 OP（O(0, 0)，P(1, 1)）
および線分 AB（A(-1, 0)，B(0, 1)）の両方と共有点をもつような (a, b) 全体の集合 E。 -/
def E : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ (parabola p.1 p.2 ∩ segment ℝ (0, 0) (1, 1)).Nonempty ∧
    (parabola p.1 p.2 ∩ segment ℝ (-1, 0) (0, 1)).Nonempty}

/-- 線分 OP 上の点は (t, t)（0 ≤ t ≤ 1）と表せる。 -/
theorem mem_segment_OP {X : ℝ × ℝ} :
    X ∈ segment ℝ (0, 0) (1, 1) ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1, X = (t, t) := by
  -- 線分 OP は直線 y = x の 0 ≤ x ≤ 1 の部分。
  rw [NyushiMath.segment_eq_of_snd_eq (m := 1) (k := 0) (by norm_num) (by norm_num),
    Set.mem_ofPred_eq, Set.uIcc_of_le zero_le_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨X.1, h1, Prod.ext rfl (by linarith)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, by ring⟩

/-- 線分 AB 上の点は (x, x + 1)（-1 ≤ x ≤ 0）と表せる。 -/
theorem mem_segment_AB {X : ℝ × ℝ} :
    X ∈ segment ℝ (-1, 0) (0, 1) ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 0, X = (x, x + 1) := by
  -- 線分 AB は直線 y = x + 1 の -1 ≤ x ≤ 0 の部分。
  rw [NyushiMath.segment_eq_of_snd_eq (m := 1) (k := 1) (by norm_num) (by norm_num),
    Set.mem_ofPred_eq, Set.uIcc_of_le (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨X.1, h1, Prod.ext rfl (by linarith)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, by ring⟩

/-- 放物線が線分 OP と共有点をもつのは，b = (t - a)² - t となる 0 ≤ t ≤ 1 があるときである。 -/
theorem meets_OP_iff (a b : ℝ) :
    (parabola a b ∩ segment ℝ (0, 0) (1, 1)).Nonempty ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, b = (t - a) ^ 2 - t := by
  constructor
  · rintro ⟨X, hX, hs⟩
    obtain ⟨t, ht, rfl⟩ := mem_segment_OP.1 hs
    simp only [parabola, Set.mem_ofPred_eq] at hX
    exact ⟨t, ht, by linarith⟩
  · rintro ⟨t, ht, hb⟩
    refine ⟨(t, t), ?_, mem_segment_OP.2 ⟨t, ht, rfl⟩⟩
    simp only [parabola, Set.mem_ofPred_eq]
    linarith

/-- 放物線が線分 AB と共有点をもつのは，b = (x - a)² - x - 1 となる -1 ≤ x ≤ 0 があるときである。 -/
theorem meets_AB_iff (a b : ℝ) :
    (parabola a b ∩ segment ℝ (-1, 0) (0, 1)).Nonempty ↔
      ∃ x ∈ Set.Icc (-1 : ℝ) 0, b = (x - a) ^ 2 - x - 1 := by
  constructor
  · rintro ⟨X, hX, hs⟩
    obtain ⟨x, hx, rfl⟩ := mem_segment_AB.1 hs
    simp only [parabola, Set.mem_ofPred_eq] at hX
    exact ⟨x, hx, by linarith⟩
  · rintro ⟨x, hx, hb⟩
    refine ⟨(x, x + 1), ?_, mem_segment_AB.2 ⟨x, hx, rfl⟩⟩
    simp only [parabola, Set.mem_ofPred_eq]
    linarith

/-- 0 ≤ a ≤ 1/2 のとき，(t - a)² - t（0 ≤ t ≤ 1）のとりうる値の範囲は -a - 1/4 ≤ b ≤ a²
（軸 t = a + 1/2 が 0 ≤ t ≤ 1 にある）。 -/
theorem range_OP_of_le {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 2) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, b = (t - a) ^ 2 - t) ↔ b ∈ Set.Icc (-a - 1 / 4) (a ^ 2) := by
  constructor
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    constructor
    · nlinarith [sq_nonneg (t - a - 1 / 2)]
    · nlinarith [mul_nonneg h₀ (by linarith : 0 ≤ 2 * a + 1 - t)]
  · rintro ⟨hl, hu⟩
    have hD : 0 ≤ a + 1 / 4 + b := by linarith
    have hs := Real.sq_sqrt hD
    refine ⟨a + 1 / 2 - √(a + 1 / 4 + b), ⟨?_, ?_⟩, by linear_combination -hs⟩
    · have : √(a + 1 / 4 + b) ≤ a + 1 / 2 :=
        (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
      linarith
    · linarith [Real.sqrt_nonneg (a + 1 / 4 + b)]

/-- 1/2 ≤ a のとき，(t - a)² - t（0 ≤ t ≤ 1）のとりうる値の範囲は a² - 2a ≤ b ≤ a²
（軸 t = a + 1/2 が t ≥ 1 にあり，0 ≤ t ≤ 1 で減少）。 -/
theorem range_OP_of_ge {a b : ℝ} (ha : 1 / 2 ≤ a) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, b = (t - a) ^ 2 - t) ↔ b ∈ Set.Icc (a ^ 2 - 2 * a) (a ^ 2) := by
  constructor
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (by linarith : 0 ≤ 2 * a - t)]
    · nlinarith [mul_nonneg h₀ (by linarith : 0 ≤ 2 * a + 1 - t)]
  · rintro ⟨hl, hu⟩
    have hD : 0 ≤ a + 1 / 4 + b := by nlinarith [sq_nonneg (a - 1 / 2)]
    have hs := Real.sq_sqrt hD
    refine ⟨a + 1 / 2 - √(a + 1 / 4 + b), ⟨?_, ?_⟩, by linear_combination -hs⟩
    · have : √(a + 1 / 4 + b) ≤ a + 1 / 2 :=
        (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
      linarith
    · have : a - 1 / 2 ≤ √(a + 1 / 4 + b) := (Real.le_sqrt (by linarith) hD).2 (by nlinarith)
      linarith

/-- 0 ≤ a のとき，(x - a)² - x - 1（-1 ≤ x ≤ 0）のとりうる値の範囲は a² - 1 ≤ b ≤ (a + 1)²
（軸 x = a + 1/2 が x > 0 にあり，-1 ≤ x ≤ 0 で減少）。 -/
theorem range_AB {a b : ℝ} (ha : 0 ≤ a) :
    (∃ x ∈ Set.Icc (-1 : ℝ) 0, b = (x - a) ^ 2 - x - 1) ↔
      b ∈ Set.Icc (a ^ 2 - 1) ((a + 1) ^ 2) := by
  constructor
  · rintro ⟨x, ⟨h₀, h₁⟩, rfl⟩
    constructor
    · nlinarith [mul_nonneg (by linarith : 0 ≤ -x) (by linarith : 0 ≤ 2 * a + 1 - x)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1) (by linarith : 0 ≤ 2 * a + 2 - x)]
  · rintro ⟨hl, hu⟩
    have hD : 0 ≤ a + 5 / 4 + b := by nlinarith
    have hs := Real.sq_sqrt hD
    refine ⟨a + 1 / 2 - √(a + 5 / 4 + b), ⟨?_, ?_⟩, by linear_combination -hs⟩
    · have : √(a + 5 / 4 + b) ≤ a + 3 / 2 :=
        (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
      linarith
    · have : a + 1 / 2 ≤ √(a + 5 / 4 + b) := (Real.le_sqrt (by linarith) hD).2 (by nlinarith)
      linarith

/-- E は，0 ≤ a ≤ 1/2 で -a - 1/4 ≤ b ≤ a² の部分と，1/2 ≤ a ≤ 1 で a² - 1 ≤ b ≤ a² の部分の
和集合（境界を含む）である。 -/
theorem main :
    E = {p | p.1 ∈ Set.Icc 0 (1 / 2) ∧ p.2 ∈ Set.Icc (-p.1 - 1 / 4) (p.1 ^ 2)} ∪
      {p | p.1 ∈ Set.Icc (1 / 2) 1 ∧ p.2 ∈ Set.Icc (p.1 ^ 2 - 1) (p.1 ^ 2)} := by
  ext ⟨a, b⟩
  simp only [E, Set.mem_ofPred_eq, Set.mem_union, meets_OP_iff, meets_AB_iff]
  constructor
  · rintro ⟨⟨ha₀, ha₁⟩, hOP, hAB⟩
    obtain ⟨hl', -⟩ := (range_AB ha₀).1 hAB
    rcases le_total a (1 / 2) with ha | ha
    · obtain ⟨hl, hu⟩ := (range_OP_of_le ha₀ ha).1 hOP
      exact Or.inl ⟨⟨ha₀, ha⟩, hl, hu⟩
    · obtain ⟨-, hu⟩ := (range_OP_of_ge ha).1 hOP
      exact Or.inr ⟨⟨ha, ha₁⟩, hl', hu⟩
  · rintro (⟨⟨ha₀, ha⟩, hl, hu⟩ | ⟨⟨ha, ha₁⟩, hl, hu⟩)
    · refine ⟨⟨ha₀, by linarith⟩, (range_OP_of_le ha₀ ha).2 ⟨hl, hu⟩,
        (range_AB ha₀).2 ⟨?_, by nlinarith⟩⟩
      nlinarith
    · have ha₀ : 0 ≤ a := by linarith
      refine ⟨⟨ha₀, ha₁⟩, (range_OP_of_ge ha).2 ⟨by linarith, hu⟩,
        (range_AB ha₀).2 ⟨hl, by nlinarith⟩⟩

namespace Alt.RootLocation

/-- 端点での値の積が 0 以下なら，h(t) = t² + pt + q = 0 は α ≤ t ≤ β に解をもつ（中間値の定理）。 -/
theorem exists_root_of_mul_nonpos {p q α β : ℝ} (hαβ : α ≤ β)
    (h : (α ^ 2 + p * α + q) * (β ^ 2 + p * β + q) ≤ 0) :
    ∃ t ∈ Set.Icc α β, t ^ 2 + p * t + q = 0 := by
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ 2 + p * t + q) (Set.Icc α β) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 + p * t + q).continuousOn
  rcases mul_nonpos_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact intermediate_value_Icc' hαβ hc ⟨h₂, h₁⟩
  · exact intermediate_value_Icc hαβ hc ⟨h₁, h₂⟩

/-- h(α) ≥ 0，判別式が 0 以上，軸 t = -p/2 が α ≤ t ≤ β にあれば，
h(t) = t² + pt + q = 0 は α ≤ t ≤ β に解をもつ（h(α) ≥ 0 ≥ h(-p/2) と中間値の定理）。 -/
theorem exists_root_of_axis {p q α β : ℝ} (hα : 0 ≤ α ^ 2 + p * α + q)
    (hD : 0 ≤ p ^ 2 - 4 * q) (hα' : 2 * α ≤ -p) (hβ' : -p ≤ 2 * β) :
    ∃ t ∈ Set.Icc α β, t ^ 2 + p * t + q = 0 := by
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ 2 + p * t + q) (Set.Icc α (-p / 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 + p * t + q).continuousOn
  obtain ⟨t, ⟨ht₀, ht₁⟩, ht⟩ :=
    intermediate_value_Icc' (by linarith) hc ⟨by linarith, hα⟩
  exact ⟨t, ⟨ht₀, by linarith⟩, ht⟩

/-- h(t) = t² + pt + q = 0 が α ≤ t ≤ β に解をもつならば，h(α)h(β) ≤ 0 であるか，
h(α) ≥ 0，h(β) ≥ 0，判別式 ≥ 0，軸 t = -p/2 が α ≤ t ≤ β にある。 -/
theorem cond_of_exists_root {p q α β : ℝ} (h : ∃ t ∈ Set.Icc α β, t ^ 2 + p * t + q = 0) :
    (α ^ 2 + p * α + q) * (β ^ 2 + p * β + q) ≤ 0 ∨
      (0 ≤ α ^ 2 + p * α + q ∧ 0 ≤ β ^ 2 + p * β + q ∧ 0 ≤ p ^ 2 - 4 * q ∧
        2 * α ≤ -p ∧ -p ≤ 2 * β) := by
  obtain ⟨t, ⟨ht₀, ht₁⟩, ht⟩ := h
  by_cases hm : (α ^ 2 + p * α + q) * (β ^ 2 + p * β + q) ≤ 0
  · exact Or.inl hm
  right
  push Not at hm
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hm with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · refine ⟨hα.le, hβ.le, by nlinarith [sq_nonneg (2 * t + p)], ?_, ?_⟩
    · by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (by linarith : 0 ≤ t - α) (by linarith : 0 ≤ t + α + p)]
    · by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (by linarith : 0 ≤ β - t) (by linarith : 0 ≤ -(t + β + p))]
  · exfalso
    have hid : (β - α) * (t ^ 2 + p * t + q) = (β - t) * (α ^ 2 + p * α + q) +
        (t - α) * (β ^ 2 + p * β + q) + (β - α) * (t - α) * (t - β) := by ring
    rcases eq_or_lt_of_le ht₀ with rfl | hlt
    · linarith
    · nlinarith [mul_nonneg (by linarith : 0 ≤ β - t) (by linarith : 0 ≤ -(α ^ 2 + p * α + q)),
        mul_nonneg (mul_nonneg (by linarith : 0 ≤ β - α) (by linarith : 0 ≤ t - α))
          (by linarith : 0 ≤ β - t)]

/-- 放物線が線分 OP と共有点をもつのは，h(t) = t² - (2a + 1)t + a² - b について
h(0)h(1) ≤ 0 であるか，h(0) ≥ 0，h(1) ≥ 0，判別式 ≥ 0，軸 t = a + 1/2 が 0 ≤ t ≤ 1 に
あるときである。 -/
theorem meets_OP_iff_cond (a b : ℝ) :
    (parabola a b ∩ segment ℝ (0, 0) (1, 1)).Nonempty ↔
      (a ^ 2 - b) * (a ^ 2 - 2 * a - b) ≤ 0 ∨
        (0 ≤ a ^ 2 - b ∧ 0 ≤ a ^ 2 - 2 * a - b ∧ 0 ≤ 4 * a + 1 + 4 * b ∧
          0 ≤ 2 * a + 1 ∧ 2 * a + 1 ≤ 2) := by
  have hq (t : ℝ) : b = (t - a) ^ 2 - t ↔ t ^ 2 + -(2 * a + 1) * t + (a ^ 2 - b) = 0 := by
    constructor <;> intro h <;> linarith
  rw [meets_OP_iff]
  simp only [hq]
  constructor
  · intro h
    have := cond_of_exists_root h
    ring_nf at this ⊢
    exact this
  · intro h
    rcases h with h | ⟨h₀, -, hD, h₂, h₃⟩
    · exact exists_root_of_mul_nonpos zero_le_one (by ring_nf at h ⊢; exact h)
    · exact exists_root_of_axis (by linarith) (by nlinarith) (by linarith) (by linarith)

/-- 0 ≤ a のとき，放物線が線分 AB と共有点をもつのは，k(x) = x² - (2a + 1)x + a² - 1 - b に
ついて k(-1)k(0) ≤ 0 のときである（軸 x = a + 1/2 > 0 なので，-1 ≤ x ≤ 0 に2解をもつことはない）。 -/
theorem meets_AB_iff_cond {a : ℝ} (b : ℝ) (ha : 0 ≤ a) :
    (parabola a b ∩ segment ℝ (-1, 0) (0, 1)).Nonempty ↔
      ((a + 1) ^ 2 - b) * (a ^ 2 - 1 - b) ≤ 0 := by
  have hq (x : ℝ) :
      b = (x - a) ^ 2 - x - 1 ↔ x ^ 2 + -(2 * a + 1) * x + (a ^ 2 - 1 - b) = 0 := by
    constructor <;> intro h <;> linarith
  rw [meets_AB_iff]
  simp only [hq]
  constructor
  · intro h
    rcases cond_of_exists_root h with h | ⟨-, -, -, -, h₄⟩
    · ring_nf at h ⊢
      exact h
    · linarith
  · intro h
    exact exists_root_of_mul_nonpos (by norm_num) (by ring_nf at h ⊢; exact h)

/-- 別解（解の配置）：E は，0 ≤ a ≤ 1/2 で -a - 1/4 ≤ b ≤ a² の部分と，1/2 ≤ a ≤ 1 で
a² - 1 ≤ b ≤ a² の部分の和集合（境界を含む）である。 -/
theorem main :
    E = {p | p.1 ∈ Set.Icc 0 (1 / 2) ∧ p.2 ∈ Set.Icc (-p.1 - 1 / 4) (p.1 ^ 2)} ∪
      {p | p.1 ∈ Set.Icc (1 / 2) 1 ∧ p.2 ∈ Set.Icc (p.1 ^ 2 - 1) (p.1 ^ 2)} := by
  ext ⟨a, b⟩
  simp only [E, Set.mem_ofPred_eq, Set.mem_union, meets_OP_iff_cond, Set.mem_Icc]
  constructor
  · rintro ⟨⟨ha₀, ha₁⟩, hOP, hAB⟩
    have hAB' := (meets_AB_iff_cond b ha₀).1 hAB
    rcases le_total a (1 / 2) with ha | ha
    · refine Or.inl ⟨⟨ha₀, ha⟩, ?_⟩
      rcases hOP with h | ⟨h₀, h₁, hD, -, -⟩
      · rcases mul_nonpos_iff.1 h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · constructor <;> nlinarith
        · constructor <;> nlinarith
      · constructor <;> linarith
    · refine Or.inr ⟨⟨ha, ha₁⟩, ?_, ?_⟩
      · rcases mul_nonpos_iff.1 hAB' with ⟨-, h₁⟩ | ⟨h₀, h₁⟩
        · linarith
        · nlinarith
      · rcases hOP with h | ⟨h₀, -⟩
        · rcases mul_nonpos_iff.1 h with ⟨h₀, -⟩ | ⟨h₀, h₁⟩
          · linarith
          · nlinarith
        · linarith
  · rintro (⟨⟨ha₀, ha⟩, hl, hu⟩ | ⟨⟨ha, ha₁⟩, hl, hu⟩)
    · refine ⟨⟨ha₀, by linarith⟩, ?_, (meets_AB_iff_cond b ha₀).2 ?_⟩
      · rcases le_total (a ^ 2 - 2 * a) b with hb | hb
        · exact Or.inl (mul_nonpos_iff.2 (Or.inl ⟨by linarith, by linarith⟩))
        · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · exact mul_nonpos_iff.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
    · have ha₀ : 0 ≤ a := by linarith
      refine ⟨⟨ha₀, ha₁⟩, Or.inl (mul_nonpos_iff.2 (Or.inl ⟨by linarith, by nlinarith⟩)),
        (meets_AB_iff_cond b ha₀).2 (mul_nonpos_iff.2 (Or.inl ⟨by nlinarith, by linarith⟩))⟩

end Alt.RootLocation

end NyushiMath.Tohoku.Y2025.LateScience.Problem03
