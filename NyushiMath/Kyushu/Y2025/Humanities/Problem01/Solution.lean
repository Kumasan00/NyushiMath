module

public import Mathlib

/-!
# 九州大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Humanities.Problem01

/-- 曲線 y = x³ + x² - x - 1 の式。 -/
def f (x : ℝ) : ℝ := x ^ 3 + x ^ 2 - x - 1

/-- 曲線 y = x² の式。 -/
def g (x : ℝ) : ℝ := x ^ 2

/-- 曲線 y = h(x) の x = t における接線：点 (t, h(t)) を通り，傾きが微分係数 h'(t) の直線。 -/
noncomputable def tangent (h : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv h t * (X.1 - t) + h t}

/-- 直線 l の条件：2曲線 y = x³ + x² - x - 1，y = x² の両方に接する。 -/
def IsCommonTangent (l : Set (ℝ × ℝ)) : Prop :=
  (∃ a, l = tangent f a) ∧ ∃ b, l = tangent g b

/-- f'(x) = 3x² + 2x - 1。 -/
theorem deriv_f (a : ℝ) : deriv f a = 3 * a ^ 2 + 2 * a - 1 := by
  have : HasDerivAt f (3 * a ^ 2 + 2 * a - 1) a := by
    have := (((hasDerivAt_pow 3 a).add (hasDerivAt_pow 2 a)).sub (hasDerivAt_id a)).sub_const 1
    convert this using 1
    · ext x; simp [f]
    · simp
  exact this.deriv

/-- g'(x) = 2x。 -/
theorem deriv_g (b : ℝ) : deriv g b = 2 * b := by
  have : HasDerivAt g (2 * b) b := by
    convert hasDerivAt_pow 2 b using 1
    · ext x; simp [g]
    · simp
  exact this.deriv

/-- y = x³ + x² - x - 1 の x = a における接線は y = (3a² + 2a - 1)x - 2a³ - a² - 1。 -/
theorem tangent_f (a : ℝ) :
    tangent f a = {X | X.2 = (3 * a ^ 2 + 2 * a - 1) * X.1 + (-2 * a ^ 3 - a ^ 2 - 1)} := by
  ext X
  simp only [tangent, deriv_f, f, Set.mem_ofPred_eq]
  constructor <;> intro h <;> rw [h] <;> ring

/-- y = x² の x = b における接線は y = 2bx - b²。 -/
theorem tangent_g (b : ℝ) : tangent g b = {X | X.2 = 2 * b * X.1 + -b ^ 2} := by
  ext X
  simp only [tangent, deriv_g, g, Set.mem_ofPred_eq]
  constructor <;> intro h <;> rw [h] <;> ring

/-- 2直線 y = m₁x + c₁，y = m₂x + c₂ が一致するのは，傾きと y 切片がともに等しいときに限る。 -/
theorem line_eq_iff {m₁ c₁ m₂ c₂ : ℝ} :
    {X : ℝ × ℝ | X.2 = m₁ * X.1 + c₁} = {X | X.2 = m₂ * X.1 + c₂} ↔ m₁ = m₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have h₀ : ((0 : ℝ), c₁) ∈ {X : ℝ × ℝ | X.2 = m₂ * X.1 + c₂} := by
      rw [← h]; simp
    have h₁ : ((1 : ℝ), m₁ + c₁) ∈ {X : ℝ × ℝ | X.2 = m₂ * X.1 + c₂} := by
      rw [← h]; simp
    simp only [Set.mem_ofPred_eq] at h₀ h₁
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- 接点の x 座標 a が満たす方程式 9a⁴ + 4a³ - 6a² - 4a - 3 = 0 の実数解は a = ±1。 -/
theorem eq_one_or_eq_neg_one {a : ℝ} (h : 9 * a ^ 4 + 4 * a ^ 3 - 6 * a ^ 2 - 4 * a - 3 = 0) :
    a = 1 ∨ a = -1 := by
  have hfac : (a - 1) * (a + 1) * (9 * a ^ 2 + 4 * a + 3) = 0 := by linear_combination h
  have hpos : 9 * a ^ 2 + 4 * a + 3 ≠ 0 := by nlinarith [sq_nonneg (9 * a + 2)]
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; linarith
    · right; linarith
  · exact absurd h hpos

/-- 2つの曲線の両方に接する直線は，y = 0 と y = 4x - 4 の2本である。 -/
theorem main (l : Set (ℝ × ℝ)) :
    IsCommonTangent l ↔ l = {X | X.2 = 0} ∨ l = {X | X.2 = 4 * X.1 - 4} := by
  have hzero : ({X | X.2 = 0} : Set (ℝ × ℝ)) = {X | X.2 = 0 * X.1 + 0} := by
    ext X; simp
  have hfour : ({X | X.2 = 4 * X.1 - 4} : Set (ℝ × ℝ)) = {X | X.2 = 4 * X.1 + -4} := by
    ext X; simp [sub_eq_add_neg]
  rw [hzero, hfour]
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    rw [tangent_f, tangent_g, line_eq_iff] at hb
    obtain ⟨h₁, h₂⟩ := hb
    -- 傾きの式から 2b = 3a² + 2a - 1，y 切片の式に代入して a の4次方程式を得る
    have hq : 9 * a ^ 4 + 4 * a ^ 3 - 6 * a ^ 2 - 4 * a - 3 = 0 := by
      linear_combination (3 * a ^ 2 + 2 * a - 1 + 2 * b) * h₁ + 4 * h₂
    rw [tangent_f]
    rcases eq_one_or_eq_neg_one hq with rfl | rfl
    · right; norm_num
    · left; norm_num
  · rintro (rfl | rfl)
    · -- x = -1 で y = x³ + x² - x - 1 に，x = 0 で y = x² に接する
      refine ⟨⟨-1, ?_⟩, 0, ?_⟩
      · rw [tangent_f]; norm_num
      · rw [tangent_g]; norm_num
    · -- x = 1 で y = x³ + x² - x - 1 に，x = 2 で y = x² に接する
      refine ⟨⟨1, ?_⟩, 2, ?_⟩
      · rw [tangent_f]; norm_num
      · rw [tangent_g]; norm_num

namespace Alt.Discriminant

/-- 直線 y = mx + n が y = x² に接する（ある点での接線になる）のは，x² = mx + n すなわち
x² - mx - n = 0 が重解をもつとき，つまり判別式 m² + 4n = 0 のときに限る。 -/
theorem exists_tangent_g_iff (m n : ℝ) :
    (∃ b, {X : ℝ × ℝ | X.2 = m * X.1 + n} = tangent g b) ↔ m ^ 2 + 4 * n = 0 := by
  simp only [tangent_g, line_eq_iff]
  constructor
  · rintro ⟨b, h₁, h₂⟩
    rw [h₁, h₂]
    ring
  · intro h
    refine ⟨m / 2, by ring, ?_⟩
    linear_combination h / 4

/-- x = t における接線 y = (3t² + 2t - 1)x - 2t³ - t² - 1 について，x² - (3t² + 2t - 1)x
+ 2t³ + t² + 1 = 0 の判別式は D = 9t⁴ + 4t³ - 6t² - 4t - 3。 -/
theorem discrim_eq (t : ℝ) :
    (3 * t ^ 2 + 2 * t - 1) ^ 2 + 4 * (-2 * t ^ 3 - t ^ 2 - 1) =
      9 * t ^ 4 + 4 * t ^ 3 - 6 * t ^ 2 - 4 * t - 3 := by
  ring

/-- 別解（判別式）：2つの曲線の両方に接する直線は，y = 0 と y = 4x - 4 の2本である。 -/
theorem main (l : Set (ℝ × ℝ)) :
    IsCommonTangent l ↔ l = {X | X.2 = 0} ∨ l = {X | X.2 = 4 * X.1 - 4} := by
  have hzero : ({X | X.2 = 0} : Set (ℝ × ℝ)) = {X | X.2 = 0 * X.1 + 0} := by
    ext X; simp
  have hfour : ({X | X.2 = 4 * X.1 - 4} : Set (ℝ × ℝ)) = {X | X.2 = 4 * X.1 + -4} := by
    ext X; simp [sub_eq_add_neg]
  rw [hzero, hfour]
  constructor
  · rintro ⟨⟨t, rfl⟩, hg⟩
    rw [tangent_f] at hg ⊢
    -- x² = (3t² + 2t - 1)x - 2t³ - t² - 1 が重解をもつので D = 0
    have hD := (exists_tangent_g_iff _ _).1 hg
    rw [discrim_eq] at hD
    rcases eq_one_or_eq_neg_one hD with rfl | rfl
    · right; norm_num
    · left; norm_num
  · rintro (rfl | rfl)
    · -- x = -1 で y = x³ + x² - x - 1 に接し，x² = 0 の判別式は 0
      refine ⟨⟨-1, ?_⟩, ?_⟩
      · rw [tangent_f]; norm_num
      · exact (exists_tangent_g_iff 0 0).2 (by norm_num)
    · -- x = 1 で y = x³ + x² - x - 1 に接し，x² = 4x - 4 の判別式は 0
      refine ⟨⟨1, ?_⟩, ?_⟩
      · rw [tangent_f]; norm_num
      · exact (exists_tangent_g_iff 4 (-4)).2 (by norm_num)

end Alt.Discriminant

end NyushiMath.Kyushu.Y2025.Humanities.Problem01
