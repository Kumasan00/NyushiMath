module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第5問 [I]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem05I/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05I

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 図形 C：x² + y² - 1 - t(4x + 2y - 10) = 0 で表される点全体。 -/
def C (t : ℝ) : Set Plane :=
  {p | p 0 ^ 2 + p 1 ^ 2 - 1 - t * (4 * p 0 + 2 * p 1 - 10) = 0}

/-- 条件：C が半径 1 以上 4 以下の円となる（ある中心 c と 1 ≤ r ≤ 4 について，
C が中心 c，半径 r の円に一致する）。 -/
def Admissible (t : ℝ) : Prop :=
  ∃ c : Plane, ∃ r : ℝ, 1 ≤ r ∧ r ≤ 4 ∧ C t = Metric.sphere c r

/-- 問いの対象：条件を満たすように t が動くとき，C が通過してできる領域。 -/
def region : Set Plane := ⋃ (t : ℝ) (_ : Admissible t), C t

/-- r ≥ 0 のとき，点 p が中心 c，半径 r の円上にある条件は
(x - c₁)² + (y - c₂)² = r²（p = (x, y)，c = (c₁, c₂)）。 -/
theorem mem_sphere_iff {c p : Plane} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- C の方程式は (x - 2t)² + (y - t)² = 5t² - 10t + 1 と書ける。 -/
theorem C_eq (t : ℝ) :
    C t = {p | (p 0 - 2 * t) ^ 2 + (p 1 - t) ^ 2 = 5 * t ^ 2 - 10 * t + 1} := by
  ext p
  simp only [C, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- C が半径 1 以上 4 以下の円となる条件は 1² ≤ 5t² - 10t + 1 ≤ 4²。 -/
theorem admissible_iff_sq (t : ℝ) :
    Admissible t ↔ 1 ^ 2 ≤ 5 * t ^ 2 - 10 * t + 1 ∧ 5 * t ^ 2 - 10 * t + 1 ≤ 4 ^ 2 := by
  constructor
  · rintro ⟨c, r, h₁, h₄, hC⟩
    set a := c 0
    set b := c 1
    rw [C_eq] at hC
    have hmem (x y : ℝ) (h : (x - a) ^ 2 + (y - b) ^ 2 = r ^ 2) :
        (x - 2 * t) ^ 2 + (y - t) ^ 2 = 5 * t ^ 2 - 10 * t + 1 := by
      have : !₂[x, y] ∈ Metric.sphere c r := (mem_sphere_iff (by linarith)).2 h
      rw [← hC] at this
      exact this
    have e₁ := hmem (a + r) b (by ring)
    have e₂ := hmem (a - r) b (by ring)
    have e₃ := hmem a (b + r) (by ring)
    have e₄ := hmem a (b - r) (by ring)
    have ha : r * (a - 2 * t) = 0 := by linarith
    have hb : r * (b - t) = 0 := by linarith
    have ha' : a = 2 * t := by
      have := (mul_eq_zero.1 ha).resolve_left (by linarith)
      linarith
    have hb' : b = t := by
      have := (mul_eq_zero.1 hb).resolve_left (by linarith)
      linarith
    rw [ha', hb'] at e₃
    have hr : r ^ 2 = 5 * t ^ 2 - 10 * t + 1 := by linarith
    rw [← hr]
    constructor <;> nlinarith
  · rintro ⟨h₁, h₄⟩
    have hD : 0 ≤ 5 * t ^ 2 - 10 * t + 1 := by nlinarith
    refine ⟨!₂[2 * t, t], Real.sqrt (5 * t ^ 2 - 10 * t + 1), ?_, ?_, ?_⟩
    · calc (1 : ℝ) = Real.sqrt (1 ^ 2) := by simp
        _ ≤ _ := Real.sqrt_le_sqrt h₁
    · calc Real.sqrt (5 * t ^ 2 - 10 * t + 1) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt h₄
        _ = 4 := Real.sqrt_sq (by norm_num)
    · ext p
      rw [C_eq, Set.mem_ofPred_eq, mem_sphere_iff (Real.sqrt_nonneg _), Real.sq_sqrt hD]
      simp

/-- 1² ≤ 5t² - 10t + 1 ≤ 4² を解くと，-1 ≤ t ≤ 0 または 2 ≤ t ≤ 3。 -/
theorem admissible_iff (t : ℝ) :
    Admissible t ↔ t ∈ Set.Icc (-1) 0 ∨ t ∈ Set.Icc 2 3 := by
  rw [admissible_iff_sq]
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨h₁, h₄⟩
    have hl : 0 ≤ 5 * t * (t - 2) := by nlinarith
    have hu : 5 * (t + 1) * (t - 3) ≤ 0 := by nlinarith
    rcases le_or_gt t 0 with ht | ht
    · left
      exact ⟨by nlinarith, ht⟩
    · right
      have h2 : 2 ≤ t := by nlinarith
      exact ⟨h2, by nlinarith⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> constructor <;> nlinarith

/-- (s - a)(s - b) ≤ 0，a ≤ b ならば a ≤ s ≤ b。 -/
theorem mem_Icc_of_mul_nonpos {a b s : ℝ} (hab : a ≤ b) (h : (s - a) * (s - b) ≤ 0) :
    s ∈ Set.Icc a b := by
  constructor <;> by_contra hs <;> push Not at hs
  · nlinarith [mul_pos (sub_pos.2 hs) (by linarith : 0 < b - s)]
  · nlinarith [mul_pos (by linarith : 0 < s - a) (sub_pos.2 hs)]

/-- t の 1 次式 f(t) = u - tv について，方程式 f(t) = 0 が a ≤ t ≤ b に実数解をもつことは
f(a)f(b) ≤ 0 と同値。 -/
theorem exists_root_iff {a b u v : ℝ} (hab : a ≤ b) :
    (∃ t ∈ Set.Icc a b, u - t * v = 0) ↔ (u - a * v) * (u - b * v) ≤ 0 := by
  constructor
  · rintro ⟨t, ⟨ha, hb⟩, ht⟩
    have hu : u = t * v := by linarith
    rw [hu]
    have : (t * v - a * v) * (t * v - b * v) = v ^ 2 * ((t - a) * (t - b)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  · intro h
    rcases eq_or_ne v 0 with hv | hv
    · subst hv
      have : u = 0 := by nlinarith
      exact ⟨a, ⟨le_rfl, hab⟩, by simp [this]⟩
    · refine ⟨u / v, mem_Icc_of_mul_nonpos hab ?_, by field_simp; ring⟩
      have hv2 : 0 < v ^ 2 := by positivity
      have : (u - a * v) * (u - b * v) = v ^ 2 * ((u / v - a) * (u / v - b)) := by
        field_simp
      rw [this] at h
      by_contra h'
      push Not at h'
      linarith [mul_pos hv2 h']

/-- 円 x² + y² = 1 の周および内部は，円 (x + 2)² + (y + 1)² = 16 の内部に含まれる。 -/
theorem lt_of_unit_disk {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : (x + 2) ^ 2 + (y + 1) ^ 2 < 16 := by
  nlinarith [sq_nonneg (2 * x - 4 * y), sq_nonneg (4 * x + 2 * y + 10)]

/-- f(-1)f(0) ≤ 0 は，(x + 2)² + (y + 1)² ≤ 4² かつ x² + y² ≥ 1² と同値
（(x + 2)² + (y + 1)² ≥ 4² かつ x² + y² ≤ 1² を満たす点はない）。 -/
theorem left_iff (x y : ℝ) :
    (x ^ 2 + y ^ 2 - 1 - (-1) * (4 * x + 2 * y - 10)) *
        (x ^ 2 + y ^ 2 - 1 - 0 * (4 * x + 2 * y - 10)) ≤ 0 ↔
      (x + 2) ^ 2 + (y + 1) ^ 2 ≤ 16 ∧ 1 ≤ x ^ 2 + y ^ 2 := by
  have e : x ^ 2 + y ^ 2 - 1 - (-1) * (4 * x + 2 * y - 10) = (x + 2) ^ 2 + (y + 1) ^ 2 - 16 := by
    ring
  rw [e, zero_mul, sub_zero]
  constructor
  · intro h
    rcases le_or_gt 1 (x ^ 2 + y ^ 2) with h₀ | h₀
    · refine ⟨?_, h₀⟩
      by_contra h₁
      push Not at h₁
      rcases h₀.lt_or_eq with h₀ | h₀
      · nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 h₀)]
      · linarith [lt_of_unit_disk h₀.ge]
    · have := lt_of_unit_disk h₀.le
      nlinarith [mul_pos (by linarith : 0 < 16 - ((x + 2) ^ 2 + (y + 1) ^ 2)) (sub_pos.2 h₀)]
  · rintro ⟨h₁, h₀⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- 円 (x - 4)² + (y - 2)² = 1 の周および内部は，円 (x - 6)² + (y - 3)² = 16 の内部に含まれる。 -/
theorem lt_of_unit_disk' {x y : ℝ} (h : (x - 4) ^ 2 + (y - 2) ^ 2 ≤ 1) :
    (x - 6) ^ 2 + (y - 3) ^ 2 < 16 := by
  have := lt_of_unit_disk (x := x - 4) (y := y - 2) h
  nlinarith [this]

/-- f(2)f(3) ≤ 0 は，(x - 6)² + (y - 3)² ≤ 4² かつ (x - 4)² + (y - 2)² ≥ 1² と同値
（(x - 6)² + (y - 3)² ≥ 4² かつ (x - 4)² + (y - 2)² ≤ 1² を満たす点はない）。 -/
theorem right_iff (x y : ℝ) :
    (x ^ 2 + y ^ 2 - 1 - 2 * (4 * x + 2 * y - 10)) *
        (x ^ 2 + y ^ 2 - 1 - 3 * (4 * x + 2 * y - 10)) ≤ 0 ↔
      (x - 6) ^ 2 + (y - 3) ^ 2 ≤ 16 ∧ 1 ≤ (x - 4) ^ 2 + (y - 2) ^ 2 := by
  have e₂ : x ^ 2 + y ^ 2 - 1 - 2 * (4 * x + 2 * y - 10) = (x - 4) ^ 2 + (y - 2) ^ 2 - 1 := by
    ring
  have e₃ : x ^ 2 + y ^ 2 - 1 - 3 * (4 * x + 2 * y - 10) = (x - 6) ^ 2 + (y - 3) ^ 2 - 16 := by
    ring
  rw [e₂, e₃]
  constructor
  · intro h
    rcases le_or_gt 1 ((x - 4) ^ 2 + (y - 2) ^ 2) with h₀ | h₀
    · refine ⟨?_, h₀⟩
      by_contra h₁
      push Not at h₁
      rcases h₀.lt_or_eq with h₀ | h₀
      · nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 h₀)]
      · linarith [lt_of_unit_disk' h₀.ge]
    · have := lt_of_unit_disk' h₀.le
      nlinarith [mul_pos (by linarith : 0 < 16 - ((x - 6) ^ 2 + (y - 3) ^ 2)) (sub_pos.2 h₀)]
  · rintro ⟨h₁, h₀⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- 通過領域は，円 (x + 2)² + (y + 1)² = 16 の周および内部から円 x² + y² = 1 の内部を除いた部分と，
円 (x - 6)² + (y - 3)² = 16 の周および内部から円 (x - 4)² + (y - 2)² = 1 の内部を除いた部分を
合わせたもの。 -/
theorem main :
    region =
      {p | (p 0 + 2) ^ 2 + (p 1 + 1) ^ 2 ≤ 16 ∧ 1 ≤ p 0 ^ 2 + p 1 ^ 2} ∪
        {p | (p 0 - 6) ^ 2 + (p 1 - 3) ^ 2 ≤ 16 ∧ 1 ≤ (p 0 - 4) ^ 2 + (p 1 - 2) ^ 2} := by
  ext p
  set x := p 0
  set y := p 1
  have key : p ∈ region ↔
      (∃ t ∈ Set.Icc (-1 : ℝ) 0, x ^ 2 + y ^ 2 - 1 - t * (4 * x + 2 * y - 10) = 0) ∨
        (∃ t ∈ Set.Icc (2 : ℝ) 3, x ^ 2 + y ^ 2 - 1 - t * (4 * x + 2 * y - 10) = 0) := by
    simp only [region, Set.mem_iUnion, admissible_iff, C, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨t, ht | ht, h⟩
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr ⟨t, ht, h⟩
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, Or.inl ht, h⟩
      · exact ⟨t, Or.inr ht, h⟩
  rw [key, exists_root_iff (by norm_num), exists_root_iff (by norm_num), left_iff, right_iff]
  rfl

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05I
