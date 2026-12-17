module

public import Mathlib

/-!
# 北海道大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem03

open Set

/-- 直線 ℓ：(1 + 7a)x + (7 - a)y + 5a - 5 = 0。 -/
def ℓ (a : ℝ) : Set (ℝ × ℝ) := {p | (1 + 7 * a) * p.1 + (7 - a) * p.2 + 5 * a - 5 = 0}

/-- ℓ の式を a について整理すると a(7x - y + 5) + (x + 7y - 5) = 0。 -/
theorem mem_ℓ_iff (a : ℝ) (p : ℝ × ℝ) :
    p ∈ ℓ a ↔ a * (7 * p.1 - p.2 + 5) + (p.1 + 7 * p.2 - 5) = 0 := by
  change (1 + 7 * a) * p.1 + (7 - a) * p.2 + 5 * a - 5 = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- a によらず a·u + v = 0 が成り立つのは，係数 u と定数項 v がともに 0 のとき。 -/
theorem forall_mul_add_eq_zero_iff (u v : ℝ) : (∀ a : ℝ, a * u + v = 0) ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ a
    ring

/-- 7x - y + 5 = 0 かつ x + 7y - 5 = 0 を解くと (x, y) = (-3/5, 4/5)。 -/
theorem eq_A_iff (p : ℝ × ℝ) :
    7 * p.1 - p.2 + 5 = 0 ∧ p.1 + 7 * p.2 - 5 = 0 ↔ p = (-3 / 5, 4 / 5) := by
  obtain ⟨x, y⟩ := p
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num

/-- (1) a の値によらず ℓ が通る点はただ1つで，A(-3/5, 4/5)。 -/
theorem part1 : {p : ℝ × ℝ | ∀ a : ℝ, p ∈ ℓ a} = {(-3 / 5, 4 / 5)} := by
  ext p
  simp only [mem_ofPred_eq, mem_ℓ_iff, forall_mul_add_eq_zero_iff, eq_A_iff, mem_singleton_iff]

/-- (2) の対象：a が a > 0 の範囲で変化するとき，直線 ℓ が通過する領域 D。 -/
def D : Set (ℝ × ℝ) := ⋃ a ∈ Ioi (0 : ℝ), ℓ a

/-- 点 p が D に属するのは，a(7x - y + 5) + (x + 7y - 5) = 0 を満たす a が a > 0 の範囲に
存在するとき。 -/
theorem mem_D_iff (p : ℝ × ℝ) :
    p ∈ D ↔ ∃ a > 0, a * (7 * p.1 - p.2 + 5) + (p.1 + 7 * p.2 - 5) = 0 := by
  simp only [D, mem_iUnion, mem_Ioi, mem_ℓ_iff, exists_prop]

/-- u = 0 のとき，a·u + v = 0 を満たす a > 0 が存在するのは v = 0 のとき。 -/
theorem exists_pos_iff_of_eq_zero {u v : ℝ} (hu : u = 0) :
    (∃ a > 0, a * u + v = 0) ↔ v = 0 := by
  subst hu
  constructor
  · rintro ⟨a, -, h⟩
    linarith
  · intro hv
    exact ⟨1, one_pos, by rw [hv]; ring⟩

/-- u ≠ 0 のとき，a·u + v = 0 から a = -v/u と決まり，これが正となるのは uv < 0 のとき。 -/
theorem exists_pos_iff_of_ne_zero {u v : ℝ} (hu : u ≠ 0) :
    (∃ a > 0, a * u + v = 0) ↔ u * v < 0 := by
  constructor
  · rintro ⟨a, ha, h⟩
    have hv : v = -(a * u) := by linarith
    rw [hv]
    nlinarith [mul_pos ha (mul_self_pos.2 hu)]
  · intro h
    refine ⟨-v / u, ?_, ?_⟩
    · have : -v / u = -(u * v) / (u * u) := by field_simp
      rw [this]
      exact div_pos (neg_pos.2 h) (mul_self_pos.2 hu)
    · field_simp
      ring

/-- (7x - y + 5)(x + 7y - 5) < 0 は，2直線 y = 7x + 5，y = (5 - x)/7 の両方より上か両方より
下にあること。 -/
theorem mul_neg_iff_region (p : ℝ × ℝ) :
    (7 * p.1 - p.2 + 5) * (p.1 + 7 * p.2 - 5) < 0 ↔
      (7 * p.1 + 5 < p.2 ∧ (5 - p.1) / 7 < p.2) ∨ (p.2 < 7 * p.1 + 5 ∧ p.2 < (5 - p.1) / 7) := by
  rw [_root_.mul_neg_iff]
  have e₁ : (5 - p.1) / 7 < p.2 ↔ 0 < p.1 + 7 * p.2 - 5 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 7)]
    constructor <;> intro h <;> linarith
  have e₂ : p.2 < (5 - p.1) / 7 ↔ p.1 + 7 * p.2 - 5 < 0 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
    constructor <;> intro h <;> linarith
  rw [e₁, e₂]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inr ⟨by linarith, h₂⟩
    · exact Or.inl ⟨by linarith, h₂⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inr ⟨by linarith, h₂⟩
    · exact Or.inl ⟨by linarith, h₂⟩

/-- (2) D は，2直線 y = 7x + 5，y = (5 - x)/7 の両方より上の部分と両方より下の部分（境界を
含まない）に，2直線の交点 A(-3/5, 4/5) を加えたもの。 -/
theorem part2 :
    D = {p | 7 * p.1 + 5 < p.2 ∧ (5 - p.1) / 7 < p.2} ∪
      {p | p.2 < 7 * p.1 + 5 ∧ p.2 < (5 - p.1) / 7} ∪ {(-3 / 5, 4 / 5)} := by
  ext p
  simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, mem_D_iff]
  rw [← mul_neg_iff_region, ← eq_A_iff]
  by_cases hu : 7 * p.1 - p.2 + 5 = 0
  · -- 7x - y + 5 = 0 のとき：x + 7y - 5 = 0，すなわち p = A
    rw [exists_pos_iff_of_eq_zero hu, hu, zero_mul]
    simp
  · -- 7x - y + 5 ≠ 0 のとき：(7x - y + 5)(x + 7y - 5) < 0
    rw [exists_pos_iff_of_ne_zero hu]
    simp [hu]

namespace Alt.Slope

/-- A を原点に移すと（X = x + 3/5，Y = y - 4/5），ℓ は (1 + 7a)X + (7 - a)Y = 0。 -/
theorem mem_ℓ_iff_shift (a : ℝ) (p : ℝ × ℝ) :
    p ∈ ℓ a ↔ (1 + 7 * a) * (p.1 + 3 / 5) + (7 - a) * (p.2 - 4 / 5) = 0 := by
  change (1 + 7 * a) * p.1 + (7 - a) * p.2 + 5 * a - 5 = 0 ↔ _
  constructor <;> intro h <;> linarith

/-- a = 7 のとき，ℓ は A を通る鉛直線 x = -3/5。 -/
theorem mem_ℓ_seven (p : ℝ × ℝ) : p ∈ ℓ 7 ↔ p.1 + 3 / 5 = 0 := by
  rw [mem_ℓ_iff_shift]
  constructor <;> intro h <;> linarith

/-- a ≠ 7 のとき，ℓ は A を通る傾き m = (7a + 1)/(a - 7) の直線。 -/
theorem mem_ℓ_iff_slope {a : ℝ} (ha : a ≠ 7) (p : ℝ × ℝ) :
    p ∈ ℓ a ↔ p.2 - 4 / 5 = (7 * a + 1) / (a - 7) * (p.1 + 3 / 5) := by
  have ha' : a - 7 ≠ 0 := sub_ne_zero.2 ha
  rw [mem_ℓ_iff_shift, div_mul_eq_mul_div, eq_div_iff ha']
  constructor <;> intro h <;> linarith

/-- 傾き m = (7a + 1)/(a - 7) は，0 < a < 7 で m < -1/7 の範囲を，a > 7 で m > 7 の範囲を
くまなく動く。 -/
theorem slope_image :
    {m : ℝ | ∃ a > 0, a ≠ 7 ∧ m = (7 * a + 1) / (a - 7)} = Iio (-1 / 7) ∪ Ioi 7 := by
  ext m
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
  constructor
  · rintro ⟨a, ha, ha7, rfl⟩
    rcases lt_or_gt_of_ne ha7 with h | h
    · left
      rw [div_lt_iff_of_neg (by linarith)]
      linarith
    · right
      rw [lt_div_iff₀ (by linarith)]
      linarith
  · intro hm
    -- m = (7a + 1)/(a - 7) を a について解くと a = (7m + 1)/(m - 7)
    have hm7 : m - 7 ≠ 0 := by rcases hm with hm | hm <;> intro h <;> linarith
    refine ⟨(7 * m + 1) / (m - 7), ?_, ?_, ?_⟩
    · rcases hm with hm | hm
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    · intro h
      rw [div_eq_iff hm7] at h
      linarith
    · have hd : (7 * m + 1) / (m - 7) - 7 = 50 / (m - 7) := by
        field_simp
        ring
      rw [hd, eq_div_iff (div_ne_zero (by norm_num) hm7)]
      field_simp
      ring

/-- x ≠ -3/5 の点 p について，2直線 y = 7x + 5，y = (5 - x)/7 の両方より上か両方より下に
あるのは，A と p を結ぶ直線の傾きが -1/7 より小さいか 7 より大きいとき。 -/
theorem mem_region_iff_slope (p : ℝ × ℝ) (hX : p.1 + 3 / 5 ≠ 0) :
    ((7 * p.1 + 5 < p.2 ∧ (5 - p.1) / 7 < p.2) ∨ (p.2 < 7 * p.1 + 5 ∧ p.2 < (5 - p.1) / 7)) ↔
      (p.2 - 4 / 5) / (p.1 + 3 / 5) < -1 / 7 ∨ 7 < (p.2 - 4 / 5) / (p.1 + 3 / 5) := by
  set X := p.1 + 3 / 5
  set m := (p.2 - 4 / 5) / X
  have hY : p.2 - 4 / 5 = m * X := by simp only [m]; field_simp
  have hX2 : 0 < X * X := mul_self_pos.2 hX
  -- (7x - y + 5)(x + 7y - 5) = (7 - m)(1 + 7m)X²
  have hprod : (7 * p.1 - p.2 + 5) * (p.1 + 7 * p.2 - 5) = (7 - m) * (1 + 7 * m) * (X * X) := by
    have h1 : 7 * p.1 - p.2 + 5 = (7 - m) * X := by simp only [X] at hY ⊢; linarith
    have h2 : p.1 + 7 * p.2 - 5 = (1 + 7 * m) * X := by simp only [X] at hY ⊢; linarith
    rw [h1, h2]
    ring
  rw [← mul_neg_iff_region, hprod, ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hX2, neg_pos]
  constructor
  · intro h
    by_contra hm
    push Not at hm
    nlinarith [hm.1, hm.2]
  · rintro (h | h) <;> nlinarith

/-- (2) 別解（傾きの範囲）：D は，2直線 y = 7x + 5，y = (5 - x)/7 の両方より上の部分と両方より
下の部分（境界を含まない）に，2直線の交点 A(-3/5, 4/5) を加えたもの。 -/
theorem part2 :
    D = {p | 7 * p.1 + 5 < p.2 ∧ (5 - p.1) / 7 < p.2} ∪
      {p | p.2 < 7 * p.1 + 5 ∧ p.2 < (5 - p.1) / 7} ∪ {(-3 / 5, 4 / 5)} := by
  ext p
  simp only [mem_union, mem_ofPred_eq, mem_singleton_iff]
  by_cases hX : p.1 + 3 / 5 = 0
  · -- x = -3/5 のとき：a = 7 の直線上にあり，右辺にも属する
    have hp : p ∈ D := mem_biUnion (x := 7) (by norm_num : (7 : ℝ) ∈ Ioi 0) ((mem_ℓ_seven p).2 hX)
    have hx : p.1 = -3 / 5 := by linarith
    simp only [hp, true_iff]
    rcases lt_trichotomy p.2 (4 / 5) with h | h | h
    · left; right; constructor <;> linarith
    · right; ext <;> simp [hx, h]
    · left; left; constructor <;> linarith
  · -- x ≠ -3/5 のとき：A と p を結ぶ直線の傾きが a > 0，a ≠ 7 の ℓ の傾きになるか
    have hA : p ≠ (-3 / 5, 4 / 5) := by
      rintro rfl
      norm_num at hX
    simp only [hA, or_false]
    rw [mem_region_iff_slope p hX, ← mem_Iio, ← mem_Ioi, ← mem_union, ← slope_image]
    simp only [D, mem_iUnion, mem_Ioi, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, hp⟩
      have ha7 : a ≠ 7 := by
        rintro rfl
        exact hX ((mem_ℓ_seven p).1 hp)
      refine ⟨a, ha, ha7, ?_⟩
      rw [mem_ℓ_iff_slope ha7, ← div_eq_iff hX] at hp
      exact hp
    · rintro ⟨a, ha, ha7, hm⟩
      refine ⟨a, ha, ?_⟩
      rw [mem_ℓ_iff_slope ha7, ← div_eq_iff hX]
      exact hm

end Alt.Slope

end NyushiMath.Hokkaido.Y2026.LateScience.Problem03
