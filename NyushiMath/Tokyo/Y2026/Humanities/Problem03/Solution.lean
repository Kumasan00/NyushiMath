module

public import Mathlib

/-!
# 東京大学 2026年度入試 文科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Humanities.Problem03

open Set

/-- f(x) = (a/8)(x - 1)² + 2/a - 3。 -/
noncomputable def f (a x : ℝ) : ℝ := a / 8 * (x - 1) ^ 2 + 2 / a - 3

/-- 関数 g。問題文の定義どおりであることは `g_spec` で示す。
（実装では，x を含む区間 [2n, 2n + 2) の n として ⌊x/2⌋ をとる。） -/
noncomputable def g (x : ℝ) : ℝ :=
  let n := ⌊x / 2⌋
  if x < 2 * n + 1 then x - 2 * n else -x + 2 * n + 2

/-! ### g の性質 -/

/-- 2n ≤ x ≤ 2n + 1 では g(x) = x - 2n（右端 x = 2n + 1 でも値は一致する）。 -/
theorem g_of_rise (n : ℤ) {x : ℝ} (h₁ : 2 * n ≤ x) (h₂ : x ≤ 2 * n + 1) : g x = x - 2 * n := by
  rcases h₂.lt_or_eq with h₂ | rfl
  · have hn : ⌊x / 2⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    simp only [g, hn, h₂, ↓reduceIte]
  · have hn : ⌊(2 * n + 1 : ℝ) / 2⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    simp only [g, hn, lt_irrefl, ↓reduceIte]
    ring

/-- 2n + 1 ≤ x ≤ 2n + 2 では g(x) = -x + 2n + 2（右端 x = 2n + 2 でも値は一致する）。 -/
theorem g_of_fall (n : ℤ) {x : ℝ} (h₁ : 2 * n + 1 ≤ x) (h₂ : x ≤ 2 * n + 2) :
    g x = -x + 2 * n + 2 := by
  rcases h₂.lt_or_eq with h₂ | rfl
  · have hn : ⌊x / 2⌋ = n := by rw [Int.floor_eq_iff]; constructor <;> linarith
    simp only [g, hn, not_lt.2 h₁, ↓reduceIte]
  · rw [g_of_rise (n + 1) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring

/-- g は問題文の定義を満たす：整数 n に対し，2n ≤ x < 2n + 1 で g(x) = x - 2n，
2n + 1 ≤ x < 2n + 2 で g(x) = -x + 2n + 2。 -/
theorem g_spec (n : ℤ) (x : ℝ) :
    (2 * n ≤ x ∧ x < 2 * n + 1 → g x = x - 2 * n) ∧
      (2 * n + 1 ≤ x ∧ x < 2 * n + 2 → g x = -x + 2 * n + 2) :=
  ⟨fun h ↦ g_of_rise n h.1 h.2.le, fun h ↦ g_of_fall n h.1 h.2.le⟩

/-- g(x) ≤ 1。 -/
theorem g_le_one (x : ℝ) : g x ≤ 1 := by
  have h₁ := Int.floor_le (x / 2)
  have h₂ := Int.lt_floor_add_one (x / 2)
  simp only [g]
  split_ifs <;> linarith

/-! ### (1) -/

/-- f(x) - (x - 4) = (a/8)(x - 1 - 4/a)²。直線 y = x - 4 は y = f(x) の接線。 -/
theorem f_sub_line (a x : ℝ) (ha : a ≠ 0) : f a x - (x - 4) = a / 8 * (x - 1 - 4 / a) ^ 2 := by
  unfold f
  field_simp
  ring

/-- (1) x ≥ 4 において f(x) > g(x)。 -/
theorem part1 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) (x : ℝ) (hx : 4 ≤ x) : g x < f a x := by
  have key := f_sub_line a x ha₀.ne'
  have h4a : 4 < 4 / a := by rw [lt_div_iff₀ ha₀]; linarith
  rcases le_or_gt x 5 with h5 | h5
  · -- 4 ≤ x ≤ 5 では g(x) = x - 4 < f(x)（接点 x = 1 + 4/a は 5 より右）
    rw [g_of_rise 2 (by push_cast; linarith) (by push_cast; linarith)]
    have ht : x - 1 - 4 / a < 0 := by linarith
    push_cast
    nlinarith [mul_pos_of_neg_of_neg ht ht]
  · -- x > 5 では g(x) ≤ 1 < x - 4 ≤ f(x)
    nlinarith [g_le_one x, sq_nonneg (x - 1 - 4 / a)]

/-! ### (2) -/

/-- f(x) - f(y) = (a/8)(x - y)(x + y - 2)。区間ごとの単調性はここから従う。 -/
theorem f_sub_f (a x y : ℝ) : f a x - f a y = a / 8 * (x - y) * (x + y - 2) := by
  unfold f
  ring

/-- f(3) - 1 = (a - (4 - 2√3))(a - (4 + 2√3))/(2a)。 -/
theorem f_three_sub_one (a : ℝ) (ha : a ≠ 0) :
    f a 3 - 1 = (a - (4 - 2 * √3)) * (a - (4 + 2 * √3)) / (2 * a) := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  unfold f
  field_simp
  linear_combination 32 * h3

/-- 区間 [l, r] で連続かつ狭義単調減少な関数 h が h(l) ≥ 0 ≥ h(r) を満たせば，
[l, r] における h の零点はただ1つ。 -/
theorem existsUnique_zero {h : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r) (hc : ContinuousOn h (Icc l r))
    (hm : StrictAntiOn h (Icc l r)) (hl : 0 ≤ h l) (hr : h r ≤ 0) :
    ∃ x₀, ∀ x, x ∈ Icc l r ∧ h x = 0 ↔ x = x₀ := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := intermediate_value_Icc' hlr hc ⟨hr, hl⟩
  refine ⟨x₀, fun x ↦ ⟨fun ⟨hx, hx'⟩ ↦ hm.injOn hx hx₀ (hx'.trans hx₀'.symm), ?_⟩⟩
  rintro rfl
  exact ⟨hx₀, hx₀'⟩

/-- 0 ≤ x ≤ 2 で y = f(x) と y = g(x)（線分 y = x, y = 2 - x）が共有点をもつ。 -/
def Low (a x : ℝ) : Prop := (x ∈ Icc 0 1 ∧ f a x = x) ∨ (x ∈ Icc 1 2 ∧ f a x = 2 - x)

/-- 2 ≤ x ≤ 4 で y = f(x) と y = g(x)（線分 y = x - 2, y = 4 - x）が共有点をもつ。 -/
def High (a x : ℝ) : Prop := (x ∈ Icc 2 3 ∧ f a x = x - 2) ∨ (x ∈ Icc 3 4 ∧ f a x = 4 - x)

/-- (1) より x ≥ 0 の共有点は 0 ≤ x < 4 にあり，g の4本の線分に分けて調べればよい。 -/
theorem mem_iff (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) (x : ℝ) :
    (0 ≤ x ∧ f a x = g x) ↔ Low a x ∨ High a x := by
  constructor
  · rintro ⟨h0, hfg⟩
    have h4 : x < 4 := not_le.1 fun h ↦ (part1 a ha₀ ha₁ x h).ne' hfg
    rcases le_total x 1 with h1 | h1
    · refine .inl (.inl ⟨⟨h0, h1⟩, ?_⟩)
      rw [hfg, g_of_rise 0 (by push_cast; linarith) (by push_cast; linarith)]; simp
    rcases le_total x 2 with h2 | h2
    · refine .inl (.inr ⟨⟨h1, h2⟩, ?_⟩)
      rw [hfg, g_of_fall 0 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
    rcases le_total x 3 with h3 | h3
    · refine .inr (.inl ⟨⟨h2, h3⟩, ?_⟩)
      rw [hfg, g_of_rise 1 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
    · refine .inr (.inr ⟨⟨h3, h4.le⟩, ?_⟩)
      rw [hfg, g_of_fall 1 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
  · rintro ((⟨⟨h0, h1⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩) | (⟨⟨h2, h3⟩, h⟩ | ⟨⟨h3, h4⟩, h⟩))
    · refine ⟨h0, ?_⟩
      rw [h, g_of_rise 0 (by push_cast; linarith) (by push_cast; linarith)]; simp
    · refine ⟨by linarith, ?_⟩
      rw [h, g_of_fall 0 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
    · refine ⟨by linarith, ?_⟩
      rw [h, g_of_rise 1 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
    · refine ⟨by linarith, ?_⟩
      rw [h, g_of_fall 1 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring

/-- 1/2 < a < 2/3 なら f(0) = f(2) > 0，0 < f(1) < 1，f(4) > 0。 -/
theorem f_values (a : ℝ) (ha₀ : 1 / 2 < a) (ha₁ : a < 2 / 3) :
    0 < f a 0 ∧ 0 < f a 1 ∧ f a 1 < 1 ∧ 0 < f a 2 ∧ 0 < f a 4 := by
  have ha : 0 < a := by linarith
  have h₃ : 3 < 2 / a := by rw [lt_div_iff₀ ha]; linarith
  have h₄ : 2 / a < 4 := by rw [div_lt_iff₀ ha]; linarith
  unfold f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- 0 ≤ x ≤ 2 の共有点は，[0, 1] と [1, 2] に1つずつ（x = 1, 2 は共有点でない）。 -/
theorem low_roots (a : ℝ) (ha₀ : 1 / 2 < a) (ha₁ : a < 2 / 3) :
    ∃ x₁ x₂, x₁ < x₂ ∧ x₂ < 2 ∧ ∀ x, Low a x ↔ x = x₁ ∨ x = x₂ := by
  have ha : 0 < a := by linarith
  obtain ⟨hf0, hf1, hf1', hf2, -⟩ := f_values a ha₀ ha₁
  have hc : Continuous (f a) := by unfold f; fun_prop
  obtain ⟨x₁, hx₁⟩ := existsUnique_zero (h := fun x ↦ f a x - x) zero_le_one
    (by fun_prop) (fun x hx y hy hxy ↦ by
      dsimp only
      nlinarith [f_sub_f a x y, hx.1, hx.2, hy.1, hy.2, mul_pos (mul_pos ha (sub_pos.2 hxy))
        (by linarith [hx.2, hy.2] : (0 : ℝ) < 3 - x - y)])
    (by simp; linarith) (by simp; linarith)
  obtain ⟨x₂, hx₂⟩ := existsUnique_zero (h := fun x ↦ 2 - x - f a x) one_le_two
    (by fun_prop) (fun x hx y hy hxy ↦ by
      dsimp only
      nlinarith [f_sub_f a x y, hx.1, hx.2, hy.1, hy.2, mul_nonneg (mul_pos ha (sub_pos.2 hxy)).le
        (by linarith [hx.1, hy.1] : (0 : ℝ) ≤ x + y - 2)])
    (by norm_num; linarith) (by norm_num; linarith)
  simp only [sub_eq_zero] at hx₁ hx₂
  have h₁ := (hx₁ x₁).2 rfl
  have h₂ := (hx₂ x₂).2 rfl
  refine ⟨x₁, x₂, ?_, ?_,
    fun x ↦ or_congr (hx₁ x) ((and_congr_right fun _ ↦ eq_comm).trans (hx₂ x))⟩
  · rcases h₁.1.2.lt_or_eq with h | h
    · linarith [h₂.1.1]
    · rw [h] at h₁; linarith [h₁.2]
  · rcases h₂.1.2.lt_or_eq with h | h
    · exact h
    · rw [h] at h₂; linarith [h₂.2]

/-- f(3) > 1 なら 2 ≤ x ≤ 4 に共有点はない。 -/
theorem high_of_gt (a : ℝ) (ha₀ : 1 / 2 < a) (ha₁ : a < 2 / 3) (h : 1 < f a 3) (x : ℝ) :
    ¬ High a x := by
  have ha : 0 < a := by linarith
  rintro (⟨⟨h2, h3⟩, hx⟩ | ⟨⟨h3, h4⟩, hx⟩)
  · -- [2, 3] では f(x) - (x - 2) ≥ f(3) - 1 > 0
    nlinarith [f_sub_f a x 3, mul_nonneg (sub_nonneg.2 h3)
      (by nlinarith : (0 : ℝ) ≤ 1 - a / 8 * (x + 1))]
  · -- [3, 4] では f(x) ≥ f(3) > 1 ≥ 4 - x
    nlinarith [f_sub_f a x 3, mul_nonneg (mul_nonneg ha.le (sub_nonneg.2 h3))
      (by linarith : (0 : ℝ) ≤ x + 1)]

/-- f(3) = 1 なら 2 ≤ x ≤ 4 の共有点は x = 3 のみ。 -/
theorem high_of_eq (a : ℝ) (ha₀ : 1 / 2 < a) (ha₁ : a < 2 / 3) (h : f a 3 = 1) (x : ℝ) :
    High a x ↔ x = 3 := by
  have ha : 0 < a := by linarith
  constructor
  · rintro (⟨⟨h2, h3⟩, hx⟩ | ⟨⟨h3, h4⟩, hx⟩)
    · by_contra hne
      have h3' : x < 3 := lt_of_le_of_ne h3 hne
      nlinarith [f_sub_f a x 3, mul_pos (sub_pos.2 h3')
        (by nlinarith : (0 : ℝ) < 1 - a / 8 * (x + 1))]
    · by_contra hne
      have h3' : 3 < x := lt_of_le_of_ne h3 (Ne.symm hne)
      nlinarith [f_sub_f a x 3, mul_pos (mul_pos ha (sub_pos.2 h3'))
        (by linarith : (0 : ℝ) < x + 1)]
  · rintro rfl
    exact .inl ⟨⟨by norm_num, le_rfl⟩, by rw [h]; norm_num⟩

/-- f(3) < 1 なら 2 ≤ x ≤ 4 の共有点は [2, 3) と (3, 4] に1つずつ。 -/
theorem high_of_lt (a : ℝ) (ha₀ : 1 / 2 < a) (ha₁ : a < 2 / 3) (h : f a 3 < 1) :
    ∃ x₃ x₄, 2 ≤ x₃ ∧ x₃ < x₄ ∧ ∀ x, High a x ↔ x = x₃ ∨ x = x₄ := by
  have ha : 0 < a := by linarith
  obtain ⟨-, -, -, hf2, hf4⟩ := f_values a ha₀ ha₁
  have hc : Continuous (f a) := by unfold f; fun_prop
  obtain ⟨x₃, hx₃⟩ := existsUnique_zero (h := fun x ↦ f a x - (x - 2)) (by norm_num : (2 : ℝ) ≤ 3)
    (by fun_prop) (fun x hx y hy hxy ↦ by
      dsimp only
      nlinarith [f_sub_f a x y, mul_pos (sub_pos.2 hxy) (by linarith : (0 : ℝ) < 1 - a / 2),
        mul_nonneg (mul_nonneg ha.le (sub_pos.2 hxy).le)
          (by linarith [hx.2, hy.2] : (0 : ℝ) ≤ 6 - x - y)])
    (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨x₄, hx₄⟩ := existsUnique_zero (h := fun x ↦ 4 - x - f a x) (by norm_num : (3 : ℝ) ≤ 4)
    (by fun_prop) (fun x hx y hy hxy ↦ by
      dsimp only
      nlinarith [f_sub_f a x y, mul_nonneg (mul_pos ha (sub_pos.2 hxy)).le
        (by linarith [hx.1, hy.1] : (0 : ℝ) ≤ x + y - 2)])
    (by norm_num; linarith) (by norm_num; linarith)
  simp only [sub_eq_zero] at hx₃ hx₄
  have h₃ := (hx₃ x₃).2 rfl
  have h₄ := (hx₄ x₄).2 rfl
  refine ⟨x₃, x₄, h₃.1.1, ?_,
    fun x ↦ or_congr (hx₃ x) ((and_congr_right fun _ ↦ eq_comm).trans (hx₄ x))⟩
  rcases h₃.1.2.lt_or_eq with h' | h'
  · linarith [h₄.1.1]
  · rw [h'] at h₃; linarith [h₃.2]

/-- 0 < a < 1 では，f(3) > 1 と a < 4 - 2√3 は同値。 -/
theorem one_lt_f_three_iff (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    1 < f a 3 ↔ a < 4 - 2 * √3 := by
  have hlt : a < 4 + 2 * √3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [← sub_pos, f_three_sub_one a ha₀.ne', div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (by linarith : 0 ≤ 4 + 2 * √3 - a)]
  · exact fun h ↦ mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- 0 < a < 1 では，f(3) = 1 と a = 4 - 2√3 は同値。 -/
theorem f_three_eq_one_iff (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) :
    f a 3 = 1 ↔ a = 4 - 2 * √3 := by
  have hlt : a < 4 + 2 * √3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [← sub_eq_zero, f_three_sub_one a ha₀.ne', div_eq_zero_iff, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]
  constructor
  · rintro ((h | h) | h) <;> linarith
  · exact fun h ↦ .inl (.inl h)

/-- (2) x ≥ 0 における共有点の個数は，a < 4 - 2√3 で 2，a = 4 - 2√3 で 3，a > 4 - 2√3 で 4。 -/
theorem part2 (a : ℝ) (ha₀ : 1 / 2 < a) (ha₁ : a < 2 / 3) :
    {x | 0 ≤ x ∧ f a x = g x}.ncard =
      if a < 4 - 2 * √3 then 2 else if a = 4 - 2 * √3 then 3 else 4 := by
  have ha : 0 < a := by linarith
  obtain ⟨x₁, x₂, h₁₂, h₂, hlow⟩ := low_roots a ha₀ ha₁
  have hS : {x | 0 ≤ x ∧ f a x = g x} = insert x₁ (insert x₂ {x | High a x}) := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff]
    rw [mem_iff a ha (by linarith), hlow, or_assoc]
  -- a と 4 - 2√3 の大小を f(3) と 1 の大小に読み替える
  have hgt := one_lt_f_three_iff a ha (by linarith)
  have heq := f_three_eq_one_iff a ha (by linarith)
  rw [hS]
  split_ifs with h h'
  · rw [eq_empty_of_forall_notMem (s := {x | High a x}) (high_of_gt a ha₀ ha₁ (hgt.2 h)),
      insert_empty_eq, ncard_pair h₁₂.ne]
  · have : {x | High a x} = {3} := by ext x; exact high_of_eq a ha₀ ha₁ (heq.2 h') x
    have h₁ : x₁ ∉ ({x₂, 3} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]; constructor <;> intro <;> linarith
    rw [this, ncard_insert_of_notMem h₁, ncard_pair (by linarith : x₂ < 3).ne]
  · obtain ⟨x₃, x₄, h₃, h₃₄, hhigh⟩ :=
      high_of_lt a ha₀ ha₁ (lt_of_le_of_ne (not_lt.1 (mt hgt.1 h)) (mt heq.1 h'))
    have : {x | High a x} = {x₃, x₄} := by ext x; exact hhigh x
    have h₁ : x₁ ∉ ({x₂, x₃, x₄} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro <;> linarith
    have h₂ : x₂ ∉ ({x₃, x₄} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]; constructor <;> intro <;> linarith
    rw [this, ncard_insert_of_notMem h₁, ncard_insert_of_notMem h₂, ncard_pair h₃₄.ne]

end NyushiMath.Tokyo.Y2026.Humanities.Problem03
