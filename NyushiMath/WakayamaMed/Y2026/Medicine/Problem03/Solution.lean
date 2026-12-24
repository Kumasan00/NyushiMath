module

public import Mathlib
import NyushiMath.Lib.Quadratic

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem03

/-- 二次関数 f(x) = ax(1 - x)。 -/
def f (a x : ℝ) : ℝ := a * x * (1 - x)

/-- 平方完成：f(x) = -a(x - 1/2)² + a/4。 -/
theorem f_eq (a x : ℝ) : f a x = -a * (x - 1 / 2) ^ 2 + a / 4 := by
  unfold f
  ring

/-- (1) 0 ≤ x ≤ 1 のとき，0 ≤ f(x) ≤ 1 である。 -/
theorem part1 {a : ℝ} (ha : a ∈ Set.Ioc 1 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    f a x ∈ Set.Icc 0 1 := by
  obtain ⟨ha₁, ha₄⟩ := ha
  obtain ⟨hx₀, hx₁⟩ := hx
  have ha₀ : 0 < a := by linarith
  constructor
  · exact mul_nonneg (mul_nonneg ha₀.le hx₀) (by linarith)
  · rw [f_eq]
    have := mul_nonneg ha₀.le (sq_nonneg (x - 1 / 2))
    linarith

/-- (2) 方程式 f(x) = x の実数解は x = 0，1 - 1/a である。 -/
theorem part2 {a : ℝ} (ha : a ∈ Set.Ioc 1 4) : {x | f a x = x} = {0, 1 - 1 / a} := by
  have ha₀ : a ≠ 0 := by linarith [ha.1]
  ext x
  have h₁ : f a x = x ↔ x * (a * x - (a - 1)) = 0 := by
    unfold f
    constructor <;> intro h <;> linarith
  have h₂ : a * x - (a - 1) = 0 ↔ x = 1 - 1 / a := by
    rw [sub_eq_zero, one_sub_div ha₀, eq_div_iff ha₀, mul_comm]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, h₁, mul_eq_zero, h₂]

/-- (2) の2つの解は異なるから，f(x) = x の実数解はちょうど2個。 -/
theorem encard_fixed {a : ℝ} (ha : a ∈ Set.Ioc 1 4) : {x | f a x = x}.encard = 2 := by
  rw [part2 ha, Set.encard_pair]
  have ha₀ : 0 < a := by linarith [ha.1]
  have : 0 < (a - 1) / a := div_pos (by linarith [ha.1]) ha₀
  rw [one_sub_div ha₀.ne']
  exact this.ne

/-- f(f(x)) - x は f(x) - x を因数にもつ：
f(f(x)) = x ⇔ f(x) = x または a²x² - a(a + 1)x + (a + 1) = 0。 -/
theorem f_f_eq_iff (a x : ℝ) :
    f a (f a x) = x ↔ f a x = x ∨ a ^ 2 * x ^ 2 - a * (a + 1) * x + (a + 1) = 0 := by
  have h : f a (f a x) - x =
      (f a x - x) * (a ^ 2 * x ^ 2 - a * (a + 1) * x + (a + 1)) := by
    unfold f
    ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero]

/-- a ≠ 3 ならば，f(x) = x の解 x = 0，1 - 1/a は a²x² - a(a + 1)x + (a + 1) = 0 の解でない
（左辺の値はそれぞれ a + 1，3 - a）。 -/
theorem quadratic_ne_zero_of_fixed {a x : ℝ} (ha : a ∈ Set.Ioc 1 4) (ha₃ : a ≠ 3)
    (hx : f a x = x) : a ^ 2 * x ^ 2 - a * (a + 1) * x + (a + 1) ≠ 0 := by
  have ha₀ : a ≠ 0 := by linarith [ha.1]
  have hx' : x ∈ ({0, 1 - 1 / a} : Set ℝ) := part2 ha ▸ hx
  rcases hx' with rfl | rfl
  · have : 0 < a + 1 := by linarith [ha.1]
    simpa using this.ne'
  · have h : a ^ 2 * (1 - 1 / a) ^ 2 - a * (a + 1) * (1 - 1 / a) + (a + 1) = 3 - a := by
      field_simp
      ring
    rw [h]
    exact sub_ne_zero.2 ha₃.symm

/-- a²x² - a(a + 1)x + (a + 1) = 0 の判別式は D = a²(a + 1)(a - 3) だから，実数解の個数は
D > 0 なら2個，D = 0 なら1個，D < 0 なら0個。 -/
theorem encard_quadratic {a : ℝ} (ha : a ≠ 0) :
    {x : ℝ | a ^ 2 * x ^ 2 - a * (a + 1) * x + (a + 1) = 0}.encard =
      if 0 < a ^ 2 * (a + 1) * (a - 3) then 2
      else if a ^ 2 * (a + 1) * (a - 3) = 0 then 1 else 0 := by
  have h := NyushiMath.encard_quadratic_eq_zero (b := -(a * (a + 1))) (c := a + 1)
    (pow_ne_zero 2 ha)
  rw [show (-(a * (a + 1))) ^ 2 - 4 * a ^ 2 * (a + 1) = a ^ 2 * (a + 1) * (a - 3) by ring] at h
  simpa only [neg_mul, ← sub_eq_add_neg] using h

/-- D ≤ 0，すなわち a ≤ 3 のとき，a²x² - a(a + 1)x + (a + 1) = 0 の実数解は1個以下。 -/
theorem encard_quadratic_le_one {a : ℝ} (ha : a ∈ Set.Ioc 1 4) (ha₃ : a ≤ 3) :
    {x : ℝ | a ^ 2 * x ^ 2 - a * (a + 1) * x + (a + 1) = 0}.encard ≤ 1 := by
  have ha₀ : 0 < a := by linarith [ha.1]
  have hD : a ^ 2 * (a + 1) * (a - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [encard_quadratic ha₀.ne', ite_eq_right hD.not_gt]
  split_ifs <;> simp

/-- D > 0，すなわち a > 3 のとき，a²x² - a(a + 1)x + (a + 1) = 0 の実数解はちょうど2個。 -/
theorem encard_quadratic_eq_two {a : ℝ} (ha₃ : 3 < a) :
    {x : ℝ | a ^ 2 * x ^ 2 - a * (a + 1) * x + (a + 1) = 0}.encard = 2 := by
  have ha₀ : 0 < a := by linarith
  rw [encard_quadratic ha₀.ne', ite_eq_left (mul_pos (by positivity) (by linarith))]

/-- (3) 方程式 f(f(x)) = x が異なる4つの実数解をもつのは，3 < a ≤ 4 のときである。 -/
theorem part3 {a : ℝ} (ha : a ∈ Set.Ioc 1 4) :
    {x | f a (f a x) = x}.encard = 4 ↔ a ∈ Set.Ioc 3 4 := by
  have hset : {x | f a (f a x) = x} =
      {x | f a x = x} ∪ {x | a ^ 2 * x ^ 2 - a * (a + 1) * x + (a + 1) = 0} :=
    Set.ext fun x ↦ f_f_eq_iff a x
  constructor
  · intro h
    refine ⟨not_le.1 fun ha₃ ↦ ?_, ha.2⟩
    have h₃ : ({x | f a (f a x) = x} : Set ℝ).encard ≤ 2 + 1 := by
      rw [hset]
      exact (Set.encard_union_le _ _).trans
        (add_le_add (encard_fixed ha).le (encard_quadratic_le_one ha ha₃))
    rw [h] at h₃
    exact absurd h₃ (by norm_num)
  · rintro ⟨ha₃, -⟩
    rw [hset, Set.encard_union_eq, encard_fixed ha, encard_quadratic_eq_two ha₃]
    · norm_num
    · exact Set.disjoint_left.2 fun x hx ↦ quadratic_ne_zero_of_fixed ha ha₃.ne' hx

namespace Alt.Symmetric

/-- f(f(x)) = x は，y = f(x) とおくと連立方程式 y = f(x)，x = f(y) になる。
a ≠ 0，x ≠ y のとき，2式の差と和をとると x + y = (a + 1)/a，xy = (a + 1)/a² と同値。 -/
theorem swap_iff {a x y : ℝ} (ha : a ≠ 0) (hxy : x ≠ y) :
    (f a x = y ∧ f a y = x) ↔ x + y = (a + 1) / a ∧ x * y = (a + 1) / a ^ 2 := by
  have hxy' : x - y ≠ 0 := sub_ne_zero.2 hxy
  rw [eq_div_iff ha, eq_div_iff (pow_ne_zero 2 ha)]
  unfold f
  constructor
  · rintro ⟨h₁, h₂⟩
    have hs : (x + y) * a = a + 1 := mul_left_cancel₀ hxy' (by linear_combination h₂ - h₁)
    refine ⟨hs, ?_⟩
    linear_combination (a * (h₁ + h₂) + (a * (x + y) + 2) * hs) / 2
  · rintro ⟨hs, hp⟩
    constructor <;> apply mul_left_cancel₀ ha
    · linear_combination hp - (a * x + 1) * hs
    · linear_combination hp - (a * y + 1) * hs

/-- x + y = (a + 1)/a，xy = (a + 1)/a² のとき，(x - y)² = (a + 1)(a - 3)/a²。 -/
theorem sub_sq_eq {a x y : ℝ} (ha : a ≠ 0) (hs : x + y = (a + 1) / a)
    (hp : x * y = (a + 1) / a ^ 2) : (x - y) ^ 2 = (a + 1) * (a - 3) / a ^ 2 := by
  have : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  rw [this, hs, hp]
  field_simp
  ring

/-- f(f(x)) = x，f(x) ≠ x をみたす x が存在すれば，a > 3。 -/
theorem three_lt_of_swap {a x : ℝ} (ha : a ∈ Set.Ioc 1 4) (hx : f a (f a x) = x)
    (hne : f a x ≠ x) : 3 < a := by
  have ha₀ : a ≠ 0 := by linarith [ha.1]
  obtain ⟨hs, hp⟩ := (swap_iff ha₀ hne.symm).1 ⟨rfl, hx⟩
  have h : 0 < (a + 1) * (a - 3) / a ^ 2 :=
    sub_sq_eq ha₀ hs hp ▸ sq_pos_of_ne_zero (sub_ne_zero.2 hne.symm)
  have h' := (div_pos_iff_of_pos_right (by positivity : 0 < a ^ 2)).1 h
  linarith [(mul_pos_iff_of_pos_left (by linarith [ha.1] : 0 < a + 1)).1 h']

/-- a > 3 のとき，f(f(x)) = x，f(x) ≠ x をみたす x はちょうど2個
（t² - ((a + 1)/a)t + (a + 1)/a² = 0 の2つの解）。 -/
theorem encard_swap_eq_two {a : ℝ} (ha₃ : 3 < a) :
    {x | f a (f a x) = x ∧ f a x ≠ x}.encard = 2 := by
  have ha₀ : 0 < a := by linarith
  have hD : 0 < (a + 1) * (a - 3) := mul_pos (by linarith) (by linarith)
  have hsq := Real.sq_sqrt hD.le
  have hpos := Real.sqrt_pos.2 hD
  set d := √((a + 1) * (a - 3))
  obtain ⟨x, y, hne, hs, hp⟩ : ∃ x y : ℝ, x ≠ y ∧ x + y = (a + 1) / a ∧
      x * y = (a + 1) / a ^ 2 := by
    refine ⟨(a + 1 + d) / (2 * a), (a + 1 - d) / (2 * a), ?_, ?_, ?_⟩
    · intro h
      have := (div_left_inj₀ (by positivity : 2 * a ≠ 0)).1 h
      linarith
    · field_simp
      ring
    · field_simp
      linear_combination -hsq
  obtain ⟨hx, hy⟩ := (swap_iff ha₀.ne' hne).2 ⟨hs, hp⟩
  rw [← Set.encard_pair hne]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hzne⟩
    obtain ⟨hs', hp'⟩ := (swap_iff ha₀.ne' hzne.symm).1 ⟨rfl, hz⟩
    have : (z - x) * (z - y) = 0 := by
      linear_combination z * (hs' - hs) - (hp' - hp)
    simpa [sub_eq_zero] using this
  · rintro (rfl | rfl)
    · exact ⟨by rw [hx, hy], by rw [hx]; exact hne.symm⟩
    · exact ⟨by rw [hy, hx], by rw [hy]; exact hne⟩

/-- (3) 別解（対称な連立方程式）：方程式 f(f(x)) = x が異なる4つの実数解をもつのは，
3 < a ≤ 4 のときである。 -/
theorem part3 {a : ℝ} (ha : a ∈ Set.Ioc 1 4) :
    {x | f a (f a x) = x}.encard = 4 ↔ a ∈ Set.Ioc 3 4 := by
  have hset : {x | f a (f a x) = x} =
      {x | f a x = x} ∪ {x | f a (f a x) = x ∧ f a x ≠ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases h : f a x = x <;> simp [h]
  constructor
  · intro h
    refine ⟨not_le.1 fun ha₃ ↦ ?_, ha.2⟩
    have hempty : {x | f a (f a x) = x ∧ f a x ≠ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ (three_lt_of_swap ha hx.1 hx.2).not_ge ha₃
    rw [hset, hempty, Set.union_empty, encard_fixed ha] at h
    exact absurd h (by norm_num)
  · rintro ⟨ha₃, -⟩
    rw [hset, Set.encard_union_eq, encard_fixed ha, encard_swap_eq_two ha₃]
    · norm_num
    · exact Set.disjoint_left.2 fun x hx hx' ↦ hx'.2 hx

end Alt.Symmetric

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem03
