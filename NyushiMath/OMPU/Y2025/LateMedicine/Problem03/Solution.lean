module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem03

open MeasureTheory Set Filter Topology Real

/-- 曲線 C を表す関数 f(x) = √(x² - 4)（x ≧ 2 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := √(x ^ 2 - 4)

/-- 曲線 C: y = √(x² - 4)（x ≧ 2）。 -/
def C : Set (ℝ × ℝ) := {p | 2 ≤ p.1 ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 直線 ℓ は点 A を接点とする曲線 C の接線：A は C 上の点で，ℓ は A を通り，傾きが x ≧ 2 での f の
微分係数 m（x = 2 では右側微分係数）の直線。ただし，C 上の点 X を A に近づけるとき直線 AX の傾きの
絶対値が限りなく大きくなるなら，ℓ は A を通り x 軸に垂直な直線。 -/
def IsTangentAt (ℓ : Set (ℝ × ℝ)) (A : ℝ × ℝ) : Prop :=
  A ∈ C ∧
    ((∃ m, HasDerivWithinAt f m (Ici 2) A.1 ∧ ℓ = {p | p.2 = m * (p.1 - A.1) + A.2}) ∨
      (Tendsto (fun x ↦ |(f x - f A.1) / (x - A.1)|) (𝓝[Ici 2 \ {A.1}] A.1) atTop ∧
        ℓ = {p | p.1 = A.1}))

/-- ℓ は点 (1, 0) を通る C の接線で，A はその接点。 -/
def IsEll (ℓ : Set (ℝ × ℝ)) (A : ℝ × ℝ) : Prop := IsTangentAt ℓ A ∧ (1, 0) ∈ ℓ

/-- 直線 ℓ，曲線 C および x 軸によって囲まれる部分：ℓ 上にも C 上にも x 軸上にもない点のうち，
ℓ，C，x 軸を横切らずに行ける範囲（ℓ，C，x 軸の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれる部分は境界を含む）。 -/
def region (ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ ℓ ∪ C ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (ℓ ∪ C ∪ xAxis)ᶜ p)}

/-- x ≧ 2 のとき f(x)² = x² - 4。 -/
theorem f_sq {x : ℝ} (hx : 2 ≤ x) : f x ^ 2 = x ^ 2 - 4 :=
  sq_sqrt (by nlinarith)

/-- f(x) ≧ 0。 -/
theorem f_nonneg (x : ℝ) : 0 ≤ f x := sqrt_nonneg _

/-- f は連続。 -/
theorem continuous_f : Continuous f := by unfold f; fun_prop

/-- C は双曲線の一部 x² - y² = 4（x ≧ 2，y ≧ 0）である。 -/
theorem mem_C_iff {p : ℝ × ℝ} : p ∈ C ↔ 2 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 2 - p.2 ^ 2 = 4 := by
  refine and_congr_right fun hx ↦ ?_
  have h := f_sq hx
  constructor
  · intro hy
    rw [hy]
    exact ⟨f_nonneg _, by linarith⟩
  · rintro ⟨hy, he⟩
    exact (pow_left_inj₀ hy (f_nonneg _) two_ne_zero).1 (by linarith)

/-- x = a（a ≧ 2）で C の接線の傾きが m ならば m f(a) = a（y² = x² - 4 の両辺を x で微分する）。 -/
theorem slope_mul_f {a m : ℝ} (ha : 2 ≤ a) (h : HasDerivWithinAt f m (Ici 2) a) :
    m * f a = a := by
  have h₁ : HasDerivWithinAt (fun x ↦ f x ^ 2) (2 * f a * m) (Ici 2) a := by
    simpa using h.fun_pow 2
  have h₂ : HasDerivWithinAt (fun x ↦ f x ^ 2) (2 * a) (Ici 2) a := by
    have h₃ : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 - 4) (2 * a) (Ici 2) a := by
      simpa using ((hasDerivAt_pow 2 a).sub_const 4).hasDerivWithinAt
    exact h₃.congr (fun x hx ↦ f_sq hx) (f_sq ha)
  have := (uniqueDiffOn_Ici (2 : ℝ) a ha).eq_deriv _ h₁ h₂
  linarith

/-- f(4) = √12 = 2√3。 -/
theorem f_four : f 4 = 2 * √3 := by
  have h := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine (pow_left_inj₀ (f_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [f_sq (by norm_num), mul_pow, h]
  norm_num

/-- x = 4 での f の微分係数は 2/√3。 -/
theorem hasDerivAt_f_four : HasDerivAt f (2 / √3) 4 := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 4) (2 * 4) 4 := by
    simpa using (hasDerivAt_pow 2 (4 : ℝ)).sub_const 4
  have h' : HasDerivAt f _ 4 := h.sqrt (by norm_num)
  convert h' using 1
  have h4 : √((4 : ℝ) ^ 2 - 4) = 2 * √3 := f_four
  have : √3 ≠ 0 := by positivity
  rw [h4]
  field_simp
  norm_num

/-- 点 (4, 2√3) を通る傾き 2/√3 の直線の方程式は 2x - √3 y = 2。 -/
theorem tangent_eq :
    {p : ℝ × ℝ | p.2 = 2 / √3 * (p.1 - 4) + 2 * √3} = {p | 2 * p.1 - √3 * p.2 = 2} := by
  have h := mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h0 : √3 ≠ 0 := by positivity
  ext ⟨x, y⟩
  have e : √3 * (2 / √3 * (x - 4) + 2 * √3) = 2 * x - 2 := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0]
    linarith
  change y = _ ↔ 2 * x - √3 * y = 2
  rw [← mul_right_inj' h0, e]
  constructor <;> intro h <;> linarith

/-- (1) 点 (1, 0) を通る C の接線 ℓ と接点の組はただ1つで，ℓ の方程式は 2x - √3 y = 2，接点の座標は
(4, 2√3)。 -/
theorem part1 {ℓ : Set (ℝ × ℝ)} {A : ℝ × ℝ} :
    IsEll ℓ A ↔ ℓ = {p | 2 * p.1 - √3 * p.2 = 2} ∧ A = (4, 2 * √3) := by
  constructor
  · rintro ⟨⟨⟨hA, hA'⟩, ⟨m, hm, rfl⟩ | ⟨-, rfl⟩⟩, h1⟩
    · -- (1, 0) を通ることと m f(a) = a，f(a)² = a² - 4 から a = 4
      have hs := slope_mul_f hA hm
      have hq := f_sq hA
      change 0 = m * (1 - A.1) + A.2 at h1
      rw [hA'] at h1
      have ha : A.1 = 4 := by linear_combination -f A.1 * h1 - (1 - A.1) * hs - hq
      have hA2 : A = (4, 2 * √3) := Prod.ext ha (by rw [hA', ha, f_four])
      rw [ha, f_four] at hs
      have h3 := mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hm' : m = 2 / √3 := by
        rw [eq_div_iff (by positivity)]
        linarith
      refine ⟨?_, hA2⟩
      rw [hA2, hm']
      exact tangent_eq
    · -- x 軸に垂直な直線 x = a（a ≧ 2）は (1, 0) を通らない
      have h1' : (1 : ℝ) = A.1 := h1
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨⟨by norm_num, f_four.symm⟩, Or.inl ⟨2 / √3, ?_, tangent_eq.symm⟩⟩, ?_⟩
    · exact hasDerivAt_f_four.hasDerivWithinAt
    · change 2 * (1 : ℝ) - √3 * 0 = 2
      norm_num

/-- 相加相乗平均の関係より eᵗ + e⁻ᵗ ≧ 2。 -/
theorem two_le_exp_add_exp (t : ℝ) : 2 ≤ exp t + exp (-t) := by
  have h : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  nlinarith [sq_nonneg (exp t - exp (-t)), exp_pos t, exp_pos (-t)]

/-- t ≧ 0 のとき f(eᵗ + e⁻ᵗ) = √((eᵗ - e⁻ᵗ)²) = eᵗ - e⁻ᵗ。 -/
theorem f_exp_add_exp {t : ℝ} (ht : 0 ≤ t) : f (exp t + exp (-t)) = exp t - exp (-t) := by
  have h : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h0 : 0 ≤ exp t - exp (-t) := sub_nonneg.2 (exp_le_exp.2 (by linarith))
  rw [f, show (exp t + exp (-t)) ^ 2 - 4 = (exp t - exp (-t)) ^ 2 by linear_combination 4 * h,
    sqrt_sq h0]

/-- (2) t ≧ 0 のとき，曲線 C と直線 x = eᵗ + e⁻ᵗ の共有点はただ1つで，その y 座標は eᵗ - e⁻ᵗ。 -/
theorem part2 {t : ℝ} (ht : 0 ≤ t) :
    C ∩ {p | p.1 = exp t + exp (-t)} = {(exp t + exp (-t), exp t - exp (-t))} := by
  ext p
  constructor
  · rintro ⟨⟨-, hy⟩, hx⟩
    exact Prod.ext hx (by rw [hy, show p.1 = _ from hx, f_exp_add_exp ht])
  · rintro rfl
    exact ⟨⟨two_le_exp_add_exp t, (f_exp_add_exp ht).symm⟩, rfl⟩

/-- x ≧ 0 のとき，囲まれる部分の下側の境界（x ≦ 2 では x 軸，x ≧ 2 では C。y = f(max(x, 2)) と書ける）
より点 (x, y) が真に上にある条件は，y > 0 かつ x² - 4 < y²。 -/
theorem lower_lt_iff {x y : ℝ} (hx : 0 ≤ x) :
    f (max x 2) < y ↔ 0 < y ∧ x ^ 2 - 4 < y ^ 2 := by
  have h0 := f_nonneg (max x 2)
  have hsq := f_sq (le_max_right x 2)
  constructor
  · intro h
    have h1 := pow_lt_pow_left₀ h h0 two_ne_zero
    have h2 := pow_le_pow_left₀ hx (le_max_left x 2) 2
    exact ⟨h0.trans_lt h, by linarith⟩
  · rintro ⟨hy, h⟩
    refine lt_of_pow_lt_pow_left₀ 2 hy.le ?_
    rcases le_total x 2 with h2 | h2
    · rw [hsq, max_eq_right h2]
      nlinarith
    · rwa [hsq, max_eq_left h2]

/-- x ≧ 0 のとき，点 (x, y) が下側の境界 y = f(max(x, 2)) 上かそれより上にある条件は，y ≧ 0 かつ
x² - 4 ≦ y²。 -/
theorem lower_le_iff {x y : ℝ} (hx : 0 ≤ x) :
    f (max x 2) ≤ y ↔ 0 ≤ y ∧ x ^ 2 - 4 ≤ y ^ 2 := by
  have h0 := f_nonneg (max x 2)
  have hsq := f_sq (le_max_right x 2)
  constructor
  · intro h
    have h1 := pow_le_pow_left₀ h0 h 2
    have h2 := pow_le_pow_left₀ hx (le_max_left x 2) 2
    exact ⟨h0.trans h, by linarith⟩
  · rintro ⟨hy, h⟩
    refine le_of_sq_le_sq ?_ hy
    rcases le_total x 2 with h2 | h2
    · rw [hsq, max_eq_right h2]
      nlinarith
    · rwa [hsq, max_eq_left h2]

/-- C 上の点は ℓ 上かその右側にある：x² - y² = 4，x ≧ 0 ならば √3 y ≦ 2x - 2。 -/
theorem line_le_of_hyperbola {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 - y ^ 2 = 4) :
    √3 * y ≤ 2 * x - 2 := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have : √3 * y + 2 ≤ 2 * x := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (y - 2 * √3)]
  linarith

/-- 囲まれる部分の外の点からは，ℓ，C，x 軸を横切らずにいくらでも遠くへ行ける。 -/
theorem not_isBounded_of_notMem {p : ℝ × ℝ}
    (hp : p ∉ {p : ℝ × ℝ | 2 * p.1 - √3 * p.2 = 2} ∪ C ∪ xAxis)
    (hR : ¬ (p.1 < 4 ∧ 0 < p.2 ∧ p.1 ^ 2 - 4 < p.2 ^ 2 ∧ √3 * p.2 < 2 * p.1 - 2)) :
    ¬ Bornology.IsBounded
      (connectedComponentIn ({p : ℝ × ℝ | 2 * p.1 - √3 * p.2 = 2} ∪ C ∪ xAxis)ᶜ p) := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  obtain ⟨x, y⟩ := p
  simp only [mem_union, not_or, mem_C_iff] at hp
  obtain ⟨⟨hℓ, hC⟩, hy⟩ := hp
  replace hℓ : 2 * x - √3 * y ≠ 2 := hℓ
  replace hy : y ≠ 0 := hy
  dsimp only at hC hR
  rcases lt_or_gt_of_ne hℓ with h | h
  · -- ℓ の左側の点からは左へ
    refine NyushiMath.not_isBounded_connectedComponentIn_of_left ?_
    rintro ⟨a, b⟩ ((hq | hq) | hq) (rfl : b = y)
    · have : 2 * a - √3 * b = 2 := hq
      dsimp only
      linarith
    · obtain ⟨ha, -, hq⟩ := mem_C_iff.1 hq
      have := line_le_of_hyperbola (by linarith : (0 : ℝ) ≤ a) hq
      dsimp only
      linarith
    · exact absurd hq hy
  · rcases lt_or_gt_of_ne hy with hy' | hy'
    · -- ℓ の右側で x 軸より下の点からは右へ
      refine NyushiMath.not_isBounded_connectedComponentIn_of_right ?_
      rintro ⟨a, b⟩ ((hq | hq) | hq) (rfl : b = y)
      · have : 2 * a - √3 * b = 2 := hq
        dsimp only
        linarith
      · exact absurd (mem_C_iff.1 hq).2.1 (not_le.2 hy')
      · exact absurd hq hy
    have hsy : 0 < √3 * y := mul_pos hs hy'
    have hx : 1 < x := by linarith
    rcases lt_trichotomy (x ^ 2 - 4) (y ^ 2) with hxy | hxy | hxy
    · -- ℓ と C の間の点で x ≧ 4 のものからは ℓ に平行に右上へ
      have hx4 : 4 ≤ x := by
        by_contra! hx4
        exact hR ⟨hx4, hy', hxy, by linarith⟩
      have hle : √3 * x ≤ 2 * y := by
        refine le_of_sq_le_sq ?_ (by linarith)
        nlinarith
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (√3, 2))
        (fun h ↦ two_ne_zero (congrArg Prod.snd h)) ?_
      rintro t ht ((hq | hq) | hq)
      · have : 2 * (x + t * √3) - √3 * (y + t * 2) = 2 := hq
        linarith
      · have hq := (mem_C_iff.1 hq).2.2
        dsimp only at hq
        nlinarith [mul_nonneg ht (sub_nonneg.2 hle), sq_nonneg t]
      · have : y + t * 2 = 0 := hq
        linarith
    · -- x² - 4 = y² ならば C 上の点になってしまう
      exact absurd ⟨by nlinarith, hy'.le, by linarith⟩ hC
    · -- C の右側の点からは右へ
      refine NyushiMath.not_isBounded_connectedComponentIn_of_right ?_
      rintro ⟨a, b⟩ ((hq | hq) | hq) (rfl : b = y)
      · have : 2 * a - √3 * b = 2 := hq
        dsimp only
        linarith
      · have hq := (mem_C_iff.1 hq).2.2
        dsimp only at hq ⊢
        exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith)
      · exact absurd hq hy

/-- 囲まれる部分は，1 ≦ x ≦ 4 で，x 軸（x ≦ 2）と C（x ≧ 2）より上，ℓ より下の部分である。 -/
theorem region_eq : region {p | 2 * p.1 - √3 * p.2 = 2} =
    {p | p.1 ∈ Icc 1 4 ∧ p.2 ∈ Icc (f (max p.1 2)) ((2 * p.1 - 2) / √3)} := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  refine NyushiMath.closure_enclosed_eq_between (u := fun x ↦ f (max x 2))
    (v := fun x ↦ (2 * x - 2) / √3) (a := 1) (b := 4)
    (continuous_f.comp (by fun_prop)).continuousOn (by fun_prop) (by norm_num) ?_ ?_ ?_ ?_
  · -- 1 < x < 4 で ℓ は C，x 軸より上：(2x - 2)²/3 - (x² - 4) = (x - 4)²/3 > 0
    rintro x ⟨hx1, hx4⟩
    refine (lower_lt_iff (by linarith)).2 ⟨div_pos (by linarith) hs, ?_⟩
    rw [div_pow, h3, lt_div_iff₀ (by norm_num)]
    nlinarith [mul_pos (sub_pos.2 hx4) (sub_pos.2 hx4)]
  · rintro ⟨x, y⟩ ⟨⟨hx1, hx4⟩, h1, h2⟩
    dsimp only at hx1 hx4 h1 h2
    rw [lower_lt_iff (by linarith)] at h1
    rw [lt_div_iff₀ hs] at h2
    rintro ((hq | hq) | hq)
    · have : 2 * x - √3 * y = 2 := hq
      linarith
    · have := (mem_C_iff.1 hq).2.2
      dsimp only at this
      linarith
    · exact h1.1.ne' hq
  · rintro ⟨x, y⟩ ⟨hx1, hx4⟩ ⟨h1, h2⟩ hq
    dsimp only at hx1 hx4 h1 h2
    rw [lower_le_iff (by linarith)] at h1
    rw [le_div_iff₀ hs] at h2
    simp only [mem_compl_iff, mem_union, not_or, mem_C_iff] at hq
    obtain ⟨⟨hℓ, hC⟩, hy⟩ := hq
    replace hℓ : 2 * x - √3 * y ≠ 2 := hℓ
    replace hy : 0 < y := lt_of_le_of_ne h1.1 (Ne.symm hy)
    have hsy : 0 < √3 * y := mul_pos hs hy
    have h2' : √3 * y < 2 * x - 2 := lt_of_le_of_ne (by linarith) fun h ↦ hℓ (by linarith)
    have h1' : x ^ 2 - 4 < y ^ 2 := lt_of_le_of_ne h1.2 fun h ↦
      hC ⟨by nlinarith, hy.le, by linarith⟩
    have hx4' : x < 4 := by
      refine lt_of_le_of_ne hx4 fun h ↦ ?_
      subst h
      nlinarith
    exact ⟨⟨by linarith, hx4'⟩, (lower_lt_iff (by linarith)).2 ⟨hy, h1'⟩,
      (lt_div_iff₀ hs).2 (by linarith)⟩
  · intro p hp hR
    refine not_isBounded_of_notMem hp fun ⟨hx4, hy, h1, h2⟩ ↦ hR ?_
    have hsy : 0 < √3 * p.2 := mul_pos hs hy
    exact ⟨⟨by linarith, hx4⟩, (lower_lt_iff (by linarith)).2 ⟨hy, h1⟩,
      (lt_div_iff₀ hs).2 (by linarith)⟩

/-- 面積は，三角形の面積 (1/2)・(4 - 1)・2√3 = 3√3 から C の下の面積 ∫₂⁴ f(x) dx を引いたもの。 -/
theorem area_eq_sub_integral :
    (volume (region {p | 2 * p.1 - √3 * p.2 = 2})).toReal = 3 * √3 - ∫ x in 2..4, f x := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  have hu : Continuous fun x : ℝ ↦ f (max x 2) := continuous_f.comp (by fun_prop)
  have hv : Continuous fun x : ℝ ↦ (2 * x - 2) / √3 := by fun_prop
  rw [region_eq, NyushiMath.area_between (f := fun x ↦ f (max x 2))
    (g := fun x ↦ (2 * x - 2) / √3) (by norm_num) hu.integrableOn_Icc hv.integrableOn_Icc ?_,
    intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (hu.intervalIntegrable _ _)]
  · congr 1
    · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable _ _) (by simp),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
        div_eq_iff hs.ne', smul_eq_mul]
      linarith
    · -- 1 ≦ x ≦ 2 では下側の境界は x 軸
      rw [← intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 1 2)
        (hu.intervalIntegrable 2 4)]
      have h2 : f 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by rw [f_sq le_rfl]; norm_num)
      have e1 : ∫ x in (1 : ℝ)..2, f (max x 2) = ∫ x in (1 : ℝ)..2, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le (by norm_num)] at hx
          simp only [max_eq_right hx.2, h2]
      have e2 : ∫ x in (2 : ℝ)..4, f (max x 2) = ∫ x in (2 : ℝ)..4, f x :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le (by norm_num)] at hx
          simp only [max_eq_left hx.1]
      rw [e1, e2, intervalIntegral.integral_zero, zero_add]
  · rintro x ⟨hx1, hx4⟩
    refine (lower_le_iff (by linarith)).2 ⟨div_nonneg (by linarith) hs.le, ?_⟩
    rw [div_pow, h3, le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (x - 4)]

/-- t = log(2 + √3) のとき eᵗ = 2 + √3，e⁻ᵗ = 2 - √3。 -/
theorem exp_log_two_add_sqrt :
    exp (log (2 + √3)) = 2 + √3 ∧ exp (-log (2 + √3)) = 2 - √3 := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpos : 0 < 2 + √3 := by positivity
  refine ⟨exp_log hpos, ?_⟩
  rw [exp_neg, exp_log hpos]
  exact inv_eq_of_mul_eq_one_right (by linarith)

/-- x = eᵗ + e⁻ᵗ と置換すると ∫₂⁴ f(x) dx = ∫₀^{log(2 + √3)} (e²ᵗ + e⁻²ᵗ - 2) dt。 -/
theorem integral_f_eq_integral_exp :
    ∫ x in 2..4, f x = ∫ t in 0..log (2 + √3), (exp (2 * t) + exp (-2 * t) - 2) := by
  have hT : 0 ≤ log (2 + √3) := log_nonneg (by linarith [sqrt_nonneg 3])
  have hd (t : ℝ) : HasDerivAt (fun t ↦ exp t + exp (-t)) (exp t - exp (-t)) t := by
    simpa [sub_eq_add_neg] using (hasDerivAt_exp t).fun_add (hasDerivAt_neg t).exp
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := log (2 + √3))
    (fun t _ ↦ hd t) (by fun_prop) continuous_f
  rw [exp_log_two_add_sqrt.1, exp_log_two_add_sqrt.2, neg_zero, exp_zero,
    show (1 : ℝ) + 1 = 2 by norm_num, show 2 + √3 + (2 - √3) = 4 by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT] at ht
  have h1 : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp (2 * t) = exp t ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have h3 : exp (-2 * t) = exp (-t) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  simp only [Function.comp_apply, f_exp_add_exp ht.1, h2, h3]
  linear_combination -2 * h1

/-- C の下の面積は ∫₂⁴ f(x) dx = 4√3 - 2 log(2 + √3)。 -/
theorem integral_f : ∫ x in 2..4, f x = 4 * √3 - 2 * log (2 + √3) := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ exp (2 * t) / 2 - exp (-2 * t) / 2 - 2 * t)
      (exp (2 * t) + exp (-2 * t) - 2) t := by
    convert ((((hasDerivAt_id' t).const_mul 2).exp.div_const 2).fun_sub
      (((hasDerivAt_id' t).const_mul (-2)).exp.div_const 2)).fun_sub
      ((hasDerivAt_id' t).const_mul 2) using 1
    ring
  obtain ⟨h1, h2⟩ := exp_log_two_add_sqrt
  have h3 : exp (2 * log (2 + √3)) = (2 + √3) ^ 2 := by
    rw [← h1, ← exp_natCast_mul, h1]; norm_num
  have h4 : exp (-2 * log (2 + √3)) = (2 - √3) ^ 2 := by
    rw [← h2, ← exp_natCast_mul]; congr 1; push_cast; ring
  rw [integral_f_eq_integral_exp, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦ exp (2 * t) + exp (-2 * t) - 2).intervalIntegrable _ _),
    h3, h4]
  simp only [mul_zero, exp_zero]
  ring

/-- (3) 直線 ℓ，曲線 C および x 軸によって囲まれる部分の面積は 2 log(2 + √3) - √3。 -/
theorem part3 {ℓ : Set (ℝ × ℝ)} {A : ℝ × ℝ} (h : IsEll ℓ A) :
    (volume (region ℓ)).toReal = 2 * log (2 + √3) - √3 := by
  rw [(part1.1 h).1, area_eq_sub_integral, integral_f]
  ring

namespace Alt.HorizontalSlice

/-- 囲まれる部分は，0 ≦ y ≦ 2√3 で，ℓ：x = 1 + (√3/2)y の右，C：x = √(y² + 4) の左の部分である。 -/
theorem region_eq : region {p | 2 * p.1 - √3 * p.2 = 2} =
    {p | p.2 ∈ Icc 0 (2 * √3) ∧ p.1 ∈ Icc (1 + √3 / 2 * p.2) √(p.2 ^ 2 + 4)} := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  rw [Problem03.region_eq]
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨hx1, hx4⟩, h1, h2⟩
    rw [lower_le_iff (by linarith)] at h1
    rw [le_div_iff₀ hs] at h2
    refine ⟨⟨h1.1, ?_⟩, by linarith, le_sqrt_of_sq_le (by linarith)⟩
    nlinarith
  · rintro ⟨⟨hy0, hy⟩, h1, h2⟩
    have hsy : 0 ≤ √3 * y := mul_nonneg hs.le hy0
    have hx : 1 ≤ x := by linarith
    have hxy : x ^ 2 ≤ y ^ 2 + 4 := (le_sqrt (by linarith) (by positivity)).1 h2
    have hy2 := pow_le_pow_left₀ hy0 hy 2
    refine ⟨⟨hx, ?_⟩, (lower_le_iff (by linarith)).2 ⟨hy0, by linarith⟩, ?_⟩
    · nlinarith
    · rw [le_div_iff₀ hs]
      linarith

/-- √(y² + 4) の原始関数は (y√(y² + 4))/2 + 2 log(y + √(y² + 4))（y ≧ 0 で示す）。 -/
theorem hasDerivAt_antideriv {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun y ↦ y * √(y ^ 2 + 4) / 2 + 2 * log (y + √(y ^ 2 + 4))) √(y ^ 2 + 4) y := by
  have hpos : 0 < y ^ 2 + 4 := by positivity
  have hr : 0 < √(y ^ 2 + 4) := sqrt_pos.2 hpos
  have hsq := sq_sqrt hpos.le
  have hsum : 0 < y + √(y ^ 2 + 4) := by linarith
  have h1 : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 + 4)) (y / √(y ^ 2 + 4)) y := by
    have h : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 4) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const 4
    convert h.sqrt hpos.ne' using 1
    rw [mul_div_mul_left _ _ two_ne_zero]
  convert (((hasDerivAt_id' y).fun_mul h1).div_const 2).fun_add
    ((((hasDerivAt_id' y).fun_add h1).log hsum.ne').const_mul 2) using 1
  set r := √(y ^ 2 + 4)
  have hr' := hr.ne'
  have hsum' := hsum.ne'
  field_simp
  linear_combination (y + r) * hsq

/-- (3) 別解（y で積分）：直線 ℓ，曲線 C および x 軸によって囲まれる部分の面積は
2 log(2 + √3) - √3。 -/
theorem part3 {ℓ : Set (ℝ × ℝ)} {A : ℝ × ℝ} (h : IsEll ℓ A) :
    (volume (region ℓ)).toReal = 2 * log (2 + √3) - √3 := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  have hf : Continuous fun y : ℝ ↦ 1 + √3 / 2 * y := by fun_prop
  have hg : Continuous fun y : ℝ ↦ √(y ^ 2 + 4) := by fun_prop
  -- √(y² + 4) の積分
  have e1 : ∫ y in 0..2 * √3, √(y ^ 2 + 4) = 4 * √3 + 2 * log (2 + √3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hasDerivAt_antideriv (by
      rw [uIcc_of_le (by positivity)] at hy
      exact hy.1)) (hg.intervalIntegrable _ _)]
    have h4 : √((2 * √3) ^ 2 + 4) = 4 := by
      rw [show (2 * √3) ^ 2 + 4 = 4 ^ 2 by linarith [mul_pow 2 √3 2], sqrt_sq (by norm_num)]
    have h2 : √((0 : ℝ) ^ 2 + 4) = 2 := by
      rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [h4, h2, show 2 * √3 + 4 = 2 * (2 + √3) by ring, log_mul two_ne_zero (by positivity),
      zero_add]
    ring
  -- 1 + (√3/2)y の積分
  have e2 : ∫ y in 0..2 * √3, (1 + √3 / 2 * y) = 5 * √3 := by
    rw [intervalIntegral.integral_add (by simp)
      ((by fun_prop : Continuous fun y : ℝ ↦ √3 / 2 * y).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    linear_combination √3 * h3
  rw [(part1.1 h).1, region_eq, NyushiMath.area_between_y (f := fun y ↦ 1 + √3 / 2 * y)
    (g := fun y ↦ √(y ^ 2 + 4)) (by positivity) hf.integrableOn_Icc hg.integrableOn_Icc ?_,
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _), e1, e2]
  · ring
  · -- (y² + 4) - (1 + (√3/2)y)² = (y/2 - √3)² ≧ 0
    intro y _
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (y / 2 - √3)]

end Alt.HorizontalSlice

namespace Alt.Sector

/-- 原点 O，点 T(4, 2√3) を結ぶ線分 OT と x 軸，曲線 C で囲まれる扇形：0 ≦ y ≦ 2√3 で，
OT：x = (2/√3)y の右，C：x = √(y² + 4) の左の部分。 -/
def sector : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc 0 (2 * √3) ∧ p.1 ∈ Icc (2 / √3 * p.2) √(p.2 ^ 2 + 4)}

/-- 0 ≦ y ≦ 2√3 で，線分 OT：x = (2/√3)y は ℓ：x = 1 + (√3/2)y の左，ℓ は C：x = √(y² + 4) の左に
ある。 -/
theorem le_line_le {y : ℝ} (hy : y ∈ Icc 0 (2 * √3)) :
    2 / √3 * y ≤ 1 + √3 / 2 * y ∧ 1 + √3 / 2 * y ≤ √(y ^ 2 + 4) := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith [hy.2]
  · -- (y² + 4) - (1 + (√3/2)y)² = (y/2 - √3)² ≧ 0
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (y / 2 - √3)]

/-- E(1, 0) とする。囲まれる部分に △OET（面積 (1/2)・1・2√3 = √3）を合わせると扇形になる：
(囲まれる部分の面積) + √3 = (扇形の面積)。 -/
theorem area_add_triangle :
    (volume (region {p | 2 * p.1 - √3 * p.2 = 2})).toReal + √3 = (volume sector).toReal := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  have hO : Continuous fun y : ℝ ↦ 2 / √3 * y := by fun_prop
  have hℓ : Continuous fun y : ℝ ↦ 1 + √3 / 2 * y := by fun_prop
  have hC : Continuous fun y : ℝ ↦ √(y ^ 2 + 4) := by fun_prop
  -- △OET の面積
  have htri : ∫ y in 0..2 * √3, (1 + √3 / 2 * y - 2 / √3 * y) = √3 := by
    rw [intervalIntegral.integral_congr (g := fun y ↦ 1 - 1 / (2 * √3) * y) fun y _ ↦ by
        field_simp
        linear_combination y * h3,
      intervalIntegral.integral_sub (by simp)
        ((by fun_prop : Continuous fun y : ℝ ↦ 1 / (2 * √3) * y).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
    ring
  rw [Alt.HorizontalSlice.region_eq, sector,
    NyushiMath.area_between_y (f := fun y ↦ 1 + √3 / 2 * y) (g := fun y ↦ √(y ^ 2 + 4))
      (by positivity) hℓ.integrableOn_Icc hC.integrableOn_Icc fun y hy ↦ (le_line_le hy).2,
    NyushiMath.area_between_y (f := fun y ↦ 2 / √3 * y) (g := fun y ↦ √(y ^ 2 + 4))
      (by positivity) hO.integrableOn_Icc hC.integrableOn_Icc
      fun y hy ↦ (le_line_le hy).1.trans (le_line_le hy).2]
  nth_rw 3 [← htri]
  rw [← intervalIntegral.integral_add ((hC.fun_sub hℓ).intervalIntegrable _ _)
    ((hℓ.fun_sub hO).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- (u, v) = (x + y, x - y) で表される1次変換。 -/
noncomputable def uv : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 1; 1, -1]

/-- u = x + y，v = x - y。 -/
theorem uv_apply (p : ℝ × ℝ) : uv p = (p.1 + p.2, p.1 - p.2) := by
  simp [uv, Matrix.toLin_finTwoProd_apply, sub_eq_add_neg]

/-- (u, v) 平面での扇形：双曲線 uv = 4 の 2 ≦ u ≦ 4 + 2√3 の部分と，その両端 (2, 2)，
(4 + 2√3, 4 - 2√3) を原点と結ぶ2つの線分で囲まれた部分。0 ≦ u ≦ 4 + 2√3 で，直線
v = (2 - √3)²u の上，直線 v = u（u ≦ 2）と曲線 v = 4/u（u ≧ 2）の下にある
（上側の境界は v = min(u, 4/max(u, 2)) と書ける）。 -/
def uvSector : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc 0 (4 + 2 * √3) ∧ q.2 ∈ Icc ((2 - √3) ^ 2 * q.1) (min q.1 (4 / max q.1 2))}

/-- C：x² - y² = 4 は uv = 4 にうつり，扇形は (u, v) 平面の扇形にうつる。 -/
theorem sector_eq : sector = uv ⁻¹' uvSector := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  have hs2 : 0 < 2 - √3 := by nlinarith
  ext ⟨x, y⟩
  -- 直線 v = (2 - √3)²u は OT：√3 x = 2y
  have hOT : x - y - (2 - √3) ^ 2 * (x + y) = 2 * (2 - √3) * (√3 * x - 2 * y) := by
    linear_combination (x - y) * h3
  have hmax : 0 < max (x + y) 2 := two_pos.trans_le (le_max_right _ _)
  simp only [sector, uvSector, mem_preimage, uv_apply, Set.mem_ofPred_eq, mem_Icc, le_min_iff,
    le_div_iff₀ hmax, div_mul_eq_mul_div, div_le_iff₀ hs]
  constructor
  · rintro ⟨⟨hy0, hy⟩, h1, h2⟩
    have hx : 0 ≤ x := by nlinarith
    have hxy : x ^ 2 ≤ y ^ 2 + 4 := (le_sqrt hx (by positivity)).1 h2
    have hx4 : x ≤ 4 := by nlinarith [pow_le_pow_left₀ hy0 hy 2]
    have h : 0 ≤ 2 * (2 - √3) * (√3 * x - 2 * y) := mul_nonneg (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, ?_⟩
    rcases le_total (x + y) 2 with hu | hu
    · rw [max_eq_right hu]
      linarith
    · rw [max_eq_left hu]
      linarith
  · rintro ⟨⟨hu0, hu⟩, h1, h2, h4⟩
    have hy0 : 0 ≤ y := by linarith
    have h : 0 ≤ 2 * (2 - √3) * (√3 * x - 2 * y) := by linarith
    have hT : 2 * y ≤ √3 * x := by linarith [nonneg_of_mul_nonneg_right h (by linarith)]
    have hx : 0 ≤ x := by
      by_contra! hx
      nlinarith
    have hv : 0 ≤ x - y := (mul_nonneg (sq_nonneg _) hu0).trans h1
    have hxy : x ^ 2 ≤ y ^ 2 + 4 := by
      linarith [mul_le_mul_of_nonneg_left (le_max_left (x + y) 2) hv]
    have hx4 : x ≤ 4 := by nlinarith [pow_le_pow_left₀ (by linarith) hT 2]
    exact ⟨⟨hy0, by nlinarith⟩, by linarith, le_sqrt_of_sq_le hxy⟩

/-- (u, v) 平面の面積はもとの平面の 2 倍（1次変換の行列式は -2）。 -/
theorem area_sector : (volume sector).toReal = 1 / 2 * (volume uvSector).toReal := by
  have hdet : LinearMap.det uv = -2 := by
    rw [uv, LinearMap.det_toLin, Matrix.det_fin_two_of]
    norm_num
  rw [sector_eq, Measure.addHaar_preimage_linearMap _ (by rw [hdet]; norm_num), hdet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num

/-- (u, v) 平面の扇形の面積は，曲線 v = 4/u の下の面積に等しい：曲線上の点 (u, 4/u) と原点，点 (u, 0)
を頂点とする三角形の面積はどこでも 2 なので，左端の三角形を加えて右端の三角形を引けばよい。 -/
theorem area_uvSector : (volume uvSector).toReal = ∫ u in 2..4 + 2 * √3, 4 / u := by
  have h3 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : 0 < √3 := by positivity
  have hs2 : 0 < 2 - √3 := by nlinarith
  have hmax : ∀ u : ℝ, 0 < max u 2 := fun u ↦ two_pos.trans_le (le_max_right _ _)
  have hf : Continuous fun u : ℝ ↦ (2 - √3) ^ 2 * u := by fun_prop
  have hg : Continuous fun u : ℝ ↦ min u (4 / max u 2) :=
    continuous_id.min (continuous_const.div (by fun_prop) fun u ↦ (hmax u).ne')
  -- 左端の三角形：u ≦ 2 では上側の境界は v = u
  have h₁ : ∫ u in (0 : ℝ)..2, min u (4 / max u 2) = 2 := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ u) fun u hu ↦ by
      rw [uIcc_of_le zero_le_two] at hu
      simp only [max_eq_right hu.2]
      exact min_eq_left (by linarith [hu.2]), integral_id]
    norm_num
  -- u ≧ 2 では上側の境界は v = 4/u
  have h₂ : ∫ u in 2..4 + 2 * √3, min u (4 / max u 2) = ∫ u in 2..4 + 2 * √3, 4 / u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le (by linarith)] at hu
      have hu2 : 2 ≤ u := hu.1
      simp only [max_eq_left hu2]
      refine min_eq_right ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  -- 右端の三角形
  have h₄ : ((2 - √3) * (4 + 2 * √3)) ^ 2 = 4 := by
    rw [show (2 - √3) * (4 + 2 * √3) = 2 by linear_combination -2 * h3]
    norm_num
  have h₃ : ∫ u in 0..4 + 2 * √3, (2 - √3) ^ 2 * u = 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    linear_combination h₄ / 2
  rw [uvSector, NyushiMath.area_between (f := fun u ↦ (2 - √3) ^ 2 * u)
    (g := fun u ↦ min u (4 / max u 2)) (by positivity) hf.integrableOn_Icc hg.integrableOn_Icc ?_,
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 2)
      (hg.intervalIntegrable 2 _), h₁, h₂, h₃, add_sub_cancel_left]
  · -- 0 ≦ u ≦ 4 + 2√3 で直線 v = (2 - √3)²u は上側の境界の下にある
    rintro u ⟨hu0, hu⟩
    have hk : (2 - √3) ^ 2 ≤ 1 := by nlinarith
    refine le_min (mul_le_of_le_one_left hu0 hk) ((le_div_iff₀ (hmax u)).2 ?_)
    rcases le_total u 2 with h | h
    · rw [max_eq_right h]
      nlinarith [mul_le_of_le_one_left hu0 hk]
    · rw [max_eq_left h, mul_assoc, ← sq, ← mul_pow, ← h₄]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hu hs2.le) 2

/-- (3) 別解（双曲線の扇形）：直線 ℓ，曲線 C および x 軸によって囲まれる部分の面積は
2 log(2 + √3) - √3。 -/
theorem part3 {ℓ : Set (ℝ × ℝ)} {A : ℝ × ℝ} (h : IsEll ℓ A) :
    (volume (region ℓ)).toReal = 2 * log (2 + √3) - √3 := by
  have hint : ∫ u in 2..4 + 2 * √3, 4 / u = 4 * log (2 + √3) := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ 4 * (1 / u)) fun u _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_one_div_of_pos two_pos (by positivity)]
    congr 2
    ring
  have hS := area_add_triangle
  rw [area_sector, area_uvSector, hint] at hS
  rw [(part1.1 h).1]
  linarith

end Alt.Sector

end NyushiMath.OMPU.Y2025.LateMedicine.Problem03
