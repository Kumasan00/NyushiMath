module

public import Mathlib
import NyushiMath.Lib.Limit
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Vieta

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem02

open Set Filter Topology

/-- 二次方程式 (a + 1)x² - 4(a + 2)x + 2(a + 1) = 0 の左辺。 -/
def f (a x : ℝ) : ℝ := (a + 1) * x ^ 2 - 4 * (a + 2) * x + 2 * (a + 1)

/-- 方程式の解を α，β とする：解全体が {α, β}。 -/
def IsRoots (a α β : ℝ) : Prop := {x : ℝ | f a x = 0} = {α, β}

/-- (3) の対象：|a| < 1，α < β のときに α がとりうる値全体。 -/
def alphaValues : Set ℝ := {α | ∃ a β, |a| < 1 ∧ IsRoots a α β ∧ α < β}

/-- (3) の対象：|a| < 1，α < β のときに β がとりうる値全体。 -/
def betaValues : Set ℝ := {β | ∃ a α, |a| < 1 ∧ IsRoots a α β ∧ α < β}

/-- |a| < 1 のとき a + 1 > 0（方程式は二次方程式である）。 -/
theorem add_one_pos {a : ℝ} (ha : |a| < 1) : 0 < a + 1 := by
  linarith [(abs_lt.1 ha).1]

/-- |a| < 1 のとき，判別式 D について D/4 = 4(a + 2)² - 2(a + 1)² = 2(a + 3)² - 4 > 0。 -/
theorem discrim_pos {a : ℝ} (ha : |a| < 1) :
    0 < (-2 * (a + 2)) ^ 2 - (a + 1) * (2 * (a + 1)) := by
  have h : (-2 * (a + 2)) ^ 2 - (a + 1) * (2 * (a + 1)) = 2 * (a + 3) ^ 2 - 4 := by ring
  rw [h]
  nlinarith [add_one_pos ha]

/-- 解と係数の関係の逆：α + β = 4(a + 2)/(a + 1)，αβ = 2 なら，方程式の解は α，β。 -/
theorem isRoots_of_add_eq_of_mul_eq {a α β : ℝ} (ha : |a| < 1)
    (hs : α + β = 4 * (a + 2) / (a + 1)) (hp : α * β = 2) : IsRoots a α β := by
  have ha' := (add_one_pos ha).ne'
  rw [eq_div_iff ha'] at hs
  have hf (x : ℝ) : f a x = (a + 1) * ((x - α) * (x - β)) := by
    unfold f
    linear_combination x * hs - (a + 1) * hp
  ext x
  simp only [mem_ofPred_eq, hf, mul_eq_zero, ha', false_or, sub_eq_zero, mem_insert_iff,
    mem_singleton_iff]

/-- a が |a| < 1 の範囲を動くとき，t = 4(a + 2)/(a + 1) = 4 + 4/(a + 1) のとりうる値の範囲は
t > 6。 -/
theorem exists_eq_iff (t : ℝ) : (∃ a, |a| < 1 ∧ t = 4 * (a + 2) / (a + 1)) ↔ 6 < t := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [lt_div_iff₀ (add_one_pos ha)]
    linarith [(abs_lt.1 ha).2]
  · intro ht
    have ht' : 0 < t - 4 := by linarith
    have h₁ : 0 < 4 / (t - 4) := by positivity
    have h₂ : 4 / (t - 4) < 2 := by
      rw [div_lt_iff₀ ht']
      linarith
    refine ⟨4 / (t - 4) - 1, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [eq_div_iff (by linarith)]
    field_simp
    ring

/-- t > 6 のとき t² - 8 > 0。 -/
theorem sq_sub_eight_pos {t : ℝ} (ht : 6 < t) : 0 < t ^ 2 - 8 := by
  nlinarith

/-- t² - 8 > 0 とする。α + β = t，αβ = 2，α < β となるのは，α = (t - √(t² - 8))/2，
β = (t + √(t² - 8))/2 のとき。 -/
theorem add_eq_and_mul_eq_iff {t α β : ℝ} (ht : 0 < t ^ 2 - 8) :
    (α + β = t ∧ α * β = 2 ∧ α < β) ↔
      α = (t - √(t ^ 2 - 8)) / 2 ∧ β = (t + √(t ^ 2 - 8)) / 2 := by
  have hr := Real.sqrt_pos.2 ht
  have hsq := Real.sq_sqrt ht.le
  constructor
  · rintro ⟨rfl, hp, hlt⟩
    have h : √((α + β) ^ 2 - 8) = β - α := by
      rw [show (α + β) ^ 2 - 8 = (β - α) ^ 2 by linear_combination 4 * hp]
      exact Real.sqrt_sq (by linarith)
    rw [h]
    constructor <;> ring
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by linear_combination (-1 / 4 : ℝ) * hsq, by linarith⟩

/-- |a| < 1 の各 a に対して，方程式の解 α，β（α < β）が存在する。 -/
theorem exists_isRoots :
    ∃ α β : ℝ → ℝ, ∀ a, |a| < 1 → IsRoots a (α a) (β a) ∧ α a < β a := by
  refine ⟨fun a ↦ (4 * (a + 2) / (a + 1) - √((4 * (a + 2) / (a + 1)) ^ 2 - 8)) / 2,
    fun a ↦ (4 * (a + 2) / (a + 1) + √((4 * (a + 2) / (a + 1)) ^ 2 - 8)) / 2, fun a ha ↦ ?_⟩
  have ht := (exists_eq_iff _).1 ⟨a, ha, rfl⟩
  obtain ⟨hs, hp, hlt⟩ := (add_eq_and_mul_eq_iff (sq_sub_eight_pos ht)).2 ⟨rfl, rfl⟩
  exact ⟨isRoots_of_add_eq_of_mul_eq ha hs hp, hlt⟩

/-- (1) |a| < 1 のとき，方程式は異なる2つの実数解をもつ。 -/
theorem part1 {a : ℝ} (ha : |a| < 1) : {x : ℝ | f a x = 0}.encard = 2 := by
  have h : {x : ℝ | f a x = 0} =
      {x | (a + 1) * x ^ 2 + 2 * (-2 * (a + 2)) * x + 2 * (a + 1) = 0} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, f]
    ring_nf
  rw [h, NyushiMath.encard_quadratic_eq_zero_two_mul (add_one_pos ha).ne',
    ite_eq_left (discrim_pos ha)]

/-- 解と係数の関係：α + β = 4(a + 2)/(a + 1)，αβ = 2。 -/
theorem add_eq_and_mul_eq_of_isRoots {a α β : ℝ} (ha : |a| < 1) (h : IsRoots a α β) :
    α + β = 4 * (a + 2) / (a + 1) ∧ α * β = 2 := by
  have ha' := (add_one_pos ha).ne'
  -- (1) より α ≠ β。
  have hne : α ≠ β := by
    rintro rfl
    have h₂ := part1 ha
    rw [h, pair_eq_singleton, encard_singleton] at h₂
    norm_num at h₂
  have hα : f a α = 0 := h.symm.subset (mem_insert _ _)
  have hβ : f a β = 0 := h.symm.subset (mem_insert_of_mem _ rfl)
  unfold f at hα hβ
  obtain ⟨hs, hp⟩ := NyushiMath.vieta_quadratic (b := -(4 * (a + 2))) (c := 2 * (a + 1)) ha' hne
    (by linear_combination hα) (by linear_combination hβ)
  rw [neg_neg] at hs
  exact ⟨hs, hp.trans (mul_div_cancel_right₀ 2 ha')⟩

/-- (2) |a| < 1 の各 a に対する方程式の解を α，β とすると，a → -1+0 のとき α + β → +∞。 -/
theorem part2 {α β : ℝ → ℝ} (h : ∀ a, |a| < 1 → IsRoots a (α a) (β a)) :
    Tendsto (fun a ↦ α a + β a) (𝓝[>] (-1)) atTop := by
  have hlim : Tendsto (fun a : ℝ ↦ 4 * (a + 2) / (a + 1)) (𝓝[>] (-1)) atTop := by
    have h₁ : Tendsto (fun a : ℝ ↦ 4 * (a + 2)) (𝓝[>] (-1)) (𝓝 (4 * (-1 + 2))) :=
      (by fun_prop : Continuous fun a : ℝ ↦ 4 * (a + 2)).continuousWithinAt.tendsto
    have h₂ : Tendsto (fun a : ℝ ↦ a + 1) (𝓝[>] (-1)) (𝓝 (-1 + 1)) :=
      (by fun_prop : Continuous fun a : ℝ ↦ a + 1).continuousWithinAt.tendsto
    rw [neg_add_cancel] at h₂
    refine NyushiMath.tendsto_div_atTop_of_pos_of_pos (by norm_num) h₁ h₂ ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    linarith [mem_Ioi.1 ha]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with a ha
  exact (add_eq_and_mul_eq_of_isRoots (abs_lt.2 ha) (h a (abs_lt.2 ha))).1.symm

/-- |a| < 1，α < β を満たす解の組は，t > 6 を用いて α = (t - √(t² - 8))/2，
β = (t + √(t² - 8))/2 と表される組。 -/
theorem exists_isRoots_iff (α β : ℝ) :
    (∃ a, |a| < 1 ∧ IsRoots a α β ∧ α < β) ↔
      ∃ t, 6 < t ∧ (t - √(t ^ 2 - 8)) / 2 = α ∧ (t + √(t ^ 2 - 8)) / 2 = β := by
  constructor
  · rintro ⟨a, ha, h, hlt⟩
    obtain ⟨hs, hp⟩ := add_eq_and_mul_eq_of_isRoots ha h
    have ht := (exists_eq_iff _).1 ⟨a, ha, rfl⟩
    obtain ⟨hα, hβ⟩ := (add_eq_and_mul_eq_iff (sq_sub_eight_pos ht)).1 ⟨hs, hp, hlt⟩
    exact ⟨_, ht, hα.symm, hβ.symm⟩
  · rintro ⟨t, ht, hα, hβ⟩
    obtain ⟨hs, hp, hlt⟩ := (add_eq_and_mul_eq_iff (sq_sub_eight_pos ht)).2 ⟨hα.symm, hβ.symm⟩
    obtain ⟨a, ha, rfl⟩ := (exists_eq_iff t).2 ht
    exact ⟨a, ha, isRoots_of_add_eq_of_mul_eq ha hs hp, hlt⟩

/-- t ≧ 6 のとき 0 < √(t² - 8) < t。 -/
theorem sqrt_pos_and_lt {t : ℝ} (ht : 6 ≤ t) : 0 < √(t ^ 2 - 8) ∧ √(t ^ 2 - 8) < t :=
  ⟨Real.sqrt_pos.2 (by nlinarith), (Real.sqrt_lt' (by linarith)).2 (by linarith)⟩

/-- t ≧ 6 のとき，√(t² - 8) の導関数は t/√(t² - 8)。 -/
theorem hasDerivAt_sqrt {t : ℝ} (ht : 6 ≤ t) :
    HasDerivAt (fun t : ℝ ↦ √(t ^ 2 - 8)) (t / √(t ^ 2 - 8)) t := by
  have hr := (sqrt_pos_and_lt ht).1
  convert ((hasDerivAt_pow 2 t).sub_const 8).sqrt (Real.sqrt_pos.1 hr).ne' using 1
  field_simp
  norm_num [mul_comm]

/-- α = (t - √(t² - 8))/2 は t ≧ 6 で単調に減少する（dα/dt = (√(t² - 8) - t)/(2√(t² - 8)) < 0）。 -/
theorem strictAntiOn_alpha :
    StrictAntiOn (fun t : ℝ ↦ (t - √(t ^ 2 - 8)) / 2) (Ici 6) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 6) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht
  obtain ⟨hr, hlt⟩ := sqrt_pos_and_lt ht.le
  have hd : HasDerivAt (fun t : ℝ ↦ (t - √(t ^ 2 - 8)) / 2) ((1 - t / √(t ^ 2 - 8)) / 2) t :=
    ((hasDerivAt_id' t).sub (hasDerivAt_sqrt ht.le)).div_const 2
  rw [hd.deriv]
  linarith [(one_lt_div hr).2 hlt]

/-- β = (t + √(t² - 8))/2 は t ≧ 6 で単調に増加する（dβ/dt = (√(t² - 8) + t)/(2√(t² - 8)) > 0）。 -/
theorem strictMonoOn_beta :
    StrictMonoOn (fun t : ℝ ↦ (t + √(t ^ 2 - 8)) / 2) (Ici 6) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 6) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht
  obtain ⟨hr, _⟩ := sqrt_pos_and_lt ht.le
  have hd : HasDerivAt (fun t : ℝ ↦ (t + √(t ^ 2 - 8)) / 2) ((1 + t / √(t ^ 2 - 8)) / 2) t :=
    ((hasDerivAt_id' t).add (hasDerivAt_sqrt ht.le)).div_const 2
  rw [hd.deriv]
  have : 0 < t := by linarith
  positivity

/-- t → ∞ のとき β = (t + √(t² - 8))/2 → ∞。 -/
theorem tendsto_beta : Tendsto (fun t : ℝ ↦ (t + √(t ^ 2 - 8)) / 2) atTop atTop :=
  (tendsto_atTop_add_right_of_le _ 0 tendsto_id fun _ ↦ Real.sqrt_nonneg _).atTop_div_const two_pos

/-- t → ∞ のとき α = (t - √(t² - 8))/2 = 4/(t + √(t² - 8)) → 0。 -/
theorem tendsto_alpha : Tendsto (fun t : ℝ ↦ (t - √(t ^ 2 - 8)) / 2) atTop (𝓝 0) := by
  refine (tendsto_beta.const_div_atTop 2).congr' ?_
  filter_upwards [eventually_ge_atTop 6] with t ht
  obtain ⟨hr, hlt⟩ := sqrt_pos_and_lt ht
  have hpos : 0 < (t + √(t ^ 2 - 8)) / 2 := by linarith
  rw [div_eq_iff hpos.ne']
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (Real.sqrt_pos.1 hr).le

/-- t = 6 のとき √(t² - 8) = 2√7（α = 3 - √7，β = 3 + √7）。 -/
theorem sqrt_at_six : √((6 : ℝ) ^ 2 - 8) = 2 * √7 := by
  rw [show (6 : ℝ) ^ 2 - 8 = 2 ^ 2 * 7 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- t > 6 のとき α = (t - √(t² - 8))/2 のとりうる値の範囲は 0 < α < 3 - √7。 -/
theorem image_alpha : (fun t : ℝ ↦ (t - √(t ^ 2 - 8)) / 2) '' Ioi 6 = Ioo 0 (3 - √7) := by
  have h₆ : ((6 : ℝ) - √(6 ^ 2 - 8)) / 2 = 3 - √7 := by
    rw [sqrt_at_six]
    ring
  rw [← h₆]
  apply subset_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, strictAntiOn_alpha self_mem_Ici (mem_Ici.2 (le_of_lt ht)) ht⟩
    linarith [(sqrt_pos_and_lt (le_of_lt ht)).2]
  · -- 連続だから，t = 6 での値と t → ∞ での極限 0 の間の値をすべてとる。
    intro y hy
    obtain ⟨t, ht, rfl⟩ := isPreconnected_Ici.intermediate_value_Ioc self_mem_Ici
      (le_principal_iff.2 (Ici_mem_atTop (6 : ℝ))) (by fun_prop) tendsto_alpha ⟨hy.1, hy.2.le⟩
    exact ⟨t, lt_of_le_of_ne ht fun h ↦ hy.2.ne (by rw [h]), rfl⟩

/-- t > 6 のとき β = (t + √(t² - 8))/2 のとりうる値の範囲は 3 + √7 < β。 -/
theorem image_beta : (fun t : ℝ ↦ (t + √(t ^ 2 - 8)) / 2) '' Ioi 6 = Ioi (3 + √7) := by
  rw [ContinuousOn.image_Ioi_of_strictMonoOn (by fun_prop) strictMonoOn_beta tendsto_beta,
    sqrt_at_six]
  congr 1
  ring

/-- (3) α < β としたとき，α のとりうる値の範囲は 0 < α < 3 - √7，β のとりうる値の範囲は
3 + √7 < β。 -/
theorem part3 : alphaValues = Ioo 0 (3 - √7) ∧ betaValues = Ioi (3 + √7) := by
  rw [← image_alpha, ← image_beta]
  constructor
  · ext α
    simp only [alphaValues, mem_ofPred_eq, mem_image, mem_Ioi]
    rw [exists_comm]
    simp only [exists_isRoots_iff]
    exact ⟨fun ⟨_, t, ht, hα, _⟩ ↦ ⟨t, ht, hα⟩, fun ⟨t, ht, hα⟩ ↦ ⟨_, t, ht, hα, rfl⟩⟩
  · ext β
    simp only [betaValues, mem_ofPred_eq, mem_image, mem_Ioi]
    rw [exists_comm]
    simp only [exists_isRoots_iff]
    exact ⟨fun ⟨_, t, ht, _, hβ⟩ ↦ ⟨t, ht, hβ⟩, fun ⟨t, ht, hβ⟩ ↦ ⟨_, t, ht, rfl, hβ⟩⟩

namespace Alt.ExistsParameter

/-- x が |a| < 1 を満たすある a について方程式の解となるのは，x > 0，x² - 6x + 2 > 0 のとき。
方程式を a について整理した (a + 1)(x² - 4x + 2) = 4x を 0 < a + 1 < 2 の範囲で解く。 -/
theorem exists_f_eq_zero_iff (x : ℝ) :
    (∃ a, |a| < 1 ∧ f a x = 0) ↔ 0 < x ∧ 0 < x ^ 2 - 6 * x + 2 := by
  have hf (a : ℝ) : f a x = (a + 1) * (x ^ 2 - 4 * x + 2) - 4 * x := by
    unfold f
    ring
  constructor
  · rintro ⟨a, ha, h⟩
    have h₁ := add_one_pos ha
    have h₂ := (abs_lt.1 ha).2
    rw [hf, sub_eq_zero] at h
    -- x ≦ 0 なら x² - 4x + 2 > 0 となり，左辺は正，右辺は 0 以下で矛盾。
    have hx : 0 < x := by
      by_contra! hx
      have : 0 < (a + 1) * (x ^ 2 - 4 * x + 2) := mul_pos h₁ (by nlinarith)
      linarith
    -- x > 0 なら x² - 4x + 2 > 0 で，a + 1 < 2 から 4x < 2(x² - 4x + 2)。
    have hq : 0 < x ^ 2 - 4 * x + 2 := (pos_iff_pos_of_mul_pos (by linarith)).1 h₁
    exact ⟨hx, by nlinarith⟩
  · rintro ⟨hx, h⟩
    have hq : 0 < x ^ 2 - 4 * x + 2 := by linarith
    have h₁ : 0 < 4 * x / (x ^ 2 - 4 * x + 2) := by positivity
    have h₂ : 4 * x / (x ^ 2 - 4 * x + 2) < 2 := by
      rw [div_lt_iff₀ hq]
      linarith
    refine ⟨4 * x / (x ^ 2 - 4 * x + 2) - 1, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [hf, sub_add_cancel, div_mul_cancel₀ _ hq.ne', sub_self]

/-- x ≠ 0 が方程式の1つの解なら，解の積が 2 だから解は x と 2/x。 -/
theorem isRoots_of_f_eq_zero {a x : ℝ} (ha : |a| < 1) (hx : x ≠ 0) (h : f a x = 0) :
    IsRoots a x (2 / x) := by
  have ha' := (add_one_pos ha).ne'
  refine isRoots_of_add_eq_of_mul_eq ha ?_ (mul_div_cancel₀ 2 hx)
  unfold f at h
  field_simp
  linear_combination h

/-- α が条件 |a| < 1，α < β を満たす解の小さいほうとなるのは，α > 0，α² - 6α + 2 > 0，α < 2/α の
とき。 -/
theorem mem_alphaValues_iff (α : ℝ) :
    α ∈ alphaValues ↔ (0 < α ∧ 0 < α ^ 2 - 6 * α + 2) ∧ α < 2 / α := by
  rw [← exists_f_eq_zero_iff]
  constructor
  · rintro ⟨a, β, ha, h, hlt⟩
    have hα : f a α = 0 := h.symm.subset (mem_insert _ _)
    have hpos := ((exists_f_eq_zero_iff α).1 ⟨a, ha, hα⟩).1
    refine ⟨⟨a, ha, hα⟩, ?_⟩
    rwa [← (add_eq_and_mul_eq_of_isRoots ha h).2, mul_div_cancel_left₀ β hpos.ne']
  · rintro ⟨⟨a, ha, hα⟩, hlt⟩
    have hpos := ((exists_f_eq_zero_iff α).1 ⟨a, ha, hα⟩).1
    exact ⟨a, 2 / α, ha, isRoots_of_f_eq_zero ha hpos.ne' hα, hlt⟩

/-- β が条件 |a| < 1，α < β を満たす解の大きいほうとなるのは，β > 0，β² - 6β + 2 > 0，2/β < β の
とき。 -/
theorem mem_betaValues_iff (β : ℝ) :
    β ∈ betaValues ↔ (0 < β ∧ 0 < β ^ 2 - 6 * β + 2) ∧ 2 / β < β := by
  rw [← exists_f_eq_zero_iff]
  constructor
  · rintro ⟨a, α, ha, h, hlt⟩
    have hβ : f a β = 0 := h.symm.subset (mem_insert_of_mem _ rfl)
    have hpos := ((exists_f_eq_zero_iff β).1 ⟨a, ha, hβ⟩).1
    refine ⟨⟨a, ha, hβ⟩, ?_⟩
    rwa [← (add_eq_and_mul_eq_of_isRoots ha h).2, mul_div_cancel_right₀ α hpos.ne']
  · rintro ⟨⟨a, ha, hβ⟩, hlt⟩
    have hpos := ((exists_f_eq_zero_iff β).1 ⟨a, ha, hβ⟩).1
    refine ⟨a, 2 / β, ha, ?_, hlt⟩
    rw [IsRoots, pair_comm]
    exact isRoots_of_f_eq_zero ha hpos.ne' hβ

/-- (3) 別解（解の存在条件）：α < β としたとき，α のとりうる値の範囲は 0 < α < 3 - √7，
β のとりうる値の範囲は 3 + √7 < β。 -/
theorem part3 : alphaValues = Ioo 0 (3 - √7) ∧ betaValues = Ioi (3 + √7) := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have h₂ : 2 < √7 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h₃ : √7 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  -- x² - 6x + 2 = (x - (3 - √7))(x - (3 + √7))。
  have hfac (x : ℝ) : x ^ 2 - 6 * x + 2 = (x - (3 - √7)) * (x - (3 + √7)) := by
    linear_combination hsq
  constructor
  · ext α
    rw [mem_alphaValues_iff, hfac, mem_Ioo]
    constructor
    · rintro ⟨⟨hpos, h⟩, hlt⟩
      rw [lt_div_iff₀ hpos] at hlt
      -- α² < 2 だから α < 3 + √7。
      have : α < 3 + √7 := by nlinarith
      exact ⟨hpos, sub_neg.1 (neg_of_mul_pos_left h (sub_neg.2 this).le)⟩
    · rintro ⟨hpos, h⟩
      refine ⟨⟨hpos, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩, ?_⟩
      rw [lt_div_iff₀ hpos]
      nlinarith
  · ext β
    rw [mem_betaValues_iff, hfac, mem_Ioi]
    constructor
    · rintro ⟨⟨hpos, h⟩, hlt⟩
      rw [div_lt_iff₀ hpos] at hlt
      -- β² > 2 だから β > 3 - √7。
      have : 3 - √7 < β := by nlinarith
      exact sub_pos.1 (pos_of_mul_pos_right h (sub_pos.2 this).le)
    · intro h
      have hpos : 0 < β := by linarith
      refine ⟨⟨hpos, mul_pos (by linarith) (by linarith)⟩, ?_⟩
      rw [div_lt_iff₀ hpos]
      nlinarith

end Alt.ExistsParameter

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem02
