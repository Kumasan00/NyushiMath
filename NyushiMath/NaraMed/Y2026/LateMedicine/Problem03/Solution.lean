module

public import Mathlib
import NyushiMath.Lib.Quadratic

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem03

/-- 双曲線 C: x² - y² = a²。 -/
def C (a : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 - p.2 ^ 2 = a ^ 2}

/-- (1) の図形 ℓ: x = α|y| + β。 -/
def ℓ (α β : ℝ) : Set (ℝ × ℝ) := {p | p.1 = α * |p.2| + β}

/-- (2) の C'：C の a ≦ x ≦ b の部分。 -/
def C' (a b : ℝ) : Set (ℝ × ℝ) := {p | p ∈ C a ∧ p.1 ∈ Set.Icc a b}

/-- (2) の S：|t| < log_c b を満たす t についての
点 (a(c^t + c^(-t))/2, a(c^t - c^(-t))/2) 全体の集合。 -/
noncomputable def S (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, |t| < Real.logb c b ∧
    p = (a * (c ^ t + c ^ (-t)) / 2, a * (c ^ t - c ^ (-t)) / 2)}

/-- x を消去する：ℓ と C の共有点は，(α² - 1)u² + 2αβu + β² - 1 = 0 を u = |y| が満たす実数 y についての
点 (α|y| + β, y) である。 -/
theorem inter_eq_image (α β : ℝ) :
    ℓ α β ∩ C 1 = (fun y ↦ (α * |y| + β, y)) ''
      {y : ℝ | (α ^ 2 - 1) * |y| ^ 2 + 2 * α * β * |y| + (β ^ 2 - 1) = 0} := by
  ext ⟨x, y⟩
  simp only [ℓ, C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨y, by linear_combination h - sq_abs y, rfl, rfl⟩
  · rintro ⟨y, h, rfl, rfl⟩
    exact ⟨rfl, by linear_combination h + sq_abs y⟩

/-- 共有点の個数は，(α² - 1)u² + 2αβu + β² - 1 = 0 を u = |y| が満たす実数 y の個数に等しい。 -/
theorem encard_inter (α β : ℝ) :
    (ℓ α β ∩ C 1).encard =
      {y : ℝ | (α ^ 2 - 1) * |y| ^ 2 + 2 * α * β * |y| + (β ^ 2 - 1) = 0}.encard := by
  rw [inter_eq_image]
  exact Set.InjOn.encard_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2

/-- α > 0 のとき，(α² - 1)u² + 2αβu + β² - 1 = 0 の解は高々2個（α = 1 のときも含む）：
相異なる2解 v, w があれば，解は v, w に限る。 -/
theorem eq_or_eq_of_root {α β u v w : ℝ} (hα : 0 < α) (hvw : v < w)
    (hu : (α ^ 2 - 1) * u ^ 2 + 2 * α * β * u + (β ^ 2 - 1) = 0)
    (hv : (α ^ 2 - 1) * v ^ 2 + 2 * α * β * v + (β ^ 2 - 1) = 0)
    (hw : (α ^ 2 - 1) * w ^ 2 + 2 * α * β * w + (β ^ 2 - 1) = 0) : u = v ∨ u = w := by
  have h₁ : (α ^ 2 - 1) * (v + w) + 2 * α * β = 0 :=
    (mul_eq_zero.1 (by linear_combination hv - hw :
      (v - w) * ((α ^ 2 - 1) * (v + w) + 2 * α * β) = 0)).resolve_left (sub_ne_zero.2 hvw.ne)
  -- α² - 1 = 0 なら 2αβ = 0，β² - 1 = 0 となり矛盾。
  have hne : α ^ 2 - 1 ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at h₁
    have hβ : β = 0 := (mul_eq_zero.1 h₁).resolve_left (by positivity)
    rw [h, hβ] at hv
    norm_num at hv
  have h₂ : (α ^ 2 - 1) * ((u - v) * (u - w)) = 0 := by
    linear_combination hu - hv - (u - v) * h₁
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h₂).resolve_left hne) with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr (sub_eq_zero.1 h)

/-- ℓ と C は x 軸について対称で，x 軸上の共有点は高々1個だから，共有点が4個であるのは，
(α² - 1)u² + 2αβu + β² - 1 = 0 が相異なる2つの正の解をもつとき。 -/
theorem encard_eq_four_iff {α β : ℝ} (hα : 0 < α) :
    (ℓ α β ∩ C 1).encard = 4 ↔
      ∃ v w, 0 < v ∧ v < w ∧ (α ^ 2 - 1) * v ^ 2 + 2 * α * β * v + (β ^ 2 - 1) = 0 ∧
        (α ^ 2 - 1) * w ^ 2 + 2 * α * β * w + (β ^ 2 - 1) = 0 := by
  rw [encard_inter]
  constructor
  -- 正の解が高々1個（u とする）なら，y は 0, u, -u に限るので3個以下。
  · intro h
    by_contra! hno
    have hsub : ∃ u, {y : ℝ | (α ^ 2 - 1) * |y| ^ 2 + 2 * α * β * |y| + (β ^ 2 - 1) = 0} ⊆
        {0, u, -u} := by
      by_cases hex : ∃ u, 0 < u ∧ (α ^ 2 - 1) * u ^ 2 + 2 * α * β * u + (β ^ 2 - 1) = 0
      · obtain ⟨u, hu, hu'⟩ := hex
        refine ⟨u, fun y hy ↦ ?_⟩
        rcases eq_or_ne y 0 with h0 | h0
        · exact .inl h0
        · have hy0 := abs_pos.2 h0
          rcases lt_trichotomy |y| u with hlt | heq | hgt
          · exact (hno _ _ hy0 hlt hy hu').elim
          · exact .inr (eq_or_eq_neg_of_abs_eq heq)
          · exact (hno _ _ hu hgt hu' hy).elim
      · refine ⟨0, fun y hy ↦ .inl ?_⟩
        by_contra h0
        exact hex ⟨|y|, abs_pos.2 h0, hy⟩
    obtain ⟨u, hu⟩ := hsub
    have hle := (Set.encard_le_encard hu).trans
      ((Set.encard_insert_le _ _).trans (add_le_add_left (Set.encard_insert_le _ _) 1))
    rw [h, Set.encard_singleton] at hle
    norm_num at hle
  -- 相異なる2つの正の解 v, w があれば，y は ±v, ±w の4個。
  · rintro ⟨v, w, hv, hvw, hv', hw'⟩
    have hw := hv.trans hvw
    have hset : {y : ℝ | (α ^ 2 - 1) * |y| ^ 2 + 2 * α * β * |y| + (β ^ 2 - 1) = 0} =
        {v, -v, w, -w} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        rcases eq_or_eq_of_root hα hvw hy hv' hw' with h | h
        · rcases eq_or_eq_neg_of_abs_eq h with h | h <;> simp [h]
        · rcases eq_or_eq_neg_of_abs_eq h with h | h <;> simp [h]
      · rintro (rfl | rfl | rfl | rfl)
        · rwa [abs_of_pos hv]
        · rwa [abs_neg, abs_of_pos hv]
        · rwa [abs_of_pos hw]
        · rwa [abs_neg, abs_of_pos hw]
    rw [hset, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_pair]
    · norm_num
    · linarith
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor <;> linarith
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- 0 < α < 1 のとき，(α² - 1)u² + 2αβu + β² - 1 = 0 が相異なる2つの正の解をもつのは，
√(1 - α²) < β < 1 のとき（判別式，解の和，解の積の符号）。 -/
theorem exists_roots_iff_of_lt_one {α β : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    (∃ v w, 0 < v ∧ v < w ∧ (α ^ 2 - 1) * v ^ 2 + 2 * α * β * v + (β ^ 2 - 1) = 0 ∧
        (α ^ 2 - 1) * w ^ 2 + 2 * α * β * w + (β ^ 2 - 1) = 0) ↔
      √(1 - α ^ 2) < β ∧ β < 1 := by
  have ha : 0 < 1 - α ^ 2 := by nlinarith
  have h := NyushiMath.exists_lt_quadratic_eq_zero_gt_iff (b := -(2 * α * β)) (c := 1 - β ^ 2)
    (k := 0) ha
  have hq (u : ℝ) : (α ^ 2 - 1) * u ^ 2 + 2 * α * β * u + (β ^ 2 - 1) = 0 ↔
      (1 - α ^ 2) * u ^ 2 + -(2 * α * β) * u + (1 - β ^ 2) = 0 := by
    constructor <;> intro h <;> linear_combination -h
  simp only [hq]
  rw [h, neg_neg, lt_div_iff₀ (by positivity), zero_mul]
  constructor
  · rintro ⟨hD, hs, hp⟩
    have hβ : 0 < β := pos_of_mul_pos_right hs (by positivity)
    exact ⟨(Real.sqrt_lt' hβ).2 (by linarith), by nlinarith⟩
  · rintro ⟨hl, hr⟩
    have hβ : 0 < β := (Real.sqrt_nonneg _).trans_lt hl
    have hD := (Real.sqrt_lt' hβ).1 hl
    exact ⟨by linarith, by positivity, by nlinarith⟩

/-- α > 1 のとき，(α² - 1)u² + 2αβu + β² - 1 = 0 が相異なる2つの正の解をもつのは，
β < -1 のとき（判別式，解の和，解の積の符号）。 -/
theorem exists_roots_iff_of_one_lt {α β : ℝ} (hα₁ : 1 < α) :
    (∃ v w, 0 < v ∧ v < w ∧ (α ^ 2 - 1) * v ^ 2 + 2 * α * β * v + (β ^ 2 - 1) = 0 ∧
        (α ^ 2 - 1) * w ^ 2 + 2 * α * β * w + (β ^ 2 - 1) = 0) ↔ β < -1 := by
  have ha : 0 < α ^ 2 - 1 := by nlinarith
  rw [NyushiMath.exists_lt_quadratic_eq_zero_gt_iff ha, lt_div_iff₀ (by positivity), zero_mul]
  constructor
  · rintro ⟨_, hs, hp⟩
    have hβ : 0 < -β := pos_of_mul_pos_right (by linarith : 0 < 2 * α * -β) (by positivity)
    nlinarith
  · intro hβ
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- α = 1 のとき，2βu + β² - 1 = 0 は相異なる2つの解をもたない。 -/
theorem not_exists_roots_one (β : ℝ) :
    ¬∃ v w, 0 < v ∧ v < w ∧ ((1 : ℝ) ^ 2 - 1) * v ^ 2 + 2 * 1 * β * v + (β ^ 2 - 1) = 0 ∧
        ((1 : ℝ) ^ 2 - 1) * w ^ 2 + 2 * 1 * β * w + (β ^ 2 - 1) = 0 := by
  rintro ⟨v, w, _, hvw, hv, hw⟩
  have hβ : β = 0 := (mul_eq_zero.1 (by linear_combination (hv - hw) / 2 :
    (v - w) * β = 0)).resolve_left (sub_ne_zero.2 hvw.ne)
  rw [hβ] at hv
  norm_num at hv

/-- (1) a = 1，α > 0 のとき，ℓ と C が 4 個の共有点を持つための必要十分条件は，
0 < α < 1 かつ √(1 - α²) < β < 1，または α > 1 かつ β < -1。 -/
theorem part1 {α β : ℝ} (hα : 0 < α) :
    (ℓ α β ∩ C 1).encard = 4 ↔
      (0 < α ∧ α < 1 ∧ √(1 - α ^ 2) < β ∧ β < 1) ∨ (1 < α ∧ β < -1) := by
  rw [encard_eq_four_iff hα]
  rcases lt_trichotomy α 1 with h | rfl | h
  · rw [exists_roots_iff_of_lt_one hα h]
    simp [hα, h, h.not_gt]
  · simp only [not_exists_roots_one, lt_irrefl, false_and, and_false, or_self]
  · rw [exists_roots_iff_of_one_lt h]
    simp [h, h.not_gt]

/-- (x, y) が C' 上の点なら |y| < x で，(x + |y|)/a < b（x + |y| < 2x ≦ 2b ≦ ab）。 -/
theorem abs_lt_and_add_abs_div_lt {a b x y : ℝ} (ha : 2 ≤ a) (h : (x, y) ∈ C' a b) :
    |y| < x ∧ (x + |y|) / a < b := by
  obtain ⟨hC, hax, hxb⟩ := h
  simp only [C, Set.mem_ofPred_eq] at hC hax hxb
  have hy : |y| < x := abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  refine ⟨hy, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- (2) b > a ≧ 2，c > 1 のとき，C' は S の部分集合である。 -/
theorem part2 {a b c : ℝ} (ha : 2 ≤ a) (_hab : a < b) (hc : 1 < c) : C' a b ⊆ S a b c := by
  rintro ⟨x, y⟩ h
  obtain ⟨hyx, hlt⟩ := abs_lt_and_add_abs_div_lt ha h
  have hxy : x ^ 2 - y ^ 2 = a ^ 2 := h.1
  have ha0 : 0 < a := by linarith
  obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hyx
  -- c^t = (x + y)/a となる t をとると，c^(-t) = (x - y)/a。
  have hr : 0 < (x + y) / a := div_pos (by linarith) ha0
  have hr' : 0 < (x - y) / a := div_pos (by linarith) ha0
  have hinv : ((x + y) / a)⁻¹ = (x - y) / a :=
    inv_eq_of_mul_eq_one_right (by field_simp; linear_combination hxy)
  have hct : c ^ Real.logb c ((x + y) / a) = (x + y) / a :=
    Real.rpow_logb (by linarith) hc.ne' hr
  have hct' : c ^ (-Real.logb c ((x + y) / a)) = (x - y) / a := by
    rw [Real.rpow_neg (by linarith), hct, hinv]
  refine ⟨Real.logb c ((x + y) / a), abs_lt.2 ⟨?_, ?_⟩, ?_⟩
  · rw [neg_lt, ← Real.logb_inv, hinv]
    refine Real.logb_lt_logb hc hr' (lt_of_le_of_lt ?_ hlt)
    gcongr
    linarith [neg_abs_le y]
  · refine Real.logb_lt_logb hc hr (lt_of_le_of_lt ?_ hlt)
    gcongr
    exact le_abs_self y
  · rw [hct, hct']
    ext <;> simp only <;> field_simp <;> ring

namespace Alt.Graph

/-! ### (1) 別解（定数分離）

u = |y| とおくと β = x - αu，x = ±√(u² + 1) だから，u > 0 の範囲で2曲線
β = √(u² + 1) - αu（C の右の枝）と β = -√(u² + 1) - αu（左の枝）が，
u 軸に平行な直線と合わせて2点を共有する条件を，増減から求める。 -/

/-- 右の枝：x = √(u² + 1) のときの β = x - αu。 -/
noncomputable def right (α u : ℝ) : ℝ := √(u ^ 2 + 1) - α * u

/-- 左の枝：x = -√(u² + 1) のときの β = x - αu。 -/
noncomputable def left (α u : ℝ) : ℝ := -√(u ^ 2 + 1) - α * u

/-- 定数分離：(α² - 1)u² + 2αβu + β² - 1 = 0 は，β = √(u² + 1) - αu または β = -√(u² + 1) - αu と
同値。 -/
theorem root_iff {α β u : ℝ} :
    (α ^ 2 - 1) * u ^ 2 + 2 * α * β * u + (β ^ 2 - 1) = 0 ↔ right α u = β ∨ left α u = β := by
  have hs : √(u ^ 2 + 1) ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have : (α ^ 2 - 1) * u ^ 2 + 2 * α * β * u + (β ^ 2 - 1) =
      (right α u - β) * (left α u - β) := by
    unfold right left
    linear_combination hs
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- 右の枝の関数は連続。 -/
theorem continuous_right (α : ℝ) : Continuous (right α) := by unfold right; fun_prop

/-- 左の枝の関数は連続。 -/
theorem continuous_left (α : ℝ) : Continuous (left α) := by unfold left; fun_prop

/-- u ≧ 0 のとき u < √(u² + 1) ≦ u + 1。 -/
theorem lt_sqrt_and_le {u : ℝ} (hu : 0 ≤ u) : u < √(u ^ 2 + 1) ∧ √(u ^ 2 + 1) ≤ u + 1 :=
  ⟨Real.lt_sqrt_of_sq_lt (by linarith), Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩⟩

/-- 左の枝の関数は u ≧ 0 で単調に減少する。 -/
theorem left_strictAntiOn {α : ℝ} (hα : 0 < α) : StrictAntiOn (left α) (Set.Ici 0) := by
  intro u hu v _ huv
  rw [Set.mem_Ici] at hu
  have : √(u ^ 2 + 1) < √(v ^ 2 + 1) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  unfold left
  nlinarith

/-- 右の枝の関数の導関数は u/√(u² + 1) - α。 -/
theorem deriv_right (α u : ℝ) : deriv (right α) u = u / √(u ^ 2 + 1) - α := by
  have h := ((((hasDerivAt_id u).fun_pow 2).add_const 1).sqrt
    (by simp only [id_eq, ne_eq]; positivity)).fun_sub ((hasDerivAt_id u).const_mul α)
  refine (h.congr_deriv ?_).deriv
  simp
  field_simp

/-- α ≧ 1 のとき，右の枝の関数は u ≧ 0 で単調に減少する。 -/
theorem right_strictAntiOn {α : ℝ} (hα : 1 ≤ α) : StrictAntiOn (right α) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_right α).continuousOn fun u hu ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hu
  rw [deriv_right, sub_neg, div_lt_iff₀ (by positivity)]
  nlinarith [(lt_sqrt_and_le hu.le).1]

/-- 0 < α < 1 のとき，右の枝の関数は 0 ≦ u ≦ α/√(1 - α²) で単調に減少し，
u ≧ α/√(1 - α²) で単調に増加する。 -/
theorem right_strictAntiOn_strictMonoOn {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    StrictAntiOn (right α) (Set.Icc 0 (α / √(1 - α ^ 2))) ∧
      StrictMonoOn (right α) (Set.Ici (α / √(1 - α ^ 2))) := by
  have ha : 0 < 1 - α ^ 2 := by nlinarith
  have hs := Real.sq_sqrt ha.le
  have hs0 := Real.sqrt_pos.2 ha
  constructor
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_right α).continuousOn
      fun u hu ↦ ?_
    rw [interior_Icc, Set.mem_Ioo, lt_div_iff₀ hs0] at hu
    have hsq : (u * √(1 - α ^ 2)) ^ 2 < α ^ 2 :=
      pow_lt_pow_left₀ hu.2 (mul_nonneg hu.1.le hs0.le) two_ne_zero
    rw [mul_pow, hs] at hsq
    rw [deriv_right, sub_neg, div_lt_iff₀ (by positivity), ← div_lt_iff₀' hα]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith
  · refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_right α).continuousOn
      fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 < u := (div_pos hα hs0).trans hu
    rw [div_lt_iff₀ hs0] at hu
    have hsq : α ^ 2 < (u * √(1 - α ^ 2)) ^ 2 := pow_lt_pow_left₀ hu hα.le two_ne_zero
    rw [mul_pow, hs] at hsq
    rw [deriv_right, sub_pos, lt_div_iff₀ (by positivity), ← lt_div_iff₀' hα]
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    rw [div_pow, lt_div_iff₀ (by positivity)]
    linarith

/-- 0 < α < 1 のとき，右の枝の関数の最小値は u = α/√(1 - α²) での √(1 - α²)。 -/
theorem right_min {α : ℝ} (hα₁ : 0 < 1 - α ^ 2) :
    right α (α / √(1 - α ^ 2)) = √(1 - α ^ 2) := by
  have hs := Real.sq_sqrt hα₁.le
  have hs0 := Real.sqrt_pos.2 hα₁
  have h : (α / √(1 - α ^ 2)) ^ 2 + 1 = (1 / √(1 - α ^ 2)) ^ 2 := by
    field_simp
    linarith
  unfold right
  rw [h, Real.sqrt_sq (by positivity)]
  field_simp
  linarith

/-- u = 0 での値：右の枝は 1，左の枝は -1。 -/
theorem right_zero_left_zero (α : ℝ) : right α 0 = 1 ∧ left α 0 = -1 := by
  simp [right, left]

/-- 0 < α < 1 のとき，相異なる2つの正の解をもつのは √(1 - α²) < β < 1 のとき。 -/
theorem exists_roots_iff_of_lt_one {α β : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    (∃ v w, 0 < v ∧ v < w ∧ (α ^ 2 - 1) * v ^ 2 + 2 * α * β * v + (β ^ 2 - 1) = 0 ∧
        (α ^ 2 - 1) * w ^ 2 + 2 * α * β * w + (β ^ 2 - 1) = 0) ↔
      √(1 - α ^ 2) < β ∧ β < 1 := by
  have ha : 0 < 1 - α ^ 2 := by nlinarith
  have hm : 0 < α / √(1 - α ^ 2) := div_pos hα (Real.sqrt_pos.2 ha)
  obtain ⟨hanti, hmono⟩ := right_strictAntiOn_strictMonoOn hα hα₁
  have hmin := right_min ha
  obtain ⟨h0, h0'⟩ := right_zero_left_zero α
  have hpos {u : ℝ} (hu : 0 < u) : 0 < right α u := by
    unfold right
    nlinarith [(lt_sqrt_and_le hu.le).1]
  have hneg {u : ℝ} (hu : 0 < u) : left α u < 0 := by
    linarith [left_strictAntiOn hα Set.self_mem_Ici hu.le hu]
  simp only [root_iff]
  constructor
  · rintro ⟨v, w, hv, hvw, hv' | hv', hw' | hw'⟩
    -- 2点とも右の枝：v は減少する範囲，w は増加する範囲にある。
    · have hvm : v < α / √(1 - α ^ 2) := by
        by_contra! h
        exact (hmono h (h.trans hvw.le) hvw).ne (hv'.trans hw'.symm)
      have hl := hanti ⟨hv.le, hvm.le⟩ ⟨hm.le, le_rfl⟩ hvm
      have hr := hanti ⟨le_rfl, hm.le⟩ ⟨hv.le, hvm.le⟩ hv
      rw [hmin, hv'] at hl
      rw [h0, hv'] at hr
      exact ⟨hl, hr⟩
    -- 右の枝では β > 0，左の枝では β < 0。
    · linarith [hpos hv, hneg (hv.trans hvw)]
    · linarith [hneg hv, hpos (hv.trans hvw)]
    -- 左の枝の関数は単調だから，2点とも左の枝にあることはない。
    · exact ((left_strictAntiOn hα hv.le (hv.trans hvw).le hvw).ne (hw'.trans hv'.symm)).elim
  · rintro ⟨hl, hr⟩
    rw [← hmin] at hl
    rw [← h0] at hr
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo' hm.le (continuous_right α).continuousOn ⟨hl, hr⟩
    have hU : 0 < 1 / (1 - α) := by
      have := sub_pos.2 hα₁
      positivity
    have hlarge : β < right α (α / √(1 - α ^ 2) + 1 / (1 - α)) := by
      have h₁ := (lt_sqrt_and_le (add_pos hm hU).le).1
      have h₂ : (1 - α) * (1 / (1 - α)) = 1 := mul_one_div_cancel (sub_pos.2 hα₁).ne'
      rw [h0] at hr
      unfold right
      nlinarith [mul_pos (sub_pos.2 hα₁) hm]
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Ioo (by linarith)
      (continuous_right α).continuousOn ⟨hl, hlarge⟩
    exact ⟨v, w, hv.1, hv.2.trans hw.1, .inl hv', .inl hw'⟩

/-- α ≧ 1 のとき，相異なる2つの正の解をもつのは α > 1 かつ β < -1 のとき
（両方の枝の関数が単調に減少するので，それぞれの枝に1つずつ解がある）。 -/
theorem exists_roots_iff_of_one_le {α β : ℝ} (hα : 1 ≤ α) :
    (∃ v w, 0 < v ∧ v < w ∧ (α ^ 2 - 1) * v ^ 2 + 2 * α * β * v + (β ^ 2 - 1) = 0 ∧
        (α ^ 2 - 1) * w ^ 2 + 2 * α * β * w + (β ^ 2 - 1) = 0) ↔ 1 < α ∧ β < -1 := by
  have hα0 : 0 < α := by linarith
  have hanti := right_strictAntiOn hα
  have hanti' := left_strictAntiOn hα0
  obtain ⟨h0, h0'⟩ := right_zero_left_zero α
  -- 両方の枝に解があれば β < -1 で，α = 1 なら右の枝では β > 0 だから α > 1。
  have key {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : right α u = β) (hv' : left α v = β) :
      1 < α ∧ β < -1 := by
    have hβ : β < -1 := by
      rw [← hv', ← h0']
      exact hanti' Set.self_mem_Ici hv.le hv
    refine ⟨lt_of_le_of_ne hα ?_, hβ⟩
    rintro rfl
    have := (lt_sqrt_and_le hu.le).1
    unfold right at hu'
    linarith
  simp only [root_iff]
  constructor
  · rintro ⟨v, w, hv, hvw, hv' | hv', hw' | hw'⟩
    · exact ((hanti hv.le (hv.trans hvw).le hvw).ne (hw'.trans hv'.symm)).elim
    · exact key hv (hv.trans hvw) hv' hw'
    · exact key (hv.trans hvw) hv hw' hv'
    · exact ((hanti' hv.le (hv.trans hvw).le hvw).ne (hw'.trans hv'.symm)).elim
  · rintro ⟨hα₁, hβ⟩
    -- 左の枝の解 v。
    have hV : 0 < -β / α := div_pos (by linarith) hα0
    have hlow : left α (-β / α) < β := by
      have h₁ : α * (-β / α) = -β := mul_div_cancel₀ _ hα0.ne'
      have h₂ : 0 < √((-β / α) ^ 2 + 1) := by positivity
      unfold left
      linarith
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Ioo' hV.le (continuous_left α).continuousOn
      ⟨hlow, by rwa [h0']⟩
    -- 右の枝の解 w。
    have hW : 0 < (2 - β) / (α - 1) := div_pos (by linarith) (sub_pos.2 hα₁)
    have hlow' : right α ((2 - β) / (α - 1)) < β := by
      have h₁ : (α - 1) * ((2 - β) / (α - 1)) = 2 - β := mul_div_cancel₀ _ (sub_pos.2 hα₁).ne'
      have h₂ := (lt_sqrt_and_le hW.le).2
      unfold right
      linarith
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Ioo' hW.le (continuous_right α).continuousOn
      ⟨hlow', by rw [h0]; linarith⟩
    -- 同じ u で両方の枝の値が β になることはない。
    have hne : v ≠ w := by
      rintro rfl
      have : 0 < √(v ^ 2 + 1) := by positivity
      unfold left at hv'
      unfold right at hw'
      linarith
    rcases hne.lt_or_gt with h | h
    · exact ⟨v, w, hv.1, h, .inr hv', .inl hw'⟩
    · exact ⟨w, v, hw.1, h, .inl hw', .inr hv'⟩

/-- (1) 別解（定数分離）：a = 1，α > 0 のとき，ℓ と C が 4 個の共有点を持つための必要十分条件は，
0 < α < 1 かつ √(1 - α²) < β < 1，または α > 1 かつ β < -1。 -/
theorem part1 {α β : ℝ} (hα : 0 < α) :
    (ℓ α β ∩ C 1).encard = 4 ↔
      (0 < α ∧ α < 1 ∧ √(1 - α ^ 2) < β ∧ β < 1) ∨ (1 < α ∧ β < -1) := by
  rw [encard_eq_four_iff hα]
  rcases lt_or_ge α 1 with h | h
  · rw [exists_roots_iff_of_lt_one hα h]
    simp [hα, h, h.not_gt]
  · rw [exists_roots_iff_of_one_le h]
    simp [h.not_gt]

end Alt.Graph

namespace Alt.Hyperbolic

/-- c^t = e^(t log c) だから，S の点は s = t log c により (a cosh s, a sinh s) と表され，
|t| < log_c b は |s| < log b となる。 -/
theorem mem_S_of_cosh_sinh {a b c s : ℝ} (hc : 1 < c) (hs : |s| < Real.log b) :
    (a * Real.cosh s, a * Real.sinh s) ∈ S a b c := by
  have hlog := Real.log_pos hc
  have hc0 : 0 < c := by linarith
  have hs' : Real.log c * (s / Real.log c) = s := mul_div_cancel₀ _ hlog.ne'
  refine ⟨s / Real.log c, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hlog, Real.logb]
    gcongr
  · rw [Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos hc0, mul_neg, hs', Real.cosh_eq,
      Real.sinh_eq, mul_div_assoc, mul_div_assoc]

/-- (2) 別解（双曲線関数）：b > a ≧ 2，c > 1 のとき，C' は S の部分集合である。
y = a sinh s となる s をとると x = a cosh s で，cosh s = x/a ≦ b/2 < (b + 1/b)/2 = cosh (log b) と
cosh の単調性から |s| < log b。 -/
theorem part2 {a b c : ℝ} (ha : 2 ≤ a) (_hab : a < b) (hc : 1 < c) : C' a b ⊆ S a b c := by
  rintro ⟨x, y⟩ ⟨hxy, hax, hxb⟩
  simp only [C, Set.mem_ofPred_eq] at hxy hax hxb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨s, hs⟩ := Real.sinh_surjective (y / a)
  have hy : y = a * Real.sinh s := by rw [hs, mul_div_cancel₀ _ ha0.ne']
  have hx : x = a * Real.cosh s := by
    refine (sq_eq_sq₀ (by linarith) (mul_pos ha0 (Real.cosh_pos s)).le).1 ?_
    rw [hy] at hxy
    linear_combination hxy - a ^ 2 * Real.cosh_sq s
  have hcosh : Real.cosh s < Real.cosh (Real.log b) := by
    rw [Real.cosh_log hb0]
    have hinv : 0 < b⁻¹ := inv_pos.2 hb0
    nlinarith [Real.cosh_pos s]
  rw [hx, hy]
  refine mem_S_of_cosh_sinh hc ?_
  rwa [Real.cosh_lt_cosh, abs_of_pos (Real.log_pos (by linarith : 1 < b))] at hcosh

end Alt.Hyperbolic

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem03
