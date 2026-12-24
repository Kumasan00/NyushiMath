module

public import Mathlib
import NyushiMath.Lib.Area

/-!
# 早稲田大学 2025年度入試 教育学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem04

open MeasureTheory Real

/-- 曲線 C の式：y = (x³ - x + 2)e^(-x)。 -/
noncomputable def g (x : ℝ) : ℝ := (x ^ 3 - x + 2) * exp (-x)

/-- 曲線 C: y = (x³ - x + 2)e^(-x)。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- f(k)：曲線 C と直線 y = k との共有点の個数。 -/
noncomputable def f (k : ℝ) : ℕ∞ := (C ∩ {p | p.2 = k}).encard

/-- (3) の対象：曲線 C，x 軸，y 軸，直線 x = α で囲まれる部分，すなわち 0 ≤ x ≤ α の範囲で C と x 軸
の間にある点全体（境界を含む）。 -/
def region (α : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.uIcc 0 (g p.1)}

open Filter Topology

/-! ### 増減表 -/

/-- g'(x) = -(x + 1)(x - 1)(x - 3)e^(-x)。 -/
theorem hasDerivAt_g (x : ℝ) :
    HasDerivAt g (-((x + 1) * (x - 1) * (x - 3)) * exp (-x)) x := by
  have h := (((hasDerivAt_pow 3 x).fun_sub (hasDerivAt_id' x)).add_const 2).fun_mul
    (hasDerivAt_neg x).exp
  refine h.congr_deriv ?_
  push_cast
  ring

/-- g は連続。 -/
theorem continuous_g : Continuous g := by
  unfold g
  fun_prop

/-- g(-1) = 2e。 -/
theorem g_neg_one : g (-1) = 2 * exp 1 := by
  norm_num [g]

/-- g(1) = 2e^(-1)。 -/
theorem g_one : g 1 = 2 * exp (-1) := by
  norm_num [g]

/-- g(3) = 26e^(-3)。 -/
theorem g_three : g 3 = 26 * exp (-3) := by
  norm_num [g]

/-- g は x ≤ -1 で増加。 -/
theorem strictMonoOn_Iic : StrictMonoOn g (Set.Iic (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [(hasDerivAt_g x).deriv]
  have := mul_pos (mul_pos_of_neg_of_neg (show x + 1 < 0 by linarith)
    (show x - 1 < 0 by linarith)) (show 0 < 3 - x by linarith)
  exact mul_pos (by linarith) (exp_pos _)

/-- g は -1 ≤ x ≤ 1 で減少。 -/
theorem strictAntiOn_Icc : StrictAntiOn g (Set.Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_g x).deriv]
  have := mul_pos (mul_pos (show 0 < x + 1 by linarith) (show 0 < 1 - x by linarith))
    (show 0 < 3 - x by linarith)
  exact mul_neg_of_neg_of_pos (by linarith) (exp_pos _)

/-- g は 1 ≤ x ≤ 3 で増加。 -/
theorem strictMonoOn_Icc : StrictMonoOn g (Set.Icc 1 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_g x).deriv]
  have := mul_pos (mul_pos (show 0 < x + 1 by linarith) (show 0 < x - 1 by linarith))
    (show 0 < 3 - x by linarith)
  exact mul_pos (by linarith) (exp_pos _)

/-- g は x ≥ 3 で減少。 -/
theorem strictAntiOn_Ici : StrictAntiOn g (Set.Ici 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_g x).deriv]
  have := mul_pos (mul_pos (show 0 < x + 1 by linarith) (show 0 < x - 1 by linarith))
    (show 0 < x - 3 by linarith)
  exact mul_neg_of_neg_of_pos (by linarith) (exp_pos _)

/-- x → ∞ のとき g(x) → 0。 -/
theorem tendsto_g_atTop : Tendsto g atTop (𝓝 0) := by
  -- g(x) = x³e^(-x) - xe^(-x) + 2e^(-x) の各項が 0 に収束する
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).sub
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2)
  norm_num at h
  refine h.congr fun x ↦ ?_
  rw [g]
  ring

/-- x → -∞ のとき g(x) → -∞。 -/
theorem tendsto_g_atBot : Tendsto g atBot atBot := by
  -- x ≤ -2 では x³ - x + 2 ≤ x < 0，e^(-x) ≥ 1 だから g(x) ≤ x
  refine tendsto_atBot_mono' _ ?_ tendsto_id
  filter_upwards [eventually_le_atBot (-2)] with x hx
  have h₁ : x ^ 3 - x + 2 ≤ x := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx)]
  have h₂ : 1 ≤ exp (-x) := one_le_exp (by linarith)
  calc g x ≤ x * exp (-x) := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
    _ ≤ id x := by rw [id]; nlinarith

/-- x ≥ 0 のとき x³ - x + 2 > 0 だから g(x) > 0。 -/
theorem g_pos {x : ℝ} (hx : 0 ≤ x) : 0 < g x := by
  refine mul_pos ?_ (exp_pos _)
  -- x³ - x + 2 = (x - 1)²(x + 2) + 2x
  rcases hx.eq_or_lt with rfl | hx
  · norm_num
  · nlinarith [mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x + 2 by linarith)]

/-- 極値の大小：2e^(-1) < 26e^(-3)（e² < 13 から）。 -/
theorem g_one_lt_g_three : 2 * exp (-1) < 26 * exp (-3) := by
  have h : exp (-1) = exp 1 ^ 2 * exp (-3) := by
    rw [← exp_natCast_mul, ← exp_add]
    norm_num
  have h₂ : exp 1 ^ 2 < 13 := by nlinarith [exp_one_lt_three, exp_pos 1]
  rw [h]
  nlinarith [exp_pos (-3)]

/-- 極値の大小：26e^(-3) < 2e（e > 2 より e⁴ > 16 > 13）。 -/
theorem g_three_lt_g_neg_one : 26 * exp (-3) < 2 * exp 1 := by
  have h : exp 1 = exp 1 ^ 4 * exp (-3) := by
    rw [← exp_natCast_mul, ← exp_add]
    norm_num
  have h₂ : 2 ^ 4 < exp 1 ^ 4 :=
    pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) (by norm_num)
  rw [h]
  nlinarith [exp_pos (-3)]

/-! ### 増減表から読む値域と共有点の個数 -/

/-- x ≤ -1 における g の値域は y ≤ 2e。 -/
theorem image_Iic : g '' Set.Iic (-1) = Set.Iic (2 * exp 1) := by
  rw [← g_neg_one]
  refine Set.Subset.antisymm ?_ fun k hk ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact strictMonoOn_Iic.monotoneOn hx (Set.mem_Iic.2 le_rfl) hx
  · -- g(x) → -∞（x → -∞）だから g(u) ≤ k となる u ≤ -1 があり，中間値の定理が使える
    obtain ⟨u, hu, hu'⟩ :=
      ((tendsto_g_atBot.eventually_le_atBot k).and (eventually_le_atBot (-1))).exists
    obtain ⟨x, hx, hxk⟩ := intermediate_value_Icc hu' continuous_g.continuousOn ⟨hu, hk⟩
    exact ⟨x, hx.2, hxk⟩

/-- -1 < x ≤ 1 における g の値域は 2e^(-1) ≤ y < 2e。 -/
theorem image_Ioc_neg_one_one :
    g '' Set.Ioc (-1) 1 = Set.Ico (2 * exp (-1)) (2 * exp 1) := by
  rw [← g_neg_one, ← g_one]
  refine Set.Subset.antisymm ?_
    (intermediate_value_Ioc' (by norm_num) continuous_g.continuousOn)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨strictAntiOn_Icc.antitoneOn ⟨hx.1.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2,
    strictAntiOn_Icc ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1⟩

/-- 1 < x ≤ 3 における g の値域は 2e^(-1) < y ≤ 26e^(-3)。 -/
theorem image_Ioc_one_three :
    g '' Set.Ioc 1 3 = Set.Ioc (2 * exp (-1)) (26 * exp (-3)) := by
  rw [← g_one, ← g_three]
  refine Set.Subset.antisymm ?_
    (intermediate_value_Ioc (by norm_num) continuous_g.continuousOn)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨strictMonoOn_Icc ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1,
    strictMonoOn_Icc.monotoneOn ⟨hx.1.le, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2⟩

/-- x > 3 における g の値域は 0 < y < 26e^(-3)。 -/
theorem image_Ioi : g '' Set.Ioi 3 = Set.Ioo 0 (26 * exp (-3)) := by
  rw [← g_three]
  refine Set.Subset.antisymm ?_ fun k hk ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_Ioi] at hx
    exact ⟨g_pos (by linarith), strictAntiOn_Ici (Set.mem_Ici.2 le_rfl) hx.le hx⟩
  · -- g(x) → 0（x → ∞）だから g(v) < k となる v ≥ 3 があり，中間値の定理が使える
    obtain ⟨v, hv, hv'⟩ :=
      ((tendsto_g_atTop.eventually_lt_const hk.1).and (eventually_ge_atTop 3)).exists
    obtain ⟨x, hx, hxk⟩ := intermediate_value_Ioo' hv' continuous_g.continuousOn ⟨hv, hk.2⟩
    exact ⟨x, hx.1, hxk⟩

/-- g が D で単調（単射）で値域が I なら，D における g(x) = k の解は k ∈ I のとき1個，そうでない
とき0個。 -/
theorem encard_eq_ite {D I : Set ℝ} (hD : Set.InjOn g D) (hI : g '' D = I) (k : ℝ)
    [Decidable (k ∈ I)] : ({x | g x = k} ∩ D).encard = if k ∈ I then 1 else 0 := by
  subst hI
  split_ifs with h
  · obtain ⟨x, hx, rfl⟩ := h
    refine Set.encard_eq_one.2 ⟨x, Set.Subset.antisymm (fun y hy ↦ hD hy.2 hx hy.1) ?_⟩
    rintro _ rfl
    exact ⟨rfl, hx⟩
  · rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ h ⟨x, hx.2, hx.1⟩

/-- f(k) は方程式 g(x) = k の実数解の個数。 -/
theorem f_eq_encard (k : ℝ) : f k = {x | g x = k}.encard := by
  have h : C ∩ {p | p.2 = k} = (fun x ↦ (x, k)) '' {x | g x = k} := by
    ext ⟨x, y⟩
    simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨x, h.symm, rfl, rfl⟩
    · rintro ⟨_, h, rfl, rfl⟩
      exact ⟨h.symm, rfl⟩
  rw [f, h, Function.Injective.encard_image fun _ _ h ↦ (Prod.mk.inj h).1]

open Classical in
/-- 曲線 C と直線 y = k の共有点の個数は，増減表の4つの区間 x ≤ -1，-1 < x ≤ 1，1 < x ≤ 3，3 < x に
おける共有点の個数（それぞれ1個か0個）の和。 -/
theorem f_eq_sum (k : ℝ) :
    f k = (if k ∈ Set.Iic (2 * exp 1) then 1 else 0) +
      (if k ∈ Set.Ico (2 * exp (-1)) (2 * exp 1) then 1 else 0) +
      (if k ∈ Set.Ioc (2 * exp (-1)) (26 * exp (-3)) then 1 else 0) +
      (if k ∈ Set.Ioo 0 (26 * exp (-3)) then 1 else 0) := by
  rw [← encard_eq_ite strictMonoOn_Iic.injOn image_Iic,
    ← encard_eq_ite (strictAntiOn_Icc.injOn.mono Set.Ioc_subset_Icc_self) image_Ioc_neg_one_one,
    ← encard_eq_ite (strictMonoOn_Icc.injOn.mono Set.Ioc_subset_Icc_self) image_Ioc_one_three,
    ← encard_eq_ite (strictAntiOn_Ici.injOn.mono Set.Ioi_subset_Ici_self) image_Ioi,
    f_eq_encard, ← Set.encard_union_eq, ← Set.encard_union_eq, ← Set.encard_union_eq,
    ← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
    ← Set.inter_union_distrib_left, Set.Iic_union_Ioc_eq_Iic (by norm_num),
    Set.Iic_union_Ioc_eq_Iic (by norm_num), Set.Iic_union_Ioi, Set.inter_univ]
  all_goals
    rw [Set.disjoint_left]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi]
    rintro x h ⟨-, h'⟩
    grind

/-- 2e^(-1) < k < 26e^(-3) のとき f(k) = 4。 -/
theorem f_eq_four {k : ℝ} (h₁ : 2 * exp (-1) < k) (h₂ : k < 26 * exp (-3)) : f k = 4 := by
  have h₃ := h₂.trans g_three_lt_g_neg_one
  have h₀ : 0 < k := (mul_pos two_pos (exp_pos _)).trans h₁
  rw [f_eq_sum, ite_eq_left (Set.mem_Iic.2 h₃.le), ite_eq_left ⟨h₁.le, h₃⟩,
    ite_eq_left ⟨h₁, h₂.le⟩, ite_eq_left ⟨h₀, h₂⟩]
  norm_num

/-- k > 2e のとき f(k) = 0。 -/
theorem f_eq_zero {k : ℝ} (h : 2 * exp 1 < k) : f k = 0 := by
  have h' := g_three_lt_g_neg_one.trans h
  rw [f_eq_sum, ite_eq_right (mt Set.mem_Iic.1 h.not_ge),
    ite_eq_right fun h₂ ↦ h.not_gt h₂.2, ite_eq_right fun h₂ ↦ h'.not_ge h₂.2,
    ite_eq_right fun h₂ ↦ h'.not_gt h₂.2]
  norm_num

/-- (1) k が実数全体を動くとき，f(k) の最大値は 4，最小値は 0。 -/
theorem part1 : IsGreatest (Set.range f) 4 ∧ IsLeast (Set.range f) 0 := by
  refine ⟨⟨?_, ?_⟩, ⟨2 * exp 1 + 1, f_eq_zero (lt_add_one _)⟩, fun _ _ ↦ zero_le⟩
  · obtain ⟨k, h₁, h₂⟩ := exists_between g_one_lt_g_three
    exact ⟨k, f_eq_four h₁ h₂⟩
  · rintro _ ⟨k, rfl⟩
    rw [f_eq_sum]
    split_ifs <;> norm_num

/-- (2) f(k) = 2 を満たす k の値の範囲は 0 < k < 2e^(-1) または 26e^(-3) < k < 2e。 -/
theorem part2 (k : ℝ) :
    f k = 2 ↔ k ∈ Set.Ioo 0 (2 * exp (-1)) ∪ Set.Ioo (26 * exp (-3)) (2 * exp 1) := by
  have h₀ : 0 < 2 * exp (-1) := mul_pos two_pos (exp_pos _)
  have h₁ := g_one_lt_g_three
  have h₂ := g_three_lt_g_neg_one
  rw [f_eq_sum, Set.mem_union]
  simp only [Set.mem_Iic, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo]
  -- k の範囲で場合分けして，f(k) の値を比べる
  split_ifs <;> norm_num <;> grind

/-- (x³ - x + 2)e^(-x) の原始関数は -(x³ + 3x² + 5x + 7)e^(-x)（部分積分をくり返して求める）。 -/
theorem hasDerivAt_antideriv (x : ℝ) :
    HasDerivAt (fun x ↦ -(x ^ 3 + 3 * x ^ 2 + 5 * x + 7) * exp (-x)) (g x) x := by
  have h := ((((hasDerivAt_pow 3 x).fun_add ((hasDerivAt_pow 2 x).const_mul 3)).fun_add
    ((hasDerivAt_id' x).const_mul 5)).add_const 7).fun_neg.fun_mul (hasDerivAt_neg x).exp
  convert h using 1
  rw [g]
  push_cast
  ring

/-- (3) 囲まれる部分の面積は 7 - (α³ + 3α² + 5α + 7)e^(-α)。 -/
theorem part3 (α : ℝ) (hα : 0 < α) :
    (volume (region α)).toReal = 7 - (α ^ 3 + 3 * α ^ 2 + 5 * α + 7) * exp (-α) := by
  rw [region, NyushiMath.area_between_uIcc (u := fun _ ↦ 0) (v := g) hα.le continuousOn_const
    continuous_g.continuousOn]
  calc ∫ x in 0..α, |0 - g x|
      = ∫ x in 0..α, g x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hα.le] at hx
        simp only [zero_sub, abs_neg, abs_of_pos (g_pos hx.1)]
    _ = -(α ^ 3 + 3 * α ^ 2 + 5 * α + 7) * exp (-α) -
          -(0 ^ 3 + 3 * 0 ^ 2 + 5 * 0 + 7) * exp (-0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_antideriv x)
          (continuous_g.intervalIntegrable _ _)
    _ = 7 - (α ^ 3 + 3 * α ^ 2 + 5 * α + 7) * exp (-α) := by
        rw [neg_zero, exp_zero]
        ring

namespace Alt.Rolle

/-- g'(x) = 0 となる x は -1，1，3 だけ。 -/
theorem deriv_g_eq_zero {x : ℝ} (h : deriv g x = 0) : x ∈ ({-1, 1, 3} : Finset ℝ) := by
  rw [(hasDerivAt_g x).deriv, mul_eq_zero, or_iff_left (exp_pos _).ne', neg_eq_zero, mul_eq_zero,
    mul_eq_zero] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases h with (h | h) | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- ロルの定理から f(k) ≤ 4：g(x) = k の解が5個あれば，隣り合う解の間に g'(x) = 0 の解が1つずつ，
合わせて4個以上あることになり，g'(x) = 0 の解が3個であることに反する。 -/
theorem f_le_four (k : ℝ) : f k ≤ 4 := by
  rw [f_eq_encard]
  by_contra! h
  obtain ⟨t, ht, ht5⟩ := Set.exists_subset_encard_eq (k := 5) (Order.add_one_le_of_lt h)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht5
  have hcard : hfin.toFinset.card = 5 := by
    rw [hfin.encard_eq_coe_toFinset_card] at ht5
    exact_mod_cast ht5
  -- 5個の解を小さい順に x₀ < x₁ < x₂ < x₃ < x₄ とおく
  set x := hfin.toFinset.orderEmbOfFin hcard
  have hx : ∀ i, g (x i) = k := fun i ↦
    ht (hfin.mem_toFinset.1 (hfin.toFinset.orderEmbOfFin_mem hcard i))
  have hc : ∀ i : Fin 4, ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv g c = 0 := fun i ↦
    exists_deriv_eq_zero (x.strictMono i.castSucc_lt_succ) continuous_g.continuousOn
      ((hx _).trans (hx _).symm)
  choose c hc hc' using hc
  have hmono : StrictMono c := by
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ (hc _).2.trans ?_
    exact (hc i.succ).1
  have := Finset.card_le_card_of_injOn c (s := Finset.univ) (fun i _ ↦ deriv_g_eq_zero (hc' i))
    hmono.injective.injOn
  have h3 := Finset.card_le_three (a := (-1 : ℝ)) (b := 1) (c := 3)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- f(1) ≥ 4：g(-2) < 1 < g(-1)，g(1) < 1 < g(3)，g(6) < 1 だから，中間値の定理により
-2 < x < -1，-1 < x < 1，1 < x < 3，3 < x < 6 に g(x) = 1 の解が1つずつある。 -/
theorem four_le_f_one : 4 ≤ f 1 := by
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have h₁ : g (-2) < 1 := by
    have := exp_pos 2
    norm_num [g]
    linarith
  have h₂ : 1 < g (-1) := by rw [g_neg_one]; linarith
  have h₃ : g 1 < 1 := by
    rw [g_one, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith
  have h₄ : 1 < g 3 := by
    have h : exp 3 = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
    rw [g_three, exp_neg, ← div_eq_mul_inv, one_lt_div (exp_pos _), h]
    calc exp 1 ^ 3 < 2.8 ^ 3 := by gcongr; linarith
      _ < 26 := by norm_num
  have h₅ : g 6 < 1 := by
    have h : exp 6 = exp 1 ^ 6 := by rw [← exp_natCast_mul]; norm_num
    rw [g, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _), h]
    calc (6 ^ 3 - 6 + 2 : ℝ) < 2.5 ^ 6 := by norm_num
      _ < exp 1 ^ 6 := by gcongr; linarith
  have hg := fun s ↦ continuous_g.continuousOn (s := s)
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Ioo (by norm_num) (hg _) ⟨h₁, h₂⟩
  obtain ⟨b, hb, hb'⟩ := intermediate_value_Ioo' (by norm_num) (hg _) ⟨h₃, h₂⟩
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Ioo (by norm_num) (hg _) ⟨h₃, h₄⟩
  obtain ⟨d, hd, hd'⟩ := intermediate_value_Ioo' (by norm_num) (hg _) ⟨h₅, h₄⟩
  have hab := ha.2.trans hb.1
  have hbc := hb.2.trans hc.1
  have hcd := hc.2.trans hd.1
  have hcard : ({a, b, c, d} : Set ℝ).encard = 4 := by
    rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_pair hcd.ne]
    · norm_num
    · simp [hbc.ne, (hbc.trans hcd).ne]
    · simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]
  rw [f_eq_encard, ← hcard]
  refine Set.encard_le_encard ?_
  rintro _ (rfl | rfl | rfl | rfl) <;> assumption

/-- g(x) < 36：x ≥ 0 では x³ ≤ 6e^x から g(x) ≤ 8，-2 ≤ x ≤ 0 では x³ - x + 2 ≤ 4，e^(-x) ≤ e² < 9，
x ≤ -2 では g(x) < 0。 -/
theorem g_lt (x : ℝ) : g x < 36 := by
  rcases le_total 0 x with hx | hx
  · have h₁ : x ^ 3 / 6 ≤ exp x := by simpa [Nat.factorial] using pow_div_factorial_le_exp x hx 3
    have h₂ : 1 ≤ exp x := one_le_exp hx
    rw [g, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    linarith
  rcases le_total (-2) x with hx' | hx'
  · have h₁ : x ^ 3 - x + 2 ≤ 4 := by nlinarith [mul_nonneg (neg_nonneg.2 hx) (sq_nonneg (x + 1))]
    have h₂ : exp (-x) < 9 := by
      calc exp (-x) ≤ exp 2 := exp_le_exp.2 (by linarith)
        _ = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
        _ < 9 := by nlinarith [exp_one_lt_three, exp_pos 1]
    calc g x ≤ 4 * exp (-x) := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
      _ < 36 := by linarith
  · have h₁ : x ^ 3 - x + 2 < 0 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx')]
    exact (mul_neg_of_neg_of_pos h₁ (exp_pos _)).trans (by norm_num)

/-- (1) 別解（ロルの定理）：k が実数全体を動くとき，f(k) の最大値は 4，最小値は 0。 -/
theorem part1 : IsGreatest (Set.range f) 4 ∧ IsLeast (Set.range f) 0 := by
  refine ⟨⟨⟨1, (f_le_four 1).antisymm four_le_f_one⟩, ?_⟩, ⟨36, ?_⟩, fun _ _ ↦ zero_le⟩
  · rintro _ ⟨k, rfl⟩
    exact f_le_four k
  · rw [f_eq_encard, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ (g_lt x).ne hx

end Alt.Rolle

end NyushiMath.Waseda.Y2025.Education.Problem04
