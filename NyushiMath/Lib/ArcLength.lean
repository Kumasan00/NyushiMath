module

public import Mathlib

/-!
# 曲線の長さと道のり

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 曲線の長さ（道のり）は速さの定積分 ∫_a^b ‖f'(t)‖ dt。
  Mathlib では曲線の長さを全変動 `eVariationOn`（内接する折れ線の長さの上限）で表す。
- 平面曲線の長さ ∫_a^b √(x'(t)² + y'(t)²) dt，曲線 y = f(x) の長さ ∫_a^b √(1 + f'(x)²) dx，
  数直線上の道のり ∫_a^b |v(t)| dt。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- 弦の長さは速さの積分以下：‖f(y) - f(x)‖ ≤ ∫_x^y ‖f'(t)‖ dt。 -/
theorem norm_sub_le_integral_norm {f f' : ℝ → E} {x y : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc x y)) :
    ‖f y - f x‖ ≤ ∫ t in x..y, ‖f' t‖ := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hf t (by rwa [uIcc_of_le hxy] at ht)) (hf'.intervalIntegrable_of_Icc hxy)]
  exact intervalIntegral.norm_integral_le_integral_norm hxy

omit [CompleteSpace E] in
/-- [x, y] で f' の値が f'(x) から ε 以内なら，弦の長さは速さの積分から 2ε(y - x) 以内：
∫_x^y ‖f'(t)‖ dt ≤ ‖f(y) - f(x)‖ + 2ε(y - x)。 -/
theorem integral_norm_le_norm_sub_add {f f' : ℝ → E} {x y ε : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc x y))
    (hε : ∀ t ∈ Icc x y, ‖f' t - f' x‖ ≤ ε) :
    ∫ t in x..y, ‖f' t‖ ≤ ‖f y - f x‖ + 2 * ε * (y - x) := by
  have h1 : ∫ t in x..y, ‖f' t‖ ≤ (y - x) * ‖f' x‖ + ε * (y - x) := by
    calc ∫ t in x..y, ‖f' t‖ ≤ ∫ _ in x..y, (‖f' x‖ + ε) :=
          intervalIntegral.integral_mono_on hxy (hf'.norm.intervalIntegrable_of_Icc hxy)
            intervalIntegrable_const fun t ht ↦ by
              have := norm_le_norm_add_norm_sub' (f' t) (f' x)
              linarith [hε t ht]
      _ = _ := by simp; ring
  -- g(t) = f(t) - t f'(x) の導関数は f'(t) - f'(x) なので，平均値の不等式から
  -- ‖g(y) - g(x)‖ ≤ ε(y - x)。
  have hg : ∀ t ∈ Icc x y,
      HasDerivWithinAt (fun s ↦ f s - s • f' x) (f' t - f' x) (Icc x y) t := fun t ht ↦ by
    convert ((hf t ht).sub ((hasDerivAt_id t).smul_const (f' x))).hasDerivWithinAt using 1
    · rfl
    · simp
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hg
    (fun t ht ↦ hε t (Ico_subset_Icc_self ht)) y (right_mem_Icc.2 hxy)
  have h2 : (y - x) * ‖f' x‖ ≤ ‖f y - f x‖ + ε * (y - x) := by
    calc (y - x) * ‖f' x‖ = ‖(y - x) • f' x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hxy)]
      _ = ‖(f y - f x) - ((f y - y • f' x) - (f x - x • f' x))‖ := by
          rw [sub_smul]; congr 1; abel
      _ ≤ ‖f y - f x‖ + ‖(f y - y • f' x) - (f x - x • f' x)‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  linarith

/-- 曲線の長さは速さの積分以下：内接する折れ線の各辺は対応する区間での速さの積分以下。 -/
theorem eVariationOn_le_integral_norm {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a b)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖f' t‖) := by
  set G : ℝ → ℝ := fun y ↦ ∫ t in a..y, ‖f' t‖ with hG
  have hint : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable (fun t ↦ ‖f' t‖) volume x y :=
    fun x hx y hy ↦ (hf'.norm.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (f y) (f x) ≤ G y - G x := by
    intro x hx y hy hxy
    rw [dist_eq_norm, hG, intervalIntegral.integral_interval_sub_left (hint a ha y hy)
      (hint a ha x hx)]
    exact norm_sub_le_integral_norm hxy (fun t ht ↦ hf t (Icc_subset_Icc hx.1 hy.2 ht))
      (hf'.mono (Icc_subset_Icc hx.1 hy.2))
  have hmono : MonotoneOn G (Icc a b) := fun x hx y hy hxy ↦
    sub_nonneg.1 (dist_nonneg.trans (hd x hx y hy hxy))
  calc eVariationOn f (Icc a b) ≤ eVariationOn G (Icc a b) := by
        refine iSup_le ?_
        rintro ⟨n, u, hu, us⟩
        refine le_trans ?_ (eVariationOn.sum_le (f := G) (n := n) hu us)
        dsimp only
        gcongr with i
        have hle := hu (Nat.le_succ i)
        rw [edist_dist, edist_dist, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (hmono (us i) (us (i + 1)) hle))]
        exact ENNReal.ofReal_le_ofReal (hd _ (us i) _ (us (i + 1)) hle)
    _ = ENNReal.ofReal (G b - G a) := by
        simpa using hmono.eVariationOn_eq ha (right_mem_Icc.2 hab)
    _ = _ := by simp [G]

/-- 曲線の長さの公式：a ≤ t ≤ b で f(t) が描く曲線の長さ（道のり）は ∫_a^b ‖f'(t)‖ dt。 -/
theorem eVariationOn_eq_integral_norm {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a b)) :
    (eVariationOn f (Icc a b)).toReal = ∫ t in a..b, ‖f' t‖ := by
  have hle := eVariationOn_le_integral_norm hab hf hf'
  have hne : eVariationOn f (Icc a b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal
    (intervalIntegral.integral_nonneg hab fun t _ ↦ norm_nonneg _) hle) ?_
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  -- f' は [a, b] で一様連続なので，幅 δ 未満の区間では f' の値の変動が ε 未満。
  set ε := η / (2 * (b - a) + 1) with hε_def
  have hε : 0 < ε := by have : 0 ≤ b - a := sub_nonneg.2 hab; positivity
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf') ε hε
  -- [a, b] を幅 δ 未満の n 等分に分ける。
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hn
  have hw : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn0.le
  have hwδ : (b - a) / n < δ := by
    rwa [div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hδ]
  set u : ℕ → ℝ := fun i ↦ a + i * ((b - a) / n) with hu_def
  have hmono : Monotone u := fun i j hij ↦ by
    simp only [hu_def]; gcongr
  have hu0 : u 0 = a := by simp [hu_def]
  have hun : u n = b := by simp only [hu_def]; field_simp; ring
  have hstep : ∀ i, u (i + 1) - u i = (b - a) / n := fun i ↦ by simp only [hu_def]; push_cast; ring
  have hmem : ∀ i ∈ Icc 0 n, u i ∈ Icc a b := fun i hi ↦
    ⟨hu0 ▸ hmono hi.1, hun ▸ hmono hi.2⟩
  have hsub : ∀ i < n, Icc (u i) (u (i + 1)) ⊆ Icc a b := fun i hi ↦
    Icc_subset_Icc (hmem i ⟨i.zero_le, hi.le⟩).1 (hmem (i + 1) ⟨(i + 1).zero_le, hi⟩).2
  -- 各小区間で ∫ ‖f'‖ ≤ 弦の長さ + 2ε × 幅。
  have hpiece : ∀ i ∈ Finset.range n, ∫ t in u i..u (i + 1), ‖f' t‖ ≤
      dist (f (u (i + 1))) (f (u i)) + 2 * ε * (u (i + 1) - u i) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [dist_eq_norm]
    refine integral_norm_le_norm_sub_add (hmono (Nat.le_succ i))
      (fun t ht ↦ hf t (hsub i hi ht)) (hf'.mono (hsub i hi)) fun t ht ↦ ?_
    rw [← dist_eq_norm]
    refine (hU t (hsub i hi ht) (u i) (hsub i hi (left_mem_Icc.2 (hmono (Nat.le_succ i))))
      ?_).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    linarith [ht.2, hstep i]
  -- 内接する折れ線の長さは曲線の長さ以下。
  have hpoly : ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ≤
      (eVariationOn f (Icc a b)).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hne, ENNReal.ofReal_sum_of_nonneg
      fun _ _ ↦ dist_nonneg, Finset.range_eq_Ico]
    simpa [edist_dist] using
      eVariationOn.sum_le_of_monotoneOn_Icc (f := f) (hmono.monotoneOn _) hmem
  have hsum : ∑ i ∈ Finset.range n, ∫ t in u i..u (i + 1), ‖f' t‖ = ∫ t in a..b, ‖f' t‖ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦
      (hf'.norm.mono (hsub i hi)).intervalIntegrable_of_Icc (hmono (Nat.le_succ i)), hu0, hun]
  have hwidth : ∑ i ∈ Finset.range n, 2 * ε * (u (i + 1) - u i) = 2 * ε * (b - a) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub u, hun, hu0]
  have h2ε : 2 * ε * (b - a) ≤ η := by
    rw [hε_def, show 2 * (η / (2 * (b - a) + 1)) * (b - a) = η * (2 * (b - a)) /
      (2 * (b - a) + 1) by ring, div_le_iff₀ (by linarith)]
    nlinarith
  calc ∫ t in a..b, ‖f' t‖
      ≤ ∑ i ∈ Finset.range n, (dist (f (u (i + 1))) (f (u i)) + 2 * ε * (u (i + 1) - u i)) :=
        hsum ▸ Finset.sum_le_sum hpiece
    _ ≤ (eVariationOn f (Icc a b)).toReal + η := by
        rw [Finset.sum_add_distrib, hwidth]
        linarith

/-- 曲線の長さの公式：a ≤ t ≤ b で点 (x(t), y(t)) が描く曲線の長さは
∫_a^b √(x'(t)² + y'(t)²) dt（長さが有限であることを含む）。`eVariationOn_eq_integral_norm` で
座標平面の場合。 -/
theorem eVariationOn_eq_ofReal_integral_sqrt {x y x' y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (x' t) t) (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t)
    (hx' : ContinuousOn x' (Icc a b)) (hy' : ContinuousOn y' (Icc a b)) :
    eVariationOn (fun t ↦ !₂[x t, y t]) (Icc a b) =
      ENNReal.ofReal (∫ t in a..b, √(x' t ^ 2 + y' t ^ 2)) := by
  let L := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t ↦ !₂[x t, y t]) !₂[x' t, y' t] t := by
    intro t ht
    have hpi : HasDerivAt (fun t ↦ ![x t, y t]) ![x' t, y' t] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hx t ht
      · simpa using hy t ht
    exact L.hasFDerivAt.comp_hasDerivAt t hpi
  have hc : ContinuousOn (fun t ↦ !₂[x' t, y' t]) (Icc a b) :=
    L.continuous.comp_continuousOn (continuousOn_pi.2 fun i ↦ by fin_cases i <;> simpa)
  have hne : eVariationOn (fun t ↦ !₂[x t, y t]) (Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_le_integral_norm hab hd hc)
  rw [← ENNReal.ofReal_toReal hne, eVariationOn_eq_integral_norm hab hd hc]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- 曲線の長さの公式：a ≤ t ≤ b で点 (x(t), y(t)) が描く曲線の長さは
∫_a^b √(x'(t)² + y'(t)²) dt。`eVariationOn_eq_ofReal_integral_sqrt` を実数で書いたもの。 -/
theorem eVariationOn_eq_integral_sqrt {x y x' y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (x' t) t) (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t)
    (hx' : ContinuousOn x' (Icc a b)) (hy' : ContinuousOn y' (Icc a b)) :
    (eVariationOn (fun t ↦ !₂[x t, y t]) (Icc a b)).toReal =
      ∫ t in a..b, √(x' t ^ 2 + y' t ^ 2) := by
  rw [eVariationOn_eq_ofReal_integral_sqrt hab hx hy hx' hy',
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun t _ ↦ Real.sqrt_nonneg _)]

/-- 曲線 y = f(x) の長さの公式：a ≤ x ≤ b での曲線 y = f(x) の長さは
∫_a^b √(1 + f'(x)²) dx（長さが有限であることを含む）。`eVariationOn_eq_ofReal_integral_sqrt` で
x(t) = t の場合。 -/
theorem eVariationOn_graph_eq_integral_sqrt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    eVariationOn (fun x ↦ (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) (Icc a b) =
      ENNReal.ofReal (∫ x in a..b, √(1 + f' x ^ 2)) := by
  simpa using eVariationOn_eq_ofReal_integral_sqrt (x := id) (x' := fun _ ↦ 1) hab
    (fun t _ ↦ hasDerivAt_id t) hf continuousOn_const hf'

/-- 道のりの公式：数直線上を動く点の時刻 t での位置が x(t)，速度が v(t) のとき，
a ≤ t ≤ b で動く道のりは ∫_a^b |v(t)| dt。`eVariationOn_eq_integral_norm` で数直線の場合。 -/
theorem eVariationOn_eq_integral_abs {x v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t) (hv : ContinuousOn v (Icc a b)) :
    (eVariationOn x (Icc a b)).toReal = ∫ t in a..b, |v t| :=
  eVariationOn_eq_integral_norm hab hx hv

end NyushiMath
