module

public import Mathlib

/-!
# 曲線の長さと道のり

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 曲線の長さ（道のり）は速さの定積分 ∫_a^b ‖f'(t)‖ dt。
  Mathlib では a ≤ t ≤ b で f(t) が描く曲線の長さを `arcLength f a b` で表す（定義は全変動
  `eVariationOn f (Icc a b)`，つまり内接する折れ線の長さの上限）。
- 平面曲線の長さ ∫_a^b √(x'(t)² + y'(t)²) dt，曲線 y = f(x) の長さ ∫_a^b √(1 + f'(x)²) dx，
  数直線上の道のり ∫_a^b |v(t)| dt。
- 曲線を点集合とみた長さ（1次元ハウスドルフ測度 `μH[1]`）は，自分自身と交わらない曲線なら曲線の長さ
  `arcLength` に等しい。図形の周の長さを，周の各部分の曲線の長さの和として求めるときに使う。
  曲線 y = f(x)，x = g(y) の弧の長さの積分の形も置く。Mathlib には線分の `hausdorffMeasure_segment`
  などはあるが，曲線の `arcLength` と `μH[1]` を結ぶ定理はない。

長さは `ℝ≥0∞` の値のまま `arcLength f a b = ENNReal.ofReal (∫ …)` の形で書く（`toReal` をとった形は，
長さが有限であることが主張の外に出るので置かない）。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- 弦の長さは速さの積分以下：‖f(y) - f(x)‖ ≤ ∫_x^y ‖f'(t)‖ dt。 -/
private theorem norm_sub_le_integral_norm {f f' : ℝ → E} {x y : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc x y)) :
    ‖f y - f x‖ ≤ ∫ t in x..y, ‖f' t‖ := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hf t (by rwa [uIcc_of_le hxy] at ht)) (hf'.intervalIntegrable_of_Icc hxy)]
  exact intervalIntegral.norm_integral_le_integral_norm hxy

omit [CompleteSpace E] in
/-- [x, y] で f' の値が f'(x) から ε 以内なら，弦の長さは速さの積分から 2ε(y - x) 以内：
∫_x^y ‖f'(t)‖ dt ≤ ‖f(y) - f(x)‖ + 2ε(y - x)。 -/
private theorem integral_norm_le_norm_sub_add {f f' : ℝ → E} {x y ε : ℝ} (hxy : x ≤ y)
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
private theorem arcLength_le_integral_norm {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a b)) :
    arcLength f a b ≤ ENNReal.ofReal (∫ t in a..b, ‖f' t‖) := by
  rw [arcLength]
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

/-- 曲線の長さの公式：a ≤ t ≤ b で f(t) が描く曲線の長さ（道のり）は ∫_a^b ‖f'(t)‖ dt
（長さが有限であることを含む）。 -/
theorem arcLength_eq_ofReal_integral_norm {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a b)) :
    arcLength f a b = ENNReal.ofReal (∫ t in a..b, ‖f' t‖) := by
  have hle := arcLength_le_integral_norm hab hf hf'
  rw [arcLength] at hle ⊢
  -- 長さは速さの積分以下なので有限。実数として等しいことを示せばよい。
  have hne : eVariationOn f (Icc a b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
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
∫_a^b √(x'(t)² + y'(t)²) dt（長さが有限であることを含む）。`arcLength_eq_ofReal_integral_norm` で
座標平面の場合。 -/
theorem arcLength_eq_ofReal_integral_sqrt {x y x' y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (x' t) t) (hy : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t)
    (hx' : ContinuousOn x' (Icc a b)) (hy' : ContinuousOn y' (Icc a b)) :
    arcLength (fun t ↦ !₂[x t, y t]) a b =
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
  rw [arcLength_eq_ofReal_integral_norm hab hd hc]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- 曲線 y = f(x) の長さの公式：a ≤ x ≤ b での曲線 y = f(x) の長さは
∫_a^b √(1 + f'(x)²) dx（長さが有限であることを含む）。`arcLength_eq_ofReal_integral_sqrt` で
x(t) = t の場合。 -/
theorem arcLength_graph_eq_integral_sqrt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    arcLength (fun x ↦ (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) a b =
      ENNReal.ofReal (∫ x in a..b, √(1 + f' x ^ 2)) := by
  simpa using arcLength_eq_ofReal_integral_sqrt (x := id) (x' := fun _ ↦ 1) hab
    (fun t _ ↦ hasDerivAt_id t) hf continuousOn_const hf'

/-- 道のりの公式：数直線上を動く点の時刻 t での位置が x(t)，速度が v(t) のとき，
a ≤ t ≤ b で動く道のりは ∫_a^b |v(t)| dt（道のりが有限であることを含む）。
`arcLength_eq_ofReal_integral_norm` で数直線の場合。 -/
theorem arcLength_eq_ofReal_integral_abs {x v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t) (hv : ContinuousOn v (Icc a b)) :
    arcLength x a b = ENNReal.ofReal (∫ t in a..b, |v t|) :=
  arcLength_eq_ofReal_integral_norm hab hx hv

/-! ### 点集合としての曲線の長さ -/

/-- 連結な図形の長さは，その上の2点の距離以上：S が連結で x，y ∈ S なら，
|xy| ≤ (S の1次元ハウスドルフ測度)。 -/
private theorem edist_le_hausdorffMeasure_of_isPreconnected {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : IsPreconnected S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : edist x y ≤ μH[1] S := by
  -- x からの距離は S 上で 0 から |xy| までのすべての値をとり，距離をとる写像は長さを増やさない。
  have hsub : Icc 0 (dist y x) ⊆ (dist · x) '' S := by
    have := (hS.image (dist · x) (by fun_prop)).Icc_subset (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)
    simpa using this
  calc edist x y = μH[1] (Icc 0 (dist y x)) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, edist_comm, edist_dist]
    _ ≤ μH[1] ((dist · x) '' S) := measure_mono hsub
    _ ≤ μH[1] S := by
        simpa using (LipschitzWith.dist_left x).hausdorffMeasure_image_le zero_le_one S

/-- 曲線を点集合とみた長さは曲線の長さ以下（同じところを2度通る曲線では等しいとは限らない）。 -/
private theorem hausdorffMeasure_image_le_arcLength {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : ℝ → X} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    μH[1] (f '' Icc a b) ≤ arcLength f a b := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty hab.not_ge]
  -- f は [a, b] で一様連続なので，1/(k + 1) に対し，十分細かい等分では各小区間の像の直径が
  -- 1/(k + 1) 以下になる。
  have hpart (k : ℕ) : ∃ (n : ℕ) (u : ℕ → ℝ), Monotone u ∧ u 0 = a ∧ u n = b ∧
      ∀ i < n, Metric.ediam (f '' Icc (u i) (u (i + 1))) ≤ ENNReal.ofReal (1 / (k + 1)) := by
    obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) (1 / (k + 1)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hab) hδ.le) hn
    have hw : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn0.le
    have hwδ : (b - a) / n < δ := by rwa [div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hδ]
    have hmono : Monotone fun i : ℕ ↦ a + i * ((b - a) / n) := fun i j hij ↦ by
      dsimp only; gcongr
    have hun : a + n * ((b - a) / n) = b := by field_simp; ring
    refine ⟨n, fun i ↦ a + i * ((b - a) / n), hmono, by simp, hun, fun i hi ↦ ?_⟩
    have hsub : Icc (a + i * ((b - a) / n)) (a + (i + 1 : ℕ) * ((b - a) / n)) ⊆ Icc a b :=
      Icc_subset_Icc (le_add_of_nonneg_right (by positivity))
        ((hmono (Nat.succ_le_of_lt hi)).trans_eq hun)
    refine Metric.ediam_le ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (hU s (hsub hs) t (hsub ht) ?_).le
    refine (Real.dist_le_of_mem_Icc hs ht).trans_lt (lt_of_eq_of_lt ?_ hwδ)
    push_cast
    ring
  choose n u hu hu0 hun hd using hpart
  have hr : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((k : ℝ) + 1))) Filter.atTop
      (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  -- 像は点 f(a) と小区間の像で覆われる。1点の長さは 0。
  have hcover (k : ℕ) :
      f '' Ioc a b ⊆ ⋃ i : Fin (n k), f '' Icc (u k i) (u k (i + 1)) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← hu0 k, ← hun k] at ht
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 (Ioc_subset_biUnion_Ioc (n k) (u k) ht)
    exact mem_iUnion.2 ⟨⟨i, Finset.mem_range.1 hi⟩, mem_image_of_mem f (Ioc_subset_Icc_self hti)⟩
  have : NullSingletonClass (μH[1] : Measure X) := Measure.nullSingletonClass_hausdorff X one_pos
  rw [← insert_left_Ioc hab, image_insert_eq, measure_congr (insert_ae_eq_self _ _)]
  refine (Measure.hausdorffMeasure_le_liminf_sum 1 _ _ hr
    (fun k (i : Fin (n k)) ↦ f '' Icc (u k i) (u k (i + 1)))
    (Filter.Eventually.of_forall fun k i ↦ hd k i i.isLt)
    (Filter.Eventually.of_forall hcover)).trans ?_
  -- 各小区間の像の直径はその部分の曲線の長さ以下で，それらの和は曲線の長さ。
  refine Filter.liminf_le_of_le (by isBoundedDefault) fun c hc ↦ ?_
  obtain ⟨k, hk⟩ := hc.exists
  refine hk.trans ?_
  simp only [ENNReal.rpow_one]
  calc ∑ i : Fin (n k), Metric.ediam (f '' Icc (u k i) (u k (i + 1)))
      ≤ ∑ i : Fin (n k), arcLength f (u k i) (u k (i + 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ Metric.ediam_le ?_
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
        exact eVariationOn.edist_le f hs ht
    _ = arcLength f a b := by
        rw [Fin.sum_univ_eq_sum_range fun i ↦ arcLength f (u k i) (u k (i + 1)),
          arcLength_sum f (hu k), hu0, hun]

/-- 曲線を点集合とみた長さ（1次元ハウスドルフ測度）は曲線の長さに等しい：f が a ≤ t ≤ b で連続で，
異なる t に異なる点が対応する（曲線が自分自身と交わらない）とき，f(t) が描く図形の長さは
`arcLength f a b`（長さが ∞ の場合も含む）。受験では，図形の周の長さを各部分の曲線の長さの和として
求めるときに，断りなく使われる。 -/
theorem hausdorffMeasure_image_eq_arcLength {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : ℝ → X} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hinj : InjOn f (Icc a b)) : μH[1] (f '' Icc a b) = arcLength f a b := by
  refine le_antisymm (hausdorffMeasure_image_le_arcLength hf) ?_
  have : NullSingletonClass (μH[1] : Measure X) := Measure.nullSingletonClass_hausdorff X one_pos
  -- 内接する折れ線の長さが像の長さ以下であることを示せばよい。
  refine iSup_le ?_
  rintro ⟨n, u, hu, us⟩
  dsimp only
  have hsub (i : ℕ) : Icc (u i) (u (i + 1)) ⊆ Icc a b := Icc_subset_Icc (us i).1 (us (i + 1)).2
  have hle (i : ℕ) : u i ≤ u (i + 1) := hu (Nat.le_succ i)
  -- 端点を除いた弧 f([uᵢ, uᵢ₊₁)) は，単射性から互いに交わらない。
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ f '' Ico (u i) (u (i + 1))) := by
    intro i j hij
    have := hu.pairwise_disjoint_on_Ico_succ hij
    rw [Function.onFun, disjoint_left] at this ⊢
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    obtain rfl := hinj (hsub j (Ico_subset_Icc_self ht)) (hsub i (Ico_subset_Icc_self hs)) hts
    exact this hs ht
  have hmeas (i : ℕ) : MeasurableSet (f '' Ico (u i) (u (i + 1))) := by
    have : f '' Ico (u i) (u (i + 1)) = f '' Icc (u i) (u (i + 1)) \ {f (u (i + 1))} := by
      rw [← Icc_sdiff_right, (hinj.mono (hsub i)).image_sdiff_subset
        (singleton_subset_iff.2 (right_mem_Icc.2 (hle i))), image_singleton]
    rw [this]
    exact ((isCompact_Icc.image_of_continuousOn (hf.mono (hsub i))).measurableSet).diff
      (measurableSet_singleton _)
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, μH[1] (f '' Ico (u i) (u (i + 1))) := by
        -- 折れ線の各辺は，両端を結ぶ弧（連結）の長さ以下。
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← measure_congr (insert_ae_eq_self (f (u (i + 1))) _), ← image_insert_eq,
          insert_right_Ico (hle i)]
        exact edist_le_hausdorffMeasure_of_isPreconnected
          (isPreconnected_Icc.image f (hf.mono (hsub i)))
          (mem_image_of_mem f (right_mem_Icc.2 (hle i)))
          (mem_image_of_mem f (left_mem_Icc.2 (hle i)))
    _ = μH[1] (⋃ i ∈ Finset.range n, f '' Ico (u i) (u (i + 1))) :=
        (measure_biUnion_finset (hdisj.set_pairwise _) fun i _ ↦ hmeas i).symm
    _ ≤ μH[1] (f '' Icc a b) :=
        measure_mono (iUnion₂_subset fun i _ ↦ image_mono (Ico_subset_Icc_self.trans (hsub i)))

/-- 曲線 y = f(x) の弧を点集合とみた長さ：a ≤ x ≤ b での曲線 y = f(x) の弧の長さは
∫_a^b √(1 + f'(x)²) dx。`hausdorffMeasure_image_eq_arcLength` で関数のグラフの場合。 -/
theorem hausdorffMeasure_graph_eq_integral_sqrt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (Icc a b)) :
    μH[1] ((fun x ↦ (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) '' Icc a b) =
      ENNReal.ofReal (∫ x in a..b, √(1 + f' x ^ 2)) := by
  have hc : ContinuousOn f (Icc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  rw [hausdorffMeasure_image_eq_arcLength (by fun_prop) fun x _ y _ h ↦ ?_,
    arcLength_graph_eq_integral_sqrt hab hf hf']
  simpa using congrArg (· 0) h

/-- 曲線 x = g(y) の弧を点集合とみた長さ：a ≤ y ≤ b での曲線 x = g(y) の弧の長さは
∫_a^b √(1 + g'(y)²) dy。`hausdorffMeasure_image_eq_arcLength` で x を y の関数とみたグラフの場合。
y = f(x) の形では接線が y 軸に平行になる点があるときに使う。 -/
theorem hausdorffMeasure_graph_swap_eq_integral_sqrt {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y) (hg' : ContinuousOn g' (Icc a b)) :
    μH[1] ((fun y ↦ (!₂[g y, y] : EuclideanSpace ℝ (Fin 2))) '' Icc a b) =
      ENNReal.ofReal (∫ y in a..b, √(1 + g' y ^ 2)) := by
  have hc : ContinuousOn g (Icc a b) := fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt
  rw [hausdorffMeasure_image_eq_arcLength (by fun_prop) fun x _ y _ h ↦ ?_,
    arcLength_eq_ofReal_integral_sqrt (y := fun y ↦ y) hab hg (fun y _ ↦ hasDerivAt_id y) hg'
      continuousOn_const]
  · simp [add_comm]
  · simpa using congrArg (· 1) h

end NyushiMath
