module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 外接多角形の周の長さ

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 円に外接する多角形の周の長さ：中心 O，半径 r の円に外接する多角形（O からの距離がすべて r の
  直線で区切られる半平面の共通部分）で，隣り合う辺の単位法線のなす角が a，b の辺の長さは
  r(tan(a/2) + tan(b/2))，周の長さはその和。

- 凸多角形の周で囲まれた部分は多角形の内部：有界な凸集合 K の境界の補集合の連結成分のうち，
  有界なものに属する点全体は K の内部。K がコンパクトで内部が空でなければ，その閉包（境界を含む
  囲まれた部分）は K。

多角形の周は境界 `frontier` の1次元ハウスドルフ測度 `μH[1]` で書く。直線 j は，単位法線
(cos β_j, sin β_j) で O からの距離が r の直線 (x - O)·(cos β_j, sin β_j) = r。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Real

/-- 直線 (x - O)·(cos β, sin β) = r 上の，接点 O + r(cos β, sin β) からの符号つき距離が t の点
O + r(cos β, sin β) + t(-sin β, cos β) の，(cos γ, sin γ) 方向の成分は r cos(γ - β) + t sin(γ - β)。 -/
private theorem inner_tangentLine (O : EuclideanSpace ℝ (Fin 2)) (r β γ t : ℝ) :
    (!₂[O 0 + r * cos β - t * sin β, O 1 + r * sin β + t * cos β] 0 - O 0) * cos γ +
      (!₂[O 0 + r * cos β - t * sin β, O 1 + r * sin β + t * cos β] 1 - O 1) * sin γ =
      r * cos (γ - β) + t * sin (γ - β) := by
  simp only [cos_sub, sin_sub]
  simp
  ring

/-- 直線 (x - O)·(cos β, sin β) = r 上の点 x は，接点からの符号つき距離
t = (x - O)·(-sin β, cos β) で O + r(cos β, sin β) + t(-sin β, cos β) と表せる。 -/
private theorem eq_tangentLine {O x : EuclideanSpace ℝ (Fin 2)} {r β : ℝ}
    (h : (x 0 - O 0) * cos β + (x 1 - O 1) * sin β = r) :
    x = !₂[O 0 + r * cos β - (-(x 0 - O 0) * sin β + (x 1 - O 1) * cos β) * sin β,
      O 1 + r * sin β + (-(x 0 - O 0) * sin β + (x 1 - O 1) * cos β) * cos β] := by
  have hs := sin_sq_add_cos_sq β
  ext i
  fin_cases i
  · simp [← h]
    linear_combination (-(x 0 - O 0)) * hs
  · simp [← h]
    linear_combination (-(x 1 - O 1)) * hs

/-- t ↦ O + r(cos β, sin β) + t(-sin β, cos β) は等長写像。 -/
private theorem isometry_tangentLine (O : EuclideanSpace ℝ (Fin 2)) (r β : ℝ) :
    Isometry fun t : ℝ ↦ !₂[O 0 + r * cos β - t * sin β, O 1 + r * sin β + t * cos β] := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [Real.dist_eq, ← pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero, sq_abs,
    dist_sq_eq_fin_two]
  simp
  linear_combination (s - t) ^ 2 * sin_sq_add_cos_sq β

/-- 0 ≤ h，h ≤ y ≤ 2π - h ならば cos y ≤ cos h。 -/
theorem cos_le_cos_of_mem_Icc {h y : ℝ} (h0 : 0 ≤ h) (hy : y ∈ Set.Icc h (2 * π - h)) :
    cos y ≤ cos h := by
  rcases le_total y π with hyπ | hyπ
  · exact cos_le_cos_of_nonneg_of_le_pi h0 hyπ hy.1
  · rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith [hy.2])

/-- 0 < b < π のとき，r cos b + t sin b ≤ r ならば t ≤ r tan(b/2)
（隣の辺の直線による制限）。 -/
private theorem le_mul_tan_half {r b t : ℝ} (hb : b ∈ Set.Ioo 0 π) (h : r * cos b + t * sin b ≤ r) :
    t ≤ r * tan (b / 2) := by
  have hs : 0 < sin (b / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2, pi_pos])
  have hc : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2]⟩
  have h2 : b = 2 * (b / 2) := by ring
  rw [h2, sin_two_mul, cos_two_mul] at h
  rw [tan_eq_sin_div_cos, mul_div_assoc', le_div_iff₀ hc]
  have : sin (b / 2) * (t * cos (b / 2)) ≤ sin (b / 2) * (r * sin (b / 2)) := by
    have e : r * sin (b / 2) ^ 2 = r - r * cos (b / 2) ^ 2 := by
      linear_combination r * sin_sq_add_cos_sq (b / 2)
    nlinarith [e]
  exact le_of_mul_le_mul_left this hs

/-- b ≤ δ ≤ 2π - a のとき r cos δ + r tan(b/2) sin δ ≤ r（辺の一端が他の半平面に含まれる）。 -/
private theorem tangentLine_upper_le {r a b δ : ℝ} (hr : 0 < r) (ha : a ∈ Set.Ioo 0 π)
    (hb : b ∈ Set.Ioo 0 π) (hδ : δ ∈ Set.Icc b (2 * π - a)) :
    r * cos δ + r * tan (b / 2) * sin δ ≤ r := by
  have hc : 0 < cos (b / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2]⟩
  have key : cos (δ - b / 2) ≤ cos (b / 2) := cos_le_cos_of_mem_Icc (by linarith [hb.1])
    ⟨by linarith [hδ.1], by linarith [hδ.2, ha.1]⟩
  rw [cos_sub] at key
  have : r * cos δ + r * tan (b / 2) * sin δ =
      r * (cos δ * cos (b / 2) + sin δ * sin (b / 2)) / cos (b / 2) := by
    rw [tan_eq_sin_div_cos]; field_simp
  rw [this, div_le_iff₀ hc]
  nlinarith

/-- b ≤ δ ≤ 2π - a のとき r cos δ - r tan(a/2) sin δ ≤ r（辺の他端が他の半平面に含まれる）。 -/
private theorem tangentLine_lower_le {r a b δ : ℝ} (hr : 0 < r) (ha : a ∈ Set.Ioo 0 π)
    (hb : b ∈ Set.Ioo 0 π) (hδ : δ ∈ Set.Icc b (2 * π - a)) :
    r * cos δ + -(r * tan (a / 2)) * sin δ ≤ r := by
  have hc : 0 < cos (a / 2) := cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], by linarith [ha.2]⟩
  have key : cos (δ + a / 2) ≤ cos (a / 2) := cos_le_cos_of_mem_Icc (by linarith [ha.1])
    ⟨by linarith [hδ.1, hb.1], by linarith [hδ.2]⟩
  rw [cos_add] at key
  have : r * cos δ + -(r * tan (a / 2)) * sin δ =
      r * (cos δ * cos (a / 2) - sin δ * sin (a / 2)) / cos (a / 2) := by
    rw [tan_eq_sin_div_cos]; field_simp; ring
  rw [this, div_le_iff₀ hc]
  nlinarith

/-- t の1次式 r cos δ + t sin δ が区間の両端で r 以下なら，区間全体で r 以下。 -/
private theorem affine_le_of_endpoints {r δ L R t : ℝ} (ht : t ∈ Set.Icc L R)
    (hL : r * cos δ + L * sin δ ≤ r) (hR : r * cos δ + R * sin δ ≤ r) :
    r * cos δ + t * sin δ ≤ r := by
  rcases le_total 0 (sin δ) with h | h
  · nlinarith [mul_le_mul_of_nonneg_right ht.2 h]
  · nlinarith [mul_le_mul_of_nonpos_right ht.1 h]

/-- 外接多角形の1辺：単位法線の角が β_k（k ∈ ι）で O からの距離がすべて r の半平面の共通部分で，
直線 j の隣の直線の法線の角が β_j + b と β_j - a（0 < a, b < π）で，他の法線の角は β_j + b から
β_j + 2π - a の間にあるならば，直線 j 上の部分（辺）は，接点からの符号つき距離が -r tan(a/2) 以上
r tan(b/2) 以下の点全体。 -/
private theorem face_circumscribedPolygon {ι : Type*} (O : EuclideanSpace ℝ (Fin 2)) (β : ι → ℝ)
    {r : ℝ} (hr : 0 < r) (j : ι) {a b : ℝ} (ha : a ∈ Set.Ioo 0 π) (hb : b ∈ Set.Ioo 0 π)
    (hnext : ∃ k, ∃ m : ℤ, β k = β j + b + m * (2 * π))
    (hprev : ∃ k, ∃ m : ℤ, β k = β j - a + m * (2 * π))
    (hother : ∀ k, k ≠ j → ∃ m : ℤ, β k - β j + m * (2 * π) ∈ Set.Icc b (2 * π - a)) :
    {x : EuclideanSpace ℝ (Fin 2) | (∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) ≤ r) ∧
        (x 0 - O 0) * cos (β j) + (x 1 - O 1) * sin (β j) = r} =
      (fun t : ℝ ↦ !₂[O 0 + r * cos (β j) - t * sin (β j), O 1 + r * sin (β j) + t * cos (β j)]) ''
        Set.Icc (-(r * tan (a / 2))) (r * tan (b / 2)) := by
  ext x
  constructor
  · rintro ⟨hx, hxj⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ,
        x = !₂[O 0 + r * cos (β j) - t * sin (β j), O 1 + r * sin (β j) + t * cos (β j)] :=
      ⟨_, eq_tangentLine hxj⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨k, m, hk⟩ := hprev
      have h := hx k
      rw [inner_tangentLine, hk, show β j - a + m * (2 * π) - β j = -a + m * (2 * π) by ring,
        cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_neg, sin_neg] at h
      have := le_mul_tan_half ha (r := r) (t := -t) (by linarith)
      linarith
    · obtain ⟨k, m, hk⟩ := hnext
      have h := hx k
      rw [inner_tangentLine, hk, show β j + b + m * (2 * π) - β j = b + m * (2 * π) by ring,
        cos_add_int_mul_two_pi, sin_add_int_mul_two_pi] at h
      exact le_mul_tan_half hb h
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun k ↦ ?_, by rw [inner_tangentLine, sub_self, cos_zero, sin_zero]; ring⟩
    rw [inner_tangentLine]
    by_cases hk : k = j
    · subst hk; rw [sub_self, cos_zero, sin_zero]; ring_nf; rfl
    obtain ⟨m, hm⟩ := hother k hk
    rw [← cos_add_int_mul_two_pi _ m, ← sin_add_int_mul_two_pi _ m]
    exact affine_le_of_endpoints ht (tangentLine_lower_le hr ha hb hm)
      (tangentLine_upper_le hr ha hb hm)

/-- 有限個の半平面 (x - O)·(cos β_k, sin β_k) ≤ r の共通部分の境界は，各直線上の部分（辺）の
和集合。 -/
private theorem frontier_inter_halfPlanes {ι : Type*} [Finite ι] (O : EuclideanSpace ℝ (Fin 2))
    (β : ι → ℝ) (r : ℝ) :
    frontier {x : EuclideanSpace ℝ (Fin 2) |
        ∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) ≤ r} =
      ⋃ j, {x : EuclideanSpace ℝ (Fin 2) |
        (∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) ≤ r) ∧
          (x 0 - O 0) * cos (β j) + (x 1 - O 1) * sin (β j) = r} := by
  have hcont (α : ℝ) : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 - O 0) * cos α + (x 1 - O 1) * sin α := by fun_prop
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) |
      ∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) ≤ r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le (hcont _) continuous_const
  rw [hclosed.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hint⟩
    by_contra hne
    push Not at hne
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) |
        ∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) < r} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (hcont _) continuous_const
    have hsub : {x : EuclideanSpace ℝ (Fin 2) |
          ∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) < r} ⊆
        {x | ∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) ≤ r} :=
      fun y hy k ↦ (hy k).le
    exact hint (interior_maximal hsub hopen fun k ↦ lt_of_le_of_ne (hx k) (hne k hx))
  · rintro ⟨j, hx, hxj⟩
    refine ⟨hx, fun hint ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hy : !₂[x 0 + ε / 2 * cos (β j), x 1 + ε / 2 * sin (β j)] ∈ Metric.ball x ε := by
      have hd : dist !₂[x 0 + ε / 2 * cos (β j), x 1 + ε / 2 * sin (β j)] x ^ 2 =
          (ε / 2) ^ 2 := by
        rw [dist_sq_eq_fin_two]
        simp
        linear_combination (ε / 2) ^ 2 * cos_sq_add_sin_sq (β j)
      rw [Metric.mem_ball, (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 hd]
      linarith
    have h := hball hy j
    simp at h
    nlinarith [sin_sq_add_cos_sq (β j)]

/-- 平面の閉集合の有限族で，どの2つの共通部分も高々1点ならば，和集合の μH[1] は各集合の μH[1]
の和。 -/
private theorem hausdorffMeasure_iUnion_of_subsingleton {ι : Type*} [Fintype ι]
    (F : ι → Set (EuclideanSpace ℝ (Fin 2))) (hF : ∀ i, IsClosed (F i))
    (hdisj : ∀ i j, i ≠ j → (F i ∩ F j).Subsingleton) :
    μH[1] (⋃ i, F i) = ∑ i, μH[1] (F i) := by
  rw [measure_iUnion₀ ?_ fun i ↦ (hF i).measurableSet.nullMeasurableSet, tsum_fintype]
  intro i j hij
  rcases (hdisj i j hij).eq_empty_or_singleton with h | ⟨z, h⟩
  · exact (by rw [h, measure_empty] : μH[1] (F i ∩ F j) = 0)
  · exact (by rw [h, ← segment_same ℝ z, hausdorffMeasure_segment, edist_self] :
      μH[1] (F i ∩ F j) = 0)

/-- 外接多角形の周の長さ：単位法線の角が β_j で O からの距離がすべて r（> 0）の半平面の共通部分
（中心 O，半径 r の円に外接する多角形）で，各直線 j の隣の直線の法線の角が β_j + b_j と
β_j - a_j（0 < a_j, b_j < π）で，他の法線の角はその間にない（β_j + b_j から β_j + 2π - a_j の
間にある）とき，境界の μH[1] は Σ_j r(tan(a_j/2) + tan(b_j/2))。 -/
theorem hausdorffMeasure_frontier_circumscribedPolygon {ι : Type*} [Fintype ι]
    (O : EuclideanSpace ℝ (Fin 2)) (β a b : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (ha : ∀ j, a j ∈ Set.Ioo 0 π) (hb : ∀ j, b j ∈ Set.Ioo 0 π)
    (hnext : ∀ j, ∃ k, ∃ m : ℤ, β k = β j + b j + m * (2 * π))
    (hprev : ∀ j, ∃ k, ∃ m : ℤ, β k = β j - a j + m * (2 * π))
    (hother : ∀ j k, k ≠ j → ∃ m : ℤ, β k - β j + m * (2 * π) ∈ Set.Icc (b j) (2 * π - a j)) :
    μH[1] (frontier {x : EuclideanSpace ℝ (Fin 2) |
        ∀ k, (x 0 - O 0) * cos (β k) + (x 1 - O 1) * sin (β k) ≤ r}) =
      ∑ j, ENNReal.ofReal (r * (tan (a j / 2) + tan (b j / 2))) := by
  have hface (j : ι) :=
    face_circumscribedPolygon O β hr j (ha j) (hb j) (hnext j) (hprev j) (hother j)
  rw [frontier_inter_halfPlanes, hausdorffMeasure_iUnion_of_subsingleton]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hface, (isometry_tangentLine O r (β j)).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    ring_nf
  · intro j
    rw [hface]
    exact (isCompact_Icc.image (isometry_tangentLine O r (β j)).continuous).isClosed
  · rintro j k hjk x ⟨⟨-, hxj⟩, ⟨-, hxk⟩⟩ y ⟨⟨-, hyj⟩, ⟨-, hyk⟩⟩
    obtain ⟨m, hm⟩ := hother j k (Ne.symm hjk)
    obtain ⟨s, rfl⟩ : ∃ s : ℝ,
        x = !₂[O 0 + r * cos (β j) - s * sin (β j), O 1 + r * sin (β j) + s * cos (β j)] :=
      ⟨_, eq_tangentLine hxj⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ,
        y = !₂[O 0 + r * cos (β j) - t * sin (β j), O 1 + r * sin (β j) + t * cos (β j)] :=
      ⟨_, eq_tangentLine hyj⟩
    rw [inner_tangentLine, ← cos_add_int_mul_two_pi _ m, ← sin_add_int_mul_two_pi _ m]
      at hxk hyk
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = β k - β j + m * (2 * π) := ⟨_, rfl⟩
    rw [← hδ] at hm hxk hyk
    have hmin : min (a j) (b j) ∈ Set.Ioo 0 π :=
      ⟨lt_min (ha j).1 (hb j).1, (min_le_left _ _).trans_lt (ha j).2⟩
    have hcos : cos δ < 1 := by
      calc cos δ ≤ cos (min (a j) (b j)) := cos_le_cos_of_mem_Icc hmin.1.le
            ⟨(min_le_right _ _).trans hm.1, by linarith [hm.2, min_le_left (a j) (b j)]⟩
        _ < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hmin.2.le hmin.1
        _ = 1 := cos_zero
    have hsin : sin δ ≠ 0 := by
      intro h0
      rw [h0] at hxk
      nlinarith
    have : s = t := mul_right_cancel₀ hsin (by linarith)
    rw [this]

section Enclosed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 凸集合 K の閉包の外の点 p と K の点 c について，c から p へ向かう半直線の p より先の部分
{c + t(p - c) | t ≥ 1} は K の閉包と交わらない（交わると，凸性から p が K の閉包に入る）。 -/
private theorem add_smul_sub_notMem_closure {K : Set E} (hK : Convex ℝ K) {c p : E} (hc : c ∈ K)
    (hp : p ∉ closure K) {t : ℝ} (ht : 1 ≤ t) : c + t • (p - c) ∉ closure K := by
  intro h
  apply hp
  have ht0 : 0 < t := by linarith
  have hmem := hK.closure.add_smul_sub_mem (subset_closure hc) h
    ⟨by positivity, (div_le_one ht0).2 ht⟩ (t := 1 / t)
  convert hmem using 1
  rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel ht0.ne', one_smul, add_sub_cancel]

/-- 凸多角形の周で囲まれた部分は多角形の内部：空でない有界な凸集合 K について，境界 `frontier K`
上にない点 p のうち，p を含む `(frontier K)ᶜ` の連結成分が有界なもの全体は K の内部。
内部の点の連結成分は内部に含まれて有界で，K の閉包の外の点の連結成分は，K の点から延ばした
半直線を含んで有界でない。 -/
theorem enclosed_frontier_eq_interior {K : Set E} (hK : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hne : K.Nonempty) :
    {p | p ∉ frontier K ∧ Bornology.IsBounded (connectedComponentIn (frontier K)ᶜ p)} =
      interior K := by
  ext p
  constructor
  · rintro ⟨hp, hbd⟩
    by_contra hpi
    have hpc : p ∉ closure K := fun h ↦ hp ⟨h, hpi⟩
    obtain ⟨c, hc⟩ := hne
    have hray : (fun t : ℝ ↦ c + t • (p - c)) '' Set.Ici 1 ⊆
        connectedComponentIn (frontier K)ᶜ p := by
      refine (isPreconnected_Ici.image _ (by fun_prop : Continuous fun t : ℝ ↦ c + t • (p - c)
        ).continuousOn).subset_connectedComponentIn ⟨1, Set.mem_Ici.2 le_rfl, by simp⟩ ?_
      rintro _ ⟨t, ht, rfl⟩ hfr
      exact add_smul_sub_notMem_closure hK hc hpc ht hfr.1
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hbd.subset hray)
    have hpc0 : 0 < ‖p - c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hpc (h ▸ subset_closure hc))
    set t := max 1 ((R + ‖c‖ + 1) / ‖p - c‖)
    have h1 := hR _ ⟨t, Set.mem_Ici.2 (le_max_left _ _), rfl⟩
    have h2 : (R + ‖c‖ + 1) / ‖p - c‖ * ‖p - c‖ ≤ t * ‖p - c‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpc0.le
    rw [div_mul_cancel₀ _ hpc0.ne'] at h2
    have h3 : ‖t • (p - c)‖ ≤ ‖c + t • (p - c)‖ + ‖c‖ := by
      simpa using norm_sub_le (c + t • (p - c)) c
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
    linarith
  · intro hp
    refine ⟨fun h ↦ h.2 hp, hb.subset ((isPreconnected_connectedComponentIn
      |>.subset_left_of_subset_union isOpen_interior (isClosed_closure (s := K)).isOpen_compl ?_ ?_
        ⟨p, mem_connectedComponentIn fun h ↦ h.2 hp, hp⟩).trans interior_subset)⟩
    · exact Set.disjoint_compl_right_iff_subset.2 (interior_subset.trans subset_closure)
    · intro x hx
      have hx' := connectedComponentIn_subset _ _ hx
      by_cases h : x ∈ interior K
      · exact Or.inl h
      · exact Or.inr fun hc ↦ hx' ⟨hc, h⟩

/-- 凸な図形の周で囲まれた部分（境界を含む）はもとの図形：内部が空でないコンパクトな凸集合 K に
ついて，境界 `frontier K` で囲まれた部分の閉包は K。`enclosed_frontier_eq_interior` の両辺の閉包を
とったもの（内部が空でない閉凸集合は，内部の閉包に等しい）。 -/
theorem closure_enclosed_frontier_eq {K : Set E} (hK : Convex ℝ K) (hc : IsCompact K)
    (hne : (interior K).Nonempty) :
    closure {p | p ∉ frontier K ∧ Bornology.IsBounded (connectedComponentIn (frontier K)ᶜ p)} =
      K := by
  rw [enclosed_frontier_eq_interior hK hc.isBounded (hne.mono interior_subset),
    hK.closure_interior_eq_closure_of_nonempty_interior hne, hc.isClosed.closure_eq]

end Enclosed

end NyushiMath
