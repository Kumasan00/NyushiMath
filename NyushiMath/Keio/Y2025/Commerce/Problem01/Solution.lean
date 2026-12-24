module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Circle
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Sphere

/-!
# 慶應義塾大学 2025年度入試 商学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem01

open MeasureTheory Real

/-! ### (i) -/

/-- 5 個の値 25，13，19，c，31 からなるデータ。 -/
def data (c : ℝ) : Fin 5 → ℝ := ![25, 13, 19, c, 31]

/-- 5 個の値からなるデータの平均値。 -/
noncomputable def mean (x : Fin 5 → ℝ) : ℝ := (∑ i, x i) / 5

/-- 5 個の値からなるデータの分散：偏差（平均値との差）の 2 乗の平均値。 -/
noncomputable def variance (x : Fin 5 → ℝ) : ℝ := mean fun i ↦ (x i - mean x) ^ 2

/-- (i) (1)(2) データの平均値が c + 4 であるのは c = 17 のとき。(3)(4) そのとき（(1)(2) の値を代入），
データの分散は 40。 -/
theorem part1 (c : ℝ) : (mean (data c) = c + 4 ↔ c = 17) ∧ variance (data 17) = 40 := by
  constructor
  · simp only [mean, data, Fin.sum_univ_five, Matrix.cons_val]
    constructor <;> intro h <;> linarith
  · simp only [variance, mean, data, Fin.sum_univ_five, Matrix.cons_val]
    norm_num

/-! ### (ii) -/

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 平面 α 上の，中心 c，半径 r の円：α 上の点で c からの距離が r であるもの全体。 -/
def circle (α : AffineSubspace ℝ Space) (c : Space) (r : ℝ) : Set Space :=
  {P | P ∈ α ∧ dist P c = r}

/-- (ii) の対象：点 A を中心とする半径 3 の球（球面）を，点 B を含む平面 α で切断してできる円（中心 c は
α 上，半径 r は正）の半径 r の値全体。 -/
def radii (A B : Space) : Set ℝ :=
  {r | ∃ (α : AffineSubspace ℝ Space) (c : Space), Module.finrank ℝ α.direction = 2 ∧ B ∈ α ∧
    c ∈ α ∧ 0 < r ∧ (α : Set Space) ∩ Metric.sphere A 3 = circle α c r}

/-- 球の切り口：A から平面 α に下ろした垂線の足を H とすると，α による球の切り口は，中心 H，
半径 √(3² - AH²) の円（三平方の定理）。 -/
theorem inter_sphere_eq_circle {α : AffineSubspace ℝ Space} {A H : Space} (hα : H ∈ α)
    (hH : ∀ P ∈ α, inner ℝ (P - H) (A - H) = 0) (hAH : dist A H ≤ 3) :
    (α : Set Space) ∩ Metric.sphere A 3 = circle α H √(3 ^ 2 - dist A H ^ 2) :=
  NyushiMath.inter_sphere_eq_inter_sphere_foot α hα (fun v hv ↦ by
    simpa using hH _ (AffineSubspace.vadd_mem_of_mem_direction hv hα)) hAH

/-- 平面上の円の半径は，円から1つに決まる。 -/
theorem radius_eq_of_circle_eq {α : AffineSubspace ℝ Space} (hα : Module.finrank ℝ α.direction = 2)
    {c c' : Space} (hc : c ∈ α) (hc' : c' ∈ α) {r r' : ℝ} (hr : 0 ≤ r)
    (h : circle α c r = circle α c' r') : r = r' := by
  have : Nontrivial α.direction := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  -- α の点を c からの変位で表し，内積空間としての α の円の一致に直す
  refine ((NyushiMath.sphere_eq_sphere_iff (c := (0 : α.direction))
    (c' := ⟨c' -ᵥ c, α.vsub_mem_direction hc' hc⟩) hr).1 ?_).2
  ext v
  have hv : (v : Space) + c ∈ α := α.vadd_mem_of_mem_direction v.property hc
  have h' := Set.ext_iff.1 h ((v : Space) + c)
  simp only [circle, Set.mem_ofPred_eq, hv, true_and] at h'
  rw [Metric.mem_sphere, Metric.mem_sphere, Subtype.dist_eq, Subtype.dist_eq]
  convert h' using 2
  · simp [dist_eq_norm]
  · rw [dist_eq_norm, dist_eq_norm]
    congr 1
    simp only [vsub_eq_sub]
    abel

/-- AB = 1 のとき，B を含む平面 α に A から下ろした垂線の足を H とすると 0 ≦ AH ≦ 1 で，切り口の円の
半径は √(3² - AH²)。 -/
theorem exists_eq_sqrt_of_mem_radii {A B : Space} (hAB : dist A B = 1) {r : ℝ}
    (hr : r ∈ radii A B) : ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ r = √(3 ^ 2 - h ^ 2) := by
  obtain ⟨α, c, hα, hB, hc, hr₀, heq⟩ := hr
  have : Nonempty α := ⟨⟨B, hB⟩⟩
  set H : Space := ((EuclideanGeometry.orthogonalProjection α A : α) : Space)
  have hHα : H ∈ α := EuclideanGeometry.orthogonalProjection_mem A
  have hort : ∀ P ∈ α, inner ℝ (P - H) (A - H) = 0 := fun P hP ↦
    (Submodule.mem_orthogonal _ _).1
      (EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal α A) _
      (α.vsub_mem_direction hP hHα)
  have hAH : dist A H ≤ 1 := by
    have hpy : dist B A ^ 2 = dist B H ^ 2 + dist A H ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right B A H,
        norm_sub_sq_real, hort B hB]
      ring
    rw [dist_comm B A, hAB] at hpy
    nlinarith [sq_nonneg (dist B H), dist_nonneg (x := A) (y := H)]
  refine ⟨dist A H, dist_nonneg, hAH, radius_eq_of_circle_eq hα hc hHα hr₀.le ?_⟩
  rw [← heq, inter_sphere_eq_circle hHα hort (by linarith)]

/-- 点 H を通り n（≠ 0）に垂直な平面 α が B を含み，A - H が n に平行（A = H でもよい）で AH ≦ 1 なら，
√(3² - AH²) は切り口の円の半径。 -/
theorem sqrt_mem_radii {A B H n : Space} (hn : n ≠ 0) (hB : inner ℝ n (B - H) = 0)
    {t : ℝ} (hA : A - H = t • n) (hAH : dist A H ≤ 1) : √(3 ^ 2 - dist A H ^ 2) ∈ radii A B := by
  have hfin : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  refine ⟨AffineSubspace.mk' H (ℝ ∙ n)ᗮ, H, ?_, ?_, AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact Submodule.finrank_orthogonal_span_singleton hn
  · rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hB
  · exact sqrt_pos.2 (by nlinarith [dist_nonneg (x := A) (y := H)])
  · refine inter_sphere_eq_circle (AffineSubspace.self_mem_mk' _ _) (fun P hP ↦ ?_) (by linarith)
    rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_left] at hP
    rw [hA, inner_smul_right]
    exact mul_eq_zero_of_right t hP

/-- (ii) 2 点 A，B 間の距離が 1 のとき，切断してできる円の半径の (5) 最大値は 3，(6)(7) 最小値は
2√2。 -/
theorem part2 (A B : Space) (hAB : dist A B = 1) :
    IsGreatest (radii A B) 3 ∧ IsLeast (radii A B) (2 * √2) := by
  have h₈ : √(3 ^ 2 - 1 ^ 2) = 2 * √2 := by
    rw [show (3 : ℝ) ^ 2 - 1 ^ 2 = 2 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  have hne : A - B ≠ 0 := sub_ne_zero.2 (dist_pos.1 (by rw [hAB]; exact one_pos))
  refine ⟨⟨?_, fun r hr ↦ ?_⟩, ?_, fun r hr ↦ ?_⟩
  · -- AH = 0：直線 AB を含む平面で切る
    have hfin : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
    have hW := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hne
    obtain ⟨n, hn, hn₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (ℝ ∙ (A - B))ᗮ) (by rintro h; rw [h, finrank_bot] at hW; omega)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hn
    have h := sqrt_mem_radii (A := A) (B := B) (H := A) hn₀
      (by rw [← neg_sub A B, inner_neg_right, hn, neg_zero]) (t := 0) (by simp) (by simp)
    rwa [dist_self, show (3 : ℝ) ^ 2 - 0 ^ 2 = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)] at h
  · obtain ⟨h, h₀, h₁, rfl⟩ := exists_eq_sqrt_of_mem_radii hAB hr
    exact (sqrt_le_left (by norm_num)).2 (by nlinarith)
  · -- AH = 1：B を通り直線 AB に垂直な平面で切る
    have h := sqrt_mem_radii (A := A) (B := B) (H := B) hne (by simp) (t := 1) (by simp) hAB.le
    rwa [hAB, h₈] at h
  · obtain ⟨h, h₀, h₁, rfl⟩ := exists_eq_sqrt_of_mem_radii hAB hr
    rw [← h₈]
    exact sqrt_le_sqrt (by nlinarith)

/-! ### (iii) -/

/-- 正の整数 x と自然数 y について，log₂ x ≦ y は x ≦ 2^y と同値。 -/
theorem logb_two_le_iff {x y : ℕ} (hx : 0 < x) : logb 2 x ≤ y ↔ x ≤ 2 ^ y := by
  rw [logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hx), rpow_natCast]
  exact_mod_cast Iff.rfl

/-- (iii) (8)(9)(10)(11) 不等式 log₂ x ≦ y ≦ 9 を満たす正の整数の組 (x, y) は 1022 組存在する。 -/
theorem part3 :
    {(x, y) : ℕ × ℕ | 0 < x ∧ 0 < y ∧ logb 2 x ≤ y ∧ y ≤ 9}.encard = 1022 := by
  -- y = k（1 ≦ k ≦ 9）のとき x = 1，2，…，2^k の 2^k 個
  have hset : {(x, y) : ℕ × ℕ | 0 < x ∧ 0 < y ∧ logb 2 x ≤ y ∧ y ≤ 9} =
      (fun p : (_ : ℕ) × ℕ ↦ (p.2, p.1)) ''
        ((Finset.Icc 1 9).sigma fun k ↦ Finset.Icc 1 (2 ^ k) : Finset ((_ : ℕ) × ℕ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, h, h9⟩
      exact ⟨⟨y, x⟩, ⟨⟨hy, h9⟩, hx, (logb_two_le_iff hx).1 h⟩, rfl, rfl⟩
    · rintro ⟨⟨k, m⟩, ⟨⟨hy, h9⟩, hx, h⟩, rfl, rfl⟩
      exact ⟨hx, hy, (logb_two_le_iff hx).2 h, h9⟩
  have hinj : Function.Injective fun p : (_ : ℕ) × ℕ ↦ (p.2, p.1) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  -- 2 + 2² + ⋯ + 2⁹ = 2(2⁹ - 1)
  have hsum : ∑ k ∈ Finset.Icc 1 9, 2 ^ k = 1022 := by
    have h := Finset.mul_sum (Finset.range 9) (fun k ↦ 2 ^ k) 2
    rw [Nat.geomSum_eq le_rfl] at h
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [pow_add, pow_one]
    exact h.symm
  rw [hset, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_sigma]
  simp only [Nat.card_Icc, Nat.add_sub_cancel, hsum]
  rfl

/-! ### (iv) -/

/-- 関数 f(θ) = |∫₀¹ (x + sin θ) dx|。 -/
noncomputable def f (θ : ℝ) : ℝ := |∫ x in (0 : ℝ)..1, (x + sin θ)|

/-- 定積分を計算すると f(θ) = |1/2 + sin θ|。 -/
theorem f_eq (θ : ℝ) : f θ = |1 / 2 + sin θ| := by
  rw [f, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
  norm_num

/-- -π/2 ≦ θ ≦ π/2 で f(θ) = 0 となるのは θ = -π/6 のときだけ。 -/
theorem f_eq_zero_iff {θ : ℝ} (hθ : θ ∈ Set.Icc (-π / 2) (π / 2)) : f θ = 0 ↔ θ = -π / 6 := by
  have hs : sin (-π / 6) = -(1 / 2) := by rw [neg_div, sin_neg, sin_pi_div_six]
  rw [f_eq, abs_eq_zero]
  constructor
  · intro h
    exact injOn_sin ⟨by linarith [hθ.1], hθ.2⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      (by linarith)
  · rintro rfl
    linarith

/-- -π/2 ≦ θ ≦ π/2 で f(θ) = 3/2 となるのは θ = π/2 のときだけ。 -/
theorem f_eq_three_halves_iff {θ : ℝ} (hθ : θ ∈ Set.Icc (-π / 2) (π / 2)) :
    f θ = 3 / 2 ↔ θ = π / 2 := by
  rw [f_eq]
  constructor
  · intro h
    have hs : sin θ = 1 := by
      rcases abs_eq (by norm_num) |>.1 h with h | h <;> linarith [neg_one_le_sin θ]
    exact injOn_sin ⟨by linarith [hθ.1], hθ.2⟩ ⟨by linarith [pi_pos], le_rfl⟩
      (by rw [hs, sin_pi_div_two])
  · rintro rfl
    rw [sin_pi_div_two]
    norm_num

/-- (iv) -π/2 ≦ θ ≦ π/2 の範囲で，f(θ) は (12)(13)(14) θ = -π/6 のとき（そのときに限り）(15) 最小値 0 を，
(16)(17) θ = π/2 のとき（そのときに限り）(18)(19) 最大値 3/2 をとる。 -/
theorem part4 :
    IsLeast (f '' Set.Icc (-π / 2) (π / 2)) 0 ∧
      {θ ∈ Set.Icc (-π / 2) (π / 2) | f θ = 0} = {-π / 6} ∧
    IsGreatest (f '' Set.Icc (-π / 2) (π / 2)) (3 / 2) ∧
      {θ ∈ Set.Icc (-π / 2) (π / 2) | f θ = 3 / 2} = {π / 2} := by
  have h₁ : -π / 6 ∈ Set.Icc (-π / 2) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h₂ : π / 2 ∈ Set.Icc (-π / 2) (π / 2) := ⟨by linarith [pi_pos], le_rfl⟩
  refine ⟨⟨⟨_, h₁, (f_eq_zero_iff h₁).2 rfl⟩, ?_⟩, ?_,
    ⟨⟨_, h₂, (f_eq_three_halves_iff h₂).2 rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨θ, -, rfl⟩
    exact abs_nonneg _
  · ext θ
    exact ⟨fun h ↦ (f_eq_zero_iff h.1).1 h.2, fun h ↦ h ▸ ⟨h₁, (f_eq_zero_iff h₁).2 rfl⟩⟩
  · -- -1 ≦ sin θ ≦ 1 より -1/2 ≦ 1/2 + sin θ ≦ 3/2
    rintro _ ⟨θ, -, rfl⟩
    rw [f_eq, abs_le]
    constructor <;> linarith [neg_one_le_sin θ, sin_le_one θ]
  · ext θ
    exact ⟨fun h ↦ (f_eq_three_halves_iff h.1).1 h.2,
      fun h ↦ by rw [Set.mem_singleton_iff.1 h]; exact ⟨h₂, (f_eq_three_halves_iff h₂).2 rfl⟩⟩

/-! ### (v) -/

/-- 4 点 (0, 0)，(1, 0)，(1, 1)，(0, 1) を頂点とする正方形（内部と周）。 -/
def square : Set (ℝ × ℝ) := convexHull ℝ {(0, 0), (1, 0), (1, 1), (0, 1)}

/-- 放物線 y = ax²。 -/
def parabola (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = a * p.1 ^ 2}

/-- 正方形を放物線 y = ax² によって分けてできる図形の全体：正方形から放物線を除いた集合の連結成分の閉包
（図形は境界を含む）。 -/
def parts (a : ℝ) : Set (Set (ℝ × ℝ)) :=
  {U | ∃ p ∈ square \ parabola a, U = closure (connectedComponentIn (square \ parabola a) p)}

/-- (v) の条件：正方形は放物線 y = ax² によって 2 つの図形 U，V に分けられ，U と V の面積が等しい。 -/
def EqualAreas (a : ℝ) : Prop := ∃ U V, U ≠ V ∧ parts a = {U, V} ∧ volume U = volume V

/-- 正方形は 0 ≦ x ≦ 1，0 ≦ y ≦ 1 の部分。 -/
theorem mem_square {p : ℝ × ℝ} : p ∈ square ↔ p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 := by
  have h := NyushiMath.convexHull_parallelogram (P := ((1, 0) : ℝ × ℝ)) (Q := (0, 1))
    (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) (by simp) (by simp) (by simp) (by simp)
    (fun p ↦ by simp)
  rw [square, show ((0, 0) : ℝ × ℝ) = 0 from rfl,
    show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by simp, h]
  rfl

/-- 正方形のうち放物線 y = ax² より上の部分（放物線を含まない）。 -/
def upper (a : ℝ) : Set (ℝ × ℝ) := {p | p ∈ square ∧ a * p.1 ^ 2 < p.2}

/-- 正方形のうち放物線 y = ax² より下の部分（放物線を含まない）。 -/
def lower (a : ℝ) : Set (ℝ × ℝ) := {p | p ∈ square ∧ p.2 < a * p.1 ^ 2}

/-- 放物線の上側と正方形の共通部分は凸。 -/
theorem convex_upper {a : ℝ} (ha : 0 < a) : Convex ℝ (upper a) := by
  have h : ConvexOn ℝ Set.univ fun x : ℝ ↦ a * x ^ 2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).smul ha.le
  have hsq : Convex ℝ square := convex_convexHull ℝ _
  convert hsq.inter h.convex_strict_epigraph using 1
  ext p
  simp [upper]

/-- 正方形の放物線 y = ax² 上か下側の点 p と頂点 (1, 0) を結ぶ線分上の点は，p を除いて放物線より下に
ある。 -/
theorem lineMap_mem_lower {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ square)
    (hle : p.2 ≤ a * p.1 ^ 2) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - t) • p + t • ((1, 0) : ℝ × ℝ) ∈ lower a := by
  obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := mem_square.1 hp
  obtain ⟨ht₀, ht₁⟩ := ht
  have h₁ : 0 ≤ (1 - t) * p.1 := mul_nonneg (by linarith) hx₀
  have h₂ : p.1 ≤ (1 - t) * p.1 + t := by nlinarith
  refine ⟨mem_square.2 ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero, add_zero]
  · exact ⟨⟨by linarith, by nlinarith⟩, mul_nonneg (by linarith) hy₀, by nlinarith⟩
  · -- (1 - t)y ≦ (1 - t)ax² ≦ ax²，x ≦ (1 - t)x + t で，どちらかの不等号は真に成り立つ
    have h₃ : (1 - t) * p.2 ≤ (1 - t) * (a * p.1 ^ 2) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    refine h₃.trans_lt ?_
    rw [mul_left_comm]
    refine mul_lt_mul_of_pos_left ?_ ha
    rcases hx₀.eq_or_lt with h | h
    · rw [← h]
      simpa using pow_pos ht₀ 2
    · nlinarith [pow_pos h 2, pow_le_pow_left₀ hx₀ h₂ 2]

/-- 頂点 (1, 0) は放物線より下にある。 -/
theorem mem_lower {a : ℝ} (ha : 0 < a) : ((1, 0) : ℝ × ℝ) ∈ lower a :=
  ⟨mem_square.2 (by simp), by simpa using ha⟩

/-- 頂点 (0, 1) は放物線より上にある。 -/
theorem mem_upper (a : ℝ) : ((0, 1) : ℝ × ℝ) ∈ upper a := ⟨mem_square.2 (by simp), by simp⟩

/-- 正方形の放物線より下の部分は連結（各点が頂点 (1, 0) と線分で結ばれる）。 -/
theorem isPreconnected_lower {a : ℝ} (ha : 0 < a) : IsPreconnected (lower a) := by
  have h : StarConvex ℝ ((1, 0) : ℝ × ℝ) (lower a) := by
    intro p hp s t hs ht hst
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst
      simpa [hst] using hp
    · have := lineMap_mem_lower ha hp.1 hp.2.le (t := s) ⟨hs', by linarith⟩
      rwa [show 1 - s = t by linarith, add_comm] at this
  exact (h.isPathConnected (mem_lower ha)).isConnected.isPreconnected

/-- 正方形から放物線を除くと，放物線の上側の部分と下側の部分に分かれる。 -/
theorem square_diff_parabola (a : ℝ) : square \ parabola a = upper a ∪ lower a := by
  ext p
  simp only [Set.mem_sdiff, parabola, upper, lower, Set.mem_union, Set.mem_ofPred_eq, ← and_or_left,
    ← ne_eq, ne_iff_lt_or_gt, or_comm]

/-- 正方形から放物線を除いた集合で，上側の点を含む連結成分は上側の部分全体。 -/
theorem connectedComponentIn_upper {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ upper a) :
    connectedComponentIn (square \ parabola a) p = upper a := by
  have hsub : upper a ⊆ square \ parabola a := by
    rw [square_diff_parabola]
    exact Set.subset_union_left
  refine Set.Subset.antisymm (fun q hq ↦ ⟨(connectedComponentIn_subset _ _ hq).1, ?_⟩)
    ((convex_upper ha).isPreconnected.subset_connectedComponentIn hp hsub)
  have hne : ∀ y ∈ connectedComponentIn (square \ parabola a) p, y.2 ≠ a * y.1 ^ 2 := fun y hy ↦
    (connectedComponentIn_subset _ _ hy).2
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (u := {q : ℝ × ℝ | a * q.1 ^ 2 < q.2}) (v := {q : ℝ × ℝ | q.2 < a * q.1 ^ 2})
    (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
    (Set.disjoint_left.2 fun y (h₁ : a * y.1 ^ 2 < y.2) (h₂ : y.2 < a * y.1 ^ 2) ↦ lt_asymm h₁ h₂)
    (fun y hy ↦ (hne y hy).lt_or_gt.symm)
    ⟨p, mem_connectedComponentIn (hsub hp), hp.2⟩ hq

/-- 正方形から放物線を除いた集合で，下側の点を含む連結成分は下側の部分全体。 -/
theorem connectedComponentIn_lower {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ lower a) :
    connectedComponentIn (square \ parabola a) p = lower a := by
  have hsub : lower a ⊆ square \ parabola a := by
    rw [square_diff_parabola]
    exact Set.subset_union_right
  refine Set.Subset.antisymm (fun q hq ↦ ⟨(connectedComponentIn_subset _ _ hq).1, ?_⟩)
    ((isPreconnected_lower ha).subset_connectedComponentIn hp hsub)
  have hne : ∀ y ∈ connectedComponentIn (square \ parabola a) p, y.2 ≠ a * y.1 ^ 2 := fun y hy ↦
    (connectedComponentIn_subset _ _ hy).2
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (u := {q : ℝ × ℝ | q.2 < a * q.1 ^ 2}) (v := {q : ℝ × ℝ | a * q.1 ^ 2 < q.2})
    (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
    (Set.disjoint_left.2 fun y (h₁ : y.2 < a * y.1 ^ 2) (h₂ : a * y.1 ^ 2 < y.2) ↦ lt_asymm h₁ h₂)
    (fun y hy ↦ (hne y hy).lt_or_gt)
    ⟨p, mem_connectedComponentIn (hsub hp), hp.2⟩ hq

/-- 上側の図形（境界を含む）は，正方形の y ≧ ax² の部分。 -/
theorem closure_upper {a : ℝ} (ha : 0 < a) :
    closure (upper a) = {p | p ∈ square ∧ a * p.1 ^ 2 ≤ p.2} := by
  have hsq : IsClosed square := (Set.toFinite _).isClosed_convexHull ℝ
  have hcl : IsClosed {p : ℝ × ℝ | a * p.1 ^ 2 ≤ p.2} := isClosed_le (by fun_prop) (by fun_prop)
  refine Set.Subset.antisymm (closure_minimal (fun p hp ↦ ⟨hp.1, hp.2.le⟩) (hsq.inter hcl))
    fun p ⟨hp, hle⟩ ↦ ?_
  -- p から頂点 (0, 1) へ向かう線分上の点で p に近づく
  refine mem_closure_of_tendsto (f := fun t : ℝ ↦ (1 - t) • p + t • ((0, 1) : ℝ × ℝ))
    (b := nhdsWithin 0 (Set.Ioi 0)) ?_ ?_
  · have : Continuous fun t : ℝ ↦ (1 - t) • p + t • ((0, 1) : ℝ × ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht₀, ht₁⟩
    obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := mem_square.1 hp
    refine ⟨(convex_convexHull ℝ _ : Convex ℝ square) hp (mem_upper a).1 (by linarith) ht₀.le
      (by ring), ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
      mul_zero, add_zero]
    have h₁ : (1 - t) * (a * p.1 ^ 2) ≤ (1 - t) * p.2 :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have h₂ : a * ((1 - t) * p.1) ^ 2 ≤ (1 - t) * (a * p.1 ^ 2) := by
      have : 0 ≤ t * (1 - t) * (a * p.1 ^ 2) := by
        have : 0 < 1 - t := by linarith
        positivity
      nlinarith
    linarith

/-- 下側の図形（境界を含む）は，正方形の y ≦ ax² の部分。 -/
theorem closure_lower {a : ℝ} (ha : 0 < a) :
    closure (lower a) = {p | p ∈ square ∧ p.2 ≤ a * p.1 ^ 2} := by
  have hsq : IsClosed square := (Set.toFinite _).isClosed_convexHull ℝ
  have hcl : IsClosed {p : ℝ × ℝ | p.2 ≤ a * p.1 ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
  refine Set.Subset.antisymm (closure_minimal (fun p hp ↦ ⟨hp.1, hp.2.le⟩) (hsq.inter hcl))
    fun p ⟨hp, hle⟩ ↦ ?_
  -- p から頂点 (1, 0) へ向かう線分上の点で p に近づく
  refine mem_closure_of_tendsto (f := fun t : ℝ ↦ (1 - t) • p + t • ((1, 0) : ℝ × ℝ))
    (b := nhdsWithin 0 (Set.Ioi 0)) ?_ ?_
  · have : Continuous fun t : ℝ ↦ (1 - t) • p + t • ((1, 0) : ℝ × ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact lineMap_mem_lower ha hp hle (Set.Ioo_subset_Ioc_self ht)

/-- 2 つの図形は，正方形の放物線より上側の部分と下側の部分。 -/
theorem parts_eq {a : ℝ} (ha : 0 < a) : parts a = {closure (upper a), closure (lower a)} := by
  ext U
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases (square_diff_parabola a).subset hp with hp | hp
    · exact Or.inl (by rw [connectedComponentIn_upper ha hp])
    · exact Or.inr (by rw [connectedComponentIn_lower ha hp]; rfl)
  · rintro (rfl | rfl)
    · exact ⟨_, (square_diff_parabola a).superset (Or.inl (mem_upper a)),
        by rw [connectedComponentIn_upper ha (mem_upper a)]⟩
    · exact ⟨_, (square_diff_parabola a).superset (Or.inr (mem_lower ha)),
        by rw [connectedComponentIn_lower ha (mem_lower ha)]⟩

/-- 上側の図形と下側の図形は異なる（頂点 (0, 1) は上側だけに属する）。 -/
theorem closure_upper_ne_closure_lower {a : ℝ} (ha : 0 < a) :
    closure (upper a) ≠ closure (lower a) := by
  intro h
  have h₁ := subset_closure (mem_upper a)
  rw [h, closure_lower ha] at h₁
  have h₂ := h₁.2
  norm_num at h₂

/-- a > 0 のとき，正方形は放物線 y = ax² によってちょうど 2 つの図形に分けられる。 -/
theorem encard_parts {a : ℝ} (ha : 0 < a) : (parts a).encard = 2 := by
  rw [parts_eq ha, Set.encard_pair (closure_upper_ne_closure_lower ha)]

/-- 正方形の面積は 1。 -/
theorem volume_square : volume square = 1 := by
  rw [show square = Set.Icc 0 1 ×ˢ Set.Icc 0 1 from Set.ext fun _ ↦ mem_square,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- 2 つの図形の面積の和は正方形の面積 1。 -/
theorem volume_add {a : ℝ} (ha : 0 < a) :
    volume (closure (upper a)) + volume (closure (lower a)) = 1 := by
  -- 凸図形の境界の面積は 0 なので，上側から境界を除いても面積は変わらない
  have hU : volume (closure (upper a)) = volume (upper a) :=
    measure_congr (closure_ae_eq_of_null_frontier ((convex_upper ha).addHaar_frontier volume))
  have hd : square \ closure (lower a) = upper a := by
    ext p
    simp only [closure_lower ha, upper, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le]
    exact ⟨fun h ↦ ⟨h.1, h.2 h.1⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩
  have hs : closure (lower a) ⊆ square := by
    rw [closure_lower ha]
    exact fun p hp ↦ hp.1
  rw [hU, ← hd, add_comm, measure_add_sdiff isClosed_closure.nullMeasurableSet,
    Set.union_eq_self_of_subset_left hs, volume_square]

/-- 条件は，上側の図形の面積が 1/2 であることと同値。 -/
theorem equalAreas_iff {a : ℝ} (ha : 0 < a) :
    EqualAreas a ↔ (volume (closure (upper a))).toReal = 1 / 2 := by
  have hadd := volume_add ha
  have hU : volume (closure (upper a)) ≠ ⊤ := by
    intro h
    simp [h] at hadd
  have hL : volume (closure (lower a)) ≠ ⊤ := by
    intro h
    simp [h] at hadd
  have hadd' : (volume (closure (upper a))).toReal + (volume (closure (lower a))).toReal = 1 := by
    rw [← ENNReal.toReal_add hU hL, hadd, ENNReal.toReal_one]
  have h : EqualAreas a ↔ volume (closure (upper a)) = volume (closure (lower a)) := by
    constructor
    · rintro ⟨U, V, -, h, hv⟩
      rw [parts_eq ha, Set.pair_eq_pair_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hv, hv.symm]
    · exact fun h ↦ ⟨_, _, closure_upper_ne_closure_lower ha, parts_eq ha, h⟩
  rw [h, ← ENNReal.toReal_eq_toReal_iff' hU hL]
  constructor <;> intro h <;> linarith

/-- 0 ≦ b ≦ 1，ab² ≦ 1 で，y ≧ ax² となる正方形の点が x ≦ b の範囲にあるとき，上側の図形の面積は
∫₀ᵇ (1 - ax²) dx = b - ab³/3。 -/
theorem area_upper {a b : ℝ} (ha : 0 < a) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (hab : a * b ^ 2 ≤ 1)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, a * x ^ 2 ≤ 1 → x ≤ b) :
    (volume (closure (upper a))).toReal = b - a * b ^ 3 / 3 := by
  have hle : ∀ x ∈ Set.Icc 0 b, a * x ^ 2 ≤ 1 := fun x hx ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) ha.le).trans hab
  have hset : closure (upper a) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 b ∧ p.2 ∈ Set.Icc (a * p.1 ^ 2) 1} := by
    rw [closure_upper ha]
    ext p
    simp only [Set.mem_ofPred_eq, mem_square]
    constructor
    · rintro ⟨⟨hx, hy⟩, hp⟩
      exact ⟨⟨hx.1, h _ hx (hp.trans hy.2)⟩, hp, hy.2⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨⟨hx.1, hx.2.trans hb₁⟩, (by positivity : 0 ≤ a * p.1 ^ 2).trans hy.1, hy.2⟩, hy.1⟩
  rw [hset, NyushiMath.area_between (f := fun x ↦ a * x ^ 2) (g := fun _ ↦ 1) hb₀
    (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop)) hle,
    intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  norm_num
  ring

/-- 0 < a ≦ 1 のとき，上側の図形の面積は 1 - a/3。 -/
theorem area_upper_of_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (volume (closure (upper a))).toReal = 1 - a / 3 := by
  rw [area_upper ha zero_le_one le_rfl (by linarith) fun x hx _ ↦ hx.2]
  ring

/-- a > 1 のとき，放物線は辺 y = 1 と x = 1/√a で交わり，上側の図形の面積は 2/(3√a)。 -/
theorem area_upper_of_gt {a : ℝ} (ha₁ : 1 < a) :
    (volume (closure (upper a))).toReal = 2 / (3 * √a) := by
  have ha : 0 < a := by linarith
  have hs : 0 < √a := sqrt_pos.2 ha
  have hs₁ : 1 < √a := by rwa [lt_sqrt zero_le_one, one_pow]
  have hsq : √a ^ 2 = a := sq_sqrt ha.le
  have hab : a * (1 / √a) ^ 2 = 1 := by
    rw [div_pow, hsq, one_pow, mul_one_div_cancel ha.ne']
  rw [area_upper ha (by positivity) ((div_le_one hs).2 hs₁.le) hab.le fun x hx h ↦ ?_]
  · rw [show a * (1 / √a) ^ 3 = a * (1 / √a) ^ 2 * (1 / √a) by ring, hab]
    field_simp
    norm_num
  · rw [← hab] at h
    exact (sq_le_sq₀ hx.1 (by positivity)).1 (le_of_mul_le_mul_left h ha)

/-- (v) (20)(21)(22) 正の定数 a について，2 つの図形の面積が等しくなるのは a = 16/9 のとき。 -/
theorem part5 {a : ℝ} (ha : 0 < a) : EqualAreas a ↔ a = 16 / 9 := by
  rw [equalAreas_iff ha]
  rcases le_or_gt a 1 with ha₁ | ha₁
  · -- 0 < a ≦ 1 のとき，上側の面積は 2/3 以上で，等分されない
    rw [area_upper_of_le ha ha₁]
    constructor <;> intro h <;> linarith
  · have hs : 0 < √a := sqrt_pos.2 ha
    rw [area_upper_of_gt ha₁, div_eq_div_iff (by positivity) two_ne_zero]
    constructor
    · intro h
      rw [← sq_sqrt ha.le, show √a = 4 / 3 by linarith]
      norm_num
    · rintro rfl
      rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, sqrt_sq (by norm_num)]
      norm_num

end NyushiMath.Keio.Y2025.Commerce.Problem01
