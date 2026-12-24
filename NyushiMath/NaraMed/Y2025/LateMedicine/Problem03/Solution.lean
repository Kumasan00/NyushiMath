module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Vector

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem03/README.md)

実数の組 (a, b, c) を `ℝ × ℝ × ℝ` の元で表す。
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem03

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- a，b，c の条件：a > 0，b > 0，c > 0，a + b + c = k。 -/
def Admissible (k a b c : ℝ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = k

/-- 3点 A(a, 0, 0)，B(0, b, 0)，C(0, 0, c) を通る平面 H(a, b, c)。 -/
noncomputable def H (a b c : ℝ) : AffineSubspace ℝ Space :=
  affineSpan ℝ {!₂[a, 0, 0], !₂[0, b, 0], !₂[0, 0, c]}

/-- 平面 H(a, b, c) と原点 O(0, 0, 0) との距離 d(a, b, c)。 -/
noncomputable def d (a b c : ℝ) : ℝ := Metric.infDist !₂[0, 0, 0] (H a b c : Set Space)

/-- (2) の対象：条件を満たす (a, b, c) に対する d(a, b, c) の値全体。 -/
def distances (k : ℝ) : Set ℝ := {y | ∃ a b c, Admissible k a b c ∧ d a b c = y}

/-- (2) の対象：条件を満たす (a, b, c) のうち，d(a, b, c) を最大にするもの全体。 -/
def maximizers (k : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {(a, b, c) | Admissible k a b c ∧ IsGreatest (distances k) (d a b c)}

/-- 平面 H(a, b, c) の方程式は x/a + y/b + z/c = 1，すなわち bcx + cay + abz - abc = 0。 -/
theorem coe_H_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (H a b c : Set Space) =
      {X | b * c * X 0 + c * a * X 1 + a * b * X 2 + -(a * b * c) = 0} := by
  ext X
  rw [SetLike.mem_coe, H, NyushiMath.mem_affineSpan_iff_exists_add_eq_one (O := 0)]
  simp only [vsub_eq_sub, sub_zero, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
    NyushiMath.eq_vec_iff_fin_three, Set.mem_ofPred_eq, mul_zero, add_zero, zero_add]
  constructor
  · rintro ⟨s, t, u, h, h₀, h₁, h₂⟩
    rw [h₀, h₁, h₂]
    linear_combination a * b * c * h
  · intro h
    refine ⟨X 0 / a, X 1 / b, X 2 / c, ?_, ?_, ?_, ?_⟩
    · field_simp
      linear_combination h
    all_goals field_simp

/-- (1) d(a, b, c) = abc/√(a²b² + b²c² + c²a²)。 -/
theorem part1 {k a b c : ℝ} (h : Admissible k a b c) :
    d a b c = a * b * c / √(a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) := by
  obtain ⟨ha, hb, hc, -⟩ := h
  rw [d, coe_H_eq ha hb hc, NyushiMath.infDist_plane _ (.inl (by positivity))]
  congr 1
  · simp [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
  · congr 1
    ring

/-- 条件を満たす (a, b, c) で d(a, b, c) > 0，1/d(a, b, c)² = 1/a² + 1/b² + 1/c²。 -/
theorem d_pos_and_one_div_sq {k a b c : ℝ} (h : Admissible k a b c) :
    0 < d a b c ∧ 1 / d a b c ^ 2 = 1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2 := by
  rw [part1 h]
  obtain ⟨ha, hb, hc, -⟩ := h
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- 求める最大値の候補 m = k/(3√3) について，m > 0，1/m² = 27/k²。 -/
theorem one_div_max_sq {k : ℝ} (hk : 0 < k) :
    0 < k / (3 * √3) ∧ 1 / (k / (3 * √3)) ^ 2 = 27 / k ^ 2 := by
  refine ⟨by positivity, ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp
  norm_num

/-- x, y > 0 で 1/x = 1/y ならば x = y。 -/
theorem eq_of_one_div_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 1 / x = 1 / y) : x = y := by
  rw [div_eq_div_iff hx.ne' hy.ne', one_mul, one_mul] at h
  exact h.symm

/-- 条件を満たす (a, b, c) で，つねに 1/a² + 1/b² + 1/c² ≧ 27/k² であり，等号が a = b = c の
ときに限るならば，d(a, b, c) は a = b = c = k/3 のときに限り最大となり，最大値は k/(3√3)。 -/
theorem maximizers_eq_and_isGreatest {k : ℝ} (hk : 0 < k)
    (hle : ∀ a b c, Admissible k a b c → 27 / k ^ 2 ≤ 1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2)
    (heq : ∀ a b c, Admissible k a b c → 1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2 = 27 / k ^ 2 →
      a = b ∧ b = c) :
    maximizers k = {(k / 3, k / 3, k / 3)} ∧ IsGreatest (distances k) (k / (3 * √3)) := by
  obtain ⟨hm, hm'⟩ := one_div_max_sq hk
  -- a = b = c = k/3 のとき d = k/(3√3)。
  have hadm : Admissible k (k / 3) (k / 3) (k / 3) :=
    ⟨by positivity, by positivity, by positivity, by ring⟩
  have hd : d (k / 3) (k / 3) (k / 3) = k / (3 * √3) := by
    obtain ⟨h₀, h₁⟩ := d_pos_and_one_div_sq hadm
    refine (pow_left_inj₀ h₀.le hm.le two_ne_zero).1
      (eq_of_one_div_eq (by positivity) (by positivity) ?_)
    rw [h₁, hm']
    field_simp
    norm_num
  have hgr : IsGreatest (distances k) (k / (3 * √3)) := by
    refine ⟨⟨_, _, _, hadm, hd⟩, ?_⟩
    rintro _ ⟨a, b, c, h, rfl⟩
    obtain ⟨h₀, h₁⟩ := d_pos_and_one_div_sq h
    refine (pow_le_pow_iff_left₀ h₀.le hm.le two_ne_zero).1
      ((one_div_le_one_div (by positivity) (by positivity)).1 ?_)
    rw [h₁, hm']
    exact hle a b c h
  refine ⟨?_, hgr⟩
  ext ⟨a, b, c⟩
  simp only [maximizers, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hmax⟩
    obtain ⟨hab, hbc⟩ := heq a b c h (by
      rw [← (d_pos_and_one_div_sq h).2, hmax.unique hgr, hm'])
    have hsum := h.2.2.2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hadm, hd ▸ hgr⟩

/-- コーシー・シュワルツの不等式 (♠)：(p² + q² + r²)(u² + v² + w²) ≧ (pu + qv + rw)²。 -/
theorem cauchy_schwarz (p q r u v w : ℝ) :
    (p * u + q * v + r * w) ^ 2 ≤ (p ^ 2 + q ^ 2 + r ^ 2) * (u ^ 2 + v ^ 2 + w ^ 2) := by
  linarith [sq_nonneg (p * v - q * u), sq_nonneg (q * w - r * v), sq_nonneg (r * u - p * w)]

/-- (♠) を (√a, √b, √c)，(1/√a, 1/√b, 1/√c) に使うと，(a + b + c)(1/a + 1/b + 1/c) ≧ 9
だから，1/a + 1/b + 1/c ≧ 9/k。 -/
theorem nine_div_le {k a b c : ℝ} (h : Admissible k a b c) : 9 / k ≤ 1 / a + 1 / b + 1 / c := by
  obtain ⟨ha, hb, hc, rfl⟩ := h
  have h := cauchy_schwarz √a √b √c (1 / √a) (1 / √b) (1 / √c)
  have ha' := (Real.sqrt_pos.2 ha).ne'
  have hb' := (Real.sqrt_pos.2 hb).ne'
  have hc' := (Real.sqrt_pos.2 hc).ne'
  simp only [div_pow, one_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le,
    mul_one_div_cancel ha', mul_one_div_cancel hb', mul_one_div_cancel hc'] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- (♠) を (1, 1, 1)，(1/a, 1/b, 1/c) に使い，1/a + 1/b + 1/c ≧ 9/k と合わせると，
81/k² ≦ (1/a + 1/b + 1/c)² ≦ 3(1/a² + 1/b² + 1/c²)。 -/
theorem le_sq_and_sq_le {k a b c : ℝ} (hk : 0 < k) (h : Admissible k a b c) :
    81 / k ^ 2 ≤ (1 / a + 1 / b + 1 / c) ^ 2 ∧
      (1 / a + 1 / b + 1 / c) ^ 2 ≤ 3 * (1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2) := by
  constructor
  · calc 81 / k ^ 2 = (9 / k) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (nine_div_le h) 2
  · have h := cauchy_schwarz 1 1 1 (1 / a) (1 / b) (1 / c)
    simp only [div_pow, one_pow, one_mul] at h
    linarith

/-- a, b, c > 0 で (1/a + 1/b + 1/c)² ≧ 3(1/a² + 1/b² + 1/c²) となるのは a = b = c のときに限る
（(♠) の等号成立）。 -/
theorem eq_of_three_mul_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 3 * (1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2) ≤ (1 / a + 1 / b + 1 / c) ^ 2) :
    a = b ∧ b = c := by
  have h' : (1 / a - 1 / b) ^ 2 + (1 / b - 1 / c) ^ 2 + (1 / c - 1 / a) ^ 2 ≤ 0 := by
    linear_combination h
  have hab : (1 / a - 1 / b) ^ 2 = 0 := by
    linarith [sq_nonneg (1 / a - 1 / b), sq_nonneg (1 / b - 1 / c), sq_nonneg (1 / c - 1 / a)]
  have hbc : (1 / b - 1 / c) ^ 2 = 0 := by
    linarith [sq_nonneg (1 / a - 1 / b), sq_nonneg (1 / b - 1 / c), sq_nonneg (1 / c - 1 / a)]
  rw [sq_eq_zero_iff, sub_eq_zero] at hab hbc
  exact ⟨eq_of_one_div_eq ha hb hab, eq_of_one_div_eq hb hc hbc⟩

/-- (2) d(a, b, c) が最大となるのは a = b = c = k/3 のときで，最大値は k/(3√3)。 -/
theorem part2 {k : ℝ} (hk : 0 < k) :
    maximizers k = {(k / 3, k / 3, k / 3)} ∧ IsGreatest (distances k) (k / (3 * √3)) := by
  refine maximizers_eq_and_isGreatest hk (fun a b c h ↦ ?_) fun a b c h heq ↦ ?_
  · obtain ⟨h₁, h₂⟩ := le_sq_and_sq_le hk h
    linear_combination (h₁ + h₂) / 3
  · refine eq_of_three_mul_le h.1 h.2.1 h.2.2.1 ?_
    rw [heq]
    linear_combination (le_sq_and_sq_le hk h).1

namespace Alt.PerpendicularFoot

/-- 別解（垂線の足）：t = abc/(a²b² + b²c² + c²a²) とおくと，原点 O から平面 H(a, b, c) に
下ろした垂線の足は h(tbc, tca, tab)（H 上にあり，Oh→ は AB→，AC→ に垂直）。 -/
theorem foot_mem_and_mem_orthogonal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {t : ℝ}
    (ht : t = a * b * c / (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)) :
    !₂[t * (b * c), t * (c * a), t * (a * b)] ∈ H a b c ∧
      !₂[0, 0, 0] - !₂[t * (b * c), t * (c * a), t * (a * b)] ∈ (H a b c).directionᗮ := by
  constructor
  · -- 係数の和が 1 の1次結合 (tbc/a) OA→ + (tca/b) OB→ + (tab/c) OC→ で表される。
    refine NyushiMath.mem_affineSpan_of_vsub_eq (O := 0) (a := t * (b * c) / a)
      (b := t * (c * a) / b) (c := t * (a * b) / c) ?_ ?_
    · rw [ht]
      field_simp
      ring
    · simp only [vsub_eq_sub, sub_zero, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three, mul_zero, add_zero, zero_add]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · rw [H, NyushiMath.mem_orthogonal_direction_affineSpan_iff]
    simp only [vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    constructor <;> ring

/-- (1) 別解（垂線の足）：d(a, b, c) = abc/√(a²b² + b²c² + c²a²)。 -/
theorem part1 {k a b c : ℝ} (h : Admissible k a b c) :
    d a b c = a * b * c / √(a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) := by
  obtain ⟨ha, hb, hc, -⟩ := h
  obtain ⟨hmem, horth⟩ := foot_mem_and_mem_orthogonal ha hb hc rfl
  rw [d, NyushiMath.infDist_affineSubspace_eq_dist hmem horth, NyushiMath.vec_dist_fin_three]
  -- Oh² = t²(a²b² + b²c² + c²a²) = (abc)²/(a²b² + b²c² + c²a²)
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

end Alt.PerpendicularFoot

namespace Alt.TetrahedronVolume

open MeasureTheory

/-- 別解（四面体の体積）：四面体 ABCO の体積は abc/6。 -/
theorem volume_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (volume (convexHull ℝ
      {!₂[a, 0, 0], !₂[0, b, 0], !₂[0, 0, c], (!₂[0, 0, 0] : Space)})).toReal =
      a * b * c / 6 := by
  rw [NyushiMath.volume_tetrahedron, Matrix.det_fin_three]
  simp [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
  ring

/-- 別解（四面体の体積）：△ABC を底面とみると，底面積が √(a²b² + b²c² + c²a²)/2，高さが d(a, b, c)
だから，四面体 ABCO の体積は √(a²b² + b²c² + c²a²) d(a, b, c)/6。 -/
theorem volume_eq_base_mul_d (a b c : ℝ) :
    (volume (convexHull ℝ
      {!₂[a, 0, 0], !₂[0, b, 0], !₂[0, 0, c], (!₂[0, 0, 0] : Space)})).toReal =
      1 / 3 * (1 / 2 * √(a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)) * d a b c := by
  rw [NyushiMath.volume_tetrahedron_base_height, d, H]
  refine congrArg (fun t ↦ 1 / 3 * (1 / 2 * √t) * _) ?_
  simp only [vsub_eq_sub, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three,
    NyushiMath.norm_sq_eq_fin_three, Matrix.cons_val]
  ring

/-- (1) 別解（四面体の体積）：d(a, b, c) = abc/√(a²b² + b²c² + c²a²)。 -/
theorem part1 {k a b c : ℝ} (h : Admissible k a b c) :
    d a b c = a * b * c / √(a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) := by
  obtain ⟨ha, hb, hc, -⟩ := h
  have hV := (volume_eq_base_mul_d a b c).symm.trans (volume_eq ha hb hc)
  rw [eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne']
  linear_combination 6 * hV

end Alt.TetrahedronVolume

namespace Alt.TangentLine

/-- 別解（接線）：x > 0 で，y = 1/x² のグラフは x = k/3 における接線 y = 27/k² - 54x/k³ の
下側にこない。 -/
theorem tangent_le {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    27 / k ^ 2 - 54 * x / k ^ 3 ≤ 1 / x ^ 2 := by
  have h : 1 / x ^ 2 - (27 / k ^ 2 - 54 * x / k ^ 3) =
      (3 * x - k) ^ 2 * (6 * x + k) / (k ^ 3 * x ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (3 * x - k) ^ 2 * (6 * x + k) / (k ^ 3 * x ^ 2) := by positivity
  linarith

/-- 別解（接線）：x > 0 で，y = 1/x² のグラフと x = k/3 における接線の共有点は x = k/3 だけ。 -/
theorem eq_of_eq_tangent {k x : ℝ} (hk : 0 < k) (hx : 0 < x)
    (h : 1 / x ^ 2 = 27 / k ^ 2 - 54 * x / k ^ 3) : x = k / 3 := by
  have h' : (3 * x - k) ^ 2 * (6 * x + k) = 0 := by
    field_simp at h
    linear_combination h
  have := sq_eq_zero_iff.1 ((mul_eq_zero.1 h').resolve_right (by positivity))
  linarith

/-- (2) 別解（接線）：d(a, b, c) が最大となるのは a = b = c = k/3 のときで，最大値は k/(3√3)。 -/
theorem part2 {k : ℝ} (hk : 0 < k) :
    maximizers k = {(k / 3, k / 3, k / 3)} ∧ IsGreatest (distances k) (k / (3 * √3)) := by
  -- 接線の y 座標の和は a + b + c = k により 27/k²。
  have hsum {a b c : ℝ} (h : Admissible k a b c) : 27 / k ^ 2 - 54 * a / k ^ 3 +
      (27 / k ^ 2 - 54 * b / k ^ 3) + (27 / k ^ 2 - 54 * c / k ^ 3) = 27 / k ^ 2 := by
    rw [show c = k - a - b by linarith [h.2.2.2]]
    field_simp
    ring
  refine maximizers_eq_and_isGreatest hk (fun a b c h ↦ ?_) fun a b c h heq ↦ ?_
  · linarith [hsum h, tangent_le hk h.1, tangent_le hk h.2.1, tangent_le hk h.2.2.1]
  · have h₀ := hsum h
    have h₁ := tangent_le hk h.1
    have h₂ := tangent_le hk h.2.1
    have h₃ := tangent_le hk h.2.2.1
    have ha := eq_of_eq_tangent hk h.1 (by linarith)
    have hb := eq_of_eq_tangent hk h.2.1 (by linarith)
    have hc := eq_of_eq_tangent hk h.2.2.1 (by linarith)
    exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩

end Alt.TangentLine

namespace Alt.MeanInequality

/-- 別解（相加平均と相乗平均の関係）：abc ≦ ((a + b + c)/3)³ = (k/3)³ と
1/(abc)² ≦ ((1/a² + 1/b² + 1/c²)/3)³ から，
((27/k²)/3)³ = 1/((k/3)³)² ≦ 1/(abc)² ≦ ((1/a² + 1/b² + 1/c²)/3)³。 -/
theorem le_one_div_sq_and_le {k a b c : ℝ} (hk : 0 < k) (h : Admissible k a b c) :
    (27 / k ^ 2 / 3) ^ 3 ≤ 1 / (a * b * c) ^ 2 ∧
      1 / (a * b * c) ^ 2 ≤ ((1 / a ^ 2 + 1 / b ^ 2 + 1 / c ^ 2) / 3) ^ 3 := by
  obtain ⟨ha, hb, hc, hsum⟩ := h
  constructor
  · have h₁ := NyushiMath.mul_mul_le_add_add_div_three_pow ha.le hb.le hc.le
    rw [hsum] at h₁
    calc (27 / k ^ 2 / 3) ^ 3 = 1 / ((k / 3) ^ 3) ^ 2 := by
          field_simp
          norm_num
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h₁ 2)
  · calc 1 / (a * b * c) ^ 2 = 1 / a ^ 2 * (1 / b ^ 2) * (1 / c ^ 2) := by
          field_simp
      _ ≤ _ := NyushiMath.mul_mul_le_add_add_div_three_pow (by positivity) (by positivity)
          (by positivity)

/-- 別解（相加平均と相乗平均の関係）：abc = ((a + b + c)/3)³ となるのは a = b = c のときに限る。 -/
theorem eq_of_mul_mul_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b * c = ((a + b + c) / 3) ^ 3) : a = b ∧ b = c := by
  have h' := (NyushiMath.prod_eq_sum_div_card_pow_iff (s := Finset.univ) (x := ![a, b, c])
    Finset.univ_nonempty (fun i _ ↦ by fin_cases i <;> simp [ha.le, hb.le, hc.le])).1
    (by simpa [Fin.prod_univ_three, Fin.sum_univ_three] using h)
  exact ⟨h' 0 (by simp) 1 (by simp), h' 1 (by simp) 2 (by simp)⟩

/-- (2) 別解（相加平均と相乗平均の関係）：d(a, b, c) が最大となるのは a = b = c = k/3 のときで，
最大値は k/(3√3)。 -/
theorem part2 {k : ℝ} (hk : 0 < k) :
    maximizers k = {(k / 3, k / 3, k / 3)} ∧ IsGreatest (distances k) (k / (3 * √3)) := by
  refine maximizers_eq_and_isGreatest hk (fun a b c h ↦ ?_) fun a b c h heq ↦ ?_
  · obtain ⟨h₁, h₂⟩ := le_one_div_sq_and_le hk h
    obtain ⟨ha, hb, hc, -⟩ := h
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).1 (h₁.trans h₂)
    linarith
  · obtain ⟨h₁, h₂⟩ := le_one_div_sq_and_le hk h
    obtain ⟨ha, hb, hc, hsum⟩ := h
    rw [heq] at h₂
    -- 等号が成り立つから (abc)² = ((k/3)³)²，よって abc = (k/3)³。
    have h₃ : 1 / (a * b * c) ^ 2 = 1 / ((k / 3) ^ 3) ^ 2 := by
      rw [le_antisymm h₂ h₁]
      field_simp
      norm_num
    refine eq_of_mul_mul_eq ha hb hc ?_
    rw [hsum]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1
      (eq_of_one_div_eq (by positivity) (by positivity) h₃)

end Alt.MeanInequality

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem03
