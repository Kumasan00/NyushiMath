module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Volume

/-!
# 東京科学大学 2026年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/MedDent/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.MedDent.Problem03

open MeasureTheory Real Set

/-! ### (1)(2) 2円の共通部分の面積 -/

/-- 連立不等式 (∗)：x² + (y - c)² ≤ r² かつ x² + (y + c)² ≤ r² が表す領域。 -/
def region (r c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + (p.2 - c) ^ 2 ≤ r ^ 2 ∧ p.1 ^ 2 + (p.2 + c) ^ 2 ≤ r ^ 2}

/-- 2つの不等式 x² + (y - c)² ≤ r²，x² + (y + c)² ≤ r² がともに成り立つことは，
x² + (|y| + |c|)² ≤ r² と同値（(y ∓ c)² の大きいほうが (|y| + |c|)²）。 -/
theorem two_disks_iff (x y c r : ℝ) :
    (x ^ 2 + (y - c) ^ 2 ≤ r ^ 2 ∧ x ^ 2 + (y + c) ^ 2 ≤ r ^ 2) ↔
      x ^ 2 + (|y| + |c|) ^ 2 ≤ r ^ 2 := by
  have h : (|y| + |c|) ^ 2 = y ^ 2 + c ^ 2 + 2 * |y * c| := by
    rw [abs_mul]
    nlinarith [sq_abs y, sq_abs c]
  rw [h]
  rcases abs_cases (y * c) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁] <;>
    exact ⟨fun h ↦ by nlinarith [h.1, h.2], fun h ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- 0 ≤ c，0 ≤ w，w² = r² - c² のとき，領域 (∗) は -w ≤ x ≤ w，c - √(r² - x²) ≤ y ≤ √(r² - x²) - c
の部分。 -/
theorem region_eq {r c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (hw₂ : w ^ 2 = r ^ 2 - c ^ 2) :
    region r c = {p | p.1 ∈ Icc (-w) w ∧
      p.2 ∈ Icc (c - √(r ^ 2 - p.1 ^ 2)) (√(r ^ 2 - p.1 ^ 2) - c)} := by
  ext ⟨x, y⟩
  simp only [region, mem_ofPred_eq]
  rw [two_disks_iff, abs_of_nonneg hc]
  constructor
  · intro h
    have hy := abs_nonneg y
    have hx : x ^ 2 ≤ w ^ 2 := by nlinarith
    have hρ : |y| + c ≤ √(r ^ 2 - x ^ 2) :=
      (Real.le_sqrt (by positivity) (by nlinarith)).2 (by linarith)
    have := abs_le.1 (show |y| ≤ √(r ^ 2 - x ^ 2) - c by linarith)
    exact ⟨abs_le_of_sq_le_sq' hx hw, by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩
    have hx₂ : x ^ 2 ≤ w ^ 2 := sq_le_sq' hx.1 hx.2
    have hρ := Real.sq_sqrt (show 0 ≤ r ^ 2 - x ^ 2 by nlinarith)
    have hy' : |y| + c ≤ √(r ^ 2 - x ^ 2) := by
      have := abs_le.2 (show -(√(r ^ 2 - x ^ 2) - c) ≤ y ∧ y ≤ √(r ^ 2 - x ^ 2) - c from
        ⟨by linarith [hy.1], hy.2⟩)
      linarith
    have := pow_le_pow_left₀ (by positivity) hy' 2
    linarith

/-- 0 ≤ c < r のとき，cos θ = c/r (0 < θ ≤ π/2) をみたす θ が存在する：θ = arccos(c/r)。 -/
theorem exists_theta_of_nonneg {r c : ℝ} (hr : 0 < r) (hc₀ : 0 ≤ c) (hc₁ : c < r) :
    ∃ θ ∈ Ioc 0 (π / 2), cos θ = c / r := by
  have h₀ : 0 ≤ c / r := by positivity
  have h₁ : c / r < 1 := by rw [div_lt_one hr]; exact hc₁
  exact ⟨arccos (c / r), ⟨arccos_pos.2 h₁, arccos_le_pi_div_two.2 h₀⟩,
    cos_arccos (by linarith) h₁.le⟩

/-- (1) 0 ≤ c < r のとき，cos θ = c/r (0 < θ ≤ π/2) とすると S = 2r²(θ - sin θ cos θ)。 -/
theorem part1 (r c θ : ℝ) (hr : 0 < r) (hc₀ : 0 ≤ c) (_hc₁ : c < r)
    (hθ : θ ∈ Ioc 0 (π / 2)) (hcos : cos θ = c / r) :
    (volume (region r c)).toReal = 2 * r ^ 2 * (θ - sin θ * cos θ) := by
  have hc : c = r * cos θ := by rw [hcos]; field_simp
  have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
  have hw : 0 ≤ r * sin θ := mul_nonneg hr.le hsin
  have hw₂ : (r * sin θ) ^ 2 = r ^ 2 - c ^ 2 := by rw [hc]; nlinarith [sin_sq_add_cos_sq θ]
  have hρ : Continuous fun x : ℝ ↦ √(r ^ 2 - x ^ 2) := by fun_prop
  rw [region_eq hc₀ hw hw₂, NyushiMath.area_between (f := fun x ↦ c - √(r ^ 2 - x ^ 2))
    (g := fun x ↦ √(r ^ 2 - x ^ 2) - c) (by fun_prop) (by fun_prop) (by linarith)
    (by fun_prop : Continuous fun x : ℝ ↦ c - √(r ^ 2 - x ^ 2)).integrableOn_Icc
    (by fun_prop : Continuous fun x : ℝ ↦ √(r ^ 2 - x ^ 2) - c).integrableOn_Icc ?_]
  · have : (fun x ↦ √(r ^ 2 - x ^ 2) - c - (c - √(r ^ 2 - x ^ 2))) =
        fun x ↦ 2 * √(r ^ 2 - x ^ 2) - 2 * c := by
      funext x
      ring
    rw [this, intervalIntegral.integral_sub ((hρ.intervalIntegrable _ _).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      NyushiMath.integral_sqrt_sq_sub_sq hr.le ⟨hθ.1.le, hθ.2⟩, intervalIntegral.integral_const, hc]
    simp only [smul_eq_mul]
    ring
  · intro x hx
    have hx₂ : x ^ 2 ≤ (r * sin θ) ^ 2 := sq_le_sq' hx.1 hx.2
    have : c ≤ √(r ^ 2 - x ^ 2) := (Real.le_sqrt hc₀ (by nlinarith)).2 (by linarith)
    linarith

/-- c を -c に変えても領域 (∗) は変わらない（2つの不等式が入れ替わるだけ）。 -/
theorem region_neg (r c : ℝ) : region r (-c) = region r c := by
  ext p
  simp only [region, mem_ofPred_eq, sub_neg_eq_add, ← sub_eq_add_neg]
  exact and_comm

/-- -r < c ≤ 0 のとき，cos θ = c/r (π/2 ≤ θ < π) をみたす θ が存在する：θ = arccos(c/r)。 -/
theorem exists_theta_of_nonpos {r c : ℝ} (hr : 0 < r) (hc₀ : -r < c) (hc₁ : c ≤ 0) :
    ∃ θ ∈ Ico (π / 2) π, cos θ = c / r := by
  have h₀ : c / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc₁ hr.le
  have h₁ : -1 < c / r := by rw [lt_div_iff₀ hr]; linarith
  exact ⟨arccos (c / r), ⟨pi_div_two_le_arccos.2 h₀, arccos_lt_pi.2 h₁⟩,
    cos_arccos h₁.le (by linarith)⟩

/-- (2) -r < c ≤ 0 のとき，cos θ = c/r (π/2 ≤ θ < π) とすると
S = 2r²(π - θ + sin θ cos θ)。 -/
theorem part2 (r c θ : ℝ) (hr : 0 < r) (hc₀ : -r < c) (hc₁ : c ≤ 0)
    (hθ : θ ∈ Ico (π / 2) π) (hcos : cos θ = c / r) :
    (volume (region r c)).toReal = 2 * r ^ 2 * (π - θ + sin θ * cos θ) := by
  rw [← neg_neg c, region_neg]
  have h := part1 r (-c) (π - θ) hr (by linarith) (by linarith)
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (by rw [cos_pi_sub, hcos, neg_div])
  rw [h, sin_pi_sub, cos_pi_sub]
  ring

/-! ### (3)(4) 共通部分が通過する部分の体積 -/

/-- 平面 x = 0 上の放物線 C: z = ay²。 -/
def C (a : ℝ) : Set (ℝ × ℝ × ℝ) := {q | q.1 = 0 ∧ q.2.2 = a * q.2.1 ^ 2}

/-- 平面 z = t 上の領域 D₁: x² + (y - f(t))² ≤ r²。 -/
def D₁ (r : ℝ) (f : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 = t ∧ q.1 ^ 2 + (q.2.1 - f t) ^ 2 ≤ r ^ 2}

/-- 平面 z = t 上の領域 D₂: x² + (y - g(t))² ≤ r²。 -/
def D₂ (r : ℝ) (g : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 = t ∧ q.1 ^ 2 + (q.2.1 - g t) ^ 2 ≤ r ^ 2}

/-- f の条件：t ≥ 0 と，s ≥ 0 であるような C 上の点 (0, s, t) に対し，D₁ における y 座標の
最小値は -s である。 -/
def IsF (a r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → (0, s, t) ∈ C a →
    IsLeast ((fun q : ℝ × ℝ × ℝ ↦ q.2.1) '' D₁ r f t) (-s)

/-- g の条件：t ≥ 0 と，s ≥ 0 であるような C 上の点 (0, s, t) に対し，D₂ における y 座標の
最大値は s である。 -/
def IsG (a r : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → (0, s, t) ∈ C a →
    IsGreatest ((fun q : ℝ × ℝ × ℝ ↦ q.2.1) '' D₂ r g t) s

/-- t ≥ 0 の範囲で t を動かしたときに D₁ と D₂ の共通部分が通過する部分。 -/
def swept (r : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ × ℝ) :=
  ⋃ t ∈ Ici (0 : ℝ), D₁ r f t ∩ D₂ r g t

/-- 通過する部分の体積 V。 -/
noncomputable def V (r : ℝ) (f g : ℝ → ℝ) : ℝ := (volume (swept r f g)).toReal

/-- r ≥ 0 のとき，D₁ における y 座標の最小値は f(t) - r。 -/
theorem isLeast_D₁ {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) (t : ℝ) :
    IsLeast ((fun q : ℝ × ℝ × ℝ ↦ q.2.1) '' D₁ r f t) (f t - r) := by
  refine ⟨⟨(0, f t - r, t), ⟨rfl, by ring_nf; rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
  by_contra h
  push Not at h
  nlinarith [sq_nonneg q.1, show 0 < f t - q.2.1 + r by linarith]

/-- r ≥ 0 のとき，D₂ における y 座標の最大値は g(t) + r。 -/
theorem isGreatest_D₂ {r : ℝ} (hr : 0 ≤ r) (g : ℝ → ℝ) (t : ℝ) :
    IsGreatest ((fun q : ℝ × ℝ × ℝ ↦ q.2.1) '' D₂ r g t) (g t + r) := by
  refine ⟨⟨(0, g t + r, t), ⟨rfl, by ring_nf; rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
  by_contra h
  push Not at h
  nlinarith [sq_nonneg q.1, show 0 < q.2.1 - g t + r by linarith]

/-- t ≥ 0 のとき，s = √(t/a) とすると (0, s, t) は C 上の点で s ≥ 0。 -/
theorem mem_C_sqrt {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : ((0 : ℝ), √(t / a), t) ∈ C a := by
  refine ⟨rfl, ?_⟩
  change t = a * √(t / a) ^ 2
  rw [Real.sq_sqrt (div_nonneg ht ha.le)]
  field_simp

/-- f の条件から，t ≥ 0 で f(t) = r - √(t/a)（最小値 f(t) - r が -s = -√(t/a)）。 -/
theorem f_eq {a r : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hf : IsF a r f) {t : ℝ}
    (ht : 0 ≤ t) : f t = r - √(t / a) := by
  have := (isLeast_D₁ hr f t).unique (hf t ht _ (Real.sqrt_nonneg _) (mem_C_sqrt ha ht))
  linarith

/-- g の条件から，t ≥ 0 で g(t) = √(t/a) - r（最大値 g(t) + r が s = √(t/a)）。 -/
theorem g_eq {a r : ℝ} {g : ℝ → ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hg : IsG a r g) {t : ℝ}
    (ht : 0 ≤ t) : g t = √(t / a) - r := by
  have := (isGreatest_D₂ hr g t).unique (hg t ht _ (Real.sqrt_nonneg _) (mem_C_sqrt ha ht))
  linarith

/-- C 上の点 (0, s, t)（s ≥ 0）では √(t/a) = s。 -/
theorem sqrt_eq_of_mem_C {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (h : ((0 : ℝ), s, t) ∈ C a) :
    √(t / a) = s := by
  have h' : t = a * s ^ 2 := h.2
  rw [h', mul_div_cancel_left₀ _ ha.ne', Real.sqrt_sq hs]

/-- f(t) = r - √(t/a) は f の条件を満たす。 -/
theorem isF_sqrt {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : IsF a r fun t ↦ r - √(t / a) := by
  intro t _ s hs hC
  convert isLeast_D₁ hr (fun t ↦ r - √(t / a)) t using 1
  rw [sqrt_eq_of_mem_C ha hs hC]
  ring

/-- g(t) = √(t/a) - r は g の条件を満たす。 -/
theorem isG_sqrt {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : IsG a r fun t ↦ √(t / a) - r := by
  intro t _ s hs hC
  convert isGreatest_D₂ hr (fun t ↦ √(t / a) - r) t using 1
  rw [sqrt_eq_of_mem_C ha hs hC]
  ring

/-- 通過する部分は，t ≥ 0 で (x, y, t) が D₁ と D₂ の両方に入る点 (x, y, t) 全体。 -/
theorem mem_swept {r : ℝ} {f g : ℝ → ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ swept r f g ↔ 0 ≤ q.2.2 ∧ q.1 ^ 2 + (q.2.1 - f q.2.2) ^ 2 ≤ r ^ 2 ∧
      q.1 ^ 2 + (q.2.1 - g q.2.2) ^ 2 ≤ r ^ 2 := by
  simp only [swept, mem_iUnion, mem_Ici, mem_inter_iff, D₁, D₂, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, ⟨rfl, h₁⟩, -, h₂⟩
    exact ⟨ht, h₁, h₂⟩
  · rintro ⟨ht, h₁, h₂⟩
    exact ⟨_, ht, ⟨rfl, h₁⟩, rfl, h₂⟩

/-- f, g が条件を満たすとき，g(t) = -f(t) なので，通過する部分の t ≥ 0 における平面 z = t による
断面は c = f(t) = r - √(t/a) とした領域 (∗)。 -/
theorem mem_swept_iff_mem_region {a r : ℝ} {f g : ℝ → ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hf : IsF a r f) (hg : IsG a r g) {x y t : ℝ} :
    (x, y, t) ∈ swept r f g ↔ 0 ≤ t ∧ (x, y) ∈ region r (r - √(t / a)) := by
  rw [mem_swept]
  refine and_congr_right fun ht ↦ ?_
  simp only at ht ⊢
  rw [f_eq ha hr hf ht, g_eq ha hr hg ht, show y - (√(t / a) - r) = y + (r - √(t / a)) by ring]
  rfl

/-- 通過する部分は |x| ≤ r，|y| ≤ r，0 ≤ z ≤ 4ar² の範囲にある（z = t による断面が空でないのは
|f(t)| ≤ r，つまり √(t/a) ≤ 2r のとき）。 -/
theorem bounds_of_mem_swept {a r : ℝ} {f g : ℝ → ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hf : IsF a r f)
    (hg : IsG a r g) {x y t : ℝ} (h : (x, y, t) ∈ swept r f g) :
    x ∈ Icc (-r) r ∧ y ∈ Icc (-r) r ∧ t ∈ Icc 0 (4 * a * r ^ 2) := by
  obtain ⟨ht, h⟩ := (mem_swept_iff_mem_region ha hr hf hg).1 h
  replace h := (two_disks_iff _ _ _ _).1 h
  have hy := abs_nonneg y
  have hc := abs_nonneg (r - √(t / a))
  have hx : x ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (|y| + |r - √(t / a)|)]
  have hyc : |y| + |r - √(t / a)| ≤ r :=
    (pow_le_pow_iff_left₀ (by positivity) hr two_ne_zero).1 (by nlinarith [sq_nonneg x])
  have hs : √(t / a) ≤ 2 * r := by linarith [neg_abs_le (r - √(t / a))]
  rw [Real.sqrt_le_left (by positivity), div_le_iff₀ ha] at hs
  exact ⟨abs_le_of_sq_le_sq' hx hr, abs_le.1 (by linarith), ht, by linarith⟩

/-- V は平面 z = t による断面積（c = f(t) = r - √(t/a) とした領域 (∗) の面積）の積分
∫_0^{4ar²} S dt。 -/
theorem V_eq_integral {a r : ℝ} {f g : ℝ → ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hf : IsF a r f)
    (hg : IsG a r g) :
    V r f g = ∫ t in 0..4 * a * r ^ 2, (volume (region r (r - √(t / a)))).toReal := by
  -- z を第1座標にした立体
  set S : Set (ℝ × ℝ × ℝ) := {q | (q.2.1, q.2.2, q.1) ∈ swept r f g} with hSdef
  have hvol : volume S = volume (swept r f g) := by
    set T : Set (EuclideanSpace ℝ (Fin 3)) := {p | (p 0, p 1, p 2) ∈ swept r f g}
    exact (NyushiMath.volume_preimage_toLp_fin_three_rotate T).trans
      (NyushiMath.volume_preimage_toLp_fin_three T).symm
  have hS : MeasurableSet S := by
    simp only [hSdef, mem_swept_iff_mem_region ha hr hf hg, region, ofPred_and]
    refine (measurableSet_le ?_ ?_).inter
      ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop
  have hSb : Bornology.IsBounded S := by
    refine ((Metric.isBounded_Icc 0 (4 * a * r ^ 2)).prod
      ((Metric.isBounded_Icc (-r) r).prod (Metric.isBounded_Icc (-r) r))).subset fun q hq ↦ ?_
    obtain ⟨hx, hy, hz⟩ := bounds_of_mem_swept ha hr hf hg hq
    exact ⟨hz, hx, hy⟩
  rw [V, ← hvol, NyushiMath.volume_eq_integral_slice hS hSb (by positivity)
    fun q hq ↦ (bounds_of_mem_swept ha hr hf hg hq).2.2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by positivity)] at ht
  congr 2
  ext w
  exact (mem_swept_iff_mem_region ha hr hf hg).trans (and_iff_right ht.1)

/-- t = ar²(1 - cos θ)²（0 ≤ θ ≤ π）と置換すると，f(t) = r cos θ なので，
V = ∫_0^π S·2ar²(1 - cos θ) sin θ dθ（S は c = r cos θ とした領域 (∗) の面積）。 -/
theorem integral_region_eq {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫ t in 0..4 * a * r ^ 2, (volume (region r (r - √(t / a)))).toReal =
      ∫ θ in 0..π, (volume (region r (r * cos θ))).toReal *
        (2 * a * r ^ 2 * (1 - cos θ) * sin θ) := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := π)
    (f := fun θ ↦ a * (r * (1 - cos θ)) ^ 2) (f' := fun θ ↦ 2 * a * r ^ 2 * (1 - cos θ) * sin θ)
    (g := fun t ↦ (volume (region r (r - √(t / a)))).toReal) (by fun_prop)
    (fun θ _ ↦ by
      refine ((((hasDerivAt_cos θ).const_sub 1).const_mul r).pow 2 |>.const_mul a).congr_deriv ?_
      push_cast
      ring)
    (fun θ hθ ↦ by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at hθ
      have h₁ := sub_nonneg.2 (cos_le_one θ)
      have h₂ := (sin_pos_of_mem_Ioo hθ).le
      positivity)
  simp only [cos_zero, cos_pi] at h
  rw [show a * (r * (1 - 1)) ^ 2 = 0 by ring,
    show a * (r * (1 - -1)) ^ 2 = 4 * a * r ^ 2 by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [Function.comp_apply]
  rw [mul_div_cancel_left₀ _ ha.ne',
    Real.sqrt_sq (mul_nonneg hr (sub_nonneg.2 (cos_le_one θ))),
    show r - r * (1 - cos θ) = r * cos θ by ring]

/-- 0 ≤ θ ≤ π/2（0 ≤ t ≤ ar²）では (1) より S = 2r²(θ - sin θ cos θ)
（θ = 0 では sin θ = 0 なので両辺とも 0）。 -/
theorem integrand_eq_of_le {a r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc 0 (π / 2)) :
    (volume (region r (r * cos θ))).toReal * (2 * a * r ^ 2 * (1 - cos θ) * sin θ) =
      4 * a * r ^ 4 * ((θ - sin θ * cos θ) * (1 - cos θ) * sin θ) := by
  rcases hθ.1.eq_or_lt with rfl | h₀
  · simp only [sin_zero, mul_zero]
  · have hcos : cos θ < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hθ.2 h₀
    rw [part1 r (r * cos θ) θ hr
      (mul_nonneg hr.le (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ.2⟩))
      (mul_lt_of_lt_one_right hr hcos) ⟨h₀, hθ.2⟩ (mul_div_cancel_left₀ _ hr.ne').symm]
    ring

/-- π/2 ≤ θ ≤ π（ar² ≤ t ≤ 4ar²）では (2) より S = 2r²(π - θ + sin θ cos θ)
（θ = π では sin θ = 0 なので両辺とも 0）。 -/
theorem integrand_eq_of_ge {a r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (π / 2) π) :
    (volume (region r (r * cos θ))).toReal * (2 * a * r ^ 2 * (1 - cos θ) * sin θ) =
      4 * a * r ^ 4 * ((π - θ + sin θ * cos θ) * (1 - cos θ) * sin θ) := by
  rcases hθ.2.eq_or_lt with rfl | h₁
  · simp only [sin_pi, mul_zero]
  · have hcos : -1 < cos θ := by
      rw [← cos_pi]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ.1, pi_pos]) le_rfl h₁
    rw [part2 r (r * cos θ) θ hr (by nlinarith)
      (mul_nonpos_of_nonneg_of_nonpos hr.le
        (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos])))
      ⟨hθ.1, h₁⟩ (mul_div_cancel_left₀ _ hr.ne').symm]
    ring

/-- θ = π/2 で分けて (1)(2) の S を代入し，後半の θ を π - θ に置き換えて足すと，
V = 4ar⁴∫_0^{π/2} (2θ - sin 2θ) sin θ dθ。 -/
theorem integral_region_mul_eq (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in 0..π, (volume (region r (r * cos θ))).toReal *
        (2 * a * r ^ 2 * (1 - cos θ) * sin θ) =
      4 * a * r ^ 4 * ∫ θ in 0..π / 2, (2 * θ - sin (2 * θ)) * sin θ := by
  have hπ := pi_pos
  set F₁ : ℝ → ℝ := fun θ ↦ (θ - sin θ * cos θ) * (1 - cos θ) * sin θ with hF₁
  set F₂ : ℝ → ℝ := fun θ ↦ (π - θ + sin θ * cos θ) * (1 - cos θ) * sin θ with hF₂
  have hc₁ : Continuous F₁ := by fun_prop
  have hc₂ : Continuous F₂ := by fun_prop
  have h₁ : EqOn (fun θ ↦ (volume (region r (r * cos θ))).toReal *
      (2 * a * r ^ 2 * (1 - cos θ) * sin θ)) (fun θ ↦ 4 * a * r ^ 4 * F₁ θ) (uIcc 0 (π / 2)) :=
    fun θ hθ ↦ integrand_eq_of_le hr (by rwa [uIcc_of_le (by positivity)] at hθ)
  have h₂ : EqOn (fun θ ↦ (volume (region r (r * cos θ))).toReal *
      (2 * a * r ^ 2 * (1 - cos θ) * sin θ)) (fun θ ↦ 4 * a * r ^ 4 * F₂ θ) (uIcc (π / 2) π) :=
    fun θ hθ ↦ integrand_eq_of_ge hr (by rwa [uIcc_of_le (by linarith)] at hθ)
  have hi₁ := ((hc₁.const_mul (4 * a * r ^ 4)).intervalIntegrable (μ := volume) 0 (π / 2)).congr
    fun θ hθ ↦ (h₁ (uIoc_subset_uIcc hθ)).symm
  have hi₂ := ((hc₂.const_mul (4 * a * r ^ 4)).intervalIntegrable (μ := volume) (π / 2) π).congr
    fun θ hθ ↦ (h₂ (uIoc_subset_uIcc hθ)).symm
  have hrefl : ∫ θ in π / 2..π, F₂ θ = ∫ θ in 0..π / 2, F₂ (π - θ) := by
    rw [intervalIntegral.integral_comp_sub_left F₂ π, sub_zero, sub_half]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add, hrefl,
    ← intervalIntegral.integral_add (hc₁.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ ↦ F₂ (π - θ)).intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [hF₁, hF₂, sin_pi_sub, cos_pi_sub, sin_two_mul]
  ring

/-- ∫_0^{π/2} (2θ - sin 2θ) sin θ dθ = [-2θ cos θ + 2 sin θ - (2/3)sin³θ]_0^{π/2} = 4/3。 -/
theorem integral_two_mul_sub_sin_mul_sin :
    ∫ θ in 0..π / 2, (2 * θ - sin (2 * θ)) * sin θ = 4 / 3 := by
  have h (θ : ℝ) : HasDerivAt (fun θ ↦ -2 * θ * cos θ + 2 * sin θ - 2 / 3 * sin θ ^ 3)
      ((2 * θ - sin (2 * θ)) * sin θ) θ := by
    refine ((((hasDerivAt_id θ).const_mul (-2)).mul (hasDerivAt_cos θ)).add
      ((hasDerivAt_sin θ).const_mul 2) |>.sub
        (((hasDerivAt_sin θ).pow 3).const_mul (2 / 3))).congr_deriv ?_
    simp only [id_eq, sin_two_mul]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ h θ)
    ((by fun_prop : Continuous fun θ ↦ (2 * θ - sin (2 * θ)) * sin θ).intervalIntegrable _ _)]
  simp only [cos_pi_div_two, sin_pi_div_two, sin_zero]
  norm_num

/-- (3) V = (16/3)ar⁴。 -/
theorem part3 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (f g : ℝ → ℝ)
    (hf : IsF a r f) (hg : IsG a r g) :
    V r f g = 16 / 3 * a * r ^ 4 := by
  rw [V_eq_integral ha hr.le hf hg, integral_region_eq ha hr.le, integral_region_mul_eq a hr,
    integral_two_mul_sub_sin_mul_sin]
  ring

/-- (4) の対象：a + r = 1 を満たす正の a, r を動かしたときの V の値全体。 -/
def values4 : Set ℝ :=
  {v | ∃ a r f g, 0 < a ∧ 0 < r ∧ a + r = 1 ∧ IsF a r f ∧ IsG a r g ∧ V r f g = v}

/-- (4) の対象：(a, r) で V が最大となる。 -/
def IsMaximizer (a r : ℝ) : Prop :=
  ∃ f g, IsF a r f ∧ IsG a r g ∧ IsGreatest values4 (V r f g)

/-- 256/3125 - (1 - r)r⁴ = (r - 4/5)²(r³ + (3/5)r² + (8/25)r + 16/125)（r = 4/5 で極大）。 -/
theorem sq_sub_mul_cubic_eq (r : ℝ) :
    256 / 3125 - (1 - r) * r ^ 4 =
      (r - 4 / 5) ^ 2 * (r ^ 3 + 3 / 5 * r ^ 2 + 8 / 25 * r + 16 / 125) := by
  ring

/-- r > 0 のとき r³ + (3/5)r² + (8/25)r + 16/125 > 0。 -/
theorem cubic_pos {r : ℝ} (hr : 0 < r) : 0 < r ^ 3 + 3 / 5 * r ^ 2 + 8 / 25 * r + 16 / 125 := by
  positivity

/-- (4) a + r = 1 のとき，V を最大とするのは a = 1/5，r = 4/5 である。 -/
theorem part4 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hsum : a + r = 1) :
    IsMaximizer a r ↔ a = 1 / 5 ∧ r = 4 / 5 := by
  have hmem : 16 / 3 * (1 / 5) * (4 / 5) ^ 4 ∈ values4 :=
    ⟨1 / 5, 4 / 5, _, _, by norm_num, by norm_num, by norm_num, isF_sqrt (by norm_num)
      (by norm_num), isG_sqrt (by norm_num) (by norm_num), part3 _ _ (by norm_num) (by norm_num)
      _ _ (isF_sqrt (by norm_num) (by norm_num)) (isG_sqrt (by norm_num) (by norm_num))⟩
  constructor
  · rintro ⟨f, g, hf, hg, hmax⟩
    rw [part3 a r ha hr f g hf hg] at hmax
    have h₁ := hmax.2 hmem
    have hr' : r = 4 / 5 := by
      have hq := cubic_pos hr
      have h₃ : (1 - r) * r ^ 4 ≥ 256 / 3125 := by
        rw [show a = 1 - r by linarith] at h₁
        linarith
      have h₄ : (r - 4 / 5) ^ 2 * (r ^ 3 + 3 / 5 * r ^ 2 + 8 / 25 * r + 16 / 125) = 0 := by
        have := sq_sub_mul_cubic_eq r
        nlinarith [mul_nonneg (sq_nonneg (r - 4 / 5)) hq.le]
      rcases mul_eq_zero.1 h₄ with h | h
      · nlinarith [pow_eq_zero_iff (n := 2) (a := r - 4 / 5) two_ne_zero |>.1 h]
      · linarith
    exact ⟨by linarith, hr'⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, _, isF_sqrt ha hr.le, isG_sqrt ha hr.le, ?_, ?_⟩
    · rw [part3 _ _ ha hr _ _ (isF_sqrt ha hr.le) (isG_sqrt ha hr.le)]
      exact hmem
    · rintro v ⟨a', r', f', g', ha', hr', hs, hf', hg', rfl⟩
      rw [part3 _ _ ha hr _ _ (isF_sqrt ha hr.le) (isG_sqrt ha hr.le),
        part3 _ _ ha' hr' _ _ hf' hg', show a' = 1 - r' by linarith]
      have := sq_sub_mul_cubic_eq r'
      nlinarith [mul_nonneg (sq_nonneg (r' - 4 / 5)) (cubic_pos hr').le]

namespace Alt.Sector

/-- 円 x² + (y - c)² = r² の中心 (0, c) から見て，真下の向きとのなす角が θ 以下の扇形（中心角 2θ）。 -/
def sector (r c θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ ρ ∈ Icc 0 r, ∃ ψ ∈ Icc (-θ) θ, p = (ρ * sin ψ, c - ρ * cos ψ)}

/-- 円の中心 (0, c) と2円の交点 (±r sin θ, 0) を頂点とする三角形。 -/
noncomputable def triangle (r c θ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, c), (r * sin θ, 0), (-(r * sin θ), 0)}

/-- 領域 (∗) の x 軸より下の部分。 -/
def lower (r c : ℝ) : Set (ℝ × ℝ) := {p | p ∈ region r c ∧ p.2 ≤ 0}

/-- 扇形の面積は (1/2)r²·2θ = r²θ。 -/
theorem volume_sector {r c θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc 0 (π / 2)) :
    volume (sector r c θ) = ENNReal.ofReal (r ^ 2 * θ) := by
  have h := NyushiMath.volume_sector (r := r) (α := -(π / 2) - θ) (β := -(π / 2) + θ) hr.le
    (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])
  rw [show r ^ 2 * (-(π / 2) + θ - (-(π / 2) - θ)) / 2 = r ^ 2 * θ by ring] at h
  rw [← h, ← measure_preimage_add volume ((0 : ℝ), c) (sector r c θ)]
  congr 1
  ext ⟨x, y⟩
  simp only [sector, mem_preimage, mem_ofPred_eq, Prod.mk_add_mk, zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨ρ, hρ, ψ, hψ, hx, hy⟩
    refine ⟨ρ, hρ, ψ - π / 2, ⟨by linarith [hψ.1], by linarith [hψ.2]⟩, ?_, ?_⟩
    · rw [cos_sub_pi_div_two, hx]
    · rw [sin_sub_pi_div_two]
      linarith
  · rintro ⟨ρ, hρ, φ, hφ, hx, hy⟩
    refine ⟨ρ, hρ, φ + π / 2, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_, ?_⟩
    · rw [sin_add_pi_div_two, hx]
    · rw [cos_add_pi_div_two, hy]
      ring

/-- 三角形の面積は (1/2)·2r sin θ·r cos θ = (1/2)r² sin 2θ。 -/
theorem volume_triangle {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc 0 (π / 2)) :
    (volume (triangle r (r * cos θ) θ)).toReal = r ^ 2 * (sin θ * cos θ) := by
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  rw [triangle, NyushiMath.area_triangle]
  simp only
  rw [show (r * sin θ - 0) * (0 - r * cos θ) - (-(r * sin θ) - 0) * (0 - r * cos θ) =
    -(2 * (r ^ 2 * (sin θ * cos θ))) by ring, abs_neg, abs_of_nonneg (by positivity)]
  ring

/-- 円板 x² + (y - c)² ≤ r² の点のうち，中心 (0, c) から見て真下の向きとのなす角が θ 以下
（|x| cos θ ≤ (c - y) sin θ）の点は扇形に含まれる。 -/
theorem mem_sector {r c θ x y : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc 0 (π / 2)) (hy : y ≤ c)
    (hdist : x ^ 2 + (y - c) ^ 2 ≤ r ^ 2) (hangle : |x| * cos θ ≤ (c - y) * sin θ) :
    (x, y) ∈ sector r c θ := by
  set z : ℂ := ⟨c - y, x⟩
  have hre : ‖z‖ * cos z.arg = c - y := Complex.norm_mul_cos_arg z
  have him : ‖z‖ * sin z.arg = x := Complex.norm_mul_sin_arg z
  have harg := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ z.re from sub_nonneg.2 hy))
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  refine ⟨‖z‖, ⟨norm_nonneg z, ?_⟩, z.arg, ?_, by rw [hre, him]; simp⟩
  · refine (pow_le_pow_iff_left₀ (norm_nonneg z) hr.le two_ne_zero).1 (le_trans (le_of_eq ?_) hdist)
    linear_combination (-‖z‖ ^ 2) * sin_sq_add_cos_sq z.arg + (‖z‖ * sin z.arg + x) * him +
      (‖z‖ * cos z.arg + (c - y)) * hre
  · rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [norm_eq_zero.1 h.symm, Complex.arg_zero]
      exact ⟨by linarith [hθ.1], hθ.1.le⟩
    · have h₁ := mul_le_mul_of_nonneg_right (le_abs_self x) hcos
      have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le x) hcos
      constructor
      · by_contra! hlt
        have hs : 0 < sin (-θ - z.arg) :=
          sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1])
        have : ‖z‖ * sin (-θ - z.arg) = -(x * cos θ) - (c - y) * sin θ := by
          rw [← hre, ← him, sin_sub, sin_neg, cos_neg]
          ring
        linarith [mul_pos h hs]
      · by_contra! hlt
        have hs : 0 < sin (z.arg - θ) :=
          sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.1])
        have : ‖z‖ * sin (z.arg - θ) = x * cos θ - (c - y) * sin θ := by
          rw [← hre, ← him, sin_sub]
          ring
        linarith [mul_pos h hs]

/-- 扇形は，領域 (∗) の x 軸より下の部分と三角形を合わせたもの。 -/
theorem sector_eq {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc 0 (π / 2)) :
    sector r (r * cos θ) θ = lower r (r * cos θ) ∪ triangle r (r * cos θ) θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hrc : 0 ≤ r * cos θ := mul_nonneg hr.le hc
  ext ⟨x, y⟩
  constructor
  · rintro ⟨ρ, hρ, ψ, hψ, h⟩
    obtain ⟨rfl, hy⟩ := Prod.mk.inj h
    rcases le_or_gt y 0 with hy₀ | hy₀
    · -- x 軸より下の点は2つの円板に入る
      left
      have h₁ : (ρ * sin ψ) ^ 2 + (y - r * cos θ) ^ 2 ≤ r ^ 2 := by
        have : (ρ * sin ψ) ^ 2 + (y - r * cos θ) ^ 2 = ρ ^ 2 := by
          rw [hy]
          linear_combination ρ ^ 2 * sin_sq_add_cos_sq ψ
        rw [this]
        exact pow_le_pow_left₀ hρ.1 hρ.2 2
      exact ⟨⟨h₁, by nlinarith⟩, hy₀⟩
    · -- x 軸より上の点は三角形に入る
      right
      have hψc : 0 ≤ cos ψ :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, hθ.2], by linarith [hψ.2, hθ.2]⟩
      have hlt : ρ * cos ψ < r * cos θ := by linarith
      have hc' : 0 < cos θ := pos_of_mul_pos_right
        ((mul_nonneg hρ.1 hψc).trans_lt hlt) hr.le
      have hd : 0 < 2 * r * sin θ * cos θ := by positivity
      have hs₁ : 0 ≤ sin (θ + ψ) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2, hθ.2])
      have hs₂ : 0 ≤ sin (θ - ψ) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.2]) (by linarith [hψ.1, hθ.2])
      refine NyushiMath.mem_convexHull_triangle_iff.2
        ⟨ρ * sin (θ + ψ) / (2 * r * sin θ * cos θ), ρ * sin (θ - ψ) / (2 * r * sin θ * cos θ),
          div_nonneg (mul_nonneg hρ.1 hs₁) hd.le, div_nonneg (mul_nonneg hρ.1 hs₂) hd.le, ?_, ?_⟩
      · rw [← add_div, div_le_one hd, sin_add, sin_sub]
        nlinarith
      · ext
        · simp [sin_add, sin_sub]
          field_simp
          ring
        · simp [sin_add, sin_sub, hy]
          field_simp
          ring
  · rintro (⟨⟨h₁, -⟩, hy⟩ | h)
    · simp only at h₁ hy
      have hx : |x| ≤ r * sin θ := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        nlinarith [sin_sq_add_cos_sq θ]
      refine mem_sector hr hθ (by linarith) h₁ ?_
      calc |x| * cos θ ≤ r * sin θ * cos θ := mul_le_mul_of_nonneg_right hx hc
        _ ≤ (r * cos θ - y) * sin θ := by nlinarith
    · obtain ⟨s, t, hs₀, ht₀, hst, h⟩ := NyushiMath.mem_convexHull_triangle_iff.1 h
      have hx : x = (s - t) * (r * sin θ) := by
        have := congrArg Prod.fst h
        simp at this
        linarith
      have hy : y - r * cos θ = -((s + t) * (r * cos θ)) := by
        have := congrArg Prod.snd h
        simp at this
        linarith
      have habs : |s - t| ≤ s + t := abs_le.2 ⟨by linarith, by linarith⟩
      refine mem_sector hr hθ ?_ ?_ ?_
      · nlinarith [mul_nonneg (add_nonneg hs₀ ht₀) hrc]
      · have h₁ : (s - t) ^ 2 ≤ 1 := by nlinarith
        have h₂ : (s + t) ^ 2 ≤ 1 := by nlinarith
        rw [hx, hy]
        nlinarith [sin_sq_add_cos_sq θ, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (r * sin θ)),
          mul_le_mul_of_nonneg_right h₂ (sq_nonneg (r * cos θ))]
      · rw [show r * cos θ - y = (s + t) * (r * cos θ) by linarith, hx, abs_mul,
          abs_of_nonneg (show 0 ≤ r * sin θ by positivity)]
        have := mul_le_mul_of_nonneg_right habs (show 0 ≤ r * sin θ * cos θ by positivity)
        linarith

/-- 三角形は x 軸以上の部分にある。 -/
theorem snd_nonneg_of_mem_triangle {r c θ : ℝ} (hc : 0 ≤ c) {p : ℝ × ℝ}
    (hp : p ∈ triangle r c θ) : 0 ≤ p.2 := by
  refine convexHull_min (t := {p : ℝ × ℝ | 0 ≤ p.2}) ?_
    (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0) hp
  rintro _ (rfl | rfl | rfl)
  exacts [hc, le_refl (0 : ℝ), le_refl (0 : ℝ)]

/-- 領域 (∗) の x 軸より下の部分は可測。 -/
theorem measurableSet_lower (r c : ℝ) : MeasurableSet (lower r c) := by
  simp only [lower, region, ofPred_and]
  refine ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
    (measurableSet_le ?_ ?_) <;> fun_prop

/-- 領域 (∗) の x 軸より下の部分は，扇形から三角形を除いたものなので，面積は
r²θ - (1/2)r² sin 2θ。 -/
theorem volume_lower {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc 0 (π / 2)) :
    (volume (lower r (r * cos θ))).toReal = r ^ 2 * (θ - sin θ * cos θ) := by
  have hc : 0 ≤ r * cos θ :=
    mul_nonneg hr.le (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)
  have hdisj : AEDisjoint volume (lower r (r * cos θ)) (triangle r (r * cos θ) θ) :=
    measure_mono_null (fun p hp ↦ le_antisymm hp.1.2 (snd_nonneg_of_mem_triangle hc hp.2))
      NyushiMath.volume_xAxis
  have h := measure_union₀' (measurableSet_lower _ _).nullMeasurableSet hdisj
  rw [← sector_eq hr hθ, volume_sector hr hθ] at h
  have hfin := ENNReal.add_ne_top.1 (h ▸ ENNReal.ofReal_ne_top)
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hfin.1 hfin.2, volume_triangle hr hθ,
    ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg r) hθ.1.le)] at h'
  linarith

/-- 領域 (∗) は x 軸について対称なので，面積は x 軸より下の部分の2倍。 -/
theorem volume_region_eq (r c : ℝ) :
    (volume (region r c)).toReal = 2 * (volume (lower r c)).toReal := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, -p.2)) :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have hm := (measurableSet_lower r c).preimage hmp.measurable
  have hunion : region r c = lower r c ∪ (fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' lower r c := by
    ext ⟨x, y⟩
    simp only [lower, region, mem_union, mem_preimage, mem_ofPred_eq]
    rw [show (-y - c) ^ 2 = (y + c) ^ 2 by ring, show (-y + c) ^ 2 = (y - c) ^ 2 by ring]
    constructor
    · intro h
      rcases le_total y 0 with hy | hy
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr ⟨h.symm, by linarith⟩
    · rintro (h | h)
      exacts [h.1, h.1.symm]
  have hdisj : AEDisjoint volume (lower r c) ((fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' lower r c) :=
    measure_mono_null (fun p hp ↦ le_antisymm hp.1.2 (neg_nonpos.1 hp.2.2))
      NyushiMath.volume_xAxis
  rw [hunion, measure_union₀ hm.nullMeasurableSet hdisj,
    hmp.measure_preimage (measurableSet_lower r c).nullMeasurableSet, ← two_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]

/-- (1) 別解（扇形から三角形を引く）：0 ≤ c < r のとき，cos θ = c/r (0 < θ ≤ π/2) とすると
S = 2r²(θ - sin θ cos θ)。 -/
theorem part1 (r c θ : ℝ) (hr : 0 < r) (hc₀ : 0 ≤ c) (_hc₁ : c < r)
    (hθ : θ ∈ Ioc 0 (π / 2)) (hcos : cos θ = c / r) :
    (volume (region r c)).toReal = 2 * r ^ 2 * (θ - sin θ * cos θ) := by
  obtain rfl : c = r * cos θ := by rw [hcos]; field_simp
  rw [volume_region_eq, volume_lower hr hθ]
  ring

/-- (2) 別解（扇形から三角形を引く）：-r < c ≤ 0 のとき，cos θ = c/r (π/2 ≤ θ < π) とすると
S = 2r²(π - θ + sin θ cos θ)。 -/
theorem part2 (r c θ : ℝ) (hr : 0 < r) (hc₀ : -r < c) (hc₁ : c ≤ 0)
    (hθ : θ ∈ Ico (π / 2) π) (hcos : cos θ = c / r) :
    (volume (region r c)).toReal = 2 * r ^ 2 * (π - θ + sin θ * cos θ) := by
  rw [← neg_neg c, region_neg]
  have h := part1 r (-c) (π - θ) hr (by linarith) (by linarith)
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (by rw [cos_pi_sub, hcos, neg_div])
  rw [h, sin_pi_sub, cos_pi_sub]
  ring

end Alt.Sector

namespace Alt.VerticalSection

/-- x² + (|y| + |c|)² ≤ r² は，|x| ≤ r，|y| ≤ √(r² - x²)，|c| ≤ √(r² - x²) - |y| と同値。 -/
theorem sq_add_sq_le_iff {x y c r : ℝ} (hr : 0 ≤ r) :
    x ^ 2 + (|y| + |c|) ^ 2 ≤ r ^ 2 ↔
      |x| ≤ r ∧ |y| ≤ √(r ^ 2 - x ^ 2) ∧ |c| ≤ √(r ^ 2 - x ^ 2) - |y| := by
  have hy := abs_nonneg y
  have hc := abs_nonneg c
  constructor
  · intro h
    have h' : |y| + |c| ≤ √(r ^ 2 - x ^ 2) :=
      (Real.le_sqrt (by positivity) (by nlinarith)).2 (by linarith)
    exact ⟨abs_le_of_sq_le_sq (by nlinarith) hr, by linarith, by linarith⟩
  · rintro ⟨hx, hy', hc'⟩
    have hx₂ : x ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    have hρ := Real.sq_sqrt (show 0 ≤ r ^ 2 - x ^ 2 by linarith)
    have := pow_le_pow_left₀ (by positivity) (show |y| + |c| ≤ √(r ^ 2 - x ^ 2) by linarith) 2
    linarith

/-- 0 ≤ m ≤ r のとき，t ≥ 0 かつ |r - √(t/a)| ≤ m は a(r - m)² ≤ t ≤ a(r + m)² と同値。 -/
theorem abs_sub_sqrt_le_iff {a r m t : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmr : m ≤ r) :
    (0 ≤ t ∧ |r - √(t / a)| ≤ m) ↔ t ∈ Icc (a * (r - m) ^ 2) (a * (r + m) ^ 2) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    have hs := Real.sq_sqrt (div_nonneg ht ha.le)
    have ht' : t = a * √(t / a) ^ 2 := by rw [hs]; field_simp
    have l := pow_le_pow_left₀ (by linarith) (show r - m ≤ √(t / a) by linarith) 2
    have u := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show √(t / a) ≤ r + m by linarith) 2
    rw [ht']
    exact ⟨mul_le_mul_of_nonneg_left l ha.le, mul_le_mul_of_nonneg_left u ha.le⟩
  · rintro ⟨h₁, h₂⟩
    have ht : 0 ≤ t := le_trans (by positivity) h₁
    refine ⟨ht, abs_le.2 ⟨?_, ?_⟩⟩
    · have : √(t / a) ≤ r + m := by
        rw [Real.sqrt_le_left (by linarith), div_le_iff₀ ha]
        linarith
      linarith
    · have : r - m ≤ √(t / a) := by
        rw [Real.le_sqrt (by linarith) (div_nonneg ht ha.le), le_div_iff₀ ha]
        linarith
      linarith

/-- f, g が条件を満たすとき，通過する部分は -r ≤ x ≤ r，|y| ≤ √(r² - x²) で，
m = √(r² - x²) - |y| として a(r - m)² ≤ z ≤ a(r + m)² の部分。 -/
theorem swept_eq {a r : ℝ} {f g : ℝ → ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hf : IsF a r f)
    (hg : IsG a r g) :
    swept r f g = {q | q.1 ∈ Icc (-r) r ∧
      q.2.1 ∈ Icc (-√(r ^ 2 - q.1 ^ 2)) √(r ^ 2 - q.1 ^ 2) ∧
      q.2.2 ∈ Icc (a * (r - (√(r ^ 2 - q.1 ^ 2) - |q.2.1|)) ^ 2)
        (a * (r + (√(r ^ 2 - q.1 ^ 2) - |q.2.1|)) ^ 2)} := by
  ext ⟨x, y, t⟩
  simp only [mem_swept, mem_ofPred_eq]
  have hρr : √(r ^ 2 - x ^ 2) ≤ r :=
    (Real.sqrt_le_left hr).2 (by nlinarith [sq_nonneg x])
  constructor
  · rintro ⟨ht, h₁, h₂⟩
    rw [f_eq ha hr hf ht] at h₁
    rw [g_eq ha hr hg ht, show y - (√(t / a) - r) = y + (r - √(t / a)) by ring] at h₂
    obtain ⟨hx, hy, hc⟩ := (sq_add_sq_le_iff hr).1 ((two_disks_iff _ _ _ _).1 ⟨h₁, h₂⟩)
    exact ⟨abs_le.1 hx, abs_le.1 hy,
      (abs_sub_sqrt_le_iff ha (by linarith) (by linarith [abs_nonneg y])).1 ⟨ht, hc⟩⟩
  · rintro ⟨hx, hy, ht⟩
    replace hx := abs_le.2 hx
    replace hy := abs_le.2 hy
    obtain ⟨ht₀, hc⟩ :=
      (abs_sub_sqrt_le_iff ha (by linarith) (by linarith [abs_nonneg y])).2 ht
    obtain ⟨h₁, h₂⟩ := (two_disks_iff _ _ _ _).2 ((sq_add_sq_le_iff hr).2 ⟨hx, hy, hc⟩)
    refine ⟨ht₀, ?_, ?_⟩
    · rwa [f_eq ha hr hf ht₀]
    · rwa [g_eq ha hr hg ht₀, show y - (√(t / a) - r) = y + (r - √(t / a)) by ring]

/-- ∫_{-ρ}^{ρ} (ρ - |y|) dy = ρ²（ρ ≥ 0）。 -/
theorem integral_sub_abs {ρ : ℝ} (hρ : 0 ≤ ρ) : ∫ y in -ρ..ρ, (ρ - |y|) = ρ ^ 2 := by
  have hc : Continuous fun y : ℝ ↦ ρ - |y| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h₁ : ∫ y in -ρ..0, (ρ - |y|) = ∫ y in -ρ..0, (ρ + y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    simp only [abs_of_nonpos hy.2]
    ring
  have h₂ : ∫ y in (0 : ℝ)..ρ, (ρ - |y|) = ∫ y in (0 : ℝ)..ρ, (ρ - y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hρ] at hy
    simp only [abs_of_nonneg hy.1]
  rw [h₁, h₂,
    intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- 平面 x = x₀（-r ≤ x₀ ≤ r）による断面の面積は
∫_{-ρ}^{ρ} {a(r + (ρ - |y|))² - a(r - (ρ - |y|))²} dy = 4arρ²（ρ = √(r² - x₀²)）。 -/
theorem volume_slice {a r x : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hx : x ∈ Icc (-r) r) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc (-√(r ^ 2 - x ^ 2)) √(r ^ 2 - x ^ 2) ∧
      p.2 ∈ Icc (a * (r - (√(r ^ 2 - x ^ 2) - |p.1|)) ^ 2)
        (a * (r + (√(r ^ 2 - x ^ 2) - |p.1|)) ^ 2)} =
      ENNReal.ofReal (4 * a * r * (r ^ 2 - x ^ 2)) := by
  set ρ := √(r ^ 2 - x ^ 2) with hρdef
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ₂ : ρ ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have hU : Continuous fun y : ℝ ↦ a * (r + (ρ - |y|)) ^ 2 := by fun_prop
  have hL : Continuous fun y : ℝ ↦ a * (r - (ρ - |y|)) ^ 2 := by fun_prop
  have heq : (fun y : ℝ ↦ a * (r + (ρ - |y|)) ^ 2 - a * (r - (ρ - |y|)) ^ 2) =
      fun y ↦ 4 * a * r * (ρ - |y|) := by
    funext y
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-ρ) ρ)]
      fun y ↦ a * (r + (ρ - |y|)) ^ 2 - a * (r - (ρ - |y|)) ^ 2 := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_
    rw [heq]
    have := abs_le.2 hy
    simp only [Pi.zero_apply]
    have : 0 ≤ 4 * a * r := by positivity
    nlinarith
  rw [NyushiMath.volume_between_cc hL.measurable hU.measurable measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal
      (f := fun y ↦ a * (r + (ρ - |y|)) ^ 2 - a * (r - (ρ - |y|)) ^ 2)
      (by fun_prop : Continuous fun y : ℝ ↦
        a * (r + (ρ - |y|)) ^ 2 - a * (r - (ρ - |y|)) ^ 2).integrableOn_Icc hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), heq,
    intervalIntegral.integral_const_mul, integral_sub_abs hρ, hρ₂]

/-- 通過する部分の体積は ∫_{-r}^{r} 4ar(r² - x²) dx = (16/3)ar⁴。 -/
theorem volume_swept {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    volume {q : ℝ × ℝ × ℝ | q.1 ∈ Icc (-r) r ∧
      q.2.1 ∈ Icc (-√(r ^ 2 - q.1 ^ 2)) √(r ^ 2 - q.1 ^ 2) ∧
      q.2.2 ∈ Icc (a * (r - (√(r ^ 2 - q.1 ^ 2) - |q.2.1|)) ^ 2)
        (a * (r + (√(r ^ 2 - q.1 ^ 2) - |q.2.1|)) ^ 2)} =
      ENNReal.ofReal (16 / 3 * a * r ^ 4) := by
  set S := {q : ℝ × ℝ × ℝ | q.1 ∈ Icc (-r) r ∧
      q.2.1 ∈ Icc (-√(r ^ 2 - q.1 ^ 2)) √(r ^ 2 - q.1 ^ 2) ∧
      q.2.2 ∈ Icc (a * (r - (√(r ^ 2 - q.1 ^ 2) - |q.2.1|)) ^ 2)
        (a * (r + (√(r ^ 2 - q.1 ^ 2) - |q.2.1|)) ^ 2)} with hSdef
  have hS : MeasurableSet S := by
    simp only [hSdef, mem_Icc, ofPred_and]
    refine ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
      (((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
        ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_))) <;>
      exact Continuous.measurable (by fun_prop)
  have hslice : ∀ x, volume (Prod.mk x ⁻¹' S) =
      (Icc (-r) r).indicator (fun x ↦ ENNReal.ofReal (4 * a * r * (r ^ 2 - x ^ 2))) x := by
    intro x
    by_cases hx : x ∈ Icc (-r) r
    · rw [indicator_of_mem hx, ← volume_slice ha hr hx]
      congr 1
      ext p
      simp only [hSdef, mem_preimage, mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · rw [indicator_of_notMem hx]
      convert measure_empty (μ := (volume : Measure (ℝ × ℝ)))
      ext p
      simp only [hSdef, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hx h.1
  have hc : Continuous fun x : ℝ ↦ 4 * a * r * (r ^ 2 - x ^ 2) := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-r) r)] fun x ↦ 4 * a * r * (r ^ 2 - x ^ 2) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    have : x ^ 2 ≤ r ^ 2 := sq_le_sq' hx.1 hx.2
    simp only [Pi.zero_apply]
    have : 0 ≤ 4 * a * r := by positivity
    nlinarith
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  simp only [hslice]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hnn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  congr 1
  ring

/-- (3) 別解（平面 x = x₀ による断面）：V = (16/3)ar⁴。 -/
theorem part3 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (f g : ℝ → ℝ)
    (hf : IsF a r f) (hg : IsG a r g) :
    V r f g = 16 / 3 * a * r ^ 4 := by
  rw [V, swept_eq ha hr.le hf hg, volume_swept ha hr.le, ENNReal.toReal_ofReal (by positivity)]

end Alt.VerticalSection

namespace Alt.Derivative

/-- a = 1 - r のとき V = (16/3)(1 - r)r⁴ で，dV/dr = (16/3)r³(4 - 5r)。 -/
theorem hasDerivAt_V (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 16 / 3 * (1 - r) * r ^ 4) (16 / 3 * r ^ 3 * (4 - 5 * r)) r := by
  have h := (((hasDerivAt_id r).const_sub 1).const_mul (16 / 3)).mul (hasDerivAt_pow 4 r)
  refine h.congr_deriv ?_
  simp only [id_eq]
  push_cast
  ring

/-- 0 < r < 4/5 で dV/dr > 0 なので，V は 0 ≤ r ≤ 4/5 で増加する。 -/
theorem strictMonoOn_V :
    StrictMonoOn (fun r : ℝ ↦ 16 / 3 * (1 - r) * r ^ 4) (Icc 0 (4 / 5)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_V r).deriv]
  exact mul_pos (mul_pos (by norm_num) (pow_pos hr.1 3)) (by linarith [hr.2])

/-- 4/5 < r < 1 で dV/dr < 0 なので，V は 4/5 ≤ r ≤ 1 で減少する。 -/
theorem strictAntiOn_V :
    StrictAntiOn (fun r : ℝ ↦ 16 / 3 * (1 - r) * r ^ 4) (Icc (4 / 5) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_V r).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos (by linarith [hr.1]) 3))
    (by linarith [hr.1])

/-- 増減表より，0 < r < 1，r ≠ 4/5 のとき V は r = 4/5 のときの値より小さい。 -/
theorem V_lt {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hr : r ≠ 4 / 5) :
    16 / 3 * (1 - r) * r ^ 4 < 16 / 3 * (1 - 4 / 5) * (4 / 5) ^ 4 := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact strictMonoOn_V ⟨hr₀.le, h.le⟩ ⟨by norm_num, le_rfl⟩ h
  · exact strictAntiOn_V ⟨le_rfl, by norm_num⟩ ⟨h.le, hr₁.le⟩ h

/-- (4) 別解（微分）：a + r = 1 のとき，V を最大とするのは a = 1/5，r = 4/5 である。 -/
theorem part4 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (hsum : a + r = 1) :
    IsMaximizer a r ↔ a = 1 / 5 ∧ r = 4 / 5 := by
  obtain rfl : a = 1 - r := by linarith
  constructor
  · rintro ⟨f, g, hf, hg, hmax⟩
    rw [part3 _ r ha hr f g hf hg] at hmax
    have hr' : r = 4 / 5 := by
      by_contra hne
      have ha₀ : (0 : ℝ) < 1 - 4 / 5 := by norm_num
      have hr₀ : (0 : ℝ) < 4 / 5 := by norm_num
      exact absurd (V_lt hr (by linarith) hne) (not_lt.2 (hmax.2
        ⟨1 - 4 / 5, 4 / 5, _, _, ha₀, hr₀, by norm_num, isF_sqrt ha₀ hr₀.le, isG_sqrt ha₀ hr₀.le,
          part3 _ _ ha₀ hr₀ _ _ (isF_sqrt ha₀ hr₀.le) (isG_sqrt ha₀ hr₀.le)⟩))
    exact ⟨by rw [hr']; norm_num, hr'⟩
  · rintro ⟨-, rfl⟩
    refine ⟨_, _, isF_sqrt ha hr.le, isG_sqrt ha hr.le,
      ⟨_, _, _, _, ha, hr, hsum, isF_sqrt ha hr.le, isG_sqrt ha hr.le, rfl⟩, ?_⟩
    rintro v ⟨a', r', f', g', ha', hr', hs, hf', hg', rfl⟩
    obtain rfl : a' = 1 - r' := by linarith
    rw [part3 _ _ ha hr _ _ (isF_sqrt ha hr.le) (isG_sqrt ha hr.le),
      part3 _ _ ha' hr' _ _ hf' hg']
    rcases eq_or_ne r' (4 / 5) with rfl | hne
    · exact le_rfl
    · exact (V_lt hr' (by linarith) hne).le

end Alt.Derivative

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem03
