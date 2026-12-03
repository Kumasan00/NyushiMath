module

public import Mathlib
import NyushiMath.Lib.Integral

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

/-- 0 ≤ θ ≤ π/2 のとき，x = r sin φ と置換して ∫_{-r sin θ}^{r sin θ} √(r² - x²) dx =
r²(θ + sin θ cos θ)。 -/
theorem integral_sqrt_sq_sub_sq {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 (π / 2)) :
    ∫ x in -(r * sin θ)..r * sin θ, √(r ^ 2 - x ^ 2) = r ^ 2 * (θ + sin θ * cos θ) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := -θ) (b := θ)
    (f := fun φ ↦ r * sin φ) (f' := fun φ ↦ r * cos φ) (g := fun x ↦ √(r ^ 2 - x ^ 2))
    (fun φ _ ↦ (hasDerivAt_sin φ).const_mul r) (by fun_prop) (by fun_prop)
  simp only [sin_neg, mul_neg] at h
  rw [← h]
  have hc : ∀ φ ∈ uIcc (-θ) θ,
      ((fun x ↦ √(r ^ 2 - x ^ 2)) ∘ fun φ ↦ r * sin φ) φ * (r * cos φ) = r ^ 2 * cos φ ^ 2 := by
    intro φ hφ
    rw [uIcc_of_le (by linarith [hθ.1])] at hφ
    have hcos : 0 ≤ cos φ :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, hθ.2], by linarith [hφ.2, hθ.2]⟩
    have : r ^ 2 - (r * sin φ) ^ 2 = (r * cos φ) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq φ]
    simp only [Function.comp_apply]
    rw [this, Real.sqrt_sq (mul_nonneg hr hcos)]
    ring
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [cos_neg, sin_neg]
  ring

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
      integral_sqrt_sq_sub_sq hr.le ⟨hθ.1.le, hθ.2⟩, intervalIntegral.integral_const, hc]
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

/-- (3) V = (16/3)ar⁴。 -/
theorem part3 (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (f g : ℝ → ℝ)
    (hf : IsF a r f) (hg : IsG a r g) :
    V r f g = 16 / 3 * a * r ^ 4 := by
  rw [V, swept_eq ha hr.le hf hg, volume_swept ha hr.le, ENNReal.toReal_ofReal (by positivity)]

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

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem03
