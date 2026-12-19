module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.Triangle

/-!
# 横浜国立大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Humanities.Problem03

open Affine MeasureTheory

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の式：f(x) = x² - x - 2。 -/
def f (x : ℝ) : ℝ := x ^ 2 - x - 2

/-- C 上の点 (t, f(t))。 -/
noncomputable def pt (t : ℝ) : Plane := !₂[t, f t]

/-- 点 R(r, s)。 -/
noncomputable def R (r s : ℝ) : Plane := !₂[r, s]

/-- 点 (t, f(t)) を通る C の接線：その点を通り，方向ベクトルが (1, f'(t)) の直線。 -/
noncomputable def tangent (t : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' (pt t) (ℝ ∙ !₂[1, deriv f t])

/-- 条件 (i)(ii)：p < q で，ℓ₁ = PR は Q での接線と平行，ℓ₂ = QR は P での接線と平行。 -/
def IsPQ (p q r s : ℝ) : Prop :=
  p < q ∧ line[ℝ, pt p, R r s] ∥ tangent q ∧ line[ℝ, pt q, R r s] ∥ tangent p

/-- 条件 (iii)：ℓ₁（直線 PR）と ℓ₂（直線 QR）は直交する。 -/
def IsPerp (p q r s : ℝ) : Prop :=
  line[ℝ, pt p, R r s].direction ⟂ line[ℝ, pt q, R r s].direction

/-- (3)–(5) の設定：R は C 上になく，P，Q，R は (i)(ii)(iii) を満たし，O，P，Q は一直線上にない。 -/
def Setting (p q r s : ℝ) : Prop :=
  s ≠ f r ∧ IsPQ p q r s ∧ IsPerp p q r s ∧ ¬ Collinear ℝ {(0 : Plane), pt p, pt q}

/-- (3) の対象：(3)–(5) の設定を満たす P，Q，R があるような r 全体。 -/
def rRange : Set ℝ := {r | ∃ p q s, Setting p q r s}

/-- △OPQ の面積 T。 -/
noncomputable def T (p q : ℝ) : ℝ := (volume (convexHull ℝ {(0 : Plane), pt p, pt q})).toReal

/-- (5) の T² を r の関数とみたもの：(1/8)(2r² - 2r + 1)(2r + 3)²（(4) の答えを代入）。 -/
noncomputable def g (r : ℝ) : ℝ := 1 / 8 * (2 * r ^ 2 - 2 * r + 1) * (2 * r + 3) ^ 2

open Set Filter Topology

/-- f'(t) = 2t - 1。 -/
theorem deriv_f (t : ℝ) : deriv f t = 2 * t - 1 := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x - 2) (2 * t - 1) t := by
    convert ((hasDerivAt_pow 2 t).sub (hasDerivAt_id t)).sub_const 2 using 1 <;> norm_num
  exact h.deriv

/-- ベクトル (a, b) の張る直線が (1, m) の張る直線と一致する ⟺ a ≠ 0 かつ b = ma。 -/
theorem span_eq_span_iff (a b m : ℝ) :
    (ℝ ∙ (!₂[a, b] : Plane)) = ℝ ∙ !₂[1, m] ↔ a ≠ 0 ∧ b = m * a := by
  constructor
  · intro h
    have h₁ : (!₂[1, m] : Plane) ∈ ℝ ∙ (!₂[a, b] : Plane) := by
      rw [h]; exact Submodule.mem_span_singleton_self _
    have h₂ : (!₂[a, b] : Plane) ∈ ℝ ∙ (!₂[1, m] : Plane) := by
      rw [← h]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h₁
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 h₂
    rw [NyushiMath.vec_smul_fin_two, NyushiMath.vec_eq_iff_fin_two] at hc hc'
    refine ⟨fun ha ↦ ?_, ?_⟩
    · rw [ha, mul_zero] at hc
      exact zero_ne_one hc.1
    · rw [← hc'.1, ← hc'.2]
      ring
  · rintro ⟨ha, hb⟩
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      rw [NyushiMath.vec_smul_fin_two, NyushiMath.vec_eq_iff_fin_two, hb]
      constructor <;> ring
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨a⁻¹, ?_⟩
      rw [NyushiMath.vec_smul_fin_two, NyushiMath.vec_eq_iff_fin_two, hb]
      constructor <;> field_simp

/-- 直線 XR（X(x, f(x))）が (t, f(t)) での接線と平行 ⟺ x ≠ r かつ f(x) - s = (2t - 1)(x - r)
（XR の傾きが f'(t)）。 -/
theorem parallel_tangent_iff (x t r s : ℝ) :
    line[ℝ, pt x, R r s] ∥ tangent t ↔ x ≠ r ∧ f x - s = (2 * t - 1) * (x - r) := by
  have hb : (line[ℝ, pt x, R r s] = ⊥ ↔ tangent t = ⊥) := by
    refine iff_of_false ?_ ?_
    · rw [affineSpan_eq_bot]
      simp
    · intro h
      have : pt t ∈ tangent t := AffineSubspace.self_mem_mk' _ _
      rw [h] at this
      exact AffineSubspace.notMem_bot ℝ _ _ this
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot, and_iff_left hb,
    direction_affineSpan, vectorSpan_pair, tangent, AffineSubspace.direction_mk', deriv_f,
    vsub_eq_sub, pt, R, NyushiMath.vec_sub_fin_two, span_eq_span_iff, sub_ne_zero]

/-- 条件 (i)(ii) の座標による言い換え：p < q，ℓ₁ の傾きが f'(q) = 2q - 1，ℓ₂ の傾きが
f'(p) = 2p - 1。 -/
theorem isPQ_iff (p q r s : ℝ) :
    IsPQ p q r s ↔ p < q ∧ (p ≠ r ∧ f p - s = (2 * q - 1) * (p - r)) ∧
      (q ≠ r ∧ f q - s = (2 * p - 1) * (q - r)) := by
  rw [IsPQ, parallel_tangent_iff, parallel_tangent_iff]

/-- 条件 (iii) の座標による言い換え：PR→ · QR→ = 0。 -/
theorem isPerp_iff (p q r s : ℝ) :
    IsPerp p q r s ↔ (p - r) * (q - r) + (f p - s) * (f q - s) = 0 := by
  rw [IsPerp, direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
    Submodule.isOrtho_span]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [vsub_eq_sub, vsub_eq_sub, pt, pt, R, NyushiMath.vec_sub_fin_two,
    NyushiMath.vec_sub_fin_two, NyushiMath.vec_inner_fin_two]

/-- (i)(ii) のとき，P，Q での接線の交点を A((p + q)/2, pq - (p + q)/2 - 2) とすると，四角形 PRQA は
平行四辺形で，R = P + Q - A（線分 PQ の中点は線分 AR の中点）。 -/
theorem r_eq_and_s_eq {p q r s : ℝ} (h : IsPQ p q r s) :
    r = p + q - (p + q) / 2 ∧ s = f p + f q - (p * q - (p + q) / 2 - 2) := by
  obtain ⟨hpq, ⟨-, h₁⟩, -, h₂⟩ := (isPQ_iff p q r s).1 h
  unfold f at h₁ h₂ ⊢
  have hsum : p + q = 2 * r := by
    have : (q - p) * (p + q - 2 * r) = 0 := by linear_combination h₂ - h₁
    have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hpq.ne')
    linarith
  refine ⟨by linarith, ?_⟩
  obtain rfl : r = (p + q) / 2 := by linarith
  linear_combination -1 * h₁

/-- (i)(ii) のとき，p + q = 2r，3pq = 4r² - r - 2 - s。 -/
theorem add_eq_and_mul_eq {p q r s : ℝ} (h : IsPQ p q r s) :
    p + q = 2 * r ∧ 3 * (p * q) = 4 * r ^ 2 - r - 2 - s := by
  obtain ⟨hr, hs⟩ := r_eq_and_s_eq h
  unfold f at hs
  have hsum : p + q = 2 * r := by linarith
  refine ⟨hsum, ?_⟩
  obtain rfl : r = (p + q) / 2 := by linarith
  rw [hs]
  ring

/-- (i)(ii) のとき，p，q は x² - 2rx + (4r² - r - 2 - s)/3 = 0 の2解で，
p = r - √((s - r² + r + 2)/3)，q = r + √((s - r² + r + 2)/3)。 -/
theorem eq_sqrt {p q r s : ℝ} (h : IsPQ p q r s) :
    p = r - √((s - r ^ 2 + r + 2) / 3) ∧ q = r + √((s - r ^ 2 + r + 2) / 3) := by
  obtain ⟨hs, hm⟩ := add_eq_and_mul_eq h
  have hpq := h.1
  obtain rfl : p = 2 * r - q := by linarith
  have hsq : (s - r ^ 2 + r + 2) / 3 = (q - r) ^ 2 := by linear_combination (1 / 3) * hm
  have hd : √((s - r ^ 2 + r + 2) / 3) = q - r := by
    rw [hsq, Real.sqrt_sq (by linarith)]
  constructor <;> linarith

/-- s > r² - r - 2 のとき，p = r - √((s - r² + r + 2)/3)，q = r + √((s - r² + r + 2)/3) は
(i)(ii) を満たす。 -/
theorem isPQ_sqrt {r s : ℝ} (h : r ^ 2 - r - 2 < s) :
    IsPQ (r - √((s - r ^ 2 + r + 2) / 3)) (r + √((s - r ^ 2 + r + 2) / 3)) r s := by
  set d := √((s - r ^ 2 + r + 2) / 3) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hd2 : d ^ 2 = (s - r ^ 2 + r + 2) / 3 := Real.sq_sqrt (by linarith)
  rw [isPQ_iff]
  unfold f
  refine ⟨by linarith, ⟨by linarith, by linear_combination 3 * hd2⟩, by linarith,
    by linear_combination 3 * hd2⟩

/-- (i)(ii) のとき，ℓ₁ ⊥ ℓ₂ ⟺ (2p - 1)(2q - 1) = -1（ℓ₁，ℓ₂ の傾き f'(q)，f'(p) の積が -1）。 -/
theorem isPerp_iff_of_isPQ {p q r s : ℝ} (h : IsPQ p q r s) :
    IsPerp p q r s ↔ (2 * p - 1) * (2 * q - 1) = -1 := by
  obtain ⟨-, ⟨hp, h₁⟩, hq, h₂⟩ := (isPQ_iff p q r s).1 h
  rw [isPerp_iff, h₁, h₂]
  have hne : (p - r) * (q - r) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hp) (sub_ne_zero.2 hq)
  constructor
  · intro h0
    have : (p - r) * (q - r) * ((2 * p - 1) * (2 * q - 1) + 1) = 0 := by
      linear_combination h0
    have := (mul_eq_zero.1 this).resolve_left hne
    linarith
  · intro h0
    linear_combination (p - r) * (q - r) * h0

/-- (i)(ii)(iii) のとき，p + q = 2r，pq = r - 1/2。 -/
theorem add_eq_and_mul_eq_of_perp {p q r s : ℝ} (h : IsPQ p q r s) (hperp : IsPerp p q r s) :
    p + q = 2 * r ∧ p * q = r - 1 / 2 := by
  obtain ⟨hs, -⟩ := add_eq_and_mul_eq h
  have h₂ := (isPerp_iff_of_isPQ h).1 hperp
  exact ⟨hs, by linear_combination (1 / 4) * h₂ + (1 / 2) * hs⟩

/-- p ≠ q のとき，O，P，Q が一直線上にある ⟺ pq = -2。 -/
theorem collinear_iff {p q : ℝ} (hpq : p ≠ q) :
    Collinear ℝ {(0 : Plane), pt p, pt q} ↔ p * q = -2 := by
  have key : p * f q - q * f p = (q - p) * (p * q + 2) := by unfold f; ring
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv (pt p) (by simp)
    obtain ⟨b, hb⟩ := hv (pt q) (by simp)
    have ha0 := congrArg (· 0) ha
    have ha1 := congrArg (· 1) ha
    have hb0 := congrArg (· 0) hb
    have hb1 := congrArg (· 1) hb
    simp only [pt, vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul] at ha0 ha1 hb0 hb1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at ha0 ha1 hb0 hb1
    have : (q - p) * (p * q + 2) = 0 := by
      rw [← key, ha1, hb1, ha0, hb0]
      ring
    have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hpq.symm)
    linarith
  · intro h
    have hp : p ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨pt p, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨q / p, ?_⟩
      have hf : p * f q = q * f p := by linear_combination key + (q - p) * h
      rw [vadd_eq_add, add_zero, pt, pt, NyushiMath.vec_smul_fin_two,
        NyushiMath.vec_eq_iff_fin_two]
      constructor
      · field_simp
      · field_simp
        linear_combination hf

/-- r ≠ -3/2 のとき，s = 4r² - 4r - 1/2 とし，p，q を (1) の式で定めると (3)–(5) の設定を
満たす。 -/
theorem setting_of {r : ℝ} (hr : r ≠ -3 / 2) :
    Setting (r - √((4 * r ^ 2 - 4 * r - 1 / 2 - r ^ 2 + r + 2) / 3))
      (r + √((4 * r ^ 2 - 4 * r - 1 / 2 - r ^ 2 + r + 2) / 3)) r (4 * r ^ 2 - 4 * r - 1 / 2) := by
  have hs : r ^ 2 - r - 2 < 4 * r ^ 2 - 4 * r - 1 / 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have hPQ := isPQ_sqrt hs
  set d := √((4 * r ^ 2 - 4 * r - 1 / 2 - r ^ 2 + r + 2) / 3) with hd
  have hd2 : d ^ 2 = (4 * r ^ 2 - 4 * r - 1 / 2 - r ^ 2 + r + 2) / 3 :=
    Real.sq_sqrt (by linarith)
  have hpq : (r - d) * (r + d) = r - 1 / 2 := by linear_combination -hd2
  refine ⟨?_, hPQ, ?_, ?_⟩
  · intro h
    unfold f at h
    linarith
  · rw [isPerp_iff_of_isPQ hPQ]
    linear_combination 4 * hpq
  · rw [collinear_iff hPQ.1.ne]
    intro h
    apply hr
    linarith

/-- (2)–(5) の設定を満たす p，q，r，s が存在する（たとえば r = 0，s = -1/2，p = -1/√2，
q = 1/√2）。 -/
theorem exists_setting : ∃ p q r s, Setting p q r s :=
  ⟨_, _, _, _, setting_of (r := 0) (by norm_num)⟩

/-- (1) R が C 上にないとき，(i)(ii) を満たす P，Q があるための条件は s > r² - r - 2 で，
そのとき p = r - √((s - r² + r + 2)/3)，q = r + √((s - r² + r + 2)/3)。 -/
theorem part1 (r s : ℝ) (_hR : s ≠ f r) :
    ((∃ p q, IsPQ p q r s) ↔ r ^ 2 - r - 2 < s) ∧
      ∀ p q, IsPQ p q r s →
        p = r - √((s - r ^ 2 + r + 2) / 3) ∧ q = r + √((s - r ^ 2 + r + 2) / 3) := by
  refine ⟨⟨fun ⟨p, q, h⟩ ↦ ?_, fun h ↦ ⟨_, _, isPQ_sqrt h⟩⟩, fun p q h ↦ eq_sqrt h⟩
  -- p < q より √((s - r² + r + 2)/3) > 0。
  have hpq := h.1
  obtain ⟨hp, hq⟩ := eq_sqrt h
  rw [hp, hq] at hpq
  have := Real.sqrt_pos.1 (by linarith : 0 < √((s - r ^ 2 + r + 2) / 3))
  linarith

/-- (2) (i)(ii)(iii) を満たすとき，s = 4r² - 4r - 1/2。 -/
theorem part2 {p q r s : ℝ} (_hR : s ≠ f r) (h : IsPQ p q r s) (hperp : IsPerp p q r s) :
    s = 4 * r ^ 2 - 4 * r - 1 / 2 := by
  obtain ⟨-, hm⟩ := add_eq_and_mul_eq h
  obtain ⟨-, hpq⟩ := add_eq_and_mul_eq_of_perp h hperp
  linear_combination hm - 3 * hpq

/-- (3) r の取りうる値の範囲は r < -3/2 または r > -3/2。 -/
theorem part3 : rRange = {r | r < -3 / 2 ∨ -3 / 2 < r} := by
  ext r
  simp only [rRange, Set.mem_ofPred_eq, lt_or_lt_iff_ne]
  constructor
  · -- r = -3/2 なら pq = r - 1/2 = -2 で，O，P，Q は一直線上にある。
    rintro ⟨p, q, s, -, hPQ, hperp, hcol⟩ rfl
    obtain ⟨-, hpq⟩ := add_eq_and_mul_eq_of_perp hPQ hperp
    exact hcol ((collinear_iff hPQ.1.ne).2 (by linarith))
  · intro hr
    exact ⟨_, _, _, setting_of hr⟩

/-- 三角形の面積公式：△OPQ の面積は T = ½|p f(q) - q f(p)|。 -/
theorem T_eq (p q : ℝ) : T p q = |p * f q - q * f p| / 2 := by
  have h := NyushiMath.volume_convexHull_triangle_toLp_fin_two 0 (p, f p) (q, f q)
  have h0 : (!₂[(0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2] : Plane) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [h0] at h
  rw [T, pt, pt, ← h, NyushiMath.area_triangle_origin]

/-- (4) T² = (1/8)(2r² - 2r + 1)(2r + 3)²。 -/
theorem part4 {p q r s : ℝ} (h : Setting p q r s) :
    T p q ^ 2 = 1 / 8 * (2 * r ^ 2 - 2 * r + 1) * (2 * r + 3) ^ 2 := by
  obtain ⟨-, hPQ, hperp, -⟩ := h
  obtain ⟨hs, hpq⟩ := add_eq_and_mul_eq_of_perp hPQ hperp
  -- T² = ¼(p f(q) - q f(p))² = (¼(p + q)² - pq)(pq + 2)²。
  have key : (p * f q - q * f p) ^ 2 = ((p + q) ^ 2 - 4 * (p * q)) * (p * q + 2) ^ 2 := by
    unfold f
    ring
  rw [T_eq, div_pow, sq_abs, key, hs, hpq]
  ring

/-- (3) の範囲は r ≠ -3/2。 -/
theorem rRange_eq : rRange = {-3 / 2}ᶜ := by
  rw [part3]
  ext r
  simp [lt_or_lt_iff_ne]

/-- g'(r) = (2r² - 1/4)(2r + 3)。 -/
theorem hasDerivAt_g (r : ℝ) : HasDerivAt g ((2 * r ^ 2 - 1 / 4) * (2 * r + 3)) r := by
  have h₁ : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 - 2 * x + 1) (4 * r - 2) r := by
    convert (((hasDerivAt_pow 2 r).const_mul 2).sub ((hasDerivAt_id r).const_mul 2)).add_const 1
      using 1 <;> norm_num
    ring
  have h₂ : HasDerivAt (fun x : ℝ ↦ (2 * x + 3) ^ 2) (4 * (2 * r + 3)) r := by
    convert (((hasDerivAt_id r).const_mul 2).add_const 3).pow 2 using 1
    · funext x
      simp
    · simp
      ring
  convert (h₁.const_mul (1 / 8)).mul h₂ using 1
  · funext x
    simp only [g, Pi.mul_apply]
  · ring

/-- g は連続。 -/
theorem continuous_g : Continuous g := by
  unfold g
  fun_prop

/-- √2/4 の2乗は 1/8。 -/
theorem sq_sqrt_two_div_four : (√2 / 4) ^ 2 = 1 / 8 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- 増減表：r ≦ -3/2 で g は減少。 -/
theorem strictAntiOn_g_Iic : StrictAntiOn g (Iic (-3 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Iic, mem_Iio] at hx
  rw [(hasDerivAt_g x).deriv]
  exact mul_neg_of_pos_of_neg (by nlinarith) (by linarith)

/-- 増減表：-3/2 ≦ r ≦ -√2/4 で g は増加。 -/
theorem strictMonoOn_g_Icc₁ : StrictMonoOn g (Icc (-3 / 2) (-(√2 / 4))) := by
  have ha := sq_sqrt_two_div_four
  have ha0 : 0 < √2 / 4 := by positivity
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(hasDerivAt_g x).deriv]
  exact mul_pos (by nlinarith) (by linarith)

/-- 増減表：-√2/4 ≦ r ≦ √2/4 で g は減少。 -/
theorem strictAntiOn_g_Icc₂ : StrictAntiOn g (Icc (-(√2 / 4)) (√2 / 4)) := by
  have ha := sq_sqrt_two_div_four
  have ha0 : 0 < √2 / 4 := by positivity
  have ha1 : √2 / 4 < 3 / 2 := by nlinarith
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(hasDerivAt_g x).deriv]
  exact mul_neg_of_neg_of_pos (by nlinarith) (by linarith)

/-- 増減表：r ≧ √2/4 で g は増加。 -/
theorem strictMonoOn_g_Ici : StrictMonoOn g (Ici (√2 / 4)) := by
  have ha := sq_sqrt_two_div_four
  have ha0 : 0 < √2 / 4 := by positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_g.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hasDerivAt_g x).deriv]
  exact mul_pos (by nlinarith) (by linarith)

/-- (5) 定義域を (3) の範囲とするとき，T² が極大となる r は r = -1/(2√2) だけ。 -/
theorem part5 : {r ∈ rRange | IsLocalMaxOn g rRange r} = {-1 / (2 * √2)} := by
  have ha : -1 / (2 * √2) = -(√2 / 4) := by
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have ha0 : 0 < √2 / 4 := by positivity
  have ha1 : √2 / 4 < 3 / 2 := by nlinarith [sq_sqrt_two_div_four]
  rw [ha, rRange_eq]
  ext r
  simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hr, hmax⟩
    have hmax := hmax.isLocalMax (isOpen_compl_singleton.mem_nhds hr)
    by_contra hne
    rcases lt_trichotomy r (-3 / 2) with h | h | h
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn (a := r - 1) (b := -3 / 2)
        ⟨by linarith, h⟩ (strictAntiOn_g_Iic.mono Icc_subset_Iic_self) hmax
    · exact hr h
    rcases lt_trichotomy r (-(√2 / 4)) with h' | h' | h'
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn ⟨h, h'⟩ strictMonoOn_g_Icc₁ hmax
    · exact hne h'
    rcases lt_trichotomy r (√2 / 4) with h'' | rfl | h''
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h', h''⟩ strictAntiOn_g_Icc₂ hmax
    · -- r = √2/4 では右側で g は増加する（極小）。
      refine NyushiMath.not_isLocalMax_of_right ?_ hmax
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact strictMonoOn_g_Ici (mem_Ici.2 le_rfl) (mem_Ici.2 (le_of_lt hy)) hy
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn (a := √2 / 4) (b := r + 1)
        ⟨h'', by linarith⟩ (strictMonoOn_g_Ici.mono Icc_subset_Ici_self) hmax
  · -- 増減表より r = -√2/4 で極大。
    rintro rfl
    refine ⟨by linarith, IsLocalMax.isLocalMaxOn ?_ _⟩
    filter_upwards [Ioo_mem_nhds (by linarith : (-3 / 2 : ℝ) < -(√2 / 4))
      (by linarith : -(√2 / 4) < √2 / 4)] with y hy
    rcases le_total y (-(√2 / 4)) with hy' | hy'
    · exact strictMonoOn_g_Icc₁.monotoneOn ⟨hy.1.le, hy'⟩ ⟨by linarith, le_rfl⟩ hy'
    · exact strictAntiOn_g_Icc₂.antitoneOn ⟨by linarith, by linarith⟩ ⟨hy', hy.2.le⟩ hy'

end NyushiMath.YNU.Y2025.Humanities.Problem03
