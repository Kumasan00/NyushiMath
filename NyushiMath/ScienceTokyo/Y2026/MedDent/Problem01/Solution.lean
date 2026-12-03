module

public import Mathlib
import NyushiMath.Lib.Volume

/-!
# 東京科学大学 2026年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/MedDent/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.MedDent.Problem01

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(a, 0, 0)。 -/
def A (a : ℝ) : Space := !₂[a, 0, 0]

/-- 点 B(a, a, 0)。 -/
def B (a : ℝ) : Space := !₂[a, a, 0]

/-- 点 C(0, a, 0)。 -/
def C (a : ℝ) : Space := !₂[0, a, 0]

/-- 点 O'(0, 0, h)。 -/
def O' (h : ℝ) : Space := !₂[0, 0, h]

/-- 点 A'(b, 0, h)。 -/
def A' (b h : ℝ) : Space := !₂[b, 0, h]

/-- 点 B'(b, b, h)。 -/
def B' (b h : ℝ) : Space := !₂[b, b, h]

/-- 点 C'(0, b, h)。 -/
def C' (b h : ℝ) : Space := !₂[0, b, h]

/-- 8 点 O, A, B, C, O', A', B', C' を頂点とする多面体（8 点の凸包）の体積 V。 -/
noncomputable def V (a b h : ℝ) : ℝ :=
  (volume (convexHull ℝ
    ({O, A a, B a, C a, O' h, A' b h, B' b h, C' b h} : Set Space))).toReal

/-- 条件：a, b, h は正の実数で a ≤ b，OA + AA' = 1。 -/
def Cond (a b h : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < h ∧ a ≤ b ∧ dist O (A a) + dist (A a) (A' b h) = 1

/-- (2)(3) の条件：b - a = k AA'（(2) は k = 1/2）。 -/
def Slant (k a b h : ℝ) : Prop := b - a = k * dist (A a) (A' b h)

/-- 多面体は，0 ≤ z ≤ h で，高さ z の断面が正方形 0 ≤ x, y ≤ a + (b - a)z/h となる立体
（分母を払って書く）。 -/
theorem convexHull_eq {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    convexHull ℝ ({O, A a, B a, C a, O' h, A' b h, B' b h, C' b h} : Set Space) =
      {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ 0 ≤ p 0 ∧ h * p 0 ≤ a * h + (b - a) * p 2 ∧
        0 ≤ p 1 ∧ h * p 1 ≤ a * h + (b - a) * p 2} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Fin.isValue, O, A, B, C, O', A', B', C', Set.mem_ofPred_eq, Matrix.cons_val,
          Std.le_refl, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, true_and,
          and_self] <;> and_intros <;> nlinarith
    · rintro x ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ y ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ s t hs ht hst
      obtain rfl : t = 1 - s := by linarith
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, ?_, by positivity, ?_, by positivity, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left hx2 hs, mul_le_mul_of_nonneg_left hy2 ht]
      · nlinarith [mul_le_mul_of_nonneg_left hx4 hs, mul_le_mul_of_nonneg_left hy4 ht]
      · nlinarith [mul_le_mul_of_nonneg_left hx6 hs, mul_le_mul_of_nonneg_left hy6 ht]
  · rintro p ⟨h1, h2, h3, h4, h5, h6⟩
    set H := convexHull ℝ ({O, A a, B a, C a, O' h, A' b h, B' b h, C' b h} : Set Space)
    have hmem : ∀ q ∈ ({O, A a, B a, C a, O' h, A' b h, B' b h, C' b h} : Set Space), q ∈ H :=
      fun q hq ↦ subset_convexHull ℝ _ hq
    have hcomb : ∀ x ∈ H, ∀ y ∈ H, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • x + t • y ∈ H :=
      fun x hx y hy t h0 h1 ↦ convex_convexHull ℝ _ hx hy (by linarith) h0 (by ring)
    obtain ⟨s, hs⟩ : ∃ s, s = p 2 / h := ⟨_, rfl⟩
    have hs' : s * h = p 2 := by rw [hs]; field_simp
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one hh]; exact h2
    obtain ⟨c, hc⟩ : ∃ c, c = a + (b - a) * s := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; nlinarith
    have hpc0 : p 0 ≤ c := by
      rw [hc]; nlinarith
    have hpc1 : p 1 ≤ c := by
      rw [hc]; nlinarith
    obtain ⟨u, hu⟩ : ∃ u, u = p 0 / c := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = p 1 / c := ⟨_, rfl⟩
    have hu' : u * c = p 0 := by rw [hu]; field_simp
    have hv' : v * c = p 1 := by rw [hv]; field_simp
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hv0 : 0 ≤ v := by rw [hv]; positivity
    have hu1 : u ≤ 1 := by rw [hu, div_le_one hc0]; exact hpc0
    have hv1 : v ≤ 1 := by rw [hv, div_le_one hc0]; exact hpc1
    have key : p = (1 - s) • ((1 - v) • ((1 - u) • O + u • A a) + v • ((1 - u) • C a + u • B a)) +
        s • ((1 - v) • ((1 - u) • O' h + u • A' b h) + v • ((1 - u) • C' b h + u • B' b h)) := by
      ext i
      fin_cases i <;> simp [O, A, B, C, O', A', B', C']
      · linear_combination -hu' + u * hc
      · linear_combination -hv' + v * hc
      · linear_combination -hs'
    rw [key]
    refine hcomb _ (hcomb _ (hcomb _ ?_ _ ?_ _ hu0 hu1) _ (hcomb _ ?_ _ ?_ _ hu0 hu1) _ hv0 hv1) _
      (hcomb _ (hcomb _ ?_ _ ?_ _ hu0 hu1) _ (hcomb _ ?_ _ ?_ _ hu0 hu1) _ hv0 hv1) _ hs0 hs1 <;>
      exact hmem _ (by simp)

/-- 座標の並べ替え (z, x, y) ↦ (x, y, z) は体積を変えない。 -/
theorem volume_preimage_coord (S : Set Space) :
    volume ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.2.1, q.2.2, q.1] : Space)) ⁻¹' S) = volume S := by
  let e : ℝ × ℝ × ℝ ≃ᵐ Space :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he : MeasurePreserving e := by
    refine ((PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm)).comp ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have hfun : (e : ℝ × ℝ × ℝ → Space) = fun q ↦ !₂[q.2.1, q.2.2, q.1] := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact he.measure_preimage_equiv S

/-- 断面積の積分：∫_0^h (a + (b - a)z/h)² dz = h(a² + ab + b²)/3。 -/
theorem integral_square {a b h : ℝ} (hh : 0 < h) :
    ∫ z in (0 : ℝ)..h, ((a * h + (b - a) * z) / h) ^ 2 = h * (a ^ 2 + a * b + b ^ 2) / 3 := by
  have hderiv : ∀ z : ℝ, HasDerivAt
      (fun z ↦ a ^ 2 * z + a * (b - a) / h * z ^ 2 + (b - a) ^ 2 / (3 * h ^ 2) * z ^ 3)
      (((a * h + (b - a) * z) / h) ^ 2) z := by
    intro z
    have := (((hasDerivAt_id z).const_mul (a ^ 2)).add
      ((hasDerivAt_pow 2 z).const_mul (a * (b - a) / h))).add
      ((hasDerivAt_pow 3 z).const_mul ((b - a) ^ 2 / (3 * h ^ 2)))
    convert this using 1
    · funext y
      simp only [Pi.add_apply, id]
    · simp only [Nat.cast_ofNat, mul_one]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  field_simp
  ring

/-- 角錐台の体積：V = h(a² + ab + b²)/3。 -/
theorem V_eq {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    V a b h = h * (a ^ 2 + a * b + b ^ 2) / 3 := by
  set S : Set (ℝ × ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ h ∧ 0 ≤ q.2.1 ∧
    h * q.2.1 ≤ a * h + (b - a) * q.1 ∧ 0 ≤ q.2.2 ∧ h * q.2.2 ≤ a * h + (b - a) * q.1} with hSdef
  have hpre : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.2.1, q.2.2, q.1] : Space)) ⁻¹'
      {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ 0 ≤ p 0 ∧ h * p 0 ≤ a * h + (b - a) * p 2 ∧
        0 ≤ p 1 ∧ h * p 1 ≤ a * h + (b - a) * p 2} = S := by
    ext q
    simp [S]
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_and]
    refine .inter (measurableSet_le (by fun_prop) (by fun_prop)) (.inter
      (measurableSet_le (by fun_prop) (by fun_prop)) (.inter
      (measurableSet_le (by fun_prop) (by fun_prop)) (.inter
      (measurableSet_le (by fun_prop) (by fun_prop)) (.inter
      (measurableSet_le (by fun_prop) (by fun_prop))
      (measurableSet_le (by fun_prop) (by fun_prop))))))
  have hSb : Bornology.IsBounded S := by
    refine (Metric.isBounded_Icc ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (h, b, b)).subset ?_
    rintro q ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [Set.mem_Icc, Prod.le_def]
    refine ⟨⟨h1, h3, h5⟩, h2, ?_, ?_⟩ <;> nlinarith
  have hSx : ∀ q ∈ S, q.1 ∈ Set.Icc 0 h := fun q hq ↦ ⟨hq.1, hq.2.1⟩
  have hslice : ∀ z ∈ Set.uIcc 0 h,
      (volume {w : ℝ × ℝ | (z, w) ∈ S}).toReal = ((a * h + (b - a) * z) / h) ^ 2 := by
    intro z hz
    rw [Set.uIcc_of_le hh.le] at hz
    have hc : 0 ≤ (a * h + (b - a) * z) / h := by
      apply div_nonneg _ hh.le
      nlinarith [hz.1]
    have hset : {w : ℝ × ℝ | (z, w) ∈ S} =
        Set.Icc 0 ((a * h + (b - a) * z) / h) ×ˢ Set.Icc 0 ((a * h + (b - a) * z) / h) := by
      ext w
      simp only [S, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, le_div_iff₀ hh]
      constructor
      · rintro ⟨-, -, h3, h4, h5, h6⟩
        exact ⟨⟨h3, by linarith⟩, h5, by linarith⟩
      · rintro ⟨⟨h3, h4⟩, h5, h6⟩
        exact ⟨hz.1, hz.2, h3, by linarith, h5, by linarith⟩
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, sq]
  unfold V
  rw [convexHull_eq ha hab hh, ← volume_preimage_coord, hpre,
    NyushiMath.volume_eq_integral_slice hS hSb hh.le hSx, intervalIntegral.integral_congr hslice,
    integral_square hh]

/-- OA = a。 -/
theorem dist_O_A {a : ℝ} (ha : 0 ≤ a) : dist O (A a) = a := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, O, A, Real.sqrt_sq ha]

/-- AA' = √((b - a)² + h²)。 -/
theorem dist_A_A' (a b h : ℝ) : dist (A a) (A' b h) = √((b - a) ^ 2 + h ^ 2) := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, A, A']
  congr 1
  simp [Real.dist_eq, sq_abs]
  ring

/-- OA + AA' = 1，b - a = k AA'（k ≥ 0）のとき，AA' = 1 - a より a < 1，k < 1 であり，
b = a + k(1 - a)，h = (1 - a)√(1 - k²)。 -/
theorem of_cond_slant {k a b h : ℝ} (hk : 0 ≤ k) (hc : Cond a b h) (hs : Slant k a b h) :
    a < 1 ∧ k < 1 ∧ b = a + k * (1 - a) ∧ h = (1 - a) * √(1 - k ^ 2) := by
  obtain ⟨ha, hb, hh, hab, hsum⟩ := hc
  unfold Slant at hs
  rw [dist_O_A ha.le] at hsum
  rw [dist_A_A'] at hsum hs
  have hL : √((b - a) ^ 2 + h ^ 2) = 1 - a := by linarith
  have hL2 : (b - a) ^ 2 + h ^ 2 = (1 - a) ^ 2 := by
    rw [← hL, Real.sq_sqrt (by positivity)]
  have hLpos : 0 < √((b - a) ^ 2 + h ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ha1 : a < 1 := by linarith
  rw [hL] at hs
  have hh2 : h ^ 2 = (1 - a) ^ 2 * (1 - k ^ 2) := by rw [hs] at hL2; linear_combination hL2
  have hk1 : k < 1 := by
    by_contra hk1
    replace hk1 := not_lt.1 hk1
    have : (1 - a) ^ 2 * (1 - k ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)
    nlinarith
  refine ⟨ha1, hk1, by linarith, ?_⟩
  have hk2 : 0 ≤ 1 - k ^ 2 := by nlinarith
  rw [← pow_left_inj₀ hh.le (by have := Real.sqrt_nonneg (1 - k ^ 2); nlinarith) two_ne_zero,
    hh2, mul_pow, Real.sq_sqrt hk2]

/-- 逆に 0 < a < 1，0 ≤ k < 1 のとき，b = a + k(1 - a)，h = (1 - a)√(1 - k²) は
OA + AA' = 1，b - a = k AA' を満たす。 -/
theorem cond_slant_of {k a : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    Cond a (a + k * (1 - a)) ((1 - a) * √(1 - k ^ 2)) ∧
      Slant k a (a + k * (1 - a)) ((1 - a) * √(1 - k ^ 2)) := by
  have hk2 : 0 < 1 - k ^ 2 := by nlinarith
  have hL : dist (A a) (A' (a + k * (1 - a)) ((1 - a) * √(1 - k ^ 2))) = 1 - a := by
    rw [dist_A_A']
    have : (a + k * (1 - a) - a) ^ 2 + ((1 - a) * √(1 - k ^ 2)) ^ 2 = (1 - a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk2.le]
      ring
    rw [this, Real.sqrt_sq (by linarith)]
  refine ⟨⟨ha0, by nlinarith, mul_pos (by linarith) (Real.sqrt_pos.2 hk2), by nlinarith, ?_⟩, ?_⟩
  · rw [dist_O_A ha0.le, hL]
    ring
  · unfold Slant
    rw [hL]
    ring

/-- b = a + k(1 - a)，h = (1 - a)√(1 - k²) のとき，V = √(1 - k²)/3・(1 - a)(a² + ab + b²)。 -/
theorem V_slant {k a : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    V a (a + k * (1 - a)) ((1 - a) * √(1 - k ^ 2)) =
      √(1 - k ^ 2) / 3 * ((1 - a) * (a ^ 2 + a * (a + k * (1 - a)) + (a + k * (1 - a)) ^ 2)) := by
  have hk2 : 0 < 1 - k ^ 2 := by nlinarith
  rw [V_eq ha0 (by nlinarith) (mul_pos (by linarith) (Real.sqrt_pos.2 hk2))]
  ring

/-- (1) a = b のとき，V = a²(1 - a) で，0 < a < 1 において a²(1 - a) ≤ 4/27（等号は a = 2/3）。 -/
theorem cube_le {a : ℝ} (ha : 0 < a) : a ^ 2 * (1 - a) ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (a - 2 / 3)) (by linarith : (0 : ℝ) ≤ a + 1 / 3)]

/-- (1) a = b のとき，V の最大値は 4/27。 -/
theorem part1 : IsGreatest {v | ∃ a b h, Cond a b h ∧ a = b ∧ V a b h = v} (4 / 27) := by
  constructor
  · have h0 : (0 : ℝ) ≤ 0 := le_refl 0
    obtain ⟨hc, -⟩ := cond_slant_of h0 (by norm_num) (by norm_num : (0 : ℝ) < 2 / 3)
      (by norm_num)
    refine ⟨2 / 3, _, _, hc, by ring, ?_⟩
    rw [V_slant h0 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rintro v ⟨a, b, h, hc, rfl, rfl⟩
    have hs : Slant 0 a a h := by simp [Slant]
    obtain ⟨ha1, -, hb, rfl⟩ := of_cond_slant le_rfl hc hs
    have ha0 := hc.1
    have hb' : a + 0 * (1 - a) = a := by ring
    have := V_slant (le_refl (0 : ℝ)) (by norm_num) ha0 ha1
    rw [hb'] at this
    rw [this]
    norm_num
    nlinarith [cube_le ha0]

/-- (2) の対象：b - a = AA'/2 のもとで a, b, h を動かしたときの V の値全体。 -/
def values2 : Set ℝ := {v | ∃ a b h, Cond a b h ∧ Slant (1 / 2) a b h ∧ V a b h = v}

/-- (2) の対象：b - a = AA'/2 のもとで，a のとき V が最大となる。 -/
def IsMaximizer2 (a : ℝ) : Prop :=
  ∃ b h, Cond a b h ∧ Slant (1 / 2) a b h ∧ IsGreatest values2 (V a b h)

/-- (2) b - a = AA'/2 のとき，V = √3/24・g(a)，g(a) = (1 - a)(7a² + 4a + 1)。 -/
theorem V_half {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    V a (a + 1 / 2 * (1 - a)) ((1 - a) * √(1 - (1 / 2) ^ 2)) =
      √3 / 24 * ((1 - a) * (7 * a ^ 2 + 4 * a + 1)) := by
  rw [V_slant (by norm_num) (by norm_num) ha0 ha1,
    show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

/-- (2) g(a) = (1 - a)(7a² + 4a + 1) は g'(a) = -3(7a² - 2a - 1) で，
a₀ = (1 + 2√2)/7 として g(a₀) - g(a) = 7(a - a₀)²(a - (1 - 4√2)/7)。 -/
theorem g_sub (a : ℝ) :
    (1 - (1 + 2 * √2) / 7) * (7 * ((1 + 2 * √2) / 7) ^ 2 + 4 * ((1 + 2 * √2) / 7) + 1) -
        (1 - a) * (7 * a ^ 2 + 4 * a + 1) =
      7 * (a - (1 + 2 * √2) / 7) ^ 2 * (a - (1 - 4 * √2) / 7) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 12 / 7 * (a - (1 + 2 * √2) / 7) * hs

/-- (2) a > 0 では a - (1 - 4√2)/7 > 0 なので，g(a) ≤ g(a₀) で，等号は a = a₀ のときに限る。 -/
theorem g_le {a : ℝ} (ha : 0 < a) :
    (1 - a) * (7 * a ^ 2 + 4 * a + 1) ≤
        (1 - (1 + 2 * √2) / 7) * (7 * ((1 + 2 * √2) / 7) ^ 2 + 4 * ((1 + 2 * √2) / 7) + 1) ∧
      ((1 - (1 + 2 * √2) / 7) * (7 * ((1 + 2 * √2) / 7) ^ 2 + 4 * ((1 + 2 * √2) / 7) + 1) ≤
        (1 - a) * (7 * a ^ 2 + 4 * a + 1) → a = (1 + 2 * √2) / 7) := by
  have hs : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr : 0 < a - (1 - 4 * √2) / 7 := by linarith
  have hid := g_sub a
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg (a - (1 + 2 * √2) / 7)) hr.le], fun hle ↦ ?_⟩
  by_contra hne
  have hpos : 0 < (a - (1 + 2 * √2) / 7) ^ 2 := 
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  nlinarith [mul_pos hpos hr]

/-- (2) b - a = AA'/2 のとき，V が最大となる a の値は (1 + 2√2)/7。 -/
theorem part2 (a : ℝ) : IsMaximizer2 a ↔ a = (1 + 2 * √2) / 7 := by
  have hs : √2 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hk0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hk1 : (1 / 2 : ℝ) < 1 := by norm_num
  have ha₀0 : 0 < (1 + 2 * √2) / 7 := by positivity
  have ha₀1 : (1 + 2 * √2) / 7 < 1 := by linarith
  have hc3 : 0 < √3 / 24 := by positivity
  obtain ⟨hc₀, hs₀⟩ := cond_slant_of hk0 hk1 ha₀0 ha₀1
  have hbound : ∀ v ∈ values2, v ≤ V ((1 + 2 * √2) / 7)
      ((1 + 2 * √2) / 7 + 1 / 2 * (1 - (1 + 2 * √2) / 7))
      ((1 - (1 + 2 * √2) / 7) * √(1 - (1 / 2) ^ 2)) := by
    rintro v ⟨a', b', h', hc', hs', rfl⟩
    obtain ⟨ha1', -, rfl, rfl⟩ := of_cond_slant hk0 hc' hs'
    rw [V_half hc'.1 ha1', V_half ha₀0 ha₀1]
    exact mul_le_mul_of_nonneg_left (g_le hc'.1).1 hc3.le
  constructor
  · rintro ⟨b, h, hc, hs', hgr⟩
    obtain ⟨ha1, -, rfl, rfl⟩ := of_cond_slant hk0 hc hs'
    have hle := hgr.2 ⟨_, _, _, hc₀, hs₀, rfl⟩
    rw [V_half ha₀0 ha₀1, V_half hc.1 ha1] at hle
    exact (g_le hc.1).2 (le_of_mul_le_mul_left hle hc3)
  · rintro rfl
    exact ⟨_, _, hc₀, hs₀, ⟨_, _, _, hc₀, hs₀, rfl⟩, hbound⟩

/-- (3) b = a + k(1 - a) とし G(a) = (1 - a)(a² + ab + b²) とおくと，0 ≤ k < 1 のとき
G((1 - k)/3) - G(0) = (1 - k)²(6 + 15k + 5k² + k³)/27 > 0。 -/
theorem G_gt {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    k ^ 2 < (1 - (1 - k) / 3) * (((1 - k) / 3) ^ 2 +
      (1 - k) / 3 * ((1 - k) / 3 + k * (1 - (1 - k) / 3)) +
        ((1 - k) / 3 + k * (1 - (1 - k) / 3)) ^ 2) := by
  have hm : 0 < (1 - k) ^ 2 := by nlinarith
  have hp : 0 < 6 + 15 * k + 5 * k ^ 2 + k ^ 3 := by positivity
  nlinarith [mul_pos hm hp]

/-- (3) k ≥ 0 を定数とし b - a = k AA' のとき，a が 0 < a < 1 で変化すると V は最大値を持つ。 -/
theorem part3 (k : ℝ) (hk : 0 ≤ k) (hex : ∃ a b h, Cond a b h ∧ Slant k a b h) :
    ∃ M, IsGreatest
      {v | ∃ a' b' h', a' ∈ Set.Ioo 0 1 ∧ Cond a' b' h' ∧ Slant k a' b' h' ∧ V a' b' h' = v} M := by
  obtain ⟨a₁, b₁, h₁, hc₁, hs₁⟩ := hex
  obtain ⟨-, hk1, -, -⟩ := of_cond_slant hk hc₁ hs₁
  set G : ℝ → ℝ := fun a ↦ (1 - a) * (a ^ 2 + a * (a + k * (1 - a)) + (a + k * (1 - a)) ^ 2)
    with hG
  have hGc : Continuous G := by rw [hG]; fun_prop
  obtain ⟨a₀, ha₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) hGc.continuousOn
  have hgt : k ^ 2 < G ((1 - k) / 3) := G_gt hk hk1
  have hle : G ((1 - k) / 3) ≤ G a₀ :=
    hmax ⟨by linarith, by linarith⟩
  have h0 : a₀ ≠ 0 := by
    rintro rfl
    simp only [hG] at hle hgt
    norm_num at hle
    nlinarith
  have h1 : a₀ ≠ 1 := by
    rintro rfl
    simp only [hG] at hle hgt
    norm_num at hle
    nlinarith
  have ha₀' : a₀ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne ha₀.1 (Ne.symm h0), lt_of_le_of_ne ha₀.2 h1⟩
  obtain ⟨hc, hs⟩ := cond_slant_of hk hk1 ha₀'.1 ha₀'.2
  refine ⟨_, ⟨a₀, _, _, ha₀', hc, hs, rfl⟩, ?_⟩
  rintro v ⟨a', b', h', ha', hc', hs', rfl⟩
  obtain ⟨-, -, rfl, rfl⟩ := of_cond_slant hk hc' hs'
  rw [V_slant hk hk1 ha'.1 ha'.2, V_slant hk hk1 ha₀'.1 ha₀'.2]
  exact mul_le_mul_of_nonneg_left (hmax ⟨ha'.1.le, ha'.2.le⟩) (by positivity)

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem01
