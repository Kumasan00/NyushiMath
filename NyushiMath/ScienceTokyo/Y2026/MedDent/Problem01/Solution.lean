module

public import Mathlib
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Tetrahedron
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

/-- 断面積の積分：∫_0^h (a + (b - a)z/h)² dz = h(a² + ab + b²)/3。 -/
theorem integral_square {a b h : ℝ} (hh : 0 < h) :
    ∫ z in (0 : ℝ)..h, ((a * h + (b - a) * z) / h) ^ 2 = h * (a ^ 2 + a * b + b ^ 2) / 3 := by
  have hf : (fun z : ℝ ↦ ((a * h + (b - a) * z) / h) ^ 2) =
      fun z ↦ a ^ 2 + 2 * a * (b - a) / h * z + (b - a) ^ 2 / h ^ 2 * z ^ 2 := by
    funext z
    field_simp
    ring
  rw [hf, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id]
  · simp
    field_simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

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
  rw [convexHull_eq ha hab hh, ← NyushiMath.volume_preimage_toLp_fin_three_rotate, hpre,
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

/-- (3) k = 0 のときは a = b なので，(1) より V は最大値 4/27 を持つ。 -/
theorem isGreatest_zero : IsGreatest
    {v | ∃ a' b' h', a' ∈ Set.Ioo 0 1 ∧ Cond a' b' h' ∧ Slant 0 a' b' h' ∧ V a' b' h' = v}
      (4 / 27) := by
  convert part1 using 1
  ext v
  constructor
  · rintro ⟨a, b, h, -, hc, hs, hV⟩
    exact ⟨a, b, h, hc, by simp only [Slant, zero_mul] at hs; linarith, hV⟩
  · rintro ⟨a, b, h, hc, hab, hV⟩
    have hs : Slant 0 a b h := by simp [Slant, hab]
    exact ⟨a, b, h, ⟨hc.1, (of_cond_slant le_rfl hc hs).1⟩, hc, hs, hV⟩

/-- (3) b = a + k(1 - a) とし G(a) = (1 - a)(a² + ab + b²) とおくと，G'(a) = -3f(a)，
f(a) = (k² - 3k + 3)a² - 2(k - 1)²a + k(k - 1)。 -/
theorem hasDerivAt_G (k a : ℝ) :
    HasDerivAt (fun a ↦ (1 - a) * (a ^ 2 + a * (a + k * (1 - a)) + (a + k * (1 - a)) ^ 2))
      (-3 * ((k ^ 2 - 3 * k + 3) * a ^ 2 - 2 * (k - 1) ^ 2 * a + k * (k - 1))) a := by
  have h1 : HasDerivAt (fun a : ℝ ↦ 1 - a) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have hb : HasDerivAt (fun a : ℝ ↦ a + k * (1 - a)) (1 + k * -1) a :=
    (hasDerivAt_id a).add (h1.const_mul k)
  refine (h1.mul ((((hasDerivAt_id a).pow 2).add ((hasDerivAt_id a).mul hb)).add
    (hb.pow 2))).congr_deriv ?_
  simp
  ring

/-- (3) 0 < k < 1 のとき，k² - 3k + 3 > 0，f(0) = k(k - 1) < 0，f(1) = 1 > 0 なので，
f(a) = (k² - 3k + 3)a² - 2(k - 1)²a + k(k - 1) は 0 < α < 1 を満たすある α の前後で
負から正に変わる。 -/
theorem exists_sign_change {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      (∀ a ∈ Set.Ioo 0 α, (k ^ 2 - 3 * k + 3) * a ^ 2 - 2 * (k - 1) ^ 2 * a + k * (k - 1) < 0) ∧
      ∀ a ∈ Set.Ioo α 1, 0 < (k ^ 2 - 3 * k + 3) * a ^ 2 - 2 * (k - 1) ^ 2 * a + k * (k - 1) := by
  have hp : 0 < k ^ 2 - 3 * k + 3 := by nlinarith
  have hc : k * (k - 1) < 0 := mul_neg_of_pos_of_neg hk0 (by linarith)
  -- 中間値の定理で f(α) = 0，0 < α < 1 となる α をとる。
  obtain ⟨α, hα, hfα⟩ := intermediate_value_Ioo zero_le_one
    (f := fun a : ℝ ↦ (k ^ 2 - 3 * k + 3) * a ^ 2 - 2 * (k - 1) ^ 2 * a + k * (k - 1))
    (by fun_prop) (show (0 : ℝ) ∈ _ from ⟨by linarith, by ring_nf; norm_num⟩)
  simp only at hfα
  -- f(a) = (a - α)(p(a + α) - 2(k - 1)²)（p = k² - 3k + 3）で，f(0) < 0 より pα - 2(k - 1)² > 0。
  have hq : 0 < (k ^ 2 - 3 * k + 3) * α - 2 * (k - 1) ^ 2 :=
    pos_of_mul_pos_right (a := α) (by linarith) hα.1.le
  have hfac (a : ℝ) : (k ^ 2 - 3 * k + 3) * a ^ 2 - 2 * (k - 1) ^ 2 * a + k * (k - 1) =
      (a - α) * ((k ^ 2 - 3 * k + 3) * a + ((k ^ 2 - 3 * k + 3) * α - 2 * (k - 1) ^ 2)) := by
    linear_combination hfα
  refine ⟨α, hα, fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;> rw [hfac]
  · have := ha.1
    exact mul_neg_of_neg_of_pos (by linarith [ha.2]) (by positivity)
  · have := hα.1.trans ha.1
    exact mul_pos (by linarith [ha.1]) (by positivity)

/-- (3) 0 < k < 1 のとき，G(a) = (1 - a)(a² + ab + b²)（b = a + k(1 - a)）は，ある 0 < α < 1 に
ついて 0 ≤ a ≤ α で増加，α ≤ a ≤ 1 で減少するので，0 < a < 1 において a = α で最大となる。 -/
theorem exists_G_le {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      (1 - a) * (a ^ 2 + a * (a + k * (1 - a)) + (a + k * (1 - a)) ^ 2) ≤
        (1 - α) * (α ^ 2 + α * (α + k * (1 - α)) + (α + k * (1 - α)) ^ 2) := by
  obtain ⟨α, hα, hneg, hpos⟩ := exists_sign_change hk0 hk1
  have hcont : Continuous fun a : ℝ ↦
      (1 - a) * (a ^ 2 + a * (a + k * (1 - a)) + (a + k * (1 - a)) ^ 2) := by fun_prop
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 α) hcont.continuousOn
    (fun a _ ↦ (hasDerivAt_G k a).differentiableAt.differentiableWithinAt) fun a ha ↦ by
      rw [interior_Icc] at ha
      rw [(hasDerivAt_G k a).deriv]
      linarith [hneg a ha]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc α 1) hcont.continuousOn
    (fun a _ ↦ (hasDerivAt_G k a).differentiableAt.differentiableWithinAt) fun a ha ↦ by
      rw [interior_Icc] at ha
      rw [(hasDerivAt_G k a).deriv]
      linarith [hpos a ha]
  refine ⟨α, hα, fun a ha ↦ ?_⟩
  rcases le_total a α with h | h
  · exact hmono ⟨ha.1.le, h⟩ ⟨hα.1.le, le_rfl⟩ h
  · exact hanti ⟨le_rfl, hα.2.le⟩ ⟨h, ha.2.le⟩ h

/-- (3) k ≥ 0 を定数とし b - a = k AA' のとき，a が 0 < a < 1 で変化すると V は最大値を持つ。 -/
theorem part3 (k : ℝ) (hk : 0 ≤ k) (hex : ∃ a b h, Cond a b h ∧ Slant k a b h) :
    ∃ M, IsGreatest
      {v | ∃ a' b' h', a' ∈ Set.Ioo 0 1 ∧ Cond a' b' h' ∧ Slant k a' b' h' ∧ V a' b' h' = v} M := by
  obtain ⟨a₁, b₁, h₁, hc₁, hs₁⟩ := hex
  obtain ⟨-, hk1, -, -⟩ := of_cond_slant hk hc₁ hs₁
  rcases hk.eq_or_lt with rfl | hk0
  · exact ⟨_, isGreatest_zero⟩
  obtain ⟨α, hα, hmax⟩ := exists_G_le hk0 hk1
  obtain ⟨hc, hs⟩ := cond_slant_of hk hk1 hα.1 hα.2
  refine ⟨_, ⟨α, _, _, hα, hc, hs, rfl⟩, ?_⟩
  rintro v ⟨a', b', h', ha', hc', hs', rfl⟩
  obtain ⟨-, -, rfl, rfl⟩ := of_cond_slant hk hc' hs'
  rw [V_slant hk hk1 ha'.1 ha'.2, V_slant hk hk1 hα.1 hα.2]
  exact mul_le_mul_of_nonneg_left (hmax a' ha') (by positivity)

namespace Alt.ExtremeValue

/-- (3) b = a + k(1 - a) とし G(a) = (1 - a)(a² + ab + b²) とおくと，0 ≤ k < 1 のとき
G((1 - k)/3) - G(0) = (1 - k)²(6 + 15k + 5k² + k³)/27 > 0。 -/
theorem G_gt {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    k ^ 2 < (1 - (1 - k) / 3) * (((1 - k) / 3) ^ 2 +
      (1 - k) / 3 * ((1 - k) / 3 + k * (1 - (1 - k) / 3)) +
        ((1 - k) / 3 + k * (1 - (1 - k) / 3)) ^ 2) := by
  have hm : 0 < (1 - k) ^ 2 := by nlinarith
  have hp : 0 < 6 + 15 * k + 5 * k ^ 2 + k ^ 3 := by positivity
  nlinarith [mul_pos hm hp]

/-- (3) 別解（最大値の定理）：k ≥ 0 を定数とし b - a = k AA' のとき，a が 0 < a < 1 で
変化すると V は最大値を持つ。 -/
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

end Alt.ExtremeValue

namespace Alt.SimilarPyramids

/-- 2つの立体 S, T の共通部分が平面 f = 0 に含まれるとき，S と T を合わせた立体の体積は
S, T の体積の和。 -/
theorem volume_union {S T : Set Space} (hS : IsCompact S) (hT : IsCompact T) {f : Space →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) (hST : ∀ p ∈ S, p ∈ T → f p = 0) :
    (volume (S ∪ T)).toReal = (volume S).toReal + (volume T).toReal := by
  have h0 : volume (S ∩ T) = 0 := measure_mono_null (fun p hp ↦ hST p hp.1 hp.2)
    (Measure.addHaar_submodule volume f.ker (by rwa [Ne, LinearMap.ker_eq_top]))
  rw [measure_union₀ hT.measurableSet.nullMeasurableSet h0,
    ENNReal.toReal_add hS.measure_lt_top.ne hT.measure_lt_top.ne]

/-- a < b のとき，4直線 OO'，AA'，BB'，CC' が通る z 軸上の点 D(0, 0, -d)（d = OD）。 -/
def D (d : ℝ) : Space := !₂[0, 0, -d]

/-- 四角錐 D-O'A'B'C'（底面は高さ z にある1辺 c の正方形）の式を満たす点は，四角錐を平面 DO'B' で
切った2つの四面体 DO'A'B'，DO'B'C' のどちらかに入る（x ≥ y なら前者，x ≤ y なら後者）。 -/
theorem subset_tetrahedra {c z d : ℝ} (hc : 0 < c) (hd : 0 < z + d) :
    {p : Space | 0 ≤ p 2 + d ∧ p 2 ≤ z ∧ 0 ≤ p 0 ∧ (z + d) * p 0 ≤ c * (p 2 + d) ∧
        0 ≤ p 1 ∧ (z + d) * p 1 ≤ c * (p 2 + d)} ⊆
      convexHull ℝ {D d, O' z, A' c z, B' c z} ∪ convexHull ℝ {D d, O' z, B' c z, C' c z} := by
  rintro p ⟨-, h2, h3, h4, h5, h6⟩
  have hle {x : ℝ} (hx : (z + d) * x ≤ c * (p 2 + d)) : x / c ≤ (p 2 + d) / (z + d) := by
    rw [div_le_div_iff₀ hc hd]
    linarith
  have h1 : (p 2 + d) / (z + d) ≤ 1 := by
    rw [div_le_one hd]
    linarith
  rcases le_total (p 1) (p 0) with h | h
  -- 点 P(x, y, w) は DP→ = s DO'→ + t DA'→ + u DB'→，u = y/c，t = (x - y)/c，
  -- s + t + u = (w + d)/(z + d) と書ける。
  · refine Or.inl (NyushiMath.mem_convexHull_tetrahedron_iff.2
      ⟨(p 2 + d) / (z + d) - p 0 / c, (p 0 - p 1) / c, p 1 / c, sub_nonneg.2 (hle h4),
        div_nonneg (by linarith) hc.le, by positivity, by rw [sub_div]; linarith, ?_⟩)
    ext i
    fin_cases i <;> simp [D, O', A', B'] <;> field_simp <;> ring
  · refine Or.inr (NyushiMath.mem_convexHull_tetrahedron_iff.2
      ⟨(p 2 + d) / (z + d) - p 1 / c, p 0 / c, (p 1 - p 0) / c, sub_nonneg.2 (hle h6),
        by positivity, div_nonneg (by linarith) hc.le, by rw [sub_div]; linarith, ?_⟩)
    ext i
    fin_cases i <;> simp [D, O', C', B'] <;> field_simp <;> ring

/-- 四角錐 D-O'A'B'C' の点は，高さ方向に D と底面の間にあり，断面の正方形に入る。 -/
theorem pyramid_subset {c z d : ℝ} (hc : 0 < c) (hd : 0 < z + d) :
    convexHull ℝ {D d, O' z, A' c z, B' c z, C' c z} ⊆
      {p : Space | 0 ≤ p 2 + d ∧ p 2 ≤ z ∧ 0 ≤ p 0 ∧ (z + d) * p 0 ≤ c * (p 2 + d) ∧
        0 ≤ p 1 ∧ (z + d) * p 1 ≤ c * (p 2 + d)} := by
  refine convexHull_min ?_ ?_
  · rintro p (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [D, O', A', B', C'] <;> nlinarith [mul_pos hc hd]
  · rintro x ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ y ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ s t hs ht hst
    obtain rfl : t = 1 - s := by linarith
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, by positivity, ?_, by positivity, ?_⟩
    · nlinarith [mul_nonneg hs hx1, mul_nonneg ht hy1]
    · nlinarith [mul_le_mul_of_nonneg_left hx2 hs, mul_le_mul_of_nonneg_left hy2 ht]
    · nlinarith [mul_le_mul_of_nonneg_left hx4 hs, mul_le_mul_of_nonneg_left hy4 ht]
    · nlinarith [mul_le_mul_of_nonneg_left hx6 hs, mul_le_mul_of_nonneg_left hy6 ht]

/-- 四角錐 D-O'A'B'C' は2つの四面体 DO'A'B'，DO'B'C' を合わせたもの。 -/
theorem pyramid_eq_union {c z d : ℝ} (hc : 0 < c) (hd : 0 < z + d) :
    convexHull ℝ {D d, O' z, A' c z, B' c z, C' c z} =
      convexHull ℝ {D d, O' z, A' c z, B' c z} ∪ convexHull ℝ {D d, O' z, B' c z, C' c z} := by
  refine ((pyramid_subset hc hd).trans (subset_tetrahedra hc hd)).antisymm
    (Set.union_subset (convexHull_mono ?_) (convexHull_mono ?_)) <;>
    simp [Set.insert_subset_iff]

/-- 四角錐 D-O'A'B'C' は，高さ方向に D と底面の間にあり，断面の正方形に入る点全体。 -/
theorem pyramid_eq {c z d : ℝ} (hc : 0 < c) (hd : 0 < z + d) :
    convexHull ℝ {D d, O' z, A' c z, B' c z, C' c z} =
      {p : Space | 0 ≤ p 2 + d ∧ p 2 ≤ z ∧ 0 ≤ p 0 ∧ (z + d) * p 0 ≤ c * (p 2 + d) ∧
        0 ≤ p 1 ∧ (z + d) * p 1 ≤ c * (p 2 + d)} :=
  (pyramid_subset hc hd).antisymm (pyramid_eq_union hc hd ▸ subset_tetrahedra hc hd)

/-- 四角錐 D-OABC の体積 V₁ = (1/3)・OA²・OD。 -/
theorem volume_pyramid {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (volume (convexHull ℝ {D d, O, A a, B a, C a})).toReal = 1 / 3 * a ^ 2 * d := by
  -- 2つの四面体は平面 x = y で接する。
  have hf : (EuclideanSpace.proj 0 - EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).toLinearMap ≠ 0 := by
    intro h
    simpa using LinearMap.congr_fun h (EuclideanSpace.single 0 1)
  have hdiv := pyramid_eq_union ha (z := 0) (by simpa using hd)
  rw [show convexHull ℝ {D d, O, A a, B a, C a} = _ from hdiv,
    volume_union ((Set.toFinite _).isCompact_convexHull ℝ)
      ((Set.toFinite _).isCompact_convexHull ℝ) hf ?_,
    NyushiMath.volume_tetrahedron, NyushiMath.volume_tetrahedron]
  · simp [Matrix.det_fin_three, D, O', A', B', C', abs_of_pos, ha, hd]
    ring
  · intro p h₁ h₂
    obtain ⟨s, t, u, -, ht, -, -, rfl⟩ := NyushiMath.mem_convexHull_tetrahedron_iff.1 h₁
    obtain ⟨s', t', u', -, -, hu', -, h⟩ := NyushiMath.mem_convexHull_tetrahedron_iff.1 h₂
    have h0 := congrArg (fun q : Space ↦ q 0) h
    have h1 := congrArg (fun q : Space ↦ q 1) h
    simp only [D, O', A', B', C', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h2 := mul_nonneg ht ha.le
    have h3 := mul_nonneg hu' ha.le
    simp [D, O', A', B', -mul_eq_zero]
    linarith

/-- 四角錐 D-O'A'B'C' は四角錐 D-OABC を D を中心に b/a 倍に拡大したもので，体積は (b/a)³ 倍。
D が4直線 OO'，AA'，BB'，CC' の交点であることは OD・(b - a) = ah と書ける。 -/
theorem volume_similar {a b h d : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : d * (b - a) = a * h) :
    (volume (convexHull ℝ {D d, O' h, A' b h, B' b h, C' b h})).toReal =
      (b / a) ^ 3 * (volume (convexHull ℝ {D d, O, A a, B a, C a})).toReal := by
  have himg : convexHull ℝ {D d, O' h, A' b h, B' b h, C' b h} =
      AffineMap.homothety (D d) (b / a) '' convexHull ℝ {D d, O, A a, B a, C a} := by
    have hh : h = b / a * d - d := by field_simp; linarith
    rw [AffineMap.image_convexHull]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    congr <;> ext i <;> fin_cases i <;>
      simp [AffineMap.homothety_apply, D, O, A, B, C, O', A', B', C', hh, ha.ne',
        sub_eq_add_neg]
  rw [himg, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin, abs_of_pos (by positivity)]

/-- 多面体は四角錐 D-O'A'B'C' から四角錐 D-OABC を除いたもので，
V = (b³ - a³)/a³・V₁，V₁ = (1/3)・OA²・OD。 -/
theorem V_eq_sub {a b h d : ℝ} (ha : 0 < a) (hab : a < b) (hh : 0 < h) (hd : 0 < d)
    (hD : d * (b - a) = a * h) :
    V a b h = (b ^ 3 - a ^ 3) / a ^ 3 * (1 / 3 * a ^ 2 * d) := by
  have hb := ha.trans hab
  -- 四角錐 D-O'A'B'C' は，多面体（z ≥ 0 の部分）と四角錐 D-OABC（z ≤ 0 の部分）を合わせたもの。
  have hunion : convexHull ℝ {D d, O' h, A' b h, B' b h, C' b h} =
      convexHull ℝ ({O, A a, B a, C a, O' h, A' b h, B' b h, C' b h} : Set Space) ∪
        convexHull ℝ {D d, O, A a, B a, C a} := by
    rw [pyramid_eq hb (by positivity), convexHull_eq ha hab.le hh,
      show convexHull ℝ {D d, O, A a, B a, C a} = _ from
        pyramid_eq ha (z := 0) (by simpa using hd)]
    -- 断面の正方形の1辺はどちらの式でも同じ：b(z + d)/(h + d) = a(z + d)/d = a + (b - a)z/h。
    have e1 (x z : ℝ) : (h + d) * x ≤ b * (z + d) ↔ h * x ≤ a * h + (b - a) * z := by
      rw [← mul_le_mul_iff_right₀ (sub_pos.2 hab), ← mul_le_mul_iff_right₀ hb (b := h * x),
        show (b - a) * ((h + d) * x) = b * (h * x) by linear_combination x * hD,
        show (b - a) * (b * (z + d)) = b * (a * h + (b - a) * z) by linear_combination b * hD]
    have e2 (x z : ℝ) : (0 + d) * x ≤ a * (z + d) ↔ h * x ≤ a * h + (b - a) * z := by
      rw [← mul_le_mul_iff_right₀ (sub_pos.2 hab), ← mul_le_mul_iff_right₀ ha (b := h * x),
        show (b - a) * ((0 + d) * x) = a * (h * x) by linear_combination x * hD,
        show (b - a) * (a * (z + d)) = a * (a * h + (b - a) * z) by linear_combination a * hD]
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, e1, e2]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total 0 (p 2) with hz | hz
      · exact Or.inl ⟨hz, h2, h3⟩
      · exact Or.inr ⟨h1, hz, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by linarith, h2, h3⟩
      · exact ⟨h1, by linarith, h3⟩
  -- 2つの立体は平面 z = 0 で接する。
  have hf : (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).toLinearMap ≠ 0 := by
    intro h
    simpa using LinearMap.congr_fun h (EuclideanSpace.single 2 1)
  have hsum := volume_union ((Set.toFinite _).isCompact_convexHull ℝ)
    ((Set.toFinite _).isCompact_convexHull ℝ) hf (S := convexHull ℝ
      ({O, A a, B a, C a, O' h, A' b h, B' b h, C' b h} : Set Space))
    (T := convexHull ℝ {D d, O, A a, B a, C a}) fun p h₁ h₂ ↦ by
      rw [convexHull_eq ha hab.le hh] at h₁
      have h₂' := pyramid_subset ha (z := 0) (by simpa using hd) h₂
      exact le_antisymm h₂'.2.1 h₁.1
  rw [← hunion, volume_similar ha hb hD, volume_pyramid ha hd] at hsum
  unfold V
  field_simp at hsum ⊢
  linarith

/-- 0 < k < 1，b = a + k(1 - a)，h = (1 - a)√(1 - k²) のとき，A から直線 O'A' への垂線の足を H，
θ = ∠A'AH = ∠OAD とすると cos θ = k で，OD = a tan θ = a√(1 - k²)/k。よって
V = (tan θ)/3・({(1 - k)a + k}³ - a³)。 -/
theorem V_slant_sub {k a : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    V a (a + k * (1 - a)) ((1 - a) * √(1 - k ^ 2)) =
      √(1 - k ^ 2) / k / 3 * (((1 - k) * a + k) ^ 3 - a ^ 3) := by
  have hs : 0 < √(1 - k ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have ha1' : 0 < 1 - a := by linarith
  rw [V_eq_sub (d := a * (√(1 - k ^ 2) / k)) ha0 (by nlinarith [mul_pos hk0 ha1'])
    (by positivity) (by positivity) (by field_simp; ring)]
  field_simp
  ring

/-- V = (tan θ)/3・F(a)，F(a) = {(1 - k)a + k}³ - a³ で，
F'(a) = 3((1 - k){(1 - k)a + k}² - a²)。 -/
theorem hasDerivAt_F (k a : ℝ) : HasDerivAt (fun a ↦ ((1 - k) * a + k) ^ 3 - a ^ 3)
    (3 * ((1 - k) * ((1 - k) * a + k) ^ 2 - a ^ 2)) a := by
  have hb : HasDerivAt (fun a : ℝ ↦ (1 - k) * a + k) ((1 - k) * 1) a :=
    ((hasDerivAt_id a).const_mul (1 - k)).add_const k
  refine ((hb.pow 3).sub (hasDerivAt_pow 3 a)).congr_deriv ?_
  push_cast
  ring

/-- 0 < k < 1 とし，√(1 - k)・{(1 - k)α + k} = α，0 < α < 1 とする。b = (1 - k)a + k とおくと
F'(a) = 3(√(1 - k)・b - a)(√(1 - k)・b + a) の符号は a = α の前後で正から負に変わるので，
0 < a < 1 において F は a = α のときだけ最大となる。 -/
theorem F_lt {k α : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : √(1 - k) * ((1 - k) * α + k) = α) {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hne : a ≠ α) :
    ((1 - k) * a + k) ^ 3 - a ^ 3 < ((1 - k) * α + k) ^ 3 - α ^ 3 := by
  have hk : 0 < 1 - k := by linarith
  have hr0 : 0 < √(1 - k) := Real.sqrt_pos.2 hk
  have hr2 : √(1 - k) ^ 2 = 1 - k := Real.sq_sqrt hk.le
  have hr1 : √(1 - k) < 1 := by nlinarith
  have hc : 0 < 1 - √(1 - k) * (1 - k) := by nlinarith
  -- √(1 - k)・b - a = (1 - (1 - k)√(1 - k))(α - a)。
  have hfac (x : ℝ) : 3 * ((1 - k) * ((1 - k) * x + k) ^ 2 - x ^ 2) =
      3 * ((1 - √(1 - k) * (1 - k)) * (α - x)) * (√(1 - k) * ((1 - k) * x + k) + x) := by
    linear_combination -3 * ((1 - k) * x + k) ^ 2 * hr2 +
      3 * (√(1 - k) * ((1 - k) * x + k) + x) * h
  have hcont : Continuous fun x : ℝ ↦ ((1 - k) * x + k) ^ 3 - x ^ 3 := by fun_prop
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 α) hcont.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(hasDerivAt_F k x).deriv, hfac]
    have h1 := sub_pos.2 hx.2
    have h2 := hx.1
    positivity
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc α 1) hcont.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(hasDerivAt_F k x).deriv, hfac]
    have h2 := hα.1.trans hx.1
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hc (sub_neg.2 hx.1)))
      (by positivity)
  rcases hne.lt_or_gt with hlt | hlt
  · exact hmono ⟨ha.1.le, hlt.le⟩ ⟨hα.1.le, le_rfl⟩ hlt
  · exact hanti ⟨le_rfl, hα.2.le⟩ ⟨hlt.le, ha.2.le⟩ hlt

/-- 0 < k < 1 のとき，√(1 - k)・{(1 - k)α + k} = α を満たす α は
α = k√(1 - k)/(1 - (1 - k)√(1 - k)) で，0 < α < 1 を満たす。 -/
theorem exists_alpha {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, √(1 - k) * ((1 - k) * α + k) = α := by
  have hk : 0 < 1 - k := by linarith
  have hr0 : 0 < √(1 - k) := Real.sqrt_pos.2 hk
  have hr2 : √(1 - k) ^ 2 = 1 - k := Real.sq_sqrt hk.le
  have hr1 : √(1 - k) < 1 := by nlinarith
  have hc : 0 < 1 - (1 - k) * √(1 - k) := by nlinarith
  refine ⟨k * √(1 - k) / (1 - (1 - k) * √(1 - k)), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_one hc]
    linarith
  · field_simp
    ring

/-- (2) 別解（相似な四角錐の差）：b - a = AA'/2 のとき，V が最大となる a の値は (1 + 2√2)/7。 -/
theorem part2 (a : ℝ) : IsMaximizer2 a ↔ a = (1 + 2 * √2) / 7 := by
  have hk0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hk1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα : (1 + 2 * √2) / 7 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sqrt_nonneg 2]
  -- k = 1/2 のとき √(1 - k) = √2/2 で，α = (1 + 2√2)/7。
  have hαeq : √(1 - 1 / 2) * ((1 - 1 / 2) * ((1 + 2 * √2) / 7) + 1 / 2) = (1 + 2 * √2) / 7 := by
    rw [show (1 : ℝ) - 1 / 2 = (√2 / 2) ^ 2 by rw [div_pow, hs]; norm_num,
      Real.sqrt_sq (by positivity), div_pow, hs]
    linear_combination 1 / 14 * hs
  have hT : 0 < √(1 - (1 / 2 : ℝ) ^ 2) / (1 / 2) / 3 := by
    have : 0 < √(1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    positivity
  obtain ⟨hc₀, hs₀⟩ := cond_slant_of hk0.le hk1 hα.1 hα.2
  constructor
  · rintro ⟨b, h, hc, hs', hgr⟩
    obtain ⟨ha1, -, rfl, rfl⟩ := of_cond_slant hk0.le hc hs'
    by_contra hne
    have hle := hgr.2 ⟨_, _, _, hc₀, hs₀, rfl⟩
    rw [V_slant_sub hk0 hk1 hα.1 hα.2, V_slant_sub hk0 hk1 hc.1 ha1] at hle
    exact (F_lt hk0 hk1 hα hαeq ⟨hc.1, ha1⟩ hne).not_ge (le_of_mul_le_mul_left hle hT)
  · rintro rfl
    refine ⟨_, _, hc₀, hs₀, ⟨_, _, _, hc₀, hs₀, rfl⟩, ?_⟩
    rintro v ⟨a', b', h', hc', hs', rfl⟩
    obtain ⟨ha1', -, rfl, rfl⟩ := of_cond_slant hk0.le hc' hs'
    rw [V_slant_sub hk0 hk1 hc'.1 ha1', V_slant_sub hk0 hk1 hα.1 hα.2]
    refine mul_le_mul_of_nonneg_left ?_ hT.le
    rcases eq_or_ne a' ((1 + 2 * √2) / 7) with rfl | hne
    · rfl
    · exact (F_lt hk0 hk1 hα hαeq ⟨hc'.1, ha1'⟩ hne).le

/-- (3) 別解（相似な四角錐の差）：k ≥ 0 を定数とし b - a = k AA' のとき，a が 0 < a < 1 で
変化すると V は最大値を持つ。 -/
theorem part3 (k : ℝ) (hk : 0 ≤ k) (hex : ∃ a b h, Cond a b h ∧ Slant k a b h) :
    ∃ M, IsGreatest
      {v | ∃ a' b' h', a' ∈ Set.Ioo 0 1 ∧ Cond a' b' h' ∧ Slant k a' b' h' ∧ V a' b' h' = v} M := by
  obtain ⟨a₁, b₁, h₁, hc₁, hs₁⟩ := hex
  obtain ⟨-, hk1, -, -⟩ := of_cond_slant hk hc₁ hs₁
  rcases hk.eq_or_lt with rfl | hk0
  · exact ⟨_, isGreatest_zero⟩
  obtain ⟨α, hα, hαeq⟩ := exists_alpha hk0 hk1
  obtain ⟨hc, hs⟩ := cond_slant_of hk hk1 hα.1 hα.2
  refine ⟨_, ⟨α, _, _, hα, hc, hs, rfl⟩, ?_⟩
  rintro v ⟨a', b', h', ha', hc', hs', rfl⟩
  obtain ⟨-, -, rfl, rfl⟩ := of_cond_slant hk hc' hs'
  rw [V_slant_sub hk0 hk1 ha'.1 ha'.2, V_slant_sub hk0 hk1 hα.1 hα.2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_ne a' α with rfl | hne
  · rfl
  · exact (F_lt hk0 hk1 hα hαeq ha' hne).le

end Alt.SimilarPyramids

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem01
