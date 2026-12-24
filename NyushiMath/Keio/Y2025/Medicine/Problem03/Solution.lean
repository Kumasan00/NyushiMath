module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.LocalExtremum

/-!
# 慶應義塾大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem03/README.md)

(2) の多項式 f(x) は `f : ℝ[X]` で表し，x についての恒等式はすべての実数 x で成り立つ等式として書く。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem03

open Polynomial

/-! ### (1) -/

/-- 3次式 P(x) = 3x³ - 9x² + 7x。 -/
def P (x : ℝ) : ℝ := 3 * x ^ 3 - 9 * x ^ 2 + 7 * x

/-- 2次式 Q(x) = 2x² + 1。 -/
def Q (x : ℝ) : ℝ := 2 * x ^ 2 + 1

/-- (1)(i) (あ) 合成関数 P(Q(x)) は多項式 24x⁶ - 4x² + 1 で表される。 -/
theorem part1_1 (x : ℝ) : P (Q x) = 24 * x ^ 6 - 4 * x ^ 2 + 1 := by
  unfold P Q
  ring

/-- 係数 b₀，…，bₙ の多項式 H(x) = bₙxⁿ + … + b₁x + b₀ の値。 -/
theorem eval_sum_C_mul_X_pow (n : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.range (n + 1), C (b j) * X ^ j : ℝ[X]).eval x =
      ∑ j ∈ Finset.range (n + 1), b j * x ^ j := by
  simp [eval_finsetSum]

/-- H(x) = bₙxⁿ + … + b₁x + b₀ の i 次（i ≦ n）の係数は bᵢ。 -/
theorem coeff_sum_C_mul_X_pow {n i : ℕ} (b : ℕ → ℝ) (hi : i ≤ n) :
    (∑ j ∈ Finset.range (n + 1), C (b j) * X ^ j : ℝ[X]).coeff i = b i := by
  simp [coeff_C_mul, coeff_X_pow, Nat.lt_succ_of_le hi]

/-- H(x) が n 次以下のとき，G₁(H(x)) = aₖH(x)ᵏ + … + a₁H(x) + a₀ は nk 次以下。 -/
theorem natDegree_sum_C_mul_pow_le {n : ℕ} {H : ℝ[X]} (hH : H.natDegree ≤ n) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), C (a i) * H ^ i).natDegree ≤ k * n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  calc (C (a i) * H ^ i).natDegree ≤ (H ^ i).natDegree := natDegree_C_mul_le _ _
    _ ≤ i * H.natDegree := natDegree_pow_le
    _ ≤ k * n := Nat.mul_le_mul (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hH

/-- n ≧ 1，H(x) が n 次以下で xⁿ の係数が 0 でないとき，
G(H(x)) = aₖ₊₁H(x)ᵏ⁺¹ + G₁(H(x)) = 0 ならば，xⁿ⁽ᵏ⁺¹⁾ の係数を比べて aₖ₊₁ = 0。 -/
theorem leading_eq_zero {n k : ℕ} (hn : 1 ≤ n) {H : ℝ[X]} (hH : H.natDegree ≤ n)
    (hb : H.coeff n ≠ 0) {a : ℕ → ℝ}
    (h : ∑ i ∈ Finset.range (k + 1 + 1), C (a i) * H ^ i = 0) : a (k + 1) = 0 := by
  have hlow : (∑ i ∈ Finset.range (k + 1), C (a i) * H ^ i).coeff ((k + 1) * n) = 0 :=
    coeff_eq_zero_of_natDegree_lt
      ((natDegree_sum_C_mul_pow_le hH a k).trans_lt (Nat.mul_lt_mul_of_pos_right k.lt_succ_self hn))
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff ((k + 1) * n)) h
  simp only [Finset.sum_range_succ _ (k + 1), coeff_add, hlow, coeff_C_mul,
    coeff_pow_of_natDegree_le hH, zero_add, coeff_zero] at hc
  exact (mul_eq_zero.1 hc).resolve_right (pow_ne_zero _ hb)

/-- (1)(ii) G(x) = aₘxᵐ + … + a₁x + a₀，H(x) = bₙxⁿ + … + b₁x + b₀ について，n が自然数で bₙ ≠ 0 の
とき，G(H(x)) = 0 が x についての恒等式ならば，aₘ = … = a₀ = 0 となる。 -/
theorem part1_2 {m n : ℕ} (hn : 1 ≤ n) {a b : ℕ → ℝ} (hb : b n ≠ 0)
    (h : ∀ x : ℝ, ∑ i ∈ Finset.range (m + 1),
      a i * (∑ j ∈ Finset.range (n + 1), b j * x ^ j) ^ i = 0) :
    ∀ i ≤ m, a i = 0 := by
  -- H(x) を多項式とみて，恒等式を多項式の等式 G(H(x)) = 0 に直す。
  set H : ℝ[X] := ∑ j ∈ Finset.range (n + 1), C (b j) * X ^ j with hHdef
  have hH : H.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hbn : H.coeff n ≠ 0 := by rwa [hHdef, coeff_sum_C_mul_X_pow b le_rfl]
  have hG : ∑ i ∈ Finset.range (m + 1), C (a i) * H ^ i = 0 := Polynomial.funext fun x ↦ by
    simpa [eval_finsetSum, hHdef] using h x
  clear h
  -- m に関する数学的帰納法。
  induction m with
  | zero =>
    intro i hi
    rw [Nat.le_zero.1 hi]
    simpa using hG
  | succ k ih =>
    have hk := leading_eq_zero hn hH hbn hG
    rw [Finset.sum_range_succ, hk, C_0, zero_mul, add_zero] at hG
    intro i hi
    rcases Nat.le_succ_iff.1 hi with hi | rfl
    · exact ih hG i hi
    · exact hk

/-- (1)(ii) を多項式 G(x)，H(x) で述べたもの：H(x) が定数でないとき，G(H(x)) = 0 が x についての
恒等式ならば，G(x) = 0 も x についての恒等式である。 -/
theorem eval_eq_zero_of_comp {G H : ℝ[X]} (hH : 1 ≤ H.natDegree)
    (h : ∀ x, G.eval (H.eval x) = 0) (x : ℝ) : G.eval x = 0 := by
  have ha := part1_2 (m := G.natDegree) (a := G.coeff) (b := H.coeff) hH
    (by simpa using ne_zero_of_natDegree_gt hH)
    fun x ↦ by rw [← eval_eq_sum_range, ← eval_eq_sum_range, h]
  rw [eval_eq_sum_range]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [ha i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), zero_mul]

/-! ### (2) -/

/-- g(x) = ∫₀ˣ f(t) dt。 -/
noncomputable def g (f : ℝ[X]) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f.eval t

/-- h(x) = ∫ₓ¹ f(t) dt。 -/
noncomputable def h (f : ℝ[X]) (x : ℝ) : ℝ := ∫ t in x..(1 : ℝ), f.eval t

/-- 1つ目の条件の恒等式：g(h(x)) - ({h(x)}³ + b{g(x)}² + ch(x) + d) = 0 が x についての恒等式で
ある。 -/
def IsIdentity (f : ℝ[X]) (b c d : ℝ) : Prop :=
  ∀ x : ℝ, g f (h f x) - (h f x ^ 3 + b * g f x ^ 2 + c * h f x + d) = 0

/-- (2) の設定：f(x) は 0 でない多項式で，g(1) = a とし，2条件「ある定数 b，c，d が存在して恒等式が
成り立つ」「f(1) = 2(1 - a)」が成り立つ。 -/
def Setting (f : ℝ[X]) (a : ℝ) : Prop :=
  f ≠ 0 ∧ g f 1 = a ∧ (∃ b c d, IsIdentity f b c d) ∧ f.eval 1 = 2 * (1 - a)

/-- 微分積分学の基本定理：g'(x) = f(x)。 -/
theorem hasDerivAt_g (f : ℝ[X]) (x : ℝ) : HasDerivAt (g f) (f.eval x) x :=
  intervalIntegral.integral_hasDerivAt_right (f.continuous.intervalIntegrable _ _)
    (f.continuous.stronglyMeasurableAtFilter _ _) f.continuous.continuousAt

/-- g(0) = 0。 -/
theorem g_zero (f : ℝ[X]) : g f 0 = 0 := intervalIntegral.integral_same

/-- g(x) + h(x) = ∫₀¹ f(t) dt = g(1)。 -/
theorem g_add_h (f : ℝ[X]) (x : ℝ) : g f x + h f x = g f 1 :=
  intervalIntegral.integral_add_adjacent_intervals (f.continuous.intervalIntegrable _ _)
    (f.continuous.intervalIntegrable _ _)

/-- g(x) は多項式で表され，その導関数は f(x)。 -/
theorem exists_eval_eq_g (f : ℝ[X]) : ∃ p : ℝ[X], (∀ x, g f x = p.eval x) ∧ derivative p = f := by
  have hp (x : ℝ) : g f x =
      (∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i / (i + 1)) * X ^ (i + 1)).eval x := by
    simp only [g, eval_eq_sum_range (p := f)]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_pow, eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [zero_pow i.succ_ne_zero]; ring
  refine ⟨_, hp, Polynomial.funext fun x ↦ ?_⟩
  exact (Polynomial.hasDerivAt _ x).unique ((funext hp : g f = _) ▸ hasDerivAt_g f x)

/-- 3次関数 x³ - 3ax² + (4a - 1)x の導関数は 3x² - 6ax + 4a - 1。 -/
theorem hasDerivAt_cubic (a x : ℝ) :
    HasDerivAt (fun x ↦ x ^ 3 - 3 * a * x ^ 2 + (4 * a - 1) * x)
      (3 * x ^ 2 - 6 * a * x + (4 * a - 1)) x := by
  refine (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (3 * a))).add
    ((hasDerivAt_id x).const_mul (4 * a - 1))).congr_deriv ?_
  norm_num
  ring

/-- どの実数 a に対しても，(2) の設定を満たす f(x) が存在する。 -/
theorem exists_setting (a : ℝ) : ∃ f, Setting f a := by
  -- f(x) = 3x² - 6ax + 4a - 1 が条件を満たす。
  set f : ℝ[X] := C 3 * X ^ 2 + C (-6 * a) * X + C (4 * a - 1) with hf
  have hev (x : ℝ) : f.eval x = 3 * x ^ 2 - 6 * a * x + (4 * a - 1) := by
    simp only [hf, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hg (x : ℝ) : g f x = x ^ 3 - 3 * a * x ^ 2 + (4 * a - 1) * x := by
    rw [g, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hasDerivAt_cubic a x).congr_deriv (hev x).symm)
      (f.continuous.intervalIntegrable _ _)]
    ring
  have hg₁ : g f 1 = a := by rw [hg]; ring
  refine ⟨f, ?_, hg₁, ⟨-3 * a, -6 * a ^ 2 + 4 * a - 1, 3 * a ^ 3, fun x ↦ ?_⟩, ?_⟩
  · intro h0
    have h2 : f.natDegree = 2 := natDegree_quadratic three_ne_zero
    simp [h0] at h2
  · have hx : g f x = a - h f x := by linarith [g_add_h f x]
    rw [hx, hg (h f x)]
    ring
  · rw [hev]
    ring

/-- 恒等式で g(x) = a - h(x) と書き直し，定数でない h(x) について (1)(ii) を用いると，
g(x) = x³ + b(a - x)² + cx + d が x についての恒等式となる。 -/
theorem g_eq_of_isIdentity {f : ℝ[X]} {a b c d : ℝ} (hf₀ : f ≠ 0) (hg₁ : g f 1 = a)
    (hI : IsIdentity f b c d) (x : ℝ) : g f x = x ^ 3 + b * (a - x) ^ 2 + c * x + d := by
  obtain ⟨p, hp, hpf⟩ := exists_eval_eq_g f
  have hh (x : ℝ) : h f x = (C a - p).eval x := by
    rw [eval_sub, eval_C, ← hp]
    linarith [g_add_h f x]
  -- h(x) は定数でない（定数なら f(x) = -h'(x) = 0）。
  have hdeg : 1 ≤ (C a - p).natDegree := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ hf₀ ?_
    have := derivative_of_natDegree_zero h0
    rwa [derivative_sub, derivative_C, hpf, zero_sub, neg_eq_zero] at this
  have := eval_eq_zero_of_comp (G := p - (X ^ 3 + C b * (C a - X) ^ 2 + C c * X + C d)) hdeg
    (fun x ↦ by
      have hx := hI x
      have hgx : g f x = a - h f x := by linarith [g_add_h f x]
      rw [hgx, hp, hh] at hx
      simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, add_assoc] using hx) x
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at this
  linarith [hp x]

/-- g(0) = 0，g(1) = a，g'(1) = f(1) = 2(1 - a) から，恒等式の定数は
b = -3a，c = -6a² + 4a - 1，d = 3a³ と定まる。 -/
theorem constants_eq {f : ℝ[X]} {a b c d : ℝ} (hf : Setting f a) (hI : IsIdentity f b c d) :
    b = -3 * a ∧ c = -6 * a ^ 2 + 4 * a - 1 ∧ d = 3 * a ^ 3 := by
  obtain ⟨hf₀, hg₁, -, hf₁⟩ := hf
  have hg := g_eq_of_isIdentity hf₀ hg₁ hI
  have hd : HasDerivAt (fun x ↦ x ^ 3 + b * (a - x) ^ 2 + c * x + d)
      (3 - 2 * b * (a - 1) + c) 1 := by
    refine ((((hasDerivAt_pow 3 1).add ((((hasDerivAt_id (1 : ℝ)).const_sub a).pow 2).const_mul
      b)).add ((hasDerivAt_id (1 : ℝ)).const_mul c)).add_const d).congr_deriv ?_
    norm_num
    ring
  have e₁ : 3 - 2 * b * (a - 1) + c = 2 * (1 - a) := by
    rw [← hf₁]
    exact hd.unique ((funext hg : g f = _) ▸ hasDerivAt_g f 1)
  have e₂ : a ^ 2 * b + d = 0 := by linarith [hg 0, g_zero f]
  have e₃ : 1 + b * (a - 1) ^ 2 + c + d = a := by linarith [hg 1]
  have hb : b = -3 * a := by linear_combination e₁ + e₂ - e₃
  subst hb
  exact ⟨rfl, by linear_combination e₁, by linear_combination e₂⟩

/-- b，c，d の値を代入して整理すると g(x) = x³ - 3ax² + (4a - 1)x。 -/
theorem g_eq {f : ℝ[X]} {a : ℝ} (hf : Setting f a) :
    g f = fun x ↦ x ^ 3 - 3 * a * x ^ 2 + (4 * a - 1) * x := by
  obtain ⟨b, c, d, hI⟩ := hf.2.2.1
  obtain ⟨rfl, rfl, rfl⟩ := constants_eq hf hI
  funext x
  rw [g_eq_of_isIdentity hf.1 hf.2.1 hI x]
  ring

/-- (2)(i) (い) g(x) + h(x) = a，(う) g(x) は 3 次式，恒等式が成り立つような定数は
(え) b = -3a，(お) c = -6a² + 4a - 1，(か) d = 3a³ に限る。 -/
theorem part2_1 {f : ℝ[X]} {a : ℝ} (hf : Setting f a) :
    (∀ x, g f x + h f x = a) ∧
      (∃ p : ℝ[X], p.natDegree = 3 ∧ ∀ x, g f x = p.eval x) ∧
      ∀ b c d, IsIdentity f b c d ↔ b = -3 * a ∧ c = -6 * a ^ 2 + 4 * a - 1 ∧ d = 3 * a ^ 3 := by
  refine ⟨fun x ↦ (g_add_h f x).trans hf.2.1,
    ⟨C 1 * X ^ 3 + C (-3 * a) * X ^ 2 + C (4 * a - 1) * X + C 0, natDegree_cubic one_ne_zero,
      fun x ↦ ?_⟩, fun b c d ↦ ⟨constants_eq hf, ?_⟩⟩
  · simp only [g_eq hf, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · obtain ⟨b', c', d', hI⟩ := hf.2.2.1
    obtain ⟨rfl, rfl, rfl⟩ := constants_eq hf hI
    rintro ⟨rfl, rfl, rfl⟩
    exact hI

/-- g'(x) = 3x² - 6ax + 4a - 1。 -/
theorem deriv_g {f : ℝ[X]} {a : ℝ} (hf : Setting f a) (x : ℝ) :
    deriv (g f) x = 3 * x ^ 2 - 6 * a * x + (4 * a - 1) := by
  rw [g_eq hf]
  exact (hasDerivAt_cubic a x).deriv

/-- 判別式の符号：3(3a² - 4a + 1) > 0 となるのは a < 1/3 または a > 1 のとき。 -/
theorem disc_pos_iff (a : ℝ) : 0 < 3 * (3 * a ^ 2 - 4 * a + 1) ↔ a < 1 / 3 ∨ 1 < a := by
  rw [show 3 * (3 * a ^ 2 - 4 * a + 1) = (3 * a - 1) * (3 * (a - 1)) by ring, mul_pos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; constructor <;> linarith
    · left; constructor <;> linarith

/-- 判別式が 0 以下のとき，g(x) は単調に増加するので極値をもたない。 -/
theorem not_isLocalExtr {f : ℝ[X]} {a : ℝ} (hf : Setting f a)
    (hD : 3 * (3 * a ^ 2 - 4 * a + 1) ≤ 0) (x : ℝ) : ¬IsLocalExtr (g f) x := by
  have hmono : StrictMonoOn (g f) Set.univ :=
    NyushiMath.strictMonoOn_of_deriv_pos_of_finite convex_univ
      (fun x _ ↦ (hasDerivAt_g f x).continuousAt.continuousWithinAt) (Set.finite_singleton a)
      fun x hx ↦ by
        have : 0 < (x - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hx.2)
        rw [deriv_g hf]
        nlinarith
  have h' := hmono.mono (Set.subset_univ (Set.Icc (x - 1) (x + 1)))
  rintro (hx | hx)
  · exact NyushiMath.not_isLocalMin_of_strictMonoOn ⟨by linarith, by linarith⟩ h' hx
  · exact NyushiMath.not_isLocalMax_of_strictMonoOn ⟨by linarith, by linarith⟩ h' hx

/-- s² = 3(3a² - 4a + 1) とすると，g'(x) = 3(x - α)(x - β)，α = a - s/3，β = a + s/3。 -/
theorem deriv_g_eq_mul {f : ℝ[X]} {a s : ℝ} (hf : Setting f a)
    (hs : s ^ 2 = 3 * (3 * a ^ 2 - 4 * a + 1)) (x : ℝ) :
    deriv (g f) x = 3 * (x - (a - s / 3)) * (x - (a + s / 3)) := by
  rw [deriv_g hf]
  linear_combination (1 / 3) * hs

/-- 増減表：s > 0，s² = 3(3a² - 4a + 1) のとき，g(x) は x ≦ α で増加，α ≦ x ≦ β で減少する
（α = a - s/3，β = a + s/3）。 -/
theorem strictMonoOn_strictAntiOn {f : ℝ[X]} {a s : ℝ} (hf : Setting f a) (hs₀ : 0 < s)
    (hs : s ^ 2 = 3 * (3 * a ^ 2 - 4 * a + 1)) :
    StrictMonoOn (g f) (Set.Iic (a - s / 3)) ∧
      StrictAntiOn (g f) (Set.Icc (a - s / 3) (a + s / 3)) := by
  have hc (D : Set ℝ) : ContinuousOn (g f) D :=
    fun x _ ↦ (hasDerivAt_g f x).continuousAt.continuousWithinAt
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Iic _) (hc _) fun x hx ↦ ?_
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [deriv_g_eq_mul hf hs]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc _) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [deriv_g_eq_mul hf hs]
    exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])

/-- 増減表から，g(x) は x = α = a - s/3 で極大となる。 -/
theorem isLocalMax_g {f : ℝ[X]} {a s : ℝ} (hf : Setting f a) (hs₀ : 0 < s)
    (hs : s ^ 2 = 3 * (3 * a ^ 2 - 4 * a + 1)) : IsLocalMax (g f) (a - s / 3) := by
  obtain ⟨h₁, h₂⟩ := strictMonoOn_strictAntiOn hf hs₀ hs
  have hlt : a - s / 3 < a + s / 3 := by linarith
  filter_upwards [Iio_mem_nhds hlt] with x hx
  rcases le_total x (a - s / 3) with h | h
  · exact h₁.monotoneOn h Set.self_mem_Iic h
  · exact h₂.antitoneOn (Set.left_mem_Icc.2 hlt.le) ⟨h, le_of_lt hx⟩ h

/-- g(x) - g(α) = (x - α)²{x - (3a - 2α)}，3a - 2α = a + 2s/3（α = a - s/3）。 -/
theorem g_sub_eq {f : ℝ[X]} {a s : ℝ} (hf : Setting f a)
    (hs : s ^ 2 = 3 * (3 * a ^ 2 - 4 * a + 1)) (x : ℝ) :
    g f x - g f (a - s / 3) = (x - (a - s / 3)) ^ 2 * (x - (a + 2 * s / 3)) := by
  simp only [g_eq hf]
  linear_combination (x - (a - s / 3)) / 3 * hs

/-- (2)(ii) (き)(く) g(x) が極値をもつための必要十分条件は a < 1/3 または a > 1。このとき，
(け) g(x) が極大値 M をとる x は a - √(3(3a² - 4a + 1))/3 だけで，(こ) 方程式 g(x) = M の解は
この x と x = a + 2√(3(3a² - 4a + 1))/3 である。 -/
theorem part2_2 {f : ℝ[X]} {a : ℝ} (hf : Setting f a) :
    ((∃ x, IsLocalExtr (g f) x) ↔ a < 1 / 3 ∨ 1 < a) ∧
      (a < 1 / 3 ∨ 1 < a →
        {x | IsLocalMax (g f) x} = {a - √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3} ∧
          {x | g f x = g f (a - √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3)} =
            {a - √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3,
              a + 2 * √(3 * (3 * a ^ 2 - 4 * a + 1)) / 3}) := by
  rw [← disc_pos_iff]
  have hpos (hD : 0 < 3 * (3 * a ^ 2 - 4 * a + 1)) := Real.sqrt_pos.2 hD
  have hsq (hD : 0 < 3 * (3 * a ^ 2 - 4 * a + 1)) := Real.sq_sqrt hD.le
  refine ⟨⟨fun ⟨x, hx⟩ ↦ ?_, fun hD ↦ ⟨_, .inr (isLocalMax_g hf (hpos hD) (hsq hD))⟩⟩,
    fun hD ↦ ?_⟩
  · by_contra hD
    exact not_isLocalExtr hf (not_lt.1 hD) x hx
  replace hpos := hpos hD
  replace hsq := hsq hD
  set s := √(3 * (3 * a ^ 2 - 4 * a + 1))
  constructor
  · ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ isLocalMax_g hf hpos hsq⟩
    -- 極大となる x では g'(x) = 0，つまり x = α，β。x = β では極大でない。
    have h0 : 3 * (x - (a - s / 3)) * (x - (a + s / 3)) = 0 :=
      (deriv_g_eq_mul hf hsq x).symm.trans (IsLocalMax.deriv_eq_zero hx)
    rcases mul_eq_zero.1 h0 with h | h
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left three_ne_zero)
    · obtain rfl := sub_eq_zero.1 h
      exact absurd hx (NyushiMath.not_isLocalMax_of_strictAntiOn ⟨by linarith, le_rfl⟩
        (strictMonoOn_strictAntiOn hf hpos hsq).2)
  · ext x
    rw [Set.mem_ofPred_eq, ← sub_eq_zero, g_sub_eq hf hsq, mul_eq_zero, sq_eq_zero_iff,
      sub_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- 曲線 y = g(x) 上の点 (t, g(t)) における接線：点 (t, g(t)) を通り，傾きが微分係数 g'(t) の直線。 -/
noncomputable def tangent (f : ℝ[X]) (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv (g f) t * (p.1 - t) + g f t}

/-- F(a) = ∫₀ᵃ {g(x) - (さ)x - (し) - 2(x - a)} e^(-(x - a)²/2) dx
（(さ)(し) の値 -3a² + 4a - 1，a³ を代入）。 -/
noncomputable def F (f : ℝ[X]) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, (g f x - (-3 * a ^ 2 + 4 * a - 1) * x - a ^ 3 - 2 * (x - a)) *
    Real.exp (-(x - a) ^ 2 / 2)

/-- (2)(iii) の対象：a（と (2) の設定を満たす f(x)）を動かしたときの F(a) の値全体。 -/
def FValues : Set ℝ := {y | ∃ f a, Setting f a ∧ F f a = y}

/-- (さ)(し) 点 (a, g(a)) における接線は y = (-3a² + 4a - 1)x + a³。 -/
theorem tangent_eq {f : ℝ[X]} {a : ℝ} (hf : Setting f a) :
    tangent f a = {p | p.2 = (-3 * a ^ 2 + 4 * a - 1) * p.1 + a ^ 3} := by
  ext p
  rw [tangent, Set.mem_ofPred_eq, Set.mem_ofPred_eq, deriv_g hf, g_eq hf]
  ring_nf

/-- g(x) - (接線) - 2(x - a) = (x - a)³ - 2(x - a)。 -/
theorem g_sub_tangent {f : ℝ[X]} {a : ℝ} (hf : Setting f a) (x : ℝ) :
    g f x - (-3 * a ^ 2 + 4 * a - 1) * x - a ^ 3 - 2 * (x - a) = (x - a) ^ 3 - 2 * (x - a) := by
  rw [g_eq hf]
  ring

/-- e^(-(x - a)²/2) の導関数は -(x - a)e^(-(x - a)²/2)。 -/
theorem hasDerivAt_exp (a x : ℝ) : HasDerivAt (fun x ↦ Real.exp (-(x - a) ^ 2 / 2))
    (-(x - a) * Real.exp (-(x - a) ^ 2 / 2)) x := by
  refine ((((hasDerivAt_id x).sub_const a).pow 2).neg.div_const 2).exp.congr_deriv ?_
  simp only [id]
  norm_num
  ring

/-- (す) {-(x - a)² + 2}・{e^(-(x - a)²/2)}' とみて部分積分すると，F(a) = a²e^(-a²/2)。 -/
theorem F_eq {f : ℝ[X]} {a : ℝ} (hf : Setting f a) : F f a = a ^ 2 * Real.exp (-a ^ 2 / 2) := by
  have hu (x : ℝ) : HasDerivAt (fun x ↦ -(x - a) ^ 2 + 2) (2 * (-(x - a))) x := by
    refine ((((hasDerivAt_id x).sub_const a).pow 2).neg.add_const 2).congr_deriv ?_
    norm_num
    ring
  calc F f a = ∫ x in (0 : ℝ)..a,
        (-(x - a) ^ 2 + 2) * (-(x - a) * Real.exp (-(x - a) ^ 2 / 2)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [g_sub_tangent hf]
        ring
    _ = 2 - (-a ^ 2 + 2) * Real.exp (-a ^ 2 / 2) -
          ∫ x in (0 : ℝ)..a, 2 * (-(x - a) * Real.exp (-(x - a) ^ 2 / 2)) := by
        rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hu x)
          (fun x _ ↦ hasDerivAt_exp a x) (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp only [sub_self, zero_sub, neg_sq, mul_assoc]
        norm_num
    _ = a ^ 2 * Real.exp (-a ^ 2 / 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_exp a x)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp only [sub_self, zero_sub, neg_sq]
        norm_num
        ring

/-- (a²e^(-a²/2))' = a(2 - a²)e^(-a²/2)。 -/
theorem deriv_sq_mul_exp (a : ℝ) : deriv (fun a : ℝ ↦ a ^ 2 * Real.exp (-a ^ 2 / 2)) a =
    a * (2 - a ^ 2) * Real.exp (-a ^ 2 / 2) := by
  have he : HasDerivAt (fun a : ℝ ↦ Real.exp (-a ^ 2 / 2)) (-a * Real.exp (-a ^ 2 / 2)) a := by
    simpa using hasDerivAt_exp 0 a
  refine ((hasDerivAt_pow 2 a).mul he).deriv.trans ?_
  norm_num
  ring

/-- a = √2 のとき a²e^(-a²/2) = 2/e。 -/
theorem sq_mul_exp_sqrt_two : √2 ^ 2 * Real.exp (-√2 ^ 2 / 2) = 2 / Real.exp 1 := by
  rw [Real.sq_sqrt zero_le_two, neg_div, div_self two_ne_zero, Real.exp_neg, div_eq_mul_inv]

/-- 増減表から a²e^(-a²/2) ≦ 2/e（a ≧ 0 では a = √2 で最大。a < 0 は偶関数であることによる）。 -/
theorem sq_mul_exp_le (a : ℝ) : a ^ 2 * Real.exp (-a ^ 2 / 2) ≤ 2 / Real.exp 1 := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hc (D : Set ℝ) : ContinuousOn (fun a : ℝ ↦ a ^ 2 * Real.exp (-a ^ 2 / 2)) D := by fun_prop
  have h₁ : StrictMonoOn (fun a : ℝ ↦ a ^ 2 * Real.exp (-a ^ 2 / 2)) (Set.Icc 0 √2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc _) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [deriv_sq_mul_exp]
    have : 0 < 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_pos (mul_pos hx.1 this) (Real.exp_pos _)
  have h₂ : StrictAntiOn (fun a : ℝ ↦ a ^ 2 * Real.exp (-a ^ 2 / 2)) (Set.Ici √2) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (hc _) fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [deriv_sq_mul_exp]
    have : 2 - x ^ 2 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hs.trans hx) this) (Real.exp_pos _)
  rw [← sq_mul_exp_sqrt_two, ← sq_abs a]
  rcases le_total |a| √2 with h | h
  · exact h₁.monotoneOn ⟨abs_nonneg a, h⟩ ⟨hs.le, le_rfl⟩ h
  · exact h₂.antitoneOn Set.self_mem_Ici h h

/-- (2)(iii) (さ)(し) 点 (a, g(a)) における接線の方程式は y = (-3a² + 4a - 1)x + a³，
(す) F(a) = a²e^(-a²/2)，(せ) F(a) の最大値は 2/e。 -/
theorem part2_3 :
    (∀ f a, Setting f a →
      tangent f a = {p | p.2 = (-3 * a ^ 2 + 4 * a - 1) * p.1 + a ^ 3} ∧
        F f a = a ^ 2 * Real.exp (-a ^ 2 / 2)) ∧
      IsGreatest FValues (2 / Real.exp 1) := by
  refine ⟨fun f a hf ↦ ⟨tangent_eq hf, F_eq hf⟩, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_setting √2
    exact ⟨f, √2, hf, (F_eq hf).trans sq_mul_exp_sqrt_two⟩
  · rintro _ ⟨f, a, hf, rfl⟩
    rw [F_eq hf]
    exact sq_mul_exp_le a

namespace Alt.InfiniteRoots

/-- H(x) は n 次式（n ≧ 1）で，x → ∞ のとき |H(x)| → ∞ となるので，無限個の異なる値をとる。 -/
theorem infinite_range_eval {H : ℝ[X]} (hH : 0 < H.degree) :
    (Set.range fun x ↦ H.eval x).Infinite := fun hfin ↦ by
  obtain ⟨M, hM⟩ := (hfin.image abs).bddAbove
  obtain ⟨x, hx⟩ := ((H.abs_tendsto_atTop hH).eventually_gt_atTop M).exists
  exact absurd (hM ⟨_, ⟨x, rfl⟩, rfl⟩) (not_le.2 hx)

/-- (1)(ii) 別解（因数定理）：G(x) = 0 は H(x) のとる無限個の値をすべて解にもつので，G(x) は
零多項式で，aₘ = … = a₀ = 0 となる。 -/
theorem part1_2 {m n : ℕ} (hn : 1 ≤ n) {a b : ℕ → ℝ} (hb : b n ≠ 0)
    (h : ∀ x : ℝ, ∑ i ∈ Finset.range (m + 1),
      a i * (∑ j ∈ Finset.range (n + 1), b j * x ^ j) ^ i = 0) :
    ∀ i ≤ m, a i = 0 := by
  have hH : 0 < (∑ j ∈ Finset.range (n + 1), C (b j) * X ^ j : ℝ[X]).degree :=
    (Nat.cast_pos.2 hn).trans_le
      (le_degree_of_ne_zero (by rwa [coeff_sum_C_mul_X_pow b le_rfl]))
  have hG : (∑ i ∈ Finset.range (m + 1), C (a i) * X ^ i : ℝ[X]) = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((infinite_range_eval hH).mono ?_)
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, IsRoot.def, eval_sum_C_mul_X_pow]
    simpa only [eval_sum_C_mul_X_pow] using h x
  intro i hi
  rw [← coeff_sum_C_mul_X_pow a hi, hG, coeff_zero]

end Alt.InfiniteRoots

namespace Alt.Substitution

/-- u = -(x - a)²/2 とおく置換積分で F(a) = ∫ (2u + 2)eᵘ du（u は -a²/2 から 0 まで）。 -/
theorem F_eq_integral {f : ℝ[X]} {a : ℝ} (hf : Setting f a) :
    F f a = ∫ u in (-a ^ 2 / 2)..0, (2 * u + 2) * Real.exp u := by
  have hu (x : ℝ) : HasDerivAt (fun x ↦ -(x - a) ^ 2 / 2) (-(x - a)) x := by
    refine ((((hasDerivAt_id x).sub_const a).pow 2).neg.div_const 2).congr_deriv ?_
    norm_num
    ring
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := a) (fun x _ ↦ hu x)
    (by fun_prop) (by fun_prop : Continuous fun u : ℝ ↦ (2 * u + 2) * Real.exp u)
  simp only [sub_self, zero_sub, neg_sq, Function.comp_apply] at hsub
  rw [zero_pow two_ne_zero, neg_zero, zero_div] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [g_sub_tangent hf]
  ring

/-- (2ueᵘ)' = (2u + 2)eᵘ なので，F(a) = [2ueᵘ] = a²e^(-a²/2)。 -/
theorem F_eq {f : ℝ[X]} {a : ℝ} (hf : Setting f a) : F f a = a ^ 2 * Real.exp (-a ^ 2 / 2) := by
  have hd (u : ℝ) : HasDerivAt (fun u ↦ 2 * u * Real.exp u) ((2 * u + 2) * Real.exp u) u := by
    refine (((hasDerivAt_id u).const_mul 2).mul (Real.hasDerivAt_exp u)).congr_deriv ?_
    simp only [id]
    ring
  rw [F_eq_integral hf, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- t = a²/2 とおくと，eᵗ⁻¹ ≧ t（y = eˣ の接線 y = x + 1 との比較）から
a²e^(-a²/2) = 2te⁻ᵗ ≦ 2/e。 -/
theorem sq_mul_exp_le (a : ℝ) : a ^ 2 * Real.exp (-a ^ 2 / 2) ≤ 2 / Real.exp 1 := by
  have ht : a ^ 2 / 2 ≤ Real.exp (a ^ 2 / 2 - 1) := by
    linarith [Real.add_one_le_exp (a ^ 2 / 2 - 1)]
  calc a ^ 2 * Real.exp (-a ^ 2 / 2) = 2 * (a ^ 2 / 2 * Real.exp (-a ^ 2 / 2)) := by ring
    _ ≤ 2 * (Real.exp (a ^ 2 / 2 - 1) * Real.exp (-a ^ 2 / 2)) := by gcongr
    _ = 2 / Real.exp 1 := by
        rw [← Real.exp_add, show a ^ 2 / 2 - 1 + -a ^ 2 / 2 = -1 by ring, Real.exp_neg,
          div_eq_mul_inv]

/-- (2)(iii) 別解（置換積分と接線の不等式）：(さ)(し) 点 (a, g(a)) における接線の方程式は
y = (-3a² + 4a - 1)x + a³，(す) F(a) = a²e^(-a²/2)，(せ) F(a) の最大値は 2/e。 -/
theorem part2_3 :
    (∀ f a, Setting f a →
      tangent f a = {p | p.2 = (-3 * a ^ 2 + 4 * a - 1) * p.1 + a ^ 3} ∧
        F f a = a ^ 2 * Real.exp (-a ^ 2 / 2)) ∧
      IsGreatest FValues (2 / Real.exp 1) := by
  refine ⟨fun f a hf ↦ ⟨tangent_eq hf, F_eq hf⟩, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_setting √2
    exact ⟨f, √2, hf, (F_eq hf).trans sq_mul_exp_sqrt_two⟩
  · rintro _ ⟨f, a, hf, rfl⟩
    rw [F_eq hf]
    exact sq_mul_exp_le a

end Alt.Substitution

end NyushiMath.Keio.Y2025.Medicine.Problem03
