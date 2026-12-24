module

public import Mathlib
import NyushiMath.Lib.Apollonius
import NyushiMath.Lib.InclusionExclusion

/-!
# 慶應義塾大学 2025年度入試 理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem01

open Complex

/-! ### (1) -/

/-- 両辺を2乗し，|w|² = w w̄ で展開して整理すると，|z + i|² = 4|z - √3|² は
|z - (4√3 + i)/3|² = (4/3)² と同値。 -/
theorem sq_eq_iff (z : ℂ) :
    ‖z + I‖ ^ 2 = (2 * ‖z - √3‖) ^ 2 ↔ ‖z - (4 * √3 + I) / 3‖ ^ 2 = (4 / 3) ^ 2 := by
  have h3 : (√3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [← ofReal_inj, ← ofReal_inj (z := _ ^ 2) (w := (4 / 3) ^ 2)]
  push_cast
  rw [mul_pow, ← mul_conj', ← mul_conj', ← mul_conj']
  simp only [map_add, map_sub, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat]
  constructor <;> intro h
  · linear_combination -1 / 3 * h + 4 / 9 * h3 - 4 / 9 * I_sq
  · linear_combination -3 * h + 4 / 3 * h3 - 4 / 3 * I_sq

/-- (1) (ア) 中心 (4√3 + i)/3，(イ) 半径 4/3：方程式 |z + i| = 2|z - √3| を満たす点 z 全体は，
中心 (4√3 + i)/3，半径 4/3 の円である。 -/
theorem part1 :
    {z : ℂ | ‖z + I‖ = 2 * ‖z - √3‖} = {z | ‖z - (4 * √3 + I) / 3‖ = 4 / 3} := by
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), sq_eq_iff,
    sq_eq_sq₀ (norm_nonneg _) (by norm_num)]

/-! ### (2) -/

/-- a_n：1 から n までの自然数の中で 6 または 8 または 9 で割り切れるものの個数。 -/
def a (n : ℕ) : ℕ := Finset.card {k ∈ Finset.Icc 1 n | 6 ∣ k ∨ 8 ∣ k ∨ 9 ∣ k}

/-- a_{n+1} は，n + 1 が 6，8，9 のどれかで割り切れるときだけ a_n より 1 大きい。 -/
theorem a_succ (n : ℕ) :
    a (n + 1) = a n + if 6 ∣ n + 1 ∨ 8 ∣ n + 1 ∨ 9 ∣ n + 1 then 1 else 0 := by
  simp only [a, Finset.card_filter]
  exact Finset.sum_Icc_succ_top (by omega) _

/-- 6，8，9 の最小公倍数は 72 で，1 から 72 までの中に 6，8，9 のどれかで割り切れるものは 22 個ある。
以後も連続する 72 個の自然数ごとに 22 個ずつある。 -/
theorem a_add_period (n : ℕ) : a (n + 72) = a n + 22 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : (6 ∣ n + 72 + 1 ∨ 8 ∣ n + 72 + 1 ∨ 9 ∣ n + 72 + 1) ↔
        (6 ∣ n + 1 ∨ 8 ∣ n + 1 ∨ 9 ∣ n + 1) := by omega
    rw [show n + 1 + 72 = n + 72 + 1 by ring, a_succ (n + 72), a_succ n, ih]
    simp only [h]
    ring

/-- 72 で割った商 q と余り r で，a_{72q+r} = 22q + a_r。 -/
theorem a_mul_add (q r : ℕ) : a (72 * q + r) = 22 * q + a r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show 72 * (q + 1) + r = 72 * q + r + 72 by ring, a_add_period, ih]; ring

/-- a_n は n について単調に増加する。 -/
theorem a_mono : Monotone a :=
  monotone_nat_of_le_succ fun n ↦ by rw [a_succ]; exact Nat.le_add_right _ _

/-- (2) (ウ) a₃₀ = 9，(エ) a_n = 1000 を満たす最大の n は 3275。 -/
theorem part2 : a 30 = 9 ∧ IsGreatest {n | a n = 1000} 3275 := by
  -- 1000 = 22・45 + 10 で，11 番目に小さいものは 36
  have h35 : a 35 = 10 := by decide
  have h36 : a 36 = 11 := by decide
  refine ⟨by decide, ?_, fun n hn ↦ ?_⟩
  · change a (72 * 45 + 35) = 1000
    rw [a_mul_add, h35]
  · by_contra! h
    have h₁ : a (72 * 45 + 36) ≤ a n := a_mono (by omega)
    rw [a_mul_add, h36, show a n = 1000 from hn] at h₁
    omega

/-! ### (3) -/

/-- 関数 g(x) = x³ + x。 -/
def g (x : ℝ) : ℝ := x ^ 3 + x

/-- h は g の微分可能な逆関数 g⁻¹：すべての実数 x で h(g(x)) = x，g(h(x)) = x。 -/
def IsInverse (h : ℝ → ℝ) : Prop :=
  Function.LeftInverse h g ∧ Function.RightInverse h g ∧ Differentiable ℝ h

/-- 条件：関数 t²x² - f(g⁻¹(x)) は x = t³ + t で極値をとる（h は g⁻¹）。 -/
def HasExtremum (f h : ℝ → ℝ) (t : ℝ) : Prop :=
  IsLocalExtr (fun x ↦ t ^ 2 * x ^ 2 - f (h x)) (t ^ 3 + t)

/-- g'(x) = 3x² + 1。 -/
theorem hasDerivAt_g (x : ℝ) : HasDerivAt g (3 * x ^ 2 + 1) x :=
  ((hasDerivAt_pow 3 x).fun_add (hasDerivAt_id' x)).congr_deriv (by norm_num)

/-- g'(x) > 0 なので，g は単調に増加する。 -/
theorem strictMono_g : StrictMono g :=
  strictMono_of_hasDerivAt_pos hasDerivAt_g fun x ↦ by positivity

/-- g はすべての実数値をとる（中間値の定理）。 -/
theorem surjective_g : Function.Surjective g := fun y ↦ by
  have hc : Continuous g := by unfold g; fun_prop
  have h₀ : 0 ≤ |y| ^ 3 := by positivity
  refine mem_range_of_exists_le_of_exists_ge hc ⟨-|y|, ?_⟩ ⟨|y|, ?_⟩
  · rw [g, Odd.neg_pow (by decide)]
    linarith [neg_abs_le y]
  · rw [g]
    linarith [le_abs_self y]

/-- g は微分可能な逆関数をもつ。 -/
theorem exists_isInverse : ∃ h, IsInverse h := by
  let e := strictMono_g.orderIsoOfSurjective g surjective_g
  have hr : Function.RightInverse e.symm g := e.apply_symm_apply
  refine ⟨e.symm, e.symm_apply_apply, hr, fun x ↦ ?_⟩
  exact (HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hasDerivAt_g _)
    (by positivity) (.of_forall hr)).differentiableAt

/-- 6t⁷ + 8t⁵ + 2t³ の原始関数の1つは (3/4)t⁸ + (4/3)t⁶ + (1/2)t⁴ - 2。 -/
theorem hasDerivAt_antideriv (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 / 4 * t ^ 8 + 4 / 3 * t ^ 6 + 1 / 2 * t ^ 4 - 2)
      (6 * t ^ 7 + 8 * t ^ 5 + 2 * t ^ 3) t := by
  refine ((((hasDerivAt_pow 8 t).const_mul (3 / 4)).fun_add
    ((hasDerivAt_pow 6 t).const_mul (4 / 3))).fun_add
    ((hasDerivAt_pow 4 t).const_mul (1 / 2))).sub_const 2 |>.congr_deriv ?_
  push_cast
  ring

/-- f(s) = (3/4)s⁸ + (4/3)s⁶ + (1/2)s⁴ - 2 のとき，t²g(s)² - f(s) は s = t で最大になる。 -/
theorem sub_antideriv_le (t s : ℝ) :
    t ^ 2 * g s ^ 2 - (3 / 4 * s ^ 8 + 4 / 3 * s ^ 6 + 1 / 2 * s ^ 4 - 2) ≤
      t ^ 2 * g t ^ 2 - (3 / 4 * t ^ 8 + 4 / 3 * t ^ 6 + 1 / 2 * t ^ 4 - 2) := by
  have h : 0 ≤ (t ^ 2 - s ^ 2) ^ 2 * (3 / 4 * (s ^ 2) ^ 2 + 1 / 2 * s ^ 2 * t ^ 2 +
    1 / 4 * (t ^ 2) ^ 2 + 4 / 3 * s ^ 2 + 2 / 3 * t ^ 2 + 1 / 2) := by positivity
  simp only [g]
  linarith

/-- g の微分可能な逆関数 h に対して，(3) の条件をすべて満たす f が存在する：任意の t に対して極値の条件を
満たし，f(0) = -2 となる微分可能な関数 f がある。 -/
theorem exists_hasExtremum {h : ℝ → ℝ} (hh : IsInverse h) :
    ∃ f, Differentiable ℝ f ∧ (∀ t, HasExtremum f h t) ∧ f 0 = -2 := by
  refine ⟨_, fun t ↦ (hasDerivAt_antideriv t).differentiableAt, fun t ↦ ?_, by norm_num⟩
  refine Or.inr (.of_forall fun x ↦ ?_)
  have := sub_antideriv_le t (h x)
  rw [hh.2.1 x] at this
  change t ^ 2 * x ^ 2 - _ ≤ t ^ 2 * g t ^ 2 - (3 / 4 * h (g t) ^ 8 + 4 / 3 * h (g t) ^ 6 +
    1 / 2 * h (g t) ^ 4 - 2)
  rwa [hh.1 t]

/-- g(g⁻¹(x)) = x の両辺を x で微分して，{g⁻¹(x)}' = 1/(3{g⁻¹(x)}² + 1)。 -/
theorem hasDerivAt_inverse {h : ℝ → ℝ} (hh : IsInverse h) (x : ℝ) :
    HasDerivAt h (3 * h x ^ 2 + 1)⁻¹ x := by
  have hd := (hh.2.2 x).hasDerivAt
  have h₁ : HasDerivAt (fun x ↦ x) ((3 * h x ^ 2 + 1) * deriv h x) x :=
    ((hasDerivAt_g (h x)).comp x hd).congr_of_eventuallyEq (.of_forall fun y ↦ (hh.2.1 y).symm)
  rwa [eq_inv_of_mul_eq_one_right (h₁.unique (hasDerivAt_id' x))] at hd

/-- (オ) x = t³ + t で極値をとるとき，そこでの微分係数 2t²(t³ + t) - f'(t)/(3t² + 1) が 0 なので，
f'(t) = 6t⁷ + 8t⁵ + 2t³。 -/
theorem deriv_eq_of_hasExtremum {f h : ℝ → ℝ} (hf : Differentiable ℝ f) (hh : IsInverse h) {t : ℝ}
    (ht : HasExtremum f h t) : deriv f t = 6 * t ^ 7 + 8 * t ^ 5 + 2 * t ^ 3 := by
  have hgt : h (t ^ 3 + t) = t := hh.1 t
  have hd := ((hasDerivAt_pow 2 (t ^ 3 + t)).const_mul (t ^ 2)).fun_sub
    ((hf (h (t ^ 3 + t))).hasDerivAt.comp _ (hasDerivAt_inverse hh (t ^ 3 + t)))
  rw [hgt] at hd
  have h₀ := IsLocalExtr.hasDerivAt_eq_zero ht hd
  have hne : 3 * t ^ 2 + 1 ≠ 0 := by positivity
  field_simp at h₀
  push_cast at h₀
  linear_combination -h₀

/-- (カ) すべての t で f'(t) = 6t⁷ + 8t⁵ + 2t³ のとき，f(1) - f(0) = ∫₀¹ f'(t) dt = 31/12。 -/
theorem sub_eq_of_deriv_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hd : ∀ t, deriv f t = 6 * t ^ 7 + 8 * t ^ 5 + 2 * t ^ 3) : f 1 - f 0 = 31 / 12 := by
  rw [← intervalIntegral.integral_deriv_eq_sub' f rfl (fun x _ ↦ hf x)
    (by rw [funext hd]; fun_prop), funext hd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_antideriv t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- (3) (オ) 定数 t に対して，t²x² - f(g⁻¹(x)) が x = t³ + t で極値をとるとき，
f'(t) = 6t⁷ + 8t⁵ + 2t³，(カ) 任意の定数 t に対してそうなるとき，f(0) = -2 ならば f(1) = 7/12。 -/
theorem part3 {f h : ℝ → ℝ} (hf : Differentiable ℝ f) (hh : IsInverse h) :
    (∀ t, HasExtremum f h t → deriv f t = 6 * t ^ 7 + 8 * t ^ 5 + 2 * t ^ 3) ∧
      ((∀ t, HasExtremum f h t) → f 0 = -2 → f 1 = 7 / 12) := by
  refine ⟨fun t ↦ deriv_eq_of_hasExtremum hf hh, fun hext h0 ↦ ?_⟩
  linarith [sub_eq_of_deriv_eq hf fun t ↦ deriv_eq_of_hasExtremum hf hh (hext t)]

/-! ### 別解 -/

namespace Alt.Coordinate

/-- (1) 別解（実部と虚部の計算）：z = x + yi とおいて両辺を2乗すると，
(x - 4√3/3)² + (y - 1/3)² = 16/9 になる。 -/
theorem part1 :
    {z : ℂ | ‖z + I‖ = 2 * ‖z - √3‖} = {z | ‖z - (4 * √3 + I) / 3‖ = 4 / 3} := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    ← sq_eq_sq₀ (norm_nonneg (z - (4 * √3 + I) / 3)) (by positivity), mul_pow]
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re,
    ofReal_im, div_ofNat_re, div_ofNat_im, mul_re, mul_im, re_ofNat, im_ofNat]
  constructor <;> intro h
  · linear_combination -1 / 3 * h + 4 / 9 * h3
  · linear_combination -3 * h + 4 / 3 * h3

end Alt.Coordinate

namespace Alt.Apollonius

/-- (1) 別解（アポロニウスの円）：A(-i)，B(√3) からの距離の比が 2 : 1 である点の軌跡は，中心
(-i - 4√3)/(1 - 4)，半径 2AB/3 の円で，AB = 2。 -/
theorem part1 :
    {z : ℂ | ‖z + I‖ = 2 * ‖z - √3‖} = {z | ‖z - (4 * √3 + I) / 3‖ = 4 / 3} := by
  have hAB : ‖-I - (√3 : ℂ)‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, normSq_apply]
    norm_num
  have h := NyushiMath.setOf_norm_sub_eq_mul_norm_sub (k := 2) (by norm_num) (by norm_num) (-I) √3
  have hc : (-I - ((2 : ℝ) : ℂ) ^ 2 * √3) / (1 - ((2 : ℝ) : ℂ) ^ 2) = (4 * √3 + I) / 3 := by
    push_cast
    ring
  rw [hc, hAB, show (2 : ℝ) * 2 / |1 - 2 ^ 2| = 4 / 3 by norm_num] at h
  simpa only [sub_neg_eq_add] using h

end Alt.Apollonius

namespace Alt.InclusionExclusion

/-- 1 から n までの自然数の中で d で割り切れるものは ⌊n/d⌋ 個。 -/
theorem ncard_dvd (n d : ℕ) : {k | k ∈ Finset.Icc 1 n ∧ d ∣ k}.ncard = n / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div n d, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp [Nat.succ_le_iff]

/-- a_n = ⌊n/6⌋ + ⌊n/8⌋ + ⌊n/9⌋ - ⌊n/24⌋ - ⌊n/18⌋（8 と 9 の公倍数と，6，8，9 の公倍数は，どちらも
72 の倍数で打ち消し合う）。 -/
theorem a_eq (n : ℕ) :
    (a n : ℤ) = (n / 6 : ℕ) + (n / 8 : ℕ) + (n / 9 : ℕ) - (n / 24 : ℕ) - (n / 18 : ℕ) := by
  have hfin (d : ℕ) : {k | k ∈ Finset.Icc 1 n ∧ d ∣ k}.Finite :=
    (Finset.finite_toSet (Finset.Icc 1 n)).subset fun _ hk ↦ hk.1
  have h := NyushiMath.ncard_union_three (hfin 6) (hfin 8) (hfin 9)
  have h₀ : (a n) = ({k | k ∈ Finset.Icc 1 n ∧ 6 ∣ k} ∪ {k | k ∈ Finset.Icc 1 n ∧ 8 ∣ k} ∪
      {k | k ∈ Finset.Icc 1 n ∧ 9 ∣ k}).ncard := by
    rw [a, ← Set.ncard_coe_finset]
    congr 1
    ext k
    simp only [Finset.coe_filter, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have h₁ : {k | k ∈ Finset.Icc 1 n ∧ 6 ∣ k} ∩ {k | k ∈ Finset.Icc 1 n ∧ 8 ∣ k} =
      {k | k ∈ Finset.Icc 1 n ∧ 24 ∣ k} := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc]; omega
  have h₂ : {k | k ∈ Finset.Icc 1 n ∧ 8 ∣ k} ∩ {k | k ∈ Finset.Icc 1 n ∧ 9 ∣ k} =
      {k | k ∈ Finset.Icc 1 n ∧ 72 ∣ k} := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc]; omega
  have h₃ : {k | k ∈ Finset.Icc 1 n ∧ 9 ∣ k} ∩ {k | k ∈ Finset.Icc 1 n ∧ 6 ∣ k} =
      {k | k ∈ Finset.Icc 1 n ∧ 18 ∣ k} := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc]; omega
  have h₄ : {k | k ∈ Finset.Icc 1 n ∧ 24 ∣ k} ∩ {k | k ∈ Finset.Icc 1 n ∧ 9 ∣ k} =
      {k | k ∈ Finset.Icc 1 n ∧ 72 ∣ k} := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Icc]; omega
  rw [← h₀, h₁, h₂, h₃, h₄] at h
  simp only [ncard_dvd] at h
  linarith

/-- (2) 別解（包除原理）：a_n = ⌊n/6⌋ + ⌊n/8⌋ + ⌊n/9⌋ - ⌊n/24⌋ - ⌊n/18⌋ に代入すると a₃₀ = 9，
a₃₂₇₅ = 1000，a₃₂₇₆ = 1001 で，a_n は n について単調に増加する。 -/
theorem part2 : a 30 = 9 ∧ IsGreatest {n | a n = 1000} 3275 := by
  have h30 := a_eq 30
  have h3275 := a_eq 3275
  have h3276 := a_eq 3276
  norm_num at h30 h3275 h3276
  refine ⟨by exact_mod_cast h30, by exact_mod_cast h3275, fun n hn ↦ ?_⟩
  by_contra! h
  have h₁ : a 3276 ≤ a n := a_mono h
  rw [show a n = 1000 from hn] at h₁
  omega

end Alt.InclusionExclusion

namespace Alt.Substitution

/-- x = g(y) と置き換えると，x の関数 t²x² - f(g⁻¹(x)) が x = t³ + t で極値をとるとき，y の関数
t²g(y)² - f(y) は y = t で極値をとる。 -/
theorem isLocalExtr_of_hasExtremum {f h : ℝ → ℝ} (hh : IsInverse h) {t : ℝ}
    (ht : HasExtremum f h t) : IsLocalExtr (fun y ↦ t ^ 2 * g y ^ 2 - f y) t := by
  have h₁ : IsLocalExtr ((fun x ↦ t ^ 2 * x ^ 2 - f (h x)) ∘ g) t :=
    IsExtrFilter.comp_of_tendsto ht (hasDerivAt_g t).continuousAt
  simpa only [Function.comp_def, hh.1 _] using h₁

/-- (オ) y の関数 t²g(y)² - f(y) の y = t での微分係数 2t²(t³ + t)(3t² + 1) - f'(t) が 0 なので，
f'(t) = 6t⁷ + 8t⁵ + 2t³。 -/
theorem deriv_eq_of_hasExtremum {f h : ℝ → ℝ} (hf : Differentiable ℝ f) (hh : IsInverse h) {t : ℝ}
    (ht : HasExtremum f h t) : deriv f t = 6 * t ^ 7 + 8 * t ^ 5 + 2 * t ^ 3 := by
  have h₀ := (isLocalExtr_of_hasExtremum hh ht).hasDerivAt_eq_zero
    ((((hasDerivAt_g t).fun_pow 2).const_mul (t ^ 2)).fun_sub (hf t).hasDerivAt)
  simp only [g] at h₀
  push_cast at h₀
  linear_combination -h₀

/-- (3) 別解（置換）：x = g(y) と置き換え，y の関数 t²g(y)² - f(y) が y = t で極値をとることから
f'(t) を求める（逆関数の微分を使わない）。 -/
theorem part3 {f h : ℝ → ℝ} (hf : Differentiable ℝ f) (hh : IsInverse h) :
    (∀ t, HasExtremum f h t → deriv f t = 6 * t ^ 7 + 8 * t ^ 5 + 2 * t ^ 3) ∧
      ((∀ t, HasExtremum f h t) → f 0 = -2 → f 1 = 7 / 12) := by
  refine ⟨fun t ↦ deriv_eq_of_hasExtremum hf hh, fun hext h0 ↦ ?_⟩
  linarith [sub_eq_of_deriv_eq hf fun t ↦ deriv_eq_of_hasExtremum hf hh (hext t)]

end Alt.Substitution

end NyushiMath.Keio.Y2025.SciEng.Problem01
