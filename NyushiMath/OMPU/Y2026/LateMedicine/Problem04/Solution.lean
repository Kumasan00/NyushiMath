module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 大阪医科薬科大学 2026年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/LateMedicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.LateMedicine.Problem04

open Real

/-- 関数 f(x) = ∫_0^√(log x) e^(t²) dt（x > 1 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := ∫ t in 0..√(log x), exp (t ^ 2)

/-- (2) の条件：g は x > 1 で連続で，p > 1，q > 1 をみたす任意の実数 p，q に対して
∫_√(log p)^√(log q) e^(x²) dx = ∫_p^q g(x) dx が成り立つ。 -/
def IsG (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ioi 1) ∧ ∀ p q, 1 < p → 1 < q →
    ∫ x in √(log p)..√(log q), exp (x ^ 2) = ∫ x in p..q, g x

/-- x > 1 のとき √(log x) > 0。 -/
theorem sqrt_log_pos {x : ℝ} (hx : 1 < x) : 0 < √(log x) := sqrt_pos.2 (log_pos hx)

/-- x > 1 のとき e^((√(log x))²) = x。 -/
theorem exp_sqrt_log_sq {x : ℝ} (hx : 1 < x) : exp (√(log x) ^ 2) = x := by
  rw [sq_sqrt (log_pos hx).le, exp_log (by linarith)]

/-- x > 1 のとき (√(log x))' = (1/x)/(2√(log x))。 -/
theorem hasDerivAt_sqrt_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun x ↦ √(log x)) (x⁻¹ / (2 * √(log x))) x :=
  (hasDerivAt_log (by linarith)).sqrt (log_pos hx).ne'

/-- √(log x) は x > 1 で連続。 -/
theorem continuousOn_sqrt_log : ContinuousOn (fun x ↦ √(log x)) (Set.Ioi 1) :=
  fun _ hx ↦ (hasDerivAt_sqrt_log hx).continuousAt.continuousWithinAt

/-- 1/(2√(log x)) は x > 1 で連続。 -/
theorem continuousOn_answer : ContinuousOn (fun x ↦ 1 / (2 * √(log x))) (Set.Ioi 1) :=
  continuousOn_const.div (continuousOn_const.mul continuousOn_sqrt_log)
    fun _ hx ↦ (mul_pos two_pos (sqrt_log_pos hx)).ne'

/-- (1) x > 1 で f は微分可能で，f'(x) = 1/(2√(log x))。 -/
theorem part1 {x : ℝ} (hx : 1 < x) : HasDerivAt f (1 / (2 * √(log x))) x := by
  have h : HasDerivAt f _ x :=
    NyushiMath.hasDerivAt_integral_comp (f := fun t ↦ exp (t ^ 2)) (by fun_prop)
      (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_sqrt_log hx)
  convert h using 1
  have hx0 : x ≠ 0 := by linarith
  have := (sqrt_log_pos hx).ne'
  rw [exp_sqrt_log_sq hx]
  field_simp
  ring

/-- ∫_√(log p)^√(log q) e^(x²) dx = f(q) - f(p)。 -/
theorem integral_eq_sub (p q : ℝ) :
    ∫ x in √(log p)..√(log q), exp (x ^ 2) = f q - f p := by
  have hint (a b : ℝ) : IntervalIntegrable (fun t ↦ exp (t ^ 2)) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  exact (intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)).symm

/-- p > 1，q > 1 をみたす2数の間の数は 1 より大きい。 -/
theorem uIcc_subset {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : Set.uIcc p q ⊆ Set.Ioi 1 :=
  Set.ordConnected_Ioi.uIcc_subset hp hq

/-- g が x > 1 で連続ならば，p > 1，x > 1 のとき d/dx ∫_p^x g(t) dt = g(x)。 -/
theorem hasDerivAt_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 1)) {p x : ℝ}
    (hp : 1 < p) (hx : 1 < x) : HasDerivAt (fun x ↦ ∫ t in p..x, g t) (g x) x := by
  simpa using NyushiMath.hasDerivAt_integral_comp_of_continuousOn isOpen_Ioi
    Set.ordConnected_Ioi hg (hasDerivAt_const x p) (hasDerivAt_id' x) hp hx

/-- (2) の等式：p > 1，q > 1 のとき
∫_√(log p)^√(log q) e^(x²) dx = ∫_p^q 1/(2√(log x)) dx（(1) の結果を p から q まで積分する）。 -/
theorem integral_exp_sq_eq {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∫ x in √(log p)..√(log q), exp (x ^ 2) = ∫ x in p..q, 1 / (2 * √(log x)) := by
  rw [integral_eq_sub, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ part1 (uIcc_subset hp hq hx))
    (continuousOn_answer.mono (uIcc_subset hp hq)).intervalIntegrable]

/-- (2) 条件をみたす連続関数 g は，g(x) = 1/(2√(log x))（x > 1）である。 -/
theorem part2 (g : ℝ → ℝ) : IsG g ↔ ∀ x, 1 < x → g x = 1 / (2 * √(log x)) := by
  constructor
  · rintro ⟨hc, hg⟩ x hx
    -- p = 2 として両辺を q で微分する
    have h : HasDerivAt (fun q ↦ f q - f 2) (g x) x := by
      refine (hasDerivAt_integral hc one_lt_two hx).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with q hq
      rw [← hg 2 q one_lt_two hq, integral_eq_sub]
    exact h.unique ((part1 hx).sub_const (f 2))
  · intro hg
    refine ⟨continuousOn_answer.congr hg, fun p q hp hq ↦ ?_⟩
    rw [integral_exp_sq_eq hp hq]
    exact intervalIntegral.integral_congr fun x hx ↦ (hg x (uIcc_subset hp hq hx)).symm

/-- x > 1 のとき (x√(log x))' = √(log x) + 1/(2√(log x))。 -/
theorem hasDerivAt_mul_sqrt_log {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun x ↦ x * √(log x)) (√(log x) + 1 / (2 * √(log x))) x := by
  convert (hasDerivAt_id' x).mul (hasDerivAt_sqrt_log hx) using 1
  have hx0 : x ≠ 0 := by linarith
  have := (sqrt_log_pos hx).ne'
  field_simp

/-- (3) 1 < a < b のとき，
∫_a^b √(log x) dx + ∫_√(log a)^√(log b) e^(x²) dx = b√(log b) - a√(log a)。 -/
theorem part3 {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    (∫ x in a..b, √(log x)) + ∫ x in √(log a)..√(log b), exp (x ^ 2) =
      b * √(log b) - a * √(log a) := by
  have hb : 1 < b := ha.trans hab
  have hs := uIcc_subset ha hb
  have h₁ := (continuousOn_sqrt_log.mono hs).intervalIntegrable (μ := MeasureTheory.volume)
  have h₂ := (continuousOn_answer.mono hs).intervalIntegrable (μ := MeasureTheory.volume)
  rw [integral_exp_sq_eq ha hb, ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_mul_sqrt_log (hs hx)) (h₁.add h₂)

namespace Alt.Substitution

/-- p > 1，q > 1 のとき，√(log p) と √(log q) の間の数 t は正。 -/
theorem pos_of_mem_uIcc {p q t : ℝ} (hp : 1 < p) (hq : 1 < q)
    (ht : t ∈ Set.uIcc √(log p) √(log q)) : 0 < t :=
  (lt_min (sqrt_log_pos hp) (sqrt_log_pos hq)).trans_le ht.1

/-- 置換 x = e^(t²)（dx = 2te^(t²) dt）：h が x > 1 で連続で p > 1，q > 1 のとき
∫_p^q h(x) dx = ∫_√(log p)^√(log q) h(e^(t²))・2te^(t²) dt。 -/
theorem integral_eq_integral_comp {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioi 1)) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) :
    ∫ x in p..q, h x =
      ∫ t in √(log p)..√(log q), h (exp (t ^ 2)) * (2 * t * exp (t ^ 2)) := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ exp (t ^ 2)) (2 * t * exp (t ^ 2)) t := by
    convert (hasDerivAt_pow 2 t).exp using 1
    push_cast
    ring
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := √(log p)) (b := √(log q))
    (fun t _ ↦ hd t) (by fun_prop) (g := h) (hh.mono ?_)
  · rw [exp_sqrt_log_sq hp, exp_sqrt_log_sq hq] at hsub
    exact hsub.symm
  · rintro _ ⟨t, ht, rfl⟩
    have ht0 := pos_of_mem_uIcc hp hq ht
    exact one_lt_exp_iff.2 (by positivity)

/-- t > 0 のとき √(log e^(t²)) = t。 -/
theorem sqrt_log_exp_sq {t : ℝ} (ht : 0 < t) : √(log (exp (t ^ 2))) = t := by
  rw [log_exp, sqrt_sq ht.le]

/-- (2) の等式を，右辺で x = e^(t²) と置換して示す。 -/
theorem integral_exp_sq_eq {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∫ x in √(log p)..√(log q), exp (x ^ 2) = ∫ x in p..q, 1 / (2 * √(log x)) := by
  rw [integral_eq_integral_comp continuousOn_answer hp hq]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht0 := pos_of_mem_uIcc hp hq ht
  simp only [sqrt_log_exp_sq ht0]
  field_simp

/-- (2) 別解（置換積分）：x = e^(t²) と置換して，条件をみたす連続関数 g は
g(x) = 1/(2√(log x))（x > 1）であることを (1) を使わずに示す。 -/
theorem part2 (g : ℝ → ℝ) : IsG g ↔ ∀ x, 1 < x → g x = 1 / (2 * √(log x)) := by
  constructor
  · rintro ⟨hc, hg⟩ x hx
    -- ∫_2^q g(x) dx = ∫_2^q 1/(2√(log x)) dx の両辺を q で微分する
    refine (hasDerivAt_integral hc one_lt_two hx).unique
      ((hasDerivAt_integral continuousOn_answer one_lt_two hx).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hx] with q hq
    rw [← hg 2 q one_lt_two hq, integral_exp_sq_eq one_lt_two hq]
  · intro hg
    refine ⟨continuousOn_answer.congr hg, fun p q hp hq ↦ ?_⟩
    rw [integral_exp_sq_eq hp hq]
    exact intervalIntegral.integral_congr fun x hx ↦ (hg x (uIcc_subset hp hq hx)).symm

/-- (3) 別解（置換積分）：第1項で x = e^(t²) と置換すると ∫ t・2te^(t²) dt となり，
2つの積分の和は ∫ (te^(t²))' dt = [te^(t²)] = b√(log b) - a√(log a)。 -/
theorem part3 {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    (∫ x in a..b, √(log x)) + ∫ x in √(log a)..√(log b), exp (x ^ 2) =
      b * √(log b) - a * √(log a) := by
  have hb : 1 < b := ha.trans hab
  have h₁ : ∫ x in a..b, √(log x) =
      ∫ t in √(log a)..√(log b), t * (2 * t * exp (t ^ 2)) := by
    rw [integral_eq_integral_comp continuousOn_sqrt_log ha hb]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht0 := pos_of_mem_uIcc ha hb ht
    simp only [sqrt_log_exp_sq ht0]
  have hd (t : ℝ) : HasDerivAt (fun t ↦ exp (t ^ 2) * t)
      (t * (2 * t * exp (t ^ 2)) + exp (t ^ 2)) t := by
    convert (hasDerivAt_pow 2 t).exp.mul (hasDerivAt_id' t) using 1
    push_cast
    ring
  rw [h₁, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _), exp_sqrt_log_sq ha, exp_sqrt_log_sq hb]

end Alt.Substitution

namespace Alt.InverseFunction

/-- √(log x) は x > 1 で狭義単調増加。 -/
theorem strictMonoOn_sqrt_log : StrictMonoOn (fun x ↦ √(log x)) (Set.Ioi 1) :=
  fun _ hx _ _ hxy ↦ sqrt_lt_sqrt (log_pos hx).le (log_lt_log (zero_lt_one.trans hx) hxy)

/-- (3) 別解（逆関数の積分）：y = e^(x²)（x > 0）は y = √(log x)（x > 1）の逆関数なので，
2つの積分の和は長方形の面積の差 b√(log b) - a√(log a) になる。 -/
theorem part3 {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    (∫ x in a..b, √(log x)) + ∫ x in √(log a)..√(log b), exp (x ^ 2) =
      b * √(log b) - a * √(log a) := by
  have hs : Set.Icc a b ⊆ Set.Ioi 1 := fun x hx ↦ ha.trans_le hx.1
  rw [NyushiMath.integral_inverse (g := fun x ↦ exp (x ^ 2)) hab.le
    (continuousOn_sqrt_log.mono hs) (.inl (strictMonoOn_sqrt_log.mono hs))
    fun x hx ↦ exp_sqrt_log_sq (hs hx)]
  ring

end Alt.InverseFunction

end NyushiMath.OMPU.Y2026.LateMedicine.Problem04
