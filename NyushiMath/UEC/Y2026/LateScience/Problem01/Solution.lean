module

public import Mathlib
import NyushiMath.Lib.Antiderivative
import NyushiMath.Lib.Area
import NyushiMath.Lib.Convexity
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween

/-!
# 電気通信大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateScience.Problem01

open Real MeasureTheory

/-- 関数 f(x) = (log x/x)³（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := (log x / x) ^ 3

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 曲線 y = f(x)（x > 0）。 -/
def curve : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 直線 x = e。 -/
def lineE : Set (ℝ × ℝ) := {p | p.1 = exp 1}

/-- 曲線 y = f(x)，x 軸，直線 x = e で囲まれた領域 D：曲線・x 軸・直線のいずれの上にもない点の
うち，これらを横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def D : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ xAxis ∪ lineE ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ lineE)ᶜ p)}

/-- f'(x) = 3(log x)²(1 - log x)/x⁴（x > 0）。 -/
theorem hasDerivAt_f {x : ℝ} (hx : 0 < x) :
    HasDerivAt f (3 * (log x) ^ 2 * (1 - log x) / x ^ 4) x := by
  have hx' := hx.ne'
  refine (((hasDerivAt_log hx').div (hasDerivAt_id x) hx').pow 3).congr_deriv ?_
  simp only [id, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp

/-- f は x > 0 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_f hx).continuousAt.continuousWithinAt

/-- 増減表の前半：0 < x < e で x = 1 を除いて f' > 0 なので，f は 0 < x ≦ e で狭義単調増加。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Ioc 0 (exp 1)) := by
  refine NyushiMath.strictMonoOn_of_deriv_pos_of_finite (convex_Ioc _ _)
    (continuousOn_f.mono fun x hx ↦ hx.1) (Set.finite_singleton 1) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  obtain ⟨⟨h0, he⟩, h1⟩ := hx
  have hlog : log x ≠ 0 := log_ne_zero_of_pos_of_ne_one h0 h1
  have hlog1 : 0 < 1 - log x := by
    linarith [(log_lt_iff_lt_exp h0).2 he]
  rw [(hasDerivAt_f h0).deriv]
  positivity

/-- 増減表の後半：x > e で f' < 0 なので，f は x ≧ e で狭義単調減少。 -/
theorem strictAntiOn_f : StrictAntiOn f (Set.Ici (exp 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuousOn_f.mono fun x hx ↦ (exp_pos 1).trans_le hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have h0 : 0 < x := (exp_pos 1).trans hx
  have hlog : 1 < log x := (lt_log_iff_exp_lt h0).2 hx
  rw [(hasDerivAt_f h0).deriv]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ?_ (by linarith)) (by positivity)
  positivity

/-- (1) f は x = e で極大値 1/e³ をとり，ほかに極大となる点はなく，極小となる点はない。 -/
theorem part1 :
    {x ∈ Set.Ioi 0 | IsLocalMax f x} = {exp 1} ∧ f (exp 1) = 1 / exp 1 ^ 3 ∧
      {x ∈ Set.Ioi 0 | IsLocalMin f x} = ∅ := by
  have hmono {a b : ℝ} (ha : 0 < a) (hb : b ≤ exp 1) : StrictMonoOn f (Set.Icc a b) :=
    strictMonoOn_f.mono fun y hy ↦ ⟨ha.trans_le hy.1, hy.2.trans hb⟩
  have hanti {b : ℝ} : StrictAntiOn f (Set.Icc (exp 1) b) :=
    strictAntiOn_f.mono fun y hy ↦ hy.1
  refine ⟨?_, by simp [f], ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hmax⟩
      rcases lt_trichotomy x (exp 1) with h | h | h
      · exact absurd hmax
          (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨le_rfl, h⟩ (hmono hx le_rfl))
      · exact h
      · exact absurd hmax (NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h, le_rfl⟩ hanti)
    · rintro rfl
      exact ⟨exp_pos 1, isLocalMax_of_mono_anti (exp_pos 1) (lt_add_one _)
        strictMonoOn_f.monotoneOn (strictAntiOn_f.antitoneOn.mono fun y hy ↦ hy.1)⟩
  · refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hx, hmin⟩
    rw [Set.mem_Ioi] at hx
    rcases le_or_gt x (exp 1) with h | h
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn ⟨half_lt_self hx, le_rfl⟩
        (hmono (half_pos hx) h) hmin
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨h.le, lt_add_one x⟩ hanti hmin

/-- f''(x) = 3 log x (4(log x)² - 7 log x + 2)/x⁵（x > 0）。 -/
theorem deriv2_f {x : ℝ} (hx : 0 < x) :
    deriv^[2] f x = 3 * (log x * (4 * (log x) ^ 2 - 7 * log x + 2)) / x ^ 5 := by
  have hx' := hx.ne'
  have h : deriv f =ᶠ[nhds x] fun y ↦ 3 * (log y) ^ 2 * (1 - log y) / y ^ 4 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (hasDerivAt_f hy).deriv
  rw [Function.iterate_succ_apply, Function.iterate_one, h.deriv_eq]
  have hl := hasDerivAt_log hx'
  refine (((((hl.pow 2).const_mul 3).mul (hl.const_sub 1)).div (hasDerivAt_pow 4 x)
    (pow_ne_zero 4 hx')).congr_deriv ?_).deriv
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- 4t² - 7t + 2 = 0 の解は t = (7 ± √17)/8。 -/
theorem quadratic_eq (t : ℝ) :
    4 * t ^ 2 - 7 * t + 2 = 4 * (t - (7 - √17) / 8) * (t - (7 + √17) / 8) := by
  have h : √17 ^ 2 = 17 := sq_sqrt (by norm_num)
  linear_combination (1 / 16) * h

/-- 0 < (7 - √17)/8 < (7 + √17)/8。 -/
theorem roots_lt : 0 < (7 - √17) / 8 ∧ (7 - √17) / 8 < (7 + √17) / 8 := by
  have h₁ : √17 < 7 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h₂ : 0 < √17 := sqrt_pos.2 (by norm_num)
  constructor <;> linarith

/-- u ≧ 0 で，u < x < v の範囲で t = log x について t(4t² - 7t + 2) > 0 なら，f は u < x < v で
下に凸。 -/
theorem strictConvexOn_f {u v : ℝ} (hu : 0 ≤ u)
    (h : ∀ x ∈ Set.Ioo u v, 0 < log x * (4 * (log x) ^ 2 - 7 * log x + 2)) :
    StrictConvexOn ℝ (Set.Ioo u v) f := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    (continuousOn_f.mono fun x hx ↦ hu.trans_lt hx.1) fun x hx ↦ ?_
  have hx0 : 0 < x := hu.trans_lt hx.1
  rw [deriv2_f hx0]
  exact div_pos (mul_pos three_pos (h x hx)) (by positivity)

/-- u ≧ 0 で，u < x < v の範囲で t = log x について t(4t² - 7t + 2) < 0 なら，f は u < x < v で
上に凸。 -/
theorem strictConcaveOn_f {u v : ℝ} (hu : 0 ≤ u)
    (h : ∀ x ∈ Set.Ioo u v, log x * (4 * (log x) ^ 2 - 7 * log x + 2) < 0) :
    StrictConcaveOn ℝ (Set.Ioo u v) f := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _)
    (continuousOn_f.mono fun x hx ↦ hu.trans_lt hx.1) fun x hx ↦ ?_
  have hx0 : 0 < x := hu.trans_lt hx.1
  rw [deriv2_f hx0]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg three_pos (h x hx)) (by positivity)

/-- 凹凸の表の 0 < x < 1：f'' < 0 で上に凸。 -/
theorem concave_left : StrictConcaveOn ℝ (Set.Ioo 0 1) f := by
  refine strictConcaveOn_f le_rfl fun x hx ↦ ?_
  have h := log_neg hx.1 hx.2
  exact mul_neg_of_neg_of_pos h (by nlinarith)

/-- 凹凸の表の 1 < x < e^{(7 - √17)/8}：f'' > 0 で下に凸。 -/
theorem convex_middle : StrictConvexOn ℝ (Set.Ioo 1 (exp ((7 - √17) / 8))) f := by
  refine strictConvexOn_f zero_le_one fun x hx ↦ ?_
  have h₁ := log_pos hx.1
  have h₂ := (log_lt_iff_lt_exp (zero_lt_one.trans hx.1)).2 hx.2
  rw [quadratic_eq]
  refine mul_pos h₁ (mul_pos_of_neg_of_neg ?_ ?_) <;> linarith [roots_lt.2]

/-- 凹凸の表の e^{(7 - √17)/8} < x < e^{(7 + √17)/8}：f'' < 0 で上に凸。 -/
theorem concave_middle :
    StrictConcaveOn ℝ (Set.Ioo (exp ((7 - √17) / 8)) (exp ((7 + √17) / 8))) f := by
  refine strictConcaveOn_f (exp_pos _).le fun x hx ↦ ?_
  have hx0 := (exp_pos _).trans hx.1
  have h₁ := (lt_log_iff_exp_lt hx0).2 hx.1
  have h₂ := (log_lt_iff_lt_exp hx0).2 hx.2
  rw [quadratic_eq]
  refine mul_neg_of_pos_of_neg (by linarith [roots_lt.1]) (mul_neg_of_pos_of_neg ?_ ?_) <;>
    linarith

/-- 凹凸の表の x > e^{(7 + √17)/8}：f'' > 0 で下に凸（どの v についても e^{(7 + √17)/8} < x < v で
下に凸と書く）。 -/
theorem convex_right (v : ℝ) : StrictConvexOn ℝ (Set.Ioo (exp ((7 + √17) / 8)) v) f := by
  refine strictConvexOn_f (exp_pos _).le fun x hx ↦ ?_
  have h₁ := (lt_log_iff_exp_lt ((exp_pos _).trans hx.1)).2 hx.1
  have h₂ := roots_lt
  rw [quadratic_eq]
  refine mul_pos (by linarith) (mul_pos ?_ ?_) <;> linarith

/-- u < x < c と c < x < v で凹凸が異なれば，点 (c, f(c)) は変曲点。 -/
theorem isInflectionPoint_of_change {u c v : ℝ} (hu : u < c) (hv : c < v)
    (h : (StrictConvexOn ℝ (Set.Ioo u c) f ∧ StrictConcaveOn ℝ (Set.Ioo c v) f) ∨
      (StrictConcaveOn ℝ (Set.Ioo u c) f ∧ StrictConvexOn ℝ (Set.Ioo c v) f)) :
    IsInflectionPoint f (c, f c) := by
  have hl : Set.Ioo (c - min (c - u) (v - c)) c ⊆ Set.Ioo u c :=
    Set.Ioo_subset_Ioo_left (by linarith [min_le_left (c - u) (v - c)])
  have hr : Set.Ioo c (c + min (c - u) (v - c)) ⊆ Set.Ioo c v :=
    Set.Ioo_subset_Ioo_right (by linarith [min_le_right (c - u) (v - c)])
  exact ⟨rfl, min (c - u) (v - c), lt_min (by linarith) (by linarith),
    h.imp (fun h ↦ ⟨h.1.subset hl (convex_Ioo _ _), h.2.subset hr (convex_Ioo _ _)⟩)
      fun h ↦ ⟨h.1.subset hl (convex_Ioo _ _), h.2.subset hr (convex_Ioo _ _)⟩⟩

/-- (2) 曲線 y = f(x) の変曲点の x 座標は 1，e^{(7 - √17)/8}，e^{(7 + √17)/8}。 -/
theorem part2 :
    Prod.fst '' {Q | 0 < Q.1 ∧ IsInflectionPoint f Q} =
      {1, exp ((7 - √17) / 8), exp ((7 + √17) / 8)} := by
  have h₁ : 1 < exp ((7 - √17) / 8) := one_lt_exp_iff.2 roots_lt.1
  have h₂ : exp ((7 - √17) / 8) < exp ((7 + √17) / 8) := exp_lt_exp.2 roots_lt.2
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Q, ⟨h0, -, hQ⟩, rfl⟩
    by_contra! hne
    obtain ⟨n₁, n₂, n₃⟩ := hne
    rcases lt_or_gt_of_ne n₁ with h | h
    · exact NyushiMath.not_concavity_change_of_strictConcaveOn h0 h concave_left hQ
    rcases lt_or_gt_of_ne n₂ with h' | h'
    · exact NyushiMath.not_concavity_change_of_strictConvexOn h h' convex_middle hQ
    rcases lt_or_gt_of_ne n₃ with h'' | h''
    · exact NyushiMath.not_concavity_change_of_strictConcaveOn h' h'' concave_middle hQ
    · exact NyushiMath.not_concavity_change_of_strictConvexOn h'' (lt_add_one _)
        (convex_right _) hQ
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, ⟨one_pos, isInflectionPoint_of_change one_pos h₁
        (.inr ⟨concave_left, convex_middle⟩)⟩, rfl⟩
    · exact ⟨_, ⟨exp_pos _, isInflectionPoint_of_change h₁ h₂
        (.inl ⟨convex_middle, concave_middle⟩)⟩, rfl⟩
    · exact ⟨_, ⟨exp_pos _, isInflectionPoint_of_change h₂ (lt_add_one _)
        (.inr ⟨concave_middle, convex_right _⟩)⟩, rfl⟩

/-- (3) の部分積分：(-1/(2x²)) log x の微分は log x/x³ - 1/(2x³)，-1/(4x²) の微分は 1/(2x³) なので，
その和 -(2 log x + 1)/(4x²) は log x/x³ の原始関数（x > 0）。 -/
theorem hasDerivAt_antideriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ -(2 * log x + 1) / (4 * x ^ 2)) (log x / x ^ 3) x := by
  have hx' := hx.ne'
  refine ((((hasDerivAt_log hx').const_mul 2).add_const 1).neg.div
    ((hasDerivAt_pow 2 x).const_mul 4) (by positivity)).congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- (3) I = ∫ log x/x³ dx = -(2 log x + 1)/(4x²) + C（C は積分定数）。 -/
theorem part3 (I : ℝ → ℝ) :
    (∀ x ∈ Set.Ioi 0, HasDerivAt I (log x / x ^ 3) x) ↔
      ∃ C, ∀ x ∈ Set.Ioi 0, I x = -(2 * log x + 1) / (4 * x ^ 2) + C := by
  exact NyushiMath.hasDerivAt_iff_exists_eq_add isOpen_Ioi isPreconnected_Ioi
    fun x hx ↦ hasDerivAt_antideriv hx

/-- x > 1 で f(x) > 0。 -/
theorem f_pos {x : ℝ} (hx : 1 < x) : 0 < f x :=
  pow_pos (div_pos (log_pos hx) (by linarith)) 3

/-- D の境界になる曲線・x 軸・直線 x = e の和集合に点が属する条件。 -/
theorem mem_boundary {p : ℝ × ℝ} :
    p ∈ curve ∪ xAxis ∪ lineE ↔ (0 < p.1 ∧ p.2 = f p.1) ∨ p.2 = 0 ∨ p.1 = exp 1 := by
  simp only [Set.mem_union, curve, xAxis, lineE, Set.mem_ofPred_eq, or_assoc]

/-- 曲線の x ≧ 1 の部分を，x < 1 では値 f(1) = 0 で延長した関数は連続。 -/
theorem continuous_f_max : Continuous fun x ↦ f (max 1 x) :=
  continuousOn_f.comp_continuous (by fun_prop) fun x ↦ lt_max_of_lt_left one_pos

/-- 0 < x < 1 で曲線と x 軸の間にある点からは，2つの間を通って x → +0 としていくらでも下へ行ける
（f(x) → -∞）ので，その点を含む連結成分は有界でない。 -/
theorem not_isBounded_of_lt_one {p : ℝ × ℝ} (h0 : 0 < p.1) (h1 : p.1 < 1) (hf : f p.1 < p.2)
    (hp : p.2 < 0) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ lineE)ᶜ p) := by
  have hf0 : f p.1 < 0 := hf.trans hp
  -- 比 s = y/f(x) を保って，x 座標を x e^{-t} とする道
  set s := p.2 / f p.1 with hs
  have hs0 : 0 < s := div_pos_of_neg_of_neg hp hf0
  have hs1 : s < 1 := (div_lt_one_of_neg hf0).2 hf
  have hx t : 0 < p.1 * exp (-t) := mul_pos h0 (exp_pos _)
  have hval t : f (p.1 * exp (-t)) = -((t - log p.1) * (exp t / p.1)) ^ 3 := by
    rw [f, log_mul h0.ne' (exp_pos _).ne', log_exp, exp_neg]
    have := exp_ne_zero t
    field_simp
    ring
  have hlog := log_neg h0 h1
  have hw {t : ℝ} (ht : 0 ≤ t) : t < (t - log p.1) * (exp t / p.1) := by
    have h : 1 ≤ exp t / p.1 := (one_le_div h0).2 (h1.le.trans (one_le_exp ht))
    nlinarith
  have hneg {t : ℝ} (ht : 0 ≤ t) : f (p.1 * exp (-t)) < 0 := by
    rw [hval]
    exact neg_neg_of_pos (pow_pos (ht.trans_lt (hw ht)) 3)
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun t ↦ (p.1 * exp (-t), s * f (p.1 * exp (-t)))) ?_ ?_ ?_ fun C ↦ ?_
  · have : Continuous fun t ↦ f (p.1 * exp (-t)) :=
      continuousOn_f.comp_continuous (by fun_prop) hx
    fun_prop
  · ext
    · simp
    · simp [hs, div_mul_cancel₀ _ hf0.ne]
  · intro t ht hmem
    have hn := hneg ht
    rcases mem_boundary.1 hmem with ⟨-, h⟩ | h | h
    · simp only at h
      nlinarith
    · exact (mul_neg_of_pos_of_neg hs0 hn).ne h
    · have h₁ : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have h₂ : 1 < exp 1 := one_lt_exp_iff.2 one_pos
      simp only at h
      nlinarith [exp_pos (-t)]
  · have ht : 0 ≤ |C| / s + 1 := by positivity
    refine ⟨|C| / s + 1, ht, .inr ?_⟩
    have hwt := hw ht
    simp only [hval]
    set w := (|C| / s + 1 - log p.1) * (exp (|C| / s + 1) / p.1)
    have h1w : 1 ≤ w := by linarith [show 0 ≤ |C| / s by positivity]
    have hw3 : w ≤ w ^ 3 := le_self_pow₀ h1w (by norm_num)
    rw [mul_neg, abs_neg, abs_of_pos (by positivity)]
    calc C ≤ s * (|C| / s) := by rw [mul_div_cancel₀ _ hs0.ne']; exact le_abs_self C
      _ < s * w ^ 3 := by gcongr; linarith

/-- x > e で曲線と x 軸の間にある点からは，2つの間を通っていくらでも右へ行けるので，その点を含む
連結成分は有界でない。 -/
theorem not_isBounded_of_exp_lt {p : ℝ × ℝ} (he : exp 1 < p.1) (hp : 0 < p.2)
    (hf : p.2 < f p.1) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ lineE)ᶜ p) := by
  have h1 : 1 < p.1 := (one_lt_exp_iff.2 one_pos).trans he
  have hf0 : 0 < f p.1 := hp.trans hf
  -- 比 s = y/f(x) を保って，x 座標を x + t とする道
  set s := p.2 / f p.1 with hs
  have hs0 : 0 < s := div_pos hp hf0
  have hs1 : s < 1 := (div_lt_one hf0).2 hf
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun t ↦ (p.1 + t, s * f (max 1 (p.1 + t)))) ?_ ?_ ?_ fun C ↦ ?_
  · have := continuous_f_max.comp (continuous_const_add p.1)
    exact (continuous_const_add p.1).prodMk (continuous_const.mul this)
  · ext
    · simp
    · simp [hs, max_eq_right h1.le, div_mul_cancel₀ _ hf0.ne']
  · intro t ht hmem
    have hm : max 1 (p.1 + t) = p.1 + t := max_eq_right (by linarith)
    have hn : 0 < f (p.1 + t) := f_pos (by linarith)
    rw [mem_boundary] at hmem
    simp only [hm] at hmem
    rcases hmem with ⟨-, h⟩ | h | h
    · nlinarith
    · exact (mul_pos hs0 hn).ne' h
    · linarith
  · refine ⟨|C|, abs_nonneg C, .inl ?_⟩
    simp only
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self C]

/-- 1 < x < e で x 軸と曲線の間にある点のほかは，3つの境界のいずれの上にもない点を含む連結成分は
有界でない。 -/
theorem not_isBounded_of_notMem {p : ℝ × ℝ} (hp : p ∉ curve ∪ xAxis ∪ lineE)
    (hR : p ∉ regionBetween (fun _ ↦ 0) (fun x ↦ f (max 1 x)) (Set.Ioo 1 (exp 1))) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ lineE)ᶜ p) := by
  have hp' := hp
  rw [mem_boundary] at hp'
  push Not at hp'
  obtain ⟨hc, hx, he⟩ := hp'
  -- 縦線 x = p.1 上の S の点は x 軸上か曲線上にある
  have habove (h₀ : 0 < p.2) (h : 0 < p.1 → f p.1 < p.2) :
      ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ lineE)ᶜ p) := by
    refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦ ?_
    rcases mem_boundary.1 hq with ⟨h₁, h₂⟩ | h₂ | h₂
    · rw [h₂, hqp]
      exact h (hqp ▸ h₁)
    · rwa [h₂]
    · exact absurd (hqp ▸ h₂) he
  have hbelow (h₀ : p.2 < 0) (h : 0 < p.1 → p.2 < f p.1) :
      ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ lineE)ᶜ p) := by
    refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq hqp ↦ ?_
    rcases mem_boundary.1 hq with ⟨h₁, h₂⟩ | h₂ | h₂
    · rw [h₂, hqp]
      exact h (hqp ▸ h₁)
    · rwa [h₂]
    · exact absurd (hqp ▸ h₂) he
  rcases le_or_gt p.1 0 with h0 | h0
  · rcases lt_or_gt_of_ne hx with h | h
    · exact hbelow h fun h' ↦ absurd h' h0.not_gt
    · exact habove h fun h' ↦ absurd h' h0.not_gt
  have hc := hc h0
  rcases lt_or_ge p.1 1 with h1 | h1
  · -- 0 < x < 1 では f(x) < 0
    have hf : f p.1 < 0 :=
      Odd.pow_neg (by decide) (div_neg_of_neg_of_pos (log_neg h0 h1) h0)
    rcases lt_or_gt_of_ne hx with h | h
    · rcases lt_or_gt_of_ne hc with h' | h'
      · exact hbelow h fun _ ↦ h'
      · exact not_isBounded_of_lt_one h0 h1 h' h
    · exact habove h fun _ ↦ hf.trans h
  · -- x ≧ 1 では f(x) ≧ 0
    have hf : 0 ≤ f p.1 := pow_nonneg (div_nonneg (log_nonneg h1) h0.le) 3
    rcases lt_or_gt_of_ne hx with h | h
    · exact hbelow h fun _ ↦ h.trans_le hf
    rcases lt_or_gt_of_ne hc with h' | h'
    · rcases lt_or_gt_of_ne he with h'' | h''
      · have h1' : 1 < p.1 := lt_of_le_of_ne h1 fun h1e ↦ by
          rw [← h1e, f, log_one, zero_div, zero_pow three_ne_zero] at h'
          exact lt_asymm h h'
        exact absurd ⟨⟨h1', h''⟩, h, by simpa only [max_eq_right h1] using h'⟩ hR
      · exact not_isBounded_of_exp_lt h'' h h'
    · exact habove h fun _ ↦ h'

/-- D は 1 ≦ x ≦ e で x 軸と曲線の間にある部分（境界を含む）。 -/
theorem D_eq : D = {p | p.1 ∈ Set.Icc 1 (exp 1) ∧ p.2 ∈ Set.Icc 0 (f (max 1 p.1))} := by
  refine NyushiMath.closure_enclosed_eq_between (u := fun _ ↦ 0) (v := fun x ↦ f (max 1 x))
    continuous_const continuous_f_max (one_lt_exp_iff.2 one_pos) (fun x hx ↦ ?_) ?_ ?_
    fun p hp hR ↦ not_isBounded_of_notMem hp hR
  · simpa only [max_eq_right hx.1.le] using f_pos hx.1
  · rintro q ⟨hq, h₁, h₂⟩ hmem
    simp only [max_eq_right hq.1.le] at h₁ h₂
    rcases mem_boundary.1 hmem with ⟨-, h⟩ | h | h
    · exact h₂.ne h
    · exact h₁.ne' h
    · exact hq.2.ne h
  · intro q hq h hmem
    rw [Set.mem_compl_iff, mem_boundary] at hmem
    push Not at hmem
    obtain ⟨hc, hx, he⟩ := hmem
    have hc := hc (by linarith [hq.1])
    simp only [max_eq_right hq.1] at h
    have hlt : q.2 < f q.1 := lt_of_le_of_ne h.2 hc
    have hpos : 0 < q.2 := lt_of_le_of_ne h.1 (Ne.symm hx)
    refine ⟨⟨lt_of_le_of_ne hq.1 fun h1 ↦ ?_, lt_of_le_of_ne hq.2 he⟩, hpos, ?_⟩
    · rw [← h1, f, log_one, zero_div, zero_pow three_ne_zero] at hlt
      exact lt_asymm hpos hlt
    · simpa only [max_eq_right hq.1] using hlt

/-- D の面積は ∫_1^e f(x) dx。 -/
theorem volume_D : (volume D).toReal = ∫ x in (1 : ℝ)..exp 1, f x := by
  have h1e : 1 ≤ exp 1 := one_le_exp zero_le_one
  rw [D_eq, NyushiMath.area_between (f := fun _ ↦ 0) (g := fun x ↦ f (max 1 x)) measurable_const
    continuous_f_max.measurable h1e continuous_const.integrableOn_Icc
    continuous_f_max.integrableOn_Icc]
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le h1e] at hx
    simp only [max_eq_right hx.1, sub_zero]
  · intro x _
    exact pow_nonneg (div_nonneg (log_nonneg (le_max_left _ _))
      (zero_le_one.trans (le_max_left _ _))) 3

/-- (4) の置換 log x = t：∫_1^e f(x) dx = ∫_0^1 t³ e^{-2t} dt。 -/
theorem integral_f_eq : ∫ x in (1 : ℝ)..exp 1, f x = ∫ t in (0 : ℝ)..1, t ^ 3 * exp (-2 * t) := by
  have h := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := 1) (f := exp) (f' := exp)
    (g := f) continuous_exp.continuousOn (fun t _ ↦ (hasDerivAt_exp t).hasDerivWithinAt)
    continuous_exp.continuousOn
    (continuousOn_f.mono (by rintro _ ⟨t, -, rfl⟩; exact exp_pos t))
  rw [exp_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have ht := exp_ne_zero t
  have h2 : exp (-2 * t) = (exp t ^ 2)⁻¹ := by
    rw [← exp_natCast_mul, ← exp_neg]
    norm_num
  simp only [Function.comp_apply, f, log_exp, h2]
  field_simp

/-- (4) の置換 -2t = u：∫_0^1 t³ e^{-2t} dt = (1/16) ∫_0^{-2} u³ e^u du。 -/
theorem integral_cube_mul_exp_eq :
    ∫ t in (0 : ℝ)..1, t ^ 3 * exp (-2 * t) = 1 / 16 * ∫ u in (0 : ℝ)..(-2), u ^ 3 * exp u := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun u ↦ u ^ 3 * exp u) (c := (-2 : ℝ)) (by norm_num)
  rw [mul_zero, mul_one, smul_eq_mul] at h
  have h' : ∫ t in (0 : ℝ)..1, (-2 * t) ^ 3 * exp (-2 * t) =
      -8 * ∫ t in (0 : ℝ)..1, t ^ 3 * exp (-2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith

/-- ∫_0^{-2} u³ e^u du = [(u³ - 3u² + 6u - 6)e^u]_0^{-2} = 6 - 38e^{-2}。 -/
theorem integral_cube_mul_exp :
    ∫ u in (0 : ℝ)..(-2), u ^ 3 * exp u = 6 - 38 / exp 1 ^ 2 := by
  have hd u : HasDerivAt (fun u ↦ (u ^ 3 - 3 * u ^ 2 + 6 * u - 6) * exp u) (u ^ 3 * exp u) u := by
    refine ((((((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_id u).const_mul 6)).sub_const 6)).mul (hasDerivAt_exp u)).congr_deriv ?_
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u)
    ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 3 * exp u).intervalIntegrable _ _), exp_zero,
    exp_neg, show exp 2 = exp 1 ^ 2 by rw [← exp_natCast_mul]; norm_num]
  ring

/-- (4) D の面積は 3/8 - 19/(8e²)。 -/
theorem part4 : (volume D).toReal = 3 / 8 - 19 / (8 * exp 1 ^ 2) := by
  rw [volume_D, integral_f_eq, integral_cube_mul_exp_eq, integral_cube_mul_exp]
  ring

/-! ### 別解 -/

namespace Alt.Substitution

/-- ∫ t e^{-2t} dt = -((2t + 1)/4) e^{-2t} + C。 -/
theorem hasDerivAt_antideriv_exp (t : ℝ) :
    HasDerivAt (fun t ↦ -((2 * t + 1) / 4) * exp (-2 * t)) (t * exp (-2 * t)) t := by
  refine ((((((hasDerivAt_id t).const_mul 2).add_const 1).div_const 4).neg).mul
    ((hasDerivAt_id t).const_mul (-2)).exp).congr_deriv ?_
  simp
  ring

/-- e^{-2t} = 1/(e^t)²。 -/
theorem exp_neg_two_mul (t : ℝ) : exp (-2 * t) = 1 / exp t ^ 2 := by
  rw [← exp_natCast_mul, one_div, ← exp_neg]
  norm_num

/-- x = e^t とおくと，x > 0 で I'(x) = log x/x³ であることは，すべての実数 t で
(I(e^t))' = t e^{-2t} であることと同じ。 -/
theorem hasDerivAt_comp_exp_iff (I : ℝ → ℝ) :
    (∀ x ∈ Set.Ioi 0, HasDerivAt I (log x / x ^ 3) x) ↔
      ∀ t, HasDerivAt (fun t ↦ I (exp t)) (t * exp (-2 * t)) t := by
  constructor
  · intro h t
    refine ((h (exp t) (exp_pos t)).comp t (hasDerivAt_exp t)).congr_deriv ?_
    have := exp_ne_zero t
    rw [log_exp, exp_neg_two_mul]
    field_simp
  · intro h x hx
    rw [Set.mem_Ioi] at hx
    have hx' := hx.ne'
    have h₁ := (h (log x)).comp x (hasDerivAt_log hx')
    refine (h₁.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ?_)
    · rw [exp_neg_two_mul, exp_log hx]
      field_simp
    · simp only [Function.comp_apply, exp_log (Set.mem_Ioi.1 hy)]

/-- (3) 別解（置換積分）：I = ∫ log x/x³ dx = -(2 log x + 1)/(4x²) + C（C は積分定数）。 -/
theorem part3 (I : ℝ → ℝ) :
    (∀ x ∈ Set.Ioi 0, HasDerivAt I (log x / x ^ 3) x) ↔
      ∃ C, ∀ x ∈ Set.Ioi 0, I x = -(2 * log x + 1) / (4 * x ^ 2) + C := by
  rw [hasDerivAt_comp_exp_iff,
    NyushiMath.hasDerivAt_iff_exists_eq_add_univ hasDerivAt_antideriv_exp]
  refine exists_congr fun C ↦ ⟨fun h x hx ↦ ?_, fun h t ↦ ?_⟩
  · rw [Set.mem_Ioi] at hx
    have h₁ := h (log x)
    rw [exp_neg_two_mul, exp_log hx] at h₁
    rw [h₁]
    field_simp
  · rw [h _ (exp_pos t), log_exp, exp_neg_two_mul]
    have := exp_ne_zero t
    field_simp

end Alt.Substitution

namespace Alt.IntegrationByParts

/-- 部分積分で log x の次数を1つ下げる：
∫_1^e (log x)^{n+1}/x³ dx = -1/(2e²) + ((n + 1)/2) ∫_1^e (log x)^n/x³ dx（n ≧ 0）。 -/
theorem integral_log_pow_succ (n : ℕ) :
    ∫ x in (1 : ℝ)..exp 1, log x ^ (n + 1) / x ^ 3 =
      -1 / (2 * exp 1 ^ 2) + (n + 1) / 2 * ∫ x in (1 : ℝ)..exp 1, log x ^ n / x ^ 3 := by
  have hpos {x : ℝ} (hx : x ∈ Set.uIcc 1 (exp 1)) : 0 < x := by
    rw [Set.uIcc_of_le (one_le_exp zero_le_one)] at hx
    linarith [hx.1]
  have hlog : ContinuousOn log (Set.uIcc 1 (exp 1)) :=
    continuousOn_log.mono fun x hx ↦ (hpos hx).ne'
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1) (b := exp 1)
    (u := fun x ↦ log x ^ (n + 1)) (u' := fun x ↦ (n + 1) * log x ^ n * x⁻¹)
    (v := fun x ↦ -1 / (2 * x ^ 2)) (v' := fun x ↦ 1 / x ^ 3)
    (fun x hx ↦ ((hasDerivAt_log (hpos hx).ne').pow (n + 1)).congr_deriv (by
      rw [Nat.add_sub_cancel, Nat.cast_succ]))
    (fun x hx ↦ by
      have hx' := (hpos hx).ne'
      refine ((hasDerivAt_const x (-1 : ℝ)).div ((hasDerivAt_pow 2 x).const_mul 2)
        (by positivity)).congr_deriv ?_
      field_simp
      norm_num)
    (ContinuousOn.intervalIntegrable ((continuousOn_const.mul (hlog.pow n)).mul
      (continuousOn_id.inv₀ fun x hx ↦ (hpos hx).ne')))
    (ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      fun x hx ↦ pow_ne_zero 3 (hpos hx).ne'))
  have h₁ : ∫ x in (1 : ℝ)..exp 1, log x ^ (n + 1) / x ^ 3 =
      ∫ x in (1 : ℝ)..exp 1, log x ^ (n + 1) * (1 / x ^ 3) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have h₂ : ∫ x in (1 : ℝ)..exp 1, (n + 1) * log x ^ n * x⁻¹ * (-1 / (2 * x ^ 2)) =
      -((n + 1) / 2 * ∫ x in (1 : ℝ)..exp 1, log x ^ n / x ^ 3) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx' := (hpos hx).ne'
    field_simp
  rw [h₁, h, h₂, log_exp, log_one, one_pow, zero_pow n.succ_ne_zero]
  ring

/-- (3) より ∫_1^e log x/x³ dx = [-(2 log x + 1)/(4x²)]_1^e = 1/4 - 3/(4e²)。 -/
theorem integral_log_div_cube :
    ∫ x in (1 : ℝ)..exp 1, log x / x ^ 3 = 1 / 4 - 3 / (4 * exp 1 ^ 2) := by
  have hpos {x : ℝ} (hx : x ∈ Set.uIcc 1 (exp 1)) : 0 < x := by
    rw [Set.uIcc_of_le (one_le_exp zero_le_one)] at hx
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_antideriv (hpos hx))
    (ContinuousOn.intervalIntegrable ((continuousOn_log.mono fun x hx ↦ (hpos hx).ne').div
      (by fun_prop) fun x hx ↦ pow_ne_zero 3 (hpos hx).ne')), log_exp, log_one]
  ring

/-- (4) 別解（部分積分）：D の面積は 3/8 - 19/(8e²)。 -/
theorem part4 : (volume D).toReal = 3 / 8 - 19 / (8 * exp 1 ^ 2) := by
  have h₃ := integral_log_pow_succ 2
  have h₂ := integral_log_pow_succ 1
  simp only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, pow_one, integral_log_div_cube] at h₂ h₃
  rw [volume_D]
  simp only [f, div_pow]
  rw [h₃, h₂]
  ring

end Alt.IntegrationByParts

end NyushiMath.UEC.Y2026.LateScience.Problem01
