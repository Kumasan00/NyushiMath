module

public import Mathlib
import NyushiMath.Lib.Antiderivative
import NyushiMath.Lib.Area
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.RegionBetween

/-!
# 電気通信大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.Science.Problem02

open Real MeasureTheory

/-- 関数 f(x) = 2(x - 1)e^x - ax² + 5a。 -/
noncomputable def f (a x : ℝ) : ℝ := 2 * (x - 1) * exp x - a * x ^ 2 + 5 * a

/-- 積の微分より f'(x) = 2{e^x + (x - 1)e^x} - 2ax = 2x(e^x - a)。 -/
theorem hasDerivAt_f (a x : ℝ) : HasDerivAt (f a) (2 * x * (exp x - a)) x := by
  have h := ((((hasDerivAt_id x).sub_const 1).const_mul 2).mul (hasDerivAt_exp x)).sub
    ((hasDerivAt_pow 2 x).const_mul a) |>.add_const (5 * a)
  convert h using 1
  · ext y
    simp [f]
  · simp
    ring

/-- f'(x) = 2x(e^x - a)。 -/
theorem deriv_f (a x : ℝ) : deriv (f a) x = 2 * x * (exp x - a) := (hasDerivAt_f a x).deriv

/-- a > 0 のとき，e^x = a ⇔ x = log a。 -/
theorem exp_eq_iff {a : ℝ} (ha : 0 < a) (x : ℝ) : exp x = a ↔ x = log a := by
  constructor
  · rintro rfl
    rw [log_exp]
  · rintro rfl
    exact exp_log ha

/-- f'(x) = 2x(e^x - a) = 0 ⇔ x = 0 または x = log a。 -/
theorem deriv_f_eq_zero_iff {a : ℝ} (ha : 0 < a) (x : ℝ) :
    deriv (f a) x = 0 ↔ x = 0 ∨ x = log a := by
  rw [deriv_f, mul_eq_zero, mul_eq_zero, sub_eq_zero, exp_eq_iff ha]
  norm_num

/-- (1) 方程式 f'(x) = 0 の解は x = 0，log a（a = 1 のときは x = 0 のみ）。 -/
theorem part1 (a : ℝ) (ha : 0 < a) :
    {x | deriv (f a) x = 0} = if a = 1 then {0} else {0, log a} := by
  ext x
  rw [Set.mem_ofPred_eq, deriv_f_eq_zero_iff ha]
  split_ifs with h
  · subst h
    simp
  · simp

/-- p < x < q で x(e^x - a) > 0 なら，区間 [p, q] で f は狭義単調増加。 -/
theorem strictMonoOn_f {a p q : ℝ} (h : ∀ x ∈ Set.Ioo p q, 0 < x * (exp x - a)) :
    StrictMonoOn (f a) (Set.Icc p q) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p q)
    (fun x _ ↦ (hasDerivAt_f a x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_f, mul_assoc]
  exact mul_pos two_pos (h x hx)

/-- p < x < q で x(e^x - a) < 0 なら，区間 [p, q] で f は狭義単調減少。 -/
theorem strictAntiOn_f {a p q : ℝ} (h : ∀ x ∈ Set.Ioo p q, x * (exp x - a) < 0) :
    StrictAntiOn (f a) (Set.Icc p q) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc p q)
    (fun x _ ↦ (hasDerivAt_f a x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_f, mul_assoc]
  exact mul_neg_of_pos_of_neg two_pos (h x hx)

/-- 増減表から極小値を読む：[p, b] で減少，[b, q] で増加（p < b < q）なら，f は b で極小。 -/
theorem isLocalMin_f {a p b q : ℝ} (hpb : p < b) (hbq : b < q)
    (h₁ : StrictAntiOn (f a) (Set.Icc p b)) (h₂ : StrictMonoOn (f a) (Set.Icc b q)) :
    IsLocalMin (f a) b := by
  filter_upwards [Icc_mem_nhds hpb hbq] with x hx
  rcases eq_or_ne x b with rfl | hxb
  · exact le_rfl
  · exact (NyushiMath.lt_of_strictAntiOn_Icc_of_strictMonoOn_Icc h₁ h₂
      ⟨hpb.le, hbq.le⟩ hx hxb).le

/-- f(0) = 5a - 2。 -/
theorem f_zero (a : ℝ) : f a 0 = 5 * a - 2 := by
  simp [f]
  ring

/-- f(log a) = 2(log a - 1)a - a(log a)² + 5a = -a(log a - 3)(log a + 1)。 -/
theorem f_log {a : ℝ} (ha : 0 < a) : f a (log a) = -a * (log a - 3) * (log a + 1) := by
  simp only [f, exp_log ha]
  ring

/-- [1] [log a, 0] で f は減少（log a < x < 0 で x < 0，e^x > a）。 -/
theorem strictAntiOn_of_lt_one {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (f a) (Set.Icc (log a) 0) := by
  refine strictAntiOn_f fun x hx ↦ mul_neg_of_neg_of_pos hx.2 (sub_pos.2 ?_)
  calc a = exp (log a) := (exp_log ha).symm
    _ < exp x := exp_lt_exp.2 hx.1

/-- [1] 0 < a < 1 のとき，[0, 1] で f は増加。 -/
theorem strictMonoOn_of_lt_one {a : ℝ} (ha1 : a < 1) : StrictMonoOn (f a) (Set.Icc 0 1) := by
  refine strictMonoOn_f fun x hx ↦ mul_pos hx.1 (sub_pos.2 ?_)
  linarith [one_lt_exp_iff.2 hx.1]

/-- [3] a > 1 のとき，[-1, 0] で f は増加。 -/
theorem strictMonoOn_of_one_lt {a : ℝ} (ha1 : 1 < a) : StrictMonoOn (f a) (Set.Icc (-1) 0) := by
  refine strictMonoOn_f fun x hx ↦ mul_pos_of_neg_of_neg hx.2 (sub_neg.2 ?_)
  linarith [exp_lt_one_iff.2 hx.2]

/-- [3] [0, log a] で f は減少（0 < x < log a で x > 0，e^x < a）。 -/
theorem strictAntiOn_of_one_lt {a : ℝ} (ha : 0 < a) : StrictAntiOn (f a) (Set.Icc 0 (log a)) := by
  refine strictAntiOn_f fun x hx ↦ mul_neg_of_pos_of_neg hx.1 (sub_neg.2 ?_)
  calc exp x < exp (log a) := exp_lt_exp.2 hx.2
    _ = a := exp_log ha

/-- [3] a > 1 のとき，[log a, log a + 1] で f は増加。 -/
theorem strictMonoOn_of_one_lt' {a : ℝ} (ha : 0 < a) (ha1 : 1 < a) :
    StrictMonoOn (f a) (Set.Icc (log a) (log a + 1)) := by
  refine strictMonoOn_f fun x hx ↦ mul_pos (lt_trans (log_pos ha1) hx.1) (sub_pos.2 ?_)
  calc a = exp (log a) := (exp_log ha).symm
    _ < exp x := exp_lt_exp.2 hx.1

/-- [2] a = 1 のとき，[-1, 0] で f は増加（f'(x) = 2x(e^x - 1) > 0）。 -/
theorem strictMonoOn_one : StrictMonoOn (f 1) (Set.Icc (-1) 0) := by
  refine strictMonoOn_f fun x hx ↦ mul_pos_of_neg_of_neg hx.2 (sub_neg.2 ?_)
  exact exp_lt_one_iff.2 hx.2

/-- (2) f(x) が極小値 0 をもつような a の値は a = 2/5，e³。 -/
theorem part2 (a : ℝ) (ha : 0 < a) :
    (∃ x, IsLocalMin (f a) x ∧ f a x = 0) ↔ a = 2 / 5 ∨ a = exp 3 := by
  constructor
  · rintro ⟨x, hmin, hx⟩
    -- 極小となる点では f'(x) = 0 だから，x = 0 または x = log a
    have hd := (deriv_f_eq_zero_iff ha x).1 hmin.deriv_eq_zero
    rcases lt_trichotomy a 1 with h | rfl | h
    · -- [1] 0 < a < 1：x = log a では極大，x = 0 で極小値 f(0) = 5a - 2
      have hlog : log a < 0 := log_neg ha h
      rcases hd with rfl | rfl
      · left
        rw [f_zero] at hx
        linarith
      · exact absurd hmin (NyushiMath.not_isLocalMin_of_strictAntiOn ⟨le_rfl, hlog⟩
          (strictAntiOn_of_lt_one ha))
    · -- [2] a = 1：f は極値をとらない
      rw [log_one, or_self] at hd
      subst hd
      exact absurd hmin (NyushiMath.not_isLocalMin_of_strictMonoOn ⟨by norm_num, le_rfl⟩
        strictMonoOn_one)
    · -- [3] a > 1：x = 0 では極大，x = log a で極小値 f(log a) = -a(log a - 3)(log a + 1)
      have hlog : 0 < log a := log_pos h
      rcases hd with rfl | rfl
      · exact absurd hmin (NyushiMath.not_isLocalMin_of_strictMonoOn ⟨by norm_num, le_rfl⟩
          (strictMonoOn_of_one_lt h))
      · right
        rw [f_log ha] at hx
        have h3 : log a = 3 := by
          rcases mul_eq_zero.1 hx with h' | h'
          · rcases mul_eq_zero.1 h' with h'' | h''
            · linarith
            · linarith
          · linarith
        rw [← exp_log ha, h3]
  · rintro (rfl | rfl)
    · -- a = 2/5 < 1 なら x = 0 で極小値 f(0) = 0
      have h1 : (2 / 5 : ℝ) < 1 := by norm_num
      refine ⟨0, isLocalMin_f (log_neg ha h1) one_pos (strictAntiOn_of_lt_one ha)
        (strictMonoOn_of_lt_one h1), ?_⟩
      rw [f_zero]
      norm_num
    · -- a = e³ > 1 なら x = log a = 3 で極小値 f(3) = 0
      have h1 : 1 < exp 3 := one_lt_exp_iff.2 (by norm_num)
      refine ⟨log (exp 3), isLocalMin_f (log_pos h1) (lt_add_one _)
        (strictAntiOn_of_one_lt ha) (strictMonoOn_of_one_lt' ha h1), ?_⟩
      rw [f_log ha, log_exp]
      ring

/-- 部分積分：{(x - 2)e^x}' = e^x + (x - 2)e^x = (x - 1)e^x。 -/
theorem hasDerivAt_antideriv (x : ℝ) :
    HasDerivAt (fun x ↦ (x - 2) * exp x) ((x - 1) * exp x) x := by
  convert ((hasDerivAt_id' x).sub_const 2).fun_mul (hasDerivAt_exp x) using 1
  ring

/-- (3) I = ∫ (x - 1)e^x dx = (x - 2)e^x + C（C は積分定数）。 -/
theorem part3 (I : ℝ → ℝ) :
    (∀ x, HasDerivAt I ((x - 1) * exp x) x) ↔ ∃ C, ∀ x, I x = (x - 2) * exp x + C :=
  NyushiMath.hasDerivAt_iff_exists_eq_add_univ hasDerivAt_antideriv

/-- (4) の曲線 y = f(x)（a = 2）。 -/
noncomputable def curve : Set (ℝ × ℝ) := {X | X.2 = f 2 X.1}

/-- (4) の接線 ℓ：曲線 y = f(x)（a = 2）上の点 (0, f(0)) を通り，傾きが微分係数 f'(0) の直線。 -/
noncomputable def ℓ : Set (ℝ × ℝ) := {X | X.2 = deriv (f 2) 0 * (X.1 - 0) + f 2 0}

/-- 曲線 y = f(x) と接線 ℓ で囲まれた領域：曲線上にも ℓ 上にもない点のうち，これらを横切らずに
行ける範囲（曲線と ℓ の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {X | X ∉ curve ∪ ℓ ∧ Bornology.IsBounded (connectedComponentIn (curve ∪ ℓ)ᶜ X)}

/-- f'(0) = 0，f(0) = 8 より，接線 ℓ は直線 y = 8。 -/
theorem ℓ_eq : ℓ = {X | X.2 = 8} := by
  ext X
  simp only [ℓ, Set.mem_ofPred_eq, deriv_f, f_zero]
  norm_num

/-- 曲線と接線の交点：f(x) - 8 = 2(x - 1)e^x - 2x² + 2 = 2(x - 1)(e^x - x - 1)。 -/
theorem f_sub_eight (x : ℝ) : f 2 x - 8 = 2 * (x - 1) * (exp x - x - 1) := by
  simp only [f]
  ring

/-- x ≠ 0 なら e^x - x - 1 > 0。 -/
theorem exp_sub_pos {x : ℝ} (hx : x ≠ 0) : 0 < exp x - x - 1 := by
  linarith [add_one_lt_exp hx]

/-- 0 < x < 1 では f(x) < 8（曲線は接線 ℓ の下にある）。 -/
theorem f_lt_eight {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : f 2 x < 8 := by
  have h := f_sub_eight x
  have h₁ := exp_sub_pos hx.1.ne'
  nlinarith [hx.2]

/-- 0 ≤ x ≤ 1 の外では f(x) ≠ 8（曲線と接線 ℓ の共有点は x = 0，1 だけ）。 -/
theorem f_ne_eight {x : ℝ} (hx : x ∉ Set.Icc 0 1) : f 2 x ≠ 8 := by
  intro h
  have h' := f_sub_eight x
  rw [h, sub_self] at h'
  rcases not_and_or.1 hx with hx | hx <;> push Not at hx
  · have := exp_sub_pos hx.ne
    nlinarith
  · have := exp_sub_pos (by linarith : x ≠ 0)
    nlinarith

/-- f は連続。 -/
theorem continuous_f (a : ℝ) : Continuous (f a) := by
  unfold f
  fun_prop

/-- 曲線と接線 ℓ で囲まれた領域は，0 ≤ x ≤ 1，f(x) ≤ y ≤ 8 の部分。 -/
theorem region_eq : region = {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc (f 2 p.1) 8} := by
  have hS : ∀ q : ℝ × ℝ, q ∈ curve ∪ ℓ ↔ q.2 = f 2 q.1 ∨ q.2 = (fun _ ↦ (8 : ℝ)) q.1 := by
    intro q
    rw [ℓ_eq]
    rfl
  have h0 : f 2 0 = 8 := by rw [f_zero]; norm_num
  have h1 : f 2 1 = 8 := by linarith [f_sub_eight 1]
  unfold region
  exact NyushiMath.closure_enclosed_eq_between_of_graphs (v := fun _ ↦ (8 : ℝ)) (continuous_f 2)
    continuous_const zero_lt_one (fun x hx ↦ f_lt_eight hx) h0 h1 (fun q hq ↦ (hS q).1 hq)
    (fun x _ ↦ (hS _).2 (Or.inl rfl)) (fun x _ ↦ (hS _).2 (Or.inr rfl))
    fun p hp hx ↦ NyushiMath.not_isBounded_connectedComponentIn_graph_union_graph
      (continuous_f 2) continuous_const hS (fun x hx ↦ f_ne_eight hx) hp hx

/-- 8 - f(x) = 2{x² - (x - 1)e^x - 1} の原始関数は 2{x³/3 - (x - 2)e^x - x}（(3) を用いる）。 -/
theorem hasDerivAt_area (x : ℝ) :
    HasDerivAt (fun x ↦ 2 * (x ^ 3 / 3 - (x - 2) * exp x - x)) (8 - f 2 x) x := by
  convert ((((hasDerivAt_pow 3 x).div_const 3).sub (hasDerivAt_antideriv x)).sub
    (hasDerivAt_id' x)).const_mul 2 using 1
  simp only [f]
  push_cast
  ring

/-- S = ∫₀¹ (8 - f(x)) dx = 2[x³/3 - (x - 2)e^x - x]₀¹ = 2e - 16/3。 -/
theorem integral_area : ∫ x in (0 : ℝ)..1, (8 - f 2 x) = 2 * exp 1 - 16 / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_area x)
    ((continuous_const.sub (continuous_f 2)).intervalIntegrable _ _)]
  simp
  ring

/-- (4) 曲線 y = f(x) と接線 ℓ で囲まれた領域の面積は S = 2e - 16/3。 -/
theorem part4 : (volume region).toReal = 2 * exp 1 - 16 / 3 := by
  rw [region_eq, NyushiMath.area_between (continuous_f 2).measurable measurable_const zero_le_one
    (continuous_f 2).integrableOn_Icc (integrableOn_const (by simp))
    fun x hx ↦ ?_, integral_area]
  rcases eq_or_lt_of_le hx.1 with rfl | h₀
  · rw [f_zero]; norm_num
  rcases eq_or_lt_of_le hx.2 with rfl | h₁
  · linarith [f_sub_eight 1]
  exact (f_lt_eight ⟨h₀, h₁⟩).le

end NyushiMath.UEC.Y2025.Science.Problem02
