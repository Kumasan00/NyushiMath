module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Convexity
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween

/-!
# 京都府立医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = (x - 1)/x²（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := (x - 1) / x ^ 2

/-- 曲線 C：y = f(x)（x > 0）。 -/
def C : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = f p.1}

/-- C 上の点 P(t, f(t))（t > 0）。 -/
noncomputable def P (t : ℝ) : ℝ × ℝ := (t, f t)

/-- 点 P における C の接線 ℓ：点 P(t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def ell (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- (2) の対象：ℓ と C の P 以外の共有点全体。 -/
noncomputable def otherPoints (t : ℝ) : Set (ℝ × ℝ) := (ell t ∩ C) \ {P t}

/-- ℓ と C で囲まれる部分：ℓ 上にも C 上にもない点のうち，ℓ と C を横切らずに行ける範囲
（ℓ と C の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (t : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ ell t ∪ C ∧ Bornology.IsBounded (connectedComponentIn (ell t ∪ C)ᶜ p)}

open Classical in
/-- 面積 S(t)：ℓ と C で囲まれる部分の面積。ただし，P 以外に ℓ と C の共有点が存在しないときは
S(t) = 0 とする。 -/
noncomputable def S (t : ℝ) : ℝ :=
  if (otherPoints t).Nonempty then (volume (region t)).toReal else 0

/-- 商の微分より f'(x) = (2 - x)/x³（x ≠ 0）。 -/
theorem hasDerivAt_f {x : ℝ} (hx : x ≠ 0) : HasDerivAt f ((2 - x) / x ^ 3) x := by
  refine (((hasDerivAt_id' x).sub_const 1).fun_div (hasDerivAt_pow 2 x)
    (pow_ne_zero 2 hx)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- f'(x) を微分して f''(x) = (2x - 6)/x⁴（x > 0）。 -/
theorem deriv2_f {x : ℝ} (hx : 0 < x) : deriv^[2] f x = (2 * x - 6) / x ^ 4 := by
  have h : deriv f =ᶠ[𝓝 x] fun y ↦ (2 - y) / y ^ 3 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_f (ne_of_gt hy)).deriv
  have hd : HasDerivAt (fun y : ℝ ↦ (2 - y) / y ^ 3) ((2 * x - 6) / x ^ 4) x := by
    refine (((hasDerivAt_id' x).const_sub 2).fun_div (hasDerivAt_pow 3 x)
      (pow_ne_zero 3 hx.ne')).congr_deriv ?_
    push_cast
    field_simp
    ring
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [h.deriv_eq, hd.deriv]

/-- f は x > 0 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Set.Ioi 0) := fun _ hx ↦
  (hasDerivAt_f (ne_of_gt hx)).continuousAt.continuousWithinAt

/-- 増減表：0 < x ≤ 2 で f は増加（0 < x < 2 で f'(x) > 0）。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Ioc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 2)
    (continuousOn_f.mono fun x hx ↦ hx.1) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_f hx.1.ne').deriv]
  exact div_pos (sub_pos.2 hx.2) (pow_pos hx.1 3)

/-- 増減表：x ≥ 2 で f は減少（x > 2 で f'(x) < 0）。 -/
theorem strictAntiOn_f : StrictAntiOn f (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2)
    (continuousOn_f.mono fun x hx ↦ two_pos.trans_le hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := two_pos.trans hx
  rw [(hasDerivAt_f hx0.ne').deriv]
  exact div_neg_of_neg_of_pos (sub_neg.2 hx) (pow_pos hx0 3)

/-- 増減表：0 < x < 3 で f は上に凸（f''(x) < 0）。 -/
theorem strictConcaveOn_f : StrictConcaveOn ℝ (Set.Ioo 0 3) f := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo 0 3)
    (continuousOn_f.mono fun x hx ↦ hx.1) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [deriv2_f hx.1]
  exact div_neg_of_neg_of_pos (by linarith [hx.2]) (pow_pos hx.1 4)

/-- 増減表：x > 3 で f は下に凸（f''(x) > 0）。 -/
theorem strictConvexOn_f : StrictConvexOn ℝ (Set.Ioi 3) f := by
  have h0 : ∀ x ∈ Set.Ioi (3 : ℝ), 0 < x := fun x hx ↦ three_pos.trans hx
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 3) (continuousOn_f.mono h0) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [deriv2_f (h0 x hx)]
  exact div_pos (by linarith [Set.mem_Ioi.1 hx]) (pow_pos (h0 x hx) 4)

/-- 増減表より，x > 0 で f(x) が極大となるのは x = 2 だけ。 -/
theorem localMax_set : {x ∈ Set.Ioi 0 | IsLocalMax f x} = {2} := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h := (div_eq_zero_iff.1 (hm.hasDerivAt_eq_zero (hasDerivAt_f hx0))).resolve_right
      (pow_ne_zero 3 hx0)
    exact (sub_eq_zero.1 h).symm
  · rintro rfl
    refine ⟨two_pos, ?_⟩
    filter_upwards [Ioi_mem_nhds two_pos] with x hx
    rcases le_total x 2 with h | h
    · exact strictMonoOn_f.monotoneOn ⟨hx, h⟩ ⟨two_pos, le_rfl⟩ h
    · exact strictAntiOn_f.antitoneOn Set.self_mem_Ici h h

/-- 増減表より，x > 0 で f(x) が極小となる x はない。 -/
theorem localMin_set : {x ∈ Set.Ioi 0 | IsLocalMin f x} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨hx, hm⟩ ↦ ?_
  have hx : 0 < x := hx
  rcases le_total x 2 with h | h
  · exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := x / 2) ⟨by linarith, le_rfl⟩
      (strictMonoOn_f.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans h⟩) hm
  · exact NyushiMath.not_isLocalMin_of_strictAntiOn (b := x + 1) ⟨le_rfl, by linarith⟩
      (strictAntiOn_f.mono fun y hy ↦ h.trans hy.1) hm

/-- 変曲点は (3, 2/9) だけ：x = 3 の左右で凹凸が入れ替わり，それ以外の点では入れ替わらない。 -/
theorem inflection_set : {Q | 0 < Q.1 ∧ IsInflectionPoint f Q} = {(3, 2 / 9)} := by
  have h3 : f 3 = 2 / 9 := by norm_num [f]
  ext ⟨a, b⟩
  constructor
  · rintro ⟨ha, hb, h⟩
    dsimp only at ha hb h
    rcases lt_trichotomy a 3 with h' | rfl | h'
    · exact absurd h (NyushiMath.not_concavity_change_of_strictConcaveOn ha h' strictConcaveOn_f)
    · rw [hb, h3]
      rfl
    · exact absurd h (NyushiMath.not_concavity_change_of_strictConvexOn h' (lt_add_one a)
        (strictConvexOn_f.subset Set.Ioo_subset_Ioi_self (convex_Ioo _ _)))
  · rintro ⟨rfl, rfl⟩
    refine ⟨three_pos, h3.symm, 3, three_pos, Or.inr ⟨?_, ?_⟩⟩
    · exact strictConcaveOn_f.subset (Set.Ioo_subset_Ioo (by norm_num) le_rfl) (convex_Ioo _ _)
    · exact strictConvexOn_f.subset Set.Ioo_subset_Ioi_self (convex_Ioo _ _)

/-- (1) x > 0 において，f(x) が極大となるのは x = 2 だけで極大値は 1/4，極小値はない。グラフの
変曲点は (3, 2/9) だけである。 -/
theorem part1 :
    {x ∈ Set.Ioi 0 | IsLocalMax f x} = {2} ∧ f 2 = 1 / 4 ∧
      {x ∈ Set.Ioi 0 | IsLocalMin f x} = ∅ ∧
      {Q | 0 < Q.1 ∧ IsInflectionPoint f Q} = {(3, 2 / 9)} :=
  ⟨localMax_set, by norm_num [f], localMin_set, inflection_set⟩

/-- C と ℓ の y 座標の差：x，t ≠ 0 のとき
f(x) - {f'(t)(x - t) + f(t)} = (x - t)²{(t - 2)x - t}/(x²t³)。 -/
theorem f_sub_line {t x : ℝ} (ht : t ≠ 0) (hx : x ≠ 0) :
    f x - (deriv f t * (x - t) + f t) =
      (x - t) ^ 2 * ((t - 2) * x - t) / (x ^ 2 * t ^ 3) := by
  rw [(hasDerivAt_f ht).deriv, f, f]
  field_simp
  ring

/-- ℓ と C の P 以外の共有点は，(t - 2)x = t，x > 0，x ≠ t を満たす x についての点 (x, f(x))。 -/
theorem mem_otherPoints {t : ℝ} (ht : 0 < t) (Q : ℝ × ℝ) :
    Q ∈ otherPoints t ↔ 0 < Q.1 ∧ Q.1 ≠ t ∧ (t - 2) * Q.1 = t ∧ Q.2 = f Q.1 := by
  obtain ⟨x, y⟩ := Q
  simp only [otherPoints, ell, C, P, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hl, hx, hy⟩, hP⟩
    have hxt : x ≠ t := fun h ↦ hP ⟨h, by rw [hy, h]⟩
    have h := f_sub_line ht.ne' hx.ne'
    rw [← hl, ← hy, sub_self, eq_comm, div_eq_zero_iff] at h
    have h' := (mul_eq_zero.1 (h.resolve_right (by positivity))).resolve_left
      (pow_ne_zero 2 (sub_ne_zero.2 hxt))
    exact ⟨hx, hxt, by linarith, hy⟩
  · rintro ⟨hx, hxt, h, hy⟩
    have h' := f_sub_line ht.ne' hx.ne'
    rw [h, sub_self, mul_zero, zero_div] at h'
    exact ⟨⟨by linarith, hx, hy⟩, fun hP ↦ hxt hP.1⟩

/-- (t - 2)x = t，x > 0，x ≠ t を満たす x があるとき，2 < t < 3 または 3 < t。 -/
theorem range_of_root {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (hxt : x ≠ t)
    (h : (t - 2) * x = t) : (2 < t ∧ t < 3) ∨ 3 < t := by
  have h2 : 0 < t - 2 := pos_of_mul_pos_left (h.symm ▸ ht) hx.le
  rcases lt_trichotomy t 3 with h3 | rfl | h3
  · exact Or.inl ⟨by linarith, h3⟩
  · exact absurd (by linarith) hxt
  · exact Or.inr h3

/-- 2 < t < 3 または 3 < t のとき，ℓ と C の P 以外の共有点は，x = t/(t - 2) の点だけ。 -/
theorem otherPoints_eq {t : ℝ} (h : (2 < t ∧ t < 3) ∨ 3 < t) :
    otherPoints t = {(t / (t - 2), 2 * (t - 2) / t ^ 2)} := by
  have h2 : 0 < t - 2 := by rcases h with h | h <;> linarith
  have ht : 0 < t := by linarith
  have h3 : t ≠ 3 := by rcases h with h | h <;> [exact h.2.ne; exact h.ne']
  have hne : t / (t - 2) ≠ t := fun h ↦ h3 (by
    rw [div_eq_iff h2.ne'] at h
    linarith [mul_left_cancel₀ ht.ne' ((mul_one t).trans h)])
  have hf : f (t / (t - 2)) = 2 * (t - 2) / t ^ 2 := by
    rw [f]
    have := h2.ne'
    field_simp
    ring
  ext ⟨x, y⟩
  rw [mem_otherPoints ht, Set.mem_singleton_iff, Prod.mk.injEq]
  dsimp only
  constructor
  · rintro ⟨-, -, hx, hy⟩
    have hx' : x = t / (t - 2) := by rw [eq_div_iff h2.ne']; linarith
    exact ⟨hx', by rw [hy, hx', hf]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨div_pos ht h2, hne, mul_div_cancel₀ t h2.ne', hf.symm⟩

/-- (2) ℓ と C の P 以外の共有点が存在するための条件は 2 < t < 3 または 3 < t で，このとき
共有点はただ1つ (t/(t - 2), 2(t - 2)/t²) である。 -/
theorem part2 (t : ℝ) (ht : 0 < t) :
    ((otherPoints t).Nonempty ↔ (2 < t ∧ t < 3) ∨ 3 < t) ∧
      ((2 < t ∧ t < 3) ∨ 3 < t →
        otherPoints t = {(t / (t - 2), 2 * (t - 2) / t ^ 2)}) := by
  refine ⟨⟨fun ⟨Q, hQ⟩ ↦ ?_, fun h ↦ ?_⟩, otherPoints_eq⟩
  · obtain ⟨hx, hxt, h, -⟩ := (mem_otherPoints ht Q).1 hQ
    exact range_of_root ht hx hxt h
  · rw [otherPoints_eq h]
    exact Set.singleton_nonempty _

/-- t > 3 のとき t/(t - 2) < t。 -/
theorem div_lt_self {t : ℝ} (ht : 3 < t) : t / (t - 2) < t := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- t > 3 のとき，x > t/(t - 2)，x ≠ t で C は ℓ より上側にある。 -/
theorem line_lt_f {t x : ℝ} (ht : 3 < t) (hx : t / (t - 2) < x) (hxt : x ≠ t) :
    deriv f t * (x - t) + f t < f x := by
  have ht0 : 0 < t := by linarith
  have h2 : 0 < t - 2 := by linarith
  have hx0 : 0 < x := (div_pos ht0 h2).trans hx
  rw [div_lt_iff₀ h2] at hx
  rw [← sub_pos, f_sub_line ht0.ne' hx0.ne']
  have h₁ := pow_two_pos_of_ne_zero (sub_ne_zero.2 hxt)
  have h₂ : 0 < (t - 2) * x - t := by linarith
  positivity

/-- t > 3 のとき，x > t の範囲で，C と ℓ の差 f(x) - {f'(t)(x - t) + f(t)} は，x が増えると増える
（差は (1 - t/x)² と (t - 2)x - t の積の正の定数倍で，どちらも x について増加）。 -/
theorem gap_mono_right {t x x' : ℝ} (ht : 3 < t) (hx : t < x) (hxx' : x ≤ x') :
    f x - (deriv f t * (x - t) + f t) ≤ f x' - (deriv f t * (x' - t) + f t) := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  have hx0' : 0 < x' := by linarith
  have e (z : ℝ) (hz : 0 < z) : f z - (deriv f t * (z - t) + f t) =
      (1 - t / z) ^ 2 * ((t - 2) * z - t) / t ^ 3 := by
    rw [f_sub_line ht0.ne' hz.ne']
    field_simp
  rw [e x hx0, e x' hx0']
  have h₁ : 0 ≤ 1 - t / x := sub_nonneg.2 ((div_le_one hx0).2 hx.le)
  have h₂ : t / x' ≤ t / x := div_le_div_of_nonneg_left ht0.le hx0 hxx'
  have h₃ : 0 ≤ (t - 2) * x - t := by nlinarith
  have h₄ : (t - 2) * x ≤ (t - 2) * x' := mul_le_mul_of_nonneg_left hxx' (by linarith)
  gcongr

/-- t > 3 のとき，0 < x' ≤ x < t/(t - 2) の範囲で，ℓ と C の差 {f'(t)(x - t) + f(t)} - f(x) は，
x が減ると増える（差は (t/x - 1)² と t - (t - 2)x の積の正の定数倍で，どちらも x について減少）。 -/
theorem gap_anti_left {t x x' : ℝ} (ht : 3 < t) (hx' : 0 < x') (hxx' : x' ≤ x)
    (hx : x < t / (t - 2)) :
    deriv f t * (x - t) + f t - f x ≤ deriv f t * (x' - t) + f t - f x' := by
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  have hxt : x ≤ t := (hx.trans (div_lt_self ht)).le
  have e (z : ℝ) (hz : 0 < z) : deriv f t * (z - t) + f t - f z =
      (t / z - 1) ^ 2 * (t - (t - 2) * z) / t ^ 3 := by
    rw [← neg_sub, f_sub_line ht0.ne' hz.ne']
    field_simp
    ring
  rw [e x hx0, e x' hx']
  have h₁ : 0 ≤ t / x - 1 := sub_nonneg.2 ((one_le_div hx0).2 hxt)
  have h₂ : t / x ≤ t / x' := div_le_div_of_nonneg_left ht0.le hx' hxx'
  have h₃ : 0 ≤ t - (t - 2) * x := by
    rw [lt_div_iff₀ (by linarith)] at hx
    linarith
  have h₄ : (t - 2) * x' ≤ (t - 2) * x := mul_le_mul_of_nonneg_left hxx' (by linarith)
  gcongr

/-- x 座標が t/(t - 2) ≤ x ≤ t の外にある，ℓ 上にも C 上にもない点からは，どちらも横切らずに
いくらでも遠くへ行ける：両方より上または下の点からは上または下へ，ℓ と C の間の点からは ℓ に
平行に接点と交点から遠ざかる向きへ行けばよい。 -/
theorem not_isBounded_outside {t : ℝ} (ht : 3 < t) {p : ℝ × ℝ} (hp : p ∉ ell t ∪ C)
    (hx : p.1 ∉ Set.Icc (t / (t - 2)) t) :
    ¬ Bornology.IsBounded (connectedComponentIn (ell t ∪ C)ᶜ p) := by
  have hl : p.2 ≠ deriv f t * (p.1 - t) + f t := fun h ↦ hp (Or.inl h)
  have hC : 0 < p.1 → p.2 ≠ f p.1 := fun h0 h ↦ hp (Or.inr ⟨h0, h⟩)
  -- p が ℓ より下で，C より下（または x ≤ 0）なら下へ行ける
  have below (h₁ : p.2 < deriv f t * (p.1 - t) + f t) (h₂ : 0 < p.1 → p.2 < f p.1) :
      ¬ Bornology.IsBounded (connectedComponentIn (ell t ∪ C)ᶜ p) := by
    refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq h ↦ ?_
    rcases hq with hq | ⟨hq0, hq⟩
    · rwa [show q.2 = _ from hq, h]
    · rw [hq, h]
      exact h₂ (h ▸ hq0)
  -- p が ℓ より上で，C より上（または x ≤ 0）なら上へ行ける
  have above (h₁ : deriv f t * (p.1 - t) + f t < p.2) (h₂ : 0 < p.1 → f p.1 < p.2) :
      ¬ Bornology.IsBounded (connectedComponentIn (ell t ∪ C)ᶜ p) := by
    refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq h ↦ ?_
    rcases hq with hq | ⟨hq0, hq⟩
    · rwa [show q.2 = _ from hq, h]
    · rw [hq, h]
      exact h₂ (h ▸ hq0)
  rcases lt_or_ge t p.1 with hxt | hxt
  · -- x > t では C が ℓ より上
    have hx0 : 0 < p.1 := by linarith
    have hlt := line_lt_f ht ((div_lt_self ht).trans hxt) hxt.ne'
    rcases hl.lt_or_gt with h₁ | h₁
    · exact below h₁ fun _ ↦ h₁.trans hlt
    rcases (hC hx0).lt_or_gt with h₂ | h₂
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, deriv f t))
        (by simp) fun s hs hq ↦ ?_
      rcases hq with hq | ⟨-, hq⟩
      · simp only [ell, Set.mem_ofPred_eq] at hq
        exact hl (by linarith)
      · have := gap_mono_right ht hxt (show p.1 ≤ p.1 + s * 1 by linarith)
        simp only at hq
        linarith
    · exact above h₁ fun _ ↦ h₂
  · have hxa : p.1 < t / (t - 2) := by
      by_contra! h
      exact hx ⟨h, hxt⟩
    rcases le_or_gt p.1 0 with hx0 | hx0
    · -- x ≤ 0 には C がない
      rcases hl.lt_or_gt with h₁ | h₁
      · exact below h₁ fun h ↦ absurd h hx0.not_gt
      · exact above h₁ fun h ↦ absurd h hx0.not_gt
    rcases hl.lt_or_gt with h₁ | h₁
    · rcases (hC hx0).lt_or_gt with h₂ | h₂
      · exact below h₁ fun _ ↦ h₂
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, -deriv f t))
          (by simp) fun s hs hq ↦ ?_
        rcases hq with hq | ⟨hq0, hq⟩
        · simp only [ell, Set.mem_ofPred_eq] at hq
          exact hl (by linarith)
        · have := gap_anti_left ht hq0 (show p.1 + s * -1 ≤ p.1 by linarith) hxa
          simp only at hq
          linarith
    · -- 0 < x < t/(t - 2) では C が ℓ より下
      refine above h₁ fun _ ↦ lt_of_le_of_lt ?_ h₁
      have ht0 : 0 < t := by linarith
      have h := f_sub_line ht0.ne' hx0.ne'
      rw [lt_div_iff₀ (by linarith)] at hxa
      have : (p.1 - t) ^ 2 * ((t - 2) * p.1 - t) / (p.1 ^ 2 * t ^ 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (by positivity)
      linarith

/-- C は t/(t - 2) ≤ x ≤ t で連続（t > 3）。 -/
theorem continuousOn_f_Icc {t : ℝ} (ht : 3 < t) :
    ContinuousOn f (Set.Icc (t / (t - 2)) t) :=
  continuousOn_f.mono fun _ hx ↦
    (div_pos (by linarith) (by linarith : 0 < t - 2)).trans_le hx.1

/-- t > 3 のとき，C と ℓ は x = t/(t - 2) で交わる。 -/
theorem line_eq_f {t : ℝ} (ht : 3 < t) :
    deriv f t * (t / (t - 2) - t) + f t = f (t / (t - 2)) := by
  have h2 : 0 < t - 2 := by linarith
  have ht0 : 0 < t := by linarith
  have h := f_sub_line ht0.ne' (div_pos ht0 h2).ne'
  rw [mul_div_cancel₀ t h2.ne', sub_self, mul_zero, zero_div] at h
  linarith

/-- t > 3 のとき，ℓ と C で囲まれる部分は，t/(t - 2) ≤ x ≤ t で ℓ の上側かつ C の下側の部分。 -/
theorem region_eq {t : ℝ} (ht : 3 < t) :
    region t = {p | p.1 ∈ Set.Icc (t / (t - 2)) t ∧
      p.2 ∈ Set.Icc (deriv f t * (p.1 - t) + f t) (f p.1)} := by
  refine NyushiMath.closure_enclosed_eq_between_of_graphs
    (u := fun x ↦ deriv f t * (x - t) + f t) (by fun_prop) (continuousOn_f_Icc ht)
    (div_lt_self ht) (fun x hx ↦ line_lt_f ht hx.1 hx.2.ne) (line_eq_f ht) (by simp)
    (fun q hq ↦ hq.imp id And.right) (fun x _ ↦ Or.inl rfl) (fun x hx ↦ Or.inr ⟨?_, rfl⟩)
    fun p hp hx ↦ not_isBounded_outside ht hp hx
  exact (div_pos (by linarith) (by linarith : 0 < t - 2)).trans_le hx.1

/-- t > 3 のとき S(t) は，t/(t - 2) ≤ x ≤ t における C と ℓ の差の定積分。 -/
theorem S_eq_integral {t : ℝ} (ht : 3 < t) :
    S t = ∫ x in (t / (t - 2))..t, (f x - (deriv f t * (x - t) + f t)) := by
  have hne : (otherPoints t).Nonempty := (part2 t (by linarith)).1.2 (Or.inr ht)
  rw [S, ite_eq_left hne, region_eq ht]
  refine NyushiMath.area_between (f := fun x ↦ deriv f t * (x - t) + f t) (div_lt_self ht).le
    (Continuous.integrableOn_Icc (by fun_prop)) (continuousOn_f_Icc ht).integrableOn_Icc
    fun x hx ↦ ?_
  rcases hx.1.eq_or_lt with rfl | h₁
  · exact (line_eq_f ht).le
  rcases hx.2.eq_or_lt with rfl | h₂
  · simp
  exact (line_lt_f ht h₁ h₂.ne).le

/-- C と ℓ の差 1/x - 1/x² + (t - 2)x/t³ - (2t - 3)/t² の原始関数は
(t - 2)x²/(2t³) - (2t - 3)x/t² + log x + 1/x。 -/
theorem hasDerivAt_antideriv {t x : ℝ} (ht : t ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun x ↦ (t - 2) / (2 * t ^ 3) * x ^ 2 - (2 * t - 3) / t ^ 2 * x + log x + x⁻¹)
      (f x - (deriv f t * (x - t) + f t)) x := by
  refine (((((hasDerivAt_pow 2 x).const_mul ((t - 2) / (2 * t ^ 3))).fun_sub
    ((hasDerivAt_id' x).const_mul ((2 * t - 3) / t ^ 2))).fun_add (hasDerivAt_log hx)).fun_add
    (hasDerivAt_inv hx)).congr_deriv ?_
  rw [(hasDerivAt_f ht).deriv, f, f]
  push_cast
  field_simp
  ring

/-- t > 3 のとき
S(t) = -5/2 + 5/t - 1/(2t(t - 2)) + (2t - 3)/(t(t - 2)) + log(t - 2)。 -/
theorem S_eq {t : ℝ} (ht : 3 < t) :
    S t = -(5 / 2) + 5 / t - 1 / (2 * t * (t - 2)) + (2 * t - 3) / (t * (t - 2)) +
      log (t - 2) := by
  have ht0 : 0 < t := by linarith
  have h2 : 0 < t - 2 := by linarith
  have ha : 0 < t / (t - 2) := div_pos ht0 h2
  have hu : Set.uIcc (t / (t - 2)) t = Set.Icc (t / (t - 2)) t :=
    Set.uIcc_of_le (div_lt_self ht).le
  rw [S_eq_integral ht, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_antideriv ht0.ne' (ha.trans_le (hu ▸ hx).1).ne')
    (ContinuousOn.intervalIntegrable
      (hu ▸ (continuousOn_f_Icc ht).sub (by fun_prop))), log_div ht0.ne' h2.ne']
  have := h2.ne'
  field_simp
  ring

/-- (3) t → ∞ のとき S(t) - log t → -5/2。 -/
theorem part3 : Tendsto (fun t ↦ S t - log t) atTop (𝓝 (-(5 / 2))) := by
  -- 1/t → 0，1/(t - 2) → 0，log(t - 2) - log t = log(1 - 2/t) → 0
  have h₁ : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) := tendsto_id.const_div_atTop 1
  have h₂ : Tendsto (fun t : ℝ ↦ 1 / (t - 2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ (-2) tendsto_id).const_div_atTop 1
  have h₃ := ((h₁.const_mul 2).const_sub 1).log (by norm_num)
  have h := ((((h₁.const_mul 5).const_add (-(5 / 2))).sub ((h₁.mul h₂).const_mul (1 / 2))).add
    (((h₁.const_mul 3).const_sub 2).mul h₂)).add h₃
  simp only [mul_zero, add_zero, sub_zero, log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 3] with t ht
  have ht0 : t ≠ 0 := by linarith
  have h2 : t - 2 ≠ 0 := by linarith
  have hlog : log (1 - 2 * (1 / t)) = log (t - 2) - log t := by
    rw [← log_div h2 ht0]
    congr 1
    field_simp
  rw [S_eq ht, hlog]
  field_simp
  ring

namespace Alt.Quadratic

/-- s = 1/x とおくと f(x) = s - s² = 1/4 - (s - 1/2)²（s の2次関数。x ≠ 0）。 -/
theorem f_eq {x : ℝ} (hx : x ≠ 0) : f x = 1 / 4 - (1 / x - 1 / 2) ^ 2 := by
  rw [f]
  field_simp
  ring

/-- 0 < x ≤ 2 では s = 1/x ≥ 1/2 で，x が増えると s は減って 1/2 に近づくから，f は増加。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Ioc 0 2) := fun x hx y hy hxy ↦ by
  have h₁ : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx.1 hxy
  have h₂ : 1 / 2 ≤ 1 / y := one_div_le_one_div_of_le hy.1 hy.2
  rw [f_eq hx.1.ne', f_eq hy.1.ne']
  nlinarith

/-- x ≥ 2 では s = 1/x ≤ 1/2 で，x が増えると s は減って 1/2 から遠ざかるから，f は減少。 -/
theorem strictAntiOn_f : StrictAntiOn f (Set.Ici 2) := fun x hx y hy hxy ↦ by
  have hx0 : 0 < x := two_pos.trans_le hx
  have h₁ : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx0 hxy
  have h₂ : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hx
  rw [f_eq hx0.ne', f_eq (hx0.trans hxy).ne']
  nlinarith

/-- (1) 別解（極値を 1/x の2次関数に帰着。変曲点は主証明と同じ）：x > 0 において，f(x) が極大と
なるのは x = 2 だけで極大値は 1/4，極小値はない。グラフの変曲点は (3, 2/9) だけである。 -/
theorem part1 :
    {x ∈ Set.Ioi 0 | IsLocalMax f x} = {2} ∧ f 2 = 1 / 4 ∧
      {x ∈ Set.Ioi 0 | IsLocalMin f x} = ∅ ∧
      {Q | 0 < Q.1 ∧ IsInflectionPoint f Q} = {(3, 2 / 9)} := by
  have h2 : f 2 = 1 / 4 := by norm_num [f]
  refine ⟨?_, h2, ?_, inflection_set⟩
  · ext x
    constructor
    · rintro ⟨hx, hm⟩
      have hx : 0 < x := hx
      rcases lt_trichotomy x 2 with h | h | h
      · exact absurd hm (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨le_rfl, h⟩
          (strictMonoOn_f.mono fun y hy ↦ ⟨hx.trans_le hy.1, hy.2⟩))
      · exact h
      · exact absurd hm (NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h, le_rfl⟩
          (strictAntiOn_f.mono Set.Icc_subset_Ici_self))
    · rintro rfl
      refine ⟨two_pos, ?_⟩
      filter_upwards [Ioi_mem_nhds two_pos] with x hx
      rw [h2, f_eq (ne_of_gt hx)]
      linarith [sq_nonneg (1 / x - 1 / 2)]
  · refine Set.eq_empty_of_forall_notMem fun x ⟨hx, hm⟩ ↦ ?_
    have hx : 0 < x := hx
    rcases le_total x 2 with h | h
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := x / 2) ⟨by linarith, le_rfl⟩
        (strictMonoOn_f.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans h⟩) hm
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn (b := x + 1) ⟨le_rfl, by linarith⟩
        (strictAntiOn_f.mono fun y hy ↦ h.trans hy.1) hm

end Alt.Quadratic

end NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem04
