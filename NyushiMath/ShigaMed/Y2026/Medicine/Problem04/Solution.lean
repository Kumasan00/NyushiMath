module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 滋賀医科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem04

open MeasureTheory Real

/-- 曲線 C の式 y = 2x log(x + 1) の右辺（x > 0 で考える）。 -/
noncomputable def curveC (x : ℝ) : ℝ := 2 * x * log (x + 1)

/-- 放物線 D の式 y = x² + bx + c の右辺。 -/
def parabolaD (b c x : ℝ) : ℝ := x ^ 2 + b * x + c

/-- 曲線 C: y = 2x log(x + 1)（x > 0）。 -/
def C : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = curveC p.1}

/-- 放物線 D: y = x² + bx + c。 -/
def D (b c : ℝ) : Set (ℝ × ℝ) := {p | p.2 = parabolaD b c p.1}

/-- 曲線 y = g(x) の x = t における接線：点 (t, g(t)) を通り，傾きが微分係数 g'(t) の直線。 -/
noncomputable def tangent (g : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv g t * (X.1 - t) + g t}

/-- 設定：C と D はちょうど2個の共有点をもち，x 座標が大きい方の共有点 P の x 座標が t で，
C と D は P において共通の接線をもつ。 -/
def Setting (b c t : ℝ) : Prop :=
  (C ∩ D b c).encard = 2 ∧ IsGreatest (Prod.fst '' (C ∩ D b c)) t ∧
    tangent curveC t = tangent (parabolaD b c) t

/-- (1) の関数 f(x) = 2x log(x + 1) - x²（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 2 * x * log (x + 1) - x ^ 2

/-- C と D で囲まれた部分：C 上にも D 上にもない点のうち，C と D を横切らずに行ける範囲
（C と D の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (b c : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ D b c ∧ Bornology.IsBounded (connectedComponentIn (C ∪ D b c)ᶜ p)}

/-- C と D で囲まれた部分の面積 S。 -/
noncomputable def area (b c : ℝ) : ℝ := (volume (region b c)).toReal

/-- f'(x) = 2log(x + 1) + 2x/(x + 1) - 2x の右辺。 -/
noncomputable def f₁ (x : ℝ) : ℝ := 2 * log (x + 1) + 2 * x / (x + 1) - 2 * x

/-- f の変曲点の x 座標 (-1 + √5)/2。 -/
noncomputable def xQ : ℝ := (-1 + √5) / 2

/-- xQ は x² + x - 1 = 0 の解。 -/
theorem xQ_sq : xQ ^ 2 + xQ - 1 = 0 := by
  have := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold xQ
  linear_combination this / 4

/-- 0 < xQ。 -/
theorem xQ_pos : 0 < xQ := by
  have := lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 5 by norm_num)
  unfold xQ
  linarith

/-- xQ < 1。 -/
theorem xQ_lt_one : xQ < 1 := by
  nlinarith [xQ_sq, xQ_pos]

/-- x > -1 で f'(x) = 2log(x + 1) + 2x/(x + 1) - 2x。 -/
theorem hasDerivAt_f {x : ℝ} (hx : -1 < x) : HasDerivAt f (f₁ x) x := by
  have h0 : x + 1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id x).const_mul 2).mul
    (((hasDerivAt_id x).add_const 1).log h0)).sub (hasDerivAt_pow 2 x)
  refine h.congr_deriv ?_
  simp only [f₁, id, Nat.cast_ofNat]
  ring

/-- x > -1 で f''(x) = -2(x - xQ)(x + 1 + xQ)/(x + 1)²。 -/
theorem hasDerivAt_f₁ {x : ℝ} (hx : -1 < x) :
    HasDerivAt f₁ (-2 * (x - xQ) * (x + 1 + xQ) / (x + 1) ^ 2) x := by
  have h0 : x + 1 ≠ 0 := by linarith
  have h1 := (hasDerivAt_id x).add_const (1 : ℝ)
  have h := (((h1.log h0).const_mul 2).add
    (((hasDerivAt_id x).const_mul 2).div h1 h0)).sub ((hasDerivAt_id x).const_mul 2)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  linear_combination -xQ_sq

/-- x > -1 で f の第2次導関数は -2(x - xQ)(x + 1 + xQ)/(x + 1)²。 -/
theorem deriv2_f {x : ℝ} (hx : -1 < x) :
    deriv^[2] f x = -2 * (x - xQ) * (x + 1 + xQ) / (x + 1) ^ 2 := by
  have h : deriv f =ᶠ[nhds x] f₁ := by
    filter_upwards [lt_mem_nhds hx] with y hy using (hasDerivAt_f hy).deriv
  exact h.deriv_eq.trans (hasDerivAt_f₁ hx).deriv

/-- (1) x > 0 で f''(x) = 0 となる x は (-1 + √5)/2。 -/
theorem part1 : {x | 0 < x ∧ deriv^[2] f x = 0} = {(-1 + √5) / 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  change _ ↔ x = xQ
  constructor
  · rintro ⟨hx, h⟩
    have h1 : 0 < x + 1 + xQ := by linarith [xQ_pos]
    rw [deriv2_f (by linarith), div_eq_zero_iff,
      or_iff_left (pow_ne_zero 2 (by linarith : x + 1 ≠ 0)), mul_eq_zero,
      or_iff_left h1.ne'] at h
    linarith
  · rintro rfl
    exact ⟨xQ_pos, by rw [deriv2_f (by linarith [xQ_pos])]; simp⟩

/-- 曲線 y = f(x) の x = t における接線と曲線の差 (f'(t)(x - t) + f(t)) - f(x)。 -/
noncomputable def gap (t x : ℝ) : ℝ := f₁ t * (x - t) + f t - f x

/-- 共通の接線をもつ条件：x = t で2曲線 y = g(x)，y = h(x) の接線が一致すれば，値と微分係数が
それぞれ等しい。 -/
theorem eq_of_tangent_eq {g h : ℝ → ℝ} {t : ℝ} (hT : tangent g t = tangent h t) :
    g t = h t ∧ deriv g t = deriv h t := by
  have h1 : (t, g t) ∈ tangent h t := by
    rw [← hT]
    simp [tangent]
  have h2 : (t + 1, deriv g t + g t) ∈ tangent h t := by
    rw [← hT]
    simp [tangent]
  simp only [tangent, Set.mem_ofPred_eq] at h1 h2
  constructor <;> linarith

/-- C の式 y = 2x log(x + 1) は f(x) + x² で，微分係数は f'(x) + 2x。 -/
theorem hasDerivAt_curveC {x : ℝ} (hx : -1 < x) : HasDerivAt curveC (f₁ x + 2 * x) x := by
  have h := (hasDerivAt_f hx).add (hasDerivAt_pow 2 x)
  have he : curveC = f + fun x ↦ x ^ 2 := by
    funext y
    simp [curveC, f]
  rw [he]
  refine h.congr_deriv ?_
  norm_num

/-- D の式の微分係数は 2x + b。 -/
theorem hasDerivAt_parabolaD (b c x : ℝ) : HasDerivAt (parabolaD b c) (2 * x + b) x := by
  have h := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul b)).add_const c
  refine h.congr_deriv ?_
  norm_num

/-- x = t で共通の接線をもつ条件は，b = f'(t)，c = f(t) - t f'(t)。 -/
theorem tangent_eq_iff {b c t : ℝ} (ht : 0 < t) :
    tangent curveC t = tangent (parabolaD b c) t ↔ b = f₁ t ∧ c = f t - t * f₁ t := by
  have hd := (hasDerivAt_curveC (by linarith : -1 < t)).deriv
  have hp := (hasDerivAt_parabolaD b c t).deriv
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := eq_of_tangent_eq h
    rw [hd, hp] at h2
    have hb : b = f₁ t := by linarith
    refine ⟨hb, ?_⟩
    rw [← hb]
    simp only [curveC, parabolaD, f] at h1 ⊢
    linarith
  · rintro ⟨rfl, rfl⟩
    have h1 : curveC t = parabolaD (f₁ t) (f t - t * f₁ t) t := by
      simp only [curveC, parabolaD, f]
      ring
    rw [tangent, tangent, hd, hp, h1, add_comm (f₁ t)]

/-- b = f'(t)，c = f(t) - t f'(t) のとき，D の式と C の式の差は，y = f(x) の接線と y = f(x) の差。 -/
theorem parabolaD_sub_curveC (t x : ℝ) :
    parabolaD (f₁ t) (f t - t * f₁ t) x - curveC x = gap t x := by
  simp only [parabolaD, curveC, gap, f]
  ring

/-- 設定の言い換え：t > 0，b = f'(t)，c = f(t) - t f'(t) で，曲線 y = f(x)（x > 0）と x = t における
接線の共有点はちょうど2個あり，その x 座標はすべて t 以下。 -/
theorem setting_iff {b c t : ℝ} : Setting b c t ↔
    0 < t ∧ (b = f₁ t ∧ c = f t - t * f₁ t) ∧ {x | 0 < x ∧ gap t x = 0}.encard = 2 ∧
      ∀ x, 0 < x → gap t x = 0 → x ≤ t := by
  have key : b = f₁ t ∧ c = f t - t * f₁ t →
      Prod.fst '' (C ∩ D b c) = {x | 0 < x ∧ gap t x = 0} := by
    rintro ⟨rfl, rfl⟩
    ext x
    have := parabolaD_sub_curveC t x
    constructor
    · rintro ⟨p, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
      have := parabolaD_sub_curveC t p.1
      exact ⟨h0, by rw [← this, ← h1, ← show p.2 = _ from h2, sub_self]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨(x, curveC x), ⟨⟨h0, rfl⟩, show curveC x = _ by linarith⟩, rfl⟩
  have hinj : Set.InjOn Prod.fst (C ∩ D b c) := by
    rintro p ⟨⟨-, h1⟩, -⟩ q ⟨⟨-, h2⟩, -⟩ h
    exact Prod.ext h (by rw [h1, h2, h])
  constructor
  · rintro ⟨h2, hg, hT⟩
    have ht : 0 < t := by
      obtain ⟨p, ⟨⟨h0, -⟩, -⟩, rfl⟩ := hg.1
      exact h0
    have hbc := (tangent_eq_iff ht).1 hT
    rw [key hbc] at hg
    refine ⟨ht, hbc, ?_, fun x h0 h ↦ hg.2 ⟨h0, h⟩⟩
    rw [← key hbc, hinj.encard_image, h2]
  · rintro ⟨ht, hbc, h2, hle⟩
    refine ⟨?_, ?_, (tangent_eq_iff ht).2 hbc⟩
    · rw [← hinj.encard_image, key hbc, h2]
    · rw [key hbc]
      exact ⟨⟨ht, by simp [gap]⟩, fun x hx ↦ hle x hx.1 hx.2⟩

/-- 接線の y 切片は f(t) - t f'(t) = t²(t - 1)/(t + 1)。 -/
theorem intercept_eq {t : ℝ} (ht : 0 < t) :
    f t - t * f₁ t = t ^ 2 * (t - 1) / (t + 1) := by
  have : t + 1 ≠ 0 := by linarith
  simp only [f, f₁]
  field_simp
  ring

/-- (2) b = 2log(t + 1) + 2t/(t + 1) - 2t，c = t²(t - 1)/(t + 1)。 -/
theorem part2 {b c t : ℝ} (h : Setting b c t) :
    b = 2 * log (t + 1) + 2 * t / (t + 1) - 2 * t ∧ c = t ^ 2 * (t - 1) / (t + 1) := by
  obtain ⟨ht, ⟨hb, hc⟩, -⟩ := setting_iff.1 h
  exact ⟨hb, hc.trans (intercept_eq ht)⟩

/-- f は x > -1 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Set.Ioi (-1)) :=
  fun _ hx ↦ (hasDerivAt_f hx).continuousAt.continuousWithinAt

/-- f' は x > -1 で連続。 -/
theorem continuousOn_f₁ : ContinuousOn f₁ (Set.Ioi (-1)) :=
  fun _ hx ↦ (hasDerivAt_f₁ hx).continuousAt.continuousWithinAt

/-- 0 ≤ x ≤ xQ で f' は増加。 -/
theorem strictMonoOn_f₁ : StrictMonoOn f₁ (Set.Icc 0 xQ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_f₁.mono fun x hx ↦ by
      rw [Set.mem_Ioi]
      linarith [hx.1]) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have := xQ_pos
  rw [(hasDerivAt_f₁ (by linarith [hx.1])).deriv]
  have h1 : 0 < x + 1 := by linarith [hx.1]
  have h2 : 0 < (xQ - x) * (x + 1 + xQ) := mul_pos (by linarith [hx.2]) (by linarith)
  exact div_pos (by linarith) (by positivity)

/-- x ≥ xQ で f' は減少。 -/
theorem strictAntiOn_f₁ : StrictAntiOn f₁ (Set.Ici xQ) := by
  have := xQ_pos
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuousOn_f₁.mono fun x hx ↦ by
      rw [Set.mem_Ici] at hx
      rw [Set.mem_Ioi]
      linarith) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_f₁ (by linarith)).deriv]
  have h1 : 0 < x + 1 := by linarith
  have h2 : 0 < (x - xQ) * (x + 1 + xQ) := mul_pos (by linarith) (by linarith)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- 0 ≤ x ≤ xQ で曲線 y = f(x) は下に凸。 -/
theorem strictConvexOn_f : StrictConvexOn ℝ (Set.Icc 0 xQ) f := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _)
    (continuousOn_f.mono fun x hx ↦ ?_) ?_
  · rw [Set.mem_Ioi]
    linarith [hx.1]
  · rw [interior_Icc]
    refine (strictMonoOn_f₁.mono Set.Ioo_subset_Icc_self).congr fun x hx ↦ ?_
    exact ((hasDerivAt_f (by linarith [hx.1])).deriv).symm

/-- 接線と曲線の差の x についての微分係数は f'(t) - f'(x)。 -/
theorem hasDerivAt_gap (t : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (gap t) (f₁ t - f₁ x) x := by
  have h := ((((hasDerivAt_id x).sub_const t).const_mul (f₁ t)).add_const (f t)).sub
    (hasDerivAt_f hx)
  exact h.congr_deriv (by ring)

/-- 接線と曲線の差は x > -1 で x について連続。 -/
theorem continuousOn_gap (t : ℝ) : ContinuousOn (gap t) (Set.Ioi (-1)) :=
  fun _ hx ↦ (hasDerivAt_gap t hx).continuousAt.continuousWithinAt

/-- 接線は接点で曲線と共有点をもつ。 -/
theorem gap_self (t : ℝ) : gap t t = 0 := by simp [gap]

/-- x = 0 での接線と曲線の差は，接線の y 切片 f(t) - t f'(t)。 -/
theorem gap_zero (t : ℝ) : gap t 0 = f t - t * f₁ t := by
  simp only [gap, f]
  ring

/-- 0 < t ≤ xQ のとき，0 < x < t で曲線は接線の上側にある。 -/
theorem gap_neg {t x : ℝ} (ht : t ≤ xQ) (hx : 0 < x) (hxt : x < t) : gap t x < 0 := by
  have hm : StrictMonoOn (gap t) (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_gap t).mono fun y hy ↦ ?_) fun y hy ↦ ?_
    · rw [Set.mem_Ioi]
      linarith [hy.1]
    · rw [interior_Icc] at hy
      rw [(hasDerivAt_gap t (by linarith [hy.1])).deriv, sub_pos]
      exact strictMonoOn_f₁ ⟨hy.1.le, hy.2.le.trans ht⟩ ⟨by linarith, ht⟩ hy.2
  rw [← gap_self t]
  exact hm ⟨hx.le, hxt.le⟩ ⟨by linarith, le_rfl⟩ hxt

/-- t ≥ xQ のとき，x ≥ xQ で曲線は接点以外で接線の下側にある。 -/
theorem gap_pos {t x : ℝ} (ht : xQ ≤ t) (hx : xQ ≤ x) (hxt : x ≠ t) : 0 < gap t x := by
  have h0 := xQ_pos
  rw [← gap_self t]
  rcases hxt.lt_or_gt with h | h
  · have hm : StrictAntiOn (gap t) (Set.Icc xQ t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        ((continuousOn_gap t).mono fun y hy ↦ ?_) fun y hy ↦ ?_
      · rw [Set.mem_Ioi]
        linarith [hy.1]
      · rw [interior_Icc] at hy
        rw [(hasDerivAt_gap t (by linarith [hy.1])).deriv, sub_neg]
        exact strictAntiOn_f₁ hy.1.le ht hy.2
    exact hm ⟨hx, h.le⟩ ⟨ht, le_rfl⟩ h
  · have hm : StrictMonoOn (gap t) (Set.Ici t) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _)
        ((continuousOn_gap t).mono fun y hy ↦ ?_) fun y hy ↦ ?_
      · rw [Set.mem_Ici] at hy
        rw [Set.mem_Ioi]
        linarith
      · rw [interior_Ici, Set.mem_Ioi] at hy
        rw [(hasDerivAt_gap t (by linarith)).deriv, sub_pos]
        exact strictAntiOn_f₁ ht (ht.trans hy.le) hy
    exact hm (Set.mem_Ici.2 le_rfl) h.le h

/-- 下に凸な部分の弦：0 ≤ x₁ < x < x₂ ≤ xQ で，x₁，x₂ において曲線が接線の下側（接線上も含む）に
あれば，x では接線の真に下側にある。 -/
theorem gap_pos_of_between {t x₁ x x₂ : ℝ} (h₁ : 0 ≤ x₁) (hx₁ : x₁ < x) (hx₂ : x < x₂)
    (h₂ : x₂ ≤ xQ) (hg₁ : 0 ≤ gap t x₁) (hg₂ : 0 ≤ gap t x₂) : 0 < gap t x := by
  have hd : 0 < x₂ - x₁ := by linarith
  have ha : 0 < (x₂ - x) / (x₂ - x₁) := div_pos (by linarith) hd
  have hb : 0 < (x - x₁) / (x₂ - x₁) := div_pos (by linarith) hd
  have hab : (x₂ - x) / (x₂ - x₁) + (x - x₁) / (x₂ - x₁) = 1 := by
    field_simp
    ring
  have hx : (x₂ - x) / (x₂ - x₁) * x₁ + (x - x₁) / (x₂ - x₁) * x₂ = x := by
    field_simp
    ring
  have h := strictConvexOn_f.2 ⟨h₁, by linarith⟩ ⟨by linarith, h₂⟩ (by linarith) ha hb hab
  simp only [smul_eq_mul] at h
  rw [hx] at h
  have h3 := mul_nonneg ha.le hg₁
  have h4 := mul_nonneg hb.le hg₂
  simp only [gap] at h3 h4 ⊢
  linear_combination h + h3 + h4 + f₁ t * hx + (f t - f₁ t * t) * hab

/-- t ≥ 1 のとき，接線の y 切片は 0 以上なので，x > 0 で曲線は接点以外で接線の下側にある。 -/
theorem gap_pos_of_one_le {t x : ℝ} (ht : 1 ≤ t) (hx : 0 < x) (hxt : x ≠ t) : 0 < gap t x := by
  have hq := xQ_lt_one
  rcases lt_or_ge x xQ with h | h
  · refine gap_pos_of_between le_rfl hx h le_rfl ?_
      (gap_pos (by linarith) le_rfl (by linarith)).le
    rw [gap_zero, intercept_eq (by linarith)]
    exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by linarith)
  · exact gap_pos (by linarith) h hxt

/-- xQ < t < 1 のとき，接線は曲線と 0 < x < xQ の範囲のただ1点 x = γ で交わり，0 ≤ x < γ で曲線は接線の
上側，x > γ で接点以外で接線の下側にある。 -/
theorem exists_crossing {t : ℝ} (ht : xQ < t) (ht1 : t < 1) :
    ∃ γ, 0 < γ ∧ γ < xQ ∧ gap t γ = 0 ∧ (∀ x, 0 ≤ x → x < γ → gap t x < 0) ∧
      ∀ x, γ < x → x ≠ t → 0 < gap t x := by
  have hq := xQ_pos
  have ht0 : 0 < t := hq.trans ht
  have hgq : 0 < gap t xQ := gap_pos ht.le le_rfl ht.ne
  have hg0 : gap t 0 < 0 := by
    rw [gap_zero, intercept_eq (by linarith)]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      (by linarith)
  obtain ⟨γ, ⟨h0, h1⟩, h⟩ := intermediate_value_Ioo hq.le
    ((continuousOn_gap t).mono fun x hx ↦ by
      rw [Set.mem_Ioi]
      linarith [hx.1]) ⟨hg0, hgq⟩
  refine ⟨γ, h0, h1, h, fun x hx hxγ ↦ ?_, fun x hx hxt ↦ ?_⟩
  · by_contra! hc
    exact (gap_pos_of_between hx hxγ h1 le_rfl hc hgq.le).ne' h
  · rcases lt_or_ge x xQ with hxq | hxq
    · exact gap_pos_of_between h0.le hx hxq le_rfl h.ge hgq.le
    · exact gap_pos ht.le hxq hxt

/-- 設定を満たす t の範囲は xQ < t < 1。 -/
theorem exists_setting_iff (t : ℝ) : (∃ b c, Setting b c t) ↔ xQ < t ∧ t < 1 := by
  constructor
  · rintro ⟨b, c, h⟩
    obtain ⟨ht, -, h2, hle⟩ := setting_iff.1 h
    -- 接点以外に 0 < x < t の共有点がある
    obtain ⟨x, ⟨hx, hgx⟩, hxt⟩ :=
      Set.exists_ne_of_one_lt_encard (by rw [h2]; exact Nat.one_lt_ofNat) t
    refine ⟨?_, ?_⟩
    · by_contra! hc
      exact (gap_neg hc hx (lt_of_le_of_ne (hle x hx hgx) hxt)).ne hgx
    · by_contra! hc
      exact (gap_pos_of_one_le hc hx hxt).ne' hgx
  · rintro ⟨ht, ht1⟩
    obtain ⟨γ, h0, h1, h, hneg, hpos⟩ := exists_crossing ht ht1
    have hz : ∀ x, 0 < x → gap t x = 0 → x = γ ∨ x = t := by
      intro x hx hgx
      by_contra! hc
      rcases hc.1.lt_or_gt with h' | h'
      · exact (hneg x hx.le h').ne hgx
      · exact (hpos x h' hc.2).ne' hgx
    refine ⟨_, _, setting_iff.2 ⟨by linarith, ⟨rfl, rfl⟩, ?_, fun x hx hgx ↦ ?_⟩⟩
    · rw [← Set.encard_pair (show γ ≠ t by linarith)]
      congr 1
      ext x
      constructor
      · exact fun hx ↦ hz x hx.1 hx.2
      · rintro (rfl | rfl)
        · exact ⟨h0, h⟩
        · exact ⟨by linarith, gap_self _⟩
    · rcases hz x hx hgx with rfl | rfl <;> linarith

/-- (3) t のとりうる値の範囲は (-1 + √5)/2 < t < 1。 -/
theorem part3 (t : ℝ) : (∃ b c, Setting b c t) ↔ t ∈ Set.Ioo ((-1 + √5) / 2) 1 := by
  exact exists_setting_iff t

/-- 囲まれた部分は，2つの共有点の間で C の上側，D の下側にある部分：xQ < t < 1 で，γ を P でない
共有点の x 座標とすると，γ ≤ x ≤ t，2x log(x + 1) ≤ y ≤ x² + bx + c の表す図形。 -/
theorem region_eq {t γ : ℝ} (hγt : γ < t) (hγ : 0 < γ) (h : gap t γ = 0)
    (hneg : ∀ x, 0 ≤ x → x < γ → gap t x < 0) (hpos : ∀ x, γ < x → x ≠ t → 0 < gap t x) :
    region (f₁ t) (f t - t * f₁ t) = {p | p.1 ∈ Set.Icc γ t ∧
      p.2 ∈ Set.Icc (curveC p.1) (parabolaD (f₁ t) (f t - t * f₁ t) p.1)} := by
  set c := f t - t * f₁ t with hc
  have hsub : ∀ x, parabolaD (f₁ t) c x - curveC x = gap t x := parabolaD_sub_curveC t
  have hcont : ContinuousOn curveC (Set.Ioi (-1)) :=
    fun _ hx ↦ (hasDerivAt_curveC hx).continuousAt.continuousWithinAt
  have hcD : Continuous (parabolaD (f₁ t) c) := by
    unfold parabolaD
    fun_prop
  have hc0 : c < 0 := by
    rw [hc, ← gap_zero]
    exact hneg 0 le_rfl hγ
  refine closure_enclosed_eq_between_of_graphs
    (hcont.mono fun x hx ↦ ?_) hcD.continuousOn hγt (fun x hx ↦ ?_) ?_ ?_ ?_
    (fun x hx ↦ Or.inl ⟨by linarith [hx.1], rfl⟩) (fun x _ ↦ Or.inr rfl) ?_
  · rw [Set.mem_Ioi]
    linarith [hx.1]
  · linarith [hsub x, hpos x hx.1 hx.2.ne]
  · linarith [hsub γ]
  · linarith [hsub t, gap_self t]
  · rintro q (hq | hq)
    · exact Or.inl hq.2
    · exact Or.inr hq
  rintro ⟨x, y⟩ hp hx
  rcases le_or_gt x 0 with hx0 | hx0
  · -- x ≤ 0 には C の点がないので，D の上側なら上へ，下側なら下へ遠くに行ける
    have hS : ∀ q ∈ C ∪ D (f₁ t) c, q.1 = x → q.2 = parabolaD (f₁ t) c x := by
      rintro q (hq | hq) rfl
      · exact absurd hq.1 hx0.not_gt
      · exact hq
    have hy : y ≠ parabolaD (f₁ t) c x := fun hy ↦ hp (Or.inr hy)
    rcases hy.lt_or_gt with hy | hy
    · exact not_isBounded_connectedComponentIn_of_below fun q hq hqx ↦ by rwa [hS q hq hqx]
    · exact not_isBounded_connectedComponentIn_of_above fun q hq hqx ↦ by rwa [hS q hq hqx]
  -- C を x ≤ 0 の範囲に，D より上にあるように連続につなげた曲線 y = w(x)
  obtain ⟨w, hw, hwC, hwD⟩ : ∃ w : ℝ → ℝ, Continuous w ∧ (∀ x, 0 ≤ x → w x = curveC x) ∧
      ∀ x, x ≤ 0 → parabolaD (f₁ t) c x < w x := by
    refine ⟨fun x ↦ curveC (max x 0) + (parabolaD (f₁ t) c (min x 0) - c), ?_, ?_, ?_⟩
    · refine (hcont.comp_continuous (by fun_prop) fun x ↦ ?_).add
        ((hcD.comp (by fun_prop)).sub continuous_const)
      exact lt_of_lt_of_le (by norm_num) (le_max_right x 0)
    · intro x hx
      simp [hx, parabolaD]
    · intro x hx
      simp only [max_eq_right hx, min_eq_left hx, curveC]
      linarith
  have hS : ∀ q ∈ C ∪ D (f₁ t) c, q.2 = w q.1 ∨ q.2 = parabolaD (f₁ t) c q.1 := by
    rintro q (hq | hq)
    · exact Or.inl (by rw [hwC _ hq.1.le, hq.2])
    · exact Or.inr hq
  have hyw : y ≠ w x := fun hy ↦ hp (Or.inl ⟨hx0, by rw [hy, hwC x hx0.le]⟩)
  have hyD : y ≠ parabolaD (f₁ t) c x := fun hy ↦ hp (Or.inr hy)
  rcases not_and_or.1 hx with hx | hx <;> push Not at hx
  · -- x < γ では C が D の上側にあるので，2曲線の間を通って左へ行ける
    refine not_isBounded_connectedComponentIn_of_graphs hw hcD hS (d := -1) (by norm_num)
      (fun s hs ↦ ?_) hyw hyD
    dsimp only at hx
    rcases le_or_gt (x + s * -1) 0 with h' | h'
    · exact (hwD _ h').ne'
    · rw [hwC _ h'.le]
      linarith [hsub (x + s * -1), hneg _ h'.le (by linarith)]
  · -- x > t では D が C の上側にあるので，2曲線の間を通って右へ行ける
    refine not_isBounded_connectedComponentIn_of_graphs hw hcD hS (d := 1) (by norm_num)
      (fun s hs ↦ ?_) hyw hyD
    dsimp only at hx
    rw [hwC _ (by linarith)]
    linarith [hsub (x + s * 1), hpos (x + s * 1) (by linarith) (by linarith)]

/-- 0 以上の範囲では，接線と曲線の差は積分可能。 -/
theorem intervalIntegrable_gap (t : ℝ) {x₁ x₂ : ℝ} (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) :
    IntervalIntegrable (gap t) volume x₁ x₂ :=
  ((continuousOn_gap t).mono fun x hx ↦ by
    rw [Set.mem_Ioi]
    linarith [hx.1, le_min h₁ h₂]).intervalIntegrable

/-- 面積の積分表示：γ を P でない共有点の x 座標とすると，S は ∫_γ^t (接線 - 曲線) dx。 -/
theorem area_eq_integral {t γ : ℝ} (hγt : γ < t) (hγ : 0 < γ) (h : gap t γ = 0)
    (hneg : ∀ x, 0 ≤ x → x < γ → gap t x < 0) (hpos : ∀ x, γ < x → x ≠ t → 0 < gap t x) :
    area (f₁ t) (f t - t * f₁ t) = ∫ x in γ..t, gap t x := by
  have hsub := parabolaD_sub_curveC t
  rw [area, region_eq hγt hγ h hneg hpos, area_between hγt.le]
  · simp only [hsub]
  · exact ContinuousOn.integrableOn_Icc fun x hx ↦
      (hasDerivAt_curveC (by linarith [hx.1])).continuousAt.continuousWithinAt
  · exact ContinuousOn.integrableOn_Icc fun x _ ↦
      (hasDerivAt_parabolaD _ _ x).continuousAt.continuousWithinAt
  · intro x hx
    have : 0 ≤ gap t x := by
      rcases hx.1.eq_or_lt with rfl | h1
      · exact h.ge
      rcases hx.2.eq_or_lt with rfl | h2
      · exact (gap_self _).ge
      exact (hpos x h1 h2.ne).le
    linarith [hsub x]

/-- ∫_0^t max(接線 - 曲線, 0) dx。0 ≤ x < γ では曲線が接線の上側にあるので，面積 S はこの形で，
γ を使わずに t の関数として表せる。 -/
noncomputable def areaFn (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, max (gap t x) 0

/-- xQ < t < 1 のとき S = ∫_0^t max(接線 - 曲線, 0) dx。また S > 0。 -/
theorem area_eq_areaFn {t : ℝ} (ht : xQ < t) (ht1 : t < 1) :
    area (f₁ t) (f t - t * f₁ t) = areaFn t ∧ 0 < areaFn t := by
  obtain ⟨γ, h0, h1, h, hneg, hpos⟩ := exists_crossing ht ht1
  have hγt := h1.trans ht
  have hint : ∀ {x₁ x₂ : ℝ}, 0 ≤ x₁ → 0 ≤ x₂ →
      IntervalIntegrable (fun x ↦ max (gap t x) 0) volume x₁ x₂ := fun {x₁ x₂} h₁ h₂ ↦
    (((continuousOn_gap t).mono fun x hx ↦ by
      rw [Set.mem_Ioi]
      linarith [hx.1, le_min h₁ h₂]).sup continuousOn_const).intervalIntegrable
  have hz : ∫ x in (0 : ℝ)..γ, max (gap t x) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_]
    · simp
    · rw [Set.uIcc_of_le h0.le] at hx
      refine max_eq_right ?_
      rcases hx.2.eq_or_lt with rfl | h2
      · exact h.le
      · exact (hneg x hx.1 h2).le
  have he : areaFn t = ∫ x in γ..t, gap t x := by
    rw [areaFn, ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl h0.le)
      (hint h0.le (by linarith)), hz, zero_add]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hγt.le] at hx
    refine max_eq_left ?_
    rcases hx.1.eq_or_lt with rfl | h1
    · exact h.ge
    rcases hx.2.eq_or_lt with rfl | h2
    · exact (gap_self _).ge
    exact (hpos x h1 h2.ne).le
  refine ⟨(area_eq_integral hγt h0 h hneg hpos).trans he.symm, ?_⟩
  rw [he]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_gap t h0.le (by linarith)) (fun x hx ↦ hpos x hx.1 hx.2.ne) hγt

/-- 接線の動き：x を固定して t を xQ < t，x ≤ t の範囲で 1 まで増やすと，接線の x での値は増える
（t についての微分係数は f''(t)(x - t)）。 -/
theorem gap_le_gap_one {t x : ℝ} (ht : xQ < t) (ht1 : t < 1) (hxt : x ≤ t) :
    gap t x ≤ gap 1 x := by
  have hq := xQ_pos
  have hd : ∀ s ∈ Set.Icc t 1, HasDerivAt (fun s ↦ gap s x)
      (-2 * (s - xQ) * (s + 1 + xQ) / (s + 1) ^ 2 * (x - s)) s := by
    intro s hs
    have hs' : -1 < s := by linarith [hs.1]
    have h := (((hasDerivAt_f₁ hs').mul ((hasDerivAt_id s).const_sub x)).add
      (hasDerivAt_f hs')).sub_const (f x)
    exact h.congr_deriv (by simp only [id]; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc t 1)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_) ⟨le_rfl, ht1.le⟩ ⟨ht1.le, le_rfl⟩ ht1.le
  replace hs := interior_subset hs
  rw [(hd s hs).deriv]
  have h1 : 0 < s + 1 := by linarith [hs.1]
  have h2 : 0 ≤ (s - xQ) * (s + 1 + xQ) := mul_nonneg (by linarith [hs.1]) (by linarith)
  exact mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by linarith [hs.1])

/-- t = 1 のとき，0 ≤ x ≤ 1 で曲線は接線の下側（接線上も含む）にある。 -/
theorem gap_one_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gap 1 x := by
  rcases hx.eq_or_lt with rfl | h0
  · rw [gap_zero, intercept_eq one_pos]
    norm_num
  rcases eq_or_ne x 1 with rfl | h1
  · exact (gap_self 1).ge
  · exact (gap_pos_of_one_le le_rfl h0 h1).le

/-- ∫_0^1 {(2log 2 - 1)x - f(x)} dx = log 2 - 2/3。 -/
theorem integral_gap_one : ∫ x in (0 : ℝ)..1, gap 1 x = log 2 - 2 / 3 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x ↦ (2 * log 2 - 1) * (x ^ 2 / 2) - (x ^ 2 * log (x + 1) - x ^ 2 / 2 + x
        - log (x + 1) - x ^ 3 / 3)) (gap 1 x) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h0 : x + 1 ≠ 0 := by linarith [hx.1]
    have hl := ((hasDerivAt_id x).add_const (1 : ℝ)).log h0
    have h := (((hasDerivAt_pow 2 x).div_const 2).const_mul (2 * log 2 - 1)).sub
      (((((hasDerivAt_pow 2 x).mul hl).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        (hasDerivAt_id x)).sub hl |>.sub ((hasDerivAt_pow 3 x).div_const 3))
    refine h.congr_deriv ?_
    simp only [gap, f, f₁, id, one_add_one_eq_two]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_gap 1 le_rfl zero_le_one)]
  norm_num
  ring

/-- S は t = 1 のときの面積 log 2 - 2/3 より小さい。 -/
theorem areaFn_lt {t : ℝ} (ht : xQ < t) (ht1 : t < 1) : areaFn t < log 2 - 2 / 3 := by
  have hq := xQ_pos
  have ht0 : 0 ≤ t := by linarith
  have h1 : areaFn t ≤ ∫ x in (0 : ℝ)..t, gap 1 x := by
    refine intervalIntegral.integral_mono_on ht0 ?_ (intervalIntegrable_gap 1 le_rfl ht0)
      fun x hx ↦ max_le (gap_le_gap_one ht ht1 hx.2) (gap_one_nonneg hx.1)
    exact (((continuousOn_gap t).mono fun x hx ↦ by
      rw [Set.uIcc_of_le ht0] at hx
      rw [Set.mem_Ioi]
      linarith [hx.1]).sup continuousOn_const).intervalIntegrable
  have h2 : 0 < ∫ x in t..1, gap 1 x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_gap 1 ht0 zero_le_one)
      (fun x hx ↦ gap_pos_of_one_le le_rfl (by linarith [hx.1]) hx.2.ne) ht1
  rw [← integral_gap_one, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_gap 1 le_rfl ht0) (intervalIntegrable_gap 1 ht0 zero_le_one)]
  linarith

/-- S は t について連続（xQ ≤ t ≤ 1）。 -/
theorem continuousOn_areaFn : ContinuousOn areaFn (Set.Icc xQ 1) := by
  have hq := xQ_pos
  -- x，t を 0 以上に制限して，全体で連続な関数の積分にする
  have hm : ∀ x : ℝ, max x 0 ∈ Set.Ioi (-1 : ℝ) := fun x ↦
    lt_of_lt_of_le (by norm_num) (le_max_right x 0)
  have hf : Continuous fun x : ℝ ↦ f (max x 0) :=
    continuousOn_f.comp_continuous (by fun_prop) hm
  have hf₁ : Continuous fun x : ℝ ↦ f₁ (max x 0) :=
    continuousOn_f₁.comp_continuous (by fun_prop) hm
  have hg : Continuous (Function.uncurry fun t x : ℝ ↦ max (gap (max t 0) (max x 0)) 0) := by
    have h1 := hf.comp (continuous_fst (X := ℝ) (Y := ℝ))
    have h2 := hf₁.comp (continuous_fst (X := ℝ) (Y := ℝ))
    have h3 := hf.comp (continuous_snd (X := ℝ) (Y := ℝ))
    exact (((h2.mul (((continuous_snd.max continuous_const).sub
      (continuous_fst.max continuous_const)))).add h1).sub h3).max continuous_const
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hg continuous_id).continuousOn.congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := by linarith [ht.1]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le ht0] at hx
  simp only [max_eq_left ht0, max_eq_left hx.1]

/-- t = xQ のとき，0 ≤ x ≤ xQ で曲線は接線の上側にあるので，∫_0^t max(接線 - 曲線, 0) dx = 0。 -/
theorem areaFn_xQ : areaFn xQ = 0 := by
  have hq := xQ_pos
  rw [areaFn, intervalIntegral.integral_congr_ae (g := fun _ ↦ 0)]
  · simp
  · refine Filter.Eventually.of_forall fun x hx ↦ max_eq_right ?_
    rw [Set.uIoc_of_le hq.le] at hx
    rcases hx.2.eq_or_lt with rfl | h
    · exact (gap_self _).le
    · exact (gap_neg le_rfl hx.1 h).le

/-- t = 1 のとき ∫_0^t max(接線 - 曲線, 0) dx = log 2 - 2/3。 -/
theorem areaFn_one : areaFn 1 = log 2 - 2 / 3 := by
  rw [areaFn, ← integral_gap_one]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact max_eq_left (gap_one_nonneg hx.1)

/-- (4) C と D で囲まれた部分の面積 S のとりうる値の範囲は 0 < S < log 2 - 2/3。 -/
theorem part4 (S : ℝ) :
    (∃ b c t, Setting b c t ∧ area b c = S) ↔ S ∈ Set.Ioo 0 (log 2 - 2 / 3) := by
  constructor
  · rintro ⟨b, c, t, h, rfl⟩
    obtain ⟨ht, ht1⟩ := (exists_setting_iff t).1 ⟨b, c, h⟩
    obtain ⟨-, ⟨rfl, rfl⟩, -⟩ := setting_iff.1 h
    obtain ⟨he, hp⟩ := area_eq_areaFn ht ht1
    rw [he]
    exact ⟨hp, areaFn_lt ht ht1⟩
  · intro hS
    rw [← areaFn_xQ, ← areaFn_one] at hS
    obtain ⟨t, ⟨ht, ht1⟩, rfl⟩ := intermediate_value_Ioo xQ_lt_one.le continuousOn_areaFn hS
    obtain ⟨b, c, h⟩ := (exists_setting_iff t).2 ⟨ht, ht1⟩
    refine ⟨b, c, t, h, ?_⟩
    obtain ⟨-, ⟨rfl, rfl⟩, -⟩ := setting_iff.1 h
    exact (area_eq_areaFn ht ht1).1

end NyushiMath.ShigaMed.Y2026.Medicine.Problem04
