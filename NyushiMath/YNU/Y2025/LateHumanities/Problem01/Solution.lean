module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateHumanities.Problem01

open Set

/-- (i) の関数 F₁(x) = (x - 1)³ - 4|x - 1/2|³。 -/
noncomputable def F₁ (x : ℝ) : ℝ := (x - 1) ^ 3 - 4 * |x - 1 / 2| ^ 3

/-- (ii) の関数 Fₙ(x) = (x - 1)³ - (n + 1)²|x - c|³（c に k_{n-1} を入れる）。 -/
noncomputable def F (n : ℕ) (c x : ℝ) : ℝ := (x - 1) ^ 3 - ((n : ℝ) + 1) ^ 2 * |x - c| ^ 3

/-- 数列 {kₙ} の条件：(i) F₁ は 0 ≤ x ≤ 1 において x = k₁ で最大値をとる，
(ii) n = 2, 3, 4, … に対して Fₙ は 0 ≤ x ≤ 1 において x = kₙ で最大値をとる。 -/
def IsSeq (k : ℕ → ℝ) : Prop :=
  (k 1 ∈ Icc 0 1 ∧ IsMaxOn F₁ (Icc 0 1) (k 1)) ∧
    ∀ n ≥ 2, k n ∈ Icc 0 1 ∧ IsMaxOn (F n (k (n - 1))) (Icc 0 1) (k n)

/-- (i) の F₁ は (ii) の Fₙ で n = 1，c = 1/2 としたもの（(1 + 1)² = 4）。 -/
theorem F₁_eq : F₁ = F 1 (1 / 2) := by
  funext x
  unfold F₁ F
  norm_num

/-- x ≤ c では Fₙ(x) = (x - 1)³ + (n + 1)²(x - c)³。 -/
theorem F_of_le {n : ℕ} {c x : ℝ} (hx : x ≤ c) :
    F n c x = (x - 1) ^ 3 + ((n : ℝ) + 1) ^ 2 * (x - c) ^ 3 := by
  rw [F, abs_of_nonpos (sub_nonpos.2 hx)]
  ring

/-- c ≤ x では Fₙ(x) = (x - 1)³ - (n + 1)²(x - c)³。 -/
theorem F_of_ge {n : ℕ} {c x : ℝ} (hx : c ≤ x) :
    F n c x = (x - 1) ^ 3 - ((n : ℝ) + 1) ^ 2 * (x - c) ^ 3 := by
  rw [F, abs_of_nonneg (sub_nonneg.2 hx)]

/-- c ≤ x での Fₙ の導関数：Fₙ'(x) = 3(x - 1)² - 3(n + 1)²(x - c)²
= 3{(n + 2)x - 1 - (n + 1)c}{-nx - 1 + (n + 1)c}。 -/
theorem hasDerivAt_right (n : ℕ) (c x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 3 - ((n : ℝ) + 1) ^ 2 * (x - c) ^ 3)
      (3 * (((n : ℝ) + 2) * x - 1 - ((n : ℝ) + 1) * c) *
        (-(n : ℝ) * x - 1 + ((n : ℝ) + 1) * c)) x := by
  refine ((((hasDerivAt_id x).sub_const 1).pow 3).sub
    ((((hasDerivAt_id x).sub_const c).pow 3).const_mul (((n : ℝ) + 1) ^ 2))).congr_deriv ?_
  simp only [id]
  ring

/-- 0 < x < c では Fₙ'(x) = 3(x - 1)² + 3(n + 1)²(x - c)² > 0 だから，Fₙ は 0 ≤ x ≤ c で増加。 -/
theorem strictMonoOn_left {n : ℕ} {c : ℝ} (hc1 : c < 1) :
    StrictMonoOn (F n c) (Icc 0 c) := by
  have hg : StrictMonoOn (fun x : ℝ ↦ (x - 1) ^ 3 + ((n : ℝ) + 1) ^ 2 * (x - c) ^ 3)
      (Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 c) (by fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 3 + ((n : ℝ) + 1) ^ 2 * (x - c) ^ 3)
        (3 * (x - 1) ^ 2 + 3 * ((n : ℝ) + 1) ^ 2 * (x - c) ^ 2) x := by
      refine ((((hasDerivAt_id x).sub_const 1).pow 3).add
        ((((hasDerivAt_id x).sub_const c).pow 3).const_mul (((n : ℝ) + 1) ^ 2))).congr_deriv ?_
      simp only [id]
      ring
    rw [hd.deriv]
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : 0 ≤ ((n : ℝ) + 1) ^ 2 * (x - c) ^ 2 := by positivity
    nlinarith [mul_pos h1 h1]
  intro a ha b hb hab
  rw [F_of_le ha.2, F_of_le hb.2]
  exact hg ha hb hab

/-- c < x < ((n + 1)c + 1)/(n + 2) では Fₙ'(x) > 0 だから，Fₙ はこの範囲で増加。 -/
theorem strictMonoOn_mid {n : ℕ} {c : ℝ} (hc1 : c < 1) :
    StrictMonoOn (F n c) (Icc c ((((n : ℝ) + 1) * c + 1) / ((n : ℝ) + 2))) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hg : StrictMonoOn (fun x : ℝ ↦ (x - 1) ^ 3 - ((n : ℝ) + 1) ^ 2 * (x - c) ^ 3)
      (Icc c ((((n : ℝ) + 1) * c + 1) / ((n : ℝ) + 2))) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_right n c x).deriv]
    have h1 : ((n : ℝ) + 2) * x - 1 - ((n : ℝ) + 1) * c < 0 := by
      have := (lt_div_iff₀ hn).1 hx.2
      linarith
    have h2 : -(n : ℝ) * x - 1 + ((n : ℝ) + 1) * c < 0 := by
      have : (n : ℝ) * c ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_left hx.1.le (Nat.cast_nonneg n)
      linarith
    nlinarith [mul_pos_of_neg_of_neg h1 h2]
  intro a ha b hb hab
  rw [F_of_ge ha.1, F_of_ge hb.1]
  exact hg ha hb hab

/-- ((n + 1)c + 1)/(n + 2) < x < 1 では Fₙ'(x) < 0 だから，Fₙ はこの範囲で減少。 -/
theorem strictAntiOn_right {n : ℕ} {c : ℝ} (hc1 : c < 1) :
    StrictAntiOn (F n c) (Icc ((((n : ℝ) + 1) * c + 1) / ((n : ℝ) + 2)) 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcm : c ≤ (((n : ℝ) + 1) * c + 1) / ((n : ℝ) + 2) := by
    rw [le_div_iff₀ hn]
    linarith
  have hg : StrictAntiOn (fun x : ℝ ↦ (x - 1) ^ 3 - ((n : ℝ) + 1) ^ 2 * (x - c) ^ 3)
      (Icc ((((n : ℝ) + 1) * c + 1) / ((n : ℝ) + 2)) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_right n c x).deriv]
    have h1 : 0 < ((n : ℝ) + 2) * x - 1 - ((n : ℝ) + 1) * c := by
      have := (div_lt_iff₀ hn).1 hx.1
      linarith
    have h2 : -(n : ℝ) * x - 1 + ((n : ℝ) + 1) * c < 0 := by
      have : (n : ℝ) * c ≤ (n : ℝ) * x :=
        mul_le_mul_of_nonneg_left (hcm.trans hx.1.le) (Nat.cast_nonneg n)
      linarith
    nlinarith [mul_neg_of_pos_of_neg h1 h2]
  intro a ha b hb hab
  rw [F_of_ge (hcm.trans ha.1), F_of_ge (hcm.trans hb.1)]
  exact hg ha hb hab

/-- 0 ≤ c < 1 のとき，0 ≤ x ≤ 1 で Fₙ が x で最大値をとるのは x = ((n + 1)c + 1)/(n + 2) の
ときに限る。 -/
theorem isMaxOn_F_iff {n : ℕ} {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx : x ∈ Icc 0 1) :
    IsMaxOn (F n c) (Icc 0 1) x ↔ x = (((n : ℝ) + 1) * c + 1) / ((n : ℝ) + 2) := by
  set m := (((n : ℝ) + 1) * c + 1) / ((n : ℝ) + 2) with hm_def
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcm : c ≤ m := by
    rw [hm_def, le_div_iff₀ hn]
    linarith
  have hm1 : m ≤ 1 := by
    rw [hm_def, div_le_iff₀ hn]
    nlinarith
  have hmono : StrictMonoOn (F n c) (Icc 0 m) := by
    rw [← Icc_union_Icc_eq_Icc hc0 hcm]
    exact (strictMonoOn_left hc1).union (strictMonoOn_mid hc1) (isGreatest_Icc hc0)
      (isLeast_Icc hcm)
  have hanti : StrictAntiOn (F n c) (Icc m 1) := strictAntiOn_right hc1
  have hm0 : 0 ≤ m := hc0.trans hcm
  rw [isMaxOn_iff]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (h m ⟨hm0, hm1⟩)
        (not_le.2 (hmono ⟨hx.1, hlt.le⟩ ⟨hm0, le_rfl⟩ hlt))
    · exact absurd (h m ⟨hm0, hm1⟩)
        (not_le.2 (hanti ⟨le_rfl, hm1⟩ ⟨hgt.le, hx.2⟩ hgt))
  · rintro rfl y hy
    rcases le_total y m with hym | hmy
    · exact hmono.monotoneOn ⟨hy.1, hym⟩ ⟨hm0, le_rfl⟩ hym
    · exact hanti.antitoneOn ⟨le_rfl, hm1⟩ ⟨hmy, hy.2⟩ hmy

/-- 0 ≤ kₙ < 1 ならば k_{n+1} = ((n + 2)kₙ + 1)/(n + 3)。 -/
theorem k_succ {k : ℕ → ℝ} (hk : IsSeq k) {n : ℕ} (hn : 1 ≤ n) (h0 : 0 ≤ k n) (h1 : k n < 1) :
    k (n + 1) = (((n : ℝ) + 2) * k n + 1) / ((n : ℝ) + 3) := by
  obtain ⟨hmem, hmax⟩ := hk.2 (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at hmax
  rw [(isMaxOn_F_iff h0 h1 hmem).1 hmax]
  push_cast
  ring

/-- 条件 (i)，(ii) を満たす数列 {kₙ} が存在する。 -/
theorem exists_isSeq : ∃ k, IsSeq k := by
  refine ⟨fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2), ⟨⟨by norm_num, ?_⟩, ?_⟩⟩
  · rw [F₁_eq, isMaxOn_F_iff (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h0 : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
    have h1 : ((m : ℝ) + 1) / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one hm]
      linarith
    have hmem : (((m + 1 : ℕ) : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
      push_cast
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        linarith
    refine ⟨hmem, ?_⟩
    simp only [Nat.add_sub_cancel]
    rw [isMaxOn_F_iff h0 h1 hmem]
    push_cast
    field_simp
    ring

/-- (1) k₁ = 2/3。 -/
theorem part1 {k : ℕ → ℝ} (hk : IsSeq k) : k 1 = 2 / 3 := by
  obtain ⟨hmem, hmax⟩ := hk.1
  rw [F₁_eq, isMaxOn_F_iff (by norm_num) (by norm_num) hmem] at hmax
  rw [hmax]
  norm_num

/-- (2) n ≥ 1 に対して kₙ = (n + 1)/(n + 2)。 -/
theorem part2 {k : ℕ → ℝ} (hk : IsSeq k) {n : ℕ} (hn : 1 ≤ n) :
    k n = ((n : ℝ) + 1) / (n + 2) := by
  induction n, hn using Nat.le_induction with
  | base => rw [part1 hk]; norm_num
  | succ n hn ih =>
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h0 : 0 ≤ k n := by rw [ih]; positivity
    have h1 : k n < 1 := by
      rw [ih, div_lt_one hn2]
      linarith
    rw [k_succ hk hn h0 h1, ih]
    push_cast
    field_simp
    ring

end NyushiMath.YNU.Y2025.LateHumanities.Problem01
