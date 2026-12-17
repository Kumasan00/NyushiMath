module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Distance

/-!
# 北海道大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem04

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 放物線 C₁: y = x² - 3x の式。 -/
def f (x : ℝ) : ℝ := x ^ 2 - 3 * x

/-- 円 C₂: x² + y² = r²。 -/
def C₂ (r : ℝ) : Set Plane := {X | X 0 ^ 2 + X 1 ^ 2 = r ^ 2}

/-- C₁ の点 (t, t² - 3t) における C₁ の接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set Plane := {X | X 1 = deriv f t * (X 0 - t) + f t}

/-- 直線 ℓ が C₁ と C₂ の両方に接する：ℓ は C₁ のある点における C₁ の接線で，C₂ との共有点が
ただ 1 つ。 -/
def IsCommonTangent (r : ℝ) (ℓ : Set Plane) : Prop :=
  (∃ t, ℓ = tangent t) ∧ (ℓ ∩ C₂ r).encard = 1

/-- f の導関数は f'(t) = 2t - 3。 -/
theorem deriv_f (t : ℝ) : deriv f t = 2 * t - 3 := by
  have h : HasDerivAt f (2 * t - 3) t := by
    have := (hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul 3)
    convert this using 1
    · funext x
      simp [f]
    · simp
  exact h.deriv

/-- C₁ の点 (a, a² - 3a) における接線は y = (2a - 3)x - a²。 -/
theorem tangent_eq (a : ℝ) : tangent a = {X | X 1 = (2 * a - 3) * X 0 - a ^ 2} := by
  ext X
  simp only [tangent, Set.mem_ofPred_eq, deriv_f, f]
  constructor <;> intro h <;> rw [h] <;> ring

/-- 接線の方程式の標準形：(2a - 3)x - y - a² = 0。 -/
theorem tangent_eq_line (a : ℝ) :
    tangent a = {X : Plane | (2 * a - 3) * X 0 + (-1) * X 1 + (-a ^ 2) = 0} := by
  rw [tangent_eq]
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- 点と直線の距離の公式の値：原点と (2a - 3)x - y - a² = 0 の距離は a²/√((2a - 3)² + 1)。 -/
theorem dist_formula (a : ℝ) :
    |(2 * a - 3) * O 0 + (-1) * O 1 + (-a ^ 2)| / √((2 * a - 3) ^ 2 + (-1) ^ 2) =
      a ^ 2 / √((2 * a - 3) ^ 2 + 1) := by
  simp [O, abs_of_nonneg (sq_nonneg a)]

/-- 接線と原点の距離は a²/√((2a - 3)² + 1)。 -/
theorem infDist_O_tangent (a : ℝ) :
    Metric.infDist O (tangent a) = a ^ 2 / √((2 * a - 3) ^ 2 + 1) := by
  rw [tangent_eq_line, NyushiMath.infDist_line O (Or.inr (by norm_num)) (-a ^ 2), dist_formula]

/-- (1) C₁ の点 (a, a² - 3a) における C₁ の接線は y = (2a - 3)x - a² で，この接線と原点の距離は
a²/√((2a - 3)² + 1)。 -/
theorem part1 (a : ℝ) :
    tangent a = {X | X 1 = (2 * a - 3) * X 0 - a ^ 2} ∧
      Metric.infDist O (tangent a) = a ^ 2 / √((2 * a - 3) ^ 2 + 1) :=
  ⟨tangent_eq a, infDist_O_tangent a⟩

/-- 円 C₂ は原点を中心とする半径 r の円。 -/
theorem C₂_eq_sphere {r : ℝ} (hr : 0 < r) : C₂ r = Metric.sphere O r := by
  ext X
  rw [Metric.mem_sphere, EuclideanSpace.dist_eq, Real.sqrt_eq_iff_eq_sq (by positivity) hr.le]
  simp [C₂, O, Fin.sum_univ_two]

/-- 接線と C₂ の共有点がただ 1 つであることは，原点と接線の距離が r に等しいことと同値。 -/
theorem encard_tangent_inter_C₂_eq_one_iff {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (tangent a ∩ C₂ r).encard = 1 ↔ a ^ 2 / √((2 * a - 3) ^ 2 + 1) = r := by
  rw [Set.inter_comm, C₂_eq_sphere hr, tangent_eq_line,
    NyushiMath.encard_sphere_inter_line O (Or.inr (by norm_num)) (-a ^ 2) r, dist_formula]
  split_ifs with h₁ h₂
  · simp only [OfNat.ofNat_ne_one, false_iff]
    exact h₁.ne
  · simpa using h₂
  · simpa using h₂

/-- d(a) ≥ 0，r > 0 なので，d(a) = r と d(a)² = r² は同値。 -/
theorem dist_eq_iff {r : ℝ} (hr : 0 < r) (a : ℝ) :
    a ^ 2 / √((2 * a - 3) ^ 2 + 1) = r ↔ a ^ 4 / ((2 * a - 3) ^ 2 + 1) = r ^ 2 := by
  rw [← pow_left_inj₀ (by positivity) hr.le two_ne_zero, div_pow, Real.sq_sqrt (by positivity),
    ← pow_mul]

/-- 接点が異なれば接線も異なる。 -/
theorem tangent_injective : Function.Injective tangent := by
  intro a b h
  have h₀ : (!₂[0, -a ^ 2] : Plane) ∈ tangent b := by
    rw [← h, tangent_eq]
    simp
  have h₁ : (!₂[1, 2 * a - 3 - a ^ 2] : Plane) ∈ tangent b := by
    rw [← h, tangent_eq]
    simp
  rw [tangent_eq] at h₀ h₁
  simp at h₀ h₁
  linarith

/-- C₁ と C₂ の両方に接する直線は，R(a) = a⁴/((2a - 3)² + 1) = r² を満たす a における C₁ の接線。 -/
theorem setOf_isCommonTangent {r : ℝ} (hr : 0 < r) :
    {ℓ | IsCommonTangent r ℓ} = tangent '' {a | a ^ 4 / ((2 * a - 3) ^ 2 + 1) = r ^ 2} := by
  ext ℓ
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    exact ⟨t, (dist_eq_iff hr t).1 ((encard_tangent_inter_C₂_eq_one_iff hr t).1 h), rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, (encard_tangent_inter_C₂_eq_one_iff hr t).2 ((dist_eq_iff hr t).2 ht)⟩

/-- R(a) = a⁴/((2a - 3)² + 1) は連続。 -/
theorem continuous_R : Continuous fun a : ℝ ↦ a ^ 4 / ((2 * a - 3) ^ 2 + 1) :=
  Continuous.div (by fun_prop) (by fun_prop) fun a ↦ by positivity

/-- R'(a) = 4a³(2a - 5)(a - 2)/((2a - 3)² + 1)²。 -/
theorem hasDerivAt_R (a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 4 / ((2 * x - 3) ^ 2 + 1))
      (4 * a ^ 3 * (2 * a - 5) * (a - 2) / ((2 * a - 3) ^ 2 + 1) ^ 2) a := by
  have h₁ := hasDerivAt_pow 4 a
  have h₂ : HasDerivAt (fun x : ℝ ↦ (2 * x - 3) ^ 2 + 1) (2 * (2 * a - 3) * 2) a := by
    convert ((((hasDerivAt_id' a).const_mul 2).sub_const 3).pow 2).add_const 1 using 1
    norm_num
  convert h₁.div h₂ (by positivity) using 1
  congr 1
  norm_num
  ring

/-- a < 0 で R'(a) < 0 なので，R は a ≦ 0 で減少。 -/
theorem strictAntiOn_Iic :
    StrictAntiOn (fun a : ℝ ↦ a ^ 4 / ((2 * a - 3) ^ 2 + 1)) (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) continuous_R.continuousOn fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [(hasDerivAt_R x).deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h₁ : x ^ 3 < 0 := Odd.pow_neg (by decide) hx
  have h₂ : 0 < (2 * x - 5) * (x - 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  nlinarith

/-- 0 < a < 2 で R'(a) > 0 なので，R は 0 ≦ a ≦ 2 で増加。 -/
theorem strictMonoOn_Icc_zero_two :
    StrictMonoOn (fun a : ℝ ↦ a ^ 4 / ((2 * a - 3) ^ 2 + 1)) (Set.Icc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 2) continuous_R.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_R x).deriv]
  refine div_pos ?_ (by positivity)
  have h₁ : 0 < x ^ 3 := pow_pos hx.1 3
  have h₂ : 0 < (2 * x - 5) * (x - 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  nlinarith

/-- 2 < a < 5/2 で R'(a) < 0 なので，R は 2 ≦ a ≦ 5/2 で減少。 -/
theorem strictAntiOn_Icc_two :
    StrictAntiOn (fun a : ℝ ↦ a ^ 4 / ((2 * a - 3) ^ 2 + 1)) (Set.Icc 2 (5 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 2 (5 / 2)) continuous_R.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [(hasDerivAt_R x).deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h₁ : 0 < x ^ 3 := pow_pos (by linarith) 3
  have h₂ : (2 * x - 5) * (x - 2) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  nlinarith

/-- a > 5/2 で R'(a) > 0 なので，R は a ≧ 5/2 で増加。 -/
theorem strictMonoOn_Ici :
    StrictMonoOn (fun a : ℝ ↦ a ^ 4 / ((2 * a - 3) ^ 2 + 1)) (Set.Ici (5 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_R.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_R x).deriv]
  refine div_pos ?_ (by positivity)
  have h₁ : 0 < x ^ 3 := pow_pos (by linarith) 3
  have h₂ : 0 < (2 * x - 5) * (x - 2) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- R(0) = 0，R(2) = 8，R(5/2) = 125/16，および R(-10) > 8，R(4) > 8。 -/
theorem R_values :
    (0 : ℝ) ^ 4 / ((2 * 0 - 3) ^ 2 + 1) = 0 ∧ (2 : ℝ) ^ 4 / ((2 * 2 - 3) ^ 2 + 1) = 8 ∧
      (5 / 2 : ℝ) ^ 4 / ((2 * (5 / 2) - 3) ^ 2 + 1) = 125 / 16 ∧
      8 < (-10 : ℝ) ^ 4 / ((2 * (-10) - 3) ^ 2 + 1) ∧ 8 < (4 : ℝ) ^ 4 / ((2 * 4 - 3) ^ 2 + 1) := by
  norm_num

/-- R(a) = c を満たす実数 a がちょうど 4 つ存在する条件は 125/16 < c < 8。 -/
theorem encard_eq_four_iff (c : ℝ) :
    {a : ℝ | a ^ 4 / ((2 * a - 3) ^ 2 + 1) = c}.encard = 4 ↔ 125 / 16 < c ∧ c < 8 := by
  set R : ℝ → ℝ := fun a ↦ a ^ 4 / ((2 * a - 3) ^ 2 + 1)
  change {a | R a = c}.encard = 4 ↔ _
  obtain ⟨hR0, hR2, hR52, hRm10, hR4⟩ := R_values
  change R 0 = 0 at hR0
  change R 2 = 8 at hR2
  change R (5 / 2) = 125 / 16 at hR52
  change 8 < R (-10) at hRm10
  change 8 < R 4 at hR4
  have h₁ : StrictAntiOn R (Set.Iic 0) := strictAntiOn_Iic
  have h₂ : StrictMonoOn R (Set.Icc 0 2) := strictMonoOn_Icc_zero_two
  have h₃ : StrictAntiOn R (Set.Icc 2 (5 / 2)) := strictAntiOn_Icc_two
  have h₄ : StrictMonoOn R (Set.Ici (5 / 2)) := strictMonoOn_Ici
  have hcont : ContinuousOn R Set.univ := continuous_R.continuousOn
  constructor
  · -- c ≧ 8 または c ≦ 125/16 なら，解は高々 3 つ
    intro h4
    by_contra hcon
    have key : ∀ A B C : Set ℝ, {a | R a = c} ⊆ A ∪ B ∪ C → A.encard ≤ 1 → B.encard ≤ 1 →
        C.encard ≤ 1 → False := by
      intro A B C hsub hA hB hC
      have := (Set.encard_le_encard hsub).trans
        ((Set.encard_union_le _ _).trans (add_le_add_left (Set.encard_union_le _ _) _))
      rw [h4] at this
      have := this.trans (add_le_add (add_le_add hA hB) hC)
      norm_num at this
    rcases le_or_gt 8 c with hc8 | hc8
    · refine key ({a | R a = c} ∩ Set.Iic 0) {2} ({a | R a = c} ∩ Set.Ici (5 / 2)) ?_ ?_
        (by simp) ?_
      · intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        rcases le_or_gt x 0 with h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        rcases le_or_gt (5 / 2) x with h' | h'
        · exact Or.inr ⟨hx, h'⟩
        refine Or.inl (Or.inr ?_)
        rcases lt_trichotomy x 2 with h'' | h'' | h''
        · have := h₂ ⟨h.le, h''.le⟩ ⟨by norm_num, le_rfl⟩ h''
          linarith
        · exact h''
        · have := h₃ ⟨le_rfl, by norm_num⟩ ⟨h''.le, h'.le⟩ h''
          linarith
      · exact Set.encard_le_one_iff.2 fun x y hx hy ↦ h₁.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
      · exact Set.encard_le_one_iff.2 fun x y hx hy ↦ h₄.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
    · have hc5 : c ≤ 125 / 16 := by
        by_contra h
        exact hcon ⟨lt_of_not_ge h, hc8⟩
      refine key ({a | R a = c} ∩ Set.Iic 0) ({a | R a = c} ∩ Set.Icc 0 2) {5 / 2} ?_ ?_ ?_
        (by simp)
      · intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        rcases le_or_gt x 0 with h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        rcases le_or_gt x 2 with h' | h'
        · exact Or.inl (Or.inr ⟨hx, h.le, h'⟩)
        refine Or.inr ?_
        rcases lt_trichotomy x (5 / 2) with h'' | h'' | h''
        · have := h₃ ⟨h'.le, h''.le⟩ ⟨by norm_num, le_rfl⟩ h''
          linarith
        · exact h''
        · have := h₄ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h''.le) h''
          linarith
      · exact Set.encard_le_one_iff.2 fun x y hx hy ↦ h₁.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
      · exact Set.encard_le_one_iff.2 fun x y hx hy ↦ h₂.injOn hx.2 hy.2 (hx.1.trans hy.1.symm)
  · -- 125/16 < c < 8 なら，4 つの区間それぞれに解がちょうど 1 つ
    rintro ⟨hlo, hhi⟩
    obtain ⟨a₁, ⟨ha₁l, ha₁r⟩, ha₁⟩ :=
      intermediate_value_Ioo' (by norm_num : (-10 : ℝ) ≤ 0) (hcont.mono (Set.subset_univ _))
        (show c ∈ Set.Ioo (R 0) (R (-10)) from ⟨by linarith, by linarith⟩)
    obtain ⟨a₂, ⟨ha₂l, ha₂r⟩, ha₂⟩ :=
      intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2) (hcont.mono (Set.subset_univ _))
        (show c ∈ Set.Ioo (R 0) (R 2) from ⟨by linarith, by linarith⟩)
    obtain ⟨a₃, ⟨ha₃l, ha₃r⟩, ha₃⟩ :=
      intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 5 / 2) (hcont.mono (Set.subset_univ _))
        (show c ∈ Set.Ioo (R (5 / 2)) (R 2) from ⟨by linarith, by linarith⟩)
    obtain ⟨a₄, ⟨ha₄l, ha₄r⟩, ha₄⟩ :=
      intermediate_value_Ioo (by norm_num : (5 / 2 : ℝ) ≤ 4) (hcont.mono (Set.subset_univ _))
        (show c ∈ Set.Ioo (R (5 / 2)) (R 4) from ⟨by linarith, by linarith⟩)
    have hS : {a | R a = c} = {a₁, a₂, a₃, a₄} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases le_or_gt x 0 with h | h
        · exact Or.inl (h₁.injOn h (Set.mem_Iic.2 ha₁r.le) (hx.trans ha₁.symm))
        rcases le_or_gt x 2 with h' | h'
        · exact Or.inr (Or.inl
            (h₂.injOn ⟨h.le, h'⟩ ⟨ha₂l.le, ha₂r.le⟩ (hx.trans ha₂.symm)))
        rcases le_or_gt x (5 / 2) with h'' | h''
        · exact Or.inr (Or.inr (Or.inl
            (h₃.injOn ⟨h'.le, h''⟩ ⟨ha₃l.le, ha₃r.le⟩ (hx.trans ha₃.symm))))
        · exact Or.inr (Or.inr (Or.inr
            (h₄.injOn (Set.mem_Ici.2 h''.le) (Set.mem_Ici.2 ha₄l.le) (hx.trans ha₄.symm))))
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
    rw [hS, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_pair]
    · norm_num
    · linarith
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩

/-- (2) C₁ と C₂ の両方に接する直線が 4 本存在する r の値の範囲は 5√5/4 < r < 2√2。 -/
theorem part2 (r : ℝ) (hr : 0 < r) :
    {ℓ | IsCommonTangent r ℓ}.encard = 4 ↔ r ∈ Set.Ioo (5 * √5 / 4) (2 * √2) := by
  rw [setOf_isCommonTangent hr, tangent_injective.encard_image, encard_eq_four_iff]
  have h₅ : (5 * √5 / 4) ^ 2 = 125 / 16 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h₂ : (2 * √2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Set.mem_Ioo, ← h₅, ← h₂, pow_lt_pow_iff_left₀ (by positivity) hr.le two_ne_zero,
    pow_lt_pow_iff_left₀ hr.le (by positivity) two_ne_zero]

end NyushiMath.Hokkaido.Y2026.LateScience.Problem04
