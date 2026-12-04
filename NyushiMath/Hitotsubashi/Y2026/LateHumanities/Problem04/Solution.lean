module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem04

open MeasureTheory

/-- 点 (|t| + |t - 2|, t³ - 12t)。 -/
def P (t : ℝ) : ℝ × ℝ := (|t| + |t - 2|, t ^ 3 - 12 * t)

/-- t が実数全体を動くとき点 P が描く曲線 C。 -/
def curve : Set (ℝ × ℝ) := Set.range P

/-- 曲線 C の囲む部分：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）が
有界であるもの全体。 -/
def enclosed : Set (ℝ × ℝ) :=
  {p | p ∉ curve ∧ Bornology.IsBounded (connectedComponentIn curveᶜ p)}

/-- C 上の点 (x, y) は x ≥ 2 で，y = (1 - x/2)³ - 12(1 - x/2)（t ≤ 0 の部分，x = 2 - 2t），
y = (1 + x/2)³ - 12(1 + x/2)（t ≥ 2 の部分，x = 2t - 2），
または x = 2，-16 ≤ y ≤ 0（0 ≤ t ≤ 2 の部分）のいずれかを満たす。 -/
theorem mem_curve_cases {p : ℝ × ℝ} (hp : p ∈ curve) :
    2 ≤ p.1 ∧ (p.2 = (1 - p.1 / 2) ^ 3 - 12 * (1 - p.1 / 2) ∨
      p.2 = (1 + p.1 / 2) ^ 3 - 12 * (1 + p.1 / 2) ∨ (p.1 = 2 ∧ -16 ≤ p.2 ∧ p.2 ≤ 0)) := by
  obtain ⟨t, rfl⟩ := hp
  simp only [P]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht, abs_of_nonpos (by linarith)]
    refine ⟨by linarith, Or.inl ?_⟩
    ring
  · rcases le_total t 2 with ht2 | ht2
    · rw [abs_of_nonneg ht, abs_of_nonpos (by linarith)]
      refine ⟨by linarith, Or.inr (Or.inr ⟨by ring, ?_, ?_⟩)⟩
      · nlinarith [mul_nonneg (sq_nonneg (t - 2)) (by linarith : (0 : ℝ) ≤ t + 4)]
      · nlinarith [mul_nonneg ht (by nlinarith : (0 : ℝ) ≤ 12 - t ^ 2)]
    · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]
      refine ⟨by linarith, Or.inr (Or.inl ?_)⟩
      ring

/-- x ≥ 2 のとき，点 (x, (1 - x/2)³ - 12(1 - x/2)) は C 上にある（t = 1 - x/2）。 -/
theorem mem_curve_left {x : ℝ} (hx : 2 ≤ x) :
    (x, (1 - x / 2) ^ 3 - 12 * (1 - x / 2)) ∈ curve := by
  refine ⟨1 - x / 2, ?_⟩
  simp only [P, Prod.mk.injEq, and_true]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

/-- x ≥ 2 のとき，点 (x, (1 + x/2)³ - 12(1 + x/2)) は C 上にある（t = 1 + x/2）。 -/
theorem mem_curve_right {x : ℝ} (hx : 2 ≤ x) :
    (x, (1 + x / 2) ^ 3 - 12 * (1 + x / 2)) ∈ curve := by
  refine ⟨1 + x / 2, ?_⟩
  simp only [P, Prod.mk.injEq, and_true]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

/-- -16 ≤ y ≤ 0 のとき，点 (2, y) は C 上にある（0 ≤ t ≤ 2 で t³ - 12t は 0 から -16 まで動く）。 -/
theorem mem_curve_segment {y : ℝ} (h₁ : -16 ≤ y) (h₂ : y ≤ 0) : ((2 : ℝ), y) ∈ curve := by
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2)
    (f := fun t : ℝ ↦ t ^ 3 - 12 * t) (by fun_prop)
    ⟨by norm_num; linarith, by norm_num; linarith⟩
  refine ⟨t, ?_⟩
  simp only [P, Prod.mk.injEq]
  refine ⟨?_, hty⟩
  rw [abs_of_nonneg ht.1, abs_of_nonpos (by linarith [ht.2])]
  ring

/-- 2曲線の差：(1 - x/2)³ - 12(1 - x/2) - {(1 + x/2)³ - 12(1 + x/2)} = x(6 - x)(6 + x)/4。
よって 2 < x < 6 では t ≤ 0 の部分が上，x > 6 では t ≥ 2 の部分が上にあり，x = 6 で交わる。 -/
theorem left_sub_right_eq (x : ℝ) :
    (1 - x / 2) ^ 3 - 12 * (1 - x / 2) - ((1 + x / 2) ^ 3 - 12 * (1 + x / 2)) =
      x * (6 - x) * (6 + x) / 4 := by
  ring

/-- x ≥ 6 では (1 - x/2)³ - 12(1 - x/2) は x について減少する（t ≤ -2 で t³ - 12t は増加）。 -/
theorem left_anti {x x' : ℝ} (hx : 6 ≤ x) (hxx : x ≤ x') :
    (1 - x' / 2) ^ 3 - 12 * (1 - x' / 2) ≤ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) := by
  have hu : 1 - x / 2 ≤ -2 := by linarith
  have hu' : 1 - x' / 2 ≤ 1 - x / 2 := by linarith
  have h12 : 0 ≤ (1 - x / 2) ^ 2 + (1 - x / 2) * (1 - x' / 2) + (1 - x' / 2) ^ 2 - 12 := by
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hu') h12]

/-- x ≥ 6 では (1 + x/2)³ - 12(1 + x/2) は x について増加する（t ≥ 4 で t³ - 12t は増加）。 -/
theorem right_mono {x x' : ℝ} (hx : 6 ≤ x) (hxx : x ≤ x') :
    (1 + x / 2) ^ 3 - 12 * (1 + x / 2) ≤ (1 + x' / 2) ^ 3 - 12 * (1 + x' / 2) := by
  have hu : 4 ≤ 1 + x / 2 := by linarith
  have hu' : 1 + x / 2 ≤ 1 + x' / 2 := by linarith
  have h12 : 0 ≤ (1 + x / 2) ^ 2 + (1 + x / 2) * (1 + x' / 2) + (1 + x' / 2) ^ 2 - 12 := by
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hu') h12]

/-- C 上にない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が C と交わらなければ，
p を含む連結成分は有界でない。 -/
theorem not_isBounded_of_ray {p v : ℝ × ℝ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → (p.1 + t * v.1, p.2 + t * v.2) ∉ curve) :
    ¬ Bornology.IsBounded (connectedComponentIn curveᶜ p) := by
  intro hb
  have hray (t : ℝ) : p + t • v = (p.1 + t * v.1, p.2 + t * v.2) := by ext <;> simp
  have hsub : (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 ⊆ connectedComponentIn curveᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ (by fun_prop)
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      change p + t • v ∉ curve
      rw [hray]
      exact h t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hp : ‖p‖ ≤ C := by simpa using hC _ ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩
  have ht : 0 ≤ (C + ‖p‖ + 1) / ‖v‖ := div_nonneg (by linarith [norm_nonneg p]) hv'.le
  have h₁ := hC _ ⟨_, ht, rfl⟩
  have h₂ := norm_sub_le (p + ((C + ‖p‖ + 1) / ‖v‖) • v) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hv'.ne'] at h₂
  linarith

/-- C の囲む部分は 2 < x < 6，(1 + x/2)³ - 12(1 + x/2) < y < (1 - x/2)³ - 12(1 - x/2) の部分。 -/
theorem enclosed_eq : enclosed = regionBetween (fun x ↦ (1 + x / 2) ^ 3 - 12 * (1 + x / 2))
    (fun x ↦ (1 - x / 2) ^ 3 - 12 * (1 - x / 2)) (Set.Ioo 2 6) := by
  ext ⟨x, y⟩
  simp only [enclosed, regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hpc, hb⟩
    by_contra hR
    rcases lt_or_ge x 2 with hx | hx
    · -- x < 2：左向きの半直線
      refine not_isBounded_of_ray (v := (-1, 0)) (by simp) (fun t ht hc ↦ ?_) hb
      have := (mem_curve_cases hc).1
      simp only at this
      linarith
    have hL : y ≠ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) := by
      rintro rfl
      exact hpc (mem_curve_left hx)
    have hR' : y ≠ (1 + x / 2) ^ 3 - 12 * (1 + x / 2) := by
      rintro rfl
      exact hpc (mem_curve_right hx)
    have hd := left_sub_right_eq x
    rcases lt_or_gt_of_ne hL with hL | hL <;> rcases lt_or_gt_of_ne hR' with hR' | hR'
    · -- 2曲線より下：下向きの半直線
      refine not_isBounded_of_ray (v := (0, -1)) (by simp) (fun t ht hc ↦ ?_) hb
      obtain ⟨-, h | h | ⟨h₂, h₀, -⟩⟩ := mem_curve_cases hc
      · simp only [mul_zero, add_zero, mul_neg, mul_one] at h
        linarith
      · simp only [mul_zero, add_zero, mul_neg, mul_one] at h
        linarith
      · simp only [mul_zero, add_zero, mul_neg, mul_one] at h₂ h₀
        rw [h₂] at hR'
        norm_num at hR'
        linarith
    · -- 2曲線の間で x ≤ 6
      rcases eq_or_lt_of_le hx with hx2 | hx2
      · subst hx2
        norm_num at hL hR'
        exact hpc (mem_curve_segment hR'.le hL.le)
      rcases lt_or_ge x 6 with hx6 | hx6
      · exact hR ⟨⟨hx2, hx6⟩, hR', hL⟩
      · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x) (sub_nonneg.2 hx6))
          (by linarith : (0 : ℝ) ≤ 6 + x)]
    · -- 2曲線の間で x > 6：右向きの半直線
      have hx6 : 6 < x := by
        by_contra hx6
        push Not at hx6
        nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x) (sub_nonneg.2 hx6))
          (by linarith : (0 : ℝ) ≤ 6 + x)]
      refine not_isBounded_of_ray (v := (1, 0)) (by simp) (fun t ht hc ↦ ?_) hb
      obtain ⟨-, h | h | ⟨h₂, -, -⟩⟩ := mem_curve_cases hc
      · simp only [mul_zero, add_zero, mul_one] at h
        linarith [left_anti hx6.le (by linarith : x ≤ x + t)]
      · simp only [mul_zero, add_zero, mul_one] at h
        linarith [right_mono hx6.le (by linarith : x ≤ x + t)]
      · simp only [mul_one] at h₂
        linarith
    · -- 2曲線より上：上向きの半直線
      refine not_isBounded_of_ray (v := (0, 1)) (by simp) (fun t ht hc ↦ ?_) hb
      obtain ⟨-, h | h | ⟨h₂, -, h₀⟩⟩ := mem_curve_cases hc
      · simp only [mul_zero, add_zero, mul_one] at h
        linarith
      · simp only [mul_zero, add_zero, mul_one] at h
        linarith
      · simp only [mul_zero, add_zero, mul_one] at h₂ h₀
        rw [h₂] at hL
        norm_num at hL
        linarith
  · rintro ⟨⟨hx2, hx6⟩, hyR, hyL⟩
    have hpc : (x, y) ∉ curve := by
      intro hc
      obtain ⟨-, h | h | ⟨h₂, -, -⟩⟩ := mem_curve_cases hc
      · simp only at h
        linarith
      · simp only at h
        linarith
      · simp only at h₂
        linarith
    let R : Set (ℝ × ℝ) := {q | (2 < q.1 ∧ q.1 < 6) ∧
      (1 + q.1 / 2) ^ 3 - 12 * (1 + q.1 / 2) < q.2 ∧ q.2 < (1 - q.1 / 2) ^ 3 - 12 * (1 - q.1 / 2)}
    let K : Set (ℝ × ℝ) := {q | (2 ≤ q.1 ∧ q.1 ≤ 6) ∧
      (1 + q.1 / 2) ^ 3 - 12 * (1 + q.1 / 2) ≤ q.2 ∧ q.2 ≤ (1 - q.1 / 2) ^ 3 - 12 * (1 - q.1 / 2)}
    have hRo : IsOpen R :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))
    have hKc : IsClosed K :=
      ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le (by fun_prop) continuous_snd).inter (isClosed_le continuous_snd (by fun_prop)))
    -- K のうち R に入らない点（境界）は C 上にある
    have hKR : ∀ q ∈ K, q ∉ curve → q ∈ R := by
      rintro ⟨a, b⟩ ⟨⟨ha2, ha6⟩, hbR, hbL⟩ hq
      simp only at ha2 ha6 hbR hbL
      rcases eq_or_lt_of_le ha2 with rfl | ha2
      · norm_num at hbR hbL
        exact absurd (mem_curve_segment hbR hbL) hq
      rcases eq_or_lt_of_le ha6 with rfl | ha6
      · norm_num at hbR hbL
        have hb : b = (1 - 6 / 2) ^ 3 - 12 * (1 - 6 / 2) := by norm_num; linarith
        exact absurd (hb ▸ mem_curve_left (by norm_num)) hq
      rcases eq_or_lt_of_le hbR with hb | hbR
      · exact absurd (hb ▸ mem_curve_right ha2.le) hq
      rcases eq_or_lt_of_le hbL with hb | hbL
      · exact absurd (hb.symm ▸ mem_curve_left ha2.le) hq
      exact ⟨⟨ha2, ha6⟩, hbR, hbL⟩
    have hsub : connectedComponentIn curveᶜ (x, y) ⊆ R :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hRo hKc.isOpen_compl
        (Set.disjoint_compl_right_iff_subset.2 fun q hq ↦
          ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2.1.le, hq.2.2.le⟩)
        (fun q hq ↦ by
          by_cases hqK : q ∈ K
          · exact Or.inl (hKR q hqK (connectedComponentIn_subset _ _ hq))
          · exact Or.inr hqK)
        ⟨(x, y), mem_connectedComponentIn hpc, ⟨hx2, hx6⟩, hyR, hyL⟩
    refine ⟨hpc, ((Metric.isBounded_Icc (2 : ℝ) 6).prod
      (Metric.isBounded_Icc (-16 : ℝ) 16)).subset (hsub.trans ?_)⟩
    rintro ⟨a, b⟩ ⟨⟨ha2, ha6⟩, hbR, hbL⟩
    simp only at ha2 ha6 hbR hbL
    refine ⟨⟨ha2.le, ha6.le⟩, ?_, ?_⟩
    · nlinarith [mul_nonneg (sq_nonneg (1 + a / 2 - 2)) (by linarith : (0 : ℝ) ≤ 1 + a / 2 + 4)]
    · nlinarith [mul_nonneg (sq_nonneg (1 - a / 2 + 2)) (by linarith : (0 : ℝ) ≤ 4 - (1 - a / 2))]

/-- ∫_2^6 [(1 - x/2)³ - 12(1 - x/2) - {(1 + x/2)³ - 12(1 + x/2)}] dx = 64。 -/
theorem integral_eq :
    ∫ x in (2 : ℝ)..6, ((1 - x / 2) ^ 3 - 12 * (1 - x / 2) - ((1 + x / 2) ^ 3 - 12 * (1 + x / 2))) =
      64 := by
  have : (fun x : ℝ ↦ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) - ((1 + x / 2) ^ 3 - 12 * (1 + x / 2))) =
      fun x ↦ 9 * x - x ^ 3 / 4 := by
    funext x
    ring
  rw [this, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_id, integral_pow]
  norm_num

/-- 曲線の囲む部分の面積は 64。 -/
theorem main : (volume enclosed).toReal = 64 := by
  have hc₁ : Continuous fun x : ℝ ↦ (1 + x / 2) ^ 3 - 12 * (1 + x / 2) := by fun_prop
  have hc₂ : Continuous fun x : ℝ ↦ (1 - x / 2) ^ 3 - 12 * (1 - x / 2) := by fun_prop
  rw [enclosed_eq, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (hc₁.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    (hc₂.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo
    (fun x hx ↦ by
      have := left_sub_right_eq x
      nlinarith [mul_pos (mul_pos (by linarith [hx.1] : (0 : ℝ) < x) (sub_pos.2 hx.2))
        (by linarith [hx.1] : (0 : ℝ) < 6 + x)]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  simp only [Pi.sub_apply]
  rw [integral_eq]
  norm_num

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem04
