module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IntermediateValue

/-!
# 日本医科大学 2025年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem03

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C: x² + 2y² = 2（x > 0，y < 0）。 -/
def C : Set Plane := {X | X 0 ^ 2 + 2 * X 1 ^ 2 = 2 ∧ 0 < X 0 ∧ X 1 < 0}

/-- 点 P の x 座標 √2 cos θ。 -/
noncomputable def xC (θ : ℝ) : ℝ := √2 * cos θ

/-- 点 P の y 座標 -sin θ。 -/
noncomputable def yC (θ : ℝ) : ℝ := -sin θ

/-- 点 P(√2 cos θ, -sin θ)（0 < θ < π/2 で考える）。 -/
noncomputable def P (θ : ℝ) : Plane := !₂[xC θ, yC θ]

/-- 点 P における曲線 C の法線 L_θ：P を通り，P における C の接線（方向ベクトル (x'(θ), y'(θ))）に
垂直な直線。すなわち，ベクトル X - P が (x'(θ), y'(θ)) と直交する点 X 全体。 -/
noncomputable def L (θ : ℝ) : Set Plane :=
  {X | ⟪X - P θ, !₂[deriv xC θ, deriv yC θ]⟫_ℝ = 0}

/-- 連立不等式 0 ≤ x ≤ 1/4，0 ≤ y によって定まる領域 R。 -/
def R : Set Plane := {X | (0 ≤ X 0 ∧ X 0 ≤ 1 / 4) ∧ 0 ≤ X 1}

/-- 点 P が曲線 C 上を動く（θ が 0 < θ < π/2 の範囲を動く）とき，法線 L_θ と R の共通部分が
通過する領域 D。 -/
noncomputable def D : Set Plane := ⋃ θ ∈ Ioo 0 (π / 2), L θ ∩ R

/-- D の面積 S。 -/
noncomputable def S : ℝ := (volume D).toReal

/-- 問2 の関数 f(θ) = -k tan θ + sin θ（0 < θ < π/2 で考える）。 -/
noncomputable def f (k θ : ℝ) : ℝ := -k * tan θ + sin θ

/-- α は θ の方程式 f'(θ) = 0（0 < θ < π/2）の解である。 -/
def IsAlpha (k α : ℝ) : Prop := α ∈ Ioo 0 (π / 2) ∧ deriv (f k) α = 0

/-- β は θ の方程式 f(θ) = 0（0 < θ < π/2）の解である。 -/
def IsBeta (k β : ℝ) : Prop := β ∈ Ioo 0 (π / 2) ∧ f k β = 0

/-- 0 < θ < π/2 で cos θ > 0。 -/
theorem cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩

/-- 0 < θ < π/2 で sin θ > 0。 -/
theorem sin_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : 0 < sin θ :=
  sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩

/-- 0 < θ < π/2 のとき点 P は C 上にあり，θ がこの範囲を動くと P は C 全体を動く。 -/
theorem image_P : P '' Ioo 0 (π / 2) = C := by
  ext X
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hs := sin_pos hθ
    have hc := cos_pos hθ
    refine ⟨?_, ?_, ?_⟩
    · change (√2 * cos θ) ^ 2 + 2 * (-sin θ) ^ 2 = 2
      rw [mul_pow, sq_sqrt zero_le_two]
      linear_combination 2 * sin_sq_add_cos_sq θ
    · change 0 < √2 * cos θ
      positivity
    · change -sin θ < 0
      linarith
  · rintro ⟨h, h₀, h₁⟩
    -- sin θ = -y となる θ をとると，cos θ = x/√2 になる。
    have hlt : -X 1 < 1 := by nlinarith [pow_pos h₀ 2]
    have hsin : sin (arcsin (-X 1)) = -X 1 := sin_arcsin (by linarith) hlt.le
    refine ⟨arcsin (-X 1), ⟨arcsin_pos.2 (by linarith), arcsin_lt_pi_div_two.2 hlt⟩, ?_⟩
    refine (NyushiMath.eq_vec_iff_fin_two.2 ⟨?_, ?_⟩).symm
    · have hc : 0 ≤ cos (arcsin (-X 1)) := cos_arcsin_nonneg _
      refine (pow_left_inj₀ h₀.le (mul_nonneg (sqrt_nonneg 2) hc) two_ne_zero).1 ?_
      have := sin_sq_add_cos_sq (arcsin (-X 1))
      rw [hsin] at this
      rw [mul_pow, sq_sqrt zero_le_two]
      linear_combination h - 2 * this
    · rw [yC, hsin, neg_neg]

/-- 0 < θ < π/2 で f は微分可能で，f'(θ) = -k/cos²θ + cos θ。 -/
theorem hasDerivAt_f (k : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    HasDerivAt (f k) (-k / cos θ ^ 2 + cos θ) θ := by
  have h := ((hasDerivAt_tan (cos_pos hθ).ne').const_mul (-k)).add (hasDerivAt_sin θ)
  exact h.congr_deriv (by ring)

/-- 0 < θ < π/2 で f'(θ) = (cos³θ - k)/cos²θ。 -/
theorem deriv_f (k : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    deriv (f k) θ = (cos θ ^ 3 - k) / cos θ ^ 2 := by
  have hc := (cos_pos hθ).ne'
  rw [(hasDerivAt_f k hθ).deriv]
  field_simp
  ring

/-- f'(θ) = 0 の解 α は cos³α = k で定まる。 -/
theorem isAlpha_iff {k α : ℝ} : IsAlpha k α ↔ α ∈ Ioo 0 (π / 2) ∧ cos α ^ 3 = k := by
  refine and_congr_right fun hα ↦ ?_
  rw [deriv_f k hα, div_eq_zero_iff, or_iff_left (pow_pos (cos_pos hα) 2).ne', sub_eq_zero]

/-- 0 < θ < π/2 で f(θ) = sin θ (cos θ - k)/cos θ。 -/
theorem f_eq (k : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    f k θ = sin θ * (cos θ - k) / cos θ := by
  have hc := (cos_pos hθ).ne'
  rw [f, tan_eq_sin_div_cos]
  field_simp
  ring

/-- f(θ) = 0 の解 β は cos β = k で定まる。 -/
theorem isBeta_iff {k β : ℝ} : IsBeta k β ↔ β ∈ Ioo 0 (π / 2) ∧ cos β = k := by
  refine and_congr_right fun hβ ↦ ?_
  rw [f_eq k hβ, div_eq_zero_iff, or_iff_left (cos_pos hβ).ne', mul_eq_zero,
    or_iff_right (sin_pos hβ).ne', sub_eq_zero]

/-- 0 < k < 1 のとき，方程式 f'(θ) = 0 の解 α がただ1つ存在する。 -/
theorem existsUnique_isAlpha {k : ℝ} (hk : k ∈ Ioo 0 1) : ∃! α, IsAlpha k α := by
  have hanti : StrictAntiOn (fun θ ↦ cos θ ^ 3) (Icc 0 (π / 2)) := fun x hx y hy hxy ↦
    pow_lt_pow_left₀ (strictAntiOn_cos ⟨hx.1, by linarith [hx.2, pi_pos]⟩
      ⟨hy.1, by linarith [hy.2, pi_pos]⟩ hxy) (cos_nonneg_of_mem_Icc
        ⟨by linarith [hy.1, pi_pos], hy.2⟩) three_ne_zero
  obtain ⟨α, hα⟩ := NyushiMath.existsUnique_eq_of_strictAntiOn (c := k)
    (by positivity) (by fun_prop) hanti (by simpa using hk.2.le) (by simpa using hk.1.le)
  obtain ⟨⟨h₀, h₁⟩, h⟩ := (hα α).2 rfl
  -- 0 < k < 1 だから，θ = 0，π/2 は解でない。
  have h₀' : α ≠ 0 := by
    rintro rfl
    exact hk.2.ne (by simpa using h.symm)
  have h₁' : α ≠ π / 2 := by
    rintro rfl
    exact hk.1.ne (by simpa using h)
  refine ⟨α, isAlpha_iff.2 ⟨⟨h₀.lt_of_ne' h₀', h₁.lt_of_ne h₁'⟩, h⟩, fun x hx ↦ ?_⟩
  obtain ⟨hx, hkx⟩ := isAlpha_iff.1 hx
  exact (hα x).1 ⟨Ioo_subset_Icc_self hx, hkx⟩

/-- 0 < k < 1 のとき，方程式 f(θ) = 0 の解 β がただ1つ存在する。 -/
theorem existsUnique_isBeta {k : ℝ} (hk : k ∈ Ioo 0 1) : ∃! β, IsBeta k β := by
  have hanti : StrictAntiOn cos (Icc 0 (π / 2)) :=
    strictAntiOn_cos.mono (Icc_subset_Icc_right (by linarith [pi_pos]))
  obtain ⟨β, hβ⟩ := NyushiMath.existsUnique_eq_of_strictAntiOn (c := k)
    (by positivity) (by fun_prop) hanti (by simpa using hk.2.le) (by simpa using hk.1.le)
  obtain ⟨⟨h₀, h₁⟩, h⟩ := (hβ β).2 rfl
  -- 0 < k < 1 だから，θ = 0，π/2 は解でない。
  have h₀' : β ≠ 0 := by
    rintro rfl
    exact hk.2.ne (by simpa using h.symm)
  have h₁' : β ≠ π / 2 := by
    rintro rfl
    exact hk.1.ne (by simpa using h)
  refine ⟨β, isBeta_iff.2 ⟨⟨h₀.lt_of_ne' h₀', h₁.lt_of_ne h₁'⟩, h⟩, fun x hx ↦ ?_⟩
  obtain ⟨hx, hkx⟩ := isBeta_iff.1 hx
  exact (hβ x).1 ⟨Ioo_subset_Icc_self hx, hkx⟩

/-- 問1 法線 L_θ の方程式は y = -√2 tan θ x + sin θ：(ア) -√2 tan θ，(イ) sin θ。 -/
theorem part1 {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    L θ = {X | X 1 = -√2 * tan θ * X 0 + sin θ} := by
  have hc := (cos_pos hθ).ne'
  have hx : deriv xC θ = -(√2 * sin θ) :=
    ((hasDerivAt_cos θ).const_mul √2).deriv.trans (by ring)
  have hy : deriv yC θ = -cos θ := (hasDerivAt_sin θ).fun_neg.deriv
  ext X
  simp only [L, Set.mem_ofPred_eq, NyushiMath.inner_eq_fin_two, hx, hy]
  change (X 0 - √2 * cos θ) * -(√2 * sin θ) + (X 1 - -sin θ) * -cos θ = 0 ↔ _
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  rw [tan_eq_sin_div_cos]
  constructor
  · intro h
    field_simp
    linear_combination sin θ * cos θ * h2 - h
  · intro h
    rw [h]
    field_simp
    linear_combination sin θ * cos θ * h2

/-- s ≧ 0 のとき (s²)^(3/2) = s³。 -/
theorem sq_rpow {s : ℝ} (hs : 0 ≤ s) : (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 := by
  rw [← rpow_natCast s 2, ← rpow_mul hs, ← rpow_natCast s 3]
  norm_num

/-- s ≧ 0 のとき (s³)^(2/3) = s²。 -/
theorem cube_rpow {s : ℝ} (hs : 0 ≤ s) : (s ^ 3) ^ (2 / 3 : ℝ) = s ^ 2 := by
  rw [← rpow_natCast s 3, ← rpow_mul hs, ← rpow_natCast s 2]
  norm_num

/-- cos³α = k より，f(α) = sin α (cos α - cos³α)/cos α = sin³α。 -/
theorem f_alpha_eq_sin_cube {k α : ℝ} (hα : IsAlpha k α) : f k α = sin α ^ 3 := by
  obtain ⟨h, rfl⟩ := isAlpha_iff.1 hα
  have hc := (cos_pos h).ne'
  rw [f_eq _ h, div_eq_iff hc]
  linear_combination (-sin α * cos α) * sin_sq_add_cos_sq α

/-- cos²α = k^(2/3) より，sin²α = 1 - k^(2/3)。 -/
theorem sin_alpha_sq {k α : ℝ} (hα : IsAlpha k α) : sin α ^ 2 = 1 - k ^ (2 / 3 : ℝ) := by
  obtain ⟨h, rfl⟩ := isAlpha_iff.1 hα
  rw [cube_rpow (cos_pos h).le, sin_sq]

/-- f(α) = (1 - k^(2/3))^(3/2)。 -/
theorem f_alpha {k α : ℝ} (hα : IsAlpha k α) :
    f k α = (1 - k ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  rw [f_alpha_eq_sin_cube hα, ← sin_alpha_sq hα, sq_rpow (sin_pos hα.1).le]

/-- f は 0 ≦ θ < π/2 で連続。 -/
theorem continuousOn_f (k : ℝ) : ContinuousOn (f k) (Ico 0 (π / 2)) := by
  intro θ hθ
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩).ne'
  exact (((continuousAt_tan.2 hc).const_mul (-k)).add
    continuous_sin.continuousAt).continuousWithinAt

/-- 0 < θ < α では cos³θ > k だから f'(θ) > 0 で，f は 0 ≦ θ ≦ α で増加する。 -/
theorem strictMonoOn_f {k α : ℝ} (hα : IsAlpha k α) : StrictMonoOn (f k) (Icc 0 α) := by
  obtain ⟨h, rfl⟩ := isAlpha_iff.1 hα
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 α)
    ((continuousOn_f _).mono fun θ hθ ↦ ⟨hθ.1, hθ.2.trans_lt h.2⟩) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hθ' : θ ∈ Ioo 0 (π / 2) := ⟨hθ.1, hθ.2.trans h.2⟩
  have hlt : cos α < cos θ := cos_lt_cos_of_nonneg_of_le_pi_div_two hθ.1.le h.2.le hθ.2
  rw [deriv_f _ hθ']
  exact div_pos (sub_pos.2 (pow_lt_pow_left₀ hlt (cos_pos h).le three_ne_zero))
    (pow_pos (cos_pos hθ') 2)

/-- α < θ < π/2 では cos³θ < k だから f'(θ) < 0 で，f は α ≦ θ < π/2 で減少する。 -/
theorem strictAntiOn_f {k α : ℝ} (hα : IsAlpha k α) :
    StrictAntiOn (f k) (Ico α (π / 2)) := by
  obtain ⟨h, rfl⟩ := isAlpha_iff.1 hα
  refine strictAntiOn_of_deriv_neg (convex_Ico α (π / 2))
    ((continuousOn_f _).mono (Ico_subset_Ico_left h.1.le)) fun θ hθ ↦ ?_
  rw [interior_Ico] at hθ
  have hθ' : θ ∈ Ioo 0 (π / 2) := ⟨h.1.trans hθ.1, hθ.2⟩
  have hlt : cos θ < cos α := cos_lt_cos_of_nonneg_of_le_pi_div_two h.1.le hθ.2.le hθ.1
  rw [deriv_f _ hθ']
  exact div_neg_of_neg_of_pos
    (sub_neg.2 (pow_lt_pow_left₀ hlt (cos_pos hθ').le three_ne_zero)) (pow_pos (cos_pos hθ') 2)

/-- cos β = k = cos³α < cos α より，α < β。 -/
theorem alpha_lt_beta {k α β : ℝ} (hα : IsAlpha k α) (hβ : IsBeta k β) :
    α < β := by
  obtain ⟨h, hkα⟩ := isAlpha_iff.1 hα
  obtain ⟨h', hkβ⟩ := isBeta_iff.1 hβ
  have hc := cos_pos h
  have hs := sin_pos h
  have hlt : cos β < cos α := by
    rw [hkβ, ← hkα]
    nlinarith [mul_pos hc (pow_pos hs 2), sin_sq_add_cos_sq α]
  exact (strictAntiOn_cos.lt_iff_gt ⟨h'.1.le, by linarith [h'.2, pi_pos]⟩
    ⟨h.1.le, by linarith [h.2, pi_pos]⟩).1 hlt

/-- θ → +0 のとき f(θ) → f(0) = 0。 -/
theorem tendsto_f_zero (k : ℝ) : Tendsto (f k) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (f k) 0 :=
    ((continuousAt_tan.2 (by simp)).const_mul (-k)).add continuous_sin.continuousAt
  have h0 : f k 0 = 0 := by simp [f]
  simpa [h0] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- θ → π/2 - 0 のとき tan θ → ∞ で sin θ ≦ 1 だから，f(θ) → -∞。 -/
theorem tendsto_f_pi_div_two {k : ℝ} (hk : 0 < k) :
    Tendsto (f k) (𝓝[<] (π / 2)) atBot :=
  tendsto_atBot_add_right_of_ge _ 1
    (tendsto_tan_pi_div_two.const_mul_atTop_of_neg (neg_neg_of_pos hk)) fun θ ↦ sin_le_one θ

/-- 問2 f(α) = (1 - k^(2/3))^(3/2)。y = f(θ) のグラフは，θ → +0 で 0 に近づき，0 < θ ≤ α で増加，
α ≤ θ < π/2 で減少し，α < β で，横軸との共有点は θ = β だけであり，θ → π/2 - 0 で -∞ に
発散する。 -/
theorem part2 {k α β : ℝ} (hk : k ∈ Ioo 0 1) (hα : IsAlpha k α) (hβ : IsBeta k β) :
    f k α = (1 - k ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ∧
      Tendsto (f k) (𝓝[>] 0) (𝓝 0) ∧
      StrictMonoOn (f k) (Ioc 0 α) ∧ StrictAntiOn (f k) (Ico α (π / 2)) ∧
      α < β ∧ {θ ∈ Ioo 0 (π / 2) | f k θ = 0} = {β} ∧
      Tendsto (f k) (𝓝[<] (π / 2)) atBot := by
  refine ⟨f_alpha hα, tendsto_f_zero k, (strictMonoOn_f hα).mono Ioc_subset_Icc_self,
    strictAntiOn_f hα, alpha_lt_beta hα hβ, ?_, tendsto_f_pi_div_two hk.1⟩
  ext θ
  exact ⟨fun h ↦ (existsUnique_isBeta hk).unique h hβ, fun h ↦ h ▸ hβ⟩

/-- s ≧ 0，y ≧ 0 のとき，y^(2/3) ≦ s² ⟺ y ≦ s³。 -/
theorem rpow_le_sq_iff {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    y ^ (2 / 3 : ℝ) ≤ s ^ 2 ↔ y ≤ s ^ 3 := by
  rw [← cube_rpow hs]
  exact rpow_le_rpow_iff hy (by positivity) (by norm_num)

/-- 0 ≦ y ≦ f(α) のとき，f(β) = 0 だから，中間値の定理より f(θ) = y となる θ がある。 -/
theorem exists_f_eq_of_le {k y α : ℝ} (hk : k ∈ Ioo 0 1) (hα : IsAlpha k α) (hy : 0 ≤ y)
    (hyα : y ≤ f k α) : ∃ θ ∈ Ioo 0 (π / 2), f k θ = y := by
  obtain ⟨β, hβ, -⟩ := existsUnique_isBeta hk
  obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc' (alpha_lt_beta hα hβ).le
    ((continuousOn_f k).mono fun θ hθ ↦ ⟨hα.1.1.le.trans hθ.1, hθ.2.trans_lt hβ.1.2⟩)
    ⟨hβ.2.trans_le hy, hyα⟩
  exact ⟨θ, ⟨hα.1.1.trans_le hθ.1, hθ.2.trans_lt hβ.1.2⟩, h⟩

/-- 問2 の増減より，f の最大値は f(α)。 -/
theorem f_le_f_alpha {k α θ : ℝ} (hα : IsAlpha k α) (hθ : θ ∈ Ioo 0 (π / 2)) :
    f k θ ≤ f k α := by
  rcases le_total θ α with h | h
  · exact (strictMonoOn_f hα).monotoneOn ⟨hθ.1.le, h⟩ ⟨hα.1.1.le, le_rfl⟩ h
  · exact (strictAntiOn_f hα).antitoneOn ⟨le_rfl, hα.1.2⟩ ⟨h, hθ.2⟩ h

/-- y ≧ 0 のとき，y ≦ f(α) ⟺ k^(2/3) + y^(2/3) ≦ 1。 -/
theorem le_f_alpha_iff {k y α : ℝ} (hα : IsAlpha k α) (hy : 0 ≤ y) :
    y ≤ f k α ↔ k ^ (2 / 3 : ℝ) + y ^ (2 / 3 : ℝ) ≤ 1 := by
  rw [f_alpha_eq_sin_cube hα, ← rpow_le_sq_iff (sin_pos hα.1).le hy, sin_alpha_sq hα,
    le_sub_iff_add_le']

/-- 0 < k < 1 のとき，θ が 0 < θ < π/2 を動くと，f(θ) の値のうち 0 以上のものの全体は
k^(2/3) + y^(2/3) ≦ 1，y ≧ 0 となる y の全体である。 -/
theorem exists_f_eq_iff {k y : ℝ} (hk : k ∈ Ioo 0 1) :
    ((∃ θ ∈ Ioo 0 (π / 2), f k θ = y) ∧ 0 ≤ y) ↔
      0 ≤ y ∧ k ^ (2 / 3 : ℝ) + y ^ (2 / 3 : ℝ) ≤ 1 := by
  obtain ⟨α, hα, -⟩ := existsUnique_isAlpha hk
  constructor
  · rintro ⟨⟨θ, hθ, rfl⟩, hy⟩
    exact ⟨hy, (le_f_alpha_iff hα hy).1 (f_le_f_alpha hα hθ)⟩
  · rintro ⟨hy, h⟩
    exact ⟨exists_f_eq_of_le hk hα hy ((le_f_alpha_iff hα hy).2 h), hy⟩

/-- L_θ 上の点の y 座標は，k = √2 x として f(θ) だから，点 (x, y) が D に入るのは，
0 ≦ x ≦ 1/4，y ≧ 0 で，f(θ) = y となる θ があるとき。 -/
theorem mem_D_iff {X : Plane} :
    X ∈ D ↔ (0 ≤ X 0 ∧ X 0 ≤ 1 / 4) ∧ (∃ θ ∈ Ioo 0 (π / 2), f (√2 * X 0) θ = X 1) ∧
      0 ≤ X 1 := by
  simp only [D, mem_iUnion₂, mem_inter_iff, R, Set.mem_ofPred_eq, exists_prop]
  have h {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) : X ∈ L θ ↔ f (√2 * X 0) θ = X 1 := by
    rw [part1 hθ, Set.mem_ofPred_eq, eq_comm, f]
    ring_nf
  constructor
  · rintro ⟨θ, hθ, hL, hx, hy⟩
    exact ⟨hx, ⟨θ, hθ, (h hθ).1 hL⟩, hy⟩
  · rintro ⟨hx, ⟨θ, hθ, hL⟩, hy⟩
    exact ⟨θ, hθ, (h hθ).2 hL, hx, hy⟩

/-- x = 0 のとき，y = sin θ（0 < θ < π/2）の動く範囲は 0 < y < 1。 -/
theorem exists_f_zero_eq_iff {y : ℝ} :
    ((∃ θ ∈ Ioo 0 (π / 2), f 0 θ = y) ∧ 0 ≤ y) ↔ 0 < y ∧ y < 1 := by
  have hf (θ : ℝ) : f 0 θ = sin θ := by simp [f]
  simp only [hf]
  constructor
  · rintro ⟨⟨θ, hθ, rfl⟩, -⟩
    refine ⟨sin_pos hθ, ?_⟩
    nlinarith [sin_sq_add_cos_sq θ, pow_pos (cos_pos hθ) 2, sin_pos hθ]
  · rintro ⟨h₀, h₁⟩
    exact ⟨⟨arcsin y, ⟨arcsin_pos.2 h₀, arcsin_lt_pi_div_two.2 h₁⟩,
      sin_arcsin (by linarith) h₁.le⟩, h₀.le⟩

/-- 0 < x ≦ 1/4 のとき，k = √2 x は 0 < k < 1 をみたす。 -/
theorem sqrt_two_mul_mem {x : ℝ} (h₀ : 0 < x) (h₁ : x ≤ 1 / 4) : √2 * x ∈ Ioo 0 1 := by
  refine ⟨by positivity, ?_⟩
  have : √2 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  nlinarith

/-- 0 < k < 1 での f(θ)（≧ 0）の動く範囲が k^(2/3) + y^(2/3) ≦ 1，y ≧ 0 であることから，D は
x = 0 では 0 < y < 1 の部分，0 < x ≦ 1/4 では (√2 x)^(2/3) + y^(2/3) ≦ 1，y ≧ 0 の部分になる。 -/
theorem D_eq (h : ∀ k y : ℝ, k ∈ Ioo 0 1 → (((∃ θ ∈ Ioo 0 (π / 2), f k θ = y) ∧ 0 ≤ y) ↔
      0 ≤ y ∧ k ^ (2 / 3 : ℝ) + y ^ (2 / 3 : ℝ) ≤ 1)) :
    D = {X | (X 0 = 0 ∧ 0 < X 1 ∧ X 1 < 1) ∨
      ((0 < X 0 ∧ X 0 ≤ 1 / 4) ∧ 0 ≤ X 1 ∧
        (√2 * X 0) ^ (2 / 3 : ℝ) + X 1 ^ (2 / 3 : ℝ) ≤ 1)} := by
  ext X
  rw [mem_D_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hy⟩
    rcases h₀.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hy
      exact .inl ⟨h0.symm, exists_f_zero_eq_iff.1 hy⟩
    · exact .inr ⟨⟨h0, h₁⟩, (h _ _ (sqrt_two_mul_mem h0 h₁)).1 hy⟩
  · rintro (⟨h0, hy⟩ | ⟨⟨h0, h₁⟩, hy⟩)
    · rw [h0, mul_zero]
      exact ⟨by norm_num, exists_f_zero_eq_iff.2 hy⟩
    · exact ⟨⟨h0.le, h₁⟩, (h _ _ (sqrt_two_mul_mem h0 h₁)).2 hy⟩

/-- (√2/2)² = 1/2，(√2/2)³ = √2/4。 -/
theorem sqrt_two_div_two_pow : (√2 / 2) ^ 2 = 1 / 2 ∧ (√2 / 2) ^ 3 = √2 / 4 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  exact ⟨by linear_combination h2 / 4, by linear_combination √2 * h2 / 8⟩

/-- 右端 x = 1/4 では，(√2/4)^(2/3) = 1/2 だから y^(2/3) ≦ 1/2，すなわち 0 ≦ y ≦ √2/4。 -/
theorem right_end :
    {t : ℝ | (!₂[1 / 4, t] : Plane) ∈ {X : Plane | (X 0 = 0 ∧ 0 < X 1 ∧ X 1 < 1) ∨
      ((0 < X 0 ∧ X 0 ≤ 1 / 4) ∧ 0 ≤ X 1 ∧
        (√2 * X 0) ^ (2 / 3 : ℝ) + X 1 ^ (2 / 3 : ℝ) ≤ 1)}} = Icc 0 (√2 / 4) := by
  obtain ⟨h2, h3⟩ := sqrt_two_div_two_pow
  have hk : (√2 * (1 / 4)) ^ (2 / 3 : ℝ) = 1 / 2 := by
    rw [mul_one_div, ← h3, cube_rpow (by positivity), h2]
  ext t
  have key (ht : 0 ≤ t) : 1 / 2 + t ^ (2 / 3 : ℝ) ≤ 1 ↔ t ≤ √2 / 4 := by
    rw [← h3, ← rpow_le_sq_iff (by positivity) ht, h2, ← le_sub_iff_add_le']
    norm_num
  change (1 / 4 = (0 : ℝ) ∧ 0 < t ∧ t < 1) ∨ (((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 4) ∧ 0 ≤ t ∧
    (√2 * (1 / 4)) ^ (2 / 3 : ℝ) + t ^ (2 / 3 : ℝ) ≤ 1) ↔ _
  rw [hk]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, ht, h⟩)
    · norm_num at h
    · exact ⟨ht, (key ht).1 h⟩
  · rintro ⟨ht, h⟩
    exact .inr ⟨by norm_num, ht, (key ht).2 h⟩

/-- 問3 D は，x = 0 では 0 < y < 1 の部分，0 < x ≤ 1/4 では直線 y = 0 から曲線
(√2 x)^(2/3) + y^(2/3) = 1 までの間（両端を含む）である。右端 x = 1/4 では 0 ≤ y ≤ √2/4 となる。 -/
theorem part3 :
    D = {X | (X 0 = 0 ∧ 0 < X 1 ∧ X 1 < 1) ∨
      ((0 < X 0 ∧ X 0 ≤ 1 / 4) ∧ 0 ≤ X 1 ∧
        (√2 * X 0) ^ (2 / 3 : ℝ) + X 1 ^ (2 / 3 : ℝ) ≤ 1)} ∧
      {t : ℝ | !₂[1 / 4, t] ∈ D} = Icc 0 (√2 / 4) := by
  refine ⟨D_eq fun k y hk ↦ exists_f_eq_iff hk, ?_⟩
  rw [D_eq fun k y hk ↦ exists_f_eq_iff hk]
  exact right_end

/-- 境界 (√2 x)^(2/3) + y^(2/3) = 1 は x = sin³t/√2，y = cos³t と表せて，0 ≦ x ≦ 1/4 には
0 ≦ t ≦ π/4 が対応する。x = 0 の部分の面積は 0 だから，D の面積は，この曲線と x 軸で挟まれた
図形の面積に等しい。 -/
theorem volume_D : volume D = volume {p : ℝ × ℝ | ∃ t ∈ Icc 0 (π / 4),
    p.1 = sin t ^ 3 / √2 ∧ 0 ≤ p.2 ∧ p.2 ≤ cos t ^ 3} := by
  rw [← NyushiMath.volume_preimage_toLp_fin_two, part3.1]
  have hline : volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
    simpa using NyushiMath.volume_line (a := 1) (b := 0) (.inl one_ne_zero) 0
  have h2 : √2 ≠ 0 := by positivity
  have hae : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [ae_iff]
    simpa using hline
  refine measure_congr ?_
  filter_upwards [hae] with p hp
  change (p.1 = 0 ∧ 0 < p.2 ∧ p.2 < 1) ∨ ((0 < p.1 ∧ p.1 ≤ 1 / 4) ∧ 0 ≤ p.2 ∧
    (√2 * p.1) ^ (2 / 3 : ℝ) + p.2 ^ (2 / 3 : ℝ) ≤ 1) ↔ ∃ t ∈ Icc 0 (π / 4),
      p.1 = sin t ^ 3 / √2 ∧ 0 ≤ p.2 ∧ p.2 ≤ cos t ^ 3
  rw [or_iff_right fun h ↦ hp h.1]
  have hx₁ : sin (π / 4) ^ 3 / √2 = 1 / 4 := by
    rw [sin_pi_div_four, sqrt_two_div_two_pow.2]
    field_simp
  -- t に対応する x では，(√2 x)^(2/3) = sin²t だから，y の範囲は 0 ≦ y ≦ cos³t。
  have key {t y : ℝ} (ht : t ∈ Icc 0 (π / 4)) (hy : 0 ≤ y) :
      (√2 * (sin t ^ 3 / √2)) ^ (2 / 3 : ℝ) + y ^ (2 / 3 : ℝ) ≤ 1 ↔ y ≤ cos t ^ 3 := by
    have hs : 0 ≤ sin t := sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, pi_pos]⟩
    have hc : 0 ≤ cos t :=
      cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩
    rw [mul_div_cancel₀ _ h2, cube_rpow hs, ← rpow_le_sq_iff hc hy, cos_sq', le_sub_iff_add_le']
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hy, h⟩
    obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc (f := fun t ↦ sin t ^ 3 / √2)
      (by positivity : 0 ≤ π / 4) (by fun_prop) (⟨by simpa using h₀.le, h₁.trans_eq hx₁.symm⟩ :
        p.1 ∈ Icc (sin 0 ^ 3 / √2) (sin (π / 4) ^ 3 / √2))
    refine ⟨t, ht, hxt.symm, hy, (key ht hy).1 ?_⟩
    rwa [show sin t ^ 3 / √2 = p.1 from hxt]
  · rintro ⟨t, ht, hxt, hy, h⟩
    have hs : 0 ≤ sin t := sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, pi_pos]⟩
    have hle : sin t ≤ sin (π / 4) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1, pi_pos]) (by linarith [pi_pos]) ht.2
    have h₀ : 0 ≤ p.1 := by
      rw [hxt]
      positivity
    refine ⟨⟨h₀.lt_of_ne' hp, ?_⟩, hy, ?_⟩
    · rw [hxt, ← hx₁]
      gcongr
    · rw [hxt]
      exact (key ht hy).2 h

/-- sin²t cos⁴t = (1 - cos 4t)/16 + (sin²2t cos 2t)/8 より，∫_0^{π/4} sin²t cos⁴t dt = π/64 + 1/48。 -/
theorem integral_sin_sq_mul_cos_four :
    ∫ t in 0..π / 4, sin t ^ 2 * cos t ^ 4 = π / 64 + 1 / 48 := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t / 16 - sin (4 * t) / 64 + sin (2 * t) ^ 3 / 48)
      (sin t ^ 2 * cos t ^ 4) t := by
    have h₄ := ((hasDerivAt_id' t).const_mul 4).sin
    have h₂ := (((hasDerivAt_id' t).const_mul 2).sin).fun_pow 3
    refine ((((hasDerivAt_id' t).div_const 16).fun_sub (h₄.div_const 64)).fun_add
      (h₂.div_const 48)).congr_deriv ?_
    have h4 : cos (4 * t) = 1 - 2 * sin (2 * t) ^ 2 := by
      rw [show 4 * t = 2 * (2 * t) by ring, cos_two_mul, cos_sq']
      ring
    rw [h4, sin_two_mul, cos_two_mul]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show 4 * (π / 4) = π by ring, show 2 * (π / 4) = π / 2 by ring]
  simp
  ring

/-- 問4 D の面積は S = (3√2/128)π + √2/32。 -/
theorem part4 : S = 3 * √2 / 128 * π + √2 / 32 := by
  rw [S, volume_D, NyushiMath.area_param (x := fun t ↦ sin t ^ 3 / √2)
    (x' := fun t ↦ 3 * sin t ^ 2 * cos t / √2) (y := fun t ↦ cos t ^ 3) (by positivity)
    (by fun_prop) (fun t _ ↦ ?_) (fun t ht ↦ ?_) (by fun_prop) fun t ht ↦ ?_]
  · have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    have h (t : ℝ) : cos t ^ 3 * (3 * sin t ^ 2 * cos t / √2) =
        3 * √2 / 2 * (sin t ^ 2 * cos t ^ 4) := by
      field_simp
      linear_combination (-(cos t ^ 4 * sin t ^ 2)) * h2
    simp only [h]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_mul_cos_four]
    ring
  · exact (((hasDerivAt_sin t).fun_pow 3).div_const √2).congr_deriv (by norm_num)
  · have ht' : t ∈ Ioo 0 (π / 2) := ⟨ht.1, by linarith [ht.2, pi_pos]⟩
    have hs := sin_pos ht'
    have hc := cos_pos ht'
    positivity
  · exact pow_nonneg (cos_nonneg_of_mem_Icc
      ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩) 3

namespace Alt.AmGm

/-- a ≧ 0，c > 0 のとき，相加平均・相乗平均の関係より a³/c + a³/c + c² ≧ 3a²。 -/
theorem three_mul_sq_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    3 * a ^ 2 ≤ 2 * (a ^ 3 / c) + c ^ 2 := by
  have h : 2 * (a ^ 3 / c) + c ^ 2 - 3 * a ^ 2 = (a - c) ^ 2 * (2 * a + c) / c := by
    field_simp
    ring
  have : 0 ≤ (a - c) ^ 2 * (2 * a + c) / c := by positivity
  linarith

/-- y = f(θ) は k/cos θ + y/sin θ = 1 と書ける（両軸の切片が cos θ，sin θ の直線）。 -/
theorem div_cos_add_div_sin (k : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    k / cos θ + f k θ / sin θ = 1 := by
  have hc := (cos_pos hθ).ne'
  have hs := (sin_pos hθ).ne'
  rw [f_eq k hθ]
  field_simp
  ring

/-- k ≧ 0，f(θ) ≧ 0 のとき k^(2/3) + f(θ)^(2/3) ≦ 1。k = a³，f(θ) = b³ とおくと
a³/cos θ + b³/sin θ = 1 だから，3(a² + b²) ≦ 2·1 + cos²θ + sin²θ = 3。 -/
theorem rpow_add_rpow_le_one {k θ : ℝ} (hk : 0 ≤ k) (hθ : θ ∈ Ioo 0 (π / 2))
    (hf : 0 ≤ f k θ) : k ^ (2 / 3 : ℝ) + f k θ ^ (2 / 3 : ℝ) ≤ 1 := by
  have hcube {x : ℝ} (hx : 0 ≤ x) : ∃ a : ℝ, 0 ≤ a ∧ a ^ 3 = x :=
    ⟨x ^ (1 / 3 : ℝ), by positivity, by
      rw [← rpow_natCast, ← rpow_mul hx]
      norm_num⟩
  have h := div_cos_add_div_sin k hθ
  obtain ⟨a, ha, hak⟩ := hcube hk
  obtain ⟨b, hb, hbf⟩ := hcube hf
  rw [← hbf] at h
  nth_rw 1 [← hak] at h
  rw [← hbf, ← hak, cube_rpow ha, cube_rpow hb]
  linarith [three_mul_sq_le ha (cos_pos hθ), three_mul_sq_le hb (sin_pos hθ),
    sin_sq_add_cos_sq θ]

/-- 0 < k < 1 のとき，f(θ) の値のうち 0 以上のものの全体は k^(2/3) + y^(2/3) ≦ 1，y ≧ 0 となる
y の全体である。この不等式は上で示した。逆に，これをみたす y に対しては，cos³α = k となる α で f(α) = sin³α ≧ y，
cos β = k となる β で f(β) = 0 だから，f(θ) = y となる θ がある。 -/
theorem exists_f_eq_iff {k y : ℝ} (hk : k ∈ Ioo 0 1) :
    ((∃ θ ∈ Ioo 0 (π / 2), f k θ = y) ∧ 0 ≤ y) ↔
      0 ≤ y ∧ k ^ (2 / 3 : ℝ) + y ^ (2 / 3 : ℝ) ≤ 1 := by
  constructor
  · rintro ⟨⟨θ, hθ, rfl⟩, hy⟩
    exact ⟨hy, rpow_add_rpow_le_one hk.1.le hθ hy⟩
  · rintro ⟨hy, h⟩
    obtain ⟨α, hα, -⟩ := existsUnique_isAlpha hk
    exact ⟨exists_f_eq_of_le hk hα hy ((le_f_alpha_iff hα hy).2 h), hy⟩

/-- 問3 別解（相加平均・相乗平均の関係）：D は，x = 0 では 0 < y < 1 の部分，0 < x ≤ 1/4 では
直線 y = 0 から曲線 (√2 x)^(2/3) + y^(2/3) = 1 までの間（両端を含む）である。右端 x = 1/4 では
0 ≤ y ≤ √2/4 となる。 -/
theorem part3 :
    D = {X | (X 0 = 0 ∧ 0 < X 1 ∧ X 1 < 1) ∨
      ((0 < X 0 ∧ X 0 ≤ 1 / 4) ∧ 0 ≤ X 1 ∧
        (√2 * X 0) ^ (2 / 3 : ℝ) + X 1 ^ (2 / 3 : ℝ) ≤ 1)} ∧
      {t : ℝ | !₂[1 / 4, t] ∈ D} = Icc 0 (√2 / 4) := by
  refine ⟨D_eq fun k y hk ↦ exists_f_eq_iff hk, ?_⟩
  rw [D_eq fun k y hk ↦ exists_f_eq_iff hk]
  exact right_end

end Alt.AmGm

end NyushiMath.NMS.Y2025.LateMedicine.Problem03
