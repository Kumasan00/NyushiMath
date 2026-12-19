module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem04

open Complex Real

/-- f の条件：0 でない z を極形式 z = r(cos θ + i sin θ)（r > 0，0 ≤ θ < 2π）で表すとき，
f(z) = √r (cos(θ/2) + i sin(θ/2))。 -/
def IsF (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ r θ : ℝ, 0 < r → 0 ≤ θ → θ < 2 * π →
    z = r * (Real.cos θ + Real.sin θ * I) →
      f z = √r * (Real.cos (θ / 2) + Real.sin (θ / 2) * I)

/-- 条件 (a) かつ (b) をみたす w 全体：0 < |w| ≤ 1 で，w の偏角 α が 3π/4 ≤ α ≤ 5π/4 の範囲にある
（w = |w|(cos α + i sin α) をみたす α で 3π/4 ≤ α ≤ 5π/4 のものがある）。 -/
def W : Set ℂ :=
  {w | (0 < ‖w‖ ∧ ‖w‖ ≤ 1) ∧
    ∃ α ∈ Set.Icc (3 * π / 4) (5 * π / 4), w = ‖w‖ * (Real.cos α + Real.sin α * I)}

/-- 極形式の絶対値：r ≥ 0 のとき |r(cos θ + i sin θ)| = r。 -/
theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * (Real.cos θ + Real.sin θ * I)‖ = r := by
  rw [norm_mul, ofReal_cos, ofReal_sin, ← exp_mul_I, norm_exp_ofReal_mul_I, norm_real,
    Real.norm_of_nonneg hr, mul_one]

/-- r > 0 のとき r(cos θ + i sin θ) ≠ 0。 -/
theorem polar_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * I) ≠ 0 := by
  rw [← norm_pos_iff, norm_polar hr.le]
  exact hr

/-- 極形式の一意性：r, r' > 0，0 ≤ θ, θ' < 2π で r(cos θ + i sin θ) = r'(cos θ' + i sin θ') なら
r = r'，θ = θ'。 -/
theorem polar_unique {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hθ₀ : 0 ≤ θ) (hθ : θ < 2 * π)
    (hθ₀' : 0 ≤ θ') (hθ' : θ' < 2 * π)
    (h : (r : ℂ) * (Real.cos θ + Real.sin θ * I) = r' * (Real.cos θ' + Real.sin θ' * I)) :
    r = r' ∧ θ = θ' := by
  have hrr : r = r' := by
    have := congrArg norm h
    rwa [norm_polar hr.le, norm_polar hr'.le] at this
  subst hrr
  refine ⟨rfl, ?_⟩
  have h' := mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h
  rw [ofReal_cos, ofReal_sin, ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_mul_I,
    exp_eq_exp_iff_exists_int] at h'
  obtain ⟨n, hn⟩ := h'
  have hn' : θ = θ' + n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have h1 : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [Real.pi_pos]
  have h2 : (-1 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith [Real.pi_pos]
  have : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  simpa [this] using hn'

/-- 複素数 z は z = |z|(cos θ + i sin θ)（0 ≤ θ < 2π）と表せる（θ は偏角 arg z を
0 ≤ θ < 2π の範囲にとり直したもの）。 -/
theorem exists_polar (z : ℂ) :
    ∃ θ, 0 ≤ θ ∧ θ < 2 * π ∧ z = (‖z‖ : ℂ) * (Real.cos θ + Real.sin θ * I) := by
  have hz' : (‖z‖ : ℂ) * (Real.cos (arg z) + Real.sin (arg z) * I) = z := by
    rw [ofReal_cos, ofReal_sin]
    exact norm_mul_cos_add_sin_mul_I z
  rcases le_or_gt 0 (arg z) with h | h
  · exact ⟨arg z, h, (arg_le_pi z).trans_lt (by linarith [Real.pi_pos]), hz'.symm⟩
  · refine ⟨arg z + 2 * π, by linarith [neg_pi_lt_arg z], by linarith, ?_⟩
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hz']

/-- 条件をみたす f が存在する（0 でない複素数の極形式 (*) がただ1通りに定まる）。 -/
theorem exists_isF : ∃ f, IsF f := by
  classical
  -- 0 ≤ θ < 2π にとった偏角 θ で f(z) = √|z| (cos(θ/2) + i sin(θ/2)) と定める
  refine ⟨fun z ↦ √‖z‖ * (Real.cos (Classical.choose (exists_polar z) / 2) +
      Real.sin (Classical.choose (exists_polar z) / 2) * I), ?_⟩
  intro z hz r θ hr hθ₀ hθ hrθ
  obtain ⟨hφ₀, hφ, hzφ⟩ := Classical.choose_spec (exists_polar z)
  -- 極形式の一意性から r = |z|，θ は選んだ偏角に等しい
  obtain ⟨rfl, rfl⟩ := polar_unique hr (norm_pos_iff.2 hz) hθ₀ hθ hφ₀ hφ (hrθ.symm.trans hzφ)
  rfl

/-- (*) で表される z について f(z)/z = (1/√r)(cos(θ/2) - i sin(θ/2))。 -/
theorem f_div {f : ℂ → ℂ} (hf : IsF f) {z : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 ≤ θ)
    (hθ : θ < 2 * π) (hz : z = r * (Real.cos θ + Real.sin θ * I)) :
    f z / z = (1 / √r : ℝ) * (Real.cos (θ / 2) - Real.sin (θ / 2) * I) := by
  have hz0 : z ≠ 0 := hz ▸ polar_ne_zero hr θ
  have hs : (√r : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hr' : (r : ℂ) = (√r : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt hr.le).symm
  have hθ2 : θ = 2 * (θ / 2) := by ring
  rw [div_eq_iff hz0, hf z hz0 r θ hr hθ₀ hθ hz, hz, hr', hθ2, Real.cos_two_mul',
    Real.sin_two_mul]
  simp only [mul_div_cancel_left₀ (θ / 2) (two_ne_zero' ℝ)]
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  generalize Real.cos (θ / 2) = c at hcs ⊢
  generalize Real.sin (θ / 2) = s at hcs ⊢
  generalize √r = t at hs ⊢
  replace hcs : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  push_cast
  field_simp
  linear_combination (-(c + s * I)) * hcs + (2 * s ^ 2 * c) * I_sq

/-- (1) (*) で表される z について，f(z)/z の虚部は -(1/√r) sin(θ/2)。 -/
theorem part1 {f : ℂ → ℂ} (hf : IsF f) (z : ℂ) (r θ : ℝ) (hr : 0 < r) (hθ₀ : 0 ≤ θ)
    (hθ : θ < 2 * π) (hz : z = r * (Real.cos θ + Real.sin θ * I)) :
    (f z / z).im = -(1 / √r) * Real.sin (θ / 2) := by
  rw [f_div hf hr hθ₀ hθ hz]
  simp [-ofReal_cos, -ofReal_sin]

/-- 7 + 6√2 i の偏角 θ₁ = arccos(7/11) について，0 < θ₁ ≤ π/2，cos θ₁ = 7/11，sin θ₁ = 6√2/11。 -/
theorem arccos_seven :
    0 < Real.arccos (7 / 11) ∧ Real.arccos (7 / 11) ≤ π / 2 ∧
      Real.cos (Real.arccos (7 / 11)) = 7 / 11 ∧
      Real.sin (Real.arccos (7 / 11)) = 6 * √2 / 11 := by
  refine ⟨Real.arccos_pos.2 (by norm_num), Real.arccos_le_pi_div_two.2 (by norm_num),
    Real.cos_arccos (by norm_num) (by norm_num), ?_⟩
  rw [Real.sin_arccos, show (1 : ℝ) - (7 / 11) ^ 2 = (6 * √2 / 11) ^ 2 by
    rw [show (6 * √2 / 11) ^ 2 = 36 * √2 ^ 2 / 121 by ring, Real.sq_sqrt (by norm_num)]
    norm_num]
  exact Real.sqrt_sq (by positivity)

/-- |7 ± 6√2 i| = 11 で，7 + 6√2 i = 11(cos θ₁ + i sin θ₁)，7 - 6√2 i = 11(cos θ₂ + i sin θ₂)
（θ₁ = arccos(7/11)，θ₂ = 2π - θ₁）。 -/
theorem polar_seven :
    (7 + 6 * √2 * I : ℂ) =
        (11 : ℝ) * (Real.cos (Real.arccos (7 / 11)) + Real.sin (Real.arccos (7 / 11)) * I) ∧
      (7 - 6 * √2 * I : ℂ) =
        (11 : ℝ) * (Real.cos (2 * π - Real.arccos (7 / 11)) +
          Real.sin (2 * π - Real.arccos (7 / 11)) * I) := by
  obtain ⟨-, -, hc, hs⟩ := arccos_seven
  rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, hc, hs]
  constructor <;> push_cast <;> ring

/-- 半角の公式：θ₁ = arccos(7/11) について cos(θ₁/2) = 3/√11，sin(θ₁/2) = √2/√11。 -/
theorem half_arccos_seven :
    Real.cos (Real.arccos (7 / 11) / 2) = 3 / √11 ∧
      Real.sin (Real.arccos (7 / 11) / 2) = √2 / √11 := by
  obtain ⟨h0, h1, hc, -⟩ := arccos_seven
  have hπ := Real.pi_pos
  rw [Real.cos_half (by linarith) (by linarith), Real.sin_half_eq_sqrt h0.le (by linarith), hc,
    show (1 + 7 / 11) / 2 = (9 : ℝ) / 11 by norm_num,
    show (1 - 7 / 11) / 2 = (2 : ℝ) / 11 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- (2) f(7 + 6√2 i) = 3 + √2 i，f(7 - 6√2 i) = -3 + √2 i。 -/
theorem part2 {f : ℂ → ℂ} (hf : IsF f) :
    f (7 + 6 * √2 * I) = 3 + √2 * I ∧ f (7 - 6 * √2 * I) = -3 + √2 * I := by
  obtain ⟨h0, h1, -, -⟩ := arccos_seven
  obtain ⟨hp, hm⟩ := polar_seven
  obtain ⟨hc, hs⟩ := half_arccos_seven
  have hπ := Real.pi_pos
  have h11 : (0 : ℝ) < 11 := by norm_num
  constructor
  · rw [hf _ (hp ▸ polar_ne_zero h11 _) 11 _ h11 h0.le (by linarith) hp, hc, hs]
    push_cast
    field_simp
  · -- θ₂/2 = π - θ₁/2
    rw [hf _ (hm ▸ polar_ne_zero h11 _) 11 _ h11 (by linarith) (by linarith) hm,
      show (2 * π - Real.arccos (7 / 11)) / 2 = π - Real.arccos (7 / 11) / 2 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, hc, hs]
    push_cast
    field_simp

/-- 極形式の実部・虚部：r(cos θ + i sin θ) の実部は r cos θ，虚部は r sin θ。 -/
theorem polar_re_im (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * I)).re = r * Real.cos θ ∧
      ((r : ℂ) * (Real.cos θ + Real.sin θ * I)).im = r * Real.sin θ := by
  rw [re_ofReal_mul, im_ofReal_mul]
  simp [-ofReal_cos, -ofReal_sin]

/-- ド・モアブルの定理（2乗）：(R(cos α + i sin α))² = R²(cos 2α + i sin 2α)。 -/
theorem sq_polar (R α : ℝ) :
    ((R : ℂ) * (Real.cos α + Real.sin α * I)) ^ 2 =
      ((R ^ 2 : ℝ) : ℂ) * (Real.cos (2 * α) + Real.sin (2 * α) * I) := by
  rw [Real.cos_two_mul', Real.sin_two_mul]
  push_cast
  linear_combination ((R : ℂ) ^ 2 * Complex.sin α ^ 2) * I_sq

/-- 偏角による極形式：z = |z|(cos(arg z) + i sin(arg z))。 -/
theorem polar_arg (z : ℂ) : z = (‖z‖ : ℂ) * (Real.cos (arg z) + Real.sin (arg z) * I) := by
  rw [ofReal_cos, ofReal_sin]
  exact (norm_mul_cos_add_sin_mul_I z).symm

/-- 0 < R ≤ 1，3π/4 ≤ α ≤ 5π/4 なら R(cos α + i sin α) は条件 (a)(b) をみたす。 -/
theorem mem_W_of_polar {R α : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hα : α ∈ Set.Icc (3 * π / 4) (5 * π / 4)) :
    (R : ℂ) * (Real.cos α + Real.sin α * I) ∈ W := by
  refine ⟨by rw [norm_polar hR.le]; exact ⟨hR, hR1⟩, α, hα, by rw [norm_polar hR.le]⟩

/-- (3) w² の動く範囲は，単位円の周と内部のうち実部が 0 以上の部分から原点を除いたもの。 -/
theorem part3 : (fun w ↦ w ^ 2) '' W = {z | z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ 0 ≤ z.re} := by
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · -- w = R(cos α + i sin α) なら w² = R²(cos 2α + i sin 2α)，0 < R² ≤ 1，3π/2 ≤ 2α ≤ 5π/2
    rintro ⟨w, ⟨⟨h0, h1⟩, α, ⟨hα1, hα2⟩, hw⟩, rfl⟩
    rw [hw, sq_polar]
    refine ⟨polar_ne_zero (by positivity) _, ?_, ?_⟩
    · rw [norm_polar (by positivity)]
      nlinarith
    · have hc : 0 ≤ Real.cos (2 * α) := by
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      rw [(polar_re_im _ _).1]
      exact mul_nonneg (sq_nonneg ‖w‖) hc
  · -- 偏角 arg z ∈ [-π/2, π/2] に対し α = arg z / 2 + π，R = √|z| ととる
    rintro ⟨hz0, hz1, hre⟩
    have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    refine ⟨(√‖z‖ : ℂ) * (Real.cos (arg z / 2 + π) + Real.sin (arg z / 2 + π) * I),
      mem_W_of_polar (Real.sqrt_pos.2 hn) (Real.sqrt_le_one.2 hz1)
        ⟨by linarith, by linarith⟩, ?_⟩
    rw [sq_polar, Real.sq_sqrt hn.le, show 2 * (arg z / 2 + π) = arg z + 2 * π by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, ← polar_arg]

/-- [1] 3π/2 ≤ 2α < 2π のとき f(w²) = w（w = R(cos α + i sin α)）。 -/
theorem f_sq_of_lt {f : ℂ → ℂ} (hf : IsF f) {R α : ℝ} (hR : 0 < R) (hα₁ : 3 * π / 4 ≤ α)
    (hα₂ : α < π) :
    f (((R : ℂ) * (Real.cos α + Real.sin α * I)) ^ 2) =
      (R : ℂ) * (Real.cos α + Real.sin α * I) := by
  have hπ := Real.pi_pos
  rw [sq_polar, hf _ (polar_ne_zero (by positivity) _) (R ^ 2) (2 * α) (by positivity)
    (by linarith) (by linarith) rfl, Real.sqrt_sq hR.le,
    mul_div_cancel_left₀ α (two_ne_zero' ℝ)]

/-- [2] 2π ≤ 2α ≤ 5π/2 のとき f(w²) = -w（w = R(cos α + i sin α)）。 -/
theorem f_sq_of_ge {f : ℂ → ℂ} (hf : IsF f) {R α : ℝ} (hR : 0 < R) (hα₁ : π ≤ α)
    (hα₂ : α ≤ 5 * π / 4) :
    f (((R : ℂ) * (Real.cos α + Real.sin α * I)) ^ 2) =
      -((R : ℂ) * (Real.cos α + Real.sin α * I)) := by
  have hπ := Real.pi_pos
  -- w² = R²(cos(2α - 2π) + i sin(2α - 2π))，0 ≤ 2α - 2π < 2π
  rw [sq_polar, ← Real.cos_sub_two_pi, ← Real.sin_sub_two_pi,
    hf _ (polar_ne_zero (by positivity) _) (R ^ 2) (2 * α - 2 * π) (by positivity)
    (by linarith) (by linarith) rfl, Real.sqrt_sq hR.le,
    show (2 * α - 2 * π) / 2 = α - π by ring, Real.cos_sub_pi, Real.sin_sub_pi]
  push_cast
  ring

/-- 0 ≤ β ≤ π/4 なら sin β ≤ √2/2 ≤ cos β。 -/
theorem sin_le_cos {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β ≤ π / 4) : Real.sin β ≤ Real.cos β := by
  have hπ := Real.pi_pos
  calc Real.sin β ≤ Real.sin (π / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁
    _ = Real.cos (π / 4) := by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    _ ≤ Real.cos β := Real.cos_le_cos_of_nonneg_of_le_pi h₀ (by linarith) h₁

/-- 偏角が 0 ≤ β ≤ π/4 の点 z = R(cos β + i sin β)（R > 0）は 0 ≤ Im z ≤ Re z をみたす。 -/
theorem polar_low {R β : ℝ} (hR : 0 < R) (h₀ : 0 ≤ β) (h₁ : β ≤ π / 4) :
    0 ≤ ((R : ℂ) * (Real.cos β + Real.sin β * I)).im ∧
      ((R : ℂ) * (Real.cos β + Real.sin β * I)).im ≤
        ((R : ℂ) * (Real.cos β + Real.sin β * I)).re := by
  have hπ := Real.pi_pos
  rw [(polar_re_im _ _).1, (polar_re_im _ _).2]
  exact ⟨mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith)),
    mul_le_mul_of_nonneg_left (sin_le_cos h₀ h₁) hR.le⟩

/-- 偏角が 3π/4 ≤ β < π の点 z = R(cos β + i sin β)（R > 0）は 0 < Im z ≤ -Re z をみたす。 -/
theorem polar_high {R β : ℝ} (hR : 0 < R) (h₀ : 3 * π / 4 ≤ β) (h₁ : β < π) :
    0 < ((R : ℂ) * (Real.cos β + Real.sin β * I)).im ∧
      ((R : ℂ) * (Real.cos β + Real.sin β * I)).im ≤
        -((R : ℂ) * (Real.cos β + Real.sin β * I)).re := by
  have hπ := Real.pi_pos
  rw [(polar_re_im _ _).1, (polar_re_im _ _).2]
  -- π - β ∈ (0, π/4] で sin β = sin(π - β) ≤ cos(π - β) = -cos β
  have h := sin_le_cos (β := π - β) (by linarith) (by linarith)
  rw [Real.sin_pi_sub, Real.cos_pi_sub] at h
  exact ⟨mul_pos hR (Real.sin_pos_of_pos_of_lt_pi (by linarith) h₁),
    by nlinarith⟩

/-- |Im z| ≤ |Re z| なら (√2/2)|z| ≤ |Re z|。 -/
theorem norm_le_of_abs_im_le {z : ℂ} (h : |z.im| ≤ |z.re|) : √2 / 2 * ‖z‖ ≤ |z.re| := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero, mul_pow, div_pow,
    Real.sq_sqrt (by norm_num), Complex.sq_norm, normSq_apply, sq_abs]
  have := sq_le_sq.2 h
  nlinarith

/-- 0 でない z が 0 ≤ Im z ≤ Re z をみたせば，偏角は 0 ≤ arg z ≤ π/4。 -/
theorem arg_low {z : ℂ} (hz : z ≠ 0) (h₀ : 0 ≤ z.im) (h₁ : z.im ≤ z.re) :
    0 ≤ arg z ∧ arg z ≤ π / 4 := by
  have hπ := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hre : 0 ≤ z.re := h₀.trans h₁
  have h := norm_le_of_abs_im_le (by rwa [abs_of_nonneg h₀, abs_of_nonneg hre])
  rw [abs_of_nonneg hre] at h
  refine ⟨arg_nonneg_iff.2 h₀, ?_⟩
  -- arg z = arccos(Re z / |z|) ≤ arccos(√2/2) = π/4
  rw [arg_of_im_nonneg_of_ne_zero h₀ hz, ← Real.arccos_cos (x := π / 4) (by linarith)
    (by linarith), Real.cos_pi_div_four]
  exact Real.arccos_le_arccos ((le_div_iff₀ hn).2 h)

/-- 0 でない z が 0 < Im z ≤ -Re z をみたせば，偏角は 3π/4 ≤ arg z < π。 -/
theorem arg_high {z : ℂ} (hz : z ≠ 0) (h₀ : 0 < z.im) (h₁ : z.im ≤ -z.re) :
    3 * π / 4 ≤ arg z ∧ arg z < π := by
  have hπ := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hre : z.re < 0 := by linarith
  have h := norm_le_of_abs_im_le (by rw [abs_of_pos h₀, abs_of_neg hre]; exact h₁)
  rw [abs_of_neg hre] at h
  refine ⟨?_, arg_lt_pi_iff.2 (Or.inr h₀.ne')⟩
  -- arg z = arccos(Re z / |z|) ≥ arccos(-√2/2) = 3π/4
  rw [arg_of_im_nonneg_of_ne_zero h₀.le hz, ← Real.arccos_cos (x := 3 * π / 4) (by linarith)
    (by linarith), show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  exact Real.arccos_le_arccos ((div_le_iff₀ hn).2 (by linarith))

/-- (4) f(w²) の動く範囲は，0 < r ≤ 1 で偏角が 0 ≤ θ ≤ π/4（0 ≤ Im z ≤ Re z）または
3π/4 ≤ θ < π（0 < Im z ≤ -Re z）となる2つの扇形（原点と負の実軸上の辺を除き，それ以外の境界を
含む）。 -/
theorem part4 {f : ℂ → ℂ} (hf : IsF f) :
    (fun w ↦ f (w ^ 2)) '' W =
      {z | z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ((0 ≤ z.im ∧ z.im ≤ z.re) ∨ (0 < z.im ∧ z.im ≤ -z.re))} := by
  have hπ := Real.pi_pos
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · -- |f(w²)| = R より 0 < |f(w²)| ≤ 1。偏角は [1][2] で場合分け
    rintro ⟨w, ⟨⟨h0, h1⟩, α, ⟨hα1, hα2⟩, hw⟩, rfl⟩
    rcases lt_or_ge α π with h | h
    · -- [1] f(w²) = w で 3π/4 ≤ arg f(w²) < π
      rw [hw, f_sq_of_lt hf h0 hα1 h]
      exact ⟨polar_ne_zero h0 _, by rwa [norm_polar h0.le], Or.inr (polar_high h0 hα1 h)⟩
    · -- [2] f(w²) = -w = R(cos(α - π) + i sin(α - π)) で 0 ≤ arg f(w²) ≤ π/4
      have hneg : -((‖w‖ : ℂ) * (Real.cos α + Real.sin α * I)) =
          (‖w‖ : ℂ) * (Real.cos (α - π) + Real.sin (α - π) * I) := by
        rw [Real.cos_sub_pi, Real.sin_sub_pi]
        push_cast
        ring
      rw [hw, f_sq_of_ge hf h0 h hα2, hneg]
      exact ⟨polar_ne_zero h0 _, by rwa [norm_polar h0.le],
        Or.inl (polar_low h0 (by linarith) (by linarith))⟩
  · rintro ⟨hz0, hz1, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · -- 0 ≤ arg z ≤ π/4 なら w = -z（偏角 arg z + π）ととれば f(w²) = -w = z
      obtain ⟨hb1, hb2⟩ := arg_low hz0 h1 h2
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      refine ⟨(‖z‖ : ℂ) * (Real.cos (arg z + π) + Real.sin (arg z + π) * I),
        mem_W_of_polar hn hz1 ⟨by linarith, by linarith⟩, ?_⟩
      rw [f_sq_of_ge hf hn (by linarith) (by linarith), Real.cos_add_pi, Real.sin_add_pi]
      conv_rhs => rw [polar_arg z]
      push_cast
      ring
    · -- 3π/4 ≤ arg z < π なら w = z ととれば f(w²) = w = z
      obtain ⟨hb1, hb2⟩ := arg_high hz0 h1 h2
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hW := mem_W_of_polar hn hz1 ⟨hb1, by linarith⟩
      rw [← polar_arg] at hW
      refine ⟨z, hW, ?_⟩
      conv_lhs => rw [polar_arg z]
      rw [f_sq_of_lt hf hn hb1 hb2, ← polar_arg]

namespace Alt.SquareRoot

/-- f(z) は z の平方根のうち虚部が正のもの：Im w > 0 なら f(w²) = w（w の偏角 φ は 0 < φ < π で，
w² の偏角 2φ は 0 < 2φ < 2π の範囲にある）。 -/
theorem f_sq_of_im_pos {f : ℂ → ℂ} (hf : IsF f) {w : ℂ} (hw : 0 < w.im) : f (w ^ 2) = w := by
  have hπ := Real.pi_pos
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h₀ := arg_nonneg_iff.2 hw.le
  have h₁ := arg_lt_pi_iff.2 (Or.inr hw.ne')
  conv_lhs => rw [polar_arg w]
  rw [sq_polar, hf _ (polar_ne_zero (by positivity) _) (‖w‖ ^ 2) (2 * arg w) (by positivity)
    (by linarith) (by linarith) rfl, Real.sqrt_sq hn.le,
    mul_div_cancel_left₀ (arg w) (two_ne_zero' ℝ), ← polar_arg]

/-- (2) 別解（平方根）：(3 + √2 i)² = 7 + 6√2 i，(-3 + √2 i)² = 7 - 6√2 i で，3 ± √2 i の虚部は
正だから f(7 + 6√2 i) = 3 + √2 i，f(7 - 6√2 i) = -3 + √2 i。 -/
theorem part2 {f : ℂ → ℂ} (hf : IsF f) :
    f (7 + 6 * √2 * I) = 3 + √2 * I ∧ f (7 - 6 * √2 * I) = -3 + √2 * I := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have him : (0 : ℝ) < (3 + √2 * I : ℂ).im ∧ (0 : ℝ) < (-3 + √2 * I : ℂ).im := by
    simp
  constructor
  · rw [show (7 + 6 * √2 * I : ℂ) = (3 + √2 * I) ^ 2 by
      linear_combination (-I ^ 2) * h2 + (-2) * I_sq]
    exact f_sq_of_im_pos hf him.1
  · rw [show (7 - 6 * √2 * I : ℂ) = (-3 + √2 * I) ^ 2 by
      linear_combination (-I ^ 2) * h2 + (-2) * I_sq]
    exact f_sq_of_im_pos hf him.2

end Alt.SquareRoot

end NyushiMath.YNU.Y2026.Science.Problem04
