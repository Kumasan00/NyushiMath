module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 東北大学 2026年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem06

open MeasureTheory Real Set

/-- C_a（0 ≤ a ≤ 1 で用いる）：a = 0 のとき 2 点 (0, -1)，(0, 1) を結ぶ線分，a = 1 のとき
2 点 (-1, 0)，(1, 0) を結ぶ線分，0 < a < 1 のとき楕円 x²/a² + y²/(1 - a)² = 1。 -/
noncomputable def C (a : ℝ) : Set (ℝ × ℝ) :=
  if a = 0 then segment ℝ (0, -1) (0, 1)
  else if a = 1 then segment ℝ (-1, 0) (1, 0)
  else {p | p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / (1 - a) ^ 2 = 1}

/-- D：a が 0 ≤ a ≤ 1 を満たしながら動くとき，C_a が通過する領域。 -/
noncomputable def D : Set (ℝ × ℝ) := ⋃ a ∈ Icc (0 : ℝ) 1, C a

/-- D を x 軸の周りに1回転させてできる立体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- C_0 上の点：(x, y) ∈ C_0 ⟺ x = 0 かつ -1 ≤ y ≤ 1。 -/
theorem mem_C_zero {x y : ℝ} : (x, y) ∈ C 0 ↔ x = 0 ∧ y ∈ Icc (-1) 1 := by
  rw [C, ite_eq_left rfl, ← Prod.image_mk_segment_right, segment_eq_Icc (by norm_num)]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2 ▸ ht⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨y, hy, rfl⟩

/-- C_1 上の点：(x, y) ∈ C_1 ⟺ y = 0 かつ -1 ≤ x ≤ 1。 -/
theorem mem_C_one {x y : ℝ} : (x, y) ∈ C 1 ↔ y = 0 ∧ x ∈ Icc (-1) 1 := by
  rw [C, ite_eq_right one_ne_zero, ite_eq_left rfl, ← Prod.image_mk_segment_left,
    segment_eq_Icc (by norm_num)]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [Prod.mk.injEq] at h
    exact ⟨h.2.symm, h.1 ▸ ht⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

/-- 0 < a < 1 のとき，(x, y) ∈ C_a ⟺ x²/a² + y²/(1 - a)² = 1。 -/
theorem mem_C_of_mem_Ioo {a x y : ℝ} (ha : a ∈ Ioo 0 1) :
    (x, y) ∈ C a ↔ x ^ 2 / a ^ 2 + y ^ 2 / (1 - a) ^ 2 = 1 := by
  rw [C, ite_eq_right ha.1.ne', ite_eq_right ha.2.ne]
  rfl

/-- a ≠ 0 のとき，F(a) = (1 - a)²(1 - s⁶/a²) の導関数は F'(a) = 2(1 - a)(s⁶ - a³)/a³。 -/
theorem hasDerivAt_sq_height (s : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun a : ℝ ↦ (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2))
      (2 * (1 - a) * (s ^ 6 - a ^ 3) / a ^ 3) a := by
  have h := (((hasDerivAt_id' a).const_sub 1).fun_pow 2).fun_mul
    ((hasDerivAt_const a (1 : ℝ)).fun_sub
      ((hasDerivAt_const a (s ^ 6)).fun_div ((hasDerivAt_id' a).fun_pow 2) (pow_ne_zero 2 ha)))
  refine h.congr_deriv ?_
  field_simp
  ring

/-- |x| = s³（0 ≤ s ≤ 1）を固定したとき，楕円 C_a（0 < a < 1）上の点の高さの2乗
F(a) = (1 - a)²(1 - s⁶/a²) は 0 < a ≤ s² で増加，s² ≤ a ≤ 1 で減少するので，
F(a) ≤ F(s²) = (1 - s²)³。 -/
theorem sq_height_le {a s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ha : a ∈ Ioo 0 1) :
    (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2) ≤ (1 - s ^ 2) ^ 3 := by
  obtain ⟨ha₀, ha₁⟩ := ha
  rcases hs₀.eq_or_lt with rfl | hs₀
  · calc (1 - a) ^ 2 * (1 - 0 ^ 6 / a ^ 2) = (1 - a) ^ 2 := by norm_num
      _ ≤ 1 := by nlinarith
      _ = (1 - 0 ^ 2) ^ 3 := by norm_num
  set F : ℝ → ℝ := fun a ↦ (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2) with hF
  have hb₀ : 0 < s ^ 2 := by positivity
  have hb₁ : s ^ 2 ≤ 1 := by nlinarith
  have hmax : F (s ^ 2) = (1 - s ^ 2) ^ 3 := by
    simp only [hF]
    field_simp
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (2 * (1 - x) * (s ^ 6 - x ^ 3) / x ^ 3) x :=
    hasDerivAt_sq_height s hx.ne'
  have hcont : ContinuousOn F (Ioi 0) := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hs6 : s ^ 6 = (s ^ 2) ^ 3 := by ring
  change F a ≤ _
  rw [← hmax]
  rcases le_total a (s ^ 2) with h | h
  · have hmono : MonotoneOn F (Ioc 0 (s ^ 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
        (f' := fun x ↦ 2 * (1 - x) * (s ^ 6 - x ^ 3) / x ^ 3)
        (hcont.mono Ioc_subset_Ioi_self) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Ioc] at hx
        exact (hd x hx.1).hasDerivWithinAt
      · rw [interior_Ioc] at hx
        have h3 : x ^ 3 ≤ s ^ 6 := hs6 ▸ pow_le_pow_left₀ hx.1.le hx.2.le 3
        have := hx.1
        apply div_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith [hx.2])) (by linarith))
        positivity
    exact hmono ⟨ha₀, h⟩ ⟨hb₀, le_rfl⟩ h
  · have hanti : AntitoneOn F (Icc (s ^ 2) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (f' := fun x ↦ 2 * (1 - x) * (s ^ 6 - x ^ 3) / x ^ 3)
        (hcont.mono fun x hx ↦ hb₀.trans_le hx.1) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Icc] at hx
        exact (hd x (hb₀.trans hx.1)).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have h3 : s ^ 6 ≤ x ^ 3 := hs6 ▸ pow_le_pow_left₀ hb₀.le hx.1.le 3
        have := hb₀.trans hx.1
        apply div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (by linarith [hx.2]))
            (by linarith))
        positivity
    exact hanti ⟨le_rfl, hb₁⟩ ⟨h, ha₁.le⟩ h

/-- 0 < s < 1，0 ≤ Y ≤ (1 - s²)³ のとき，s³ ≤ a ≤ s² の範囲に (1 - a)²(1 - s⁶/a²) = Y となる
a がある（a = s³ で 0，a = s² で (1 - s²)³ をとるので，中間値の定理による）。 -/
theorem exists_sq_height_eq {s Y : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hY₀ : 0 ≤ Y)
    (hY₁ : Y ≤ (1 - s ^ 2) ^ 3) :
    ∃ a ∈ Icc (s ^ 3) (s ^ 2), (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2) = Y := by
  have hle : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs₀.le hs₁.le (by norm_num)
  have hcont : ContinuousOn (fun a : ℝ ↦ (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2))
      (Icc (s ^ 3) (s ^ 2)) := by
    refine ContinuousOn.mul (by fun_prop) (continuousOn_const.sub
      (continuousOn_const.div (by fun_prop) fun a ha ↦ ?_))
    exact pow_ne_zero _ ((pow_pos hs₀ 3).trans_le ha.1).ne'
  have hs : s ≠ 0 := hs₀.ne'
  have h₃ : (1 - s ^ 3) ^ 2 * (1 - s ^ 6 / (s ^ 3) ^ 2) = 0 := by
    field_simp
    ring
  have h₂ : (1 - s ^ 2) ^ 2 * (1 - s ^ 6 / (s ^ 2) ^ 2) = (1 - s ^ 2) ^ 3 := by
    field_simp
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc hle hcont
    (show Y ∈ Icc _ _ by rw [h₃, h₂]; exact ⟨hY₀, hY₁⟩)
  exact ⟨a, ha, h⟩

/-- |x| = s³，0 ≤ s ≤ 1 のとき，(x, y) ∈ D ⟺ y² ≤ (1 - s²)³。 -/
theorem mem_D_iff {x y s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hx : |x| = s ^ 3) :
    (x, y) ∈ D ↔ y ^ 2 ≤ (1 - s ^ 2) ^ 3 := by
  have hx2 : x ^ 2 = s ^ 6 := by rw [← sq_abs, hx]; ring
  have hb₁ : s ^ 2 ≤ 1 := by nlinarith
  simp only [D, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ⟨ha₀, ha₁⟩, h⟩
    rcases ha₀.eq_or_lt with rfl | ha₀
    · obtain ⟨rfl, hy⟩ := mem_C_zero.1 h
      have : s = 0 := by
        rw [abs_zero] at hx
        exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 hx.symm
      subst this
      nlinarith [hy.1, hy.2]
    rcases ha₁.eq_or_lt with rfl | ha₁
    · obtain ⟨rfl, -⟩ := mem_C_one.1 h
      have : 0 ≤ 1 - s ^ 2 := by linarith
      nlinarith [pow_nonneg this 3]
    · rw [mem_C_of_mem_Ioo ⟨ha₀, ha₁⟩] at h
      have h1a : (1 - a) ≠ 0 := by linarith
      have hy : y ^ 2 = (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2) := by
        rw [← hx2]
        field_simp at h ⊢
        linarith
      rw [hy]
      exact sq_height_le hs₀ hs₁ ⟨ha₀, ha₁⟩
  · intro hy
    rcases hs₀.eq_or_lt with rfl | hs₀
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, mem_C_zero.2 ⟨?_, ?_⟩⟩
      · simpa using hx
      · have : |y| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
        exact abs_le.1 this
    rcases hs₁.eq_or_lt with rfl | hs₁
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, mem_C_one.2 ⟨?_, ?_⟩⟩
      · norm_num at hy
        exact hy
      · exact abs_le.1 (by rw [hx]; norm_num)
    · obtain ⟨a, ha, hya⟩ := exists_sq_height_eq hs₀ hs₁ (sq_nonneg y) hy
      have ha₀ : 0 < a := (pow_pos hs₀ 3).trans_le ha.1
      have ha₁ : a < 1 := ha.2.trans_lt (by nlinarith)
      have h1a : (1 - a) ≠ 0 := by linarith
      refine ⟨a, ⟨ha₀.le, ha₁.le⟩, (mem_C_of_mem_Ioo ⟨ha₀, ha₁⟩).2 ?_⟩
      rw [hx2, ← hya]
      field_simp
      ring

/-- (1) -1 ≤ x ≤ 1 のとき，点 (x, y) が D に含まれるような y の範囲は
-(1 - |x|^{2/3})^{3/2} ≤ y ≤ (1 - |x|^{2/3})^{3/2}。 -/
theorem part1 (x y : ℝ) (hx : x ∈ Icc (-1) 1) :
    (x, y) ∈ D ↔
      y ∈ Icc (-(1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
        ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
  set s := |x| ^ ((1 : ℝ) / 3) with hs
  have hs₀ : 0 ≤ s := rpow_nonneg (abs_nonneg x) _
  have hs3 : |x| = s ^ 3 := by
    rw [hs, ← rpow_natCast, ← rpow_mul (abs_nonneg x)]
    norm_num
  have hs₁ : s ≤ 1 := by
    have : |x| ≤ 1 := abs_le.2 hx
    by_contra! h
    have := one_lt_pow₀ h (n := 3) (by norm_num)
    linarith
  have h23 : |x| ^ ((2 : ℝ) / 3) = s ^ 2 := by
    rw [hs, ← rpow_natCast, ← rpow_mul (abs_nonneg x)]
    norm_num
  have ht : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h32 : (1 - s ^ 2) ^ ((3 : ℝ) / 2) = √((1 - s ^ 2) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ht]
    norm_num
  rw [mem_D_iff hs₀ hs₁ hs3, h23, h32, mem_Icc, ← abs_le,
    Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]

/-- D の点は -1 ≤ x ≤ 1 の範囲にある。 -/
theorem fst_mem_Icc_of_mem_D {p : ℝ × ℝ} (hp : p ∈ D) : p.1 ∈ Icc (-1) 1 := by
  simp only [D, mem_iUnion, exists_prop] at hp
  obtain ⟨a, ⟨ha₀, ha₁⟩, h⟩ := hp
  obtain ⟨x, y⟩ := p
  rcases ha₀.eq_or_lt with rfl | ha₀
  · obtain ⟨rfl, -⟩ := mem_C_zero.1 h
    norm_num
  rcases ha₁.eq_or_lt with rfl | ha₁
  · exact (mem_C_one.1 h).2
  · rw [mem_C_of_mem_Ioo ⟨ha₀, ha₁⟩] at h
    have h1 : x ^ 2 / a ^ 2 ≤ 1 := by
      have := div_nonneg (sq_nonneg y) (sq_nonneg (1 - a))
      linarith
    rw [div_le_one (by positivity)] at h1
    constructor <;> nlinarith

/-- D = {(x, y) | -1 ≤ x ≤ 1，-(1 - |x|^{2/3})^{3/2} ≤ y ≤ (1 - |x|^{2/3})^{3/2}}。 -/
theorem D_eq : D = {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧
    p.2 ∈ Icc (-(1 - |p.1| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      ((1 - |p.1| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))} := by
  ext ⟨x, y⟩
  constructor
  · intro h
    have hx := fst_mem_Icc_of_mem_D h
    exact ⟨hx, (part1 x y hx).1 h⟩
  · rintro ⟨hx, hy⟩
    exact (part1 x y hx).2 hy

/-- 底を 0 以上に切った y = (max(0, 1 - |x|^{2/3}))^{3/2} は連続（-1 ≤ x ≤ 1 では
(1 - |x|^{2/3})^{3/2} と一致する（`astroid_eq_max`）。積分・体積の Lib の補題に渡すのに使う）。 -/
theorem continuous_astroid :
    Continuous fun x : ℝ ↦ (max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2) :=
  (continuous_const.max (continuous_const.sub
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)))).rpow_const
    fun _ ↦ Or.inr (by norm_num)

/-- -1 ≤ x ≤ 1 のとき 1 - |x|^{2/3} ≥ 0 なので
(1 - |x|^{2/3})^{3/2} = (max(0, 1 - |x|^{2/3}))^{3/2}。 -/
theorem astroid_eq_max {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    (1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      (max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2) := by
  rw [max_eq_right (sub_nonneg.2 (rpow_le_one (abs_nonneg x) (abs_le.2 hx) (by norm_num)))]

/-- 0 ≤ x ≤ 1 で (1 - |x|^{2/3})^{3/2} = (max(0, 1 - |x|^{2/3}))^{3/2}（`astroid_eq_max` の
特別な場合）。 -/
theorem astroid_eqOn_max :
    EqOn (fun x : ℝ ↦ (1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
      (fun x ↦ (max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2)) (uIcc 0 1) :=
    fun x hx ↦ by
  rw [uIcc_of_le zero_le_one] at hx
  exact astroid_eq_max ⟨by linarith [hx.1], hx.2⟩

/-- -1 ≤ x ≤ 1 のとき (1 - |x|^{2/3})^{3/2} ≥ 0。 -/
theorem astroid_nonneg {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    0 ≤ (1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) :=
  rpow_nonneg (sub_nonneg.2 (rpow_le_one (abs_nonneg x) (abs_le.2 hx) (by norm_num))) _

/-- 0 ≤ t ≤ π/2 のとき，x = cos³t とおくと (1 - |x|^{2/3})^{3/2} = sin³t。 -/
theorem astroid_cos_cube {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    (1 - |cos t ^ 3| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = sin t ^ 3 := by
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have h1 : (cos t ^ 3) ^ ((2 : ℝ) / 3) = cos t ^ 2 := by
    rw [← Real.rpow_natCast_mul hc]
    norm_num
  have h2 : (sin t ^ 2) ^ ((3 : ℝ) / 2) = sin t ^ 3 := by
    rw [← Real.rpow_natCast_mul hs]
    norm_num
  rw [abs_of_nonneg (pow_nonneg hc 3), h1, ← sin_sq, h2]

/-- ∫_0^{π/2} sin⁴t cos²t dt = π/32（sin⁴t cos²t = sin⁴t - sin⁶t として，sinⁿ の積分の漸化式を
使う）。 -/
theorem integral_sin_pow_four_mul_cos_sq :
    ∫ t in (0 : ℝ)..π / 2, sin t ^ 4 * cos t ^ 2 = π / 32 := by
  have h2 := integral_sin_pow (a := 0) (b := π / 2) 0
  have h4 := integral_sin_pow (a := 0) (b := π / 2) 2
  have h6 := integral_sin_pow (a := 0) (b := π / 2) 4
  norm_num at h2 h4 h6
  have : (fun t ↦ sin t ^ 4 * cos t ^ 2) = fun t ↦ sin t ^ 4 - sin t ^ 6 := by
    funext t
    rw [cos_sq']
    ring
  rw [this, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦ sin t ^ 4).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ sin t ^ 6).intervalIntegrable _ _), h6, h4, h2]
  ring

/-- x = cos³t と置換すると ∫_0^1 (1 - |x|^{2/3})^{3/2} dx = 3∫_0^{π/2} sin⁴t cos²t dt = 3π/32。 -/
theorem integral_astroid :
    ∫ x in (0 : ℝ)..1, (1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = 3 * π / 32 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := π / 2) (b := 0)
    (f := fun t ↦ cos t ^ 3) (f' := fun t ↦ -(3 * cos t ^ 2 * sin t))
    (fun t _ ↦ ((hasDerivAt_cos t).pow 3).congr_deriv (by ring)) (by fun_prop)
    continuous_astroid
  norm_num only [Function.comp_def, cos_pi_div_two, cos_zero] at hsub
  rw [intervalIntegral.integral_congr astroid_eqOn_max, ← hsub, intervalIntegral.integral_symm,
    ← intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_congr (g := fun t ↦ 3 * (sin t ^ 4 * cos t ^ 2)) fun t ht ↦ by
    rw [uIcc_of_le (by positivity)] at ht
    have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
    simp only
    rw [← astroid_eq_max ⟨by linarith [pow_nonneg hc 3], pow_le_one₀ hc (cos_le_one t)⟩,
      astroid_cos_cube ht]
    ring]
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_four_mul_cos_sq]
  ring

/-- (2) D の面積は 3π/8。 -/
theorem part2 : (volume D).toReal = 3 * π / 8 := by
  have hc := continuous_astroid
  have hD : D = {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧
      p.2 ∈ Icc (-(max 0 (1 - |p.1| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
      ((max 0 (1 - |p.1| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))} := by
    rw [D_eq]
    ext ⟨x, y⟩
    constructor <;> rintro ⟨hx, hy⟩ <;> refine ⟨hx, ?_⟩
    · rwa [← astroid_eq_max hx]
    · rwa [astroid_eq_max hx]
  rw [hD]
  refine (NyushiMath.area_between (f := fun x ↦ -(max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
    (g := fun x ↦ (max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
    hc.measurable.neg hc.measurable (by norm_num) hc.neg.integrableOn_Icc hc.integrableOn_Icc
    fun x _ ↦ neg_le_self (rpow_nonneg (le_max_left _ _) _)).trans ?_
  simp_rw [sub_neg_eq_add, ← two_mul]
  rw [intervalIntegral.integral_const_mul,
    NyushiMath.integral_of_even (f := fun x ↦ (max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
      (fun x ↦ by rw [abs_neg]) (hc.intervalIntegrable 0 1),
    ← intervalIntegral.integral_congr astroid_eqOn_max, integral_astroid]
  ring

/-- 回転体は -1 ≤ x ≤ 1 で，x 軸からの距離が (1 - |x|^{2/3})^{3/2} 以下の点全体（(1) より
D の x = 一定 による切り口は線分なので，回転体の切り口は円板になる）。 -/
theorem solid_eq : solid = {q : ℝ × ℝ × ℝ | q.1 ∈ Icc (-1) 1 ∧
    (0 : ℝ) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
      q.2.1 ^ 2 + q.2.2 ^ 2 ≤ ((1 - |q.1| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ 2} := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨⟨u, v⟩, hp, θ, hq⟩
    simp only [Prod.mk.injEq] at hq
    obtain ⟨h1, rfl, rfl⟩ := hq
    subst h1
    have hx := fst_mem_Icc_of_mem_D hp
    have hv := (part1 x v hx).1 hp
    refine ⟨hx, by rw [zero_pow two_ne_zero]; positivity, ?_⟩
    have : (v * cos θ) ^ 2 + (v * sin θ) ^ 2 = v ^ 2 := by
      linear_combination v ^ 2 * cos_sq_add_sin_sq θ
    rw [this]
    exact sq_le_sq' hv.1 hv.2
  · rintro ⟨hx, -, h⟩
    have hr : 0 ≤ y ^ 2 + z ^ 2 := by positivity
    obtain ⟨θ, hy, hz⟩ := NyushiMath.exists_polar (Real.sq_sqrt hr).symm
    have hF := astroid_nonneg hx
    have hle : √(y ^ 2 + z ^ 2) ≤ (1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
      rw [← Real.sqrt_sq hF]
      exact Real.sqrt_le_sqrt h
    refine ⟨(x, √(y ^ 2 + z ^ 2)), (part1 _ _ hx).2 ⟨?_, hle⟩, θ, ?_⟩
    · linarith [Real.sqrt_nonneg (y ^ 2 + z ^ 2)]
    · rw [← hy, ← hz]

/-- ∫_0^1 ((1 - |x|^{2/3})^{3/2})² dx = ∫_0^1 (1 - 3x^{2/3} + 3x^{4/3} - x²) dx = 16/105。 -/
theorem integral_astroid_sq :
    ∫ x in (0 : ℝ)..1, ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ 2 = 16 / 105 := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ 2 =
      1 - 3 * x ^ ((2 : ℝ) / 3) + 3 * x ^ ((4 : ℝ) / 3) - x ^ 2 := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h0 : 0 ≤ 1 - |x| ^ ((2 : ℝ) / 3) :=
      sub_nonneg.2 (rpow_le_one (abs_nonneg x) (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
        (by norm_num))
    have h4 : x ^ ((4 : ℝ) / 3) = (x ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hx.1]
      norm_num
    have h6 : x ^ 2 = (x ^ ((2 : ℝ) / 3)) ^ 3 := by
      rw [← Real.rpow_mul_natCast hx.1]
      norm_num
    rw [← Real.rpow_mul_natCast h0, abs_of_nonneg hx.1, h4, h6]
    norm_num
    ring
  have i₀ : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have i₂ : IntervalIntegrable (fun x : ℝ ↦ 3 * x ^ ((2 : ℝ) / 3)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 3
  have i₄ : IntervalIntegrable (fun x : ℝ ↦ 3 * x ^ ((4 : ℝ) / 3)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 3
  have i₆ : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_sub,
    intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (by norm_num), integral_rpow (by norm_num)]
  · norm_num
  exacts [i₀, i₂, i₀.sub i₂, i₄, (i₀.sub i₂).add i₄, i₆]

/-- (3) D を x 軸の周りに1回転させてできる立体の体積は 32π/105。 -/
theorem part3 : (volume solid).toReal = 32 * π / 105 := by
  have hc := continuous_astroid
  have hS : solid = {q : ℝ × ℝ × ℝ | q.1 ∈ Icc (-1) 1 ∧
      (0 : ℝ) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
      q.2.1 ^ 2 + q.2.2 ^ 2 ≤ ((max 0 (1 - |q.1| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2)) ^ 2} := by
    rw [solid_eq]
    ext ⟨x, y, z⟩
    constructor <;> rintro ⟨hx, h0, h⟩ <;> refine ⟨hx, h0, ?_⟩
    · rwa [← astroid_eq_max hx]
    · rwa [astroid_eq_max hx]
  rw [hS]
  refine (NyushiMath.volume_solid_of_revolution (g := fun _ ↦ 0) hc continuous_const
    (by norm_num) (fun _ _ ↦ le_rfl) fun _ _ ↦ rpow_nonneg (le_max_left _ _) _).trans ?_
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [NyushiMath.integral_of_even
      (f := fun x ↦ ((max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2)) ^ 2)
      (fun x ↦ by rw [abs_neg]) ((hc.pow 2).intervalIntegrable 0 1),
    ← intervalIntegral.integral_congr (f := fun x ↦ ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) ^ 2)
      (g := fun x ↦ ((max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2)) ^ 2)
      fun x hx ↦ congrArg (· ^ 2) (astroid_eqOn_max hx), integral_astroid_sq]
  ring

namespace Alt.Factorization

/-- (1) の補題の別証明（因数分解）：0 ≤ s ≤ 1，0 < a < 1 のとき，(1 - a)²(1 - s⁶/a²) ≤ (1 - s²)³。
差 (1 - s²)³ - (1 - a)²(1 - s⁶/a²) を (a - s²)² でくくって 0 以上を示す。 -/
theorem sq_height_le {a s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ha : a ∈ Ioo 0 1) :
    (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2) ≤ (1 - s ^ 2) ^ 3 := by
  obtain ⟨ha₀, ha₁⟩ := ha
  have hb₁ : s ^ 2 ≤ 1 := by nlinarith
  -- a²(1 - s²)³ - (1 - a)²(a² - s⁶) = (a - s²)²((1 - s²)a(2 - a) + s²(1 - a²)) ≥ 0
  have key : (1 - s ^ 2) ^ 3 - (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2) =
      (a - s ^ 2) ^ 2 * ((1 - s ^ 2) * (a * (2 - a)) + s ^ 2 * (1 - a ^ 2)) / a ^ 2 := by
    field_simp
    ring
  have : 0 ≤ (a - s ^ 2) ^ 2 * ((1 - s ^ 2) * (a * (2 - a)) + s ^ 2 * (1 - a ^ 2)) / a ^ 2 := by
    have h₁ : 0 ≤ (1 - s ^ 2) * (a * (2 - a)) := by
      apply mul_nonneg (by linarith) (mul_nonneg ha₀.le (by linarith))
    have h₂ : 0 ≤ s ^ 2 * (1 - a ^ 2) := mul_nonneg (sq_nonneg s) (by nlinarith)
    positivity
  linarith

/-- |x| = s³，0 ≤ s ≤ 1 のとき，(x, y) ∈ D ⟺ y² ≤ (1 - s²)³（⟹ を因数分解による
`Alt.Factorization.sq_height_le` で示す。⟸ は主証明の `mem_D_iff` と同じ）。 -/
theorem mem_D_iff {x y s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hx : |x| = s ^ 3) :
    (x, y) ∈ D ↔ y ^ 2 ≤ (1 - s ^ 2) ^ 3 := by
  refine ⟨fun h ↦ ?_, (Problem06.mem_D_iff hs₀ hs₁ hx).2⟩
  have hx2 : x ^ 2 = s ^ 6 := by rw [← sq_abs, hx]; ring
  have hb₁ : s ^ 2 ≤ 1 := by nlinarith
  simp only [D, mem_iUnion, exists_prop] at h
  obtain ⟨a, ⟨ha₀, ha₁⟩, h⟩ := h
  rcases ha₀.eq_or_lt with rfl | ha₀
  · obtain ⟨rfl, hy⟩ := mem_C_zero.1 h
    have : s = 0 := by
      rw [abs_zero] at hx
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 hx.symm
    subst this
    nlinarith [hy.1, hy.2]
  rcases ha₁.eq_or_lt with rfl | ha₁
  · obtain ⟨rfl, -⟩ := mem_C_one.1 h
    have : 0 ≤ 1 - s ^ 2 := by linarith
    nlinarith [pow_nonneg this 3]
  · rw [mem_C_of_mem_Ioo ⟨ha₀, ha₁⟩] at h
    have h1a : (1 - a) ≠ 0 := by linarith
    have hy : y ^ 2 = (1 - a) ^ 2 * (1 - s ^ 6 / a ^ 2) := by
      rw [← hx2]
      field_simp at h ⊢
      linarith
    rw [hy]
    exact sq_height_le hs₀ hs₁ ⟨ha₀, ha₁⟩

/-- (1) 別解（因数分解）：-1 ≤ x ≤ 1 のとき，点 (x, y) が D に含まれるような y の範囲は
-(1 - |x|^{2/3})^{3/2} ≤ y ≤ (1 - |x|^{2/3})^{3/2}。 -/
theorem part1 (x y : ℝ) (hx : x ∈ Icc (-1) 1) :
    (x, y) ∈ D ↔
      y ∈ Icc (-(1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
        ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
  set s := |x| ^ ((1 : ℝ) / 3) with hs
  have hs₀ : 0 ≤ s := rpow_nonneg (abs_nonneg x) _
  have hs3 : |x| = s ^ 3 := by
    rw [hs, ← rpow_natCast, ← rpow_mul (abs_nonneg x)]
    norm_num
  have hs₁ : s ≤ 1 := by
    have : |x| ≤ 1 := abs_le.2 hx
    by_contra! h
    have := one_lt_pow₀ h (n := 3) (by norm_num)
    linarith
  have h23 : |x| ^ ((2 : ℝ) / 3) = s ^ 2 := by
    rw [hs, ← rpow_natCast, ← rpow_mul (abs_nonneg x)]
    norm_num
  have ht : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h32 : (1 - s ^ 2) ^ ((3 : ℝ) / 2) = √((1 - s ^ 2) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ht]
    norm_num
  rw [mem_D_iff hs₀ hs₁ hs3, h23, h32, mem_Icc, ← abs_le,
    Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]

end Alt.Factorization

namespace Alt.FixPoint

/-- 0 < a < 1，|x| = s³，|y| = t³ のとき，(x, y) ∈ C_a ⟺ g(a) = s⁶/a² + t⁶/(1 - a)² - 1 = 0
（g(a) = x²/a² + y²/(1 - a)² - 1）。 -/
theorem mem_C_iff {a x y s t : ℝ} (ha : a ∈ Ioo 0 1) (hx : |x| = s ^ 3) (hy : |y| = t ^ 3) :
    (x, y) ∈ C a ↔ s ^ 6 / a ^ 2 + t ^ 6 / (1 - a) ^ 2 - 1 = 0 := by
  have hx2 : x ^ 2 = s ^ 6 := by rw [← sq_abs, hx]; ring
  have hy2 : y ^ 2 = t ^ 6 := by rw [← sq_abs, hy]; ring
  rw [mem_C_of_mem_Ioo ha, hx2, hy2, sub_eq_zero]

/-- a ≠ 0，a ≠ 1 のとき，g(a) = s⁶/a² + t⁶/(1 - a)² - 1 の導関数は
g'(a) = 2{(t²a)³ - (s²(1 - a))³}/{a³(1 - a)³}。 -/
theorem hasDerivAt_g (s t : ℝ) {a : ℝ} (ha₀ : a ≠ 0) (ha₁ : 1 - a ≠ 0) :
    HasDerivAt (fun a : ℝ ↦ s ^ 6 / a ^ 2 + t ^ 6 / (1 - a) ^ 2 - 1)
      (2 * ((t ^ 2 * a) ^ 3 - (s ^ 2 * (1 - a)) ^ 3) / (a ^ 3 * (1 - a) ^ 3)) a := by
  have h := (((hasDerivAt_const a (s ^ 6)).fun_div ((hasDerivAt_id' a).fun_pow 2)
    (pow_ne_zero 2 ha₀)).fun_add ((hasDerivAt_const a (t ^ 6)).fun_div
      (((hasDerivAt_id' a).const_sub 1).fun_pow 2) (pow_ne_zero 2 ha₁))).sub_const 1
  refine h.congr_deriv ?_
  field_simp
  ring

/-- s, t > 0 のとき，g は α = s²/(s² + t²) で値 (s² + t²)³ - 1 をとる。 -/
theorem g_alpha {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s ^ 6 / (s ^ 2 / (s ^ 2 + t ^ 2)) ^ 2 + t ^ 6 / (1 - s ^ 2 / (s ^ 2 + t ^ 2)) ^ 2 - 1 =
      (s ^ 2 + t ^ 2) ^ 3 - 1 := by
  have hst : s ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h : 1 - s ^ 2 / (s ^ 2 + t ^ 2) = t ^ 2 / (s ^ 2 + t ^ 2) := by
    field_simp
    ring
  rw [h]
  field_simp

/-- s, t > 0，0 < a < 1 のとき，g'(a) の符号は t²a と s²(1 - a) の大小で決まり，
g は 0 < a ≤ α で減少，α ≤ a < 1 で増加する（α = s²/(s² + t²)）ので，
g(a) ≥ g(α) = (s² + t²)³ - 1。 -/
theorem g_ge {a s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : a ∈ Ioo 0 1) :
    (s ^ 2 + t ^ 2) ^ 3 - 1 ≤ s ^ 6 / a ^ 2 + t ^ 6 / (1 - a) ^ 2 - 1 := by
  set g : ℝ → ℝ := fun a ↦ s ^ 6 / a ^ 2 + t ^ 6 / (1 - a) ^ 2 - 1 with hg
  set g' : ℝ → ℝ :=
    fun a ↦ 2 * ((t ^ 2 * a) ^ 3 - (s ^ 2 * (1 - a)) ^ 3) / (a ^ 3 * (1 - a) ^ 3) with hg'
  set α := s ^ 2 / (s ^ 2 + t ^ 2) with hα
  have hS : 0 < s ^ 2 + t ^ 2 := by positivity
  have hα₀ : 0 < α := by positivity
  have hα₁ : α < 1 := by
    rw [hα, div_lt_one hS]
    nlinarith
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt g (g' x) x :=
    hasDerivAt_g s t hx.1.ne' (by linarith [hx.2])
  have hcont : ContinuousOn g (Ioo 0 1) := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  -- t²x - s²(1 - x) = (s² + t²)x - s² の符号は x と α の大小で決まる
  have hlt {x : ℝ} : x < α ↔ t ^ 2 * x < s ^ 2 * (1 - x) := by
    rw [hα, lt_div_iff₀ hS]
    constructor <;> intro h <;> linarith
  rw [← g_alpha hs ht]
  change g α ≤ g a
  rcases le_total a α with h | h
  · have hanti : AntitoneOn g (Ioc 0 α) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _) (f' := g')
        (hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hα₁⟩) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Ioc] at hx
        exact (hd x ⟨hx.1, hx.2.trans hα₁⟩).hasDerivWithinAt
      · rw [interior_Ioc] at hx
        have hx₀ := hx.1
        have hx₁ : 0 < 1 - x := by linarith [hx.2]
        have h3 : (t ^ 2 * x) ^ 3 ≤ (s ^ 2 * (1 - x)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (hlt.1 hx.2).le 3
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact hanti ⟨ha.1, h⟩ ⟨hα₀, le_rfl⟩ h
  · have hmono : MonotoneOn g (Ico α 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) (f' := g')
        (hcont.mono fun x hx ↦ ⟨hα₀.trans_le hx.1, hx.2⟩) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Ico] at hx
        exact (hd x ⟨hα₀.trans hx.1, hx.2⟩).hasDerivWithinAt
      · rw [interior_Ico] at hx
        have hx₀ : 0 < x := hα₀.trans hx.1
        have hx₁ : 0 < 1 - x := by linarith [hx.2]
        have h3 : (s ^ 2 * (1 - x)) ^ 3 ≤ (t ^ 2 * x) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (not_lt.1 (mt hlt.2 (not_lt.2 hx.1.le))) 3
        exact div_nonneg (by linarith) (by positivity)
    exact hmono ⟨le_rfl, hα₁⟩ ⟨h, ha.2⟩ h

/-- s, t > 0，s² + t² ≤ 1 のとき，g(a) = 0 は 0 < a < 1 に解をもつ（a = s³ で
g(s³) = t⁶/(1 - s³)² ≥ 0，最小値 g(α) = (s² + t²)³ - 1 ≤ 0 で，s³ ≤ s² ≤ α なので，
s³ ≤ a ≤ α で中間値の定理による）。 -/
theorem exists_g_eq_zero {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ^ 2 + t ^ 2 ≤ 1) :
    ∃ a ∈ Ioo 0 1, s ^ 6 / a ^ 2 + t ^ 6 / (1 - a) ^ 2 - 1 = 0 := by
  set α := s ^ 2 / (s ^ 2 + t ^ 2) with hα
  have hS : 0 < s ^ 2 + t ^ 2 := by positivity
  have hs₁ : s < 1 := by nlinarith
  have hα₁ : α < 1 := by
    rw [hα, div_lt_one hS]
    nlinarith
  have hle : s ^ 3 ≤ α := by
    have h₁ : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs.le hs₁.le (by norm_num)
    have h₂ : s ^ 2 ≤ α := by
      rw [hα, le_div_iff₀ hS]
      nlinarith
    exact h₁.trans h₂
  have hs3 : 0 < s ^ 3 := by positivity
  have hcont : ContinuousOn (fun a : ℝ ↦ s ^ 6 / a ^ 2 + t ^ 6 / (1 - a) ^ 2 - 1)
      (Icc (s ^ 3) α) := fun x hx ↦
    (hasDerivAt_g s t (hs3.trans_le hx.1).ne' (by linarith [hx.2])).continuousAt.continuousWithinAt
  have h₃ : 0 ≤ s ^ 6 / (s ^ 3) ^ 2 + t ^ 6 / (1 - s ^ 3) ^ 2 - 1 := by
    have : s ^ 6 / (s ^ 3) ^ 2 = 1 := by
      rw [div_eq_one_iff_eq (by positivity)]
      ring
    rw [this]
    have : 0 ≤ t ^ 6 / (1 - s ^ 3) ^ 2 := by positivity
    linarith
  have hα' : s ^ 6 / α ^ 2 + t ^ 6 / (1 - α) ^ 2 - 1 ≤ 0 := by
    rw [hα, g_alpha hs ht, sub_nonpos]
    exact pow_le_one₀ hS.le hst
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc' hle hcont ⟨hα', h₃⟩
  exact ⟨a, ⟨hs3.trans_le ha.1, ha.2.trans_lt hα₁⟩, h⟩

/-- y 軸上の点：(0, y) ∈ D ⟺ |y| ≤ 1（C_0 は x = 0，-1 ≤ y ≤ 1 の線分，C_1 は y = 0 の点しか
通らず，0 < a < 1 の C_a 上では y² = (1 - a)²）。 -/
theorem mem_D_y_axis_iff {y : ℝ} : (0, y) ∈ D ↔ |y| ≤ 1 := by
  simp only [D, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ⟨ha₀, ha₁⟩, h⟩
    rcases ha₀.eq_or_lt with rfl | ha₀
    · exact abs_le.2 (mem_C_zero.1 h).2
    rcases ha₁.eq_or_lt with rfl | ha₁
    · rw [(mem_C_one.1 h).1, abs_zero]
      exact zero_le_one
    · rw [mem_C_of_mem_Ioo ⟨ha₀, ha₁⟩, zero_pow two_ne_zero, zero_div, zero_add,
        div_eq_one_iff_eq (pow_ne_zero 2 (by linarith))] at h
      exact (sq_le_one_iff_abs_le_one y).1 (by nlinarith)
  · intro h
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, mem_C_zero.2 ⟨rfl, abs_le.1 h⟩⟩

/-- x 軸上の点：(x, 0) ∈ D ⟺ |x| ≤ 1（C_1 は y = 0，-1 ≤ x ≤ 1 の線分で，D の点は
-1 ≤ x ≤ 1 にある）。 -/
theorem mem_D_x_axis_iff {x : ℝ} : (x, 0) ∈ D ↔ |x| ≤ 1 := by
  refine ⟨fun h ↦ abs_le.2 (fst_mem_Icc_of_mem_D h), fun h ↦ ?_⟩
  simp only [D, mem_iUnion, exists_prop]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, mem_C_one.2 ⟨rfl, abs_le.1 h⟩⟩

/-- x ≠ 0，y ≠ 0 の点（|x| = s³，|y| = t³，s, t > 0）：(x, y) ∈ D ⟺ s² + t² ≤ 1（C_0，C_1 は
通らないので，g(a) = 0 が 0 < a < 1 に解をもつ条件で，g の最小値 (s² + t²)³ - 1 が 0 以下と
なること）。 -/
theorem mem_D_iff_of_pos {x y s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx : |x| = s ^ 3)
    (hy : |y| = t ^ 3) : (x, y) ∈ D ↔ s ^ 2 + t ^ 2 ≤ 1 := by
  have hx0 : x ≠ 0 := abs_pos.1 (by rw [hx]; positivity)
  have hy0 : y ≠ 0 := abs_pos.1 (by rw [hy]; positivity)
  simp only [D, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ⟨ha₀, ha₁⟩, h⟩
    rcases ha₀.eq_or_lt with rfl | ha₀
    · exact absurd (mem_C_zero.1 h).1 hx0
    rcases ha₁.eq_or_lt with rfl | ha₁
    · exact absurd (mem_C_one.1 h).1 hy0
    have hg := (mem_C_iff ⟨ha₀, ha₁⟩ hx hy).1 h
    have := g_ge hs ht ⟨ha₀, ha₁⟩
    exact (pow_le_one_iff_of_nonneg (by positivity) three_ne_zero).1 (by linarith)
  · intro hst
    obtain ⟨a, ha, hg⟩ := exists_g_eq_zero hs ht hst
    exact ⟨a, ⟨ha.1.le, ha.2.le⟩, (mem_C_iff ha hx hy).2 hg⟩

/-- |x| = s³，|y| = t³（s, t ≥ 0）のとき，(x, y) ∈ D ⟺ s² + t² ≤ 1（x = 0 または y = 0 の点は
`mem_D_y_axis_iff`・`mem_D_x_axis_iff` で，それ以外は `mem_D_iff_of_pos` で確かめる）。 -/
theorem mem_D_iff {x y s t : ℝ} (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) (hx : |x| = s ^ 3)
    (hy : |y| = t ^ 3) : (x, y) ∈ D ↔ s ^ 2 + t ^ 2 ≤ 1 := by
  rcases hs₀.eq_or_lt with rfl | hs
  · obtain rfl : x = 0 := by simpa using hx
    rw [mem_D_y_axis_iff, hy, pow_le_one_iff_of_nonneg ht₀ three_ne_zero, zero_pow two_ne_zero,
      zero_add, pow_le_one_iff_of_nonneg ht₀ two_ne_zero]
  rcases ht₀.eq_or_lt with rfl | ht
  · obtain rfl : y = 0 := by simpa using hy
    rw [mem_D_x_axis_iff, hx, pow_le_one_iff_of_nonneg hs₀ three_ne_zero, zero_pow two_ne_zero,
      add_zero, pow_le_one_iff_of_nonneg hs₀ two_ne_zero]
  exact mem_D_iff_of_pos hs ht hx hy

/-- (1) 別解（点を固定して a の方程式を調べる）：-1 ≤ x ≤ 1 のとき，点 (x, y) が D に含まれる
ような y の範囲は -(1 - |x|^{2/3})^{3/2} ≤ y ≤ (1 - |x|^{2/3})^{3/2}。 -/
theorem part1 (x y : ℝ) (hx : x ∈ Icc (-1) 1) :
    (x, y) ∈ D ↔
      y ∈ Icc (-(1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2))
        ((1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2)) := by
  set s := |x| ^ ((1 : ℝ) / 3) with hs
  set t := |y| ^ ((1 : ℝ) / 3) with ht
  have hs₀ : 0 ≤ s := rpow_nonneg (abs_nonneg x) _
  have ht₀ : 0 ≤ t := rpow_nonneg (abs_nonneg y) _
  have hs3 : |x| = s ^ 3 := by
    rw [hs, ← rpow_natCast, ← rpow_mul (abs_nonneg x)]
    norm_num
  have ht3 : |y| = t ^ 3 := by
    rw [ht, ← rpow_natCast, ← rpow_mul (abs_nonneg y)]
    norm_num
  have hs₁ : s ≤ 1 := by
    have : |x| ≤ 1 := abs_le.2 hx
    by_contra! h
    have := one_lt_pow₀ h (n := 3) (by norm_num)
    linarith
  have h23 : |x| ^ ((2 : ℝ) / 3) = s ^ 2 := by
    rw [hs, ← rpow_natCast, ← rpow_mul (abs_nonneg x)]
    norm_num
  have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have h32 : (t ^ 2) ^ ((3 : ℝ) / 2) = t ^ 3 := by
    rw [← Real.rpow_natCast_mul ht₀]
    norm_num
  rw [mem_D_iff hs₀ ht₀ hs3 ht3, h23, mem_Icc, ← abs_le, ht3, ← h32,
    rpow_le_rpow_iff (sq_nonneg t) h1 (by norm_num)]
  constructor <;> intro h <;> linarith

end Alt.FixPoint

namespace Alt.Symmetry

/-- θ = π/2 - t と置換すると ∫_0^{π/2} sin⁴θ cos²θ dθ = ∫_0^{π/2} cos⁴θ sin²θ dθ。 -/
theorem integral_sin_pow_four_mul_cos_sq_eq :
    ∫ t in (0 : ℝ)..π / 2, sin t ^ 4 * cos t ^ 2 =
      ∫ t in (0 : ℝ)..π / 2, cos t ^ 4 * sin t ^ 2 := by
  have h := intervalIntegral.integral_comp_sub_left (fun t ↦ sin t ^ 4 * cos t ^ 2)
    (a := 0) (b := π / 2) (π / 2)
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub, sub_self, sub_zero] at h
  exact h.symm

/-- sin⁴θ cos²θ + cos⁴θ sin²θ = sin²θ cos²θ(sin²θ + cos²θ) = sin²2θ/4 = (1 - cos 4θ)/8 なので，
∫_0^{π/2} (sin⁴θ cos²θ + cos⁴θ sin²θ) dθ = π/16。 -/
theorem integral_sin_pow_four_mul_cos_sq_add :
    ∫ t in (0 : ℝ)..π / 2, (sin t ^ 4 * cos t ^ 2 + cos t ^ 4 * sin t ^ 2) = π / 16 := by
  have h : (fun t ↦ sin t ^ 4 * cos t ^ 2 + cos t ^ 4 * sin t ^ 2) =
      fun t ↦ (1 - cos (4 * t)) / 8 := by
    funext t
    rw [show 4 * t = 2 * (2 * t) by ring, cos_two_mul, cos_sq' (2 * t), sin_two_mul]
    linear_combination (sin t ^ 2 * cos t ^ 2) * sin_sq_add_cos_sq t
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun t ↦ cos (4 * t)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_mul_left (fun t ↦ cos t) (by norm_num : (4 : ℝ) ≠ 0),
    integral_cos]
  have : sin (4 * (π / 2)) = 0 := by
    rw [show 4 * (π / 2) = (2 : ℕ) * π by push_cast; ring]
    exact sin_nat_mul_pi 2
  simp [this]
  ring

/-- (2) の補題の別証明（対称性）：∫_0^{π/2} sin⁴θ cos²θ dθ = π/32（θ = π/2 - t の置換で
∫_0^{π/2} cos⁴θ sin²θ dθ と等しく，2つの和は π/16）。 -/
theorem integral_sin_pow_four_mul_cos_sq :
    ∫ t in (0 : ℝ)..π / 2, sin t ^ 4 * cos t ^ 2 = π / 32 := by
  have h := integral_sin_pow_four_mul_cos_sq_add
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t ↦ sin t ^ 4 * cos t ^ 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ cos t ^ 4 * sin t ^ 2).intervalIntegrable _ _),
    ← integral_sin_pow_four_mul_cos_sq_eq] at h
  linarith

/-- x = cos³t と置換すると ∫_0^1 (1 - |x|^{2/3})^{3/2} dx = 3∫_0^{π/2} sin⁴t cos²t dt = 3π/32
（最後の積分に対称性による `Alt.Symmetry.integral_sin_pow_four_mul_cos_sq` を使う。置換は主証明の
`integral_astroid` と同じ）。 -/
theorem integral_astroid :
    ∫ x in (0 : ℝ)..1, (1 - |x| ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = 3 * π / 32 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := π / 2) (b := 0)
    (f := fun t ↦ cos t ^ 3) (f' := fun t ↦ -(3 * cos t ^ 2 * sin t))
    (fun t _ ↦ ((hasDerivAt_cos t).pow 3).congr_deriv (by ring)) (by fun_prop)
    continuous_astroid
  norm_num only [Function.comp_def, cos_pi_div_two, cos_zero] at hsub
  rw [intervalIntegral.integral_congr astroid_eqOn_max, ← hsub, intervalIntegral.integral_symm,
    ← intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_congr (g := fun t ↦ 3 * (sin t ^ 4 * cos t ^ 2)) fun t ht ↦ by
    rw [uIcc_of_le (by positivity)] at ht
    have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
    simp only
    rw [← astroid_eq_max ⟨by linarith [pow_nonneg hc 3], pow_le_one₀ hc (cos_le_one t)⟩,
      astroid_cos_cube ht]
    ring]
  rw [intervalIntegral.integral_const_mul, Alt.Symmetry.integral_sin_pow_four_mul_cos_sq]
  ring

/-- (2) 別解（対称性）：D の面積は 3π/8。 -/
theorem part2 : (volume D).toReal = 3 * π / 8 := by
  have hc := continuous_astroid
  have hD : D = {p : ℝ × ℝ | p.1 ∈ Icc (-1) 1 ∧
      p.2 ∈ Icc (-(max 0 (1 - |p.1| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
      ((max 0 (1 - |p.1| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))} := by
    rw [D_eq]
    ext ⟨x, y⟩
    constructor <;> rintro ⟨hx, hy⟩ <;> refine ⟨hx, ?_⟩
    · rwa [← astroid_eq_max hx]
    · rwa [astroid_eq_max hx]
  rw [hD]
  refine (NyushiMath.area_between (f := fun x ↦ -(max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
    (g := fun x ↦ (max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
    hc.measurable.neg hc.measurable (by norm_num) hc.neg.integrableOn_Icc hc.integrableOn_Icc
    fun x _ ↦ neg_le_self (rpow_nonneg (le_max_left _ _) _)).trans ?_
  simp_rw [sub_neg_eq_add, ← two_mul]
  rw [intervalIntegral.integral_const_mul,
    NyushiMath.integral_of_even (f := fun x ↦ (max 0 (1 - |x| ^ ((2 : ℝ) / 3))) ^ ((3 : ℝ) / 2))
      (fun x ↦ by rw [abs_neg]) (hc.intervalIntegrable 0 1),
    ← intervalIntegral.integral_congr astroid_eqOn_max, Alt.Symmetry.integral_astroid]
  ring

end Alt.Symmetry

end NyushiMath.Tohoku.Y2026.LateScience.Problem06
