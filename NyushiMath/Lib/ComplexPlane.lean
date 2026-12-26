module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Trigonometric

/-!
# 複素数平面

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 直線に関して対称な点：異なる2点 p, q を通る直線に関して z と対称な点は
  p + (q - p)/conj(q - p)·conj(z - p)。とくに，実軸に関して対称な点は共役 z̄，
  単位円上の2点 p, q を通る直線に関して対称な点は p + q - pq z̄。

直線は `line[ℝ, p, q]`，対称な点は `EuclideanGeometry.reflection` で書く。

- 三角形の面積：3点 A(α)，B(β)，C(γ) を頂点とする三角形の面積は ½|Im(conj(β - α)(γ - α))|。
  とくに，原点 O と A(α)，B(β) を頂点とする三角形の面積は ½|Im(ᾱβ)|。

三角形は頂点の凸包 `convexHull`，面積は `volume` で書く（`ℝ × ℝ` の `NyushiMath.area_triangle` を
複素数平面に移したもの）。

- 3点が一直線上にある条件：α ≠ β のとき，A(α)，B(β)，C(γ) が一直線上にある ⟺ (γ - α)/(β - α) が実数。
- 垂直の条件：β ≠ α，γ ≠ α のとき，∠BAC = π/2 ⟺ (γ - α)/(β - α) が純虚数。実部・虚部の式（内積が 0）も
  置く。
- 正三角形の条件：AB = BC = CA ⟺ γ - α = (cos(π/3) ± i sin(π/3))(β - α)（±π/3 の回転）。
- 直角二等辺三角形の条件：長さが等しく垂直 ⟺ ±π/2 の回転（v = ±iu）。∠BAC = π/2 かつ AB = AC
  ⟺ γ - α = ±i(β - α)。座標平面のベクトルの形は `NyushiMath/Lib/Coordinate.lean` に置く。

- 絶対値の成分表示 |z|² = x² + y²（z = x + yi）と，円の方程式 |z - c| = r ⟺ (x - a)² + (y - b)² = r²
  （c = a + bi，r ≥ 0。円の内部・周を含む円板も）。Mathlib にあるのは `Complex.normSq` を経由する形と，
  √ の形 `Complex.norm_eq_sqrt_sq_add_sq`。

一直線上にあることは `Collinear`，角は `EuclideanGeometry.angle`（∠）で書く。

- 極形式：複素数 z は z = |z|(cos θ + i sin θ)（α ≤ θ < α + 2π）と表せ，r > 0 と偏角の範囲
  α ≤ θ < α + 2π を決めると r(cos θ + i sin θ) の r と θ はただ一通り。|r(cos θ + i sin θ)| = r。
- ド・モアブルの定理：(r(cos θ + i sin θ))ⁿ = rⁿ(cos nθ + i sin nθ)（n は整数。n < 0 では r ≠ 0）。
- 極形式の逆数：1/(r(cos θ + i sin θ)) = (1/r)(cos θ - i sin θ)（r ≠ 0。ド・モアブルの定理で n = -1）。
- 1 の虚数立方根：ω = cos(2π/3) + i sin(2π/3) = e^{2πi/3} = (-1 + √3 i)/2。
- 円周上の点の個数：|z| = 1 で条件 P を満たす z の個数は，α ≤ θ < α + 2π で
  P(cos θ + i sin θ) を満たす θ の個数に等しい。

Mathlib の偏角 `Complex.arg` は -π < arg z ≤ π の範囲にとったもので，ほかの範囲での一意性は
実部・虚部をとって偏角の一意性 `NyushiMath.eq_of_cos_eq_of_sin_eq_Ico` から導く。ド・モアブルの定理は，
Mathlib には自然数乗で r = 1 の形 `Complex.cos_add_sin_mul_I_pow` しかない。極形式は `(r : ℂ) * (cos θ + sin θ * I)`
（`Real.cos`・`Real.sin` を複素数とみたもの）の形で書く。
-/

@[expose] public section

namespace NyushiMath

open ComplexConjugate MeasureTheory

/-- 直線に関して対称な点：異なる2点 p, q を通る直線に関して z と対称な点は
p + (q - p)/conj(q - p)·conj(z - p)。 -/
theorem reflection_line_eq {p q : ℂ} (hpq : p ≠ q) (z : ℂ) :
    EuclideanGeometry.reflection line[ℝ, p, q] z = p + (q - p) / conj (q - p) * conj (z - p) := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hd' : conj (q - p) ≠ 0 := (map_ne_zero _).mpr hd
  -- z から直線に下ろした垂線の足は p + Re((z - p)/(q - p)) (q - p)
  have hproj : (EuclideanGeometry.orthogonalProjection line[ℝ, p, q] z : ℂ) =
      AffineMap.lineMap p q ((z - p) / (q - p)).re := by
    rw [EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
    refine ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Complex.inner]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    rw [show z - (↑((z - p) / (q - p)).re * (q - p) + p) =
      (z - p) - ↑((z - p) / (q - p)).re * (q - p) by ring, show p - q = -(q - p) by ring]
    generalize z - p = v at *
    generalize q - p = d at *
    have hn : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
      rw [sq, sq, ← Complex.normSq_apply]; simpa using hd
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.div_re, Complex.sub_im, Complex.mul_im,
      Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
    field_simp
    ring
  rw [EuclideanGeometry.reflection_apply', hproj, AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul, Complex.re_eq_add_conj, map_div₀]
  field_simp
  ring

/-- 実軸に関して対称な点は共役：異なる2つの実数 s, t を通る直線（実軸）に関して z と対称な点は
z̄（`reflection_line_eq` で p, q が実数の場合）。 -/
theorem reflection_real_axis {s t : ℝ} (hst : s ≠ t) (z : ℂ) :
    EuclideanGeometry.reflection line[ℝ, (s : ℂ), (t : ℂ)] z = conj z := by
  have hd : ((t : ℂ) - s) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hst.symm)
  rw [reflection_line_eq (Complex.ofReal_injective.ne hst), map_sub, map_sub,
    Complex.conj_ofReal, Complex.conj_ofReal, div_self hd]
  ring

/-- 単位円上の異なる2点 p, q を通る直線に関して z と対称な点は p + q - pq z̄
（`reflection_line_eq` で |p| = |q| = 1 の場合）。 -/
theorem reflection_line_unit {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (z : ℂ) :
    EuclideanGeometry.reflection line[ℝ, p, q] z = p + q - p * q * conj z := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hcp : conj p = p⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hp]; simp
  have hcq : conj q = q⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hq]; simp
  have hd' : conj (q - p) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hpq.symm)
  have hu : (q - p) / conj (q - p) = -(p * q) := by
    rw [div_eq_iff hd', map_sub, hcp, hcq]
    field_simp
    ring
  rw [reflection_line_eq hpq, hu, map_sub, hcp]
  field_simp
  ring

/-- 複素数平面上の三角形の面積：3点 A(α)，B(β)，C(γ) を頂点とする三角形の面積は
½|Im(conj(β - α)(γ - α))|（`area_triangle` を複素数平面で書いた形）。 -/
theorem area_triangle_complex (α β γ : ℂ) :
    (volume (convexHull ℝ {α, β, γ})).toReal = |(conj (β - α) * (γ - α)).im| / 2 := by
  -- ℂ を ℝ × ℝ と同一視すると，凸包は頂点の像の凸包に移る
  have himg : (Complex.equivRealProdLm : ℂ →ₗ[ℝ] ℝ × ℝ) '' convexHull ℝ {α, β, γ} =
      convexHull ℝ {(α.re, α.im), (β.re, β.im), (γ.re, γ.im)} := by
    rw [LinearMap.image_convexHull]
    simp [Set.image_insert_eq]
  have hset : convexHull ℝ {α, β, γ} = Complex.measurableEquivRealProd ⁻¹'
      convexHull ℝ {(α.re, α.im), (β.re, β.im), (γ.re, γ.im)} := by
    rw [← himg]
    exact (Set.preimage_image_eq _ Complex.equivRealProdLm.injective).symm
  rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, area_triangle]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  congr 2
  ring

/-- 複素数平面上の三角形の面積：原点 O と2点 A(α)，B(β) を頂点とする三角形の面積は ½|Im(ᾱβ)|
（`area_triangle_complex` で1頂点が原点の場合）。 -/
theorem area_triangle_origin_complex (α β : ℂ) :
    (volume (convexHull ℝ {0, α, β})).toReal = |(conj α * β).im| / 2 := by
  simpa using area_triangle_complex 0 α β

/-- 3点が一直線上にある条件：α ≠ β のとき，3点 A(α)，B(β)，C(γ) が一直線上にあるのは
(γ - α)/(β - α) が実数のとき。 -/
theorem collinear_iff_im_div_eq_zero {α β γ : ℂ} (hαβ : α ≠ β) :
    Collinear ℝ {α, β, γ} ↔ ((γ - α) / (β - α)).im = 0 := by
  have hd : β - α ≠ 0 := sub_ne_zero.2 hαβ.symm
  constructor
  -- 一直線上にあれば，β - α = rv，γ - α = sv と表せて (γ - α)/(β - α) = s/r。
  · intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := α) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv β (by simp)
    obtain ⟨s, hs⟩ := hv γ (by simp)
    rw [vadd_eq_add, Complex.real_smul] at hr hs
    rw [hr, add_sub_cancel_right] at hd
    rw [hr, hs, add_sub_cancel_right, add_sub_cancel_right,
      mul_div_mul_right _ _ (right_ne_zero_of_mul hd), ← Complex.ofReal_div, Complex.ofReal_im]
  -- (γ - α)/(β - α) = t が実数なら，γ = α + t(β - α)。
  · intro h
    have ht : (γ - α) / (β - α) = (((γ - α) / (β - α)).re : ℂ) :=
      Complex.ext (by simp) (by simp [h])
    rw [collinear_iff_of_mem (p₀ := α) (by simp)]
    refine ⟨β - α, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨((p - α) / (β - α)).re, ?_⟩
      rw [vadd_eq_add, Complex.real_smul, ← ht, div_mul_cancel₀ _ hd, sub_add_cancel]

open EuclideanGeometry in
/-- 2直線が垂直に交わる条件：β ≠ α，γ ≠ α のとき，∠BAC = π/2（A(α)，B(β)，C(γ)）となるのは
(γ - α)/(β - α) が純虚数（実部が 0）のとき（cos∠BAC = Re(conj(β - α)(γ - α))/(|β - α||γ - α|)）。 -/
theorem angle_eq_pi_div_two_iff_re_div_eq_zero {α β γ : ℂ} (hβ : β ≠ α) (hγ : γ ≠ α) :
    ∠ β α γ = Real.pi / 2 ↔ ((γ - α) / (β - α)).re = 0 := by
  have hb : ‖β - α‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hβ)
  have hc : ‖γ - α‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hγ)
  have hcos : Real.cos (∠ β α γ) = (conj (β - α) * (γ - α)).re / (‖β - α‖ * ‖γ - α‖) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      Complex.inner, mul_comm]
  -- (γ - α)/(β - α) = conj(β - α)(γ - α)/|β - α|²
  have hdiv : ((γ - α) / (β - α)).re = (conj (β - α) * (γ - α)).re / Complex.normSq (β - α) := by
    rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- ∠BAC = π/2 ⟺ cos∠BAC = 0（0 ≤ ∠BAC ≤ π）
  have h0 : ∠ β α γ = Real.pi / 2 ↔ Real.cos (∠ β α γ) = 0 :=
    ⟨fun h ↦ by rw [h, Real.cos_pi_div_two], fun h ↦ Real.injOn_cos
      ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (h.trans Real.cos_pi_div_two.symm)⟩
  rw [h0, hcos, hdiv, div_eq_zero_iff, div_eq_zero_iff, or_iff_left (mul_ne_zero hb hc),
    or_iff_left (Complex.normSq_pos.2 (sub_ne_zero.2 hβ)).ne']

open EuclideanGeometry in
/-- 直角 ⟺ 内積が 0（実部・虚部の形）：∠ABC = π/2（A(α)，B(β)，C(γ)）となるのは，BA→·BC→ = 0 のとき。
`angle_eq_pi_div_two_iff_inner_eq_zero` で複素数平面の場合。 -/
theorem angle_eq_pi_div_two_iff_complex {α β γ : ℂ} :
    ∠ α β γ = Real.pi / 2 ↔
      (α.re - β.re) * (γ.re - β.re) + (α.im - β.im) * (γ.im - β.im) = 0 := by
  rw [angle_eq_pi_div_two_iff_inner_eq_zero, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  simp only [Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> linarith

open Complex in
/-- 複素数平面上の正三角形の条件：3点 A(α)，B(β)，C(γ) について AB = BC = CA となるのは，
γ - α が β - α を ±π/3 回転したもの，すなわち γ - α = (cos(π/3) ± i sin(π/3))(β - α) のとき
（z = (γ - α)/(β - α) とおくと |z| = |1 - z| = 1 となり，z = 1/2 ± (√3/2)i）。 -/
theorem equilateral_iff_rotation {α β γ : ℂ} :
    dist α β = dist β γ ∧ dist β γ = dist γ α ↔
      γ - α = (Real.cos (Real.pi / 3) + Real.sin (Real.pi / 3) * I) * (β - α) ∨
        γ - α = (Real.cos (Real.pi / 3) - Real.sin (Real.pi / 3) * I) * (β - α) := by
  -- u = β - α，w = γ - α とおくと，条件は |u| = |u - w| = |w|
  rw [dist_comm α β, Complex.dist_eq, Complex.dist_eq, Complex.dist_eq,
    show β - γ = (β - α) - (γ - α) by ring]
  generalize β - α = u
  generalize γ - α = w
  rcases eq_or_ne u 0 with rfl | hu
  · simp [eq_comm (a := (0 : ℝ))]
  -- z = w/u とおくと，条件は |1 - z| = |z| = 1
  obtain ⟨z, rfl⟩ : ∃ z, w = z * u := ⟨w / u, (div_mul_cancel₀ w hu).symm⟩
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have key : ‖u‖ = ‖(1 - z) * u‖ ∧ ‖(1 - z) * u‖ = ‖z * u‖ ↔ ‖1 - z‖ = 1 ∧ ‖z‖ = 1 := by
    rw [norm_mul, norm_mul]
    constructor
    · rintro ⟨h1, h2⟩
      have e1 : ‖1 - z‖ = 1 := (mul_right_cancel₀ hn (by rw [one_mul]; exact h1)).symm
      exact ⟨e1, e1 ▸ (mul_right_cancel₀ hn h2).symm⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, one_mul]
      exact ⟨rfl, rfl⟩
  rw [show u - z * u = (1 - z) * u by ring, key, mul_left_inj' hu, mul_left_inj' hu,
    Real.cos_pi_div_three, Real.sin_pi_div_three,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.ext_iff, Complex.ext_iff]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, add_re, ofReal_re, mul_re, I_re,
    mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_im, mul_im, zero_add, add_zero,
    sub_self]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  -- 2式の差から Re z = 1/2，よって (Im z)² = 3/4
  · rintro ⟨h1, h2⟩
    have hre : z.re = 1 / 2 := by linarith
    have him : z.im ^ 2 = (√3 / 2) ^ 2 := by rw [div_pow, h3]; nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
    · exact Or.inl ⟨hre, h⟩
    · exact Or.inr ⟨hre, h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> constructor <;> linear_combination h3 / 4

open Complex in
/-- 長さが等しく垂直 ⟺ ±90° の回転：|u| = |v| かつ u ⊥ v ⟺ v = iu または v = -iu。 -/
theorem norm_eq_and_inner_eq_zero_iff_complex {u v : ℂ} :
    ‖u‖ = ‖v‖ ∧ inner ℝ u v = 0 ↔ v = I * u ∨ v = -(I * u) := by
  have hi : inner ℝ u v = u.re * v.re + u.im * v.im := by
    rw [Complex.inner]
    simp
    ring
  rw [hi, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [Complex.ext_iff, mul_re, mul_im, neg_re, neg_im, I_re, I_im, zero_mul, one_mul,
    zero_sub, zero_add, neg_neg]
  constructor
  · rintro ⟨hn, h⟩
    -- |v - iu|²|v + iu|² = 0
    have h' : ((v.re + u.im) ^ 2 + (v.im - u.re) ^ 2) *
        ((v.re - u.im) ^ 2 + (v.im + u.re) ^ 2) = 0 := by
      linear_combination (u.re ^ 2 + u.im ^ 2 - v.re ^ 2 - v.im ^ 2) * hn +
        4 * (u.re * v.re + u.im * v.im) * h
    rcases mul_eq_zero.1 h' with h' | h'
    · left; constructor <;> nlinarith [sq_nonneg (v.re + u.im), sq_nonneg (v.im - u.re)]
    · right; constructor <;> nlinarith [sq_nonneg (v.re - u.im), sq_nonneg (v.im + u.re)]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> rw [h₁, h₂] <;> constructor <;> ring

open EuclideanGeometry in
/-- 直角二等辺三角形の条件：β ≠ α のとき，3点 A(α)，B(β)，C(γ) について ∠BAC = π/2 かつ AB = AC ⟺
γ - α = i(β - α) または γ - α = -i(β - α)（C は B を A のまわりに ±π/2 だけ回転した点）。
`norm_eq_and_inner_eq_zero_iff_complex` で u = β - α，v = γ - α の場合。 -/
theorem right_isosceles_iff {α β γ : ℂ} (_hβ : β ≠ α) :
    ∠ β α γ = Real.pi / 2 ∧ dist α β = dist α γ ↔
      γ - α = Complex.I * (β - α) ∨ γ - α = -(Complex.I * (β - α)) := by
  rw [← norm_eq_and_inner_eq_zero_iff_complex, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, dist_comm α, dist_comm α,
    dist_eq_norm, dist_eq_norm, and_comm]

section Polar

open Complex

/-- 極形式の絶対値：r ≥ 0 のとき |r(cos θ + i sin θ)| = r。 -/
theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * (Real.cos θ + Real.sin θ * I)‖ = r := by
  rw [norm_mul, ofReal_cos, ofReal_sin, ← exp_mul_I, norm_exp_ofReal_mul_I, norm_real,
    Real.norm_of_nonneg hr, mul_one]

/-- ド・モアブルの定理：(r(cos θ + i sin θ))ⁿ = rⁿ(cos nθ + i sin nθ)。 -/
theorem polar_pow (r θ : ℝ) (n : ℕ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * I)) ^ n =
      ((r ^ n : ℝ) : ℂ) * (Real.cos (n * θ) + Real.sin (n * θ) * I) := by
  rw [mul_pow, ofReal_cos, ofReal_sin, cos_add_sin_mul_I_pow]
  push_cast
  rfl

/-- ド・モアブルの定理（2乗）：(r(cos θ + i sin θ))² = r²(cos 2θ + i sin 2θ)。
`polar_pow` で n = 2 の場合。 -/
theorem polar_sq (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * I)) ^ 2 =
      ((r ^ 2 : ℝ) : ℂ) * (Real.cos (2 * θ) + Real.sin (2 * θ) * I) := by
  simpa using polar_pow r θ 2

/-- ド・モアブルの定理（整数乗）：r ≠ 0 のとき，整数 n について
(r(cos θ + i sin θ))ⁿ = rⁿ(cos nθ + i sin nθ)（n < 0 では rᵐ(cos mθ + i sin mθ)（m = -n）の逆数）。 -/
theorem polar_zpow {r : ℝ} (hr : r ≠ 0) (θ : ℝ) (n : ℤ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * I)) ^ n =
      ((r ^ n : ℝ) : ℂ) * (Real.cos (n * θ) + Real.sin (n * θ) * I) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, zpow_natCast, Int.cast_natCast]
    exact polar_pow r θ m
  · -- n = -m のとき，(r(cos θ + i sin θ))⁻ᵐ は rᵐ(cos mθ + i sin mθ) の逆数
    rw [zpow_neg, zpow_natCast, polar_pow, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast,
      neg_mul, Real.cos_neg, Real.sin_neg, ofReal_neg]
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : ((r ^ m : ℝ) : ℂ) * (((r ^ m)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, mul_inv_cancel₀ (pow_ne_zero m hr), ofReal_one]
    have h2 : ((Real.sin (m * θ) : ℝ) : ℂ) ^ 2 + ((Real.cos (m * θ) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (m * θ)
    linear_combination ((Real.cos (m * θ) : ℂ) ^ 2 + (Real.sin (m * θ) : ℂ) ^ 2) * h1 + h2 -
      ((r ^ m : ℝ) : ℂ) * (((r ^ m)⁻¹ : ℝ) : ℂ) * (Real.sin (m * θ) : ℂ) ^ 2 * I_sq

/-- ド・モアブルの定理（整数乗，絶対値 1）：整数 n について (cos θ + i sin θ)ⁿ = cos nθ + i sin nθ。
`polar_zpow` で r = 1 の場合。 -/
theorem cos_add_sin_mul_I_zpow (θ : ℝ) (n : ℤ) :
    ((Real.cos θ : ℂ) + Real.sin θ * I) ^ n = Real.cos (n * θ) + Real.sin (n * θ) * I := by
  simpa using polar_zpow one_ne_zero θ n

/-- 極形式の逆数：r ≠ 0 のとき 1/(r(cos θ + i sin θ)) = (1/r)(cos θ - i sin θ)。
`polar_zpow` で n = -1 の場合。 -/
theorem polar_inv {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * I))⁻¹ =
      ((r⁻¹ : ℝ) : ℂ) * (Real.cos θ - Real.sin θ * I) := by
  simpa [← sub_eq_add_neg] using polar_zpow hr θ (-1)

/-- 極形式の逆数（絶対値 1）：1/(cos θ + i sin θ) = cos θ - i sin θ。`polar_inv` で r = 1 の場合。 -/
theorem cos_add_sin_mul_I_inv (θ : ℝ) :
    ((Real.cos θ : ℂ) + Real.sin θ * I)⁻¹ = Real.cos θ - Real.sin θ * I := by
  simpa using polar_inv one_ne_zero θ

/-- 1 の虚数立方根 ω の極形式：cos(2π/3) + i sin(2π/3) = (-1 + √3 i)/2
（2π/3 の三角関数の値 `cos_two_pi_div_three`・`sin_two_pi_div_three` を代入する）。 -/
theorem cos_add_sin_mul_I_two_pi_div_three :
    (Real.cos (2 * Real.pi / 3) : ℂ) + Real.sin (2 * Real.pi / 3) * I = (-1 + √3 * I) / 2 := by
  rw [cos_two_pi_div_three, sin_two_pi_div_three]
  push_cast
  ring

/-- 1 の虚数立方根 ω の指数関数表示：e^{2πi/3} = (-1 + √3 i)/2
（`cos_add_sin_mul_I_two_pi_div_three` をオイラーの公式で書いた形）。 -/
theorem exp_two_pi_div_three_mul_I : exp (↑(2 * Real.pi / 3) * I) = (-1 + √3 * I) / 2 := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, cos_add_sin_mul_I_two_pi_div_three]

/-- 極形式の一意性：r, r' > 0，α ≤ θ, θ' < α + 2π で r(cos θ + i sin θ) = r'(cos θ' + i sin θ') なら
r = r'，θ = θ'。 -/
theorem polar_unique {α r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hθ₀ : α ≤ θ)
    (hθ : θ < α + 2 * Real.pi) (hθ₀' : α ≤ θ') (hθ' : θ' < α + 2 * Real.pi)
    (h : (r : ℂ) * (Real.cos θ + Real.sin θ * I) = r' * (Real.cos θ' + Real.sin θ' * I)) :
    r = r' ∧ θ = θ' := by
  have hrr : r = r' := by
    have := congrArg norm h
    rwa [norm_polar hr.le, norm_polar hr'.le] at this
  subst hrr
  refine ⟨rfl, ?_⟩
  -- 実部・虚部から cos θ = cos θ'，sin θ = sin θ'
  have h' := mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h
  have hc := congrArg re h'
  have hs := congrArg im h'
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hc hs
  exact eq_of_cos_eq_of_sin_eq_Ico ⟨hθ₀, hθ⟩ ⟨hθ₀', hθ'⟩ hc hs

/-- 極形式の一意性：r, r' > 0，0 ≤ θ, θ' < 2π で r(cos θ + i sin θ) = r'(cos θ' + i sin θ') なら
r = r'，θ = θ'。`polar_unique` で α = 0 の場合。 -/
theorem polar_unique_zero {r r' θ θ' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hθ₀ : 0 ≤ θ)
    (hθ : θ < 2 * Real.pi) (hθ₀' : 0 ≤ θ') (hθ' : θ' < 2 * Real.pi)
    (h : (r : ℂ) * (Real.cos θ + Real.sin θ * I) = r' * (Real.cos θ' + Real.sin θ' * I)) :
    r = r' ∧ θ = θ' :=
  polar_unique hr hr' hθ₀ (by linarith) hθ₀' (by linarith) h

/-- 極形式：複素数 z は，α ≤ θ < α + 2π を満たす θ を用いて z = |z|(cos θ + i sin θ) と表せる
（θ は偏角 arg z を 2π の整数倍ずらして α ≤ θ < α + 2π にとり直したもの）。 -/
theorem exists_eq_polar (z : ℂ) (α : ℝ) :
    ∃ θ, α ≤ θ ∧ θ < α + 2 * Real.pi ∧ z = (‖z‖ : ℂ) * (Real.cos θ + Real.sin θ * I) := by
  obtain ⟨h₁, h₂⟩ := toIcoMod_mem_Ico Real.two_pi_pos α (arg z)
  refine ⟨toIcoMod Real.two_pi_pos α (arg z), h₁, h₂, ?_⟩
  rw [toIcoMod, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi, ofReal_cos, ofReal_sin]
  exact (norm_mul_cos_add_sin_mul_I z).symm

/-- 極形式：複素数 z は，0 ≤ θ < 2π を満たす θ を用いて z = |z|(cos θ + i sin θ) と表せる。
`exists_eq_polar` で α = 0 の場合。 -/
theorem exists_eq_polar_zero (z : ℂ) :
    ∃ θ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ z = (‖z‖ : ℂ) * (Real.cos θ + Real.sin θ * I) := by
  simpa using exists_eq_polar z 0

/-- 円周上の点の個数：|z| = 1 で条件 P を満たす z の個数は，α ≤ θ < α + 2π で
P(cos θ + i sin θ) を満たす θ の個数に等しい（偏角を [α, α + 2π) にとると z と θ が一対一に
対応する）。 -/
theorem encard_norm_eq_one_eq_encard_Ico (P : ℂ → Prop) (α : ℝ) :
    {z : ℂ | ‖z‖ = 1 ∧ P z}.encard =
      {θ : ℝ | θ ∈ Set.Ico α (α + 2 * Real.pi) ∧
        P (Real.cos θ + Real.sin θ * I)}.encard := by
  have hinj : Set.InjOn (fun θ : ℝ ↦ (Real.cos θ + Real.sin θ * I : ℂ))
      (Set.Ico α (α + 2 * Real.pi)) := by
    intro a ha b hb h
    exact (polar_unique one_pos one_pos ha.1 ha.2 hb.1 hb.2 (by simpa using h)).2
  rw [← (hinj.mono (Set.sep_subset _ _)).encard_image]
  congr 1
  ext z
  constructor
  · rintro ⟨hz, hP⟩
    obtain ⟨θ, h₁, h₂, hθ⟩ := exists_eq_polar z α
    rw [hz, ofReal_one, one_mul] at hθ
    exact ⟨θ, ⟨⟨h₁, h₂⟩, hθ ▸ hP⟩, hθ.symm⟩
  · rintro ⟨θ, ⟨-, hP⟩, rfl⟩
    exact ⟨by simp, hP⟩

end Polar

/-! ### 絶対値の成分表示と円の方程式 -/

/-- 絶対値の成分表示：z = x + yi のとき |z|² = x² + y²。 -/
theorem norm_sq_eq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- 円の方程式：r ≥ 0 のとき，z = x + yi，c = a + bi について |z - c| = r ⟺ (x - a)² + (y - b)² = r²。 -/
theorem norm_sub_eq_iff_complex {z c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖z - c‖ = r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = r ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, norm_sq_eq_complex, Complex.sub_re, Complex.sub_im]

/-- 円の周と内部：r ≥ 0 のとき |z - c| ≤ r ⟺ (x - a)² + (y - b)² ≤ r²。`norm_sub_eq_iff_complex` と
対になる形。 -/
theorem norm_sub_le_iff_complex {z c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖z - c‖ ≤ r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 ≤ r ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_sq_eq_complex, Complex.sub_re, Complex.sub_im]

/-- 円の内部：r ≥ 0 のとき |z - c| < r ⟺ (x - a)² + (y - b)² < r²。`norm_sub_eq_iff_complex` と
対になる形。 -/
theorem norm_sub_lt_iff_complex {z c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖z - c‖ < r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 < r ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) hr, norm_sq_eq_complex, Complex.sub_re, Complex.sub_im]

/-- 原点を中心とする円の方程式：r ≥ 0 のとき |z| = r ⟺ x² + y² = r²。`norm_sub_eq_iff_complex` で
c = 0 の場合。 -/
theorem norm_eq_iff_complex {z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ‖z‖ = r ↔ z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
  simpa using norm_sub_eq_iff_complex (z := z) (c := 0) hr

end NyushiMath
