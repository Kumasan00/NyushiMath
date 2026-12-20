module

public import Mathlib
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

- 極形式：複素数 z は z = |z|(cos θ + i sin θ)（α ≤ θ < α + 2π）と表せ，r > 0 と偏角の範囲
  α ≤ θ < α + 2π を決めると r(cos θ + i sin θ) の r と θ はただ一通り。|r(cos θ + i sin θ)| = r。
- ド・モアブルの定理：(r(cos θ + i sin θ))ⁿ = rⁿ(cos nθ + i sin nθ)。
- 円周上の点の個数：|z| = 1 で条件 P を満たす z の個数は，α ≤ θ < α + 2π で
  P(cos θ + i sin θ) を満たす θ の個数に等しい。

Mathlib の偏角 `Complex.arg` は -π < arg z ≤ π の範囲にとったもので，ほかの範囲での一意性は
実部・虚部をとって偏角の一意性 `NyushiMath.eq_of_cos_eq_of_sin_eq_Ico` から導く。ド・モアブルの定理は
`Complex.cos_add_sin_mul_I_pow`（r = 1 の形）にある。極形式は `(r : ℂ) * (cos θ + sin θ * I)`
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

end NyushiMath
