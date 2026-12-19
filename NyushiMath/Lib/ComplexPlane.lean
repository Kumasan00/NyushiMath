module

public import Mathlib
import NyushiMath.Lib.Triangle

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

end NyushiMath
