module

public import Mathlib
import NyushiMath.Lib.Angle

/-!
# 円周角と円に内接する四角形

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 円周角：円周上の3点 P，Q，R について，∠PQR は Q を含まない弧 PR の中心角の半分を π から
  引いたもの（Q を含む弧の中心角の半分）。
- 円に内接する四角形の対角の和は π。

円周上の点の並び（「この順に並ぶ」）は，中心から見た偏角（x 軸の正の向きから反時計回りに
測った角）a < b < c < d < a + 2π で表す。Mathlib には向き付きの角で mod π の形
（`EuclideanGeometry.Cospherical.two_zsmul_oangle_eq`）しかなく，向きのない角 `∠` の和が π に
なる形はない。
-/

@[expose] public section

namespace NyushiMath

open EuclideanGeometry Real

/-- 中心 O，半径 r の円周上の偏角 s の点 X の座標は (O₁ + r cos s, O₂ + r sin s)。 -/
theorem coord_of_sub_eq_smul {O X : EuclideanSpace ℝ (Fin 2)} {r s : ℝ}
    (hX : X - O = r • !₂[cos s, sin s]) : X 0 = O 0 + r * cos s ∧ X 1 = O 1 + r * sin s := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hX
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hX
  simp at h0 h1
  constructor <;> linarith

/-- 中心 O，半径 r の円周上の偏角 s，t の2点 X，Y について XY² = r²(2 - 2cos(s - t))。 -/
theorem dist_sq_of_sub_eq_smul {O X Y : EuclideanSpace ℝ (Fin 2)} {r s t : ℝ}
    (hX : X - O = r • !₂[cos s, sin s]) (hY : Y - O = r • !₂[cos t, sin t]) :
    dist X Y ^ 2 = r ^ 2 * (2 - 2 * cos (s - t)) := by
  obtain ⟨hX0, hX1⟩ := coord_of_sub_eq_smul hX
  obtain ⟨hY0, hY1⟩ := coord_of_sub_eq_smul hY
  rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, cos_sub, hX0, hX1, hY0, hY1]
  linear_combination r ^ 2 * sin_sq_add_cos_sq s + r ^ 2 * sin_sq_add_cos_sq t

/-- 円周角：中心 O，半径 r の円周上の点 P，Q，R の偏角 p，q，s が p < q < s < p + 2π をみたす
（P から反時計回りに Q，R の順に並ぶ）とき，∠PQR = π - (s - p)/2。
（s - p は Q を含まない弧 PR の中心角。） -/
theorem angle_eq_pi_sub_of_arg {O P Q R : EuclideanSpace ℝ (Fin 2)} {r p q s : ℝ} (hr : 0 < r)
    (hpq : p < q) (hqs : q < s) (hsp : s < p + 2 * π) (hP : P - O = r • !₂[cos p, sin p])
    (hQ : Q - O = r • !₂[cos q, sin q]) (hR : R - O = r • !₂[cos s, sin s]) :
    ∠ P Q R = π - (s - p) / 2 := by
  -- p = q - 2x，s = q + 2y（0 < x，0 < y，x + y < π）とおく。
  obtain ⟨x, rfl⟩ : ∃ x, p = q - 2 * x := ⟨(q - p) / 2, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, s = q + 2 * y := ⟨(s - q) / 2, by ring⟩
  have hx : 0 < sin x := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- QP = 2r sin x，QR = 2r sin y。
  have hQP : dist Q P = 2 * r * sin x := by
    rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, dist_sq_of_sub_eq_smul hQ hP,
      show q - (q - 2 * x) = 2 * x by ring, cos_two_mul]
    linear_combination -4 * r ^ 2 * sin_sq_add_cos_sq x
  have hQR : dist Q R = 2 * r * sin y := by
    rw [← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, dist_sq_of_sub_eq_smul hQ hR,
      show q - (q + 2 * y) = -(2 * y) by ring, cos_neg, cos_two_mul]
    linear_combination -4 * r ^ 2 * sin_sq_add_cos_sq y
  -- QP · QR cos∠PQR = QP→ · QR→ = -4r² sin x sin y cos(x + y)。
  have hcos := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two Q P R
  obtain ⟨hP0, hP1⟩ := coord_of_sub_eq_smul hP
  obtain ⟨hQ0, hQ1⟩ := coord_of_sub_eq_smul hQ
  obtain ⟨hR0, hR1⟩ := coord_of_sub_eq_smul hR
  rw [hQP, hQR, hP0, hP1, hQ0, hQ1, hR0, hR1] at hcos
  have hinner : (O 0 + r * cos (q - 2 * x) - (O 0 + r * cos q)) *
        (O 0 + r * cos (q + 2 * y) - (O 0 + r * cos q)) +
      (O 1 + r * sin (q - 2 * x) - (O 1 + r * sin q)) *
        (O 1 + r * sin (q + 2 * y) - (O 1 + r * sin q)) =
      cos (π - (x + y)) * (2 * r * sin x * (2 * r * sin y)) := by
    rw [cos_pi_sub, cos_sub, sin_sub, cos_add q, sin_add q, cos_two_mul, sin_two_mul,
      cos_two_mul, sin_two_mul, cos_add x]
    linear_combination
      r ^ 2 * (4 * (1 - cos x ^ 2) * (1 - cos y ^ 2) - 4 * sin x * sin y * cos x * cos y) *
        sin_sq_add_cos_sq q + r ^ 2 * (-2 * sin y ^ 2 - 2 + 2 * cos y ^ 2) * sin_sq_add_cos_sq x +
      r ^ 2 * (-2 + 2 * cos x ^ 2 - 2 * sin x ^ 2) * sin_sq_add_cos_sq y
  have heq : cos (∠ P Q R) = cos (π - (x + y)) :=
    mul_right_cancel₀ (by positivity) (hcos.trans hinner)
  rw [show π - (q + 2 * y - (q - 2 * x)) / 2 = π - (x + y) by ring]
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by linarith, by linarith⟩ heq

/-- 円に内接する四角形の対角の和：中心 O，半径 r の円周上に反時計回りに A，B，C，D が並ぶ
（偏角 a < b < c < d < a + 2π）とき，∠ABC + ∠CDA = π。
`angle_eq_pi_sub_of_arg` を ∠ABC，∠CDA に使う。 -/
theorem angle_add_angle_eq_pi_of_arg {O A B C D : EuclideanSpace ℝ (Fin 2)} {r a b c d : ℝ}
    (hr : 0 < r) (hab : a < b) (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π)
    (hA : A - O = r • !₂[cos a, sin a]) (hB : B - O = r • !₂[cos b, sin b])
    (hC : C - O = r • !₂[cos c, sin c]) (hD : D - O = r • !₂[cos d, sin d]) :
    ∠ A B C + ∠ C D A = π := by
  -- A の偏角を a + 2π ととり直す。
  have hA' : A - O = r • !₂[cos (a + 2 * π), sin (a + 2 * π)] := by
    rw [cos_add_two_pi, sin_add_two_pi]
    exact hA
  rw [angle_eq_pi_sub_of_arg hr hab hbc (by linarith) hA hB hC,
    angle_eq_pi_sub_of_arg hr hcd hda (by linarith) hC hD hA']
  ring

end NyushiMath
