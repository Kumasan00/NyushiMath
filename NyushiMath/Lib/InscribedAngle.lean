module

public import Mathlib
import NyushiMath.Lib.Angle

/-!
# 円周角と円に内接する四角形・弦の長さ

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 円周角：円周上の3点 P，Q，R について，∠PQR は Q を含まない弧 PR の中心角の半分を π から
  引いたもの（Q を含む弧の中心角の半分）。
- 円に内接する四角形の対角の和は π。
- 弦の長さ：中心 O，半径 r の円周上の偏角 s，t の2点の距離は 2r|sin((s - t)/2)|
  （座標平面と複素数平面）。
- 直角三角形の外接円の中心は斜辺の中点：∠ACB = π/2 のとき，A，B，C から等距離にある点（A，B，C
  を含む平面上の点）は AB の中点で，その距離は AB/2（円周角の定理の逆と外接円の一意性）。

円周上の点の並び（「この順に並ぶ」）は，中心から見た偏角（x 軸の正の向きから反時計回りに
測った角）a < b < c < d < a + 2π で表す。Mathlib には向き付きの角で mod π の形
（`EuclideanGeometry.Cospherical.two_zsmul_oangle_eq`）しかなく，向きのない角 `∠` の和が π に
なる形はない。弦の長さは，Mathlib には複素数平面の単位円で一端が 1 の形
（`Complex.norm_exp_I_mul_ofReal_sub_one`）しかない。直角三角形の外接円は，Mathlib には直径の
両端からの向き（`EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter`）しかない。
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

/-- 弦の長さ：中心 O，半径 r ≥ 0 の円周上の偏角 s，t の2点 X，Y の距離は 2r|sin((s - t)/2)|。
`dist_sq_of_sub_eq_smul` と半角の公式 1 - cos(s - t) = 2sin²((s - t)/2) による。 -/
theorem dist_of_sub_eq_smul {O X Y : EuclideanSpace ℝ (Fin 2)} {r s t : ℝ} (hr : 0 ≤ r)
    (hX : X - O = r • !₂[cos s, sin s]) (hY : Y - O = r • !₂[cos t, sin t]) :
    dist X Y = 2 * r * |sin ((s - t) / 2)| := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_of_sub_eq_smul hX hY, mul_pow, mul_pow,
    sq_abs, show s - t = 2 * ((s - t) / 2) by ring, cos_two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  linear_combination -4 * r ^ 2 * sin_sq_add_cos_sq ((s - t) / 2)

/-- 弦の長さ（複素数平面）：中心 O，半径 r ≥ 0 の円周上の偏角 s，t の2点
X = O + r(cos s + i sin s)，Y = O + r(cos t + i sin t) の距離は 2r|sin((s - t)/2)|。
`dist_of_sub_eq_smul` を複素数平面で書いたもの。 -/
theorem dist_of_sub_eq_mul_complex {O X Y : ℂ} {r s t : ℝ} (hr : 0 ≤ r)
    (hX : X - O = r * (cos s + Complex.I * sin s)) (hY : Y - O = r * (cos t + Complex.I * sin t)) :
    dist X Y = 2 * r * |sin ((s - t) / 2)| := by
  -- cos x + i sin x = exp(ix) で，exp(is) - exp(it) = exp(it)(exp(i(s - t)) - 1)。
  have hexp (x : ℝ) : (cos x : ℂ) + Complex.I * sin x = Complex.exp (Complex.I * x) := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I, ← Complex.exp_mul_I,
      mul_comm]
  rw [dist_eq_norm, show X - Y = (X - O) - (Y - O) by abel, hX, hY, hexp, hexp,
    show (r : ℂ) * Complex.exp (Complex.I * s) - r * Complex.exp (Complex.I * t) =
      r * Complex.exp (Complex.I * t) * (Complex.exp (Complex.I * ↑(s - t)) - 1) by
      rw [mul_assoc, mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf,
    norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_real,
    Real.norm_of_nonneg hr, Complex.norm_exp, Real.norm_eq_abs, abs_mul, abs_two]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, mul_one]
  ring

/-- 直角三角形の外接円の中心は斜辺の中点（一般形）：A ≠ C，B ≠ C，∠ACB = π/2 のとき，A，B，C を
含む平面上の点 c で A，B，C からの距離がすべて r のものは，AB の中点で，r = AB/2。
C は AB を直径とする円の上にあり（円周角の定理の逆），A，B，C を通る円はただ1つだから。 -/
theorem center_eq_midpoint_of_angle_eq_pi_div_two {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {A B C c : P} {r : ℝ}
    (hc : c ∈ affineSpan ℝ {A, B, C}) (hAC : A ≠ C) (hBC : B ≠ C) (h : ∠ A C B = π / 2)
    (hA : dist A c = r) (hB : dist B c = r) (hC : dist C c = r) :
    c = midpoint ℝ A B ∧ r = dist A B / 2 := by
  -- 直角があるので A，B，C は一直線上にない。
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_not_collinear_set, Set.pair_comm B C,
      collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    rintro (h' | h' | h' | h')
    · exact hAC h'
    · exact hBC h'
    all_goals linarith [pi_pos]
  set T : Affine.Triangle ℝ P := ⟨![A, B, C], hind⟩
  have hspan : affineSpan ℝ (Set.range T.points) = affineSpan ℝ {A, B, C} := by
    simp only [T, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  -- c も AB の中点 M も，A，B，C から等距離にある平面 ABC 上の点なので，外心に一致する。
  have hc' := T.eq_circumcenter_of_dist_eq (hspan ▸ hc) (r := r)
    (fun i ↦ by fin_cases i <;> assumption)
  have hM : C ∈ Sphere.ofDiameter A B := Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.1 h
  have hd := Sphere.isDiameter_ofDiameter A B
  have hm := T.eq_circumcenter_of_dist_eq (p := midpoint ℝ A B) (r := dist A B / 2)
    (hspan ▸ affineSpan_mono ℝ (by simp [Set.insert_subset_iff])
      (AffineMap.lineMap_mem_affineSpan_pair _ _ _))
    (fun i ↦ by
      fin_cases i
      exacts [mem_sphere.1 hd.left_mem, mem_sphere.1 hd.right_mem, mem_sphere.1 hM])
  have hcm : c = midpoint ℝ A B := hc'.trans hm.symm
  exact ⟨hcm, by rw [← hA, hcm]; exact mem_sphere.1 hd.left_mem⟩

/-- 直角三角形の外接円の中心は斜辺の中点（平面）：平面（2次元の内積空間）で A ≠ C，B ≠ C，
∠ACB = π/2 のとき，A，B，C からの距離がすべて r である点 c（外接円の中心）は AB の中点で，
r = AB/2。逆も成り立つ。`center_eq_midpoint_of_angle_eq_pi_div_two` で平面の場合（平面全体が
A，B，C を含む平面になる）。 -/
theorem dist_eq_iff_of_angle_eq_pi_div_two {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (hV : Module.finrank ℝ V = 2)
    {A B C : P} (hAC : A ≠ C) (hBC : B ≠ C) (h : ∠ A C B = π / 2) (c : P) (r : ℝ) :
    (dist A c = r ∧ dist B c = r ∧ dist C c = r) ↔ c = midpoint ℝ A B ∧ r = dist A B / 2 := by
  have hd := Sphere.isDiameter_ofDiameter A B
  constructor
  · rintro ⟨hA, hB, hC⟩
    have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
    -- 平面では A，B，C を含む平面は平面全体。
    have hind : AffineIndependent ℝ ![A, B, C] := by
      rw [affineIndependent_iff_not_collinear_set, Set.pair_comm B C,
        collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
      rintro (h' | h' | h' | h')
      · exact hAC h'
      · exact hBC h'
      all_goals linarith [pi_pos]
    have htop : affineSpan ℝ {A, B, C} = ⊤ := by
      have := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hV])
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union] at this
      exact this
    exact center_eq_midpoint_of_angle_eq_pi_div_two (htop ▸ AffineSubspace.mem_top ℝ V c) hAC
      hBC h hA hB hC
  · rintro ⟨rfl, rfl⟩
    exact ⟨mem_sphere.1 hd.left_mem, mem_sphere.1 hd.right_mem,
      mem_sphere.1 (Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.1 h)⟩

end NyushiMath
