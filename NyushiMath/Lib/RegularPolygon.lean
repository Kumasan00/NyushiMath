module

public import Mathlib

/-!
# 円に内接する正多角形

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 円に内接する正 N 角形の存在：中心 O，半径 r の円と円周上の点 P に対し，P を頂点の1つとして
  円に内接する正 N 角形 V₀V₁…V_{N-1}（V₀ = P）が存在し，その1辺の長さは 2r sin(π/N)。

正 N 角形は，へこみのない N 角形（各辺を通る直線に関して，残りの頂点がすべて同じ側にある）で，
辺の長さがすべて等しく，内角の大きさがすべて等しいものとして書く。添字は mod N で考える。
平面は2次元の実内積空間 E（`EuclideanSpace ℝ (Fin 2)`，ℂ など）。
-/

@[expose] public section

namespace NyushiMath

open EuclideanGeometry Module Real RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- 0 ≤ θ ≤ 2π のとき，ベクトル x と，x を角 θ だけ回転したベクトルの差の大きさは 2‖x‖ sin(θ/2)
（弦の長さ）。 -/
theorem norm_sub_rotation (o : Orientation ℝ E (Fin 2)) (x : E) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 2 * π) : ‖x - o.rotation θ x‖ = 2 * ‖x‖ * sin (θ / 2) := by
  have hs : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), o.rotation_apply, Real.Angle.cos_coe,
    Real.Angle.sin_coe]
  have hJ : ‖o.rightAngleRotation x‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _
  have hxJ : ⟪x, o.rightAngleRotation x⟫ = 0 := by
    rw [real_inner_comm]; exact o.inner_rightAngleRotation_self x
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  rw [show x - (cos θ • x + sin θ • o.rightAngleRotation x) =
      (1 - cos θ) • x - sin θ • o.rightAngleRotation x by module,
    norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hxJ, hJ,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination (‖x‖ ^ 2) * (sin_sq_add_cos_sq θ) - 2 * ‖x‖ ^ 2 * hc -
    4 * ‖x‖ ^ 2 * sin_sq_add_cos_sq (θ / 2)

/-- 0 < θ < π，cos(α - θ/2) < cos(θ/2) のとき，O + x と，x を角 θ だけ回転した O + R_θ x を
通る直線に関して，O + R_α x は O と同じ側にある（円に内接する多角形の辺に関して，ほかの頂点は
中心と同じ側にある）。 -/
theorem sSameSide_rotation (o : Orientation ℝ E (Fin 2)) (O : E) {x : E} (hx : x ≠ 0)
    {θ α : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hα : cos (α - θ / 2) < cos (θ / 2)) :
    line[ℝ, O + x, O + o.rotation θ x].SSameSide (O + o.rotation α x) O := by
  set J := o.rightAngleRotation
  have hJ : ⟪J x, J x⟫ = ⟪x, x⟫ := o.inner_comp_rightAngleRotation x x
  have hxJ : ⟪J x, x⟫ = 0 := o.inner_rightAngleRotation_self x
  have hxx : 0 < ⟪x, x⟫ := real_inner_self_pos.2 hx
  obtain ⟨hθ0, hθπ⟩ := hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hch : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsh : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsθ : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
  have hcθ : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linear_combination this + 2 * sin_sq_add_cos_sq (θ / 2)
  have hrot : ∀ β : ℝ, o.rotation β x = cos β • x + sin β • J x := fun β ↦ by
    rw [o.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
  set t := 1 - cos α - (1 - cos θ) * sin α / sin θ with ht_def
  have ht : 0 < t := by
    have : t = (cos (θ / 2) - cos (α - θ / 2)) / cos (θ / 2) := by
      rw [ht_def, cos_sub, hcθ, hsθ]
      field_simp
      ring
    rw [this]
    exact div_pos (by linarith) hch
  have hO : O ∉ line[ℝ, O + x, O + o.rotation θ x] := by
    intro h
    have hmem : -x +ᵥ (O + x) ∈ line[ℝ, O + x, O + o.rotation θ x] := by
      convert h using 1
      simp [vadd_eq_add]
    obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.1 hmem
    rw [vsub_eq_sub, add_sub_add_left_eq_sub, hrot] at hr
    have h1 := congrArg (fun v ↦ ⟪J x, v⟫) hr
    simp only [inner_smul_right, inner_add_right, inner_sub_right, inner_neg_right, hJ, hxJ] at h1
    have hr0 : r = 0 := by
      have : r * (sin θ * ⟪x, x⟫) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (mul_pos hs hxx).ne'
    rw [hr0, zero_smul] at hr
    exact hx (neg_eq_zero.1 hr.symm)
  have key := AffineSubspace.sSameSide_smul_vsub_vadd_left hO
    (smul_vsub_vadd_mem_affineSpan_pair (1 / 2 : ℝ) (O + x) (O + o.rotation θ x))
    (smul_vsub_vadd_mem_affineSpan_pair (sin α / sin θ + t / 2) (O + x) (O + o.rotation θ x)) ht
  convert key using 1
  simp only [vsub_eq_sub, vadd_eq_add, hrot]
  have hs0 := hs.ne'
  match_scalars <;> rw [ht_def] <;> field_simp <;> ring

/-- 円に内接する正 N 角形の存在：N ≥ 3，中心 O，半径 r の円周上の点 P に対し，P を頂点の1つ
として円に内接する正 N 角形 V₀V₁…V_{N-1}（V₀ = P）が存在し，その1辺の長さは 2r sin(π/N)。
正 N 角形は，へこみのない N 角形（各辺を通る直線に関して，残りの頂点がすべて同じ側にある）で，
辺の長さがすべて等しく，内角の大きさがすべて等しいもの。添字は mod N で考える。 -/
theorem exists_regularPolygon (N : ℕ) [NeZero N] (hN : 3 ≤ N) (O P : E) {r : ℝ} (hr : 0 < r)
    (hP : dist P O = r) :
    ∃ V : Fin N → E, V 0 = P ∧ (∀ i, dist (V i) O = r) ∧
      (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
        line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
      (∀ i, dist (V i) (V (i + 1)) = 2 * r * sin (π / N)) ∧
      ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ 1
  let o : Orientation ℝ E (Fin 2) := (finBasisOfFinrankEq ℝ E Fact.out).orientation
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set θ : ℝ := 2 * π / N with hθ
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < π := by
    rw [hθ, div_lt_iff₀ hN0]; nlinarith [pi_pos]
  have hθ2 : θ / 2 = π / N := by rw [hθ]; ring
  let φ : Fin N → Real.Angle := fun k ↦ (((k : ℕ) : ℝ) * θ : ℝ)
  have hφadd : ∀ a b : Fin N, φ (a + b) = φ a + φ b := by
    intro a b
    simp only [φ, Fin.val_add, ← Real.Angle.coe_add]
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    have h := Nat.mod_add_div ((a : ℕ) + b) N
    generalize ((a : ℕ) + b) % N = k at h ⊢
    generalize ((a : ℕ) + b) / N = q at h
    refine ⟨-(q : ℤ), ?_⟩
    have h' : (k : ℝ) + N * (q : ℝ) = (a : ℕ) + (b : ℕ) := by exact_mod_cast h
    rw [hθ]
    push_cast
    field_simp
    linear_combination h'
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = θ := by
    simp only [φ, Fin.val_one', Nat.one_mod_eq_one.2 (by omega : N ≠ 1)]
    simp
  have hφn1 : φ (-1) = -θ := by
    have := hφadd (-1) 1
    rw [neg_add_cancel, hφ0, hφ1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  set e := P - O with he
  let V : Fin N → E := fun k ↦ O + o.rotation (φ k) e
  have hnorm : ∀ i, ‖o.rotation (φ i) e‖ = r := fun i ↦ by
    rw [LinearIsometryEquiv.norm_map, he, ← dist_eq_norm, hP]
  have hV : ∀ i k, V (i + k) = O + o.rotation (φ k) (o.rotation (φ i) e) := fun i k ↦ by
    simp only [V, hφadd, o.rotation_rotation, add_comm]
  have hVi : ∀ i, V i = O + o.rotation (φ i) e := fun i ↦ rfl
  have hV1 : ∀ i, V (i + 1) = O + o.rotation θ (o.rotation (φ i) e) := fun i ↦ by
    rw [hV, hφ1]
  have hVn1 : ∀ i, V (i - 1) = O + o.rotation (-θ : ℝ) (o.rotation (φ i) e) := fun i ↦ by
    rw [sub_eq_add_neg, hV, hφn1, Real.Angle.coe_neg]
  refine ⟨V, ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · simp [V, hφ0, he]
  · rw [hVi, dist_eq_norm, add_sub_cancel_left, hnorm]
  · -- 辺 VᵢVᵢ₊₁ を通る直線に関して，ほかの頂点はどれも中心 O と同じ側にある
    have hside : ∀ i j, j ≠ i → j ≠ i + 1 → line[ℝ, V i, V (i + 1)].SSameSide (V j) O := by
      intro i j hji hji1
      set m := j - i with hm
      have hj : j = i + m := by rw [hm]; abel
      have hm0 : (m : ℕ) ≠ 0 := fun h ↦ hji (by
        rw [hj, show m = 0 from Fin.ext (by simpa using h), add_zero])
      have hm1 : (m : ℕ) ≠ 1 := fun h ↦ hji1 (by
        rw [hj]; congr 1; ext
        rw [h, Fin.val_one', Nat.one_mod_eq_one.2 (by omega : N ≠ 1)])
      have hmN : ((m : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast m.isLt
      have hm2 : (2 : ℝ) ≤ (m : ℕ) := by exact_mod_cast (show 2 ≤ (m : ℕ) by omega)
      rw [hj, hV i m, hV1 i, show V i = O + o.rotation (φ 0) (o.rotation (φ i) e) by
        rw [← hV, add_zero], hφ0, o.rotation_zero, LinearIsometryEquiv.coe_refl, id]
      refine sSameSide_rotation o O ?_ ⟨hθ0, hθπ⟩ ?_
      · rw [← norm_pos_iff, hnorm]; exact hr
      · -- (2m - 1)π/N は π/N と 2π - π/N の間にある
        set h := π / N with hh
        have hh0 : 0 < h := by positivity
        have hNh : N * h = π := by rw [hh]; field_simp
        have hy : ((m : ℕ) : ℝ) * θ - θ / 2 = (2 * (m : ℕ) - 1) * h := by
          rw [hθ2, hθ, hh]; ring
        rw [hy, hθ2]
        have hy1 : h < (2 * (m : ℕ) - 1) * h := by nlinarith
        have hy2 : (2 * (m : ℕ) - 1) * h < 2 * π - h := by nlinarith
        rcases le_or_gt ((2 * (m : ℕ) - 1) * h) π with hyπ | hyπ
        · exact cos_lt_cos_of_nonneg_of_le_pi hh0.le hyπ hy1
        · rw [← cos_two_pi_sub]
          exact cos_lt_cos_of_nonneg_of_le_pi hh0.le (by linarith) (by linarith)
    intro i j k hji hji1 hki hki1
    exact (hside i j hji hji1).trans (hside i k hki hki1).symm
  · rw [hVi, hV1, dist_eq_norm, add_sub_add_left_eq_sub,
      norm_sub_rotation o _ hθ0.le (by linarith), hnorm, hθ2]
  · -- どの頂点の内角も，V₀ での内角を回転したもの
    have hangle : ∀ i, ∠ (V (i - 1)) (V i) (V (i + 1)) =
        InnerProductGeometry.angle (o.rotation (-θ : ℝ) e - e) (o.rotation θ e - e) := by
      intro i
      have hrot : ∀ β : Real.Angle, o.rotation β (o.rotation (φ i) e) - o.rotation (φ i) e =
          o.rotation (φ i) (o.rotation β e - e) := fun β ↦ by
        rw [(o.rotation (φ i)).map_sub (o.rotation β e) e, o.rotation_rotation,
          o.rotation_rotation, add_comm]
      rw [EuclideanGeometry.angle, hVn1, hVi, hV1, vsub_eq_sub, vsub_eq_sub,
        add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, hrot, hrot]
      exact (o.rotation (φ i)).toLinearIsometry.angle_map _ _
    intro i j
    rw [hangle, hangle]

end NyushiMath
