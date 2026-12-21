module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 円に内接する正多角形

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 円に内接する正 N 角形の存在：中心 O，半径 r の円と円周上の点 P に対し，P を頂点の1つとして
  円に内接する正 N 角形 V₀V₁…V_{N-1}（V₀ = P）が存在し，その1辺の長さは 2r sin(π/N)。
- 正 N 角形の中心角：中心 O，半径 r の円に内接する正 N 角形で，∠Vᵢ₋₁OVᵢ = 2π/N。
  1辺の長さは 2r sin(π/N)（上の存在と逆向き）。
- 正 N 角形には外接円の中心がある：へこみがなく，辺の長さと内角の大きさがすべて等しい N 角形には，
  すべての頂点から等距離にある点（中心）があり，頂点は中心のまわりの角 2π/N の回転で次の頂点に
  移る。内角は (N - 2)π/N。
- 円に内接する正 N 角形の頂点は 1 の N 乗根の回転（複素数平面）：頂点 V₀，…，V_{N-1} が点 O から
  等距離にあれば，1 の原始 N 乗根 ω で Vₖ - O = ωᵏ(V₀ - O)。とくに単位円に内接するなら Vₖ = V₀ωᵏ。
- 1 の N 乗根による因数分解：ω が 1 の原始 N 乗根なら zᴺ - 1 = (z - 1)(z - ω)⋯(z - ω^{N-1})。
  Mathlib には多項式の等式 `X_pow_sub_C_eq_prod`・`IsPrimitiveRoot.X_pow_sub_one_eq_prod` はあるが，
  複素数 z での値の等式の形はない。
- 直線に関して同じ側にある2点では外積が同符号：座標平面の直線 AB に関して X，Y が同じ側にあれば
  (B - A) × (X - A) と (B - A) × (Y - A) の積は正，反対側にあれば負（へこみのない多角形の条件を
  座標の符号に直すのに使う）。

正 N 角形は，へこみのない N 角形（各辺を通る直線に関して，残りの頂点がすべて同じ側にある）で，
辺の長さがすべて等しく，内角の大きさがすべて等しいものとして書く。添字は mod N で考える。
平面は，存在は2次元の実内積空間 E（`EuclideanSpace ℝ (Fin 2)`，ℂ など），中心角・中心・内角と外積は
座標を使うので `EuclideanSpace ℝ (Fin 2)`，1 の N 乗根は複素数平面 ℂ。Mathlib に正多角形の定理はない。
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


/-! ### 直線に関して同じ側・反対側にある点と外積 -/

/-- 直線 AB（A ≠ B）に関して2点 X，Y が同じ側にある（どちらも直線上にない）なら，
外積 (B - A) × (X - A) と (B - A) × (Y - A) は同符号（積が正）。 -/
theorem cross_mul_cross_pos_of_sSameSide {A B X Y : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (h : line[ℝ, A, B].SSameSide X Y) :
    0 < ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) *
      ((B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0)) := by
  -- 直線上の点 p では外積は 0
  have hline : ∀ p ∈ line[ℝ, A, B],
      (B 0 - A 0) * (p 1 - A 1) - (B 1 - A 1) * (p 0 - A 0) = 0 := by
    intro p hp
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp
    simp [AffineMap.lineMap_apply]
    ring
  -- 外積が 0 の点は直線上にある
  have hoff : ∀ p, p ∉ line[ℝ, A, B] →
      (B 0 - A 0) * (p 1 - A 1) - (B 1 - A 1) * (p 0 - A 0) ≠ 0 := by
    intro p hp hc
    apply hp
    have hn : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      by_contra hc'
      apply hAB
      have h0 : B 0 - A 0 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      have h1 : B 1 - A 1 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      ext i
      fin_cases i <;> simp <;> linarith
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2
      ⟨((p 0 - A 0) * (B 0 - A 0) + (p 1 - A 1) * (B 1 - A 1)) /
        ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
      field_simp
      linear_combination (B 1 - A 1) * hc
    · simp [AffineMap.lineMap_apply]
      field_simp
      linear_combination -(B 0 - A 0) * hc
  have hX := hoff X h.left_notMem
  have hY := hoff Y h.right_notMem
  obtain ⟨p₁, hp₁, p₂, hp₂, hray⟩ := h.wSameSide
  have hl₁ := hline p₁ hp₁
  have hl₂ := hline p₂ hp₂
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
  · rw [vsub_eq_zero_iff_eq] at h0
    exact absurd (h0 ▸ hp₁) h.left_notMem
  · rw [vsub_eq_zero_iff_eq] at h0
    exact absurd (h0 ▸ hp₂) h.right_notMem
  · have e0 := congrArg (· 0) hr
    have e1 := congrArg (· 1) hr
    simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
    have heq : r₁ * ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) =
        r₂ * ((B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0)) := by
      linear_combination (B 0 - A 0) * e1 - (B 1 - A 1) * e0 + r₁ * hl₁ - r₂ * hl₂
    have : 0 < r₁ * (((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) *
        ((B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0))) := by
      rw [← mul_assoc, heq, mul_assoc, ← sq]
      exact mul_pos hr₂ (by positivity)
    exact pos_of_mul_pos_right this hr₁.le

/-- 直線 AB（A ≠ B）に関して2点 X，Y が反対側にある（どちらも直線上にない）なら，
外積 (B - A) × (X - A) と (B - A) × (Y - A) は異符号（積が負）。 -/
theorem cross_mul_cross_neg_of_sOppSide {A B X Y : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (h : line[ℝ, A, B].SOppSide X Y) :
    ((B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)) *
      ((B 0 - A 0) * (Y 1 - A 1) - (B 1 - A 1) * (Y 0 - A 0)) < 0 := by
  -- Y を A に関して対称に移した点 2A - Y は，直線 AB に関して X と同じ側にある
  have h' := h.trans (AffineSubspace.sOppSide_pointReflection (left_mem_affineSpan_pair ℝ A B)
    h.right_notMem)
  have := cross_mul_cross_pos_of_sSameSide hAB h'
  simp only [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply] at this
  linear_combination this

/-! ### 正多角形の中心角 -/

/-- 星形の正多角形は凸でない：0 ≤ γ ≤ π，Nγ = 2πm（m は自然数）とし，
h(k) = (cos γ - 1) sin kγ - sin γ (cos kγ - 1)（|V₀| = 1，Vₖ = V₀ を角 kγ 回転した点のとき，
辺 V₀V₁ と頂点 Vₖ の外積）とする。
2 ≤ k < N のすべての k で h(2)h(k) > 0（頂点 V₂，…，V_{N-1} が辺 V₀V₁ に関して同じ側）なら m = 1。 -/
theorem regularPolygon_eq_one_of_cross_pos {N m : ℕ} (hN : 3 ≤ N) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγπ : γ ≤ π)
    (hm : N * γ = 2 * π * m)
    (h : ∀ k : ℕ, 2 ≤ k → k < N →
      0 < ((cos γ - 1) * sin (2 * γ) - sin γ * (cos (2 * γ) - 1)) *
        ((cos γ - 1) * sin (k * γ) - sin γ * (cos (k * γ) - 1))) : m = 1 := by
  -- γ = 2a，x = 2c として (cos γ - 1) sin x - sin γ (cos x - 1) = 4 sin a sin c sin(c - a)
  have hcr : ∀ x, (cos γ - 1) * sin x - sin γ * (cos x - 1) =
      4 * sin (γ / 2) * sin (x / 2) * sin (x / 2 - γ / 2) := fun x ↦ by
    have key : ∀ a c : ℝ, (cos (2 * a) - 1) * sin (2 * c) - sin (2 * a) * (cos (2 * c) - 1) =
        4 * sin a * sin c * sin (c - a) := fun a c ↦ by
      rw [cos_two_mul, cos_two_mul, sin_two_mul, sin_two_mul, sin_sub]
      linear_combination (4 * sin c * cos c) * sin_sq_add_cos_sq a -
        (4 * sin a * cos a) * sin_sq_add_cos_sq c
    have := key (γ / 2) (x / 2)
    rwa [show 2 * (γ / 2) = γ by ring, show 2 * (x / 2) = x by ring] at this
  have hs2 : 0 ≤ sin (γ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  -- h(2) = 4 sin²(γ/2) sin γ ≥ 0 なので h(2) > 0，よってすべての k で h(k) > 0
  have h2nn : 0 ≤ (cos γ - 1) * sin (2 * γ) - sin γ * (cos (2 * γ) - 1) := by
    rw [hcr, show 2 * γ / 2 = γ by ring, show γ - γ / 2 = γ / 2 by ring]
    have := sin_nonneg_of_nonneg_of_le_pi hγ0 hγπ
    positivity
  have h22 := h 2 le_rfl (by omega)
  push_cast at h22
  have h2pos : 0 < (cos γ - 1) * sin (2 * γ) - sin γ * (cos (2 * γ) - 1) :=
    lt_of_le_of_ne h2nn fun h0 ↦ by rw [← h0, zero_mul] at h22; exact lt_irrefl _ h22
  have hpos : ∀ k : ℕ, 2 ≤ k → k < N →
      0 < (cos γ - 1) * sin (k * γ) - sin γ * (cos (k * γ) - 1) :=
    fun k hk hkN ↦ pos_of_mul_pos_right (h k hk hkN) h2pos.le
  -- m ≠ 0：m = 0 なら γ = 0 で h(2) = 0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : γ = 0 := by
      have := hm
      push_cast at this
      rcases mul_eq_zero.1 (this.trans (mul_zero _)) with h' | h'
      · linarith
      · exact h'
    rw [this] at h2pos
    simp at h2pos
  have hγ : 0 < γ := by
    rcases hγ0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hm
      have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      nlinarith [pi_pos]
  -- 2m ≤ N（γ ≤ π より）
  have h2m : 2 * m ≤ N := by
    have : (2 * m : ℝ) ≤ N := by nlinarith [pi_pos]
    exact_mod_cast this
  by_contra hm1
  have hm2 : 2 ≤ m := by omega
  -- q = ⌊N/m⌋，k = q + 1 とすると qγ ≤ 2π < (q + 1)γ
  set q := N / m
  have hq1 : q * m ≤ N := Nat.div_mul_le_self N m
  have hq2 : N < q * m + m := Nat.lt_div_mul_add (by omega)
  have hq0 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hq3 : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm2
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hqr1 : (q : ℝ) * γ ≤ 2 * π := by
    have : (q : ℝ) * m ≤ N := by exact_mod_cast hq1
    nlinarith
  have hqr2 : 2 * π < ((q : ℝ) + 1) * γ := by
    have : (N : ℝ) < q * m + m := by exact_mod_cast hq2
    nlinarith
  have hk := hpos (q + 1) (by omega) (by omega)
  push_cast at hk
  rw [hcr, show ((q : ℝ) + 1) * γ / 2 - γ / 2 = q * γ / 2 by ring] at hk
  -- sin((q + 1)γ/2) < 0，sin(qγ/2) ≥ 0 なので h(q + 1) ≤ 0
  have hsa : sin (((q : ℝ) + 1) * γ / 2) < 0 := by
    have := sin_pos_of_pos_of_lt_pi (x := ((q : ℝ) + 1) * γ / 2 - π) (by linarith)
      (by nlinarith [pi_pos])
    rw [sin_sub_pi] at this
    linarith
  have hsb : 0 ≤ sin (q * γ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have := mul_nonneg (mul_nonneg hs2 (neg_nonneg.2 hsa.le)) hsb
  nlinarith

open ComplexConjugate Fin.CommRing in
/-- 円に内接する正 N 角形の頂点を複素数 z₀，…，z_{N-1}（|zᵢ| = 1，中心が原点）で表す。
辺の長さが等しく，各辺を通る直線に関して残りの頂点が同じ側にある（外積の積が正）なら，
z_{i+1} \overline{zᵢ} の実部（∠zᵢOz_{i+1} の余弦）は cos(2π/N)。 -/
theorem regularPolygon_re_mul_conj_eq_cos {N : ℕ} [NeZero N] (hN : 3 ≤ N) (z : Fin N → ℂ)
    (hz : ∀ i, Complex.normSq (z i) = 1)
    (hs : ∀ i j, Complex.normSq (z (i + 1) - z i) = Complex.normSq (z (j + 1) - z j))
    (hc : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      0 < (conj (z (i + 1) - z i) * (z j - z i)).im * (conj (z (i + 1) - z i) * (z k - z i)).im)
    (i : Fin N) : (z (i + 1) * conj (z i)).re = cos (2 * π / N) := by
  have hne : ∀ a b : ℕ, a < N → b < N → a ≠ b → (a : Fin N) ≠ b := fun a b ha hb hab h ↦ hab (by
    have := congrArg Fin.val h
    rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
  have hN1 : (1 : Fin N) ≠ 0 := by
    simpa using hne 1 0 (by omega) (by omega) (by omega)
  have hN2 : (2 : Fin N) ≠ 0 := by
    simpa using hne 2 0 (by omega) (by omega) (by omega)
  have hzz : ∀ j, conj (z j) * z j = 1 := fun j ↦ by
    rw [← Complex.normSq_eq_conj_mul_self, hz]
    simp
  -- 隣り合う頂点は回転 w_j = z_{j+1} \overline{z_j} でうつりあう
  set w : Fin N → ℂ := fun j ↦ z (j + 1) * conj (z j)
  have hzw : ∀ j, z (j + 1) = w j * z j := fun j ↦ by
    simp only [w]
    rw [mul_assoc, hzz, mul_one]
  have hwn : ∀ j, Complex.normSq (w j) = 1 := fun j ↦ by
    simp [w, hz]
  have hwre : ∀ j, (w j).re = (w 0).re := fun j ↦ by
    have h1 := hs j 0
    rw [Complex.normSq_sub, Complex.normSq_sub, hz, hz, hz, hz] at h1
    simp only [w]
    linarith
  -- z_{j+2} ≠ z_j
  have hne2 : ∀ j, z (j + 1 + 1) ≠ z j := fun j h ↦ by
    have := hc (j + 1) j j (fun h' ↦ hN1 (by linear_combination -h'))
      (fun h' ↦ hN2 (by linear_combination -h')) (fun h' ↦ hN1 (by linear_combination -h'))
      (fun h' ↦ hN2 (by linear_combination -h'))
    rw [h, ← Complex.normSq_eq_conj_mul_self] at this
    simp at this
  -- w_{j+1} = w_j：そうでなければ w_{j+1} = \overline{w_j} で z_{j+2} = z_j となる
  have hsucc : ∀ j, w (j + 1) = w j := fun j ↦ by
    have hre : (w (j + 1)).re = (w j).re := by rw [hwre, hwre j]
    have him : (w (j + 1)).im ^ 2 = (w j).im ^ 2 := by
      have h1 := hwn (j + 1)
      have h2 := hwn j
      rw [Complex.normSq_apply] at h1 h2
      rw [hre] at h1
      linear_combination h1 - h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
    · exact Complex.ext hre h
    · exfalso
      apply hne2 j
      have hconj : w (j + 1) = conj (w j) := Complex.ext (by simp [hre]) (by simp [h])
      rw [hzw (j + 1), hzw j, hconj, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, hwn]
      simp
  have hconst : ∀ k : ℕ, w (k : Fin N) = w 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hsucc, ih]
  have hpow : ∀ k : ℕ, z (k : Fin N) = w 0 ^ k * z 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hzw, hconst, ih, pow_succ]; ring
  -- w₀ᴺ = 1
  have hz0 : z 0 ≠ 0 := fun h0 ↦ by simpa [h0] using hz 0
  have hwN : w 0 ^ N = 1 := by
    have := hpow N
    rw [Fin.natCast_self] at this
    exact mul_right_cancel₀ hz0 (this.symm.trans (one_mul _).symm)
  -- w₀ = e^{iβ}，Nβ = 2πn
  set β := Complex.arg (w 0)
  have hw0 : w 0 = Complex.exp (β * Complex.I) := by
    have h1 : ‖w 0‖ = 1 := by
      have := hwn 0
      rw [Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg (w 0)]
    have := Complex.norm_mul_exp_arg_mul_I (w 0)
    rw [h1] at this
    simpa using this.symm
  have hwk : ∀ k : ℕ, w 0 ^ k = Complex.exp ((k * β : ℝ) * Complex.I) := fun k ↦ by
    rw [hw0, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (N : ℝ) * β = 2 * π * n := by
    have := hwk N
    rw [hwN, eq_comm, Complex.exp_eq_one_iff] at this
    obtain ⟨n, hn⟩ := this
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  -- 辺 z₀z₁ と頂点 z_k の外積は h(β, k)
  have hcrossk : ∀ k : ℕ, (conj (z (0 + 1) - z 0) * (z k - z 0)).im =
      (cos β - 1) * sin (k * β) - sin β * (cos (k * β) - 1) := fun k ↦ by
    have h1 : z (0 + 1) = w 0 ^ 1 * z 0 := by rw [zero_add, ← Nat.cast_one, hpow]
    rw [h1, hpow, hwk, hwk, show conj (Complex.exp (((1 : ℕ) * β : ℝ) * Complex.I) * z 0 - z 0) *
        (Complex.exp ((k * β : ℝ) * Complex.I) * z 0 - z 0) =
      conj (Complex.exp (((1 : ℕ) * β : ℝ) * Complex.I) - 1) *
        (Complex.exp ((k * β : ℝ) * Complex.I) - 1) * (conj (z 0) * z 0) by
        simp only [map_sub, map_mul, map_one]; ring, hzz, mul_one]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    push_cast
    rw [one_mul]
    ring
  -- γ = |β| として，星形でないことから Nγ = 2π
  have hγm : (N : ℝ) * |β| = 2 * π * (n.natAbs : ℕ) := by
    have : (N : ℝ) * |β| = |N * β| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega))]
    rw [this, hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), Nat.cast_natAbs,
      Int.cast_abs]
  have hcross : ∀ k : ℕ, 2 ≤ k → k < N →
      0 < ((cos |β| - 1) * sin (2 * |β|) - sin |β| * (cos (2 * |β|) - 1)) *
        ((cos |β| - 1) * sin (k * |β|) - sin |β| * (cos (k * |β|) - 1)) := by
    intro k hk hkN
    have := hc 0 (2 : ℕ) k (by simpa using hne 2 0 (by omega) (by omega) (by omega))
      (by rw [zero_add]; simpa using hne 2 1 (by omega) (by omega) (by omega))
      (by simpa using hne k 0 hkN (by omega) (by omega))
      (by rw [zero_add]; simpa using hne k 1 hkN (by omega) (by omega))
    rw [hcrossk, hcrossk] at this
    push_cast at this
    rcases le_total 0 β with hβ0 | hβ0
    · rwa [abs_of_nonneg hβ0]
    · rw [abs_of_nonpos hβ0]
      simp only [mul_neg, cos_neg, sin_neg]
      linarith
  have h1 :=
    regularPolygon_eq_one_of_cross_pos hN (abs_nonneg β) (Complex.abs_arg_le_pi _) hγm hcross
  rw [h1] at hγm
  have hγ : |β| = 2 * π / N := by
    field_simp
    push_cast at hγm
    linarith
  change (w i).re = _
  rw [← hγ, hwre, hw0, Complex.exp_ofReal_mul_I_re, Real.cos_abs]

open ComplexConjugate Fin.CommRing in
/-- 正 N 角形の中心角：中心 O，半径 r の円に内接する正 N 角形 V₀V₁…V_{N-1}（N ≥ 3）で，隣り合う
2頂点 Vᵢ₋₁，Vᵢ と O のなす角 ∠Vᵢ₋₁OVᵢ は 2π/N。正 N 角形の条件は `exists_regularPolygon` の結論と
同じ形で書く（へこみがないことと辺の長さが等しいことだけを使い，内角が等しいことは使わない）。 -/
theorem angle_center_regularPolygon {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} {O : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hO : ∀ i, dist (V i) O = r)
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) (i : Fin N) :
    ∠ (V (i - 1)) O (V i) = 2 * π / N := by
  have hne : ∀ a b : ℕ, a < N → b < N → a ≠ b → (a : Fin N) ≠ b := fun a b ha hb hab h ↦ hab (by
    have := congrArg Fin.val h
    rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
  have hdist : ∀ X Y : EuclideanSpace ℝ (Fin 2), dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 :=
    fun X Y ↦ by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  -- 頂点 Vⱼ を複素数 zⱼ = (Vⱼ - O の x 成分)/r + (y 成分)/r · i（|zⱼ| = 1）で表す
  set z : Fin N → ℂ := fun j ↦ ⟨(V j 0 - O 0) / r, (V j 1 - O 1) / r⟩
  have hz : ∀ j, Complex.normSq (z j) = 1 := fun j ↦ by
    have := hdist (V j) O
    rw [hO] at this
    simp only [z, Complex.normSq_mk]
    field_simp
    linear_combination -this
  have hzs : ∀ a b, Complex.normSq (z (a + 1) - z a) = Complex.normSq (z (b + 1) - z b) :=
    fun a b ↦ by
      have h1 := hdist (V a) (V (a + 1))
      have h2 := hdist (V b) (V (b + 1))
      rw [hside a b] at h1
      simp only [z, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      field_simp
      linear_combination h2 - h1
  -- 辺の長さは 0 でない（0 なら V₁ = V₂ が辺 V₀V₁ を通る直線上にある）
  have hV01 : ∀ a, V a ≠ V (a + 1) := fun a h ↦ by
    have h2 : (2 : Fin N) ≠ 0 := by simpa using hne 2 0 (by omega) (by omega) (by omega)
    have h21 : (2 : Fin N) ≠ 0 + 1 := by
      rw [zero_add]; simpa using hne 2 1 (by omega) (by omega) (by omega)
    have hs := hconv 0 2 2 h2 h21 h2 h21
    have h12 : dist (V 1) (V 2) = 0 := by
      rw [show (2 : Fin N) = 1 + 1 by norm_num, hside 1 a, h, dist_self]
    rw [dist_eq_zero] at h12
    apply hs.left_notMem
    rw [← h12, zero_add]
    exact right_mem_affineSpan_pair ℝ _ _
  have hc : ∀ a b c, b ≠ a → b ≠ a + 1 → c ≠ a → c ≠ a + 1 →
      0 < (conj (z (a + 1) - z a) * (z b - z a)).im * (conj (z (a + 1) - z a) * (z c - z a)).im :=
    fun a b c h1 h2 h3 h4 ↦ by
      have := div_pos (cross_mul_cross_pos_of_sSameSide (hV01 a) (hconv a b c h1 h2 h3 h4))
        (pow_pos hr 4)
      simp only [z, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im]
      convert this using 1
      field_simp
      ring
  have hre := regularPolygon_re_mul_conj_eq_cos hN z hz hzs hc (i - 1)
  rw [sub_add_cancel] at hre
  -- cos ∠Vᵢ₋₁OVᵢ = (Vᵢ₋₁ - O)·(Vᵢ - O) = cos(2π/N)
  have hcos : cos (∠ (V (i - 1)) O (V i)) = cos (2 * π / N) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      ← dist_eq_norm, ← dist_eq_norm, hO, hO, inner_eq_fin_two, ← hre]
    simp only [z, Complex.mul_re, Complex.conj_re, Complex.conj_im, PiLp.sub_apply]
    field_simp
    ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  refine injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨by positivity, ?_⟩ hcos
  rw [div_le_iff₀ hN0]
  nlinarith [pi_pos]

/-- 正 N 角形の1辺の長さ：中心 O，半径 r の円に内接する正 N 角形（N ≥ 3）の1辺の長さは
2r sin(π/N)（`angle_center_regularPolygon` の中心角 2π/N と余弦定理から）。 -/
theorem dist_regularPolygon {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)} {O : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hO : ∀ i, dist (V i) O = r)
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) (i : Fin N) :
    dist (V i) (V (i + 1)) = 2 * r * sin (π / N) := by
  have hθ := angle_center_regularPolygon hN hr hO hconv hside (i + 1)
  rw [add_sub_cancel_right] at hθ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 ≤ sin (π / N) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega)))
  -- 余弦定理：ViVi₊₁² = r² + r² - 2r² cos(2π/N) = 4r² sin²(π/N)
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (V i) O (V (i + 1))
  rw [hθ, hO, hO, show 2 * π / N = 2 * (π / N) by ring,
    cos_two_mul, cos_sq'] at hlaw
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  linear_combination hlaw

open ComplexConjugate Fin.CommRing in
/-- 正 N 角形は中心のまわりの回転で移り合う：へこみがなく（各辺を通る直線に関して，残りの頂点が
すべて同じ側にある），辺の長さと内角の大きさがすべて等しい N 角形 V₀V₁…V_{N-1}（N ≥ 3）の頂点を
複素数 wᵢ（Vᵢ の座標 (x, y) を x + yi とみたもの）で表すと，|z| = 1，z の実部が cos(2π/N)，虚部が
0 でない z（角 ±2π/N の回転）と c ≠ w₀ があって wᵢ₊₁ - c = z(wᵢ - c)。正 N 角形の条件は
`exists_regularPolygon` の結論と同じ形で書く。

内角が等しいので隣り合う辺ベクトルの内積は一定，へこみがないので外積は同符号で，|辺|² が一定なので
外積も一定。よって辺ベクトルは一定の回転 z で次の辺ベクトルに移り，c は w₁ - c = z(w₀ - c) となる点
（回転の中心）。z の実部は中心角 ∠V₀OV₁ = 2π/N（`angle_center_regularPolygon`）の余弦。 -/
theorem exists_rotation_regularPolygon {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1)))
    (hangle : ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))) :
    ∃ z c : ℂ, ‖z‖ = 1 ∧ z.re = cos (2 * π / N) ∧ z.im ≠ 0 ∧ (⟨V 0 0, V 0 1⟩ : ℂ) ≠ c ∧
      ∀ i, (⟨V (i + 1) 0, V (i + 1) 1⟩ : ℂ) - c = z * (⟨V i 0, V i 1⟩ - c) := by
  have hne : ∀ a b : ℕ, a < N → b < N → a ≠ b → (a : Fin N) ≠ b := fun a b ha hb hab h ↦ hab (by
    have := congrArg Fin.val h
    rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
  have h1 : (1 : Fin N) ≠ 0 := by simpa using hne 1 0 (by omega) (by omega) (by omega)
  have h2 : (2 : Fin N) ≠ 0 := by simpa using hne 2 0 (by omega) (by omega) (by omega)
  have hdist : ∀ X Y : EuclideanSpace ℝ (Fin 2), dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 :=
    fun X Y ↦ by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  -- 辺の長さ s は 0 でない
  set s := dist (V 0) (V (0 + 1)) with hs
  have hsj : ∀ j, dist (V j) (V (j + 1)) = s := fun j ↦ hside j 0
  have hV01 : ∀ a, V a ≠ V (a + 1) := fun a h ↦ by
    have h21 : (2 : Fin N) ≠ 0 + 1 := by
      rw [zero_add]; simpa using hne 2 1 (by omega) (by omega) (by omega)
    have hs := hconv 0 2 2 h2 h21 h2 h21
    have h12 : dist (V 1) (V 2) = 0 := by
      rw [show (2 : Fin N) = 1 + 1 by norm_num, hside 1 a, h, dist_self]
    rw [dist_eq_zero] at h12
    apply hs.left_notMem
    rw [← h12, zero_add]
    exact right_mem_affineSpan_pair ℝ _ _
  have hs0 : s ≠ 0 := by rw [← hsj 0]; exact dist_ne_zero.2 (hV01 0)
  -- 頂点を複素数 wⱼ で表し，辺 eⱼ = wⱼ₊₁ - wⱼ，qⱼ = conj(eⱼ₋₁) eⱼ とおく
  set w : Fin N → ℂ := fun j ↦ ⟨V j 0, V j 1⟩ with hw
  set e : Fin N → ℂ := fun j ↦ w (j + 1) - w j with he
  set q : Fin N → ℂ := fun j ↦ conj (e (j - 1)) * e j with hq
  have hes : ∀ j, Complex.normSq (e j) = s ^ 2 := fun j ↦ by
    rw [← hsj j, dist_comm, hdist]
    simp [e, w, Complex.normSq_apply]
    ring
  -- qⱼ の実部は -s² cos(内角)：内角が等しいので一定
  have hre : ∀ j, (q j).re = -(s ^ 2 * cos (∠ (V (j - 1)) (V j) (V (j + 1)))) := fun j ↦ by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (V (j - 1) -ᵥ V j)
      (V (j + 1) -ᵥ V j)
    have hd1 : dist (V (j - 1)) (V j) = s := by
      have := hsj (j - 1)
      rwa [sub_add_cancel] at this
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm (V (j + 1)), hd1, hsj, vsub_eq_sub,
      vsub_eq_sub, inner_eq_fin_two] at h
    rw [EuclideanGeometry.angle]
    simp only [q, e, w, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, sub_add_cancel, PiLp.sub_apply] at h ⊢
    linear_combination h
  have hreq : ∀ j, (q j).re = (q 0).re := fun j ↦ by rw [hre, hre, hangle j 0]
  have hnq : ∀ j, (q j).re ^ 2 + (q j).im ^ 2 = s ^ 4 := fun j ↦ by
    have : Complex.normSq (q j) = s ^ 2 * s ^ 2 := by
      simp only [q, Complex.normSq_mul, Complex.normSq_conj, hes]
    rw [Complex.normSq_apply] at this
    linear_combination this
  -- へこみがないので，qⱼ の虚部（隣り合う辺の外積）は同符号
  have hpos : ∀ j, 0 < (q j).im * (q (j + 1)).im := fun j ↦ by
    have hj1 : j - 1 ≠ j := fun h ↦ h1 (by linear_combination -h)
    have hj2 : j - 1 ≠ j + 1 := fun h ↦ h2 (by linear_combination -h)
    have hj3 : j + 2 ≠ j := fun h ↦ h2 (by linear_combination h)
    have hj4 : j + 2 ≠ j + 1 := fun h ↦ h1 (by linear_combination h)
    have h := cross_mul_cross_pos_of_sSameSide (hV01 j) (hconv j (j - 1) (j + 2) hj1 hj2 hj3 hj4)
    rw [show j + 2 = j + 1 + 1 by ring] at h
    refine h.trans_eq ?_
    simp only [q, e, w, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, sub_add_cancel, add_sub_cancel_right]
    ring
  -- 実部が一定で |qⱼ| = s² なので，虚部も一定
  have hstep : ∀ j, q (j + 1) = q j := fun j ↦ by
    have a := hnq (j + 1)
    have b := hnq j
    rw [hreq] at a b
    have hp := hpos j
    have him : (q (j + 1)).im = (q j).im := by
      have : ((q (j + 1)).im - (q j).im) * ((q (j + 1)).im + (q j).im) = 0 := by
        linear_combination a - b
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · nlinarith
    exact Complex.ext ((hreq (j + 1)).trans (hreq j).symm) him
  have hconst : ∀ n : ℕ, q n = q 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  have hq0 : ∀ j, q j = q 0 := fun j ↦ by rw [← Fin.cast_val_eq_self j, hconst]
  -- 辺は z = q₀/s² 倍（回転）で次の辺に移る
  have hs2 : ((s ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hs0
  set z : ℂ := q 0 / ((s ^ 2 : ℝ) : ℂ) with hz
  have hrot : ∀ j, e j = z * e (j - 1) := fun j ↦ by
    have h := Complex.mul_conj (e (j - 1))
    rw [hes] at h
    rw [hz, ← hq0 j]
    field_simp
    simp only [q]
    linear_combination (-(e j)) * h
  have hnz : ‖q 0‖ = s ^ 2 := by
    have : ‖q 0‖ ^ 2 = (s ^ 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      linear_combination hnq 0
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  have hz1 : ‖z‖ = 1 := by
    rw [hz, norm_div, hnz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_self (pow_ne_zero 2 hs0)]
  have hzim : z.im ≠ 0 := by
    rw [hz, Complex.div_ofReal_im]
    have := hpos 0
    exact div_ne_zero (fun h ↦ by rw [h, zero_mul] at this; exact lt_irrefl 0 this)
      (pow_ne_zero 2 hs0)
  -- 中心 c：w₁ - c = z(w₀ - c) となる点
  have hz1' : 1 - z ≠ 0 := fun h ↦ hzim (by rw [← sub_eq_zero.1 h, Complex.one_im])
  set c : ℂ := (w 1 - z * w 0) / (1 - z) with hc
  have hcenter : ∀ n : ℕ, w ((n : Fin N) + 1) - c = z * (w n - c) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, hc]
      field_simp
      ring
    | succ n ih =>
      rw [Nat.cast_succ]
      have h := hrot ((n : Fin N) + 1)
      simp only [e, add_sub_cancel_right] at h
      linear_combination h + ih
  have hrot' : ∀ i, w (i + 1) - c = z * (w i - c) := fun i ↦ by
    rw [← Fin.cast_val_eq_self i]
    exact hcenter i
  -- w₀ = c なら w₁ - c = z(w₀ - c) = 0 で V₀ = V₁
  have hc0 : w 0 ≠ c := fun h0 ↦ hV01 0 (by
    have h := hcenter 0
    rw [Nat.cast_zero, zero_add, sub_eq_zero.2 h0, mul_zero, sub_eq_zero, ← h0] at h
    have e0 := congrArg Complex.re h
    have e1 := congrArg Complex.im h
    rw [zero_add]
    ext k
    fin_cases k
    · exact e0.symm
    · exact e1.symm)
  -- 回転角は 2π/N：頂点は中心 O（座標 c）から等距離 r = |w₀ - c| > 0 にあり，
  -- 中心角 ∠V₀OV₁ = 2π/N（`angle_center_regularPolygon`）の余弦が z の実部
  set O : EuclideanSpace ℝ (Fin 2) := !₂[c.re, c.im] with hO
  have hcO : c = ⟨O 0, O 1⟩ := by simp [O]
  have hinnerC : ∀ A B C : EuclideanSpace ℝ (Fin 2),
      ⟪A -ᵥ B, C -ᵥ B⟫ = (conj ((⟨A 0, A 1⟩ : ℂ) - ⟨B 0, B 1⟩) * (⟨C 0, C 1⟩ - ⟨B 0, B 1⟩)).re :=
    fun A B C ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
      ring
  have hnorm : ∀ A B : EuclideanSpace ℝ (Fin 2), ‖A -ᵥ B‖ = ‖(⟨A 0, A 1⟩ : ℂ) - ⟨B 0, B 1⟩‖ :=
    fun A B ↦ by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [← dist_eq_norm_vsub, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
  have hreC : ∀ x : ℂ, (conj x * (z * x)).re = z.re * ‖x‖ ^ 2 := fun x ↦ by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hn : ∀ n : ℕ, ‖w n - c‖ = ‖w 0 - c‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hrot', norm_mul, hz1, one_mul, ih]
  have hr : 0 < ‖w 0 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc0)
  have hdO : ∀ j, dist (V j) O = ‖w 0 - c‖ := fun j ↦ by
    rw [dist_eq_norm_vsub, hnorm, ← hcO, ← Fin.cast_val_eq_self j, hn]
  have hzre : z.re = cos (2 * π / N) := by
    have hu1 : w 1 - c = z * (w (1 - 1) - c) := by
      have := hrot' (1 - 1)
      rwa [sub_add_cancel] at this
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (V (1 - 1) -ᵥ O) (V 1 -ᵥ O)
    rw [← EuclideanGeometry.angle, angle_center_regularPolygon hN hr hdO hconv hside 1,
      ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hdO, hdO, hinnerC, ← hcO] at h
    change cos (2 * π / N) * (_ * _) = (conj (w (1 - 1) - c) * (w 1 - c)).re at h
    rw [hu1, hreC, ← Fin.cast_val_eq_self (1 - 1), hn] at h
    exact (mul_right_cancel₀ (pow_ne_zero 2 hr.ne') (by linear_combination h)).symm
  exact ⟨z, c, hz1, hzre, hzim, hc0, hrot'⟩

open ComplexConjugate Fin.CommRing in
/-- 正 N 角形には外接円の中心がある：へこみがなく，辺の長さと内角の大きさがすべて等しい
N 角形 V₀V₁…V_{N-1}（N ≥ 3）には，すべての頂点から等距離にある点 O がある
（`exists_rotation_regularPolygon` の回転の中心）。 -/
theorem exists_center_regularPolygon {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1)))
    (hangle : ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))) :
    ∃ O : EuclideanSpace ℝ (Fin 2), ∀ i, dist (V i) O = dist (V 0) O := by
  obtain ⟨z, c, hz1, -, -, -, hrot⟩ := exists_rotation_regularPolygon hN hconv hside hangle
  set w : Fin N → ℂ := fun j ↦ ⟨V j 0, V j 1⟩ with hw
  have hd : ∀ j, dist (V j) !₂[c.re, c.im] = ‖w j - c‖ := fun j ↦ by
    refine (pow_left_inj₀ dist_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply]
    simp [w]
    ring
  have hn : ∀ n : ℕ, ‖w n - c‖ = ‖w 0 - c‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hrot, norm_mul, hz1, one_mul, ih]
  refine ⟨!₂[c.re, c.im], fun i ↦ ?_⟩
  rw [hd, hd, ← Fin.cast_val_eq_self i, hn]

open ComplexConjugate Fin.CommRing in
/-- 正 N 角形の内角：へこみがなく，辺の長さと内角の大きさがすべて等しい N 角形
V₀V₁…V_{N-1}（N ≥ 3）の内角 ∠Vᵢ₋₁VᵢVᵢ₊₁ は (N - 2)π/N。辺ベクトルは回転 z
（`exists_rotation_regularPolygon`，z の実部は cos(2π/N)）で次の辺ベクトルに移るので，内角の余弦は
-cos(2π/N) = cos(π - 2π/N)。 -/
theorem angle_regularPolygon {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {V : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1)))
    (hangle : ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1)))
    (i : Fin N) : ∠ (V (i - 1)) (V i) (V (i + 1)) = ((N : ℝ) - 2) * π / N := by
  obtain ⟨z, c, hz1, hzre, hzim, hc0, hrot⟩ :=
    exists_rotation_regularPolygon hN hconv hside hangle
  set w : Fin N → ℂ := fun j ↦ ⟨V j 0, V j 1⟩ with hw
  -- 内積・距離を複素数で表す
  have hinner : ∀ A B C : EuclideanSpace ℝ (Fin 2),
      ⟪A -ᵥ B, C -ᵥ B⟫ = (conj ((⟨A 0, A 1⟩ : ℂ) - ⟨B 0, B 1⟩) * (⟨C 0, C 1⟩ - ⟨B 0, B 1⟩)).re :=
    fun A B C ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
      ring
  have hnorm : ∀ A B : EuclideanSpace ℝ (Fin 2), ‖A -ᵥ B‖ = ‖(⟨A 0, A 1⟩ : ℂ) - ⟨B 0, B 1⟩‖ :=
    fun A B ↦ by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [← dist_eq_norm_vsub, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
  have hre : ∀ x : ℂ, (conj x * (z * x)).re = z.re * ‖x‖ ^ 2 := fun x ↦ by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  -- uⱼ = wⱼ - c は uⱼ = z uⱼ₋₁，|uⱼ| = r > 0
  have hu : ∀ j, w j - c = z * (w (j - 1) - c) := fun j ↦ by
    have := hrot (j - 1)
    rwa [sub_add_cancel] at this
  have hn : ∀ n : ℕ, ‖w n - c‖ = ‖w 0 - c‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hrot, norm_mul, hz1, one_mul, ih]
  have hr : 0 < ‖w 0 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc0)
  -- 内角の余弦は -z の実部（辺 Vᵢ₋₁Vᵢ を z 倍すると辺 VᵢVᵢ₊₁）
  have ha : w i - w (i - 1) ≠ 0 := by
    rw [show w i - w (i - 1) = (z - 1) * (w (i - 1) - c) by linear_combination hu i]
    refine mul_ne_zero (fun h ↦ hzim ?_) fun h ↦ hr.ne' ?_
    · rw [sub_eq_zero.1 h, Complex.one_im]
    · rw [← hn ((i - 1 : Fin N) : ℕ), Fin.cast_val_eq_self, h, norm_zero]
  have hb : w (i + 1) - w i = z * (w i - w (i - 1)) := by linear_combination hrot i - hu i
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (V (i - 1) -ᵥ V i) (V (i + 1) -ᵥ V i)
  rw [← EuclideanGeometry.angle, hnorm, hnorm, hinner] at h
  change cos (∠ (V (i - 1)) (V i) (V (i + 1))) * (‖w (i - 1) - w i‖ * ‖w (i + 1) - w i‖) =
    (conj (w (i - 1) - w i) * (w (i + 1) - w i)).re at h
  rw [hb, norm_mul, hz1, one_mul, ← neg_sub (w i), norm_neg, map_neg, neg_mul, Complex.neg_re,
    hre] at h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hcos : cos (∠ (V (i - 1)) (V i) (V (i + 1))) = cos (((N : ℝ) - 2) * π / N) := by
    have : cos (∠ (V (i - 1)) (V i) (V (i + 1))) = -z.re :=
      mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 ha)) (by linear_combination h)
    rw [this, hzre, show ((N : ℝ) - 2) * π / N = π - 2 * π / N by field_simp, cos_pi_sub]
  refine injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨?_, ?_⟩ hcos
  · exact div_nonneg (mul_nonneg (by linarith) pi_pos.le) hN0.le
  · rw [div_le_iff₀ hN0]
    nlinarith [pi_pos]

/-! ### 複素数平面の正 N 角形 -/

section Complex

open Complex

open Fin.CommRing in
/-- 円に内接する正 N 角形の頂点は 1 の N 乗根の回転：へこみがなく，辺の長さと内角の大きさがすべて
等しい N 角形 V₀V₁…V_{N-1}（N ≥ 3，頂点は複素数）の頂点がすべて点 O から距離 r にあるとき，1 の
原始 N 乗根 ω があって Vₖ - O = ωᵏ(V₀ - O)（k = 0, 1, …, N - 1）。正 N 角形の条件は
`exists_rotation_regularPolygon` と同じ形で書く。

座標平面に移して `exists_rotation_regularPolygon` を使うと，回転 z（実部 cos(2π/N)，|z| = 1）と中心 c
で Vᵢ₊₁ - c = z(Vᵢ - c)。V₀，V₁，V₂ は相異なり c からも O からも等距離なので c = O，
z = cos(2π/N) ± i sin(2π/N) は 1 の原始 N 乗根。 -/
theorem exists_isPrimitiveRoot_regularPolygon {N : ℕ} [NeZero N] (hN : 3 ≤ N) {V : Fin N → ℂ}
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1)))
    (hangle : ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1)))
    {O : ℂ} {r : ℝ} (hO : ∀ i, dist (V i) O = r) :
    ∃ ω : ℂ, IsPrimitiveRoot ω N ∧ ∀ k : Fin N, V k - O = ω ^ (k : ℕ) * (V 0 - O) := by
  -- 座標平面 EuclideanSpace ℝ (Fin 2) に移して `exists_rotation_regularPolygon` を使う
  set e := Complex.orthonormalBasisOneI.repr with he
  have he0 : ∀ z : ℂ, e z 0 = z.re := fun z ↦ by simp [e]
  have he1 : ∀ z : ℂ, e z 1 = z.im := fun z ↦ by simp [e]
  have hconv' : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, e (V i), e (V (i + 1))].SSameSide (e (V j)) (e (V k)) := fun i j k h₁ h₂ h₃ h₄ ↦ by
    have := (e.toLinearEquiv.toAffineEquiv.sSameSide_map_iff).2 (hconv i j k h₁ h₂ h₃ h₄)
    rwa [AffineSubspace.map_span, Set.image_pair] at this
  have hside' : ∀ i j, dist (e (V i)) (e (V (i + 1))) = dist (e (V j)) (e (V (j + 1))) :=
    fun i j ↦ by rw [e.dist_map, e.dist_map, hside]
  have hA : ∀ a b c : ℂ, ∠ (e a) (e b) (e c) = ∠ a b c := fun a b c ↦ by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, ← map_sub]
    exact e.toLinearIsometry.angle_map _ _
  have hangle' : ∀ i j, ∠ (e (V (i - 1))) (e (V i)) (e (V (i + 1))) =
      ∠ (e (V (j - 1))) (e (V j)) (e (V (j + 1))) := fun i j ↦ by rw [hA, hA, hangle]
  obtain ⟨z, c, hz1, hzre, hzim, hc0, hrot⟩ :=
    exists_rotation_regularPolygon (V := fun i ↦ e (V i)) hN hconv' hside' hangle'
  simp only [he0, he1, Complex.eta] at hc0 hrot
  -- 回転の中心 c は外接円の中心 O：V₀，V₁，V₂ は相異なり，c からも O からも等距離
  have hz0 : z ≠ 0 := fun h ↦ hzim (by rw [h, zero_im])
  have hz1' : z ≠ 1 := fun h ↦ hzim (by rw [h, one_im])
  have hz2 : z ^ 2 ≠ 1 := fun h ↦ hzim (by
    have : (z - 1) * (z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · rw [sub_eq_zero.1 h', one_im]
    · rw [eq_neg_of_add_eq_zero_left h', neg_im, one_im, neg_zero])
  have hd0 : V 0 - c ≠ 0 := sub_ne_zero.2 hc0
  have hr1 : V 1 - c = z * (V 0 - c) := by simpa using hrot 0
  have hr2 : V 2 - c = z * (V 1 - c) := by
    simpa [show (1 : Fin N) + 1 = 2 from one_add_one_eq_two] using hrot 1
  have h01 : V 0 ≠ V 1 := fun h ↦ hz1' (mul_right_cancel₀ hd0 (by rw [one_mul, ← hr1, ← h]))
  have h12 : V 1 ≠ V 2 := fun h ↦ hz1' (mul_right_cancel₀ (hr1 ▸ mul_ne_zero hz0 hd0)
    (by rw [one_mul, ← hr2, ← h]))
  have h02 : V 0 ≠ V 2 := fun h ↦ hz2 (mul_right_cancel₀ hd0 (by rw [one_mul, sq, mul_assoc,
    ← hr1, ← hr2, ← h]))
  have hdc : ∀ n : ℕ, dist (V n) c = dist (V 0) c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, Complex.dist_eq, hrot, norm_mul, hz1, one_mul,
        ← Complex.dist_eq, ih]
  have hcO : c = O := by
    by_contra hne
    rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex hne h01
      rfl (by simpa using hdc 1) (by simpa using hdc 2) (hO 0) (hO 1) (hO 2) with h | h
    · exact h02 h.symm
    · exact h12 h.symm
  rw [hcO] at hrot
  -- z は cos(2π/N) ± i sin(2π/N) で，1 の原始 N 乗根
  have hω : exp (2 * π * I / N) = Real.cos (2 * π / N) + Real.sin (2 * π / N) * I := by
    rw [show 2 * (π : ℂ) * I / N = ((2 * π / N : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin]
  have hprim := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  rw [hω] at hprim
  have him : z.im ^ 2 = Real.sin (2 * π / N) ^ 2 := by
    have h := Complex.sq_norm z
    rw [hz1, Complex.normSq_apply, hzre] at h
    linear_combination -h - Real.sin_sq_add_cos_sq (2 * π / N)
  have hzω : IsPrimitiveRoot z N := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
    · convert hprim using 1
      apply Complex.ext <;> simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_im, mul_im, zero_add, add_zero, hzre, h]
    · convert hprim.map_of_injective (starRingEnd ℂ).injective using 1
      apply Complex.ext <;> simp only [map_add, map_mul, conj_ofReal, conj_I, add_re, ofReal_re,
        mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_im, mul_im, zero_add,
        add_zero, neg_re, neg_im, mul_neg, neg_zero, hzre, h]
  have hpow : ∀ n : ℕ, V n - O = z ^ n * (V 0 - O) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hrot, ih, pow_succ]; ring
  exact ⟨z, hzω, fun k ↦ by rw [← hpow, Fin.cast_val_eq_self]⟩

/-- 単位円に内接する正 N 角形の頂点は 1 の N 乗根の回転：へこみがなく，辺の長さと内角の大きさが
すべて等しい N 角形 V₀V₁…V_{N-1}（N ≥ 3）の頂点がすべて単位円周上にあるとき，1 の原始 N 乗根 ω が
あって Vₖ = V₀ωᵏ（k = 0, 1, …, N - 1）。`exists_isPrimitiveRoot_regularPolygon` で O = 0，r = 1 の
場合。 -/
theorem exists_isPrimitiveRoot_regularPolygon_unit {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {V : Fin N → ℂ}
    (hconv : ∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k))
    (hside : ∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1)))
    (hangle : ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1)))
    (hV : ∀ i, ‖V i‖ = 1) :
    ∃ ω : ℂ, IsPrimitiveRoot ω N ∧ ∀ k : Fin N, V k = V 0 * ω ^ (k : ℕ) := by
  obtain ⟨ω, hω, h⟩ := exists_isPrimitiveRoot_regularPolygon hN hconv hside hangle
    (O := 0) (r := 1) fun i ↦ by rw [dist_zero_right, hV]
  exact ⟨ω, hω, fun k ↦ by simpa [mul_comm] using h k⟩

/-- 1 の N 乗根による因数分解：ω が 1 の原始 N 乗根（N ≥ 1）のとき，
zᴺ - 1 = (z - 1)(z - ω)(z - ω²)⋯(z - ω^{N-1})（1，ω，…，ω^{N-1} は zᴺ = 1 の N 個の解）。 -/
theorem pow_sub_one_eq_prod {N : ℕ} (hN : 0 < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (z : ℂ) :
    z ^ N - 1 = ∏ k ∈ Finset.range N, (z - ω ^ k) := by
  have h := congrArg (Polynomial.eval z) (X_pow_sub_C_eq_prod hω hN (one_pow N))
  simpa [Polynomial.eval_prod] using h

end Complex

end NyushiMath
