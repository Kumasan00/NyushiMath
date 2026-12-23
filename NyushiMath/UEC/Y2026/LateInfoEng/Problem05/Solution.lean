module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Limit
import NyushiMath.Lib.NormalVector
import NyushiMath.Lib.RiemannSum
import NyushiMath.Lib.Vector

/-!
# 電気通信大学 2026年度入試 後期 情報理工学域 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateInfoEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateInfoEng.Problem05

open EuclideanGeometry Filter Topology

/-! ### [I] -/

/-- (1) (1 - cos x)/x² → 1/2（x → 0）。 -/
theorem part1 :
    Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  -- (sin x/x)² · 1/(1 + cos x) → 1² · 1/2
  have hc : Tendsto (fun x : ℝ ↦ 1 / (1 + Real.cos x)) (𝓝[≠] 0) (𝓝 (1 / (1 + 1))) := by
    have h : Tendsto Real.cos (𝓝[≠] 0) (𝓝 1) :=
      (Real.cos_zero ▸ Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div (h.const_add 1) (by norm_num)
  have h := (Real.tendsto_sin_div_nhdsNE_zero.pow 2).mul hc
  rw [show (1 : ℝ) ^ 2 * (1 / (1 + 1)) = 1 / 2 by norm_num] at h
  refine h.congr' ?_
  -- x = 0 の近くでは cos x > 0 なので，1 + cos x ≠ 0
  have hpos : ∀ᶠ x : ℝ in 𝓝[≠] 0, 0 < Real.cos x :=
    nhdsWithin_le_nhds (Real.continuous_cos.continuousAt.eventually_const_lt (by simp))
  filter_upwards [self_mem_nhdsWithin, hpos] with x hx hcos
  have hx : x ≠ 0 := hx
  have h1 : 1 + Real.cos x ≠ 0 := by linarith
  rw [div_pow, div_mul_div_comm, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hx) h1)
    (pow_ne_zero 2 hx), Real.sin_sq]
  ring

/-- (2) (4ⁿ - 5ⁿ)/2ⁿ⁺² → -∞（n → ∞）。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ ((4 : ℝ) ^ n - 5 ^ n) / 2 ^ (n + 2)) atTop atBot := by
  -- (4ⁿ - 5ⁿ)/2ⁿ⁺² = (5/2)ⁿ · (1/4)((4/5)ⁿ - 1) で，(5/2)ⁿ → ∞，(1/4)((4/5)ⁿ - 1) → -1/4
  have h1 : Tendsto (fun n : ℕ ↦ (5 / 2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h2 : Tendsto (fun n : ℕ ↦ 1 / 4 * ((4 / 5 : ℝ) ^ n - 1)) atTop (𝓝 (1 / 4 * (0 - 1))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).sub_const 1).const_mul _
  refine (h1.atTop_mul_neg (by norm_num) h2).congr fun n ↦ ?_
  rw [div_pow, div_pow, pow_add]
  field_simp
  ring

/-- 0 ≦ x ≦ 1 では 4 - x² > 0。 -/
theorem four_sub_sq_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < 4 - x ^ 2 := by
  nlinarith [hx.1, hx.2]

/-- 1/√(4 - x²) は 0 ≦ x ≦ 1 で連続。 -/
theorem continuousOn_integrand :
    ContinuousOn (fun x : ℝ ↦ 1 / √(4 - x ^ 2)) (Set.Icc 0 1) :=
  continuousOn_const.div (by fun_prop) fun _ hx ↦ (Real.sqrt_pos.2 (four_sub_sq_pos hx)).ne'

/-- 各項を 1/n でくくる：1/√(4n² - k²) = (1/n) · 1/√(4 - (k/n)²)（和に現れる 1 ≦ k ≦ n では
根号の中は正）。 -/
theorem term_eq {n k : ℕ} (hn : n ≠ 0) :
    1 / √(4 * (n : ℝ) ^ 2 - (k : ℝ) ^ 2) = 1 / (n : ℝ) * (1 / √(4 - ((k : ℝ) / n) ^ 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h : 4 * (n : ℝ) ^ 2 - (k : ℝ) ^ 2 = (n : ℝ) ^ 2 * (4 - ((k : ℝ) / n) ^ 2) := by
    field_simp
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le, one_div_mul_one_div]

/-- 区分求積法により，(3) の和は ∫₀¹ dx/√(4 - x²) に収束する。 -/
theorem tendsto_sum_integral :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, 1 / √(4 * (n : ℝ) ^ 2 - (k : ℝ) ^ 2)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, 1 / √(4 - x ^ 2))) := by
  refine (NyushiMath.tendsto_sum_Icc_div continuousOn_integrand).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (term_eq hn).symm

/-- x = 2 sin θ と置換して，∫₀¹ dx/√(4 - x²) = ∫₀^{π/6} dθ = π/6。 -/
theorem integral_eq : ∫ x in (0 : ℝ)..1, 1 / √(4 - x ^ 2) = Real.pi / 6 := by
  have hpi := Real.pi_pos
  have huIcc : Set.uIcc 0 (Real.pi / 6) = Set.Icc 0 (Real.pi / 6) :=
    Set.uIcc_of_le (by positivity)
  -- 0 ≦ θ ≦ π/6 のとき 0 ≦ 2 sin θ ≦ 1
  have hmaps : (fun θ ↦ 2 * Real.sin θ) '' Set.uIcc 0 (Real.pi / 6) ⊆ Set.Icc 0 1 := by
    rw [huIcc]
    rintro _ ⟨θ, hθ, rfl⟩
    have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1]) (by linarith) hθ.2
    rw [Real.sin_pi_div_six] at h1
    exact ⟨by linarith, by linarith⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := Real.pi / 6)
    (f := fun θ ↦ 2 * Real.sin θ) (f' := fun θ ↦ 2 * Real.cos θ)
    (g := fun x ↦ 1 / √(4 - x ^ 2)) (by fun_prop)
    (fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul 2).hasDerivWithinAt) (by fun_prop)
    (continuousOn_integrand.mono hmaps)
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_six,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hsub
  rw [← hsub]
  -- 0 ≦ θ ≦ π/6 では cos θ > 0 なので，√(4 - 4 sin² θ) = 2 cos θ
  have hone : ∀ θ ∈ Set.uIcc 0 (Real.pi / 6),
      ((fun x ↦ 1 / √(4 - x ^ 2)) ∘ fun θ ↦ 2 * Real.sin θ) θ * (2 * Real.cos θ) = 1 := by
    intro θ hθ
    rw [huIcc] at hθ
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h : 4 - (2 * Real.sin θ) ^ 2 = (2 * Real.cos θ) ^ 2 := by
      linear_combination -4 * Real.sin_sq_add_cos_sq θ
    simp only [Function.comp_apply]
    rw [h, Real.sqrt_sq (by positivity)]
    exact one_div_mul_cancel (by positivity)
  rw [intervalIntegral.integral_congr hone]
  simp

/-- (3) 1/√(4n² - 1²) + 1/√(4n² - 2²) + … + 1/√(4n² - n²) → π/6（n → ∞）。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, 1 / √(4 * (n : ℝ) ^ 2 - (k : ℝ) ^ 2)) atTop
      (𝓝 (Real.pi / 6)) :=
  integral_eq ▸ tendsto_sum_integral

/-! ### [II] -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(3, 3, 0)。 -/
def A : Space := !₂[3, 3, 0]

/-- 点 B(2, 4, 0)。 -/
def B : Space := !₂[2, 4, 0]

/-- 点 C(2, 3, -1)。 -/
def C : Space := !₂[2, 3, -1]

/-- 3点 A，B，C を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 球面 S の条件：原点 O と3点 A，B，C を通る。 -/
def IsS (S : Sphere Space) : Prop := O ∈ S ∧ A ∈ S ∧ B ∈ S ∧ C ∈ S

/-- O，A，B，C を通る球面 S が存在する。 -/
theorem exists_isS : ∃ S, IsS S := by
  -- 中心 (1, 2, 1)，半径 √6
  refine ⟨⟨!₂[1, 2, 1], √6⟩, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [mem_sphere, O, A, B, C]
    rw [NyushiMath.vec_dist_fin_three]
    norm_num

/-- 球面 S の中心を P とすると，OP² = AP² = BP² = CP²。 -/
theorem dist_sq_eq_of_isS {S : Sphere Space} (hS : IsS S) :
    dist O S.center ^ 2 = dist A S.center ^ 2 ∧ dist O S.center ^ 2 = dist B S.center ^ 2 ∧
      dist O S.center ^ 2 = dist C S.center ^ 2 := by
  obtain ⟨hO, hA, hB, hC⟩ := hS
  rw [mem_sphere] at hO hA hB hC
  rw [hO, hA, hB, hC]
  exact ⟨rfl, rfl, rfl⟩

/-- (4) 球面 S の中心 P は (1, 2, 1)。 -/
theorem part4 {S : Sphere Space} (hS : IsS S) : S.center = !₂[1, 2, 1] := by
  obtain ⟨hA, hB, hC⟩ := dist_sq_eq_of_isS hS
  rw [NyushiMath.dist_sq_eq_fin_three, NyushiMath.dist_sq_eq_fin_three] at hA hB hC
  simp only [O, A, B, C, Matrix.cons_val] at hA hB hC
  rw [NyushiMath.eq_vec_iff_fin_three]
  -- P(X, Y, Z) とおくと X + Y = 3，X + 2Y = 5，2X + 3Y - Z = 7
  have h1 : S.center 0 + S.center 1 = 3 := by linear_combination hA / 6
  have h2 : S.center 0 + 2 * S.center 1 = 5 := by linear_combination hB / 4
  have h3 : 2 * S.center 0 + 3 * S.center 1 - S.center 2 = 7 := by linear_combination hC / 2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- H は点 P から平面 α に下ろした垂線の足：H は α 上にあり，PH→ は α 上のベクトルに垂直。 -/
def IsFoot (P H : Space) : Prop := H ∈ α ∧ ∀ X ∈ α, inner ℝ (H - P) (X - H) = 0

/-- 点 P から平面 α に垂線 PH を下ろせる。 -/
theorem exists_isFoot (P : Space) : ∃ H, IsFoot P H := by
  have : Nonempty α := ⟨A, mem_affineSpan ℝ (by simp)⟩
  refine ⟨orthogonalProjection α P, orthogonalProjection_mem P, fun X hX ↦ ?_⟩
  exact Submodule.inner_left_of_mem_orthogonal
    (AffineSubspace.vsub_mem_direction hX (orthogonalProjection_mem P))
    (orthogonalProjection_vsub_mem_direction_orthogonal α P)

/-- 3点 A，B，C は α 上にある。 -/
theorem mem_α : A ∈ α ∧ B ∈ α ∧ C ∈ α :=
  ⟨mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp)⟩

/-- α 上の点 X は，実数 s，t を用いて AX→ = s AB→ + t AC→，すなわち X = (3 - s - t, 3 + s, -t) と
書ける。 -/
theorem mem_α_iff {X : Space} : X ∈ α ↔ ∃ s t : ℝ, X = !₂[3 - s - t, 3 + s, -t] := by
  rw [α, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  refine exists₂_congr fun s t ↦ ?_
  rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, sub_eq_iff_eq_add]
  simp only [A, B, C]
  rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three, NyushiMath.vec_add_fin_three]
  ring_nf

/-- 三平方の定理：α 上の点 X について PX² = PH² + HX²。 -/
theorem dist_sq_eq_add {P H X : Space} (hH : IsFoot P H) (hX : X ∈ α) :
    dist X P ^ 2 = dist H P ^ 2 + dist X H ^ 2 := by
  have h := norm_add_sq_real (H - P) (X - H)
  rw [hH.2 X hX, sub_add_sub_cancel'] at h
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h]
  ring

/-- α 上の点 X，Y について PX = PY ⟺ HX = HY（△PHX と △PHY は合同）。 -/
theorem dist_eq_iff {P H X Y : Space} (hH : IsFoot P H) (hX : X ∈ α) (hY : Y ∈ α) :
    dist X P = dist Y P ↔ dist X H = dist Y H := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_add hH hX, dist_sq_eq_add hH hY,
    add_right_inj, sq_eq_sq₀ dist_nonneg dist_nonneg]

/-- PA = PB = PC から HA = HB = HC，すなわち H は △ABC の外心である。 -/
theorem dist_foot_eq {S : Sphere Space} (hS : IsS S) {H : Space} (hH : IsFoot S.center H) :
    dist A H = dist B H ∧ dist A H = dist C H := by
  obtain ⟨-, hA, hB, hC⟩ := hS
  exact ⟨(dist_eq_iff hH mem_α.1 mem_α.2.1).1 (hA.trans hB.symm),
    (dist_eq_iff hH mem_α.1 mem_α.2.2).1 (hA.trans hC.symm)⟩

/-- △ABC の外心は重心 (7/3, 10/3, -1/3)（△ABC は1辺 √2 の正三角形）：α 上の点 Q が
QA = QB = QC を満たすなら Q = (7/3, 10/3, -1/3)。 -/
theorem eq_centroid {Q : Space} (hQ : Q ∈ α) (hB : dist A Q = dist B Q)
    (hC : dist A Q = dist C Q) : Q = !₂[7 / 3, 10 / 3, -1 / 3] := by
  obtain ⟨s, t, rfl⟩ := mem_α_iff.1 hQ
  have hB' := congrArg (· ^ 2) hB
  have hC' := congrArg (· ^ 2) hC
  simp only [NyushiMath.dist_sq_eq_fin_three, A, B, C, Matrix.cons_val] at hB' hC'
  have h1 : 2 * s + t = 1 := by linear_combination hB' / 2
  have h2 : s + 2 * t = 1 := by linear_combination hC' / 2
  rw [NyushiMath.vec_eq_iff_fin_three]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- (5) PH→ = (4/3, 4/3, -4/3)（P は S の中心）。 -/
theorem part5 {S : Sphere Space} (hS : IsS S) {H : Space} (hH : IsFoot S.center H) :
    H - S.center = !₂[4 / 3, 4 / 3, -4 / 3] := by
  obtain ⟨hB, hC⟩ := dist_foot_eq hS hH
  rw [eq_centroid hH.1 hB hC, part4 hS, NyushiMath.vec_sub_fin_three]
  norm_num

/-- S と α の共有点全体は，H を中心とする半径 HA の α 上の円。 -/
theorem inter_eq_circle {S : Sphere Space} (hS : IsS S) {H : Space} (hH : IsFoot S.center H) :
    (S : Set Space) ∩ α = {X | X ∈ α ∧ dist X H = dist A H} := by
  ext X
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
  have hA := mem_sphere.1 hS.2.1
  rw [and_comm]
  refine and_congr_right fun hX ↦ ?_
  rw [← dist_eq_iff hH hX mem_α.1, hA]
  exact mem_sphere

/-- S と α の共有点全体が Q を中心とする半径 r の α 上の円なら，A，B，C はその円上にある。 -/
theorem dist_eq_of_inter_eq {S : Sphere Space} (hS : IsS S) {Q : Space} {r : ℝ}
    (h : (S : Set Space) ∩ α = {X | X ∈ α ∧ dist X Q = r}) :
    dist A Q = r ∧ dist B Q = r ∧ dist C Q = r := by
  obtain ⟨-, hA, hB, hC⟩ := hS
  exact ⟨(h.subset ⟨hA, mem_α.1⟩).2, (h.subset ⟨hB, mem_α.2.1⟩).2, (h.subset ⟨hC, mem_α.2.2⟩).2⟩

/-- A と (7/3, 10/3, -1/3) の距離は √(2² + (-1)² + 1²)/3 = √6/3。 -/
theorem dist_A_centroid : dist A !₂[7 / 3, 10 / 3, -1 / 3] = √6 / 3 := by
  rw [A, NyushiMath.vec_dist_fin_three,
    show (3 - 7 / 3 : ℝ) ^ 2 + (3 - 10 / 3) ^ 2 + (0 - -1 / 3) ^ 2 = 6 / 3 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- (6) 球面 S と平面 α が交わってできる円の半径は √6/3：S と α の共有点全体が，α 上の点 Q を
中心とする半径 r の α 上の円になるのは r = √6/3 のとき。 -/
theorem part6 {S : Sphere Space} (hS : IsS S) (r : ℝ) :
    (∃ Q ∈ α, (S : Set Space) ∩ α = {X | X ∈ α ∧ dist X Q = r}) ↔ r = √6 / 3 := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨hA, hB, hC⟩ := dist_eq_of_inter_eq hS h
    rw [← hA, eq_centroid hQ (hA.trans hB.symm) (hA.trans hC.symm), dist_A_centroid]
  · rintro rfl
    obtain ⟨H, hH⟩ := exists_isFoot S.center
    obtain ⟨hB, hC⟩ := dist_foot_eq hS hH
    refine ⟨H, hH.1, ?_⟩
    rw [inter_eq_circle hS hH, eq_centroid hH.1 hB hC, dist_A_centroid]

/-! ### 別解 -/

/-- 3点 A，B，C は一直線上にない（AB→ と AC→ は平行でない）。 -/
theorem Alt.affineIndependent : AffineIndependent ℝ ![A, B, C] := by
  rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_three]
  intro h
  have := congrFun h 0
  norm_num [A, B, C, crossProduct] at this

namespace Alt.HalfAngle

/-- (1) 別解（半角の公式）：1 - cos x = 2 sin²(x/2) から (1 - cos x)/x² → 1/2（x → 0）。 -/
theorem part1 :
    Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
  NyushiMath.tendsto_one_sub_cos_div_sq

end Alt.HalfAngle

namespace Alt.Arcsin

/-- arcsin(x/2) は 1/√(4 - x²) の原始関数（0 ≦ x ≦ 1）。 -/
theorem hasDerivAt_arcsin_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ Real.arcsin (x / 2)) (1 / √(4 - x ^ 2)) x := by
  have h := (Real.hasDerivAt_arcsin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])).comp x
    ((hasDerivAt_id x).div_const 2)
  convert! h using 1
  rw [show 4 - x ^ 2 = 2 ^ 2 * (1 - (x / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num), one_div_mul_one_div, mul_comm]

/-- (3) 別解（逆正弦関数）：∫₀¹ dx/√(4 - x²) = arcsin(1/2) - arcsin 0 = π/6。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, 1 / √(4 * (n : ℝ) ^ 2 - (k : ℝ) ^ 2)) atTop
      (𝓝 (Real.pi / 6)) := by
  have hI : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_arcsin_half (hI ▸ hx))
    (ContinuousOn.intervalIntegrable (hI ▸ continuousOn_integrand))
  have h6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [h6, zero_div, Real.arcsin_zero, sub_zero] at h
  exact h ▸ tendsto_sum_integral

end Alt.Arcsin

namespace Alt.LinearCombination

/-- (5) 別解（1次結合）：AH→ = s AB→ + t AC→ とおき，PH→·AB→ = 0，PH→·AC→ = 0 から
s = t = 1/3，PH→ = (4/3, 4/3, -4/3)。 -/
theorem part5 {S : Sphere Space} (hS : IsS S) {H : Space} (hH : IsFoot S.center H) :
    H - S.center = !₂[4 / 3, 4 / 3, -4 / 3] := by
  obtain ⟨hα, hperp⟩ := hH
  -- PH→ は AB→ = HB→ - HA→，AC→ = HC→ - HA→ に垂直
  have hB : inner ℝ (H - S.center) (B - A) = 0 := by
    rw [← sub_sub_sub_cancel_right B A H, inner_sub_right, hperp B mem_α.2.1, hperp A mem_α.1,
      sub_zero]
  have hC : inner ℝ (H - S.center) (C - A) = 0 := by
    rw [← sub_sub_sub_cancel_right C A H, inner_sub_right, hperp C mem_α.2.2, hperp A mem_α.1,
      sub_zero]
  obtain ⟨s, t, rfl⟩ := mem_α_iff.1 hα
  rw [part4 hS] at hB hC ⊢
  simp only [A, B, C, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three] at hB hC
  have h1 : 2 * s + t = 1 := by linear_combination hB
  have h2 : s + 2 * t = 1 := by linear_combination hC
  rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_eq_iff_fin_three]
  exact ⟨by linarith, by linarith, by linarith⟩

end Alt.LinearCombination

namespace Alt.NormalVector

/-- 平面 α の方程式は x + y - z = 6。 -/
theorem mem_α_iff_equation {X : Space} : X ∈ α ↔ X 0 + X 1 - X 2 = 6 := by
  rw [mem_α_iff]
  constructor
  · rintro ⟨s, t, rfl⟩
    simp only [Matrix.cons_val]
    ring
  · intro h
    refine ⟨X 1 - 3, -X 2, NyushiMath.eq_vec_iff_fin_three.2 ⟨by linarith, by ring, by ring⟩⟩

/-- α の法線ベクトルの1つは n = (1, 1, -1) なので，PH→ = k n（k は実数）と書ける。 -/
theorem exists_eq_smul {P H : Space} (hH : IsFoot P H) :
    ∃ k : ℝ, H - P = k • !₂[1, 1, -1] := by
  refine (NyushiMath.mem_orthogonal_direction_affineSpan_iff_exists_smul (by simp)
    Alt.affineIndependent
    (fun h ↦ ?_) ?_ ?_).1 ((Submodule.mem_orthogonal' _ _).2 fun v hv ↦ ?_)
  · have := congrArg (· 0) h
    simp at this
  · simp only [vsub_eq_sub, A, B]
    rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    norm_num
  · simp only [vsub_eq_sub, A, C]
    rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    norm_num
  · -- α に平行なベクトル v は v = HX→（X は α 上の点）と書ける
    have h := hH.2 (v +ᵥ H) (AffineSubspace.vadd_mem_of_mem_direction hv hH.1)
    rwa [vadd_eq_add, add_sub_cancel_right] at h

/-- (5) 別解（法線ベクトル）：PH→ = k(1, 1, -1) とおき，H = (1 + k, 2 + k, 1 - k) が
α：x + y - z = 6 上にあることから k = 4/3，PH→ = (4/3, 4/3, -4/3)。 -/
theorem part5 {S : Sphere Space} (hS : IsS S) {H : Space} (hH : IsFoot S.center H) :
    H - S.center = !₂[4 / 3, 4 / 3, -4 / 3] := by
  obtain ⟨k, hk⟩ := exists_eq_smul hH
  have hH' : H = !₂[k + 1, k + 2, -k + 1] := by
    rw [sub_eq_iff_eq_add.1 hk, part4 hS, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three]
    ring_nf
  have h := mem_α_iff_equation.1 hH.1
  rw [hH'] at h
  simp only [Matrix.cons_val] at h
  have hk' : k = 4 / 3 := by linarith
  rw [hk, hk', NyushiMath.vec_smul_fin_three]
  norm_num

end Alt.NormalVector

namespace Alt.LawOfSines

/-- △ABC は1辺の長さが √2 の正三角形。 -/
theorem dist_vertices : dist A B = √2 ∧ dist A C = √2 ∧ dist B C = √2 := by
  simp only [A, B, C, NyushiMath.vec_dist_fin_three]
  norm_num

/-- ∠ACB = 60°（余弦は CA→·CB→/(CA·CB) = 1/2）。 -/
theorem angle_eq : ∠ A C B = Real.pi / 3 := by
  have hA : ‖A - C‖ = √2 := by rw [← dist_eq_norm, dist_vertices.2.1]
  have hB : ‖B - C‖ = √2 := by rw [← dist_eq_norm, dist_vertices.2.2]
  have hi : inner ℝ (A - C) (B - C) = (1 : ℝ) := by
    simp only [A, B, C]
    rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    norm_num
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, hA, hB, hi,
    Real.mul_self_sqrt (by norm_num), ← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- α 上の点 Q が QA = QB = QC = r を満たすなら，r は △ABC の外接円の半径で，正弦定理により
r = AB/(2 sin 60°) = √2/√3 = √6/3。 -/
theorem radius_eq {Q : Space} {r : ℝ} (hQ : Q ∈ α) (hA : dist A Q = r) (hB : dist B Q = r)
    (hC : dist C Q = r) : r = √6 / 3 := by
  let T : Affine.Triangle ℝ Space := ⟨![A, B, C], Alt.affineIndependent⟩
  have hr : r = T.circumradius := by
    refine T.eq_circumradius_of_dist_eq (p := Q) ?_ fun i ↦ ?_
    · have hT : Set.range T.points = {A, B, C} := by
        simp only [T, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
      rwa [hT]
    · fin_cases i <;> assumption
  have hsin := T.dist_div_sin_angle_div_two_eq_circumradius (i₁ := 0) (i₂ := 2) (i₃ := 1)
    (by decide) (by decide) (by decide)
  change dist A B / Real.sin (∠ A C B) / 2 = _ at hsin
  rw [dist_vertices.1, angle_eq, Real.sin_pi_div_three] at hsin
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  rw [hr, ← hsin, show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  field_simp
  linear_combination -h3

/-- (6) 別解（正弦定理）：球面 S と平面 α が交わってできる円は △ABC の外接円で，その半径は √6/3。 -/
theorem part6 {S : Sphere Space} (hS : IsS S) (r : ℝ) :
    (∃ Q ∈ α, (S : Set Space) ∩ α = {X | X ∈ α ∧ dist X Q = r}) ↔ r = √6 / 3 := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    obtain ⟨hA, hB, hC⟩ := dist_eq_of_inter_eq hS h
    exact radius_eq hQ hA hB hC
  · rintro rfl
    obtain ⟨H, hH⟩ := exists_isFoot S.center
    obtain ⟨hB, hC⟩ := dist_foot_eq hS hH
    exact ⟨H, hH.1, radius_eq hH.1 rfl hB.symm hC.symm ▸ inter_eq_circle hS hH⟩

end Alt.LawOfSines

namespace Alt.Pythagorean

/-- S の半径は OP = √6。 -/
theorem radius_eq {S : Sphere Space} (hS : IsS S) : S.radius = √6 := by
  rw [← mem_sphere.1 hS.1, part4 hS, O, NyushiMath.vec_dist_fin_three]
  norm_num

/-- (5) より PH² = (4/3)² + (4/3)² + (-4/3)² = 16/3。 -/
theorem dist_center_foot_sq {S : Sphere Space} (hS : IsS S) {H : Space}
    (hH : IsFoot S.center H) : dist S.center H ^ 2 = 16 / 3 := by
  rw [dist_comm, dist_eq_norm, part5 hS hH, NyushiMath.norm_sq_eq_fin_three]
  simp only [Matrix.cons_val]
  norm_num

/-- 球面 S と平面 α の交わりは，H を中心とする半径 √(OP² - PH²) = √(6 - 16/3) = √6/3 の α 上の円。 -/
theorem inter_eq {S : Sphere Space} (hS : IsS S) {H : Space} (hH : IsFoot S.center H) :
    (S : Set Space) ∩ α = {X | X ∈ α ∧ dist X H = √6 / 3} := by
  have hperp : S.center - H ∈ α.directionᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun v hv ↦ ?_
    -- α に平行なベクトル v は v = HX→（X は α 上の点）と書ける
    have h := hH.2 (v +ᵥ H) (AffineSubspace.vadd_mem_of_mem_direction hv hH.1)
    rw [vadd_eq_add, add_sub_cancel_right] at h
    rw [← neg_sub, inner_neg_left, h, neg_zero]
  have hsq := dist_center_foot_sq hS hH
  have hle : dist S.center H ≤ √6 := Real.le_sqrt_of_sq_le (by rw [hsq]; norm_num)
  have hr : √(√6 ^ 2 - dist S.center H ^ 2) = √6 / 3 := by
    rw [hsq, Real.sq_sqrt (by norm_num), show (6 - 16 / 3 : ℝ) = 6 / 3 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h : (α : Set Space) ∩ Metric.sphere S.center S.radius =
      (α : Set Space) ∩ Metric.sphere H (√6 / 3) := by
    rw [radius_eq hS, NyushiMath.inter_sphere_eq_inter_sphere_foot α hH.1 hperp hle, hr]
  rw [Set.inter_comm]
  exact h

/-- (6) 別解（三平方の定理）：球面 S と平面 α が交わってできる円の半径は，S の半径 √6 と PH = 4√3/3 から
√(6 - 16/3) = √6/3。 -/
theorem part6 {S : Sphere Space} (hS : IsS S) (r : ℝ) :
    (∃ Q ∈ α, (S : Set Space) ∩ α = {X | X ∈ α ∧ dist X Q = r}) ↔ r = √6 / 3 := by
  obtain ⟨H, hH⟩ := exists_isFoot S.center
  have hcirc := inter_eq hS hH
  constructor
  · rintro ⟨Q, hQ, h⟩
    -- 円の中心は A，B，C から等距離にある α 上の点なので，Q = H
    obtain ⟨hA, hB, hC⟩ := dist_eq_of_inter_eq hS h
    obtain ⟨hA', hB', hC'⟩ := dist_eq_of_inter_eq hS hcirc
    have hQH : Q = H := (eq_centroid hQ (hA.trans hB.symm) (hA.trans hC.symm)).trans
      (eq_centroid hH.1 (hA'.trans hB'.symm) (hA'.trans hC'.symm)).symm
    rw [← hA, hQH, hA']
  · rintro rfl
    exact ⟨H, hH.1, hcirc⟩

end Alt.Pythagorean

end NyushiMath.UEC.Y2026.LateInfoEng.Problem05
