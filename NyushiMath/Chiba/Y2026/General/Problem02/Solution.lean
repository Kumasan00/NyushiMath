module

public import Mathlib
import NyushiMath.Lib.Area

/-!
# 千葉大学 2026年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem02

open EuclideanGeometry MeasureTheory Metric Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 P が図形 S 上を動くとき，P を中心とする半径 r の円（内部を含む）が通過してできる図形。 -/
noncomputable def swept (S : Set Plane) (r : ℝ) : Set Plane := ⋃ P ∈ S, closedBall P r

/-! ### 準備：面積の計算 -/

/-- 共通部分が面積 0 の図形 N に含まれる2つの図形の和集合の面積は，面積の和。 -/
theorem volume_union_of_inter_subset {α : Type*} [MeasureSpace α] {S T N : Set α}
    (hT : MeasurableSet T) (h : S ∩ T ⊆ N) (hN : volume N = 0) :
    volume (S ∪ T) = volume S + volume T :=
  measure_union₀ hT.nullMeasurableSet (measure_mono_null h hN)

/-- 直線 x = a の面積は 0。 -/
theorem volume_vertical (a : ℝ) : volume {p : ℝ × ℝ | p.1 = a} = 0 := by
  simpa using NyushiMath.volume_line (a := 1) (b := 0) (Or.inl one_ne_zero) a

/-- 面積 y の部分を合わせると面積 x になるなら，もとの面積は x - y。 -/
theorem eq_ofReal_sub_of_add_eq {a : ENNReal} {x y : ℝ} (hy : 0 ≤ y)
    (h : a + ENNReal.ofReal y = ENNReal.ofReal x) : a = ENNReal.ofReal (x - y) := by
  rw [ENNReal.ofReal_sub x hy]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h

/-- 扇形は円と2つの半平面の共通部分：α < β ≤ α + π のとき，中心 c，半径 r の円（内部を含む）のうち，
c から偏角 α の向きにのびる半直線の左側かつ偏角 β の向きにのびる半直線の右側にある部分は，
中心角 β - α の扇形で，面積は ½r²(β - α)。 -/
theorem volume_sector_halfPlanes {r α β : ℝ} (hr : 0 ≤ r) (hαβ : α < β) (hβ : β ≤ α + π)
    (c : ℝ × ℝ) :
    volume {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
      0 ≤ (p.2 - c.2) * cos α - (p.1 - c.1) * sin α ∧
      0 ≤ (p.1 - c.1) * sin β - (p.2 - c.2) * cos β} = ENNReal.ofReal (r ^ 2 * (β - α) / 2) := by
  have key : {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 ∧
      0 ≤ (p.2 - c.2) * cos α - (p.1 - c.1) * sin α ∧
      0 ≤ (p.1 - c.1) * sin β - (p.2 - c.2) * cos β} = (fun p ↦ p + -c) ⁻¹'
        {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 r, ∃ θ ∈ Set.Icc α β, p = (ρ * cos θ, ρ * sin θ)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    have hp : p + -c = (p.1 - c.1, p.2 - c.2) := by ext <;> simp [sub_eq_add_neg]
    rw [hp]
    generalize p.1 - c.1 = x
    generalize p.2 - c.2 = y
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(x ^ 2 + y ^ 2) := ⟨_, rfl⟩
      have hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2 := by rw [hρ]; exact sq_sqrt (by positivity)
      have hρ0 : 0 ≤ ρ := by rw [hρ]; exact sqrt_nonneg _
      have hρr : ρ ≤ r := by rw [hρ]; exact (sqrt_le_left hr).2 h1
      rcases hρ0.eq_or_lt with h0 | h0
      · have hx0 : x = 0 := by nlinarith
        have hy0 : y = 0 := by nlinarith
        exact ⟨0, ⟨le_rfl, hr⟩, α, ⟨le_rfl, hαβ.le⟩, by simp [hx0, hy0]⟩
      · -- 偏角 α の向きを基準にした偏角 φ = arccos c'（0 ≤ φ ≤ π）をとる。
        obtain ⟨c', hc'⟩ : ∃ c', c' = (x * cos α + y * sin α) / ρ := ⟨_, rfl⟩
        obtain ⟨s', hs'⟩ : ∃ s', s' = (y * cos α - x * sin α) / ρ := ⟨_, rfl⟩
        have hρc : ρ * c' = x * cos α + y * sin α := by rw [hc']; exact mul_div_cancel₀ _ h0.ne'
        have hρs : ρ * s' = y * cos α - x * sin α := by rw [hs']; exact mul_div_cancel₀ _ h0.ne'
        have hs0 : 0 ≤ s' := by rw [hs']; exact div_nonneg h2 hρ0
        have hcs : c' ^ 2 + s' ^ 2 = 1 := by
          have : ρ ^ 2 * (c' ^ 2 + s' ^ 2) = ρ ^ 2 * 1 := by
            linear_combination (ρ * c' + x * cos α + y * sin α) * hρc +
              (ρ * s' + y * cos α - x * sin α) * hρs + (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq α - hρ2
          exact mul_left_cancel₀ (by positivity) this
        have hcosφ : cos (arccos c') = c' := cos_arccos (by nlinarith) (by nlinarith)
        have hsinφ : sin (arccos c') = s' := by
          rw [sin_arccos, show 1 - c' ^ 2 = s' ^ 2 by linarith, sqrt_sq hs0]
        have hxe : x = ρ * cos (α + arccos c') := by
          rw [cos_add, hcosφ, hsinφ]
          linear_combination (-cos α) * hρc + sin α * hρs - x * sin_sq_add_cos_sq α
        have hye : y = ρ * sin (α + arccos c') := by
          rw [sin_add, hcosφ, hsinφ]
          linear_combination (-sin α) * hρc - cos α * hρs - y * sin_sq_add_cos_sq α
        refine ⟨ρ, ⟨hρ0, hρr⟩, α + arccos c', ⟨by linarith [arccos_nonneg c'], ?_⟩, ?_⟩
        · by_contra hlt
          push Not at hlt
          have hneg : sin (β - (α + arccos c')) < 0 :=
            sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [arccos_le_pi c'])
          have h3' : x * sin β - y * cos β = ρ * sin (β - (α + arccos c')) := by
            rw [sin_sub]
            linear_combination sin β * hxe - cos β * hye
          rw [h3'] at h3
          exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg h0 hneg))
        · rw [← hxe, ← hye]
    · rintro ⟨ρ, ⟨hρ0, hρr⟩, θ, ⟨hθ1, hθ2⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨?_, ?_, ?_⟩
      · have : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
          linear_combination ρ ^ 2 * cos_sq_add_sin_sq θ
        rw [this]
        exact pow_le_pow_left₀ hρ0 hρr 2
      · have : ρ * sin θ * cos α - ρ * cos θ * sin α = ρ * sin (θ - α) := by
          rw [sin_sub]; ring
        rw [this]
        exact mul_nonneg hρ0 (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      · have : ρ * cos θ * sin β - ρ * sin θ * cos β = ρ * sin (β - θ) := by
          rw [sin_sub]; ring
        rw [this]
        exact mul_nonneg hρ0 (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [key, measure_preimage_add_right, NyushiMath.volume_sector hr hαβ.le (by linarith [pi_pos])]

/-! ### 準備：直交座標 -/

open RealInnerProductSpace

/-- 正規直交な2つのベクトル u，v を基底とする直交座標がとれる。 -/
theorem exists_basis {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ Plane, b 0 = u ∧ b 1 = v := by
  have hon : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu, hv, huv, real_inner_comm u]
  let b : OrthonormalBasis (Fin 2) ℝ Plane :=
    (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hb : ⇑b = ![u, v] := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  exact ⟨b, by rw [hb]; rfl, by rw [hb]; rfl⟩

/-- OP = OQ = 1 のとき，O を原点，OP の向きを x 軸の正の向きとし，Q が y ≥ 0 の側にある
直交座標がとれる。このとき P = (1, 0)，Q = (cos ∠POQ, sin ∠POQ)。 -/
theorem exists_basis_of_angle {O P Q : Plane} (hP : dist O P = 1) (hQ : dist O Q = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ Plane, b 0 = P - O ∧
      Q - O = cos (∠ P O Q) • b 0 + sin (∠ P O Q) • b 1 := by
  obtain ⟨u, hu⟩ : ∃ u, u = P - O := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Q - O := ⟨_, rfl⟩
  have hun : ‖u‖ = 1 := by rw [hu, ← dist_eq_norm, dist_comm]; exact hP
  have hwn : ‖w‖ = 1 := by rw [hw, ← dist_eq_norm, dist_comm]; exact hQ
  have hcos : ⟪u, w⟫ = cos (∠ P O Q) := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
      vsub_eq_sub, vsub_eq_sub, ← hu, ← hw, hun, hwn, mul_one, mul_one]
  rw [← hu, ← hw]
  -- OP に垂直な単位ベクトル v をとる。
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [hun] at this
    simpa [Fin.sum_univ_two] using this.symm
  obtain ⟨b₀, hb0, hb1⟩ := exists_basis hun (v := !₂[-u 1, u 0])
    (by rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [Fin.sum_univ_two]; linarith)
    (by simp [PiLp.inner_apply, Fin.sum_univ_two]; ring)
  -- OQ→ = cos∠POQ OP→ + s v，s² = sin²∠POQ。
  have hsum := b₀.sum_repr w
  simp only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply] at hsum
  have hnorm : ⟪b₀ 0, w⟫ ^ 2 + ⟪b₀ 1, w⟫ ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (b₀.repr w)
    rw [b₀.repr.norm_map, hwn] at this
    simp only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs,
      one_pow] at this
    exact this.symm
  rw [hb0, hcos] at hnorm hsum
  have hsin : 0 ≤ sin (∠ P O Q) :=
    sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
  have hs2 : ⟪b₀ 1, w⟫ ^ 2 = sin (∠ P O Q) ^ 2 := by
    linarith [sin_sq_add_cos_sq (∠ P O Q)]
  rcases le_total 0 ⟪b₀ 1, w⟫ with hs | hs
  · refine ⟨b₀, hb0, ?_⟩
    rw [← (sq_eq_sq₀ hs hsin).1 hs2, hb0]
    exact hsum.symm
  · -- Q が y < 0 の側にあるときは，y 軸の向きを逆にする。
    obtain ⟨b₁, hb0', hb1'⟩ := exists_basis hun (v := -b₀ 1) (by simp)
      (by rw [inner_neg_right, ← hb0, b₀.inner_eq_zero (by decide), neg_zero])
    refine ⟨b₁, hb0', ?_⟩
    have hs' : -⟪b₀ 1, w⟫ = sin (∠ P O Q) :=
      (sq_eq_sq₀ (by linarith) hsin).1 (by rw [neg_sq]; exact hs2)
    rw [← hs', hb0', hb1', neg_smul_neg]
    exact hsum.symm

/-- 直交座標で測っても面積は変わらない：O を原点とし，正規直交基底 b の b₀，b₁ を x 軸，y 軸の
向きとする直交座標で，図形 S の面積は，S の点の座標 (x, y) 全体の面積に等しい。 -/
theorem volume_eq_volume_coord (b : OrthonormalBasis (Fin 2) ℝ Plane) (O : Plane)
    (S : Set Plane) :
    volume S = volume {p : ℝ × ℝ | O + (p.1 • b 0 + p.2 • b 1) ∈ S} := by
  have hmp : MeasurePreserving (fun q : Plane ↦ O + b.repr.symm q) volume volume :=
    (measurePreserving_add_left volume O).comp b.repr.symm.measurePreserving
  have hemb : MeasurableEmbedding (fun q : Plane ↦ O + b.repr.symm q) :=
    (Homeomorph.addLeft O).measurableEmbedding.comp b.repr.symm.toHomeomorph.measurableEmbedding
  rw [← hmp.measure_preimage_emb hemb S, ← NyushiMath.volume_preimage_toLp_fin_two]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← b.sum_repr_symm, Fin.sum_univ_two]
  simp

/-- 直交座標での2点間の距離：座標 (x₁, y₁)，(x₂, y₂) の2点間の距離の2乗は
(x₁ - x₂)² + (y₁ - y₂)²。 -/
theorem dist_coord_sq (b : OrthonormalBasis (Fin 2) ℝ Plane) (O : Plane) (p q : ℝ × ℝ) :
    dist (O + (p.1 • b 0 + p.2 • b 1)) (O + (q.1 • b 0 + q.2 • b 1)) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rw [dist_add_left, dist_eq_norm,
    show p.1 • b 0 + p.2 • b 1 - (q.1 • b 0 + q.2 • b 1) =
      (p.1 - q.1) • b 0 + (p.2 - q.2) • b 1 by module,
    norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    b.inner_eq_zero (by decide), b.norm_eq_one, b.norm_eq_one]
  simp

/-- 直交座標での距離の比較：座標 p の点について，座標 q₁ の点までの距離が座標 q₂ の点までの
距離以下であることは，座標の式 (x - x₁)² + (y - y₁)² ≤ (x - x₂)² + (y - y₂)² で表される。 -/
theorem dist_coord_le_iff (b : OrthonormalBasis (Fin 2) ℝ Plane) (O : Plane) {P₁ P₂ : Plane}
    {q₁ q₂ : ℝ × ℝ} (h₁ : P₁ = O + (q₁.1 • b 0 + q₁.2 • b 1))
    (h₂ : P₂ = O + (q₂.1 • b 0 + q₂.2 • b 1)) (p : ℝ × ℝ) :
    dist (O + (p.1 • b 0 + p.2 • b 1)) P₁ ≤ dist (O + (p.1 • b 0 + p.2 • b 1)) P₂ ↔
      (p.1 - q₁.1) ^ 2 + (p.2 - q₁.2) ^ 2 ≤ (p.1 - q₂.1) ^ 2 + (p.2 - q₂.2) ^ 2 := by
  rw [h₁, h₂, ← dist_coord_sq b O, ← dist_coord_sq b O]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).symm

/-- 直交座標で，座標 q₁，q₂ の2点を結ぶ線分上を動く円の通過する部分：座標 (x, y) の点がその部分にある
ことは，線分上のある点 q₁ + t(q₂ - q₁)（0 ≤ t ≤ 1）からの距離が r 以下であること。 -/
theorem coord_mem_swept_segment' (b : OrthonormalBasis (Fin 2) ℝ Plane) (O : Plane) {r : ℝ}
    (hr : 0 ≤ r) {P₁ P₂ : Plane} {q₁ q₂ : ℝ × ℝ} (h₁ : P₁ = O + (q₁.1 • b 0 + q₁.2 • b 1))
    (h₂ : P₂ = O + (q₂.1 • b 0 + q₂.2 • b 1)) (p : ℝ × ℝ) :
    O + (p.1 • b 0 + p.2 • b 1) ∈ swept (segment ℝ P₁ P₂) r ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, (p.1 - (q₁.1 + t * (q₂.1 - q₁.1))) ^ 2 +
        (p.2 - (q₁.2 + t * (q₂.2 - q₁.2))) ^ 2 ≤ r ^ 2 := by
  subst h₁ h₂
  have hd (t : ℝ) : dist (O + (p.1 • b 0 + p.2 • b 1)) (O + (q₁.1 • b 0 + q₁.2 • b 1) +
      t • (O + (q₂.1 • b 0 + q₂.2 • b 1) - (O + (q₁.1 • b 0 + q₁.2 • b 1)))) ^ 2 =
      (p.1 - (q₁.1 + t * (q₂.1 - q₁.1))) ^ 2 + (p.2 - (q₁.2 + t * (q₂.2 - q₁.2))) ^ 2 := by
    rw [← dist_coord_sq b O p (q₁.1 + t * (q₂.1 - q₁.1), q₁.2 + t * (q₂.2 - q₁.2))]
    congr 2
    module
  simp only [swept, Set.mem_iUnion₂, mem_closedBall, segment_eq_image', Set.mem_image,
    exists_prop]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, by rw [← hd]; exact pow_le_pow_left₀ dist_nonneg h 2⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    rw [← hd] at h
    exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 h

/-- 線分を対称移動して比べる：OP = OQ で，点 X から P までの距離が Q までの距離以下ならば，
線分 OQ 上の点 O + t OQ→ より線分 OP 上の点 O + t OP→ の方が X に近い。したがって，X が
線分 OQ 上を動く円の通過する部分にあれば，線分 OP 上を動く円の通過する部分にもある。 -/
theorem mem_swept_segment_of_dist_le {r : ℝ} {O P Q X : Plane} (h : dist O P = dist O Q)
    (hX : dist X P ≤ dist X Q) (hXs : X ∈ swept (segment ℝ O Q) r) :
    X ∈ swept (segment ℝ O P) r := by
  simp only [swept, Set.mem_iUnion₂, mem_closedBall, segment_eq_image', Set.mem_image,
    exists_prop] at hXs ⊢
  obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := hXs
  refine ⟨_, ⟨t, ht, rfl⟩, le_trans ?_ hd⟩
  obtain ⟨x, hx⟩ : ∃ x, x = X - O := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = P - O := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Q - O := ⟨_, rfl⟩
  have hPQ : ‖p‖ = ‖q‖ := by
    rw [hp, hq, ← dist_eq_norm, ← dist_eq_norm, dist_comm P, dist_comm Q, h]
  have hin : ⟪x, q⟫ ≤ ⟪x, p⟫ := by
    have := pow_le_pow_left₀ dist_nonneg hX 2
    rw [dist_eq_norm, dist_eq_norm, show X - P = x - p by rw [hx, hp]; abel,
      show X - Q = x - q by rw [hx, hq]; abel, norm_sub_sq_real x p, norm_sub_sq_real x q,
      hPQ] at this
    linarith
  rw [← pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero, dist_eq_norm, dist_eq_norm,
    show X - (O + t • (P - O)) = x - t • p by rw [hx, hp]; abel,
    show X - (O + t • (Q - O)) = x - t • q by rw [hx, hq]; abel, norm_sub_sq_real x (t • p),
    norm_sub_sq_real x (t • q), norm_smul, norm_smul, inner_smul_right, inner_smul_right, hPQ]
  nlinarith [mul_le_mul_of_nonneg_left hin ht.1]

/-- 線分の垂直二等分線の面積は 0：A ≠ C のとき，A，C から等距離にある点全体の面積は 0。 -/
theorem volume_perpBisector {A C : Plane} (h : A ≠ C) :
    volume {X : Plane | dist X A = dist X C} = 0 := by
  have hset : {X : Plane | dist X A = dist X C} =
      (AffineSubspace.perpBisector A C : Set Plane) := by
    ext X
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.symm
  rw [hset]
  exact Measure.addHaar_affineSubspace volume _ (by rwa [Ne, AffineSubspace.perpBisector_eq_top])

/-- コンパクトな図形 S 上を動く円（半径 r ≥ 0）の通過する部分は閉集合。 -/
theorem isClosed_swept {S : Set Plane} (hS : IsCompact S) {r : ℝ} (hr : 0 ≤ r) :
    IsClosed (swept S r) := by
  rw [swept, ← hS.cthickening_eq_biUnion_closedBall hr]
  exact isClosed_cthickening

/-- 線分はコンパクト。 -/
theorem isCompact_segment' (A B : Plane) : IsCompact (segment ℝ A B) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- 図形の和集合の上を動く円の通過する部分は，それぞれの図形の上を動く円の通過する部分の和集合。 -/
theorem swept_union (S T : Set Plane) (r : ℝ) : swept (S ∪ T) r = swept S r ∪ swept T r :=
  Set.biUnion_union _ _ _

/-! ### (1) 長さ 1 の線分 -/

/-- 証明用：座標平面で，x 軸上の線分 0 ≤ x ≤ 1 上の点を中心とする半径 r の円（内部を含む）が通過する部分。 -/
def stadium (r : ℝ) : Set (ℝ × ℝ) := {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, (p.1 - t) ^ 2 + p.2 ^ 2 ≤ r ^ 2}

/-- 左半円の面積：中心 (a, 0)，半径 r の円（内部を含む）の x ≤ a の部分の面積は πr²/2。 -/
theorem volume_halfDisc_left {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    volume {p : ℝ × ℝ | p.1 ≤ a ∧ (p.1 - a) ^ 2 + p.2 ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (π * r ^ 2 / 2) := by
  have h := volume_sector_halfPlanes hr (α := π / 2) (β := π / 2 + π) (by linarith [pi_pos])
    le_rfl (a, 0)
  rw [show r ^ 2 * (π / 2 + π - π / 2) / 2 = π * r ^ 2 / 2 by ring] at h
  rw [← h]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, cos_pi_div_two, sin_pi_div_two, sin_add_pi, cos_add_pi, sub_zero,
    mul_zero, mul_one, zero_sub, neg_zero, mul_neg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h1⟩

/-- 右半円の面積：中心 (a, 0)，半径 r の円（内部を含む）の x ≥ a の部分の面積は πr²/2。 -/
theorem volume_halfDisc_right {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    volume {p : ℝ × ℝ | a ≤ p.1 ∧ (p.1 - a) ^ 2 + p.2 ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (π * r ^ 2 / 2) := by
  have h := volume_sector_halfPlanes hr (α := -(π / 2)) (β := π / 2) (by linarith [pi_pos])
    (by linarith) (a, 0)
  rw [show r ^ 2 * (π / 2 - -(π / 2)) / 2 = π * r ^ 2 / 2 by ring] at h
  rw [← h]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, cos_pi_div_two, sin_pi_div_two, cos_neg, sin_neg, sub_zero,
    mul_zero, mul_one, zero_sub, mul_neg, neg_neg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h1⟩

/-- `stadium r` は，左半円，縦 2r 横 1 の長方形，右半円に分けられる。 -/
theorem stadium_eq {r : ℝ} (hr : 0 ≤ r) :
    stadium r = {p : ℝ × ℝ | p.1 ≤ 0 ∧ (p.1 - 0) ^ 2 + p.2 ^ 2 ≤ r ^ 2} ∪
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-r) r ∪
      {p : ℝ × ℝ | 1 ≤ p.1 ∧ (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2} := by
  ext ⟨x, y⟩
  simp only [stadium, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Icc, sub_zero]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, h⟩
    rcases le_total x 0 with hx | hx
    · exact Or.inl (Or.inl ⟨hx, by nlinarith⟩)
    rcases le_total 1 x with hx1 | hx1
    · exact Or.inr ⟨hx1, by nlinarith⟩
    · exact Or.inl (Or.inr ⟨⟨hx, hx1⟩,
        abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x - t)]) hr)⟩)
  · rintro ((⟨hx, h⟩ | ⟨⟨hx0, hx1⟩, hy1, hy2⟩) | ⟨hx, h⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h⟩
    · exact ⟨x, ⟨hx0, hx1⟩, by nlinarith⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h⟩

/-- `stadium r` の面積は，長方形の面積 2r と半円2つの面積 πr² の和 2r + πr²。 -/
theorem volume_stadium {r : ℝ} (hr : 0 ≤ r) :
    volume (stadium r) = ENNReal.ofReal (2 * r + π * r ^ 2) := by
  have hM : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-r) r) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hR : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.1 ∧ (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2} := by
    rw [Set.ofPred_and]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).measurableSet
  have h1 : 0 ≤ π * r ^ 2 / 2 := by positivity
  have h2 : 0 ≤ (1 - 0) * (r - -r) := by linarith
  rw [stadium_eq hr, volume_union_of_inter_subset hR (N := {p | p.1 = 1}) ?_ (volume_vertical 1),
    volume_union_of_inter_subset hM (N := {p | p.1 = 0}) ?_ (volume_vertical 0),
    volume_halfDisc_left hr, volume_halfDisc_right hr, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc,
    show 2 * r + π * r ^ 2 = π * r ^ 2 / 2 + (1 - 0) * (r - -r) + π * r ^ 2 / 2 by ring,
    ENNReal.ofReal_add (by linarith) h1, ENNReal.ofReal_add h1 h2,
    ENNReal.ofReal_mul (by norm_num)]
  · rintro ⟨x, y⟩ ⟨⟨hx, -⟩, ⟨hx0, -⟩, -⟩
    exact le_antisymm hx hx0
  · rintro ⟨x, y⟩ ⟨(⟨hx, h⟩ | ⟨⟨-, hx1⟩, -⟩), hx1', -⟩
    · simp only [Set.mem_ofPred_eq] at hx hx1' ⊢
      linarith
    · exact le_antisymm hx1 hx1'

/-- `stadium r` は閉集合の和集合なので可測。 -/
theorem measurableSet_stadium {r : ℝ} (hr : 0 ≤ r) : MeasurableSet (stadium r) := by
  rw [stadium_eq hr, Set.ofPred_and, Set.ofPred_and]
  exact ((((isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))).union (isClosed_Icc.prod isClosed_Icc)).union
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))).measurableSet

/-- 線分 OP（OP = 1）を x 軸上の線分 0 ≤ x ≤ 1 とする直交座標で，円が通過する部分は `stadium r`。 -/
theorem coord_mem_swept_segment (b : OrthonormalBasis (Fin 2) ℝ Plane) (O : Plane) {r : ℝ}
    (hr : 0 ≤ r) (p : ℝ × ℝ) :
    O + (p.1 • b 0 + p.2 • b 1) ∈ swept (segment ℝ O (O + b 0)) r ↔ p ∈ stadium r := by
  rw [coord_mem_swept_segment' b O hr (q₁ := (0, 0)) (q₂ := (1, 0)) (by simp) (by simp) p]
  simp [stadium]

/-- 長さ 1 の線分 AB 上を P が動くとき，円が通過してできる図形は，縦 2r 横 1 の長方形と
半径 r の半円2つに分けられ，面積は 2r + πr²。 -/
theorem volume_swept_segment {r : ℝ} (hr : 0 ≤ r) {A B : Plane} (hAB : dist A B = 1) :
    volume (swept (segment ℝ A B) r) = ENNReal.ofReal (2 * r + π * r ^ 2) := by
  obtain ⟨b, hb, -⟩ := exists_basis_of_angle hAB hAB
  rw [volume_eq_volume_coord b A, show segment ℝ A B = segment ℝ A (A + b 0) by rw [hb]; simp]
  simp only [coord_mem_swept_segment b A hr]
  exact volume_stadium hr

/-- (1) 長さ 1 の線分 AB 上を P が動くとき，円が通過してできる図形の面積は 2r + πr²。 -/
theorem part1 (r : ℝ) (hr₀ : 0 < r) (_hr₁ : r < 1 / 2) (A B : Plane) (hAB : dist A B = 1) :
    (volume (swept (segment ℝ A B) r)).toReal = 2 * r + π * r ^ 2 := by
  rw [volume_swept_segment hr₀.le hAB, ENNReal.toReal_ofReal (by positivity)]

/-! ### (2) 1 辺の長さが 1 の正方形の周 -/

/-- 四角形 ABCD は 1 辺の長さが 1 の正方形：4 辺の長さがすべて 1 で，4 つの角がすべて直角。 -/
def IsUnitSquare (A B C D : Plane) : Prop :=
  dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1 ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- 正方形 ABCD の周：4 辺 AB，BC，CD，DA の和集合。 -/
def perimeter (A B C D : Plane) : Set Plane :=
  segment ℝ A B ∪ segment ℝ B C ∪ segment ℝ C D ∪ segment ℝ D A

/-- 1 辺の長さが 1 の正方形が存在する。 -/
theorem exists_isUnitSquare : ∃ A B C D : Plane, IsUnitSquare A B C D := by
  refine ⟨!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  · rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- 正方形 ABCD では，A を原点，AB，AD の向きを x 軸，y 軸の正の向きとする直交座標がとれ，
B = (1, 0)，D = (0, 1)，C = (1, 1)。 -/
theorem exists_basis_of_isUnitSquare {A B C D : Plane} (hsq : IsUnitSquare A B C D) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ Plane, b 0 = B - A ∧ b 1 = D - A ∧ C - A = b 0 + b 1 := by
  obtain ⟨hAB, -, -, hDA, hA, hB, -, hD⟩ := hsq
  obtain ⟨b, hb0, hb1⟩ := exists_basis_of_angle hAB (by rwa [dist_comm] : dist A D = 1)
  rw [EuclideanGeometry.angle_comm, hA, cos_pi_div_two, sin_pi_div_two, zero_smul, zero_add,
    one_smul] at hb1
  refine ⟨b, hb0, hb1.symm, ?_⟩
  -- ∠ABC = ∠CDA = π/2 より，AC→ の AB，AD の向きの成分はどちらも 1。
  have h1 : ⟪A - B, C - B⟫ = 0 := by
    rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact hB
  have h2 : ⟪C - D, A - D⟫ = 0 := by
    rw [InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact hD
  have hsum := b.sum_repr (C - A)
  simp only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply] at hsum
  have hx : ⟪b 0, C - A⟫ = 1 := by
    rw [show A - B = -b 0 by rw [hb0]; abel, show C - B = (C - A) - b 0 by rw [hb0]; abel,
      inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, b.norm_eq_one] at h1
    linarith
  have hy : ⟪b 1, C - A⟫ = 1 := by
    rw [show A - D = -b 1 by rw [← hb1]; abel, show C - D = (C - A) - b 1 by rw [← hb1]; abel,
      inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, b.norm_eq_one,
      real_inner_comm] at h2
    linarith
  rw [← hsum, hx, hy, one_smul, one_smul]

/-- 証明用：座標平面で，4点 (0, 0)，(1, 0)，(1, 1)，(0, 1) を頂点とする正方形の周上の点を中心とする
半径 r の円（内部を含む）が通過する部分。 -/
def squareBand (r : ℝ) : Set (ℝ × ℝ) :=
  {p | (∃ t ∈ Set.Icc (0 : ℝ) 1, (p.1 - t) ^ 2 + p.2 ^ 2 ≤ r ^ 2) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (p.1 - 1) ^ 2 + (p.2 - t) ^ 2 ≤ r ^ 2) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (p.1 - t) ^ 2 + (p.2 - 1) ^ 2 ≤ r ^ 2) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, p.1 ^ 2 + (p.2 - t) ^ 2 ≤ r ^ 2)}

/-- 証明用：座標平面で，4点 (0, 0)，(1, 0)，(1, 1)，(0, 1) を頂点とする正方形の周および内部の点を中心とする
半径 r の円（内部を含む）が通過する部分（`squareBand r` の外側の境界で囲まれた部分）。 -/
def roundedSquare (r : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, (p.1 - t) ^ 2 + (p.2 - s) ^ 2 ≤ r ^ 2}

/-- 外側の境界で囲まれた部分は，y ≤ 0 の部分（(1) の図形の下半分），縦 1 横 1 + 2r の長方形，
y ≥ 1 の部分（(1) の図形の上半分を y 軸方向に 1 だけ平行移動したもの）に分けられる。 -/
theorem roundedSquare_eq {r : ℝ} (hr : 0 ≤ r) :
    roundedSquare r = stadium r ∩ {p | p.2 ≤ 0} ∪ Set.Icc (-r) (1 + r) ×ˢ Set.Icc (0 : ℝ) 1 ∪
      (fun p : ℝ × ℝ ↦ p + (0, -1)) ⁻¹' (stadium r ∩ {p | 0 ≤ p.2}) := by
  ext ⟨x, y⟩
  simp only [roundedSquare, stadium, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
    Set.mem_prod, Set.mem_Icc, Set.mem_preimage, Prod.mk_add_mk, add_zero]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩
    rcases le_total y 0 with hy | hy
    · exact Or.inl (Or.inl ⟨⟨t, ⟨ht0, ht1⟩, by nlinarith⟩, hy⟩)
    rcases le_total 1 y with hy1 | hy1
    · exact Or.inr ⟨⟨t, ⟨ht0, ht1⟩, by nlinarith⟩, by linarith⟩
    · have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y - s)] :
        (x - t) ^ 2 ≤ r ^ 2) hr)
      exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, hy, hy1⟩)
  · rintro ((⟨⟨t, ht, h⟩, hy⟩ | ⟨⟨hx0, hx1⟩, hy0, hy1⟩) | ⟨⟨t, ht, h⟩, hy⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, t, ht, by simpa using h⟩
    · rcases le_total x 0 with hx | hx
      · exact ⟨y, ⟨hy0, hy1⟩, 0, ⟨le_rfl, zero_le_one⟩, by nlinarith⟩
      rcases le_total 1 x with hx' | hx'
      · exact ⟨y, ⟨hy0, hy1⟩, 1, ⟨zero_le_one, le_rfl⟩, by nlinarith⟩
      · exact ⟨y, ⟨hy0, hy1⟩, x, ⟨hx, hx'⟩, by nlinarith⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, t, ht, by rw [← sub_eq_add_neg] at h; exact h⟩

/-- 外側の境界で囲まれた部分の面積は，長方形の面積 1 + 2r と (1) の図形の面積 2r + πr² の和
1 + 4r + πr²（正方形，縦 r 横 1 の長方形4つ，半径 r の円の面積の和）。 -/
theorem volume_roundedSquare {r : ℝ} (hr : 0 ≤ r) :
    volume (roundedSquare r) = ENNReal.ofReal (1 + 4 * r + π * r ^ 2) := by
  have hU : MeasurableSet (stadium r ∩ {p | 0 ≤ p.2}) :=
    (measurableSet_stadium hr).inter (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hU' : MeasurableSet ((fun p : ℝ × ℝ ↦ p + (0, -1)) ⁻¹' (stadium r ∩ {p | 0 ≤ p.2})) :=
    hU.preimage (by fun_prop)
  have hM : MeasurableSet (Set.Icc (-r) (1 + r) ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  -- 下半分と上半分を合わせると (1) の図形。
  have hLU : volume (stadium r ∩ {p | p.2 ≤ 0}) + volume (stadium r ∩ {p | 0 ≤ p.2}) =
      ENNReal.ofReal (2 * r + π * r ^ 2) := by
    rw [← volume_union_of_inter_subset hU (N := {p | 0 * p.1 + 1 * p.2 = 0}) ?_
      (NyushiMath.volume_line (Or.inr one_ne_zero) 0), ← Set.inter_union_distrib_left,
      Set.inter_eq_left.2, volume_stadium hr]
    · intro p _
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact le_total _ _
    · rintro ⟨x, y⟩ ⟨⟨-, h1⟩, -, h2⟩
      simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
      linarith
  have h1 : (0 : ℝ) ≤ 2 * r + π * r ^ 2 := by positivity
  rw [roundedSquare_eq hr, volume_union_of_inter_subset hU' (N := {p | 0 * p.1 + 1 * p.2 = 1}) ?_
      (NyushiMath.volume_line (Or.inr one_ne_zero) 1),
    volume_union_of_inter_subset hM (N := {p | 0 * p.1 + 1 * p.2 = 0}) ?_
      (NyushiMath.volume_line (Or.inr one_ne_zero) 0),
    measure_preimage_add_right, add_right_comm, hLU, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add h1 (by nlinarith)]
  · congr 1
    ring
  · rintro ⟨x, y⟩ ⟨⟨-, h1⟩, -, h2, -⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
    linarith
  · rintro ⟨x, y⟩ ⟨(⟨-, h1⟩ | ⟨-, -, h1⟩), -, h2⟩
    · simp only [Set.mem_ofPred_eq, Prod.mk_add_mk] at h1 h2 ⊢
      linarith
    · simp only [Set.mem_ofPred_eq, Prod.mk_add_mk] at h1 h2 ⊢
      linarith

/-- r < 1/2 のとき，外側の境界で囲まれた部分は，周上を動く円の通過する部分と，中央の
1 辺の長さ 1 - 2r の正方形の内部（円が通過しない部分）に分けられる。 -/
theorem roundedSquare_eq_union {r : ℝ} (hr : 0 < r) (hr₁ : r < 1 / 2) :
    roundedSquare r = squareBand r ∪ Set.Ioo r (1 - r) ×ˢ Set.Ioo r (1 - r) := by
  ext ⟨x, y⟩
  simp only [roundedSquare, squareBand, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
    Set.mem_Icc, Set.mem_Ioo]
  constructor
  · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩
    have hx2 : (x - t) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (y - s)]
    have hy2 : (y - s) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (x - t)]
    rcases lt_or_ge x 0 with hx | hx
    · -- x < 0：頂点 (0, 0)，(0, 1) または辺 x = 0 上の点が近い。
      have hxx : x ^ 2 ≤ (x - t) ^ 2 := by nlinarith
      rcases lt_or_ge y 0 with hy | hy
      · exact Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by nlinarith⟩)
      rcases le_or_gt y 1 with hy1 | hy1
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨y, ⟨hy, hy1⟩, by nlinarith⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by nlinarith⟩)))
    rcases le_or_gt x 1 with hx1 | hx1
    · rcases lt_or_ge y 0 with hy | hy
      · exact Or.inl (Or.inl ⟨x, ⟨hx, hx1⟩, by nlinarith⟩)
      rcases le_or_gt y 1 with hy1 | hy1
      · -- 正方形の周または内部：周からの距離が r 以下か，中央の正方形の内部にある。
        rcases le_or_gt y r with h1 | h1
        · exact Or.inl (Or.inl ⟨x, ⟨hx, hx1⟩, by nlinarith⟩)
        rcases le_or_gt (1 - r) y with h2 | h2
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨x, ⟨hx, hx1⟩, by nlinarith⟩)))
        rcases le_or_gt x r with h3 | h3
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨y, ⟨hy, hy1⟩, by nlinarith⟩)))
        rcases le_or_gt (1 - r) x with h4 | h4
        · exact Or.inl (Or.inr (Or.inl ⟨y, ⟨hy, hy1⟩, by nlinarith⟩))
        · exact Or.inr ⟨⟨h3, h4⟩, h1, h2⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨x, ⟨hx, hx1⟩, by nlinarith⟩)))
    · -- x > 1：頂点 (1, 0)，(1, 1) または辺 x = 1 上の点が近い。
      have hxx : (x - 1) ^ 2 ≤ (x - t) ^ 2 := by nlinarith
      rcases lt_or_ge y 0 with hy | hy
      · exact Or.inl (Or.inr (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by nlinarith⟩))
      rcases le_or_gt y 1 with hy1 | hy1
      · exact Or.inl (Or.inr (Or.inl ⟨y, ⟨hy, hy1⟩, by nlinarith⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, by nlinarith⟩))
  · rintro ((⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨t, ht, h⟩) | ⟨⟨hx0, hx1⟩, hy0, hy1⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, t, ht, by simpa using h⟩
    · exact ⟨t, ht, 1, ⟨zero_le_one, le_rfl⟩, h⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, t, ht, h⟩
    · exact ⟨t, ht, 0, ⟨le_rfl, zero_le_one⟩, by simpa using h⟩
    · refine ⟨y, ⟨by linarith, by linarith⟩, x, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity

/-- r < 1/2 のとき，正方形の周上を動く円の通過する部分の面積は，外側の境界で囲まれた部分の面積
1 + 4r + πr² から中央の正方形の面積 (1 - 2r)² を引いた 8r + (π - 4)r²。 -/
theorem volume_squareBand {r : ℝ} (hr : 0 < r) (hr₁ : r < 1 / 2) :
    volume (squareBand r) = ENNReal.ofReal (8 * r + (π - 4) * r ^ 2) := by
  have hH : volume (Set.Ioo r (1 - r) ×ˢ Set.Ioo r (1 - r)) =
      ENNReal.ofReal ((1 - 2 * r) ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hsum := volume_roundedSquare hr.le
  rw [roundedSquare_eq_union hr hr₁, volume_union_of_inter_subset
      (measurableSet_Ioo.prod measurableSet_Ioo) (N := ∅) ?_ measure_empty, hH] at hsum
  · rw [eq_ofReal_sub_of_add_eq (by positivity) hsum]
    congr 1
    ring
  · -- 中央の正方形の内部の点は，どの辺上の点からも r より遠い。
    rintro ⟨x, y⟩ ⟨h, ⟨hx0, hx1⟩, hy0, hy1⟩
    simp only [squareBand, Set.mem_ofPred_eq, Set.mem_Icc] at h
    rcases h with ⟨t, -, h⟩ | ⟨t, -, h⟩ | ⟨t, -, h⟩ | ⟨t, -, h⟩
    · nlinarith [sq_nonneg (x - t)]
    · nlinarith [sq_nonneg (y - t)]
    · nlinarith [sq_nonneg (x - t)]
    · nlinarith [sq_nonneg (y - t)]

/-- 正方形 ABCD の周上を P が動くとき，円が通過してできる図形の面積は，外側の境界で囲まれた部分の面積
1 + 4r + πr² から中央の 1 辺の長さ 1 - 2r の正方形の面積を引いた 8r + (π - 4)r²。 -/
theorem volume_swept_perimeter {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 2) {A B C D : Plane}
    (hsq : IsUnitSquare A B C D) :
    volume (swept (perimeter A B C D) r) = ENNReal.ofReal (8 * r + (π - 4) * r ^ 2) := by
  obtain ⟨b, hb0, hb1, hC⟩ := exists_basis_of_isUnitSquare hsq
  have hA' : A = A + (((0 : ℝ), (0 : ℝ)).1 • b 0 + ((0 : ℝ), (0 : ℝ)).2 • b 1) := by simp
  have hB' : B = A + (((1 : ℝ), (0 : ℝ)).1 • b 0 + ((1 : ℝ), (0 : ℝ)).2 • b 1) := by simp [hb0]
  have hC' : C = A + (((1 : ℝ), (1 : ℝ)).1 • b 0 + ((1 : ℝ), (1 : ℝ)).2 • b 1) := by
    simp only [one_smul]; rw [← hC]; abel
  have hD' : D = A + (((0 : ℝ), (1 : ℝ)).1 • b 0 + ((0 : ℝ), (1 : ℝ)).2 • b 1) := by simp [hb1]
  rw [volume_eq_volume_coord b A, ← volume_squareBand hr₀ hr₁]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, perimeter, swept_union, Set.mem_union]
  rw [coord_mem_swept_segment' b A hr₀.le hA' hB' p, coord_mem_swept_segment' b A hr₀.le hB' hC' p,
    segment_symm ℝ C D, coord_mem_swept_segment' b A hr₀.le hD' hC' p, segment_symm ℝ D A,
    coord_mem_swept_segment' b A hr₀.le hA' hD' p]
  simp [squareBand, or_assoc]

/-- (2) 1 辺の長さが 1 の正方形 ABCD の周上を P が動くとき，円が通過してできる図形の面積は
8r + (π - 4)r²。 -/
theorem part2 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (A B C D : Plane)
    (hsq : IsUnitSquare A B C D) :
    (volume (swept (perimeter A B C D) r)).toReal = 8 * r + (π - 4) * r ^ 2 := by
  rw [volume_swept_perimeter hr₀ hr₁ hsq, ENNReal.toReal_ofReal (by nlinarith [pi_gt_three])]

/-! ### (3) 折れ線 ABC -/

/-- 折れ線の条件：AB = BC = 1，∠ABC = 2θ。 -/
def Setting (A B C : Plane) (θ : ℝ) : Prop :=
  dist A B = 1 ∧ dist B C = 1 ∧ ∠ A B C = 2 * θ

/-- 3 点 A，B，C を順に線分で結んでできる折れ線：線分 AB と線分 BC の和集合。 -/
def polyline (A B C : Plane) : Set Plane := segment ℝ A B ∪ segment ℝ B C

/-- π/4 < θ < π/2 のとき，AB = BC = 1，∠ABC = 2θ となる 3 点 A，B，C が存在する。 -/
theorem exists_setting (θ : ℝ) (hθ₁ : π / 4 < θ) (hθ₂ : θ < π / 2) :
    ∃ A B C : Plane, Setting A B C θ := by
  refine ⟨!₂[1, 0], !₂[0, 0], !₂[cos (2 * θ), sin (2 * θ)], ?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]
  · have hA : ‖(!₂[1, 0] : Plane) - !₂[0, 0]‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    have hC : ‖(!₂[cos (2 * θ), sin (2 * θ)] : Plane) - !₂[0, 0]‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, hA, hC]
    simp only [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, sub_zero, RCLike.inner_apply, ringHom_apply,
      mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, mul_zero, add_zero, div_one]
    exact arccos_cos (by linarith [pi_pos]) (by linarith)

/-- 直角三角形の面積：0 < θ < π/2 のとき，0 ≤ x，y ≤ r，x sin θ ≤ y cos θ の部分
（3点 (0, 0)，(0, r)，(r/tan θ, r) を頂点とする直角三角形）の面積は r²/(2 tan θ)。 -/
theorem volume_cutTriangle {r θ : ℝ} (hr : 0 ≤ r) (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ r ∧ p.1 * sin θ ≤ p.2 * cos θ} =
      ENNReal.ofReal (r ^ 2 / (2 * tan θ)) := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  have htan : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  have hset : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ r ∧ p.1 * sin θ ≤ p.2 * cos θ} =
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 r ∧
        p.1 ∈ Set.Icc ((fun _ ↦ (0 : ℝ)) p.2) ((fun y ↦ y / tan θ) p.2)} := by
    ext ⟨x, y⟩
    have hiff : x ≤ y / tan θ ↔ x * sin θ ≤ y * cos θ := by
      rw [le_div_iff₀ htan, tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ hcos]
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, hiff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨nonneg_of_mul_nonneg_left (le_trans (mul_nonneg h1 hsin.le) h3) hcos, h2⟩, h1, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h3, h2, h4⟩
  have harea := NyushiMath.area_between_y (f := fun _ ↦ (0 : ℝ)) (g := fun y ↦ y / tan θ)
    measurable_const (by fun_prop) hr continuous_const.integrableOn_Icc
    (continuous_id.div_const _).integrableOn_Icc (fun y hy ↦ div_nonneg hy.1 htan.le)
  -- 三角形は縦 r 横 r/tan θ の長方形に含まれるので，面積は有限。
  have hfin : volume {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 r ∧
      p.1 ∈ Set.Icc ((fun _ ↦ (0 : ℝ)) p.2) ((fun y ↦ y / tan θ) p.2)} ≠ ⊤ := by
    refine ((measure_mono (t := Set.Icc 0 (r / tan θ) ×ˢ Set.Icc 0 r) ?_).trans_lt ?_).ne
    · rintro ⟨x, y⟩ ⟨⟨hy0, hy1⟩, hx0, hx1⟩
      exact ⟨⟨hx0, hx1.trans (div_le_div_of_nonneg_right hy1 htan.le)⟩, hy0, hy1⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [hset, ← ENNReal.ofReal_toReal hfin, harea]
  simp only [sub_zero]
  rw [intervalIntegral.integral_div, integral_id]
  congr 1
  field_simp
  ring

/-- 扇形の面積：0 < θ ≤ π/2 のとき，原点を中心とする半径 r の円（内部を含む）の x ≤ 0，
x sin θ ≤ y cos θ の部分（偏角 π/2 から π + θ までの扇形）の面積は ½r²(π/2 + θ)。 -/
theorem volume_cutSector {r θ : ℝ} (hr : 0 ≤ r) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ π / 2) :
    volume {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 * sin θ ≤ p.2 * cos θ} =
      ENNReal.ofReal (r ^ 2 * (π / 2 + θ) / 2) := by
  have h := volume_sector_halfPlanes hr (α := π / 2) (β := θ + π) (by linarith [pi_pos])
    (by linarith) (0, 0)
  rw [show r ^ 2 * (θ + π - π / 2) / 2 = r ^ 2 * (π / 2 + θ) / 2 by ring] at h
  rw [← h]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, cos_pi_div_two, sin_pi_div_two, sin_add_pi, cos_add_pi, sub_zero,
    mul_zero, mul_one, zero_sub, mul_neg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h1, by linarith⟩

/-- 0 < θ < π/2，r ≤ tan θ のとき，`stadium r` のうち直線 x sin θ = y cos θ の上側は，
直角三角形と扇形に分けられ，面積は r²/(2 tan θ) + ½r²(π/2 + θ)。 -/
theorem volume_stadium_cut {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hrθ : r ≤ tan θ) :
    volume (stadium r ∩ {p | p.1 * sin θ ≤ p.2 * cos θ}) =
      ENNReal.ofReal ((1 / tan θ + π / 2 + θ) * r ^ 2 / 2) := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  have htan : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  have hrc : r * cos θ ≤ sin θ := by
    rw [tan_eq_sin_div_cos, le_div_iff₀ hcos] at hrθ
    exact hrθ
  have hset : stadium r ∩ {p | p.1 * sin θ ≤ p.2 * cos θ} =
      {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ p.1 * sin θ ≤ p.2 * cos θ} ∪
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ r ∧ p.1 * sin θ ≤ p.2 * cos θ} := by
    ext ⟨x, y⟩
    simp only [stadium, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨⟨t, ⟨ht0, ht1⟩, h⟩, hc⟩
      rcases le_total x 0 with hx | hx
      · exact Or.inl ⟨hx, by nlinarith, hc⟩
      · exact Or.inr ⟨hx, by nlinarith [sq_nonneg (x - t)], hc⟩
    · rintro (⟨hx, h, hc⟩ | ⟨hx, hy, hc⟩)
      · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h⟩, hc⟩
      · have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_left (le_trans (mul_nonneg hx hsin.le) hc) hcos
        have hx1 : x ≤ 1 := by
          have : x * sin θ ≤ 1 * sin θ := by nlinarith
          exact le_of_mul_le_mul_right this hsin
        exact ⟨⟨x, ⟨hx, hx1⟩, by nlinarith⟩, hc⟩
  have hT : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ r ∧ p.1 * sin θ ≤ p.2 * cos θ} := by
    rw [Set.ofPred_and, Set.ofPred_and]
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
      (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))).measurableSet
  rw [hset, volume_union_of_inter_subset hT (N := {p | p.1 = 0}) ?_ (volume_vertical 0),
    volume_cutSector hr.le hθ₀ hθ₁.le, volume_cutTriangle hr.le hθ₀ hθ₁,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · congr 1
    field_simp
    ring
  · rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hx0, -⟩
    exact le_antisymm hx hx0

/-- 0 < θ < π/2，r ≤ tan θ のとき，`stadium r` のうち直線 x sin θ = y cos θ の下側の面積は，
全体の面積から上側の面積を引いた (2r + πr²) - r²/(2 tan θ) - ½r²(π/2 + θ)。 -/
theorem volume_stadium_inter_halfPlane {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hrθ : r ≤ tan θ) :
    volume (stadium r ∩ {p | p.2 * cos θ ≤ p.1 * sin θ}) =
      ENNReal.ofReal (2 * r + (3 * π / 4 - θ / 2 - 1 / (2 * tan θ)) * r ^ 2) := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  have htan : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  have hG : MeasurableSet (stadium r ∩ {p | p.1 * sin θ ≤ p.2 * cos θ}) :=
    (measurableSet_stadium hr.le).inter (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hunion : stadium r = stadium r ∩ {p | p.2 * cos θ ≤ p.1 * sin θ} ∪
      stadium r ∩ {p | p.1 * sin θ ≤ p.2 * cos θ} := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2]
    intro p _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact le_total _ _
  have hsum := volume_stadium hr.le
  rw [hunion, volume_union_of_inter_subset hG (N := {p | sin θ * p.1 + -cos θ * p.2 = 0}) ?_
    (NyushiMath.volume_line (Or.inl hsin.ne') 0), volume_stadium_cut hr hθ₀ hθ₁ hrθ] at hsum
  · rw [eq_ofReal_sub_of_add_eq (by positivity) hsum]
    congr 1
    field_simp
    ring
  · rintro ⟨x, y⟩ ⟨⟨-, h1⟩, -, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
    linarith

/-- 2点 (1, 0)，(cos 2θ, sin 2θ) からの距離の2乗の差：点 (x, y) について
{(x - cos 2θ)² + (y - sin 2θ)²} - {(x - 1)² + y²} = 4 sin θ (x sin θ - y cos θ)。
したがって，2点から等距離の点は直線 x sin θ = y cos θ 上にある。 -/
theorem sub_sq_bisector (θ x y : ℝ) :
    (x - cos (2 * θ)) ^ 2 + (y - sin (2 * θ)) ^ 2 - ((x - 1) ^ 2 + (y - 0) ^ 2) =
      4 * sin θ * (x * sin θ - y * cos θ) := by
  rw [cos_two_mul', sin_two_mul]
  linear_combination (-2 * x + sin θ ^ 2 + cos θ ^ 2 + 1) * sin_sq_add_cos_sq θ

/-- OP = OQ = 1，∠POQ = 2θ（0 < θ < π/2，r ≤ tan θ）のとき，線分 OP 上を動く円の通過する部分のうち，
∠POQ の二等分線で分けた P の側（P が Q より遠くない点全体）にある部分は，(1) の図形から
直角三角形と中心角 π/2 + θ の扇形を除いたもので，面積は
(2r + πr²) - r²/(2 tan θ) - ½r²(π/2 + θ)。 -/
theorem volume_swept_segment_inter {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hrθ : r ≤ tan θ) {O P Q : Plane} (hP : dist O P = 1) (hQ : dist O Q = 1)
    (hang : ∠ P O Q = 2 * θ) :
    volume (swept (segment ℝ O P) r ∩ {X | dist X P ≤ dist X Q}) =
      ENNReal.ofReal (2 * r + (3 * π / 4 - θ / 2 - 1 / (2 * tan θ)) * r ^ 2) := by
  obtain ⟨b, hb0, hQ'⟩ := exists_basis_of_angle hP hQ
  rw [hang] at hQ'
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  rw [volume_eq_volume_coord b O, ← volume_stadium_inter_halfPlane hr hθ₀ hθ₁ hrθ]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  -- 座標は P = (1, 0)，Q = (cos 2θ, sin 2θ)。
  rw [show segment ℝ O P = segment ℝ O (O + b 0) by rw [hb0]; simp,
    coord_mem_swept_segment b O hr.le p,
    dist_coord_le_iff b O (q₁ := (1, 0)) (q₂ := (cos (2 * θ), sin (2 * θ))) (by simp [hb0])
      (by rw [← hQ']; abel) p]
  refine and_congr_right fun _ ↦ ?_
  rw [← sub_nonneg, sub_sq_bisector, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

/-- AB = BC のとき，折れ線 ABC 上を動く円の通過する部分のうち，∠ABC の二等分線で分けた A の側
（A が C より遠くない点全体）にある部分は，線分 BA 上を動く円の通過する部分
（線分 BC 上の点より，二等分線に関して対称な線分 BA 上の点の方が近い）。 -/
theorem swept_polyline_inter {r : ℝ} {A B C : Plane} (h : dist B A = dist B C) :
    swept (polyline A B C) r ∩ {X | dist X A ≤ dist X C} =
      swept (segment ℝ B A) r ∩ {X | dist X A ≤ dist X C} := by
  rw [polyline, swept_union, segment_symm ℝ A B]
  ext X
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1 | h1, hX⟩
    · exact ⟨h1, hX⟩
    · exact ⟨mem_swept_segment_of_dist_le h hX h1, hX⟩
  · rintro ⟨h1, hX⟩
    exact ⟨Or.inl h1, hX⟩

/-- (3) AB = BC = 1，∠ABC = 2θ（π/4 < θ < π/2）の折れ線 ABC 上を P が動くとき，
円が通過してできる図形の面積は 4r + (3π/2 - θ - 1/tan θ)r²。 -/
theorem part3 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (θ : ℝ) (hθ₁ : π / 4 < θ)
    (hθ₂ : θ < π / 2) (A B C : Plane) (h : Setting A B C θ) :
    (volume (swept (polyline A B C) r)).toReal =
      4 * r + (3 * π / 2 - θ - 1 / tan θ) * r ^ 2 := by
  obtain ⟨hAB, hBC, hang⟩ := h
  have hθ₀ : 0 < θ := by linarith [pi_pos]
  have hBA : dist B A = 1 := by rw [dist_comm]; exact hAB
  have htan : 1 < tan θ := by
    rw [← tan_pi_div_four]
    exact tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) hθ₂ hθ₁
  -- 図形は ∠ABC の二等分線に関して対称で，二等分線で合同な2つの部分に分けられる。
  have h₁ : volume (swept (polyline A B C) r ∩ {X | dist X A ≤ dist X C}) =
      ENNReal.ofReal (2 * r + (3 * π / 4 - θ / 2 - 1 / (2 * tan θ)) * r ^ 2) := by
    rw [swept_polyline_inter (by rw [hBA, hBC]),
      volume_swept_segment_inter hr₀ hθ₀ hθ₂ (by linarith) hBA hBC hang]
  have h₂ : volume (swept (polyline A B C) r ∩ {X | dist X C ≤ dist X A}) =
      ENNReal.ofReal (2 * r + (3 * π / 4 - θ / 2 - 1 / (2 * tan θ)) * r ^ 2) := by
    rw [show polyline A B C = polyline C B A by
        rw [polyline, polyline, segment_symm ℝ A B, segment_symm ℝ B C, Set.union_comm],
      swept_polyline_inter (by rw [hBA, hBC]),
      volume_swept_segment_inter hr₀ hθ₀ hθ₂ (by linarith) hBC hBA
        (by rw [EuclideanGeometry.angle_comm]; exact hang)]
  -- 二等分線（線分 AC の垂直二等分線）の面積は 0。
  have hAC : A ≠ C := by
    rintro rfl
    rw [EuclideanGeometry.angle_self_of_ne (dist_ne_zero.1 (by rw [hAB]; exact one_ne_zero))]
      at hang
    linarith [pi_pos]
  have hK : IsClosed (swept (polyline A B C) r) :=
    isClosed_swept ((isCompact_segment' A B).union (isCompact_segment' B C)) hr₀.le
  have hunion : swept (polyline A B C) r =
      swept (polyline A B C) r ∩ {X | dist X A ≤ dist X C} ∪
        swept (polyline A B C) r ∩ {X | dist X C ≤ dist X A} := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2]
    intro X _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact le_total _ _
  have hv : 0 ≤ 2 * r + (3 * π / 4 - θ / 2 - 1 / (2 * tan θ)) * r ^ 2 := by
    have h1 : 1 / (2 * tan θ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : 0 ≤ 3 * π / 4 - θ / 2 - 1 / (2 * tan θ) := by linarith [pi_gt_three]
    positivity
  rw [hunion, volume_union_of_inter_subset
      (hK.inter (isClosed_le (by fun_prop) (by fun_prop))).measurableSet ?_
      (volume_perpBisector hAC), h₁, h₂, ← ENNReal.ofReal_add hv hv,
    ENNReal.toReal_ofReal (by linarith)]
  · have : tan θ ≠ 0 := by positivity
    field_simp
    ring
  · rintro X ⟨⟨-, h1⟩, -, h2⟩
    exact le_antisymm h1 h2

namespace Alt.Symmetry

/-- r < 1/2 のとき，`stadium r` のうち2直線 y = x，y = 1 - x の下側の面積は，全体の面積から
2直線の上側の面積を引いた (2r + πr²) - 2{r²/2 + ½r²(π/2 + π/4)} = 2r + (π/4 - 1)r²。 -/
theorem volume_stadium_inter_square {r : ℝ} (hr : 0 < r) (hr₁ : r < 1 / 2) :
    volume (stadium r ∩ {p | p.2 ≤ p.1 ∧ p.2 ≤ 1 - p.1}) =
      ENNReal.ofReal (2 * r + (π / 4 - 1) * r ^ 2) := by
  have hs2 : (0 : ℝ) < √2 / 2 := by positivity
  -- 直線 y = x の上側
  have hG₀ : volume (stadium r ∩ {p | p.1 ≤ p.2}) =
      ENNReal.ofReal ((1 + 3 * π / 4) * r ^ 2 / 2) := by
    have h := volume_stadium_cut hr (θ := π / 4) (by positivity) (by linarith [pi_pos])
      (by rw [tan_pi_div_four]; linarith)
    rw [tan_pi_div_four, sin_pi_div_four, cos_pi_div_four,
      show (1 / 1 + π / 2 + π / 4) * r ^ 2 / 2 = (1 + 3 * π / 4) * r ^ 2 / 2 by ring] at h
    rw [← h]
    congr 2
    ext p
    exact (mul_le_mul_iff_left₀ hs2).symm
  have hG₀m : MeasurableSet (stadium r ∩ {p | p.1 ≤ p.2}) :=
    (measurableSet_stadium hr.le).inter (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  -- 直線 y = 1 - x の上側は，直線 x = 1/2 に関して対称な部分
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) :=
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).prod (MeasurePreserving.id volume)
  have hG₁e : stadium r ∩ {p | 1 - p.1 ≤ p.2} =
      (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)) ⁻¹' (stadium r ∩ {p | p.1 ≤ p.2}) := by
    ext ⟨x, y⟩
    simp only [stadium, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, h⟩
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, by nlinarith⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, h⟩
      exact ⟨1 - t, ⟨by linarith, by linarith⟩, by nlinarith⟩
  have hG₁ : volume (stadium r ∩ {p | 1 - p.1 ≤ p.2}) =
      ENNReal.ofReal ((1 + 3 * π / 4) * r ^ 2 / 2) := by
    rw [hG₁e, hmp.measure_preimage hG₀m.nullMeasurableSet, hG₀]
  have hG₁m : MeasurableSet (stadium r ∩ {p | 1 - p.1 ≤ p.2}) :=
    (measurableSet_stadium hr.le).inter (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hunion : stadium r = stadium r ∩ {p | p.2 ≤ p.1 ∧ p.2 ≤ 1 - p.1} ∪
      stadium r ∩ {p | p.1 ≤ p.2} ∪ stadium r ∩ {p | 1 - p.1 ≤ p.2} := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left, Set.inter_eq_left.2]
    rintro ⟨x, y⟩ -
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases le_total x y with h | h
    · exact Or.inl (Or.inr h)
    rcases le_total (1 - x) y with h' | h'
    · exact Or.inr h'
    · exact Or.inl (Or.inl ⟨h, h'⟩)
  have hsum := volume_stadium hr.le
  have hv : 0 ≤ (1 + 3 * π / 4) * r ^ 2 / 2 := by positivity
  rw [hunion, volume_union_of_inter_subset hG₁m (N := {p | 1 * p.1 + 1 * p.2 = 1}) ?_
      (NyushiMath.volume_line (Or.inl one_ne_zero) 1),
    volume_union_of_inter_subset hG₀m (N := {p | 1 * p.1 + -1 * p.2 = 0}) ?_
      (NyushiMath.volume_line (Or.inl one_ne_zero) 0), hG₀, hG₁, add_assoc,
    ← ENNReal.ofReal_add hv hv] at hsum
  · rw [eq_ofReal_sub_of_add_eq (by positivity) hsum]
    congr 1
    ring
  · rintro ⟨x, y⟩ ⟨⟨-, h1, -⟩, -, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
    linarith
  · rintro ⟨x, y⟩ ⟨(⟨-, -, h1⟩ | ⟨⟨t, -, hs⟩, h1⟩), -, h2⟩
    · simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
      linarith
    · simp only [Set.mem_ofPred_eq] at h1 h2 hs ⊢
      nlinarith [sq_nonneg (x - t)]

/-- 正方形 ABCD で，辺 AB 上を動く円の通過する部分のうち，2本の対角線で分けた辺 AB の側
（A が C より遠くなく，B が D より遠くない点全体）にある部分は，(1) の図形から
両端の直角二等辺三角形と中心角 3π/4 の扇形を除いたもので，面積は 2r + (π/4 - 1)r²。 -/
theorem volume_swept_side {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 2) {A B C D : Plane}
    (hsq : IsUnitSquare A B C D) :
    volume (swept (segment ℝ A B) r ∩ {X | dist X A ≤ dist X C ∧ dist X B ≤ dist X D}) =
      ENNReal.ofReal (2 * r + (π / 4 - 1) * r ^ 2) := by
  obtain ⟨b, hb0, hb1, hC⟩ := exists_basis_of_isUnitSquare hsq
  rw [volume_eq_volume_coord b A, ← volume_stadium_inter_square hr₀ hr₁]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [show segment ℝ A B = segment ℝ A (A + b 0) by rw [hb0]; simp,
    coord_mem_swept_segment b A hr₀.le p,
    dist_coord_le_iff b A (q₁ := (0, 0)) (q₂ := (1, 1)) (by simp)
      (by simp only [one_smul]; rw [← hC]; abel) p,
    dist_coord_le_iff b A (q₁ := (1, 0)) (q₂ := (0, 1)) (by simp [hb0]) (by simp [hb1]) p]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- 正方形 ABCD の周上を動く円の通過する部分のうち，2本の対角線で分けた辺 AB の側にある部分は，
辺 AB 上を動く円の通過する部分（ほかの辺上の点より，対角線に関して対称な辺 AB 上の点の方が近い）。 -/
theorem swept_perimeter_inter {r : ℝ} {A B C D : Plane} (hsq : IsUnitSquare A B C D) :
    swept (perimeter A B C D) r ∩ {X | dist X A ≤ dist X C ∧ dist X B ≤ dist X D} =
      swept (segment ℝ A B) r ∩ {X | dist X A ≤ dist X C ∧ dist X B ≤ dist X D} := by
  obtain ⟨hAB, hBC, hCD, hDA, -⟩ := hsq
  rw [perimeter, swept_union, swept_union, swept_union]
  ext X
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
  have hDA' : ∀ {r : ℝ}, X ∈ swept (segment ℝ D A) r → dist X B ≤ dist X D →
      X ∈ swept (segment ℝ A B) r := by
    intro r h hBD
    rw [segment_symm] at h
    exact mem_swept_segment_of_dist_le (by rw [hAB, dist_comm, hDA]) hBD h
  constructor
  · rintro ⟨((h | h) | h) | h, hAC, hBD⟩
    · exact ⟨h, hAC, hBD⟩
    · have := mem_swept_segment_of_dist_le (P := A) (by rw [dist_comm, hAB, hBC]) hAC h
      rw [segment_symm] at this
      exact ⟨this, hAC, hBD⟩
    · rw [segment_symm] at h
      have := mem_swept_segment_of_dist_le (P := A) (by rw [hDA, dist_comm, hCD]) hAC h
      exact ⟨hDA' this hBD, hAC, hBD⟩
    · exact ⟨hDA' h hBD, hAC, hBD⟩
  · rintro ⟨h, hAC, hBD⟩
    exact ⟨Or.inl (Or.inl (Or.inl h)), hAC, hBD⟩

/-- 正方形 ABCD の周上を動く円の通過する部分のうち，2本の対角線で分けた辺 AB の側にある部分の面積は
2r + (π/4 - 1)r²。 -/
theorem volume_swept_perimeter_inter {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1 / 2) {A B C D : Plane}
    (hsq : IsUnitSquare A B C D) :
    volume (swept (perimeter A B C D) r ∩ {X | dist X A ≤ dist X C ∧ dist X B ≤ dist X D}) =
      ENNReal.ofReal (2 * r + (π / 4 - 1) * r ^ 2) := by
  rw [swept_perimeter_inter hsq, volume_swept_side hr₀ hr₁ hsq]

/-- (2) 別解（対称性）：1 辺の長さが 1 の正方形 ABCD の周上を P が動くとき，円が通過してできる図形の面積は
8r + (π - 4)r²。図形を2本の対角線で合同な4つの部分に分ける。 -/
theorem part2 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (A B C D : Plane)
    (hsq : IsUnitSquare A B C D) :
    (volume (swept (perimeter A B C D) r)).toReal = 8 * r + (π - 4) * r ^ 2 := by
  obtain ⟨hAB, hBC, hCD, hDA, hA, hB, hC, hD⟩ := id hsq
  -- 図形は2本の対角線で合同な4つの部分に分けられる。
  have h₁ := volume_swept_perimeter_inter hr₀ hr₁ hsq
  have h₂ := volume_swept_perimeter_inter hr₀ hr₁
    (⟨hBC, hCD, hDA, hAB, hB, hC, hD, hA⟩ : IsUnitSquare B C D A)
  have h₃ := volume_swept_perimeter_inter hr₀ hr₁
    (⟨hCD, hDA, hAB, hBC, hC, hD, hA, hB⟩ : IsUnitSquare C D A B)
  have h₄ := volume_swept_perimeter_inter hr₀ hr₁
    (⟨hDA, hAB, hBC, hCD, hD, hA, hB, hC⟩ : IsUnitSquare D A B C)
  rw [show perimeter B C D A = perimeter A B C D by unfold perimeter; ac_rfl] at h₂
  rw [show perimeter C D A B = perimeter A B C D by unfold perimeter; ac_rfl] at h₃
  rw [show perimeter D A B C = perimeter A B C D by unfold perimeter; ac_rfl] at h₄
  -- 対角線（線分 AC，BD の垂直二等分線）の面積は 0。
  have hAC : A ≠ C := by
    rintro rfl
    rw [EuclideanGeometry.angle_self_of_ne (dist_ne_zero.1 (by rw [hAB]; exact one_ne_zero))] at hB
    linarith [pi_pos]
  have hBD : B ≠ D := by
    rintro rfl
    rw [EuclideanGeometry.angle_self_of_ne (dist_ne_zero.1 (by rw [hBC]; exact one_ne_zero))] at hC
    linarith [pi_pos]
  have hN : volume ({X : Plane | dist X A = dist X C} ∪ {X | dist X B = dist X D}) = 0 :=
    measure_union_null (volume_perpBisector hAC) (volume_perpBisector hBD)
  have hK : IsClosed (swept (perimeter A B C D) r) :=
    isClosed_swept ((((isCompact_segment' A B).union (isCompact_segment' B C)).union
      (isCompact_segment' C D)).union (isCompact_segment' D A)) hr₀.le
  have hW (P Q R S : Plane) : MeasurableSet
      (swept (perimeter A B C D) r ∩ {X | dist X P ≤ dist X Q ∧ dist X R ≤ dist X S}) := by
    rw [Set.ofPred_and]
    exact (hK.inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))).measurableSet
  have hunion : swept (perimeter A B C D) r =
      swept (perimeter A B C D) r ∩ {X | dist X A ≤ dist X C ∧ dist X B ≤ dist X D} ∪
      swept (perimeter A B C D) r ∩ {X | dist X B ≤ dist X D ∧ dist X C ≤ dist X A} ∪
      swept (perimeter A B C D) r ∩ {X | dist X C ≤ dist X A ∧ dist X D ≤ dist X B} ∪
      swept (perimeter A B C D) r ∩ {X | dist X D ≤ dist X B ∧ dist X A ≤ dist X C} := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
      ← Set.inter_union_distrib_left, Set.inter_eq_left.2]
    intro X _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases le_total (dist X A) (dist X C) with h | h <;>
      rcases le_total (dist X B) (dist X D) with h' | h'
    · exact Or.inl (Or.inl (Or.inl ⟨h, h'⟩))
    · exact Or.inr ⟨h', h⟩
    · exact Or.inl (Or.inl (Or.inr ⟨h', h⟩))
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  have hv : 0 ≤ 2 * r + (π / 4 - 1) * r ^ 2 := by nlinarith [pi_gt_three]
  rw [hunion, volume_union_of_inter_subset (hW D B A C) ?_ hN,
    volume_union_of_inter_subset (hW C A D B) ?_ hN,
    volume_union_of_inter_subset (hW B D C A) ?_ hN, h₁, h₂, h₃, h₄,
    ← ENNReal.ofReal_add hv hv, ← ENNReal.ofReal_add (by linarith) hv,
    ← ENNReal.ofReal_add (by linarith) hv, ENNReal.toReal_ofReal (by linarith)]
  · ring
  · rintro X ⟨⟨-, h1, -⟩, -, -, h2⟩
    exact Or.inl (le_antisymm h1 h2)
  · rintro X ⟨(⟨-, h1, -⟩ | ⟨-, h1, -⟩), -, h2, h3⟩
    · exact Or.inl (le_antisymm h1 h2)
    · exact Or.inr (le_antisymm h1 h3)
  · rintro X ⟨((⟨-, -, h1⟩ | ⟨-, h1, -⟩) | ⟨-, h1, -⟩), -, h2, h3⟩
    · exact Or.inr (le_antisymm h1 h2)
    · exact Or.inr (le_antisymm h1 h2)
    · exact Or.inl (le_antisymm h3 h1)

end Alt.Symmetry

namespace Alt.InclusionExclusion

/-- OP = OQ = 1，∠POQ = 2θ（0 < θ < π/2，r ≤ tan θ）のとき，線分 OP 上を動く円の通過する部分のうち，
∠POQ の二等分線で分けた Q の側（Q が P より遠くない点全体）にある部分は，直角三角形と
中心角 π/2 + θ の扇形に分けられ，面積は r²/(2 tan θ) + ½r²(π/2 + θ)。 -/
theorem volume_swept_segment_cut {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hrθ : r ≤ tan θ) {O P Q : Plane} (hP : dist O P = 1) (hQ : dist O Q = 1)
    (hang : ∠ P O Q = 2 * θ) :
    volume (swept (segment ℝ O P) r ∩ {X | dist X Q ≤ dist X P}) =
      ENNReal.ofReal ((1 / tan θ + π / 2 + θ) * r ^ 2 / 2) := by
  obtain ⟨b, hb0, hQ'⟩ := exists_basis_of_angle hP hQ
  rw [hang] at hQ'
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
  rw [volume_eq_volume_coord b O, ← volume_stadium_cut hr hθ₀ hθ₁ hrθ]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  -- 座標は P = (1, 0)，Q = (cos 2θ, sin 2θ)。
  rw [show segment ℝ O P = segment ℝ O (O + b 0) by rw [hb0]; simp,
    coord_mem_swept_segment b O hr.le p,
    dist_coord_le_iff b O (q₁ := (cos (2 * θ), sin (2 * θ))) (q₂ := (1, 0))
      (by rw [← hQ']; abel) (by simp [hb0]) p]
  refine and_congr_right fun _ ↦ ?_
  rw [← sub_nonpos, sub_sq_bisector]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hsin (sub_pos.2 hc)]
  · intro h
    nlinarith [mul_nonneg hsin.le (sub_nonneg.2 h)]

/-- AB = BC = 1，∠ABC = 2θ のとき，線分 BA，BC 上を動く円の通過する部分の重なりは，∠ABC の二等分線で
分けたそれぞれの側で直角三角形と中心角 π/2 + θ の扇形に分けられ（合わせると，たこ形と
中心角 π + 2θ の扇形），面積は r²/tan θ + ½r²(π + 2θ)。 -/
theorem volume_swept_inter {r θ : ℝ} (hr : 0 < r) (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2)
    (hrθ : r ≤ tan θ) {A B C : Plane} (hBA : dist B A = 1) (hBC : dist B C = 1)
    (hang : ∠ A B C = 2 * θ) :
    volume (swept (segment ℝ B A) r ∩ swept (segment ℝ B C) r) =
      ENNReal.ofReal ((1 / tan θ + π / 2 + θ) * r ^ 2) := by
  have htan : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ₀ hθ₁
  have hAC : A ≠ C := by
    rintro rfl
    rw [EuclideanGeometry.angle_self_of_ne (dist_ne_zero.1 (by rw [dist_comm, hBA]; simp))]
      at hang
    linarith
  -- 二等分線の A の側では線分 BA 上の点の方が近く，C の側では線分 BC 上の点の方が近い。
  have hset : swept (segment ℝ B A) r ∩ swept (segment ℝ B C) r =
      swept (segment ℝ B C) r ∩ {X | dist X A ≤ dist X C} ∪
        swept (segment ℝ B A) r ∩ {X | dist X C ≤ dist X A} := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total (dist X A) (dist X C) with h | h
      · exact Or.inl ⟨h2, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h⟩ | ⟨h1, h⟩)
      · exact ⟨mem_swept_segment_of_dist_le (by rw [hBA, hBC]) h h1, h1⟩
      · exact ⟨h1, mem_swept_segment_of_dist_le (by rw [hBA, hBC]) h h1⟩
  have hm : MeasurableSet (swept (segment ℝ B A) r ∩ {X | dist X C ≤ dist X A}) :=
    ((isClosed_swept (isCompact_segment' B A) hr.le).inter
      (isClosed_le (by fun_prop) (by fun_prop))).measurableSet
  have hv : 0 ≤ (1 / tan θ + π / 2 + θ) * r ^ 2 / 2 := by positivity
  rw [hset, volume_union_of_inter_subset hm ?_ (volume_perpBisector hAC),
    volume_swept_segment_cut hr hθ₀ hθ₁ hrθ hBC hBA
      (by rw [EuclideanGeometry.angle_comm]; exact hang),
    volume_swept_segment_cut hr hθ₀ hθ₁ hrθ hBA hBC hang, ← ENNReal.ofReal_add hv hv]
  · congr 1
    ring
  · rintro X ⟨⟨-, h1⟩, -, h2⟩
    exact le_antisymm h1 h2

/-- (3) 別解（和集合の面積）：AB = BC = 1，∠ABC = 2θ（π/4 < θ < π/2）の折れ線 ABC 上を P が動くとき，
円が通過してできる図形の面積は 4r + (3π/2 - θ - 1/tan θ)r²。線分 AB，BC についての (1) の図形の
面積の和から，重なりの面積を引く。 -/
theorem part3 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (θ : ℝ) (hθ₁ : π / 4 < θ)
    (hθ₂ : θ < π / 2) (A B C : Plane) (h : Setting A B C θ) :
    (volume (swept (polyline A B C) r)).toReal =
      4 * r + (3 * π / 2 - θ - 1 / tan θ) * r ^ 2 := by
  obtain ⟨hAB, hBC, hang⟩ := h
  have hθ₀ : 0 < θ := by linarith [pi_pos]
  have hBA : dist B A = 1 := by rw [dist_comm]; exact hAB
  have htan : 1 < tan θ := by
    rw [← tan_pi_div_four]
    exact tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity) hθ₂ hθ₁
  have hsum := measure_union_add_inter (μ := volume) (swept (segment ℝ B A) r)
    (isClosed_swept (isCompact_segment' B C) hr₀.le).measurableSet
  have h0 : 0 ≤ 2 * r + π * r ^ 2 := by positivity
  rw [volume_swept_inter hr₀ hθ₀ hθ₂ (by linarith) hBA hBC hang,
    volume_swept_segment hr₀.le hBA, volume_swept_segment hr₀.le hBC,
    ← ENNReal.ofReal_add h0 h0] at hsum
  have hv : 0 ≤ 4 * r + (3 * π / 2 - θ - 1 / tan θ) * r ^ 2 := by
    have h1 : 1 / tan θ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact htan.le
    have h2 : 0 ≤ 3 * π / 2 - θ - 1 / tan θ := by linarith [pi_gt_three]
    positivity
  rw [polyline, swept_union, segment_symm ℝ A B,
    eq_ofReal_sub_of_add_eq (by positivity) hsum, ← ENNReal.toReal_ofReal hv]
  congr 2
  ring

end Alt.InclusionExclusion

end NyushiMath.Chiba.Y2026.General.Problem02
