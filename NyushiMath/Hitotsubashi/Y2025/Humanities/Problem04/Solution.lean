module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Vector

/-!
# 一橋大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem04

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(0, 3, -5)。 -/
def A : Space := !₂[0, 3, -5]

/-- 点 B(5, -2, 10)。 -/
def B : Space := !₂[5, -2, 10]

/-- OP→ = s{(1 - t)OA→ + tOB→}，s ≥ 0，1/5 ≤ t ≤ 3/5 で定まる点 P が存在する範囲 D。 -/
def D : Set Space :=
  {P | ∃ s t : ℝ, 0 ≤ s ∧ 1 / 5 ≤ t ∧ t ≤ 3 / 5 ∧
    P - O = s • ((1 - t) • (A - O) + t • (B - O))}

/-- 平面 α 上の，中心 c，半径 r の円：α 上の点で c からの距離が r であるもの全体。 -/
def circle (α : AffineSubspace ℝ Space) (c : Space) (r : ℝ) : Set Space :=
  {P | P ∈ α ∧ dist P c = r}

/-- 中心 c を含む平面 α 上の，中心 c，半径 10√2 の円が D に含まれる。 -/
def IsCircleInD (α : AffineSubspace ℝ Space) (c : Space) : Prop :=
  Module.finrank ℝ α.direction = 2 ∧ c ∈ α ∧ circle α c (10 * √2) ⊆ D

/-- 問いの対象：D に含まれる半径 10√2 の円のうち，中心と原点との距離が最小となるもの C の中心。 -/
def centerC : Set Space :=
  {c | ∃ α, IsCircleInD α c ∧ ∀ α' c', IsCircleInD α' c' → dist c O ≤ dist c' O}

/-- 点 P の原点からの距離の2乗は座標の2乗和。 -/
theorem dist_O_sq (P : Space) : dist P O ^ 2 = P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 := by
  have : O = 0 := by ext i; fin_cases i <;> simp [O]
  rw [this, dist_zero_right, NyushiMath.norm_sq_eq_fin_three]

/-- ベクトル v の長さが 10√2 であることは，成分の2乗和が 200 であることと同値。 -/
theorem norm_eq_iff (v : Space) : ‖v‖ = 10 * √2 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 200 := by
  rw [← pow_left_inj₀ (norm_nonneg v) (by positivity) two_ne_zero, NyushiMath.norm_sq_eq_fin_three,
    mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- D の点 P は平面 OAB：4x - 5y - 3z = 0 上にあり，半直線 OQ₁，OQ₂（Q₁(1, 2, -2)，Q₂(3, 0, 4)）
で挟まれた側 16x + 5y + 13z ≥ 0，4x + 5y - 3z ≥ 0 にある。 -/
theorem of_mem_D {P : Space} (hP : P ∈ D) :
    4 * P 0 - 5 * P 1 - 3 * P 2 = 0 ∧ 0 ≤ 16 * P 0 + 5 * P 1 + 13 * P 2 ∧
      0 ≤ 4 * P 0 + 5 * P 1 - 3 * P 2 := by
  obtain ⟨s, t, hs, ht₁, ht₂, h⟩ := hP
  have h0 := congrArg (fun v : Space ↦ v 0) h
  have h1 := congrArg (fun v : Space ↦ v 1) h
  have h2 := congrArg (fun v : Space ↦ v 2) h
  simp only [Fin.isValue, O, PiLp.sub_apply, Matrix.cons_val_zero, sub_zero, A, B, smul_add,
    PiLp.add_apply, PiLp.smul_apply, sub_self, smul_eq_mul, mul_zero, zero_add, Matrix.cons_val_one,
    mul_neg, Matrix.cons_val] at h0 h1 h2
  refine ⟨by rw [h0, h1, h2]; ring, ?_, ?_⟩
  · have : 16 * P 0 + 5 * P 1 + 13 * P 2 = s * (250 * t - 50) := by rw [h0, h1, h2]; ring
    rw [this]
    exact mul_nonneg hs (by linarith)
  · have : 4 * P 0 + 5 * P 1 - 3 * P 2 = s * (30 - 50 * t) := by rw [h0, h1, h2]; ring
    rw [this]
    exact mul_nonneg hs (by linarith)

/-- 逆に，平面 OAB 上で 16x + 5y + 13z ≥ 0，4x + 5y - 3z ≥ 0 を満たす点は D に属する。 -/
theorem mem_D_of {P : Space} (h₀ : 4 * P 0 - 5 * P 1 - 3 * P 2 = 0)
    (h₁ : 0 ≤ 16 * P 0 + 5 * P 1 + 13 * P 2) (h₂ : 0 ≤ 4 * P 0 + 5 * P 1 - 3 * P 2) : P ∈ D := by
  set x := (4 * P 0 + 5 * P 1 - 3 * P 2) / 20 with hx
  set y := (16 * P 0 + 5 * P 1 + 13 * P 2) / 100 with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  rcases (add_nonneg hx0 hy0).eq_or_lt with hs | hs
  · refine ⟨0, 1 / 5, le_rfl, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;> simp [O] <;> linarith
  · refine ⟨x + y, (x + 3 * y) / (5 * (x + y)), hs.le, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
    · ext i; fin_cases i <;> simp [O, A, B] <;> field_simp <;> linarith

/-- 円が D に含まれるとき，中心 c から α の方向の長さ 10√2 のベクトル v だけ進んだ点は D に属する。 -/
theorem add_mem_D {α : AffineSubspace ℝ Space} {c : Space} (h : IsCircleInD α c) {v : Space}
    (hv : v ∈ α.direction) (hn : ‖v‖ = 10 * √2) : v + c ∈ D :=
  h.2.2 ⟨AffineSubspace.vadd_mem_of_mem_direction hv h.2.1, by simpa using hn⟩

/-- 円が D に含まれるならば，円を含む平面 α は平面 OAB に平行（法線ベクトルは (4, -5, -3)）。 -/
theorem direction_eq {α : AffineSubspace ℝ Space} {c : Space} (h : IsCircleInD α c) :
    α.direction = (ℝ ∙ !₂[4, -5, -3])ᗮ := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) ?_
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    set k := 10 * √2 / ‖v‖ with hk
    have hkpos : 0 < k := by positivity
    have hnorm : ‖k • v‖ = 10 * √2 := by
      rw [norm_smul, Real.norm_of_nonneg hkpos.le, hk]; field_simp
    have hp := (of_mem_D (add_mem_D h (α.direction.smul_mem k hv) hnorm)).1
    have hm := (of_mem_D (add_mem_D h (α.direction.neg_mem (α.direction.smul_mem k hv))
      (by rw [norm_neg, hnorm]))).1
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply] at hp hm
    have : k * (4 * v 0 - 5 * v 1 - 3 * v 2) = 0 := by linear_combination (hp - hm) / 2
    have := (mul_eq_zero.1 this).resolve_left hkpos.ne'
    simp [NyushiMath.inner_eq_fin_three]
    linarith
  · rw [h.1, Submodule.finrank_orthogonal_span_singleton (n := 2)]
    intro h0
    simpa using congrArg (fun v : Space ↦ v 0) h0

/-- D に含まれる半径 10√2 の円の中心 c は，2つの半直線からの距離が 10√2 以上：
16x + 5y + 13z ≥ 15√2 · 10√2 = 300，4x + 5y - 3z ≥ 5√2 · 10√2 = 100。 -/
theorem le_of_isCircleInD {α : AffineSubspace ℝ Space} {c : Space} (h : IsCircleInD α c) :
    300 ≤ 16 * c 0 + 5 * c 1 + 13 * c 2 ∧ 100 ≤ 4 * c 0 + 5 * c 1 - 3 * c 2 := by
  have hmem : ∀ v : Space, 4 * v 0 - 5 * v 1 - 3 * v 2 = 0 → v ∈ α.direction := by
    intro v hv
    rw [direction_eq h, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [NyushiMath.inner_eq_fin_three]
    linarith
  have hn₁ : ‖!₂[(-32 / 3 : ℝ), -10 / 3, -26 / 3]‖ = 10 * √2 := by
    rw [norm_eq_iff]; simp; norm_num
  have hn₂ : ‖!₂[(-8 : ℝ), -10, 6]‖ = 10 * √2 := by
    rw [norm_eq_iff]; simp; norm_num
  have h1 := (of_mem_D (add_mem_D h (hmem _ (by simp; norm_num)) hn₁)).2.1
  have h2 := (of_mem_D (add_mem_D h (hmem _ (by simp; norm_num)) hn₂)).2.2
  simp at h1 h2
  constructor <;> linarith

/-- 2つの半直線からの距離が 10√2 以上の点 c について，|c|² ≥ 300 + |c - (14, 10, 2)|²。 -/
theorem norm_sq_ge {x y z : ℝ} (h₁ : 300 ≤ 16 * x + 5 * y + 13 * z)
    (h₂ : 100 ≤ 4 * x + 5 * y - 3 * z) :
    300 + ((x - 14) ^ 2 + (y - 10) ^ 2 + (z - 2) ^ 2) ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
  nlinarith

/-- 中心 (14, 10, 2)，平面 OAB 上の半径 10√2 の円は D に含まれる。 -/
theorem isCircleInD_center :
    IsCircleInD (AffineSubspace.mk' !₂[14, 10, 2] (ℝ ∙ !₂[4, -5, -3])ᗮ) !₂[14, 10, 2] := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  refine ⟨?_, AffineSubspace.self_mem_mk' _ _, ?_⟩
  · rw [AffineSubspace.direction_mk', Submodule.finrank_orthogonal_span_singleton (n := 2)]
    intro h0
    simpa using congrArg (fun v : Space ↦ v 0) h0
  · rintro P ⟨hP, hd⟩
    rw [NyushiMath.mem_mk'_orthogonal_singleton_iff_fin_three] at hP
    simp at hP
    rw [dist_eq_norm, norm_eq_iff] at hd
    simp at hd
    apply mem_D_of
    · linarith
    · nlinarith [sq_nonneg (16 * (P 1 - 10) - 5 * (P 0 - 14)),
        sq_nonneg (16 * (P 2 - 2) - 13 * (P 0 - 14)), sq_nonneg (5 * (P 2 - 2) - 13 * (P 1 - 10))]
    · nlinarith [sq_nonneg (4 * (P 1 - 10) - 5 * (P 0 - 14)),
        sq_nonneg (4 * (P 2 - 2) + 3 * (P 0 - 14)), sq_nonneg (5 * (P 2 - 2) + 3 * (P 1 - 10))]

/-- 円 C の中心は (14, 10, 2)。 -/
theorem main : centerC = {!₂[14, 10, 2]} := by
  have hc := isCircleInD_center
  ext c
  simp only [centerC, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, hα, hle⟩
    obtain ⟨h₁, h₂⟩ := le_of_isCircleInD hα
    have h₃ := norm_sq_ge h₁ h₂
    have h₄ := pow_le_pow_left₀ dist_nonneg (hle _ _ hc) 2
    rw [dist_O_sq, dist_O_sq] at h₄
    simp at h₄
    ext i
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (c 0 - 14), sq_nonneg (c 1 - 10), sq_nonneg (c 2 - 2)]
  · rintro rfl
    refine ⟨_, hc, fun α' c' h' ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := le_of_isCircleInD h'
    have h₃ := norm_sq_ge h₁ h₂
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_O_sq, dist_O_sq]
    simp
    nlinarith [sq_nonneg (c' 0 - 14), sq_nonneg (c' 1 - 10), sq_nonneg (c' 2 - 2)]

namespace Alt.AngleBisector

open InnerProductGeometry RealInnerProductSpace

/-- D の辺 OQ₁ 上の点 Q₁(1, 2, -2)（t = 1/5 の向き）。 -/
def Q₁ : Space := !₂[1, 2, -2]

/-- D の辺 OQ₂ 上の点 Q₂(3, 0, 4)（t = 3/5 の向き）。 -/
def Q₂ : Space := !₂[3, 0, 4]

/-- OQ₁ = 3，OQ₂ = 5，OQ₁→ · OQ₂→ = -5。 -/
theorem norm_inner_Q : ‖Q₁‖ = 3 ∧ ‖Q₂‖ = 5 ∧ ⟪Q₁, Q₂⟫ = -5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), NyushiMath.norm_sq_eq_fin_three]
    simp [Q₁]
    norm_num
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), NyushiMath.norm_sq_eq_fin_three]
    simp [Q₂]
    norm_num
  · rw [NyushiMath.inner_eq_fin_three]
    simp [Q₁, Q₂]
    norm_num

/-- θ = ∠Q₁OQ₂ とすると cos θ = -5/(3 · 5) = -1/3 なので，sin²(θ/2) = (1 - cos θ)/2 = 2/3。 -/
theorem sin_half_sq : sin (angle Q₁ Q₂ / 2) ^ 2 = 2 / 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := norm_inner_Q
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero, cos_angle, h₁, h₂, h₃]
  norm_num

/-- D に含まれる半径 10√2 の円の中心 c は OQ₁→，OQ₂→ のなす角の内部にあり，
c = a OQ₁→ + b OQ₂→（a ≥ 5，b ≥ 3）と表せる（2辺からの距離が 10√2 以上であることの言い換え）。 -/
theorem exists_eq_add {α : AffineSubspace ℝ Space} {c : Space} (h : IsCircleInD α c) :
    ∃ a b : ℝ, 5 ≤ a ∧ 3 ≤ b ∧ c = a • Q₁ + b • Q₂ := by
  obtain ⟨h₁, h₂⟩ := le_of_isCircleInD h
  -- c は平面 OAB 上にある
  have hv : (!₂[-8, -10, 6] : Space) ∈ α.direction := by
    rw [direction_eq h, Submodule.mem_orthogonal_singleton_iff_inner_right,
      NyushiMath.inner_eq_fin_three]
    simp
    norm_num
  have h₀ := (of_mem_D (add_mem_D h hv (by rw [norm_eq_iff]; simp; norm_num))).1
  simp only [Fin.isValue, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h₀
  refine ⟨(4 * c 0 + 5 * c 1 - 3 * c 2) / 20, (16 * c 0 + 5 * c 1 + 13 * c 2) / 100, by linarith,
    by linarith, ?_⟩
  ext i
  fin_cases i <;> simp [Q₁, Q₂] <;> linarith

/-- c = a OQ₁→ + b OQ₂→（a, b > 0）と2辺のなす角の和は θ。 -/
theorem angle_add_angle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    angle Q₁ (a • Q₁ + b • Q₂) + angle Q₂ (a • Q₁ + b • Q₂) = angle Q₁ Q₂ := by
  have hQ : Q₂ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inner_Q.2.1]
    norm_num
  have h := angle_eq_angle_add_add_angle_add (a • Q₁) (smul_ne_zero hb.ne' hQ)
  rw [angle_smul_left_of_pos _ _ ha, angle_smul_right_of_pos _ _ hb, angle_smul_left_of_pos _ _ ha,
    angle_smul_left_of_pos _ _ hb] at h
  exact h.symm

/-- c = a OQ₁→ + b OQ₂→ と辺 OQ₁，OQ₂ の距離 |c| sin∠(OQ₁→, c)，|c| sin∠(OQ₂→, c) は，それぞれ
(10√2/3)b，2√2 a。 -/
theorem norm_mul_sin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a • Q₁ + b • Q₂‖ * sin (angle Q₁ (a • Q₁ + b • Q₂)) = 10 * √2 / 3 * b ∧
      ‖a • Q₁ + b • Q₂‖ * sin (angle Q₂ (a • Q₁ + b • Q₂)) = 2 * √2 * a := by
  obtain ⟨h₁, h₂, h₃⟩ := norm_inner_Q
  have h200 : √200 = 10 * √2 := by
    rw [show (200 : ℝ) = 10 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have e₁ := sin_angle_mul_norm_mul_norm Q₁ (a • Q₁ + b • Q₂)
  have e₂ := sin_angle_mul_norm_mul_norm Q₂ (a • Q₁ + b • Q₂)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, NyushiMath.norm_smul_add_smul_sq,
    inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, h₁, h₂, h₃]
    at e₁
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, NyushiMath.norm_smul_add_smul_sq,
    inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm Q₁ Q₂, h₁, h₂, h₃] at e₂
  rw [show 3 ^ 2 * (a ^ 2 * 3 ^ 2 + 2 * a * b * -5 + b ^ 2 * 5 ^ 2) -
      (a * 3 ^ 2 + b * -5) * (a * 3 ^ 2 + b * -5) = 200 * b ^ 2 by ring,
    sqrt_mul (by norm_num), sqrt_sq hb, h200] at e₁
  rw [show 5 ^ 2 * (a ^ 2 * 3 ^ 2 + 2 * a * b * -5 + b ^ 2 * 5 ^ 2) -
      (a * -5 + b * 5 ^ 2) * (a * -5 + b * 5 ^ 2) = 200 * a ^ 2 by ring,
    sqrt_mul (by norm_num), sqrt_sq ha, h200] at e₂
  constructor <;> linarith

/-- 中心 c と2辺のなす角の小さいほうは θ/2 以下なので，その辺との距離から
10√2 ≤ |c| sin(θ/2)。 -/
theorem norm_mul_sin_half_ge {a b : ℝ} (ha : 5 ≤ a) (hb : 3 ≤ b) :
    10 * √2 ≤ ‖a • Q₁ + b • Q₂‖ * sin (angle Q₁ Q₂ / 2) := by
  have hadd := angle_add_angle (by linarith : 0 < a) (by linarith : 0 < b)
  obtain ⟨e₁, e₂⟩ := norm_mul_sin (by linarith : 0 ≤ a) (by linarith : 0 ≤ b)
  have h2 : 0 < √2 := by positivity
  have hπ := angle_le_pi Q₁ Q₂
  rcases le_total (angle Q₁ (a • Q₁ + b • Q₂)) (angle Q₂ (a • Q₁ + b • Q₂)) with h | h
  · have hs := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [angle_nonneg Q₁ (a • Q₁ + b • Q₂), pi_pos])
      (by linarith) (by linarith : angle Q₁ (a • Q₁ + b • Q₂) ≤ angle Q₁ Q₂ / 2)
    have := mul_le_mul_of_nonneg_left hs (norm_nonneg (a • Q₁ + b • Q₂))
    nlinarith
  · have hs := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [angle_nonneg Q₂ (a • Q₁ + b • Q₂), pi_pos])
      (by linarith) (by linarith : angle Q₂ (a • Q₁ + b • Q₂) ≤ angle Q₁ Q₂ / 2)
    have := mul_le_mul_of_nonneg_left hs (norm_nonneg (a • Q₁ + b • Q₂))
    nlinarith

/-- sin²(θ/2) = 2/3 より |c| ≥ 10√2/sin(θ/2) = 10√3，すなわち |c|² ≥ 300。 -/
theorem norm_sq_ge {a b : ℝ} (ha : 5 ≤ a) (hb : 3 ≤ b) : 300 ≤ ‖a • Q₁ + b • Q₂‖ ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (norm_mul_sin_half_ge ha hb) 2
  rw [mul_pow, mul_pow, sq_sqrt (by norm_num), sin_half_sq] at h
  linarith

/-- |c|² = 300 となるのは，c と2辺のなす角がどちらも θ/2（c が角の二等分線上にある）で，2辺との
距離がどちらも 10√2 のとき。このとき a = 5，b = 3。 -/
theorem eq_of_norm_sq_le {a b : ℝ} (ha : 5 ≤ a) (hb : 3 ≤ b)
    (h : ‖a • Q₁ + b • Q₂‖ ^ 2 ≤ 300) : a = 5 ∧ b = 3 := by
  have hadd := angle_add_angle (by linarith : 0 < a) (by linarith : 0 < b)
  obtain ⟨e₁, e₂⟩ := norm_mul_sin (by linarith : 0 ≤ a) (by linarith : 0 ≤ b)
  have h2 : 0 < √2 := by positivity
  have hπ := angle_le_pi Q₁ Q₂
  have hc : 0 < ‖a • Q₁ + b • Q₂‖ := by
    have := norm_sq_ge ha hb
    exact (norm_nonneg _).lt_of_ne fun h0 ↦ by rw [← h0] at this; norm_num at this
  -- |c| sin(θ/2) = 10√2
  have hle : ‖a • Q₁ + b • Q₂‖ * sin (angle Q₁ Q₂ / 2) ≤ 10 * √2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by norm_num), sin_half_sq]
    linarith
  -- 辺とのなす角が θ/2 より小さければ，その辺との距離は 10√2 より小さい
  have h₁ : angle Q₁ Q₂ / 2 ≤ angle Q₁ (a • Q₁ + b • Q₂) := by
    by_contra! hlt
    have hs := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [angle_nonneg Q₁ (a • Q₁ + b • Q₂), pi_pos]) (by linarith) hlt
    nlinarith [mul_lt_mul_of_pos_left hs hc]
  have h₂ : angle Q₁ Q₂ / 2 ≤ angle Q₂ (a • Q₁ + b • Q₂) := by
    by_contra! hlt
    have hs := sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [angle_nonneg Q₂ (a • Q₁ + b • Q₂), pi_pos]) (by linarith) hlt
    nlinarith [mul_lt_mul_of_pos_left hs hc]
  rw [show angle Q₁ (a • Q₁ + b • Q₂) = angle Q₁ Q₂ / 2 by linarith] at e₁
  rw [show angle Q₂ (a • Q₁ + b • Q₂) = angle Q₁ Q₂ / 2 by linarith] at e₂
  constructor <;> nlinarith

/-- 別解（角の二等分線）：円 C の中心は 5 OQ₁→ + 3 OQ₂→ = (14, 10, 2)。 -/
theorem main : centerC = {!₂[14, 10, 2]} := by
  have hO : O = 0 := by ext i; fin_cases i <;> simp [O]
  have hcQ : (!₂[14, 10, 2] : Space) = (5 : ℝ) • Q₁ + (3 : ℝ) • Q₂ := by
    ext i
    fin_cases i <;> simp [Q₁, Q₂] <;> norm_num
  have hn : ‖(!₂[14, 10, 2] : Space)‖ ^ 2 = 300 := by
    rw [NyushiMath.norm_sq_eq_fin_three]
    simp
    norm_num
  ext c
  simp only [centerC, Set.mem_ofPred_eq, Set.mem_singleton_iff, hO, dist_zero_right]
  constructor
  · rintro ⟨α, hα, hle⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_add hα
    have h := pow_le_pow_left₀ (norm_nonneg _) (hle _ _ isCircleInD_center) 2
    obtain ⟨rfl, rfl⟩ := eq_of_norm_sq_le ha hb (h.trans hn.le)
    exact hcQ.symm
  · rintro rfl
    refine ⟨_, isCircleInD_center, fun α' c' h' ↦ ?_⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_add h'
    exact le_of_sq_le_sq (hn.trans_le (norm_sq_ge ha hb)) (norm_nonneg _)

end Alt.AngleBisector

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem04
