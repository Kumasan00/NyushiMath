module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 早稲田大学 2026年度入試 教育学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem03

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 平面上のベクトル b→ = (2, 1)。 -/
def b : ℝ × ℝ := (2, 1)

/-- 平面上のベクトル c→ = (1, 0)。 -/
def c : ℝ × ℝ := (1, 0)

/-- ℓ_a：x a→ + y b→ + z c→ = 0→ を満たす実数 x，y，z を座標とする点 (x, y, z) の全体。 -/
def ℓ (a : ℝ × ℝ) : Set Space := {P | P 0 • a + P 1 • b + P 2 • c = 0}

/-- 直線 ℓ_a と線分 OQ が垂直：ℓ_a（O を通る）上のどの点 P についても OP→ と OQ→ の内積が 0。 -/
def IsPerp (a : ℝ × ℝ) (Q : Space) : Prop := ∀ P ∈ ℓ a, inner ℝ (P - O) (Q - O) = 0

/-- x a→ + y b→ + z c→ = 0→ を成分で書くと，x a₁ + 2y + z = 0 かつ x a₂ + y = 0。 -/
theorem mem_ℓ_iff {a : ℝ × ℝ} {P : Space} :
    P ∈ ℓ a ↔ P 0 * a.1 + 2 * P 1 + P 2 = 0 ∧ P 0 * a.2 + P 1 = 0 := by
  simp [ℓ, b, c, Prod.ext_iff, mul_comm]

/-- 連立方程式を解くと y = -a₂x，z = (2a₂ - a₁)x だから，ℓ_a 上の点は実数 k を用いて
(k, -a₂k, (2a₂ - a₁)k) と表される。 -/
theorem mem_ℓ_iff_exists {a : ℝ × ℝ} {P : Space} :
    P ∈ ℓ a ↔ ∃ k : ℝ, P = !₂[k, -a.2 * k, (2 * a.2 - a.1) * k] := by
  simp only [mem_ℓ_iff, NyushiMath.eq_vec_iff_fin_three]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨P 0, rfl, by linarith, by linarith⟩
  · rintro ⟨k, h₀, h₁, h₂⟩
    rw [h₀, h₁, h₂]
    constructor <;> ring

/-- P = (x, y, z) とすると，OP = 1 は x² + y² + z² = 1 と同値である。 -/
theorem dist_O_eq_one_iff {P : Space} : dist O P = 1 ↔ P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, NyushiMath.dist_sq_eq_fin_three]
  simp [O]

/-- 問題文の前提：どの a→ についても，ℓ_a は原点 O を通る直線である。 -/
theorem exists_line_eq_ℓ (a : ℝ × ℝ) :
    ∃ L : AffineSubspace ℝ Space,
      Module.finrank ℝ L.direction = 1 ∧ O ∈ L ∧ (L : Set Space) = ℓ a := by
  have hd : (!₂[1, -a.2, 2 * a.2 - a.1] : Space) ≠ 0 := fun h ↦ by
    simpa using congrArg (· 0) h
  refine ⟨AffineSubspace.mk' O (ℝ ∙ (!₂[1, -a.2, 2 * a.2 - a.1] : Space)), ?_,
    AffineSubspace.self_mem_mk' _ _, ?_⟩
  · rw [AffineSubspace.direction_mk', finrank_span_singleton hd]
  · have hO : O = 0 := by ext i; fin_cases i <;> rfl
    ext P
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton, mem_ℓ_iff_exists,
      hO, vsub_eq_sub, sub_zero]
    refine exists_congr fun k ↦ ?_
    rw [NyushiMath.vec_smul_fin_three, mul_one, mul_comm k, mul_comm k, eq_comm]

/-- (1) の点 P(k, -2k, 3k) について OP² = k² + (-2k)² + (3k)² = 1 となるのは，k = ±1/√14 のとき
である。 -/
theorem sq_sum_eq_one_iff_part1 (k : ℝ) :
    k ^ 2 + (-2 * k) ^ 2 + (3 * k) ^ 2 = 1 ↔ k = 1 / √14 ∨ k = -(1 / √14) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, div_pow, one_pow, sq_sqrt (by norm_num),
    eq_div_iff (by norm_num)]
  constructor <;> intro h <;> linarith

/-- (1) a→ = (1, 2) のとき，OP = 1 を満たす ℓ_a 上の点 P は
(1/√14, -2/√14, 3/√14) と (-1/√14, 2/√14, -3/√14) の2点である。 -/
theorem part1 :
    {P | P ∈ ℓ (1, 2) ∧ dist O P = 1} =
      {!₂[1 / √14, -2 / √14, 3 / √14], !₂[-1 / √14, 2 / √14, -3 / √14]} := by
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, mem_ℓ_iff_exists,
    dist_O_eq_one_iff, NyushiMath.eq_vec_iff_fin_three]
  constructor
  · rintro ⟨⟨k, h₀, h₁, h₂⟩, h⟩
    rw [h₀, h₁, h₂] at h
    rw [h₀, h₁, h₂]
    rcases (sq_sum_eq_one_iff_part1 k).1 (by linarith) with rfl | rfl
    · left; refine ⟨rfl, ?_, ?_⟩ <;> ring
    · right; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro (⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩)
    · have h := (sq_sum_eq_one_iff_part1 (1 / √14)).2 (.inl rfl)
      refine ⟨⟨1 / √14, h₀, by rw [h₁]; ring, by rw [h₂]; ring⟩, ?_⟩
      rw [h₀, h₁, h₂]
      linear_combination h
    · have h := (sq_sum_eq_one_iff_part1 (-(1 / √14))).2 (.inr rfl)
      refine ⟨⟨-(1 / √14), by rw [h₀]; ring, by rw [h₁]; ring, by rw [h₂]; ring⟩, ?_⟩
      rw [h₀, h₁, h₂]
      linear_combination h

/-- a→ = (t, 2t) のとき，ℓ_a の方向ベクトルは (1, -2t, 3t) だから，Q(l, m, n) について
ℓ_a ⊥ OQ は l - 2tm + 3tn = 0 と同値である。 -/
theorem isPerp_iff (t : ℝ) (Q : Space) :
    IsPerp (t, 2 * t) Q ↔ Q 0 - 2 * t * Q 1 + 3 * t * Q 2 = 0 := by
  have hinner (k : ℝ) :
      inner ℝ (!₂[k, -(2 * t) * k, (2 * (2 * t) - t) * k] - O) (Q - O) =
        k * (Q 0 - 2 * t * Q 1 + 3 * t * Q 2) := by
    rw [NyushiMath.inner_eq_fin_three]
    simp only [O, PiLp.sub_apply, Matrix.cons_val, sub_zero]
    ring
  constructor
  · intro h
    simpa only [hinner, one_mul] using h _ (mem_ℓ_iff_exists.2 ⟨1, rfl⟩)
  · intro h P hP
    obtain ⟨k, rfl⟩ := mem_ℓ_iff_exists.1 hP
    rw [hinner, h, mul_zero]

/-- l - 2tm + 3tn = l + t(3n - 2m) = 0 がすべての実数 t について成り立つのは，l = 0 かつ 2m = 3n の
ときである。 -/
theorem forall_isPerp_iff (Q : Space) :
    (∀ t : ℝ, IsPerp (t, 2 * t) Q) ↔ Q 0 = 0 ∧ 2 * Q 1 = 3 * Q 2 := by
  simp only [isPerp_iff]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    constructor <;> linarith
  · rintro ⟨h₀, h₁⟩ t
    linear_combination h₀ - t * h₁

/-- l = 0，2m = 3n のとき，l² + m² + n² = 1 となるのは m = ±3/√13 のときである。 -/
theorem sq_sum_eq_one_iff_part2 {l m n : ℝ} (hl : l = 0) (hmn : 2 * m = 3 * n) :
    l ^ 2 + m ^ 2 + n ^ 2 = 1 ↔ m = 3 / √13 ∨ m = -(3 / √13) := by
  obtain rfl : n = 2 / 3 * m := by linarith
  rw [← sq_eq_sq_iff_eq_or_eq_neg, div_pow, sq_sqrt (by norm_num), eq_div_iff (by norm_num), hl]
  constructor <;> intro h <;> linarith

/-- (2) すべての実数 t に対し，a→ = (t, 2t) として直線 ℓ_a と線分 OQ が垂直であり，OQ = 1 となる
点 Q は (0, 3/√13, 2/√13) と (0, -3/√13, -2/√13) の2点である。 -/
theorem part2 :
    {Q | (∀ t : ℝ, IsPerp (t, 2 * t) Q) ∧ dist O Q = 1} =
      {!₂[0, 3 / √13, 2 / √13], !₂[0, -3 / √13, -2 / √13]} := by
  ext Q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_isPerp_iff,
    dist_O_eq_one_iff, NyushiMath.eq_vec_iff_fin_three]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h⟩
    rcases (sq_sum_eq_one_iff_part2 h₀ h₁).1 h with hm | hm
    · exact .inl ⟨h₀, hm, by linear_combination (2 * hm - h₁) / 3⟩
    · exact .inr ⟨h₀, by rw [hm]; ring, by linear_combination (2 * hm - h₁) / 3⟩
  · rintro (⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩)
    · have h : 2 * Q 1 = 3 * Q 2 := by rw [h₁, h₂]; ring
      exact ⟨⟨h₀, h⟩, (sq_sum_eq_one_iff_part2 h₀ h).2 (.inl h₁)⟩
    · have h : 2 * Q 1 = 3 * Q 2 := by rw [h₁, h₂]; ring
      exact ⟨⟨h₀, h⟩, (sq_sum_eq_one_iff_part2 h₀ h).2 (.inr (by rw [h₁]; ring))⟩

/-- (3) 直線 ℓ_a 上のある点の O に関する位置ベクトルが (1, 1, 1) であるのは，
a→ = (-3, -1) のときである。 -/
theorem part3 (a : ℝ × ℝ) :
    (∃ P ∈ ℓ a, P - O = !₂[1, 1, 1]) ↔ a = (-3, -1) := by
  have hP (P : Space) : P - O = !₂[1, 1, 1] ↔ P = !₂[1, 1, 1] := by
    simp [NyushiMath.eq_vec_iff_fin_three, O]
  simp only [hP, exists_eq_right, mem_ℓ_iff, Prod.ext_iff, Matrix.cons_val]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

namespace Alt.CrossProduct

open Matrix

/-- 平行でない2つのベクトル u，v（u × v ≠ 0→）の両方に垂直なベクトル p は，外積 u × v の実数倍である。 -/
theorem exists_eq_smul_cross {u v p : Fin 3 → ℝ} (huv : u ⨯₃ v ≠ 0) (hu : u ⬝ᵥ p = 0)
    (hv : v ⬝ᵥ p = 0) : ∃ k : ℝ, p = k • u ⨯₃ v := by
  have hp : u ⨯₃ v ⨯₃ p = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hu, hv, zero_smul, zero_smul, sub_zero]
  have h := cross_cross_eq_smul_sub_smul' (u ⨯₃ v) (u ⨯₃ v) p
  rw [hp, map_zero, eq_comm, sub_eq_zero] at h
  have hw : u ⨯₃ v ⬝ᵥ u ⨯₃ v ≠ 0 := mt dotProduct_self_eq_zero.1 huv
  refine ⟨(u ⨯₃ v ⬝ᵥ u ⨯₃ v)⁻¹ * (u ⨯₃ v ⬝ᵥ p), ?_⟩
  rw [mul_smul, h, inv_smul_smul₀ hw]

/-- n > 0 のとき，nk² = 1 となるのは k = ±1/√n のときである。 -/
theorem mul_sq_eq_one_iff {n k : ℝ} (hn : 0 < n) :
    n * k ^ 2 = 1 ↔ k = 1 / √n ∨ k = -(1 / √n) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, div_pow, one_pow, sq_sqrt hn.le, eq_div_iff hn.ne', mul_comm]

/-- a→ = (1, 2) のとき，ℓ_a は2平面 x + 2y + z = 0，2x + y = 0 の交線だから，法線ベクトルの外積
(1, 2, 1) × (2, 1, 0) = (-1, 2, -3) に平行である。 -/
theorem mem_ℓ_one_two_iff {P : Space} :
    P ∈ ℓ (1, 2) ↔ ∃ k : ℝ, P = !₂[-k, 2 * k, -3 * k] := by
  have hc : ![1, 2, 1] ⨯₃ ![2, 1, 0] = ![(-1 : ℝ), 2, -3] := by
    norm_num [cross_apply]
  simp only [mem_ℓ_iff, NyushiMath.eq_vec_iff_fin_three]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨k, hk⟩ := exists_eq_smul_cross (u := ![1, 2, 1]) (v := ![2, 1, 0]) (p := P.ofLp)
      (by rw [hc]; exact fun h ↦ by simpa using congrFun h 0)
      (by simp only [vec3_dotProduct, Matrix.cons_val]; linarith)
      (by simp only [vec3_dotProduct, Matrix.cons_val]; linarith)
    rw [hc] at hk
    refine ⟨k, ?_, ?_, ?_⟩ <;> rw [hk] <;> simp [mul_comm]
  · rintro ⟨k, h₀, h₁, h₂⟩
    rw [h₀, h₁, h₂]
    constructor <;> ring

/-- (1) 別解（外積）：a→ = (1, 2) のとき，OP = 1 を満たす ℓ_a 上の点 P は
(1/√14, -2/√14, 3/√14) と (-1/√14, 2/√14, -3/√14) の2点である。 -/
theorem part1 :
    {P | P ∈ ℓ (1, 2) ∧ dist O P = 1} =
      {!₂[1 / √14, -2 / √14, 3 / √14], !₂[-1 / √14, 2 / √14, -3 / √14]} := by
  have hk (k : ℝ) : dist O (!₂[-k, 2 * k, -3 * k] : Space) = 1 ↔
      k = 1 / √14 ∨ k = -(1 / √14) := by
    rw [dist_O_eq_one_iff, ← mul_sq_eq_one_iff (by norm_num)]
    simp only [Matrix.cons_val]
    ring_nf
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, mem_ℓ_one_two_iff]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩
    rcases (hk k).1 h with rfl | rfl
    · right; exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
    · left; exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
  · rintro (rfl | rfl)
    · have h : (!₂[1 / √14, -2 / √14, 3 / √14] : Space) =
          !₂[-(-(1 / √14)), 2 * -(1 / √14), -3 * -(1 / √14)] := by
        exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
      exact ⟨⟨_, h⟩, h ▸ (hk _).2 (.inr rfl)⟩
    · have h : (!₂[-1 / √14, 2 / √14, -3 / √14] : Space) =
          !₂[-(1 / √14), 2 * (1 / √14), -3 * (1 / √14)] := by
        exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
      exact ⟨⟨_, h⟩, h ▸ (hk _).2 (.inl rfl)⟩

/-- すべての実数 t について ℓ_a ⊥ OQ となるとき，OQ→ は t = 0，1 のときの ℓ_a の方向ベクトルの外積
(1, 0, 0) × (1, -2, 3) = (0, -3, -2) に平行である。逆に，このときすべての t について垂直になる。 -/
theorem forall_isPerp_iff_exists (Q : Space) :
    (∀ t : ℝ, IsPerp (t, 2 * t) Q) ↔ ∃ k : ℝ, Q = !₂[0, -3 * k, -2 * k] := by
  have hc : ![1, 0, 0] ⨯₃ ![1, -2, 3] = ![(0 : ℝ), -3, -2] := by
    norm_num [cross_apply]
  simp only [isPerp_iff, NyushiMath.eq_vec_iff_fin_three]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    obtain ⟨k, hk⟩ := exists_eq_smul_cross (u := ![1, 0, 0]) (v := ![1, -2, 3]) (p := Q.ofLp)
      (by rw [hc]; exact fun h ↦ by simpa using congrFun h 1)
      (by simp only [vec3_dotProduct, Matrix.cons_val]; linarith)
      (by simp only [vec3_dotProduct, Matrix.cons_val]; linarith)
    rw [hc] at hk
    refine ⟨k, ?_, ?_, ?_⟩ <;> rw [hk] <;> simp [mul_comm]
  · rintro ⟨k, h₀, h₁, h₂⟩ t
    rw [h₀, h₁, h₂]
    ring

/-- (2) 別解（外積）：すべての実数 t に対し，a→ = (t, 2t) として直線 ℓ_a と線分 OQ が垂直であり，
OQ = 1 となる点 Q は (0, 3/√13, 2/√13) と (0, -3/√13, -2/√13) の2点である。 -/
theorem part2 :
    {Q | (∀ t : ℝ, IsPerp (t, 2 * t) Q) ∧ dist O Q = 1} =
      {!₂[0, 3 / √13, 2 / √13], !₂[0, -3 / √13, -2 / √13]} := by
  have hk (k : ℝ) : dist O (!₂[0, -3 * k, -2 * k] : Space) = 1 ↔
      k = 1 / √13 ∨ k = -(1 / √13) := by
    rw [dist_O_eq_one_iff, ← mul_sq_eq_one_iff (by norm_num)]
    simp only [Matrix.cons_val]
    ring_nf
  ext Q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_isPerp_iff_exists]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩
    rcases (hk k).1 h with rfl | rfl
    · right; exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
    · left; exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
  · rintro (rfl | rfl)
    · have h : (!₂[0, 3 / √13, 2 / √13] : Space) =
          !₂[0, -3 * -(1 / √13), -2 * -(1 / √13)] := by
        exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
      exact ⟨⟨_, h⟩, h ▸ (hk _).2 (.inr rfl)⟩
    · have h : (!₂[0, -3 / √13, -2 / √13] : Space) =
          !₂[0, -3 * (1 / √13), -2 * (1 / √13)] := by
        exact NyushiMath.vec_eq_iff_fin_three.2 (by refine ⟨?_, ?_, ?_⟩ <;> ring)
      exact ⟨⟨_, h⟩, h ▸ (hk _).2 (.inl rfl)⟩

end Alt.CrossProduct

end NyushiMath.Waseda.Y2026.Education.Problem03
