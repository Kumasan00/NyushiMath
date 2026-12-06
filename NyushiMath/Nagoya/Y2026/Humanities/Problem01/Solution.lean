module

public import Mathlib

/-!
# 名古屋大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Humanities/Problem01/README.md)

Q 上の点（接点）はその x 座標で表す。∠ は Mathlib の（向きのない）角 `EuclideanGeometry.angle`
で，値は 0 以上 π 以下。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Humanities.Problem01

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 Q: y = x² + p。 -/
def parabola (p x : ℝ) : ℝ := x ^ 2 + p

/-- Q の x = t における接線。 -/
noncomputable def tangent (p t : ℝ) : Set Plane :=
  {X | X 1 = deriv (parabola p) t * (X 0 - t) + parabola p t}

/-- 条件：点 A(a, a²) から Q に引いた2本の接線の接点が B(b, b² + p), C(c, c² + p)（b < c）。 -/
def Cond (p a b c : ℝ) : Prop :=
  {t | !₂[a, a ^ 2] ∈ tangent p t} = {b, c} ∧ b < c

/-- θ = ∠CAB。 -/
noncomputable def θ (p a b c : ℝ) : ℝ := ∠ !₂[c, c ^ 2 + p] !₂[a, a ^ 2] !₂[b, b ^ 2 + p]

/-- 点 A(a, a²) が x = t における接線上にある ⇔ (t - a)² = p。 -/
theorem mem_tangent_iff (p a t : ℝ) : !₂[a, a ^ 2] ∈ tangent p t ↔ (t - a) ^ 2 = p := by
  have hd : deriv (parabola p) t = 2 * t := by unfold parabola; simp
  simp only [tangent, Set.mem_ofPred_eq, hd, parabola]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
  constructor <;> intro h <;> linarith

/-- (1) b = a - √p，c = a + √p。 -/
theorem part1 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c) : b = a - √p ∧ c = a + √p := by
  obtain ⟨hset, hbc⟩ := h
  have hb : (b - a) ^ 2 = √p ^ 2 := by
    have : b ∈ {t | !₂[a, a ^ 2] ∈ tangent p t} := by rw [hset]; simp
    rw [Real.sq_sqrt hp.le, ← mem_tangent_iff]
    exact this
  have hc : (c - a) ^ 2 = √p ^ 2 := by
    have : c ∈ {t | !₂[a, a ^ 2] ∈ tangent p t} := by rw [hset]; simp
    rw [Real.sq_sqrt hp.le, ← mem_tangent_iff]
    exact this
  have hs := Real.sqrt_nonneg p
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb with hb | hb <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with hc | hc <;>
    constructor <;> linarith

/-- p > 0 のとき，b = a - √p，c = a + √p は条件を満たす（A から2本の接線が引ける）。 -/
theorem cond_sqrt (p a : ℝ) (hp : 0 < p) : Cond p a (a - √p) (a + √p) := by
  have hs := Real.sqrt_pos.2 hp
  have hs2 : √p ^ 2 = p := Real.sq_sqrt hp.le
  refine ⟨?_, by linarith⟩
  ext t
  simp only [Set.mem_ofPred_eq, mem_tangent_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans hs2.symm) with h | h
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> linear_combination hs2

/-- p > 0 のとき，cos θ = (4p - 4a² - 1)/√((4p - 4a² - 1)² + 16p)（ベクトル AB，AC の内積から）。 -/
theorem cos_θ (p a : ℝ) (hp : 0 < p) : cos (θ p a (a - √p) (a + √p)) =
    (4 * p - 4 * a ^ 2 - 1) / √((4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p) := by
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  rw [θ, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  simp only [EuclideanSpace.norm_eq, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
    dotProduct]
  simp only [vsub_eq_sub, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, sub_sub_cancel_left,
    WithLp.ofLp_sub, Matrix.sub_cons, Matrix.head_cons, add_sub_cancel_left, Matrix.tail_cons,
    sub_self, Matrix.zero_empty, Pi.star_apply, star_trivial, neg_mul, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_eq_abs, sq_abs, norm_neg]
  generalize √p = s at hs hs0 ⊢
  subst hs
  rw [← Real.sqrt_mul (by positivity)]
  have hD : 0 < √((4 * s ^ 2 - 4 * a ^ 2 - 1) ^ 2 + 16 * s ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  rw [show (s ^ 2 + ((a + s) ^ 2 + s ^ 2 - a ^ 2) ^ 2) * (s ^ 2 + ((a - s) ^ 2 + s ^ 2 - a ^ 2) ^ 2)
    = (s ^ 2 * √((4 * s ^ 2 - 4 * a ^ 2 - 1) ^ 2 + 16 * s ^ 2)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- p > 0 のとき，sin θ = 4√p/√((4p - 4a² - 1)² + 16p)（0 ≤ θ ≤ π より sin θ = √(1 - cos² θ)）。 -/
theorem sin_θ (p a : ℝ) (hp : 0 < p) : sin (θ p a (a - √p) (a + √p)) =
    4 * √p / √((4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p) := by
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  have hD : 0 < (4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p := by positivity
  have hD' := Real.sq_sqrt hD.le
  have hD0 := Real.sqrt_pos.2 hD
  have hθ0 : 0 ≤ θ p a (a - √p) (a + √p) := InnerProductGeometry.angle_nonneg _ _
  have hθπ : θ p a (a - √p) (a + √p) ≤ π := InnerProductGeometry.angle_le_pi _ _
  rw [Real.sin_eq_sqrt_one_sub_cos_sq hθ0 hθπ, cos_θ p a hp]
  rw [show 1 - ((4 * p - 4 * a ^ 2 - 1) / √((4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p)) ^ 2
    = (4 * √p / √((4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p)) ^ 2 by
      rw [div_pow, div_pow, hD', mul_pow, hs]; field_simp; ring,
    Real.sqrt_sq (by positivity)]

/-- (2) θ = π/2 のとき，p = a² + 1/4。 -/
theorem part2 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c = π / 2) : p = a ^ 2 + 1 / 4 := by
  obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
  have hD := Real.sqrt_pos.2 (by positivity : 0 < (4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p)
  have hcos := cos_θ p a hp
  rw [hθ, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff] at hcos
  rcases hcos with hk | hk <;> linarith

/-- (3) θ ≠ π/2 のとき，tan θ = 4√p / (4p - 4a² - 1)。 -/
theorem part3 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c ≠ π / 2) : tan (θ p a b c) = 4 * √p / (4 * p - 4 * a ^ 2 - 1) := by
  obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
  have hD := Real.sqrt_pos.2 (by positivity : 0 < (4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p)
  have hθ0 : 0 ≤ θ p a (a - √p) (a + √p) := InnerProductGeometry.angle_nonneg _ _
  have hθπ : θ p a (a - √p) (a + √p) ≤ π := InnerProductGeometry.angle_le_pi _ _
  -- 0 ≤ θ ≤ π，θ ≠ π/2 より cos θ ≠ 0，よって 4p - 4a² - 1 ≠ 0
  have hcos : cos (θ p a (a - √p) (a + √p)) ≠ 0 := fun h0 ↦
    hθ (Real.injOn_cos ⟨hθ0, hθπ⟩ ⟨by positivity, by linarith [pi_pos]⟩
      (h0.trans Real.cos_pi_div_two.symm))
  have hk : 4 * p - 4 * a ^ 2 - 1 ≠ 0 := by
    intro hk
    rw [cos_θ p a hp, hk, zero_div] at hcos
    exact hcos rfl
  -- 分母を払う：tan θ (4p - 4a² - 1) = 4√p ⇔ sin θ (4p - 4a² - 1) = 4√p cos θ
  rw [eq_div_iff hk, Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_eq_iff hcos,
    sin_θ p a hp, cos_θ p a hp]
  ring

/-- p > 0 のとき，θ ≥ π/3 ⇔ √3 (4p - 4a² - 1) ≤ 4√p（cos θ ≤ cos (π/3) = 1/2 と同値）。 -/
theorem pi_div_three_le_θ_iff (p a : ℝ) (hp : 0 < p) :
    π / 3 ≤ θ p a (a - √p) (a + √p) ↔ √3 * (4 * p - 4 * a ^ 2 - 1) ≤ 4 * √p := by
  have hθ0 : 0 ≤ θ p a (a - √p) (a + √p) := InnerProductGeometry.angle_nonneg _ _
  have hθπ : θ p a (a - √p) (a + √p) ≤ π := InnerProductGeometry.angle_le_pi _ _
  have hcos : π / 3 ≤ θ p a (a - √p) (a + √p) ↔ cos (θ p a (a - √p) (a + √p)) ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨hθ0, hθπ⟩ ⟨by positivity, by linarith [pi_pos]⟩).symm
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hD : 0 < (4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p := by positivity
  have hD' := Real.sq_sqrt hD.le
  have hD0 := Real.sqrt_pos.2 hD
  rw [hcos, cos_θ p a hp, div_le_iff₀ hD0]
  generalize 4 * p - 4 * a ^ 2 - 1 = k at hD hD' hD0 ⊢
  constructor
  · intro h
    rcases le_or_gt k 0 with hk | hk
    · nlinarith
    · nlinarith
  · intro h
    rcases le_or_gt k 0 with hk | hk
    · nlinarith
    · have h2 : (√3 * k) ^ 2 ≤ (4 * √p) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (by linarith : 0 < 2 * k - √(k ^ 2 + 16 * p))
        (by positivity : 0 < 2 * k + √(k ^ 2 + 16 * p))]

/-- p > 0 のとき，√3 (4p - 1) ≤ 4√p ⇔ p ≤ 3/4（√p についての2次不等式）。 -/
theorem sqrt_three_mul_le_iff (p : ℝ) (hp : 0 < p) : √3 * (4 * p - 1) ≤ 4 * √p ↔ p ≤ 3 / 4 := by
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  generalize √p = s at hs hs0
  generalize √3 = r at h3 h30
  subst hs
  -- r(4s² - 1) - 4s = (2s - r)(2rs + 1)
  have hf : r * (4 * s ^ 2 - 1) - 4 * s = (2 * s - r) * (2 * r * s + 1) := by
    linear_combination (2 * s) * h3
  constructor
  · intro h
    have : 2 * s - r ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc (by positivity : 0 < 2 * r * s + 1)]
    nlinarith
  · intro h
    have : 2 * s ≤ r := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ r - 2 * s) (by positivity : 0 ≤ 2 * r * s + 1)]

/-- (4) すべての実数 a に対して θ ≥ π/3 となる正の実数 p の範囲は 0 < p ≤ 3/4。 -/
theorem part4 (p : ℝ) :
    (0 < p ∧ ∀ a b c, Cond p a b c → π / 3 ≤ θ p a b c) ↔ p ∈ Set.Ioc 0 (3 / 4) := by
  constructor
  · rintro ⟨hp, H⟩
    have h := (pi_div_three_le_θ_iff p 0 hp).1 (H 0 _ _ (cond_sqrt p 0 hp))
    refine ⟨hp, (sqrt_three_mul_le_iff p hp).1 ?_⟩
    simpa using h
  · rintro ⟨hp, hp'⟩
    refine ⟨hp, fun a b c h ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
    rw [pi_div_three_le_θ_iff p a hp]
    have h := (sqrt_three_mul_le_iff p hp).2 hp'
    have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    nlinarith [sq_nonneg a]

end NyushiMath.Nagoya.Y2026.Humanities.Problem01
