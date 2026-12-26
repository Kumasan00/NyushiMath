module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Coordinate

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

/-- 点 A(a, a²) が x = t における接線上にあるとき，(t, t² + p) - A = (t - a)(1, 2t)
（接線の傾きは 2t）。 -/
theorem vsub_eq_smul {p a t : ℝ} (h : !₂[a, a ^ 2] ∈ tangent p t) :
    !₂[t, t ^ 2 + p] -ᵥ !₂[a, a ^ 2] = (t - a) • !₂[1, 2 * t] := by
  rw [mem_tangent_iff] at h
  ext i
  fin_cases i
  · simp
  · simp only [vsub_eq_sub, Fin.mk_one, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.smul_apply, smul_eq_mul]
    linear_combination -h

/-- m₂ ≤ m₁ のとき，傾き m₁，m₂ の向きのベクトル (1, m₁)，(1, m₂) のなす角は，x 軸の正の向きから
測った向きの角 arctan m₁，arctan m₂ の差 arctan m₁ - arctan m₂。 -/
theorem angle_slope {m₁ m₂ : ℝ} (h : m₂ ≤ m₁) :
    InnerProductGeometry.angle !₂[1, m₁] !₂[1, m₂] = arctan m₁ - arctan m₂ := by
  rw [NyushiMath.angle_slope_fin_two, abs_of_nonneg (sub_nonneg.2 (arctan_strictMono.monotone h))]

/-- p > 0 のとき，点 A(a, a²) は x = a - √p，x = a + √p における接線上にある（`cond_sqrt` で，
接点の x 座標の集合が {a - √p, a + √p} であることから）。 -/
theorem mem_tangent_sqrt (p a : ℝ) (hp : 0 < p) :
    !₂[a, a ^ 2] ∈ tangent p (a - √p) ∧ !₂[a, a ^ 2] ∈ tangent p (a + √p) := by
  have h := Set.ext_iff.1 (cond_sqrt p a hp).1
  exact ⟨(h _).2 (by simp), (h _).2 (by simp)⟩

/-- p > 0 のとき，半直線 AB，AC の向きの角（x 軸の正の向きから反時計回りに測る）を
θ₁ = arctan 2b + π（b < a より AB は左向きで，π/2 < θ₁ < 3π/2），
θ₂ = arctan 2c（a < c より AC は右向きで，-π/2 < θ₂ < π/2）とおくと θ = θ₁ - θ₂。 -/
theorem θ_eq_sub (p a : ℝ) (hp : 0 < p) :
    θ p a (a - √p) (a + √p) = (arctan (2 * (a - √p)) + π) - arctan (2 * (a + √p)) := by
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  obtain ⟨hb, hc⟩ := mem_tangent_sqrt p a hp
  rw [θ, EuclideanGeometry.angle, vsub_eq_smul hc, vsub_eq_smul hb, add_sub_cancel_left,
    sub_sub_cancel_left, neg_smul, InnerProductGeometry.angle_neg_right,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hs0,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs0, angle_slope (by linarith)]
  ring

/-- p > 0 のとき，0 < θ₁ - θ₂ < π より 0 < θ < π。 -/
theorem θ_mem_Ioo (p a : ℝ) (hp : 0 < p) : θ p a (a - √p) (a + √p) ∈ Set.Ioo 0 π := by
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  have hlt : arctan (2 * (a - √p)) < arctan (2 * (a + √p)) := arctan_strictMono (by linarith)
  rw [θ_eq_sub p a hp]
  constructor
  · linarith [arctan_lt_pi_div_two (2 * (a + √p)), neg_pi_div_two_lt_arctan (2 * (a - √p))]
  · linarith

/-- p > 0 のとき，θ = π/2 ⇔ 接線 AB，AC が垂直 ⇔ 傾きの積 2b · 2c = -1
（向きのベクトル (1, 2b)，(1, 2c) の内積 1 + 2b · 2c が 0）。 -/
theorem θ_eq_pi_div_two_iff (p a : ℝ) (hp : 0 < p) :
    θ p a (a - √p) (a + √p) = π / 2 ↔ 2 * (a - √p) * (2 * (a + √p)) = -1 := by
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  obtain ⟨hb, hc⟩ := mem_tangent_sqrt p a hp
  rw [θ, EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_smul hc, vsub_eq_smul hb, add_sub_cancel_left, sub_sub_cancel_left, inner_smul_left,
    inner_smul_right, NyushiMath.vec_inner_fin_two, conj_trivial]
  simp only [mul_eq_zero, neg_eq_zero, hs0.ne', false_or]
  constructor <;> intro h <;> linarith

/-- p > 0，1 + 2b · 2c ≠ 0 のとき，tan θ₁ = 2b，tan θ₂ = 2c と加法定理より
tan θ = tan(θ₁ - θ₂) = (2b - 2c)/(1 + 2b · 2c)。 -/
theorem tan_θ (p a : ℝ) (hp : 0 < p) (hk : 1 + 2 * (a - √p) * (2 * (a + √p)) ≠ 0) :
    tan (θ p a (a - √p) (a + √p)) =
      (2 * (a - √p) - 2 * (a + √p)) / (1 + 2 * (a - √p) * (2 * (a + √p))) := by
  have hcos₁ : cos (arctan (2 * (a - √p)) + π) ≠ 0 := by
    rw [cos_add_pi]
    exact neg_ne_zero.2 (cos_arctan_pos _).ne'
  have hcos₂ : cos (arctan (2 * (a + √p))) ≠ 0 := (cos_arctan_pos _).ne'
  rw [eq_div_iff hk, θ_eq_sub p a hp,
    Real.tan_sub' ⟨Real.cos_ne_zero_iff.1 hcos₁, Real.cos_ne_zero_iff.1 hcos₂⟩, tan_add_pi,
    tan_arctan, tan_arctan, div_mul_cancel₀ _ hk]

/-- (2) θ = π/2 のとき，p = a² + 1/4。 -/
theorem part2 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c = π / 2) : p = a ^ 2 + 1 / 4 := by
  obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
  -- 接線 AB，AC が垂直なので 2b · 2c = -1，(1) より 4(a² - p) = -1
  have h4 := (θ_eq_pi_div_two_iff p a hp).1 hθ
  linear_combination (-1 / 4) * h4 - Real.sq_sqrt hp.le

/-- (3) θ ≠ π/2 のとき，tan θ = 4√p / (4p - 4a² - 1)。 -/
theorem part3 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c ≠ π / 2) : tan (θ p a b c) = 4 * √p / (4 * p - 4 * a ^ 2 - 1) := by
  obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  -- θ ≠ π/2 より 1 + 2b · 2c ≠ 0，(1) より 1 + 2b · 2c = -(4p - 4a² - 1)
  have hk : 1 + 2 * (a - √p) * (2 * (a + √p)) ≠ 0 := fun h0 ↦
    hθ ((θ_eq_pi_div_two_iff p a hp).2 (by linarith))
  have hD : 4 * p - 4 * a ^ 2 - 1 ≠ 0 := fun h0 ↦ hk (by linear_combination -h0 - 4 * hs)
  rw [tan_θ p a hp hk, div_eq_div_iff hk hD]
  linear_combination (16 * √p) * hs

/-- 0 < x < π のとき，x ≥ π/3 ⇔ x = π/2 または tan x < 0 または tan x ≥ √3
（π/3 ≤ x < π/2，x = π/2，π/2 < x < π に分ける）。 -/
theorem pi_div_three_le_iff_tan {x : ℝ} (h0 : 0 < x) (hπ : x < π) :
    π / 3 ≤ x ↔ x = π / 2 ∨ tan x < 0 ∨ √3 ≤ tan x := by
  rcases lt_trichotomy x (π / 2) with hx | rfl | hx
  · -- 0 < x < π/2 では tan x > 0 で，tan は増加
    have htan := tan_pos_of_pos_of_lt_pi_div_two h0 hx
    rw [← tan_pi_div_three, (strictMonoOn_tan.le_iff_le ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith, hx⟩).symm]
    constructor
    · intro h
      exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact absurd h hx.ne
      · linarith
      · exact h
  · -- x = π/2
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by linarith [pi_pos]⟩
  · -- π/2 < x < π では tan x = tan(x - π) < 0
    have htan : tan x < 0 := by
      rw [← tan_sub_pi]
      exact tan_neg_of_neg_of_pi_div_two_lt (by linarith) (by linarith)
    exact ⟨fun _ ↦ Or.inr (Or.inl htan), fun _ ↦ by linarith [pi_pos]⟩

/-- p > 0 のとき，θ ≥ π/3 ⇔ 4a² ≥ 4p - (4/√3)√p - 1（(2)(3) を代入する。
4p - 4a² - 1 = 0 なら θ = π/2，4p - 4a² - 1 < 0 なら tan θ < 0，
4p - 4a² - 1 > 0 なら tan θ ≥ √3 ⇔ √3(4p - 4a² - 1) ≤ 4√p）。 -/
theorem pi_div_three_le_θ_iff_le (p a : ℝ) (hp : 0 < p) :
    π / 3 ≤ θ p a (a - √p) (a + √p) ↔ 4 * p - 4 / √3 * √p - 1 ≤ 4 * a ^ 2 := by
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hq : 0 < 4 / √3 * √p := by positivity
  obtain ⟨hθ0, hθπ⟩ := θ_mem_Ioo p a hp
  rw [pi_div_three_le_iff_tan hθ0 hθπ]
  rcases lt_trichotomy (4 * p - 4 * a ^ 2 - 1) 0 with hD | hD | hD
  · -- 4p - 4a² - 1 < 0：θ ≠ π/2 で，tan θ < 0
    have hθ : θ p a (a - √p) (a + √p) ≠ π / 2 := fun h ↦
      hD.ne (by linear_combination (-1) * (θ_eq_pi_div_two_iff p a hp).1 h - 4 * hs)
    rw [part3 p a _ _ hp (cond_sqrt p a hp) hθ]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ Or.inr (Or.inl (div_neg_of_pos_of_neg (by positivity) hD))⟩
  · -- 4p - 4a² - 1 = 0：2b · 2c = -1 なので θ = π/2
    have hθ : θ p a (a - √p) (a + √p) = π / 2 :=
      (θ_eq_pi_div_two_iff p a hp).2 (by linear_combination (-1) * hD - 4 * hs)
    exact ⟨fun _ ↦ by linarith, fun _ ↦ Or.inl hθ⟩
  · -- 4p - 4a² - 1 > 0：tan θ > 0 なので tan θ ≥ √3 ⇔ √3(4p - 4a² - 1) ≤ 4√p
    have hθ : θ p a (a - √p) (a + √p) ≠ π / 2 := fun h ↦
      hD.ne' (by linear_combination (-1) * (θ_eq_pi_div_two_iff p a hp).1 h - 4 * hs)
    have htan : 0 < 4 * √p / (4 * p - 4 * a ^ 2 - 1) := by positivity
    have hkey : √3 * (4 * p - 4 * a ^ 2 - 1) ≤ 4 * √p ↔ 4 * p - 4 * a ^ 2 - 1 ≤ 4 / √3 * √p := by
      rw [div_mul_eq_mul_div, le_div_iff₀' h30]
    rw [part3 p a _ _ hp (cond_sqrt p a hp) hθ, le_div_iff₀ hD, hkey]
    constructor
    · rintro (h | h | h)
      · exact absurd h hθ
      · linarith
      · linarith
    · intro h
      exact Or.inr (Or.inr (by linarith))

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
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have e : √3 * (4 / √3 * √p) = 4 * √p := by field_simp
  constructor
  · rintro ⟨hp, H⟩
    -- すべての a で 4a² ≥ 4p - (4/√3)√p - 1 なので，a = 0 として 4p - (4/√3)√p - 1 ≤ 0，
    -- √3 を掛けて √3(4p - 1) ≤ 4√p，すなわち (2√p - √3)(2√3√p + 1) ≤ 0
    have h := (pi_div_three_le_θ_iff_le p 0 hp).1 (H 0 _ _ (cond_sqrt p 0 hp))
    refine ⟨hp, (sqrt_three_mul_le_iff p hp).1 ?_⟩
    linear_combination √3 * h + e
  · rintro ⟨hp, hp'⟩
    -- 4p - (4/√3)√p - 1 ≤ 0 ≤ 4a²
    have h3 := (sqrt_three_mul_le_iff p hp).2 hp'
    have h' : 4 * p - 4 / √3 * √p - 1 ≤ 0 :=
      le_of_mul_le_mul_left (by linear_combination h3 - e) h30
    refine ⟨hp, fun a b c h ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
    rw [pi_div_three_le_θ_iff_le p a hp]
    nlinarith [sq_nonneg a]

namespace Alt.InnerProduct

/-- p > 0 のとき，cos θ = (4p - 4a² - 1)/√((4p - 4a² - 1)² + 16p)（ベクトル AB，AC の内積から）。 -/
theorem cos_θ (p a : ℝ) (hp : 0 < p) : cos (θ p a (a - √p) (a + √p)) =
    (4 * p - 4 * a ^ 2 - 1) / √((4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p) := by
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  rw [θ, EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
  simp only [vsub_eq_sub, NyushiMath.inner_eq_fin_two, NyushiMath.norm_eq_fin_two, Fin.isValue,
    PiLp.sub_apply, Matrix.cons_val_zero, add_sub_cancel_left, sub_sub_cancel_left, mul_neg,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, even_two, Even.neg_pow]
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

/-- (2) 別解（ベクトルの内積）：θ = π/2 のとき，p = a² + 1/4。 -/
theorem part2 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c = π / 2) : p = a ^ 2 + 1 / 4 := by
  obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
  have hD := Real.sqrt_pos.2 (by positivity : 0 < (4 * p - 4 * a ^ 2 - 1) ^ 2 + 16 * p)
  have hcos := cos_θ p a hp
  rw [hθ, Real.cos_pi_div_two, eq_comm, div_eq_zero_iff] at hcos
  rcases hcos with hk | hk <;> linarith

/-- (3) 別解（ベクトルの内積）：θ ≠ π/2 のとき，tan θ = 4√p / (4p - 4a² - 1)。 -/
theorem part3 (p a b c : ℝ) (hp : 0 < p) (h : Cond p a b c)
    (hθ : θ p a b c ≠ π / 2) : tan (θ p a b c) = 4 * √p / (4 * p - 4 * a ^ 2 - 1) := by
  obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
  have hs : √p ^ 2 = p := Real.sq_sqrt hp.le
  -- θ ≠ π/2 より 4p - 4a² - 1 ≠ 0
  have hk' : 1 + 2 * (a - √p) * (2 * (a + √p)) ≠ 0 := fun h0 ↦
    hθ ((θ_eq_pi_div_two_iff p a hp).2 (by linarith))
  have hk : 4 * p - 4 * a ^ 2 - 1 ≠ 0 := fun h0 ↦ hk' (by linear_combination -h0 - 4 * hs)
  -- AB · AC = p(4p - 4a² - 1)，AB，AC の外積 = p · 4√p
  have hdot : (a + √p - a) * (a - √p - a) +
      ((a + √p) ^ 2 + p - a ^ 2) * ((a - √p) ^ 2 + p - a ^ 2) = p * (4 * p - 4 * a ^ 2 - 1) := by
    generalize √p = s at hs ⊢
    subst hs
    ring
  have hcr : (a + √p - a) * ((a - √p) ^ 2 + p - a ^ 2) -
      (a - √p - a) * ((a + √p) ^ 2 + p - a ^ 2) = p * (4 * √p) := by
    generalize √p = s at hs ⊢
    subst hs
    ring
  rw [θ, NyushiMath.tan_angle_fin_two _ _ _ (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hdot]
    exact mul_ne_zero hp.ne' hk)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hdot, hcr, abs_of_pos (by positivity), mul_div_mul_left _ _ hp.ne']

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
/-- (4) 別解（ベクトルの内積）：すべての実数 a に対して θ ≥ π/3 となる正の実数 p の範囲は 0 < p ≤ 3/4。 -/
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

end Alt.InnerProduct

namespace Alt.SubtendedAngle

/-- 平面のベクトル u，v と u'，v' について，内積と，張る平行四辺形の符号つき面積 u₀v₁ - v₀u₁ が
それぞれ等しければ，なす角も等しい（‖u‖²‖v‖² = (内積)² + (面積)² より cos が等しい）。 -/
theorem angle_eq_of_inner_eq {u v u' v' : Plane}
    (hi : u 0 * v 0 + u 1 * v 1 = u' 0 * v' 0 + u' 1 * v' 1)
    (hc : u 0 * v 1 - v 0 * u 1 = u' 0 * v' 1 - v' 0 * u' 1) :
    InnerProductGeometry.angle u v = InnerProductGeometry.angle u' v' := by
  have hn : ‖u‖ * ‖v‖ = ‖u'‖ * ‖v'‖ := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    linear_combination (u 0 * v 0 + u 1 * v 1 + (u' 0 * v' 0 + u' 1 * v' 1)) * hi +
      (u 0 * v 1 - v 0 * u 1 + (u' 0 * v' 1 - v' 0 * u' 1)) * hc
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hn, NyushiMath.inner_eq_fin_two,
    NyushiMath.inner_eq_fin_two, hi]

/-- d > 0，t < 0，M(1, -d)，N(1, d)，P(0, t) とする。3点 O，M，N を通る円
x² + y² = (1 + d²)x は O で y 軸に接し，P はその円の外にある。線分 PN とこの円の N 以外の交点を K とすると，K は P と N の間にあり
（方べきの定理 PK · PN = PO² より PK/PN = t²/(1 + (d - t)²)），∠MKN = ∠MON（円周角。ここでは
内積と面積を比べて確かめる）。 -/
theorem exists_inscribed {d t : ℝ} (hd : 0 < d) (ht : t < 0) :
    ∃ K : Plane, Sbtw ℝ !₂[0, t] K !₂[1, d] ∧ K 0 ^ 2 + K 1 ^ 2 = (1 + d ^ 2) * K 0 ∧
      ∠ !₂[1, -d] K !₂[1, d] = ∠ !₂[1, -d] (0 : Plane) !₂[1, d] := by
  have hD : 0 < 1 + (d - t) ^ 2 := by positivity
  set l := t ^ 2 / (1 + (d - t) ^ 2)
  have hl : l * (1 + (d - t) ^ 2) = t ^ 2 := div_mul_cancel₀ _ hD.ne'
  have hl0 : 0 < l := div_pos (pow_pos (neg_pos.2 ht) 2 |>.trans_eq (neg_sq t)) hD
  have hl1 : l < 1 := by
    rw [div_lt_one hD]
    nlinarith
  refine ⟨AffineMap.lineMap !₂[0, t] !₂[1, d] l,
    sbtw_lineMap_iff.2 ⟨fun h ↦ ?_, hl0, hl1⟩, ?_, ?_⟩
  · have := congrArg (fun v : Plane ↦ v 0) h
    simp at this
  · simp [AffineMap.lineMap_apply]
    linear_combination (l - 1) * hl
  · -- KN→ = (1 - l)PN→ なので，KM→ と PN→ = (1, d - t) のなす角を OM→ と ON→ のなす角と比べる。
    have hN : (!₂[1, d] : Plane) -ᵥ AffineMap.lineMap !₂[0, t] !₂[1, d] l =
        (1 - l) • !₂[1, d - t] := by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply]
      ring
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hN,
      InnerProductGeometry.angle_smul_right_of_pos _ _ (sub_pos.2 hl1)]
    apply angle_eq_of_inner_eq
    · simp [AffineMap.lineMap_apply]
      linear_combination -hl
    · simp [AffineMap.lineMap_apply]
      ring

/-- 点 P(0, t) から線分 MN（M(1, -d)，N(1, d)）を見込む角は，傾き -d - t，d - t の2つの向きの
なす角 |arctan(-d - t) - arctan(d - t)|。 -/
theorem angle_eq (d t : ℝ) :
    ∠ (!₂[1, -d] : Plane) !₂[0, t] !₂[1, d] = |arctan (-d - t) - arctan (d - t)| := by
  have e (m : ℝ) : (!₂[1, m] : Plane) -ᵥ !₂[0, t] = !₂[1, m - t] := by
    ext i
    fin_cases i <;> simp
  rw [EuclideanGeometry.angle, e, e, NyushiMath.angle_slope_fin_two]

/-- K が線分 PN の内部の点のとき，∠MKN は三角形 MPK の外角なので ∠MPN ≤ ∠MKN。 -/
theorem angle_le_of_sbtw {M P K N : Plane} (h : Sbtw ℝ P K N) : ∠ M P N ≤ ∠ M K N := by
  have h1 : ∠ M K N = ∠ K M P + ∠ M P K := exterior_angle_eq_angle_add_angle N h.symm
  have h2 : ∠ M P K = ∠ M P N := h.angle_eq_right M
  have h3 : 0 ≤ ∠ K M P := EuclideanGeometry.angle_nonneg K M P
  rw [h1, h2]
  exact le_add_of_nonneg_left h3

/-- P(0, t) が原点の下側（t < 0）にあるとき ∠MPN ≤ ∠MON：線分 PN と円の交点 K をとると
∠MPN ≤ ∠MKN = ∠MON。 -/
theorem angle_le_of_neg {d t : ℝ} (hd : 0 < d) (ht : t < 0) :
    ∠ (!₂[1, -d] : Plane) !₂[0, t] !₂[1, d] ≤ ∠ !₂[1, -d] (0 : Plane) !₂[1, d] := by
  obtain ⟨K, hK, -, h⟩ := exists_inscribed hd ht
  rw [← h]
  exact angle_le_of_sbtw hK

/-- 長さ一定の線分 MN（M(1, -d)，N(1, d)）を y 軸上の点 P(0, t) から見込む角は，P が MN の
垂直二等分線上にあるとき（t = 0）に最大（t > 0 のときは x 軸に関して対称に移す）。 -/
theorem angle_le {d : ℝ} (hd : 0 < d) (t : ℝ) :
    ∠ (!₂[1, -d] : Plane) !₂[0, t] !₂[1, d] ≤ ∠ !₂[1, -d] (0 : Plane) !₂[1, d] := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact angle_le_of_neg hd ht
  · rw [show (!₂[0, 0] : Plane) = 0 by ext i; fin_cases i <;> simp]
  · have h := angle_le_of_neg hd (neg_neg_of_pos ht)
    rw [angle_eq] at h ⊢
    rwa [show -d - -t = -(d - t) by ring, show d - -t = -(-d - t) by ring, arctan_neg, arctan_neg,
      show -arctan (d - t) - -arctan (-d - t) = arctan (-d - t) - arctan (d - t) by ring] at h

/-- 見込む角の最大値は ∠MON = 2 arctan d。 -/
theorem angle_origin {d : ℝ} (hd : 0 < d) :
    ∠ (!₂[1, -d] : Plane) 0 !₂[1, d] = 2 * arctan d := by
  have h := angle_eq d 0
  rw [show (!₂[0, 0] : Plane) = 0 by ext i; fin_cases i <;> simp, sub_zero, sub_zero,
    arctan_neg] at h
  rw [h, show -arctan d - arctan d = -(2 * arctan d) by ring, abs_neg,
    abs_of_pos (mul_pos two_pos (arctan_pos.2 hd))]

/-- AB→ は (1, 2b) と逆向き，AC→ は (1, 2c) と同じ向きなので，θ は2つの傾き 2b，2c の向きのなす角の
補角。2b = 2a - 2√p，2c = 2a + 2√p なので，その角は点 P(0, -2a) から長さ 4√p の線分 MN
（M(1, -2√p)，N(1, 2√p)）を見込む角に等しい。 -/
theorem θ_eq_pi_sub (p a : ℝ) (hp : 0 < p) :
    θ p a (a - √p) (a + √p) =
      π - ∠ (!₂[1, -(2 * √p)] : Plane) !₂[0, -(2 * a)] !₂[1, 2 * √p] := by
  have hs0 : 0 < √p := Real.sqrt_pos.2 hp
  obtain ⟨hb, hc⟩ := mem_tangent_sqrt p a hp
  rw [θ, EuclideanGeometry.angle, vsub_eq_smul hc, vsub_eq_smul hb, add_sub_cancel_left,
    sub_sub_cancel_left, neg_smul, InnerProductGeometry.angle_neg_right,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hs0,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs0, InnerProductGeometry.angle_comm,
    NyushiMath.angle_slope_fin_two, angle_eq]
  ring_nf

/-- π - 2 arctan(2√p) ≥ π/3 ⇔ 2√p ≤ √3 ⇔ p ≤ 3/4。 -/
theorem pi_div_three_le_iff {p : ℝ} (hp : 0 < p) :
    π / 3 ≤ π - 2 * arctan (2 * √p) ↔ p ≤ 3 / 4 := by
  have h2 : π / 3 ≤ π - 2 * arctan (2 * √p) ↔ arctan (2 * √p) ≤ arctan √3 := by
    rw [arctan_sqrt_three]
    constructor <;> intro h <;> linarith
  rw [h2, arctan_strictMono.le_iff_le, ← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hp.le, Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

/-- (4) 別解（線分を見込む角）：すべての実数 a に対して θ ≥ π/3 となる正の実数 p の範囲は
0 < p ≤ 3/4。 -/
theorem part4 (p : ℝ) :
    (0 < p ∧ ∀ a b c, Cond p a b c → π / 3 ≤ θ p a b c) ↔ p ∈ Set.Ioc 0 (3 / 4) := by
  constructor
  · rintro ⟨hp, H⟩
    have hd : 0 < 2 * √p := mul_pos two_pos (Real.sqrt_pos.2 hp)
    -- a = 0 のとき θ = π - 2 arctan(2√p)。
    have h := H 0 _ _ (cond_sqrt p 0 hp)
    rw [θ_eq_pi_sub p 0 hp, mul_zero, neg_zero,
      show (!₂[0, 0] : Plane) = 0 by ext i; fin_cases i <;> simp, angle_origin hd] at h
    exact ⟨hp, (pi_div_three_le_iff hp).1 h⟩
  · rintro ⟨hp, hp'⟩
    have hd : 0 < 2 * √p := mul_pos two_pos (Real.sqrt_pos.2 hp)
    refine ⟨hp, fun a b c h ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := part1 p a b c hp h
    rw [θ_eq_pi_sub p a hp]
    have h1 := angle_le hd (-(2 * a))
    rw [angle_origin hd] at h1
    linarith [(pi_div_three_le_iff hp).2 hp']

end Alt.SubtendedAngle

end NyushiMath.Nagoya.Y2026.Humanities.Problem01
