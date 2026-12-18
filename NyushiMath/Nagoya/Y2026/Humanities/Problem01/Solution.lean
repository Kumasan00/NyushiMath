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
  have h0 : 0 ≤ arctan m₁ - arctan m₂ := sub_nonneg.2 (arctan_strictMono.monotone h)
  have hπ : arctan m₁ - arctan m₂ ≤ π := by
    linarith [arctan_lt_pi_div_two m₁, neg_pi_div_two_lt_arctan m₂]
  have h₁ := Real.sqrt_pos.2 (by positivity : 0 < 1 + m₁ ^ 2)
  have h₂ := Real.sqrt_pos.2 (by positivity : 0 < 1 + m₂ ^ 2)
  rw [InnerProductGeometry.angle, ← Real.arccos_cos h0 hπ, cos_sub, cos_arctan, cos_arctan,
    sin_arctan, sin_arctan]
  congr 1
  simp only [EuclideanSpace.norm_eq, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two,
    dotProduct]
  simp only [Fin.isValue, Matrix.cons_val_zero, Pi.star_apply, star_trivial, mul_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one, one_pow, norm_eq_abs, sq_abs, one_div]
  field_simp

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
    inner_smul_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  simp only [ringHom_apply, Fin.isValue, Matrix.cons_val_zero, Pi.star_apply, star_trivial,
    mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, mul_neg, neg_eq_zero,
    mul_eq_zero, or_self_left]
  rw [or_iff_right hs0.ne']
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

end NyushiMath.Nagoya.Y2026.Humanities.Problem01
