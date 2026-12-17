module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第8問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem08/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem08

open Complex EuclideanGeometry Real

/-- 四角形 PQRS が正方形：4辺の長さが等しく（P ≠ Q），4つの角がすべて直角。 -/
def IsSquareQuad (P Q R S : ℂ) : Prop :=
  P ≠ Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R S ∧ dist R S = dist S P ∧
    ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ ∠ Q R S = π / 2 ∧ ∠ R S P = π / 2

/-- T は正方形 PQRS の中心：2本の対角線 PR，QS の交点。 -/
def IsCenter (P Q R S T : ℂ) : Prop :=
  T ∈ segment ℝ P R ∧ T ∈ segment ℝ Q S

/-- T から見て4点 P，Q，R，S は反時計回りに並ぶ：T を始点とする偏角（実軸の正の向きから
反時計回りに測った角）a < b < c < d < a + 2π をもつ。 -/
def CCWOrder (T P Q R S : ℂ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a + 2 * π ∧
    P - T = ‖P - T‖ * exp (a * I) ∧ Q - T = ‖Q - T‖ * exp (b * I) ∧
    R - T = ‖R - T‖ * exp (c * I) ∧ S - T = ‖S - T‖ * exp (d * I)

/-- ベクトル BA と BC の内積が 0 ならば ∠ABC = π/2。 -/
theorem angle_of_inner {a b c : ℂ}
    (h : (a - b).re * (c - b).re + (a - b).im * (c - b).im = 0) : ∠ a b c = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, Complex.inner]
  simp only [mul_re, conj_re, conj_im]
  linarith

/-- p ≠ q，σ = ±1 のとき，r = q + σi(q - p)，s = p + σi(q - p) とすると PQRS は正方形。 -/
theorem isSquareQuad_of {p q : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpq : p ≠ q) :
    IsSquareQuad p q (q + σ * I * (q - p)) (p + σ * I * (q - p)) := by
  have hn : ‖(σ : ℂ) * I * (q - p)‖ = ‖q - p‖ := by rcases hσ with rfl | rfl <;> simp
  have hperp (c : ℝ) :
      (q - p).re * (c * I * (q - p)).re + (q - p).im * (c * I * (q - p)).im = 0 := by
    simp; ring
  have hqr : q - (q + σ * I * (q - p)) = -(σ * I * (q - p)) := by ring
  refine ⟨hpq, ?_, ?_, ?_, angle_of_inner ?_, angle_of_inner ?_, angle_of_inner ?_,
    angle_of_inner ?_⟩
  · rw [Complex.dist_eq, Complex.dist_eq, hqr, norm_neg, hn, norm_sub_rev]
  · rw [Complex.dist_eq, Complex.dist_eq, hqr,
      show q + σ * I * (q - p) - (p + σ * I * (q - p)) = q - p by ring, norm_neg, hn]
  · rw [Complex.dist_eq, Complex.dist_eq,
      show q + σ * I * (q - p) - (p + σ * I * (q - p)) = q - p by ring,
      show p + σ * I * (q - p) - p = σ * I * (q - p) by ring, hn]
  · rw [show p + σ * I * (q - p) - p = σ * I * (q - p) by ring]
    linarith [hperp σ]
  · rw [show q + σ * I * (q - p) - q = σ * I * (q - p) by ring, show p - q = -(q - p) by ring]
    simp only [neg_re, neg_im]
    linarith [hperp σ]
  · rw [show q - (q + σ * I * (q - p)) = (-σ : ℝ) * I * (q - p) by push_cast; ring,
      show p + σ * I * (q - p) - (q + σ * I * (q - p)) = -(q - p) by ring]
    simp only [neg_re, neg_im]
    linarith [hperp (-σ)]
  · rw [show q + σ * I * (q - p) - (p + σ * I * (q - p)) = q - p by ring,
      show p - (p + σ * I * (q - p)) = (-σ : ℝ) * I * (q - p) by push_cast; ring]
    exact hperp (-σ)

/-- p + (1 + σi)(q - p)/2 は対角線 PR，QS の中点で，中心である。 -/
theorem isCenter_of (p q : ℂ) (σ : ℝ) :
    IsCenter p q (q + σ * I * (q - p)) (p + σ * I * (q - p)) (p + (1 + σ * I) * (q - p) / 2) :=
  ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [Complex.real_smul]; ring⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [Complex.real_smul]; ring⟩⟩

/-- e^{iθ} = w ならば，wv の偏角として arg v + θ がとれる。 -/
theorem mul_eq_norm_mul_exp {v w : ℂ} {θ : ℝ} (hw : exp (θ * I) = w) :
    w * v = ‖w * v‖ * exp ((arg v + θ : ℝ) * I) := by
  have h1 : ‖w‖ = 1 := by rw [← hw]; exact norm_exp_ofReal_mul_I θ
  rw [norm_mul, h1, one_mul, ofReal_add, add_mul, Complex.exp_add, hw]
  nth_rewrite 1 [← norm_mul_exp_arg_mul_I v]
  ring

/-- (1) の設定をみたす正方形が存在する：P ≠ Q となる任意の頂点 P，Q に対し，正方形 PQRS で
その中心 T から見て P，Q，R，S が反時計回りに並ぶものがとれる。 -/
theorem exists_square (p q : ℂ) (hpq : p ≠ q) :
    ∃ r s t : ℂ, IsSquareQuad p q r s ∧ IsCenter p q r s t ∧ CCWOrder t p q r s := by
  refine ⟨_, _, _, isSquareQuad_of (Or.inl rfl) hpq, isCenter_of p q 1, ?_⟩
  set v := -(1 + I) * (q - p) / 2
  have e0 : exp ((0 : ℝ) * I) = 1 := by simp
  have e1 : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have e2 : exp ((π : ℝ) * I) = -1 := exp_pi_mul_I
  have e3 : exp ((π + π / 2 : ℝ) * I) = -I := by
    rw [ofReal_add, add_mul, Complex.exp_add, e2, e1]; ring
  refine ⟨arg v + 0, arg v + π / 2, arg v + π, arg v + (π + π / 2), by linarith [pi_pos],
    by linarith [pi_pos], by linarith [pi_pos], by linarith [pi_pos], ?_, ?_, ?_, ?_⟩
  · have h : p - (p + (1 + ((1 : ℝ) : ℂ) * I) * (q - p) / 2) = 1 * v := by
      simp only [v]; push_cast; ring
    rw [h]; exact mul_eq_norm_mul_exp e0
  · have h : q - (p + (1 + ((1 : ℝ) : ℂ) * I) * (q - p) / 2) = I * v := by
      simp only [v]; push_cast; ring_nf; rw [I_sq]; ring
    rw [h]; exact mul_eq_norm_mul_exp e1
  · have h : q + ((1 : ℝ) : ℂ) * I * (q - p) - (p + (1 + ((1 : ℝ) : ℂ) * I) * (q - p) / 2) =
        -1 * v := by
      simp only [v]; push_cast; ring
    rw [h]; exact mul_eq_norm_mul_exp e2
  · have h : p + ((1 : ℝ) : ℂ) * I * (q - p) - (p + (1 + ((1 : ℝ) : ℂ) * I) * (q - p) / 2) =
        -I * v := by
      simp only [v]; push_cast; ring_nf; rw [I_sq]; ring
    rw [h]; exact mul_eq_norm_mul_exp e3

/-- 長さが等しく直交する2つのベクトル：v は u を ±90° 回転したもの（v = ±iu）。 -/
theorem eq_I_mul_of_perp {u v : ℂ} (hn : ‖v‖ = ‖u‖) (hperp : u.re * v.re + u.im * v.im = 0) :
    v = I * u ∨ v = -(I * u) := by
  have hn2 : v.re ^ 2 + v.im ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    have := congrArg (· ^ 2) hn
    simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
  have key : (u.re * v.im - u.im * v.re) ^ 2 = (u.re ^ 2 + u.im ^ 2) ^ 2 := by
    linear_combination (u.re ^ 2 + u.im ^ 2) * hn2 - (u.re * v.re + u.im * v.im) * hperp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 key with h | h
  · left
    have h0 : (v.re + u.im) ^ 2 + (v.im - u.re) ^ 2 = 0 := by nlinarith
    have h1 : v.re + u.im = 0 := by nlinarith [sq_nonneg (v.re + u.im), sq_nonneg (v.im - u.re)]
    have h2 : v.im - u.re = 0 := by nlinarith [sq_nonneg (v.re + u.im), sq_nonneg (v.im - u.re)]
    apply Complex.ext <;> simp <;> linarith
  · right
    have h0 : (v.re - u.im) ^ 2 + (v.im + u.re) ^ 2 = 0 := by nlinarith
    have h1 : v.re - u.im = 0 := by nlinarith [sq_nonneg (v.re - u.im), sq_nonneg (v.im + u.re)]
    have h2 : v.im + u.re = 0 := by nlinarith [sq_nonneg (v.re - u.im), sq_nonneg (v.im + u.re)]
    apply Complex.ext <;> simp <;> linarith

/-- ∠ABC = π/2 ならば，ベクトル BA と BC の内積は 0。 -/
theorem inner_of_angle {a b c : ℂ} (h : ∠ a b c = π / 2) :
    (a - b).re * (c - b).re + (a - b).im * (c - b).im = 0 := by
  have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 h
  rw [vsub_eq_sub, vsub_eq_sub, Complex.inner] at this
  simp only [mul_re, conj_re, conj_im] at this
  linarith

/-- 正方形 PQRS は，ある σ = ±1 で r = q + σi(q - p)，s = p + σi(q - p) と表せる（QR→，PS→ は
PQ→ を同じ向きに 90° 回転したもの）。 -/
theorem square_eq {p q r s : ℂ} (hsq : IsSquareQuad p q r s) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ r = q + σ * I * (q - p) ∧ s = p + σ * I * (q - p) := by
  obtain ⟨hpq, h1, h2, h3, hP, hQ, hR, _⟩ := hsq
  simp only [Complex.dist_eq] at h1 h2 h3
  have hu : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 ≠ 0 := by
    intro h
    have h' : q - p = 0 := by
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]
    exact hpq (sub_eq_zero.1 h').symm
  have hr : r - q = I * (q - p) ∨ r - q = -(I * (q - p)) := by
    refine eq_I_mul_of_perp ?_ ?_
    · rw [norm_sub_rev r q, ← h1, norm_sub_rev]
    · have := inner_of_angle hQ
      simp only [sub_re, sub_im] at this ⊢
      linarith
  have hs : s - p = I * (q - p) ∨ s - p = -(I * (q - p)) := by
    refine eq_I_mul_of_perp ?_ ?_
    · rw [← h3, ← h2, ← h1, norm_sub_rev]
    · have := inner_of_angle hP
      simp only [sub_re, sub_im] at this ⊢
      linarith
  have hR' := inner_of_angle hR
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · exact ⟨1, Or.inl rfl, by push_cast; linear_combination hr, by push_cast; linear_combination hs⟩
  · exfalso
    rw [show q - r = -(I * (q - p)) by linear_combination -hr,
      show s - r = -(q - p) - 2 * (I * (q - p)) by linear_combination hs - hr] at hR'
    simp at hR'
    apply hu
    linear_combination hR' / 2
  · exfalso
    rw [show q - r = I * (q - p) by linear_combination -hr,
      show s - r = -(q - p) + 2 * (I * (q - p)) by linear_combination hs - hr] at hR'
    simp at hR'
    apply hu
    linear_combination hR' / 2
  · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination hr, by push_cast; linear_combination hs⟩

/-- 正方形 PQRS（r = q + σi(q - p)，s = p + σi(q - p)）の中心は t = p + (1 + σi)(q - p)/2
（対角線 PR，QS の中点）。 -/
theorem center_eq {p q t : ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hpq : p ≠ q)
    (hT : IsCenter p q (q + σ * I * (q - p)) (p + σ * I * (q - p)) t) :
    t = p + (1 + σ * I) * (q - p) / 2 := by
  obtain ⟨⟨a, b, -, -, hab, rfl⟩, ⟨c, d, -, -, hcd, h⟩⟩ := hT
  simp only [Complex.real_smul] at h ⊢
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have hcd' : (c : ℂ) + d = 1 := by exact_mod_cast hcd
  have key : ((b : ℂ) + b * σ * I - c - d * σ * I) * (q - p) = 0 := by
    linear_combination -h - p * hab' + p * hcd'
  have hc0 := (mul_eq_zero.1 key).resolve_right (sub_ne_zero.2 hpq.symm)
  have hre := congrArg Complex.re hc0
  have him := congrArg Complex.im hc0
  simp at hre him
  have hbd : b = d := by
    rcases hσ with rfl | rfl <;> linarith
  have hb : (b : ℂ) = 1 / 2 := by
    have : b = 1 / 2 := by linarith
    rw [this]; push_cast; ring
  have ha : (a : ℂ) = 1 / 2 := by linear_combination hab' - hb
  rw [ha, hb]
  ring

/-- 偏角 x < y < x + 2π について e^{iy} = -i e^{ix} ならば y = x + 3π/2。 -/
theorem eq_add_three_pi_div_two {x y : ℝ} (h₁ : x < y) (h₂ : y < x + 2 * π)
    (h : exp (y * I) = -I * exp (x * I)) : y = x + 3 * π / 2 := by
  have h' : exp (y * I) = exp ((x - π / 2 : ℝ) * I) := by
    rw [h, ofReal_sub, sub_mul, Complex.exp_sub, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I,
      div_eq_mul_inv, inv_I]
    ring
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h'
  have him := congrArg Complex.im hn
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, ofReal_sub,
    ofReal_div, ofReal_ofNat, add_im, sub_re, div_ofNat_re, sub_im, div_ofNat_im, zero_div,
    sub_self, intCast_re, mul_re, re_ofNat, im_ofNat, sub_zero, zero_mul, intCast_im] at him
  have hn1 : (0 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith [pi_pos]
  have hn2 : (n : ℝ) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [pi_pos]
  have : n = 1 := by
    have : (0 : ℤ) < n := by exact_mod_cast hn1
    have : n < (2 : ℤ) := by exact_mod_cast hn2
    omega
  subst this
  push_cast at him
  linarith

/-- z₂ = -iz₁（z₁ ≠ 0）で，z₁，z₂ の偏角を x，y とすると e^{iy} = -i e^{ix}。 -/
theorem exp_eq_of_eq_neg_I_mul {z₁ z₂ : ℂ} {x y : ℝ} (hz : z₁ ≠ 0) (h : z₂ = -I * z₁)
    (h₁ : z₁ = ‖z₁‖ * exp (x * I)) (h₂ : z₂ = ‖z₂‖ * exp (y * I)) :
    exp (y * I) = -I * exp (x * I) := by
  have hn : ‖z₂‖ = ‖z₁‖ := by rw [h]; simp
  have hz' : (‖z₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  apply mul_left_cancel₀ hz'
  calc (‖z₁‖ : ℂ) * exp (y * I) = ‖z₂‖ * exp (y * I) := by rw [hn]
    _ = -I * z₁ := by rw [← h₂, h]
    _ = -I * (‖z₁‖ * exp (x * I)) := by rw [← h₁]
    _ = ‖z₁‖ * (-I * exp (x * I)) := by ring

/-- T を中心に P を反時計回りに π/2 だけ回転すると Q に一致する：q - t = i(p - t)。 -/
theorem sub_eq_I_mul {p q r s t : ℂ} (hsq : IsSquareQuad p q r s) (hT : IsCenter p q r s t)
    (hccw : CCWOrder t p q r s) : q - t = I * (p - t) := by
  obtain ⟨σ, hσ, rfl, rfl⟩ := square_eq hsq
  have hpq := hsq.1
  have ht := center_eq hσ hpq hT
  have hu : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  rcases hσ with rfl | rfl
  · rw [ht]; push_cast; ring_nf; rw [I_sq]; ring
  · exfalso
    obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hP, hQ, hR, -⟩ := hccw
    have hpt : p - t ≠ 0 := by
      rw [ht]; push_cast
      intro h
      apply hu
      have : (1 - I) * (q - p) = 0 := by linear_combination -2 * h
      exact (mul_eq_zero.1 this).resolve_left (by
        intro h1; have := congrArg Complex.im h1; simp at this)
    have hqt : q - t = -I * (p - t) := by
      rw [ht]; push_cast; ring_nf; rw [I_sq]; ring
    have hrt : q + ((-1 : ℝ) : ℂ) * I * (q - p) - t = -I * (q - t) := by
      rw [ht]; push_cast; ring_nf; rw [I_sq]; ring
    have hqt0 : q - t ≠ 0 := by
      rw [hqt]; exact mul_ne_zero (by simp) hpt
    have hb := eq_add_three_pi_div_two hab (by linarith) (exp_eq_of_eq_neg_I_mul hpt hqt hP hQ)
    have hc := eq_add_three_pi_div_two hbc (by linarith) (exp_eq_of_eq_neg_I_mul hqt0 hrt hQ hR)
    linarith [pi_pos]

/-- (1) 中心 T を表す複素数は t = (q - ip)/(1 - i)。 -/
theorem part1 (p q r s t : ℂ) (hsq : IsSquareQuad p q r s) (hT : IsCenter p q r s t)
    (hccw : CCWOrder t p q r s) : t = (q - I * p) / (1 - I) := by
  have h := sub_eq_I_mul hsq hT hccw
  have h1 : (1 : ℂ) - I ≠ 0 := by
    intro h1; have := congrArg Complex.im h1; simp at this
  rw [eq_div_iff h1]
  linear_combination -h

/-- 四角形 ABCD が凸四角形：すべての内角が 180° 未満。隣り合う頂点は異なり，頂点 v（前の頂点 u，
次の頂点 w）での内角は，周 A → B → C → D → A が反時計回りなら arg((u - v)/(w - v))，時計回りなら
-arg((u - v)/(w - v)) で，これらがすべて (0, π) にある。 -/
def IsConvexQuad (α β γ δ : ℂ) : Prop :=
  α ≠ β ∧ β ≠ γ ∧ γ ≠ δ ∧ δ ≠ α ∧
    ((arg ((δ - α) / (β - α)) ∈ Set.Ioo 0 π ∧ arg ((α - β) / (γ - β)) ∈ Set.Ioo 0 π ∧
        arg ((β - γ) / (δ - γ)) ∈ Set.Ioo 0 π ∧ arg ((γ - δ) / (α - δ)) ∈ Set.Ioo 0 π) ∨
      (arg ((δ - α) / (β - α)) ∈ Set.Ioo (-π) 0 ∧ arg ((α - β) / (γ - β)) ∈ Set.Ioo (-π) 0 ∧
        arg ((β - γ) / (δ - γ)) ∈ Set.Ioo (-π) 0 ∧ arg ((γ - δ) / (α - δ)) ∈ Set.Ioo (-π) 0))

/-- 凸四角形 ABCD（周とその内部）：4頂点の凸包。 -/
noncomputable def quad (α β γ δ : ℂ) : Set ℂ := convexHull ℝ {α, β, γ, δ}

/-- X は，図形 K の外側に描いた線分 UV を1辺とする正方形の中心：正方形 UVEF で，
正方形（周とその内部，4頂点の凸包）が K の内部と共有点をもたないものがあり，X はその中心。 -/
def IsOuterSquareCenter (U V : ℂ) (K : Set ℂ) (X : ℂ) : Prop :=
  ∃ E F : ℂ, IsSquareQuad U V E F ∧ Disjoint (convexHull ℝ {U, V, E, F}) (interior K) ∧
    IsCenter U V E F X

/-- (2) の設定：ABCD は凸四角形で，X，Y，Z，W はそれぞれ ABCD の外側に描いた線分 AB，BC，CD，DA
を1辺とする正方形の中心。 -/
def Setting (α β γ δ x y z w : ℂ) : Prop :=
  IsConvexQuad α β γ δ ∧ IsOuterSquareCenter α β (quad α β γ δ) x ∧
    IsOuterSquareCenter β γ (quad α β γ δ) y ∧ IsOuterSquareCenter γ δ (quad α β γ δ) z ∧
    IsOuterSquareCenter δ α (quad α β γ δ) w

/-- 凸四角形が存在する。 -/
theorem exists_isConvexQuad : ∃ α β γ δ : ℂ, IsConvexQuad α β γ δ := by
  have hI : arg I ∈ Set.Ioo 0 π := by rw [arg_I]; constructor <;> linarith [pi_pos]
  refine ⟨0, 1, 1 + I, I, by simp, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h; have := congrArg Complex.im h; simp at this
  · intro h; have := congrArg Complex.re h; simp at this
  · intro h; have := congrArg Complex.im h; simp at this
  · convert hI using 2; simp
  · convert hI using 2; rw [div_eq_iff (by simp)]; ring_nf; rw [I_sq]
  · convert hI using 2; rw [div_eq_iff (by simp)]; ring_nf
  · convert hI using 2; rw [div_eq_iff (by simp)]; ring_nf; rw [I_sq]; ring

/-- arg z ∈ (0, π) ならば Im z > 0。 -/
theorem im_pos_of_arg_mem {z : ℂ} (h : arg z ∈ Set.Ioo 0 π) : 0 < z.im := by
  rcases (arg_nonneg_iff.1 h.1.le).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    rcases le_or_gt 0 z.re with hr | hr
    · exact h.1.ne' (arg_eq_zero_iff.2 ⟨hr, h'.symm⟩)
    · exact h.2.ne (arg_eq_pi_iff.2 ⟨hr, h'.symm⟩)

/-- 凸四角形 ABCD の周の向きを τ（反時計回りなら 1，時計回りなら -1）とすると，各頂点 v で
τ Im((前の頂点 - v)/(次の頂点 - v)) > 0。 -/
theorem orientation {α β γ δ : ℂ} (h : IsConvexQuad α β γ δ) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * ((δ - α) / (β - α)).im ∧
      0 < τ * ((α - β) / (γ - β)).im ∧ 0 < τ * ((β - γ) / (δ - γ)).im ∧
      0 < τ * ((γ - δ) / (α - δ)).im := by
  rcases h.2.2.2.2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨1, Or.inl rfl, by simpa using im_pos_of_arg_mem h1, by simpa using im_pos_of_arg_mem h2,
      by simpa using im_pos_of_arg_mem h3, by simpa using im_pos_of_arg_mem h4⟩
  · refine ⟨-1, Or.inr rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [neg_mul, one_mul, neg_pos]
    · exact arg_neg_iff.1 h1.2
    · exact arg_neg_iff.1 h2.2
    · exact arg_neg_iff.1 h3.2
    · exact arg_neg_iff.1 h4.2

/-- b ≠ 0 のとき，Im(a/b) は b.re a.im - b.im a.re と同符号：τ Im(a/b) > 0 と
τ (b.re a.im - b.im a.re) > 0 は同値。 -/
theorem im_div_pos_iff {a b : ℂ} {τ : ℝ} (hb : b ≠ 0) :
    0 < τ * (a / b).im ↔ 0 < τ * (b.re * a.im - b.im * a.re) := by
  have hn := normSq_pos.2 hb
  rw [div_im, show a.im * b.re / normSq b - a.re * b.im / normSq b =
    (b.re * a.im - b.im * a.re) / normSq b by ring, mul_div_assoc']
  exact div_pos_iff_of_pos_right hn

/-- 頂点 Q での内角の条件 τ Im((P - Q)/(W - Q)) > 0 から，W は直線 PQ の τ 側にある：
τ Im((W - P)/(Q - P)) > 0。 -/
theorem side_of_corner {P Q W : ℂ} {τ : ℝ} (hPQ : P ≠ Q) (hQW : Q ≠ W)
    (h : 0 < τ * ((P - Q) / (W - Q)).im) : 0 < τ * ((W - P) / (Q - P)).im := by
  refine (im_div_pos_iff (sub_ne_zero.2 hPQ.symm)).2 ?_
  have := (im_div_pos_iff (sub_ne_zero.2 hQW.symm)).1 h
  simp only [sub_re, sub_im] at this ⊢
  linarith

/-- 半平面 {z | 0 ≤ c Im((z - P)/u)} は凸。 -/
theorem convex_halfPlane (P u : ℂ) (c : ℝ) : Convex ℝ {z : ℂ | 0 ≤ c * ((z - P) / u).im} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e : a • x + b • y - P = (a : ℂ) * (x - P) + (b : ℂ) * (y - P) := by
    simp only [real_smul]; linear_combination P * hab'
  rw [e, add_div, mul_div_assoc, mul_div_assoc, add_im, im_ofReal_mul, im_ofReal_mul]
  nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]

/-- 図形 K が閉半平面 {z | 0 ≤ τ Im((z - P)/u)} に含まれるならば，K の内部は開半平面
{z | 0 < τ Im((z - P)/u)} に含まれる。 -/
theorem interior_subset_halfPlane {K : Set ℂ} {P u : ℂ} {τ : ℝ} (hu : u ≠ 0)
    (hτ : τ = 1 ∨ τ = -1) (hK : K ⊆ {z | 0 ≤ τ * ((z - P) / u).im}) :
    interior K ⊆ {z | 0 < τ * ((z - P) / u).im} := by
  intro z hz
  by_contra hle
  simp only [Set.mem_ofPred_eq, not_lt] at hle
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  set η := ε / (2 * ‖u‖) with hη
  have hη0 : 0 < η := by positivity
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hmem : z - η * τ * I * u ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have : ‖(η : ℂ) * τ * I * u‖ = η * ‖u‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_of_nonneg hη0.le]
      rcases hτ with rfl | rfl <;> simp
    rw [this, hη]
    field_simp
    linarith
  have h := hK (interior_subset (hball hmem))
  simp only [Set.mem_ofPred_eq] at h
  have e : (z - η * τ * I * u - P) / u = (z - P) / u - η * τ * I := by
    field_simp; ring
  rw [e] at h
  simp at h
  nlinarith

/-- K が辺 PQ の τ 側の閉半平面に含まれるとき，正方形 P，Q，Q - τi(Q - P)，
P - τi(Q - P) は K の外側にあり，その中心は p + (1 - τi)(q - p)/2。 -/
theorem isOuterSquareCenter_of {P Q : ℂ} {K : Set ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hPQ : P ≠ Q) (hK : K ⊆ {z | 0 ≤ τ * ((z - P) / (Q - P)).im}) :
    IsOuterSquareCenter P Q K (P + (1 - τ * I) * (Q - P) / 2) := by
  have hu : Q - P ≠ 0 := sub_ne_zero.2 hPQ.symm
  have hσ : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> norm_num
  refine ⟨Q + ((-τ : ℝ) : ℂ) * I * (Q - P), P + ((-τ : ℝ) : ℂ) * I * (Q - P),
    isSquareQuad_of hσ hPQ, ?_, by convert isCenter_of P Q (-τ) using 1; push_cast; ring⟩
  have hsq : convexHull ℝ {P, Q, Q + ((-τ : ℝ) : ℂ) * I * (Q - P), P + ((-τ : ℝ) : ℂ) * I * (Q - P)}
      ⊆ {z | 0 ≤ -τ * ((z - P) / (Q - P)).im} := by
    refine convexHull_min ?_ (convex_halfPlane P (Q - P) (-τ))
    have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    simp only [Set.mem_ofPred_eq]
    rcases hz with h | h | h | h <;> rw [h]
    · simp
    · rw [div_self hu]; simp
    · rw [show Q + ((-τ : ℝ) : ℂ) * I * (Q - P) - P = (1 - τ * I) * (Q - P) by push_cast; ring,
        mul_div_assoc, div_self hu]
      simp; nlinarith
    · rw [show P + ((-τ : ℝ) : ℂ) * I * (Q - P) - P = (-τ * I) * (Q - P) by push_cast; ring,
        mul_div_assoc, div_self hu]
      simp; nlinarith
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 := hsq hz
  have h2 := interior_subset_halfPlane hu hτ hK hz'
  simp only [Set.mem_ofPred_eq] at h1 h2
  linarith

/-- 凸四角形の辺 PQ について，P，Q と，P の前の頂点 V，Q の次の頂点 W は辺 PQ の τ 側の
閉半平面にある。 -/
theorem halfPlane_of_mem {P Q W V z : ℂ} {τ : ℝ} (hPQ : P ≠ Q) (hQW : Q ≠ W)
    (hV : 0 < τ * ((V - P) / (Q - P)).im) (hW : 0 < τ * ((P - Q) / (W - Q)).im)
    (hz : z = P ∨ z = Q ∨ z = W ∨ z = V) : 0 ≤ τ * ((z - P) / (Q - P)).im := by
  rcases hz with rfl | rfl | rfl | rfl
  · simp
  · rw [div_self (sub_ne_zero.2 hPQ.symm)]; simp
  · exact (side_of_corner hPQ hQW hW).le
  · exact hV.le

/-- 凸四角形は各辺の τ 側の閉半平面に含まれる。 -/
theorem quad_subset_halfPlane {α β γ δ P Q W V : ℂ} {τ : ℝ} (hPQ : P ≠ Q) (hQW : Q ≠ W)
    (hV : 0 < τ * ((V - P) / (Q - P)).im) (hW : 0 < τ * ((P - Q) / (W - Q)).im)
    (hs : ∀ z, z = α ∨ z = β ∨ z = γ ∨ z = δ → z = P ∨ z = Q ∨ z = W ∨ z = V) :
    quad α β γ δ ⊆ {z | 0 ≤ τ * ((z - P) / (Q - P)).im} :=
  convexHull_min (fun z hz ↦ halfPlane_of_mem hPQ hQW hV hW (hs z (by simpa using hz)))
    (convex_halfPlane _ _ _)

/-- 任意の凸四角形 ABCD に対し，その外側に各辺を1辺とする正方形を描くことができ，中心 X，Y，Z，W が
とれる。 -/
theorem exists_setting {α β γ δ : ℂ} (h : IsConvexQuad α β γ δ) :
    ∃ x y z w : ℂ, Setting α β γ δ x y z w := by
  obtain ⟨τ, hτ, h1, h2, h3, h4⟩ := orientation h
  obtain ⟨hab, hbc, hcd, hda, -⟩ := id h
  exact ⟨_, _, _, _, h,
    isOuterSquareCenter_of hτ hab (quad_subset_halfPlane hab hbc h1 h2 (by intro z; tauto)),
    isOuterSquareCenter_of hτ hbc (quad_subset_halfPlane hbc hcd h2 h3 (by intro z; tauto)),
    isOuterSquareCenter_of hτ hcd (quad_subset_halfPlane hcd hda h3 h4 (by intro z; tauto)),
    isOuterSquareCenter_of hτ hda (quad_subset_halfPlane hda hab h4 h1 (by intro z; tauto))⟩

/-- P，Q，V が同一直線上にないとき，正の重み a，b，c（a + b + c = 1）での aP + bQ + cV は
三角形 PQV の内部にある。 -/
theorem mem_interior_triangle {P Q V : ℂ} (hPQ : P ≠ Q) (hV : ((V - P) / (Q - P)).im ≠ 0)
    {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1) :
    (a : ℂ) * P + b * Q + c * V ∈ interior (convexHull ℝ {P, Q, V}) := by
  have hind : AffineIndependent ℝ ![P, Q, V] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert P _)).1 hcol
    obtain ⟨r₁, hr₁⟩ := hv Q (by simp)
    obtain ⟨r₂, hr₂⟩ := hv V (by simp)
    rw [vadd_eq_add, real_smul] at hr₁ hr₂
    have hQP : (r₁ : ℂ) * v ≠ 0 := by
      intro h0; apply hPQ; rw [hr₁, h0, zero_add]
    apply hV
    rw [hr₁, hr₂, add_sub_cancel_right, add_sub_cancel_right,
      mul_div_mul_right _ _ (right_ne_zero_of_mul hQP), ← ofReal_div, ofReal_im]
  have htot : affineSpan ℝ (Set.range ![P, Q, V]) = ⊤ := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one, Complex.finrank_real_complex]
    simp
  let B : AffineBasis (Fin 3) ℝ ℂ := ⟨![P, Q, V], hind, htot⟩
  have hB : Set.range B = {P, Q, V} := by
    change Set.range ![P, Q, V] = _
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
  have hw : ∑ i, ![a, b, c] i = 1 := by simp [Fin.sum_univ_three, habc]
  have hm : (a : ℂ) * P + b * Q + c * V = Finset.univ.affineCombination ℝ B ![a, b, c] := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp [Fin.sum_univ_three, real_smul, B]
    rfl
  rw [hm, ← hB, B.interior_convexHull]
  intro i
  rw [B.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
  fin_cases i <;> simp [ha, hb, hc]

/-- 0 ≤ X ≤ 1，0 ≤ Y ≤ 1 のとき，P + X(Q - P) + Yσi(Q - P) は正方形 P，Q，Q + σi(Q - P)，
P + σi(Q - P)（周とその内部）に属する。 -/
theorem mem_square (P Q : ℂ) (σ : ℝ) {X Y : ℝ} (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) (hY₀ : 0 ≤ Y)
    (hY₁ : Y ≤ 1) :
    P + X * (Q - P) + Y * (σ * I * (Q - P)) ∈
      convexHull ℝ {P, Q, Q + σ * I * (Q - P), P + σ * I * (Q - P)} := by
  set H := convexHull ℝ ({P, Q, Q + σ * I * (Q - P), P + σ * I * (Q - P)} : Set ℂ)
  have hc : Convex ℝ H := convex_convexHull ℝ _
  have h1 : P ∈ H := subset_convexHull ℝ _ (by simp)
  have h2 : Q ∈ H := subset_convexHull ℝ _ (by simp)
  have h3 : Q + σ * I * (Q - P) ∈ H := subset_convexHull ℝ _ (by simp)
  have h4 : P + σ * I * (Q - P) ∈ H := subset_convexHull ℝ _ (by simp)
  have hA := hc h1 h2 (by linarith : 0 ≤ 1 - X) hX₀ (by ring)
  have hB := hc h4 h3 (by linarith : 0 ≤ 1 - X) hX₀ (by ring)
  have hm := hc hA hB (by linarith : 0 ≤ 1 - Y) hY₀ (by ring)
  convert hm using 1
  simp only [real_smul]
  push_cast
  ring

/-- 辺 PQ の τ 側（Im((V - P)/(Q - P)) の符号が τ の側）に点 V があり，三角形 PQV が K に
含まれるとき，K の外側に描いた線分 PQ を1辺とする正方形は辺 PQ の -τ 側にあり，その中心は
x = p + (1 - τi)(q - p)/2。 -/
theorem outerCenter_eq {P Q V x : ℂ} {K : Set ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hV : 0 < τ * ((V - P) / (Q - P)).im) (hK : convexHull ℝ {P, Q, V} ⊆ K)
    (h : IsOuterSquareCenter P Q K x) : x = P + (1 - τ * I) * (Q - P) / 2 := by
  obtain ⟨E, F, hsq, hdisj, hc⟩ := h
  have hPQ := hsq.1
  obtain ⟨σ, hσ, rfl, rfl⟩ := square_eq hsq
  rw [center_eq hσ hPQ hc]
  have hu : Q - P ≠ 0 := sub_ne_zero.2 hPQ.symm
  suffices hστ : σ = -τ by rw [hστ]; push_cast; ring
  -- 正方形が K の内側（τ 側）にあるとすると，三角形 PQV の内部の点で正方形に属するものがある
  by_contra hne
  have hστ : σ = τ := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hne)
  subst hστ
  set w := (V - P) / (Q - P)
  set s := w.re
  set t := σ * w.im
  have ht : 0 < t := hV
  have hw0 : w.im ≠ 0 := by
    intro h0
    simp only [t, h0, mul_zero, lt_self_iff_false] at ht
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- 辺 PQ の中点から V の方へ l だけ進んだ点をとる
  set D := 2 * (1 + s ^ 2 + t ^ 2) with hDdef
  have hD : 0 < D := by positivity
  set l := 1 / D
  have hl : 0 < l := by positivity
  have hlD : l * D = 1 := by simp only [l]; field_simp
  have hl2 : l ≤ 1 / 2 := by nlinarith [sq_nonneg s, sq_nonneg t]
  have hint := mem_interior_triangle hPQ hw0 (by linarith : 0 < (1 - l) / 2)
    (by linarith : 0 < (1 - l) / 2) hl (by ring)
  have hX₀ : 0 ≤ (1 - l) / 2 + l * s := by
    have : 1 - 2 * s ≤ D := by nlinarith [sq_nonneg (s + 1 / 2), sq_nonneg t]
    nlinarith [mul_le_mul_of_nonneg_left this hl.le]
  have hX₁ : (1 - l) / 2 + l * s ≤ 1 := by
    have : 2 * s - 1 ≤ D := by nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg t]
    nlinarith [mul_le_mul_of_nonneg_left this hl.le]
  have hY₁ : l * t ≤ 1 := by
    have : t ≤ D := by nlinarith [sq_nonneg s, sq_nonneg (t - 1 / 4)]
    nlinarith [mul_le_mul_of_nonneg_left this hl.le]
  have hsq' := mem_square P Q σ hX₀ hX₁ (by positivity) hY₁
  have heq : P + ((((1 - l) / 2 + l * s : ℝ)) : ℂ) * (Q - P) +
      ((l * t : ℝ) : ℂ) * (σ * I * (Q - P)) =
      (((1 - l) / 2 : ℝ) : ℂ) * P + (((1 - l) / 2 : ℝ) : ℂ) * Q + (l : ℂ) * V := by
    have hV' : V = P + w * (Q - P) := by simp only [w]; field_simp; ring
    have hw : w = s + (σ * t : ℝ) * I := by
      rw [show σ * t = w.im by simp only [t]; rw [← mul_assoc, hσ2, one_mul]]
      exact (re_add_im w).symm
    rw [hV', hw]
    push_cast
    ring
  rw [heq] at hsq'
  exact Set.disjoint_left.1 hdisj hsq' (interior_mono hK hint)

/-- (2) の設定で，ABCD の周の向きを τ とすると x = α + (1 - τi)(β - α)/2 で，y，z，w も同様
（各辺の正方形は (1) と同様に中心のまわりの 90° 回転で定まり，四角形の外側にあることから
回転の向きが決まる）。 -/
theorem center_formulas {α β γ δ x y z w : ℂ} (h : Setting α β γ δ x y z w) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < τ * ((δ - α) / (β - α)).im ∧
      0 < τ * ((β - γ) / (δ - γ)).im ∧
      x = α + (1 - τ * I) * (β - α) / 2 ∧ y = β + (1 - τ * I) * (γ - β) / 2 ∧
      z = γ + (1 - τ * I) * (δ - γ) / 2 ∧ w = δ + (1 - τ * I) * (α - δ) / 2 := by
  obtain ⟨hc, hx, hy, hz, hw⟩ := h
  obtain ⟨τ, hτ, h1, h2, h3, h4⟩ := orientation hc
  have hsub {a b c : ℂ} (ha : a = α ∨ a = β ∨ a = γ ∨ a = δ) (hb : b = α ∨ b = β ∨ b = γ ∨ b = δ)
      (hc : c = α ∨ c = β ∨ c = γ ∨ c = δ) : convexHull ℝ {a, b, c} ⊆ quad α β γ δ := by
    refine convexHull_mono ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> assumption
  refine ⟨τ, hτ, h1, h3, outerCenter_eq hτ h1 (hsub (by simp) (by simp) (by simp)) hx,
    outerCenter_eq hτ h2 (hsub (by simp) (by simp) (by simp)) hy,
    outerCenter_eq hτ h3 (hsub (by simp) (by simp) (by simp)) hz,
    outerCenter_eq hτ h4 (hsub (by simp) (by simp) (by simp)) hw⟩

/-- y - w = τi(x - z)：ベクトル ZX→ を τ·90° 回転したものがベクトル WY→ に一致する。 -/
theorem sub_eq_I_mul_sub {α β γ δ x y z w : ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hx : x = α + (1 - τ * I) * (β - α) / 2) (hy : y = β + (1 - τ * I) * (γ - β) / 2)
    (hz : z = γ + (1 - τ * I) * (δ - γ) / 2) (hw : w = δ + (1 - τ * I) * (α - δ) / 2) :
    y - w = τ * I * (x - z) := by
  subst hx hy hz hw
  rcases hτ with rfl | rfl <;> apply Complex.ext <;> simp <;> ring

/-- X ≠ Z：X = Z ならば α - γ = τi(β - δ) となるが，凸四角形では AC→ と BD→ の外積
Im(conj(γ - α)(δ - β))（三角形 ABD と CDB の符号付き面積の2倍の和）が τ と同符号なので矛盾する。 -/
theorem ne_of_formulas {α β γ δ x z : ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hab : α ≠ β)
    (hcd : γ ≠ δ) (h1 : 0 < τ * ((δ - α) / (β - α)).im) (h3 : 0 < τ * ((β - γ) / (δ - γ)).im)
    (hx : x = α + (1 - τ * I) * (β - α) / 2) (hz : z = γ + (1 - τ * I) * (δ - γ) / 2) :
    x ≠ z := by
  intro hxz
  have c1 := (im_div_pos_iff (sub_ne_zero.2 hab.symm)).1 h1
  have c3 := (im_div_pos_iff (sub_ne_zero.2 hcd.symm)).1 h3
  rw [hx, hz] at hxz
  have hre := congrArg Complex.re hxz
  have him := congrArg Complex.im hxz
  rcases hτ with rfl | rfl <;>
    simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, sub_neg_eq_add, add_re, div_ofNat_re,
      mul_re, sub_re, one_re, I_re, add_zero, sub_zero, sub_im, one_im, I_im, zero_add, zero_sub,
      neg_sub, add_im, div_ofNat_im, mul_im, sub_pos] at hre him c1 c3
  · have ea : α.re = γ.re - (β.im - δ.im) := by linarith
    have eb : α.im = γ.im + (β.re - δ.re) := by linarith
    rw [ea, eb] at c1
    nlinarith [sq_nonneg (β.re - δ.re), sq_nonneg (β.im - δ.im)]
  · have ea : α.re = γ.re + (β.im - δ.im) := by linarith
    have eb : α.im = γ.im - (β.re - δ.re) := by linarith
    rw [ea, eb] at c1
    nlinarith [sq_nonneg (β.re - δ.re), sq_nonneg (β.im - δ.im)]

/-- y - w = τi(x - z)（τ = ±1）かつ X ≠ Z ならば，XZ = YW，Y ≠ W で，直線 XZ と直線 YW は
直交する。 -/
theorem conclusion_of_sub_eq {x y z w : ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (hxz : x ≠ z)
    (hyw : y - w = τ * I * (x - z)) :
    dist x z = dist y w ∧ x ≠ z ∧ y ≠ w ∧
      line[ℝ, x, z].direction ⟂ line[ℝ, y, w].direction := by
  have hnorm : ‖(τ : ℂ) * I‖ = 1 := by rcases hτ with rfl | rfl <;> simp
  refine ⟨?_, hxz, ?_, ?_⟩
  · rw [Complex.dist_eq, Complex.dist_eq, hyw, norm_mul, hnorm, one_mul]
  · intro h
    rw [← sub_eq_zero, hyw] at h
    exact hxz (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by
      rcases hτ with rfl | rfl <;> simp)))
  · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      Submodule.isOrtho_span]
    intro u hu v hv
    simp only [Set.mem_singleton_iff] at hu hv
    rw [hu, hv, vsub_eq_sub, vsub_eq_sub, Complex.inner, hyw]
    simp
    ring

/-- (2) XZ = YW であり，直線 XZ と直線 YW は（X ≠ Z，Y ≠ W で直線が定まり）直交する。 -/
theorem part2 {α β γ δ x y z w : ℂ} (h : Setting α β γ δ x y z w) :
    dist x z = dist y w ∧ x ≠ z ∧ y ≠ w ∧
      line[ℝ, x, z].direction ⟂ line[ℝ, y, w].direction := by
  obtain ⟨τ, hτ, h1, h3, hx, hy, hz, hw⟩ := center_formulas h
  exact conclusion_of_sub_eq hτ (ne_of_formulas hτ h.1.1 h.1.2.2.1 h1 h3 hx hz)
    (sub_eq_I_mul_sub hτ hx hy hz hw)

/-- x + z - (y + w) = τi(α + γ - β - δ)。 -/
theorem add_sub_add_eq {α β γ δ x y z w : ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hx : x = α + (1 - τ * I) * (β - α) / 2) (hy : y = β + (1 - τ * I) * (γ - β) / 2)
    (hz : z = γ + (1 - τ * I) * (δ - γ) / 2) (hw : w = δ + (1 - τ * I) * (α - δ) / 2) :
    x + z - (y + w) = τ * I * (α + γ - β - δ) := by
  subst hx hy hz hw
  rcases hτ with rfl | rfl <;> apply Complex.ext <;> simp <;> ring

/-- (3) 線分 XZ と線分 YW がそれらの中点で交わる（XZ の中点と YW の中点が一致する）のは，
ABCD が平行四辺形（AB→ = DC→）のときであり，そのときに限る。 -/
theorem part3 {α β γ δ x y z w : ℂ} (h : Setting α β γ δ x y z w) :
    midpoint ℝ x z = midpoint ℝ y w ↔ β - α = γ - δ := by
  obtain ⟨τ, hτ, -, -, hx, hy, hz, hw⟩ := center_formulas h
  have e := add_sub_add_eq hτ hx hy hz hw
  have hτI : (τ : ℂ) * I ≠ 0 := by rcases hτ with rfl | rfl <;> simp
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add]
  constructor
  · intro hm
    have hm' : x + z = y + w := by
      have := congrArg (fun v ↦ (2 : ℝ) • v) hm
      simpa [smul_smul] using this
    rw [hm', sub_self] at e
    have := (mul_eq_zero.1 e.symm).resolve_left hτI
    linear_combination -this
  · intro hb
    have : x + z = y + w := by
      rw [← sub_eq_zero, e]
      rw [show α + γ - β - δ = 0 by linear_combination -hb]
      simp
    rw [this]

namespace Alt.Midpoint

/-- 対角線 BD の中点 M を中心に X を -τ·90° 回転すると W に一致する：
w - m = -τi(x - m)（m = (β + δ)/2）。 -/
theorem sub_mid_eq_of_x_w {α β δ x w : ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hx : x = α + (1 - τ * I) * (β - α) / 2) (hw : w = δ + (1 - τ * I) * (α - δ) / 2) :
    w - (β + δ) / 2 = -(τ * I) * (x - (β + δ) / 2) := by
  subst hx hw
  rcases hτ with rfl | rfl <;> apply Complex.ext <;> simp <;> ring

/-- 同様に，M を中心に Z を -τ·90° 回転すると Y に一致する：y - m = -τi(z - m)。 -/
theorem sub_mid_eq_of_z_y {β γ δ y z : ℂ} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hy : y = β + (1 - τ * I) * (γ - β) / 2) (hz : z = γ + (1 - τ * I) * (δ - γ) / 2) :
    y - (β + δ) / 2 = -(τ * I) * (z - (β + δ) / 2) := by
  subst hy hz
  rcases hτ with rfl | rfl <;> apply Complex.ext <;> simp <;> ring

/-- (2) 別解（対角線の中点のまわりの回転）：対角線 BD の中点 M を中心とする 90° 回転（向きは周の
向きによる）で X は W に，Z は Y に移るので，線分 XZ は線分 WY に移る。よって XZ = YW で，直線 XZ と直線 YW は直交する。 -/
theorem part2 {α β γ δ x y z w : ℂ} (h : Setting α β γ δ x y z w) :
    dist x z = dist y w ∧ x ≠ z ∧ y ≠ w ∧
      line[ℝ, x, z].direction ⟂ line[ℝ, y, w].direction := by
  obtain ⟨τ, hτ, h1, h3, hx, hy, hz, hw⟩ := center_formulas h
  have e₁ := sub_mid_eq_of_x_w hτ hx hw
  have e₂ := sub_mid_eq_of_z_y hτ hy hz
  exact conclusion_of_sub_eq hτ (ne_of_formulas hτ h.1.1 h.1.2.2.1 h1 h3 hx hz)
    (by linear_combination e₂ - e₁)

end Alt.Midpoint

end NyushiMath.Chiba.Y2025.General.Problem08
