module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem03

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- C の式：y = x²/2。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ 2 / 2

/-- グラフ C: y = x²/2。 -/
def C : Set Plane := {X | X 1 = f (X 0)}

/-- 点 B における C の接線：B を通り，方向ベクトルが (1, f'(B の x 座標)) の直線。 -/
noncomputable def tangent (B : Plane) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' B (ℝ ∙ !₂[1, deriv f (B 0)])

/-- 直線 ℓ が点 B で C と垂直に交わる（問題文の定義）：B は C 上の点で，ℓ は B を通り，
B における C の接線と ℓ が垂直。 -/
def MeetsPerpAt (ℓ : AffineSubspace ℝ Plane) (B : Plane) : Prop :=
  B ∈ C ∧ B ∈ ℓ ∧ ℓ.direction ⟂ (tangent B).direction

/-- 方向ベクトルが u, v の2直線のなす角（0 以上 π/2 以下）：u, v のなす角 θ（0 ≤ θ ≤ π）を，
π/2 を超えるときは π - θ に折り返したもの。 -/
noncomputable def lineAngle (u v : Plane) : ℝ :=
  min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)

/-- f'(x) = x。 -/
theorem deriv_f (x : ℝ) : deriv f x = x := by
  have h := (hasDerivAt_pow 2 x).div_const 2
  rw [show f = fun x ↦ x ^ 2 / 2 from rfl, h.deriv]
  ring

/-- 平面ベクトルの内積を成分で表すと u₀v₀ + u₁v₁。 -/
theorem inner_eq (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- 平面ベクトルの大きさの2乗を成分で表すと u₀² + u₁²。 -/
theorem norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- 点 B における C の接線の方向は (1, t)（t は B の x 座標）。 -/
theorem tangent_direction (B : Plane) : (tangent B).direction = ℝ ∙ !₂[1, B 0] := by
  rw [tangent, AffineSubspace.direction_mk', deriv_f]

/-- A(a, b) と C 上の点 B(t, t²/2) を結ぶベクトル BA が B における接線の方向 (1, t) に垂直なのは，
t³/2 + (1 - b)t - a = 0 のとき。 -/
theorem inner_tangent_eq_zero_iff {A B : Plane} (hB : B ∈ C) :
    inner ℝ (A -ᵥ B) !₂[1, B 0] = 0 ↔ B 0 ^ 3 / 2 + (1 - A 1) * B 0 - A 0 = 0 := by
  change B 1 = B 0 ^ 2 / 2 at hB
  rw [inner_eq]
  simp only [vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hB]
  constructor <;> intro h <;> linear_combination -h

/-- 直線 ℓ が点 B で C と垂直に交わり，A(a, b) を通るならば，B の x 座標 t は
t³/2 + (1 - b)t - a = 0 を満たす（ベクトル BA は ℓ の方向で，接線に垂直）。 -/
theorem cubic_of_meetsPerpAt {ℓ : AffineSubspace ℝ Plane} {A B : Plane} (hA : A ∈ ℓ)
    (h : MeetsPerpAt ℓ B) : B 0 ^ 3 / 2 + (1 - A 1) * B 0 - A 0 = 0 := by
  obtain ⟨hB, hBℓ, hperp⟩ := h
  rw [tangent_direction, Submodule.isOrtho_iff_le] at hperp
  have hmem := hperp (AffineSubspace.vsub_mem_direction hA hBℓ)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hmem
  exact (inner_tangent_eq_zero_iff hB).1 hmem

/-- 法線の方向ベクトル (-t, 1) は 0 でない。 -/
theorem normalDir_ne_zero (t : ℝ) : (!₂[-t, 1] : Plane) ≠ 0 := by
  intro h
  have := congrArg (· 1) h
  simp at this

/-- 直線 ℓ が点 B で C と垂直に交わるならば，ℓ は B を通り方向ベクトルが (-t, 1) の直線
（B における C の法線。t は B の x 座標）。 -/
theorem eq_normal {ℓ : AffineSubspace ℝ Plane} {B : Plane}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) (h : MeetsPerpAt ℓ B) :
    ℓ = AffineSubspace.mk' B (ℝ ∙ !₂[-B 0, 1]) := by
  obtain ⟨_, hBℓ, hperp⟩ := h
  have : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp⟩
  have hne : (!₂[1, B 0] : Plane) ≠ 0 := by
    intro h
    have := congrArg (· 0) h
    simp at this
  have hf : Module.finrank ℝ (ℝ ∙ (!₂[1, B 0] : Plane))ᗮ = 1 :=
    Submodule.finrank_orthogonal_span_singleton hne
  have h₁ : ℓ.direction ≤ (ℝ ∙ (!₂[1, B 0] : Plane))ᗮ := by
    rw [← Submodule.isOrtho_iff_le, ← tangent_direction]
    exact hperp
  have h₂ : ℝ ∙ (!₂[-B 0, 1] : Plane) ≤ (ℝ ∙ (!₂[1, B 0] : Plane))ᗮ := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_eq]
    simp
  rw [← AffineSubspace.mk'_eq hBℓ, Submodule.eq_of_le_of_finrank_eq h₁ (hℓ.trans hf.symm),
    Submodule.eq_of_le_of_finrank_eq h₂ (by rw [finrank_span_singleton (normalDir_ne_zero _), hf])]

/-- C 上の点 B(t, t²/2) が t³/2 + (1 - b)t - a = 0 を満たせば，B における法線（B を通り
方向ベクトルが (-t, 1) の直線）は A(a, b) を通り，B で C と垂直に交わる。 -/
theorem normal_spec {A : Plane} {t : ℝ} (ht : t ^ 3 / 2 + (1 - A 1) * t - A 0 = 0) :
    Module.finrank ℝ (AffineSubspace.mk' !₂[t, t ^ 2 / 2] (ℝ ∙ (!₂[-t, 1] : Plane))).direction = 1 ∧
      A ∈ AffineSubspace.mk' !₂[t, t ^ 2 / 2] (ℝ ∙ (!₂[-t, 1] : Plane)) ∧
      MeetsPerpAt (AffineSubspace.mk' !₂[t, t ^ 2 / 2] (ℝ ∙ (!₂[-t, 1] : Plane)))
        !₂[t, t ^ 2 / 2] := by
  rw [AffineSubspace.direction_mk']
  refine ⟨finrank_span_singleton (normalDir_ne_zero t), ?_, ?_, AffineSubspace.self_mem_mk' _ _, ?_⟩
  · rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    refine ⟨A 1 - t ^ 2 / 2, ?_⟩
    ext i
    fin_cases i
    · simp
      linear_combination ht
    · simp
  · simp [C, f]
  · rw [AffineSubspace.direction_mk', tangent_direction, Submodule.isOrtho_span]
    simp only [Set.mem_singleton_iff, forall_eq]
    rw [inner_eq]
    simp

/-- b ≤ 1 のとき，t の3次方程式 t³/2 + (1 - b)t - a = 0 の実数解はただ1つ
（左辺は連続で単調増加，t → ±∞ のとき ±∞）。 -/
theorem existsUnique_cubic (a b : ℝ) (hb : b ≤ 1) :
    ∃! t : ℝ, t ^ 3 / 2 + (1 - b) * t - a = 0 := by
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Set.Icc (-(2 * |a| + 2)) (2 * |a| + 2),
      t ^ 3 / 2 + (1 - b) * t - a = 0 := by
    have hT : 1 ≤ 2 * |a| + 2 := by linarith [abs_nonneg a]
    have hT3 : 2 * |a| + 2 ≤ (2 * |a| + 2) ^ 3 := by
      nlinarith [one_le_pow₀ (n := 2) hT]
    refine intermediate_value_Icc (by linarith) (by fun_prop) ⟨?_, ?_⟩
    · nlinarith [neg_abs_le a, le_abs_self a]
    · nlinarith [neg_abs_le a, le_abs_self a]
  refine ⟨t, ht', fun s hs ↦ ?_⟩
  have h : (s - t) * ((s ^ 2 + s * t + t ^ 2) / 2 + (1 - b)) = 0 := by
    linear_combination hs - ht'
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · have h₀ : s ^ 2 + s * t + t ^ 2 = 0 := by
      nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t]
    have ht0 : t = 0 := by nlinarith [sq_nonneg (2 * s + t), sq_nonneg t]
    subst ht0
    nlinarith

/-- (1) b ≤ 1 ならば，A(a, b) を通りある点で C と垂直に交わる直線は，ただ1本である。 -/
theorem part1 (a b : ℝ) (hb : b ≤ 1) :
    ∃! ℓ : AffineSubspace ℝ Plane,
      Module.finrank ℝ ℓ.direction = 1 ∧ !₂[a, b] ∈ ℓ ∧ ∃ B, MeetsPerpAt ℓ B := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_cubic a b hb
  have ht' : t ^ 3 / 2 + (1 - (!₂[a, b] : Plane) 1) * t - (!₂[a, b] : Plane) 0 = 0 := by simpa
  obtain ⟨h₁, h₂, h₃⟩ := normal_spec ht'
  refine ⟨_, ⟨h₁, h₂, _, h₃⟩, ?_⟩
  rintro ℓ ⟨hℓ, hA, B, hB⟩
  have hc := cubic_of_meetsPerpAt hA hB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hB0 : B 0 = t := huniq _ hc
  have hBt : B = !₂[t, t ^ 2 / 2] := by
    have hB1 : B 1 = f (B 0) := hB.1
    ext i
    fin_cases i
    · simpa using hB0
    · simp [hB1, hB0, f]
  rw [eq_normal hℓ hB, hBt]
  simp

/-- (2) の対象：次の3条件を満たす点 P(p, p²/2)，Q(q, q²/2) が存在するような点 A 全体
（直線 AP，AQ が定まるよう A ≠ P，A ≠ Q とする）。
直線 AP，AQ はそれぞれ P，Q で C と垂直に交わる；直線 AP，AQ のなす角は 45°；p + q = 1。 -/
def points : Set Plane :=
  {A | ∃ p q : ℝ, ∃ P Q : Plane, P = !₂[p, p ^ 2 / 2] ∧ Q = !₂[q, q ^ 2 / 2] ∧
    A ≠ P ∧ A ≠ Q ∧
    MeetsPerpAt line[ℝ, A, P] P ∧ MeetsPerpAt line[ℝ, A, Q] Q ∧
    lineAngle (P -ᵥ A) (Q -ᵥ A) = π / 4 ∧ p + q = 1}

/-- 直線 AP が点 P(p, p²/2) で C と垂直に交わるのは，A(a, b) について p³/2 + (1 - b)p - a = 0
のとき（ベクトル PA が P における接線の方向 (1, p) に垂直）。 -/
theorem meetsPerpAt_line_iff (A : Plane) (p : ℝ) :
    MeetsPerpAt line[ℝ, A, !₂[p, p ^ 2 / 2]] !₂[p, p ^ 2 / 2] ↔
      p ^ 3 / 2 + (1 - A 1) * p - A 0 = 0 := by
  have hP : (!₂[p, p ^ 2 / 2] : Plane) ∈ C := by simp [C, f]
  have h := inner_tangent_eq_zero_iff (A := A) hP
  simp only [Matrix.cons_val_zero] at h
  rw [MeetsPerpAt, direction_affineSpan, vectorSpan_pair, tangent_direction,
    Submodule.isOrtho_span]
  simp only [Set.mem_singleton_iff, forall_eq, Matrix.cons_val_zero]
  rw [h]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hP, right_mem_affineSpan_pair ℝ _ _, h⟩⟩

/-- 直線 AP が P(p, p²/2) で C と垂直に交わるとき，ベクトル AP は (p²/2 - b)(-p, 1)
（AP は法線の方向ベクトル (-p, 1) に平行）。 -/
theorem vsub_eq_smul {A : Plane} {p : ℝ} (h : p ^ 3 / 2 + (1 - A 1) * p - A 0 = 0) :
    (!₂[p, p ^ 2 / 2] : Plane) -ᵥ A = (p ^ 2 / 2 - A 1) • !₂[-p, 1] := by
  ext i
  fin_cases i
  · simp
    linear_combination h
  · simp

/-- 0 でないベクトル u, v を方向ベクトルとする2直線のなす角が 45° であるのは，
2⟪u, v⟫² = ‖u‖²‖v‖² のとき（u, v のなす角を θ として cos²θ = 1/2，すなわち θ = 45°, 135°）。 -/
theorem lineAngle_eq_pi_div_four_iff {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) :
    lineAngle u v = π / 4 ↔ 2 * inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  set θ := InnerProductGeometry.angle u v
  have hθ : θ ∈ Set.Icc 0 π :=
    ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩
  have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have := norm_pos_iff.2 hu
    have := norm_pos_iff.2 hv
    positivity
  have hcos : 2 * inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 ↔ cos θ ^ 2 = 1 / 2 := by
    rw [InnerProductGeometry.cos_angle, div_pow, mul_pow, div_eq_iff hpos.ne']
    constructor <;> intro h <;> linarith
  have hs : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h34 : cos (π - π / 4) = -(√2 / 2) := by rw [cos_pi_sub, cos_pi_div_four]
  have hπ := pi_pos
  rw [hcos]
  change min θ (π - θ) = π / 4 ↔ cos θ ^ 2 = 1 / 2
  constructor
  · intro h
    rcases min_choice θ (π - θ) with h' | h' <;> rw [h'] at h
    · rw [h, cos_pi_div_four, hs]
    · rw [show θ = π - π / 4 by linarith, h34, neg_sq, hs]
  · intro h
    rw [← hs] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · have : θ = π / 4 :=
        injOn_cos hθ ⟨by positivity, by linarith⟩ (h.trans cos_pi_div_four.symm)
      rw [this, min_eq_left (by linarith)]
    · have : θ = π - π / 4 := injOn_cos hθ ⟨by linarith, by linarith⟩ (h.trans h34.symm)
      rw [this, min_eq_right (by linarith)]
      ring

/-- 法線の方向ベクトル (-p, 1)，(-q, 1)（の 0 でない定数倍）を方向ベクトルとする2直線の
なす角が 45° となるのは，2(pq + 1)² = (p² + 1)(q² + 1) のとき。 -/
theorem lineAngle_normal_iff {p q k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) :
    lineAngle (k • !₂[-p, 1]) (l • !₂[-q, 1]) = π / 4 ↔
      2 * (p * q + 1) ^ 2 = (p ^ 2 + 1) * (q ^ 2 + 1) := by
  rw [lineAngle_eq_pi_div_four_iff (smul_ne_zero hk (normalDir_ne_zero p))
    (smul_ne_zero hl (normalDir_ne_zero q)), inner_eq, norm_sq_eq, norm_sq_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hkl : k ^ 2 * l ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have : k ^ 2 * l ^ 2 * (2 * (p * q + 1) ^ 2 - (p ^ 2 + 1) * (q ^ 2 + 1)) = 0 := by
      linear_combination h
    linarith [(mul_eq_zero.1 this).resolve_left hkl]
  · intro h
    linear_combination k ^ 2 * l ^ 2 * h

/-- p + q = 1 のとき，2(pq + 1)² = (p² + 1)(q² + 1) ならば pq = 0 または pq = -6
（p² + q² = 1 - 2pq を代入すると (pq)² + 6pq = 0）。 -/
theorem pq_eq {p q : ℝ} (hpq : p + q = 1) (h : 2 * (p * q + 1) ^ 2 = (p ^ 2 + 1) * (q ^ 2 + 1)) :
    p * q = 0 ∨ p * q = -6 := by
  have hq : q = 1 - p := by linarith
  subst hq
  have : p * (1 - p) * (p * (1 - p) + 6) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- p ≠ q のとき，P(p, p²/2)，Q(q, q²/2) における法線がともに A(a, b) を通るならば，
b = 1 + (p² + pq + q²)/2，a = -pq(p + q)/2（2つの3次方程式の差を p - q で割る）。 -/
theorem intersection {A : Plane} {p q : ℝ} (hne : p ≠ q)
    (hp : p ^ 3 / 2 + (1 - A 1) * p - A 0 = 0) (hq : q ^ 3 / 2 + (1 - A 1) * q - A 0 = 0) :
    A 1 = 1 + (p ^ 2 + p * q + q ^ 2) / 2 ∧ A 0 = -(p * q * (p + q)) / 2 := by
  have h : (p - q) * ((p ^ 2 + p * q + q ^ 2) / 2 + 1 - A 1) = 0 := by
    linear_combination hp - hq
  have hb := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  refine ⟨by linarith, ?_⟩
  have hb' : A 1 = 1 + (p ^ 2 + p * q + q ^ 2) / 2 := by linarith
  rw [hb'] at hp
  linear_combination -hp

/-- (2) 条件を満たす点 A は (0, 3/2) だけ。 -/
theorem part2 : points = {!₂[0, 3 / 2]} := by
  ext A
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, q, P, Q, rfl, rfl, hAP, hAQ, hmP, hmQ, hang, hpq⟩
    rw [meetsPerpAt_line_iff] at hmP hmQ
    -- A ≠ P，A ≠ Q より，ベクトル AP，AQ の係数は 0 でない
    have hkP : p ^ 2 / 2 - A 1 ≠ 0 := by
      intro h
      apply hAP
      rw [eq_comm, ← vsub_eq_zero_iff_eq, vsub_eq_smul hmP, h, zero_smul]
    have hkQ : q ^ 2 / 2 - A 1 ≠ 0 := by
      intro h
      apply hAQ
      rw [eq_comm, ← vsub_eq_zero_iff_eq, vsub_eq_smul hmQ, h, zero_smul]
    rw [vsub_eq_smul hmP, vsub_eq_smul hmQ, lineAngle_normal_iff hkP hkQ] at hang
    have hne : p ≠ q := by
      rintro rfl
      rcases pq_eq hpq hang with h | h <;> nlinarith
    obtain ⟨hb, ha⟩ := intersection hne hmP hmQ
    rcases pq_eq hpq hang with h | h
    · -- pq = 0 のとき A = (0, 3/2)
      have hsq : p ^ 2 + p * q + q ^ 2 = 1 := by nlinarith
      ext i
      fin_cases i
      · simp [ha, h]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb,
          hsq]
        norm_num
    · -- pq = -6 のとき {p, q} = {3, -2} で，A = (3, 9/2) は P または Q に一致してしまう
      exfalso
      have hq : q = 1 - p := by linarith
      subst hq
      have hb' : A 1 = 9 / 2 := by rw [hb]; nlinarith
      have : (p - 3) * (p + 2) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h' | h'
      · have hp : p = 3 := by linarith
        subst hp
        exact hkP (by rw [hb']; norm_num)
      · have hp : p = -2 := by linarith
        subst hp
        exact hkQ (by rw [hb']; norm_num)
  · rintro rfl
    have hmP :
        (0 : ℝ) ^ 3 / 2 + (1 - (!₂[0, 3 / 2] : Plane) 1) * 0 - (!₂[0, 3 / 2] : Plane) 0 = 0 := by
      simp
    have hmQ :
        (1 : ℝ) ^ 3 / 2 + (1 - (!₂[0, 3 / 2] : Plane) 1) * 1 - (!₂[0, 3 / 2] : Plane) 0 = 0 := by
      simp
      norm_num
    refine ⟨0, 1, _, _, rfl, rfl, ?_, ?_, (meetsPerpAt_line_iff _ _).2 hmP,
      (meetsPerpAt_line_iff _ _).2 hmQ, ?_, by norm_num⟩
    · intro h
      have := congrArg (· 1) h
      norm_num at this
    · intro h
      have := congrArg (· 1) h
      norm_num at this
    · rw [vsub_eq_smul hmP, vsub_eq_smul hmQ, lineAngle_normal_iff (by simp) (by norm_num)]
      norm_num

end NyushiMath.Chiba.Y2025.LateScience.Problem03
