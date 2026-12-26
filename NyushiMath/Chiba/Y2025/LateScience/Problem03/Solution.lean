module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Cubic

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

/-- 点 B における C の接線の方向は (1, t)（t は B の x 座標）。 -/
theorem tangent_direction (B : Plane) : (tangent B).direction = ℝ ∙ !₂[1, B 0] := by
  rw [tangent, AffineSubspace.direction_mk', deriv_f]

/-- A(a, b) と C 上の点 B(t, t²/2) を結ぶベクトル BA が B における接線の方向 (1, t) に垂直なのは，
t³/2 + (1 - b)t - a = 0 のとき。 -/
theorem inner_tangent_eq_zero_iff {A B : Plane} (hB : B ∈ C) :
    inner ℝ (A -ᵥ B) !₂[1, B 0] = 0 ↔ B 0 ^ 3 / 2 + (1 - A 1) * B 0 - A 0 = 0 := by
  change B 1 = B 0 ^ 2 / 2 at hB
  rw [NyushiMath.inner_eq_fin_two]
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
      NyushiMath.inner_eq_fin_two]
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
    rw [NyushiMath.inner_eq_fin_two]
    simp

/-- b ≤ 1 のとき，t の3次方程式 t³/2 + (1 - b)t - a = 0 の実数解はただ1つ
（左辺は連続で単調増加，t → ±∞ のとき ±∞）。 -/
theorem existsUnique_cubic (a b : ℝ) (hb : b ≤ 1) :
    ∃! t : ℝ, t ^ 3 / 2 + (1 - b) * t - a = 0 := by
  obtain ⟨t, ht'⟩ : ∃ t : ℝ, t ^ 3 / 2 + (1 - b) * t - a = 0 := by
    obtain ⟨t, ht⟩ := NyushiMath.exists_cubic_eq_zero (a := 1 / 2) (b := 0) (c := 1 - b) (d := -a)
      (by norm_num)
    exact ⟨t, by linear_combination ht⟩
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

/-- 法線の方向ベクトル (-p, 1)，(-q, 1)（の 0 でない定数倍）を方向ベクトルとする2直線の
なす角が 45° となるのは，2(pq + 1)² = (p² + 1)(q² + 1) のとき。 -/
theorem lineAngle_normal_iff {p q k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) :
    lineAngle (k • !₂[-p, 1]) (l • !₂[-q, 1]) = π / 4 ↔
      2 * (p * q + 1) ^ 2 = (p ^ 2 + 1) * (q ^ 2 + 1) := by
  rw [lineAngle, NyushiMath.lineAngle_smul_smul hk hl,
    NyushiMath.lineAngle_eq_pi_div_four_iff (normalDir_ne_zero p) (normalDir_ne_zero q),
    NyushiMath.inner_eq_fin_two,
    NyushiMath.norm_sq_eq_fin_two, NyushiMath.norm_sq_eq_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linear_combination h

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

namespace Alt.TanAddition

/-- 2法線のなす角は2接線のなす角に等しい：(-p, 1)，(-q, 1) は (1, p)，(1, q) を 90° 回転した
ベクトルなので，(-p, 1)，(-q, 1) のなす角は (1, p)，(1, q) のなす角に等しい。 -/
theorem angle_normal_eq (p q : ℝ) :
    InnerProductGeometry.angle (!₂[-p, 1] : Plane) !₂[-q, 1] =
      InnerProductGeometry.angle (!₂[1, p] : Plane) !₂[1, q] := by
  have hn (t : ℝ) : ‖(!₂[-t, 1] : Plane)‖ = ‖(!₂[1, t] : Plane)‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      NyushiMath.norm_sq_eq_fin_two, NyushiMath.norm_sq_eq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hn, hn,
    NyushiMath.inner_eq_fin_two, NyushiMath.inner_eq_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf

/-- 傾き p，q の2接線の x 軸とのなす角を α，β（tan α = p，tan β = q，-π/2 < α，β < π/2）とすると，
法線の方向ベクトル (-p, 1)，(-q, 1)（の 0 でない定数倍）を方向ベクトルとする2直線のなす角は，
|α - β| と π - |α - β| の小さい方。 -/
theorem lineAngle_normal_eq {p q k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0) :
    lineAngle (k • !₂[-p, 1]) (l • !₂[-q, 1]) =
      min |arctan p - arctan q| (π - |arctan p - arctan q|) := by
  rw [lineAngle, NyushiMath.lineAngle_smul_smul hk hl, angle_normal_eq,
    NyushiMath.angle_slope_fin_two]

/-- |δ| と π - |δ| の小さい方が 45°，すなわち δ が ±45° か ±135° のとき，|tan δ| = 1，cos δ ≠ 0。 -/
theorem abs_tan_eq_one {δ : ℝ} (h : min |δ| (π - |δ|) = π / 4) : |tan δ| = 1 ∧ cos δ ≠ 0 := by
  have hc : cos (π / 4) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
  have h' : |δ| = π / 4 ∨ |δ| = π - π / 4 := by
    rcases min_choice |δ| (π - |δ|) with e | e
    · exact Or.inl (e ▸ h)
    · exact Or.inr (by linarith)
  have ht : tan |δ| = 1 ∨ tan |δ| = -1 :=
    h'.imp (fun e ↦ by rw [e, tan_pi_div_four]) fun e ↦ by rw [e, tan_pi_sub, tan_pi_div_four]
  have hc' : cos |δ| ≠ 0 := by
    rcases h' with e | e
    · rwa [e]
    · rwa [e, cos_pi_sub, neg_ne_zero]
  rw [cos_abs] at hc'
  refine ⟨?_, hc'⟩
  rcases abs_choice δ with e | e <;> rw [e] at ht
  · rcases ht with ht | ht <;> simp [ht]
  · rw [tan_neg] at ht
    rcases ht with ht | ht
    · rw [← abs_neg, ht, abs_one]
    · rw [← abs_neg, ht, abs_neg, abs_one]

/-- 1 + pq = 0 のとき2接線は垂直で，cos(α - β) = 0（tan α = p，tan β = q）。 -/
theorem cos_sub_eq_zero {p q : ℝ} (h : 1 + p * q = 0) : cos (arctan p - arctan q) = 0 := by
  rw [cos_sub, cos_arctan, cos_arctan, sin_arctan, sin_arctan, div_mul_div_comm, div_mul_div_comm,
    ← add_div, one_mul, h, zero_div]

/-- tan の加法定理：傾き p，q の2接線（したがって2法線）のなす角が 45° なら，1 + pq ≠ 0 で
|(p - q)/(1 + pq)| = tan 45° = 1。 -/
theorem abs_div_eq_one {p q k l : ℝ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : lineAngle (k • !₂[-p, 1]) (l • !₂[-q, 1]) = π / 4) :
    1 + p * q ≠ 0 ∧ |(p - q) / (1 + p * q)| = 1 := by
  rw [lineAngle_normal_eq hk hl] at h
  obtain ⟨ht, hc⟩ := abs_tan_eq_one h
  refine ⟨fun h0 ↦ hc (cos_sub_eq_zero h0), ?_⟩
  rwa [tan_sub' ⟨fun _ ↦ arctan_ne_mul_pi_div_two _, fun _ ↦ arctan_ne_mul_pi_div_two _⟩,
    tan_arctan, tan_arctan] at ht

/-- p + q = 1 のとき，(p - q)² = (p + q)² - 4pq = 1 - 4pq なので，|(p - q)/(1 + pq)| = 1 から
s = pq は 1 - 4s = (1 + s)²，すなわち s² + 6s = 0 を満たし，pq = 0 または pq = -6。 -/
theorem pq_eq {p q : ℝ} (hpq : p + q = 1) (h1 : 1 + p * q ≠ 0)
    (h : |(p - q) / (1 + p * q)| = 1) : p * q = 0 ∨ p * q = -6 := by
  rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.2 h1), ← sq_eq_sq_iff_abs_eq_abs] at h
  have hs : p * q * (p * q + 6) = 0 := by
    linear_combination -h + (p + q + 1) * hpq
  exact (mul_eq_zero.1 hs).imp_right fun h ↦ by linarith

/-- (2) 別解（tan の加法定理）：条件を満たす点 A は (0, 3/2) だけ。 -/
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
    rw [vsub_eq_smul hmP, vsub_eq_smul hmQ] at hang
    obtain ⟨h1, ht⟩ := abs_div_eq_one hkP hkQ hang
    have hne : p ≠ q := by
      rintro rfl
      simp at ht
    obtain ⟨hb, ha⟩ := intersection hne hmP hmQ
    have hb' : A 1 = 1 + (1 - p * q) / 2 := by
      rw [hb]
      linear_combination (p + q + 1) / 2 * hpq
    rcases pq_eq hpq h1 ht with h | h
    · -- pq = 0 のとき A = (0, 3/2)
      ext i
      fin_cases i
      · simp [ha, h]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb', h]
        norm_num
    · -- pq = -6 のとき {p, q} = {3, -2} で，A = (3, 9/2) は P または Q に一致してしまう
      exfalso
      have hp : (p - 3) * (p + 2) = 0 := by linear_combination p * hpq - h
      rcases mul_eq_zero.1 hp with h' | h'
      · have hp : p = 3 := by linarith
        exact hkP (by rw [hb', h, hp]; norm_num)
      · have hq : q = 3 := by linarith
        exact hkQ (by rw [hb', h, hq]; norm_num)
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
    · -- 傾き 0，1 の2接線の x 軸とのなす角は 0，π/4
      rw [vsub_eq_smul hmP, vsub_eq_smul hmQ, lineAngle_normal_eq (by simp) (by norm_num),
        arctan_zero, arctan_one, zero_sub, abs_neg, abs_of_pos (by positivity),
        min_eq_left (by linarith [pi_pos])]

end Alt.TanAddition

end NyushiMath.Chiba.Y2025.LateScience.Problem03
