module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Triangle

/-!
# 筑波大学 2025年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem03

open EuclideanGeometry MeasureTheory Real
open RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 円 C：(x - 1)² + (y - 1)² = 1。 -/
def C : Set Plane := {X | (X 0 - 1) ^ 2 + (X 1 - 1) ^ 2 = 1}

/-- 点 A(2a, 0)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[2 * a, 0]

/-- 点 B(-a, 0)。 -/
noncomputable def B (a : ℝ) : Plane := !₂[-a, 0]

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- 直線 ℓ は点 P を通る円 C の接線：ℓ は P を通る直線で，C との共有点がただ1つ。 -/
def IsTangentThrough (P : Plane) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ P ∈ ℓ ∧ ((ℓ : Set Plane) ∩ C).encard = 1

/-- 直線 ℓ の傾きが m：ℓ はある実数 c について直線 y = mx + c。 -/
def HasSlope (ℓ : AffineSubspace ℝ Plane) (m : ℝ) : Prop :=
  ∃ c, (ℓ : Set Plane) = {X | X 1 = m * X 0 + c}

/-- ℓ₁ は点 A を通る円 C の接線のうち傾きが小さい方：ℓ₁ は A を通る C の接線で，傾き m をもち，
A を通る C の接線で ℓ₁ と異なるものはどれも m より大きい傾きをもつ。 -/
def IsL1 (a : ℝ) (ℓ₁ : AffineSubspace ℝ Plane) : Prop :=
  IsTangentThrough (A a) ℓ₁ ∧ ∃ m, HasSlope ℓ₁ m ∧
    ∀ ℓ, IsTangentThrough (A a) ℓ → ℓ ≠ ℓ₁ → ∃ m', HasSlope ℓ m' ∧ m < m'

/-- ℓ₂ は点 B を通る円 C の接線のうち傾きが大きい方：ℓ₂ は B を通る C の接線で，傾き m をもち，
B を通る C の接線で ℓ₂ と異なるものはどれも m より小さい傾きをもつ。 -/
def IsL2 (a : ℝ) (ℓ₂ : AffineSubspace ℝ Plane) : Prop :=
  IsTangentThrough (B a) ℓ₂ ∧ ∃ m, HasSlope ℓ₂ m ∧
    ∀ ℓ, IsTangentThrough (B a) ℓ → ℓ ≠ ℓ₂ → ∃ m', HasSlope ℓ m' ∧ m' < m

/-- 設定：ℓ₁ は A を通る C の接線のうち傾きが小さい方，ℓ₂ は B を通る C の接線のうち傾きが
大きい方，D は ℓ₁ と ℓ₂ の交点。 -/
def Setting (a : ℝ) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (D : Plane) : Prop :=
  IsL1 a ℓ₁ ∧ IsL2 a ℓ₂ ∧ (ℓ₁ : Set Plane) ∩ ℓ₂ = {D}

/-- H は点 D から x 軸へ下ろした垂線と x 軸の交点：H は x 軸上にあり，DH は x 軸（方向ベクトル
(1, 0)）に垂直。 -/
def IsFoot (D H : Plane) : Prop := H ∈ xAxis ∧ inner ℝ (H - D) (!₂[1, 0] : Plane) = 0

/-- 三角形 PQR の面積：3頂点の凸包の面積。 -/
noncomputable def area (P Q R : Plane) : ℝ := (volume (convexHull ℝ {P, Q, R})).toReal

/-- 中心 (1, 1)，半径 1 の円（`Sphere` としての C）。 -/
local notation "Cₛ" => (⟨!₂[1, 1], 1⟩ : EuclideanGeometry.Sphere Plane)

/-- C は中心 (1, 1)，半径 1 の円。 -/
theorem mem_C_iff (X : Plane) : X ∈ C ↔ X ∈ Cₛ := by
  change _ ↔ X ∈ Metric.sphere _ _
  rw [NyushiMath.mem_sphere_iff_fin_two zero_le_one]
  simp [C]

/-- C は中心 (1, 1)，半径 1 の円（集合として）。 -/
theorem C_eq : C = (Cₛ : Set Plane) := Set.ext mem_C_iff

/-- 内積の成分表示：X·Y = x₁y₁ + x₂y₂。 -/
theorem inner_eq (X Y : Plane) : ⟪X, Y⟫ = X 0 * Y 0 + X 1 * Y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- 2点間の距離の2乗：XY² = (x₁ - y₁)² + (x₂ - y₂)²。 -/
theorem dist_sq (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- 接線の方程式：C 上の点 E(x₁, y₁) における C の接線は (x₁ - 1)(x - 1) + (y₁ - 1)(y - 1) = 1。 -/
theorem mem_orthRadius_iff {E X : Plane} (hE : E ∈ C) :
    X ∈ (Cₛ).orthRadius E ↔ (E 0 - 1) * (X 0 - 1) + (E 1 - 1) * (X 1 - 1) = 1 := by
  change (E 0 - 1) ^ 2 + (E 1 - 1) ^ 2 = 1 at hE
  rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub, inner_eq]
  simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · intro h
    linear_combination h + hE
  · intro h
    linear_combination h - hE

/-- P を通る C の接線は，C 上のある点 E における接線で P を通るもの。 -/
theorem isTangentThrough_iff {P : Plane} {ℓ : AffineSubspace ℝ Plane} :
    IsTangentThrough P ℓ ↔ ∃ E ∈ C, ℓ = (Cₛ).orthRadius E ∧ P ∈ ℓ := by
  constructor
  · rintro ⟨hdim, hP, henc⟩
    rw [C_eq, NyushiMath.encard_inter_sphere_eq_one_iff] at henc
    obtain ⟨E, hE⟩ := henc
    refine ⟨E, (mem_C_iff E).2 hE.mem_sphere, ?_, hP⟩
    exact hE.eq_orthRadius_of_finrank_add_one_eq one_ne_zero
      (by rw [hdim, finrank_euclideanSpace_fin])
  · rintro ⟨E, hE, rfl, hP⟩
    have hE' := (mem_C_iff E).1 hE
    have hne : E ≠ (Cₛ).center := by
      intro h
      have := EuclideanGeometry.mem_sphere.1 hE'
      rw [h, dist_self] at this
      exact zero_ne_one this
    refine ⟨?_, hP, ?_⟩
    · have := EuclideanGeometry.Sphere.finrank_orthRadius hne
      rw [finrank_euclideanSpace_fin] at this
      omega
    · rw [C_eq, NyushiMath.encard_inter_sphere_eq_one_iff]
      exact (EuclideanGeometry.Sphere.isTangentAt_orthRadius_iff_mem.2 hE').isTangent

/-- x 軸上の点 P(p, 0) を通る接線の接点：C 上の点 E における接線が P を通るのは，
E = (1, 0) または E = (p²/(p² - 2p + 2), 2(p - 1)²/(p² - 2p + 2)) のとき。 -/
theorem tangentPoint_iff (p : ℝ) (E : Plane) :
    E ∈ C ∧ !₂[p, 0] ∈ (Cₛ).orthRadius E ↔
      E = !₂[1, 0] ∨
        E = !₂[p ^ 2 / (p ^ 2 - 2 * p + 2), 2 * (p - 1) ^ 2 / (p ^ 2 - 2 * p + 2)] := by
  have hN : 0 < p ^ 2 - 2 * p + 2 := by nlinarith [sq_nonneg (p - 1)]
  set N := p ^ 2 - 2 * p + 2 with hNdef
  have hN0 := hN.ne'
  constructor
  · rintro ⟨hE, hP⟩
    rw [mem_orthRadius_iff hE] at hP
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hP
    change (E 0 - 1) ^ 2 + (E 1 - 1) ^ 2 = 1 at hE
    -- P を通ることから y₁ - 1 = (x₁ - 1)(p - 1) - 1
    have h1 : E 1 - 1 = (E 0 - 1) * (p - 1) - 1 := by linear_combination -hP
    -- C 上にあることから (x₁ - 1){(p² - 2p + 2)(x₁ - 1) - 2(p - 1)} = 0
    have h2 : (E 0 - 1) * (N * (E 0 - 1) - 2 * (p - 1)) = 0 := by
      rw [hNdef]
      linear_combination hE - (E 1 - 1 + (E 0 - 1) * (p - 1) - 1) * h1
    rcases mul_eq_zero.1 h2 with h | h
    · left
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [h, zero_mul] at h1
        linarith
    · right
      have hx : E 0 = p ^ 2 / N := by
        rw [eq_div_iff hN0]
        linear_combination h + hNdef
      ext i
      fin_cases i
      · simpa using hx
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show E 1 = (E 0 - 1) * (p - 1) by linarith, hx]
        field_simp
        rw [hNdef]
        ring
  · have key : ∀ E : Plane, E ∈ C → ((E 0 - 1) * (p - 1) + (E 1 - 1) * (0 - 1) = 1) →
        E ∈ C ∧ !₂[p, 0] ∈ (Cₛ).orthRadius E := by
      intro E hE h
      refine ⟨hE, ?_⟩
      rw [mem_orthRadius_iff hE]
      simpa using h
    rintro (rfl | rfl)
    · refine key _ ?_ ?_
      · change ((1 : ℝ) - 1) ^ 2 + ((0 : ℝ) - 1) ^ 2 = 1
        norm_num
      · simp
    · refine key _ ?_ ?_
      · change (p ^ 2 / N - 1) ^ 2 + (2 * (p - 1) ^ 2 / N - 1) ^ 2 = 1
        field_simp
        rw [hNdef]
        ring
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        rw [hNdef]
        ring

/-- 接点 (1, 0) における接線は x 軸 y = 0。 -/
theorem coe_orthRadius_one_zero : ((Cₛ).orthRadius !₂[1, 0] : Set Plane) = {X | X 1 = 0} := by
  have hE : (!₂[1, 0] : Plane) ∈ C := ((tangentPoint_iff 0 _).2 (Or.inl rfl)).1
  ext X
  rw [SetLike.mem_coe, mem_orthRadius_iff hE]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- p(p - 2) ≠ 0 のとき，接点 (p²/(p² - 2p + 2), 2(p - 1)²/(p² - 2p + 2)) における接線は
y = -2(p - 1)/(p(p - 2)) · (x - p)。 -/
theorem coe_orthRadius_tangentPoint {p : ℝ} (hp : p * (p - 2) ≠ 0) :
    ((Cₛ).orthRadius !₂[p ^ 2 / (p ^ 2 - 2 * p + 2), 2 * (p - 1) ^ 2 / (p ^ 2 - 2 * p + 2)] :
      Set Plane) = {X | X 1 = -2 * (p - 1) / (p * (p - 2)) * (X 0 - p)} := by
  have hN : 0 < p ^ 2 - 2 * p + 2 := by nlinarith [sq_nonneg (p - 1)]
  have hN0 := hN.ne'
  have hE := ((tangentPoint_iff p _).2 (Or.inr rfl)).1
  set N := p ^ 2 - 2 * p + 2 with hNdef
  ext X
  rw [SetLike.mem_coe, mem_orthRadius_iff hE]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Set.mem_ofPred_eq]
  -- 接線の方程式は 2(p - 1)(x - 1) + p(p - 2)(y - 1) = p² - 2p + 2
  have hx : p ^ 2 / N - 1 = 2 * (p - 1) / N := by field_simp; rw [hNdef]; ring
  have hy : 2 * (p - 1) ^ 2 / N - 1 = p * (p - 2) / N := by field_simp; rw [hNdef]; ring
  rw [hx, hy, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hN0,
    div_mul_eq_mul_div, eq_div_iff hp]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- x 軸上の点 P(p, 0) を通る C の接線は，接点 (1, 0) における接線と
接点 (p²/(p² - 2p + 2), 2(p - 1)²/(p² - 2p + 2)) における接線。 -/
theorem isTangentThrough_iff_of_xAxis (p : ℝ) (ℓ : AffineSubspace ℝ Plane) :
    IsTangentThrough !₂[p, 0] ℓ ↔ ℓ = (Cₛ).orthRadius !₂[1, 0] ∨
      ℓ = (Cₛ).orthRadius
        !₂[p ^ 2 / (p ^ 2 - 2 * p + 2), 2 * (p - 1) ^ 2 / (p ^ 2 - 2 * p + 2)] := by
  rw [isTangentThrough_iff]
  constructor
  · rintro ⟨E, hE, rfl, hP⟩
    rcases (tangentPoint_iff p E).1 ⟨hE, hP⟩ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · obtain ⟨hE, hP⟩ := (tangentPoint_iff p _).2 (Or.inl rfl)
      exact ⟨_, hE, rfl, hP⟩
    · obtain ⟨hE, hP⟩ := (tangentPoint_iff p _).2 (Or.inr rfl)
      exact ⟨_, hE, rfl, hP⟩

/-- A を通る C の接線は，接点 (1, 0) における接線（x 軸）と
接点 E(2a²/(2a² - 2a + 1), (2a - 1)²/(2a² - 2a + 1)) における接線。 -/
theorem isTangentThrough_A_iff (a : ℝ) (ℓ : AffineSubspace ℝ Plane) :
    IsTangentThrough (A a) ℓ ↔ ℓ = (Cₛ).orthRadius !₂[1, 0] ∨
      ℓ = (Cₛ).orthRadius
        !₂[2 * a ^ 2 / (2 * a ^ 2 - 2 * a + 1), (2 * a - 1) ^ 2 / (2 * a ^ 2 - 2 * a + 1)] := by
  have hN : 0 < 2 * a ^ 2 - 2 * a + 1 := by nlinarith [sq_nonneg (2 * a - 1)]
  have hN0 := hN.ne'
  have h1 : (2 * a) ^ 2 / ((2 * a) ^ 2 - 2 * (2 * a) + 2) =
      2 * a ^ 2 / (2 * a ^ 2 - 2 * a + 1) := by
    rw [div_eq_div_iff (by nlinarith) hN0]
    ring
  have h2 : 2 * (2 * a - 1) ^ 2 / ((2 * a) ^ 2 - 2 * (2 * a) + 2) =
      (2 * a - 1) ^ 2 / (2 * a ^ 2 - 2 * a + 1) := by
    rw [div_eq_div_iff (by nlinarith) hN0]
    ring
  rw [show A a = !₂[2 * a, 0] from rfl, isTangentThrough_iff_of_xAxis, h1, h2]

/-- B を通る C の接線は，接点 (1, 0) における接線（x 軸）と
接点 F(a²/(a² + 2a + 2), 2(a + 1)²/(a² + 2a + 2)) における接線。 -/
theorem isTangentThrough_B_iff (a : ℝ) (ℓ : AffineSubspace ℝ Plane) :
    IsTangentThrough (B a) ℓ ↔ ℓ = (Cₛ).orthRadius !₂[1, 0] ∨
      ℓ = (Cₛ).orthRadius
        !₂[a ^ 2 / (a ^ 2 + 2 * a + 2), 2 * (a + 1) ^ 2 / (a ^ 2 + 2 * a + 2)] := by
  have h1 : (-a) ^ 2 - 2 * (-a) + 2 = a ^ 2 + 2 * a + 2 := by ring
  have h2 : (-a - 1) ^ 2 = (a + 1) ^ 2 := by ring
  rw [show B a = !₂[-a, 0] from rfl, isTangentThrough_iff_of_xAxis, h1, h2, neg_sq]

/-- a > 1 のとき，接点 E における接線は y = -(2a - 1)/(2a(a - 1)) · (x - 2a)。 -/
theorem coe_tangent_A {a : ℝ} (ha : 1 < a) :
    ((Cₛ).orthRadius
        !₂[2 * a ^ 2 / (2 * a ^ 2 - 2 * a + 1), (2 * a - 1) ^ 2 / (2 * a ^ 2 - 2 * a + 1)] :
      Set Plane) = {X | X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a)} := by
  have hN : 0 < 2 * a ^ 2 - 2 * a + 1 := by nlinarith [sq_nonneg (2 * a - 1)]
  have hN0 := hN.ne'
  have ha0 : a ≠ 0 := by positivity
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 ha.ne'
  have h := coe_orthRadius_tangentPoint (p := 2 * a) (mul_ne_zero (by positivity) (by
    intro h; exact ha1 (by linarith)))
  have h1 : (2 * a) ^ 2 / ((2 * a) ^ 2 - 2 * (2 * a) + 2) =
      2 * a ^ 2 / (2 * a ^ 2 - 2 * a + 1) := by
    rw [div_eq_div_iff (by nlinarith) hN0]
    ring
  have h2 : 2 * (2 * a - 1) ^ 2 / ((2 * a) ^ 2 - 2 * (2 * a) + 2) =
      (2 * a - 1) ^ 2 / (2 * a ^ 2 - 2 * a + 1) := by
    rw [div_eq_div_iff (by nlinarith) hN0]
    ring
  have h3 : -2 * (2 * a - 1) / (2 * a * (2 * a - 2)) = -(2 * a - 1) / (2 * a * (a - 1)) := by
    field_simp
  rw [h1, h2, h3] at h
  exact h

/-- a > 0 のとき，接点 F における接線は y = 2(a + 1)/(a(a + 2)) · (x + a)。 -/
theorem coe_tangent_B {a : ℝ} (ha : 0 < a) :
    ((Cₛ).orthRadius
        !₂[a ^ 2 / (a ^ 2 + 2 * a + 2), 2 * (a + 1) ^ 2 / (a ^ 2 + 2 * a + 2)] :
      Set Plane) = {X | X 1 = 2 * (a + 1) / (a * (a + 2)) * (X 0 + a)} := by
  have h := coe_orthRadius_tangentPoint (p := -a) (mul_ne_zero (by linarith) (by linarith))
  have h1 : (-a) ^ 2 - 2 * (-a) + 2 = a ^ 2 + 2 * a + 2 := by ring
  have h2 : (-a - 1) ^ 2 = (a + 1) ^ 2 := by ring
  have h3 : -2 * (-a - 1) / (-a * (-a - 2)) = 2 * (a + 1) / (a * (a + 2)) := by
    rw [show -a * (-a - 2) = a * (a + 2) by ring]
    ring
  rw [h1, h2, neg_sq, h3] at h
  simpa [sub_neg_eq_add] using h

/-- 傾きは直線で決まる：直線 ℓ が傾き m と傾き m' をもつなら m = m'。 -/
theorem hasSlope_unique {ℓ : AffineSubspace ℝ Plane} {m m' : ℝ} (h : HasSlope ℓ m)
    (h' : HasSlope ℓ m') : m = m' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  rw [hc] at hc'
  have h0 : (!₂[0, c] : Plane) ∈ {X : Plane | X 1 = m * X 0 + c} := by simp
  have h1 : (!₂[1, m + c] : Plane) ∈ {X : Plane | X 1 = m * X 0 + c} := by simp
  rw [hc'] at h0 h1
  simp only [Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  linarith

/-- 直線 y = m(x - x₀) の傾きは m。 -/
theorem hasSlope_of_coe {ℓ : AffineSubspace ℝ Plane} {m x₀ : ℝ}
    (h : (ℓ : Set Plane) = {X | X 1 = m * (X 0 - x₀)}) : HasSlope ℓ m := by
  refine ⟨-(m * x₀), ?_⟩
  rw [h]
  ext X
  simp only [Set.mem_ofPred_eq]
  rw [mul_sub, sub_eq_add_neg]

/-- 接点 (1, 0) における接線（x 軸）の傾きは 0。 -/
theorem hasSlope_xAxis : HasSlope ((Cₛ).orthRadius !₂[1, 0]) 0 :=
  hasSlope_of_coe (x₀ := 0) (by rw [coe_orthRadius_one_zero]; simp)

/-- ℓ₁ は接点 E における接線：A を通る2本の接線の傾きは 0 と -(2a - 1)/(2a(a - 1)) (< 0) で，
小さい方は E における接線。 -/
theorem isL1_iff {a : ℝ} (ha : 1 < a) (ℓ : AffineSubspace ℝ Plane) :
    IsL1 a ℓ ↔ ℓ = (Cₛ).orthRadius
      !₂[2 * a ^ 2 / (2 * a ^ 2 - 2 * a + 1), (2 * a - 1) ^ 2 / (2 * a ^ 2 - 2 * a + 1)] := by
  have hneg : -(2 * a - 1) / (2 * a * (a - 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hs := hasSlope_of_coe (coe_tangent_A ha)
  constructor
  · rintro ⟨ht, m, hm, hother⟩
    rcases (isTangentThrough_A_iff a ℓ).1 ht with rfl | rfl
    · -- ℓ₁ が x 軸なら，もう1本の接線の傾きは 0 より大きいはずだが負なので矛盾
      exfalso
      have hm0 := hasSlope_unique hm hasSlope_xAxis
      obtain ⟨m', hm', hlt⟩ := hother _ ((isTangentThrough_A_iff a _).2 (Or.inr rfl))
        (fun heq ↦ by rw [heq] at hs; linarith [hasSlope_unique hs hasSlope_xAxis])
      linarith [hasSlope_unique hm' hs]
    · rfl
  · rintro rfl
    refine ⟨(isTangentThrough_A_iff a _).2 (Or.inr rfl), _, hs, fun ℓ ht hne ↦ ?_⟩
    rcases (isTangentThrough_A_iff a ℓ).1 ht with rfl | rfl
    · exact ⟨0, hasSlope_xAxis, hneg⟩
    · exact absurd rfl hne

/-- ℓ₂ は接点 F における接線：B を通る2本の接線の傾きは 0 と 2(a + 1)/(a(a + 2)) (> 0) で，
大きい方は F における接線。 -/
theorem isL2_iff {a : ℝ} (ha : 1 < a) (ℓ : AffineSubspace ℝ Plane) :
    IsL2 a ℓ ↔ ℓ = (Cₛ).orthRadius
      !₂[a ^ 2 / (a ^ 2 + 2 * a + 2), 2 * (a + 1) ^ 2 / (a ^ 2 + 2 * a + 2)] := by
  have hpos : 0 < 2 * (a + 1) / (a * (a + 2)) := by positivity
  have hs : HasSlope ((Cₛ).orthRadius
      !₂[a ^ 2 / (a ^ 2 + 2 * a + 2), 2 * (a + 1) ^ 2 / (a ^ 2 + 2 * a + 2)])
      (2 * (a + 1) / (a * (a + 2))) := hasSlope_of_coe (x₀ := -a) (by
    rw [coe_tangent_B (by linarith : 0 < a)]
    simp only [sub_neg_eq_add])
  constructor
  · rintro ⟨ht, m, hm, hother⟩
    rcases (isTangentThrough_B_iff a ℓ).1 ht with rfl | rfl
    · -- ℓ₂ が x 軸なら，もう1本の接線の傾きは 0 より小さいはずだが正なので矛盾
      exfalso
      have hm0 := hasSlope_unique hm hasSlope_xAxis
      obtain ⟨m', hm', hlt⟩ := hother _ ((isTangentThrough_B_iff a _).2 (Or.inr rfl))
        (fun heq ↦ by rw [heq] at hs; linarith [hasSlope_unique hs hasSlope_xAxis])
      linarith [hasSlope_unique hm' hs]
    · rfl
  · rintro rfl
    refine ⟨(isTangentThrough_B_iff a _).2 (Or.inr rfl), _, hs, fun ℓ ht hne ↦ ?_⟩
    rcases (isTangentThrough_B_iff a ℓ).1 ht with rfl | rfl
    · exact ⟨0, hasSlope_xAxis, hpos⟩
    · exact absurd rfl hne

/-- ℓ₁ と ℓ₂ の交点：a > 1 のとき，2直線 y = -(2a - 1)/(2a(a - 1)) · (x - 2a) と
y = 2(a + 1)/(a(a + 2)) · (x + a) の交点の x 座標は 2a²/(2a² + a - 2)。 -/
theorem inter_tangents {a : ℝ} (ha : 1 < a) :
    {X : Plane | X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a)} ∩
        {X | X 1 = 2 * (a + 1) / (a * (a + 2)) * (X 0 + a)} =
      {!₂[2 * a ^ 2 / (2 * a ^ 2 + a - 2),
        -(2 * a - 1) / (2 * a * (a - 1)) * (2 * a ^ 2 / (2 * a ^ 2 + a - 2) - 2 * a)]} := by
  have hK : 0 < 2 * a ^ 2 + a - 2 := by nlinarith
  have hK0 := hK.ne'
  have ha0 : a ≠ 0 := by positivity
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 ha.ne'
  have ha2 : a + 2 ≠ 0 := by positivity
  ext X
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    -- y を消去すると (2a² + a - 2)x = 2a²
    have h := h1.symm.trans h2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
      at h
    have h' : 3 * a * ((2 * a ^ 2 + a - 2) * X 0 - 2 * a ^ 2) = 0 := by
      linear_combination -h
    have hx : X 0 = 2 * a ^ 2 / (2 * a ^ 2 + a - 2) := by
      rw [eq_div_iff hK.ne']
      have := (mul_eq_zero.1 h').resolve_left (by positivity)
      linarith
    ext i
    fin_cases i
    · simpa using hx
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h1, hx]
  · rintro rfl
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      true_and]
    set K := 2 * a ^ 2 + a - 2 with hKdef
    field_simp
    rw [hKdef]
    ring

/-- 設定のもとで，交点 D の座標は (2a²/(2a² + a - 2), -(2a - 1)/(2a(a - 1)) · (x_D - 2a))。 -/
theorem D_eq {a : ℝ} (ha : 1 < a) {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} {D : Plane}
    (h : Setting a ℓ₁ ℓ₂ D) :
    D = !₂[2 * a ^ 2 / (2 * a ^ 2 + a - 2),
      -(2 * a - 1) / (2 * a * (a - 1)) * (2 * a ^ 2 / (2 * a ^ 2 + a - 2) - 2 * a)] := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [(isL1_iff ha ℓ₁).1 h1, (isL2_iff ha ℓ₂).1 h2, coe_tangent_A ha,
    coe_tangent_B (by linarith), inter_tangents ha] at h3
  exact (Set.singleton_eq_singleton_iff.1 h3).symm

/-- D から x 軸へ下ろした垂線の足は (x_D, 0)。 -/
theorem isFoot_iff (D H : Plane) : IsFoot D H ↔ H = !₂[D 0, 0] := by
  unfold IsFoot xAxis
  rw [inner_eq]
  simp only [Set.mem_ofPred_eq, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linarith
    · simpa using h1
  · rintro rfl
    simp

/-- x 軸上の点 P と D，H(x_D, 0) を頂点とする三角形の面積は PH · DH / 2
（∠PHD が直角）。 -/
theorem area_eq (P D : Plane) (hP : P 1 = 0) :
    area P D !₂[D 0, 0] = |P 0 - D 0| * |D 1| / 2 := by
  unfold area
  rw [show ({P, D, !₂[D 0, 0]} : Set Plane) = {!₂[D 0, 0], P, D} by
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto]
  rw [NyushiMath.area_triangle_inner, inner_eq, ← dist_eq_norm, ← dist_eq_norm, dist_sq, dist_sq]
  simp only [PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hP, sub_self, sub_zero, zero_mul, mul_zero, add_zero, zero_add,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [← mul_pow, Real.sqrt_sq_eq_abs, abs_mul]

/-- 面積比の条件：x_D = 2a²/(2a² + a - 2) のとき，BH : AH = 5 : 4 ⇔ a² - a - 1 = 0。 -/
theorem ratio_iff {a : ℝ} (ha : 1 < a) :
    4 * (2 * a ^ 2 / (2 * a ^ 2 + a - 2) - -a) = 5 * (2 * a - 2 * a ^ 2 / (2 * a ^ 2 + a - 2)) ↔
      a ^ 2 - a - 1 = 0 := by
  have hK : 0 < 2 * a ^ 2 + a - 2 := by nlinarith
  have hK0 := hK.ne'
  rw [← sub_eq_zero]
  have : 4 * (2 * a ^ 2 / (2 * a ^ 2 + a - 2) - -a) -
      5 * (2 * a - 2 * a ^ 2 / (2 * a ^ 2 + a - 2)) =
      -12 * a * (a ^ 2 - a - 1) / (2 * a ^ 2 + a - 2) := by
    set K := 2 * a ^ 2 + a - 2 with hKdef
    field_simp
    rw [hKdef]
    ring
  rw [this, div_eq_zero_iff, or_iff_left hK0, mul_eq_zero, or_iff_right (by
    have : 0 < a := by linarith
    nlinarith)]

/-- a > 1 のとき，a² - a - 1 = 0 ⇔ a = (1 + √5)/2。 -/
theorem quadratic_iff {a : ℝ} (ha : 1 < a) : a ^ 2 - a - 1 = 0 ↔ a = (1 + √5) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : 1 < √5 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · intro h
    have : (a - (1 + √5) / 2) * (a - (1 - √5) / 2) = 0 := by
      linear_combination h - h5 / 4
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · nlinarith
  · rintro rfl
    linear_combination h5 / 4

/-- a² - a - 1 = 0 のとき，D の座標は (2a/3, 2(a + 2)/3)。 -/
theorem D_eq_of_quadratic {a : ℝ} (ha : 1 < a) (hq : a ^ 2 - a - 1 = 0)
    {ℓ₁ ℓ₂ : AffineSubspace ℝ Plane} {D : Plane} (h : Setting a ℓ₁ ℓ₂ D) :
    D = !₂[2 * a / 3, 2 * (a + 2) / 3] := by
  have ha0 : a ≠ 0 := by positivity
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 ha.ne'
  -- 2a² + a - 2 = 2(a² - a - 1) + 3a = 3a
  have hK : 2 * a ^ 2 + a - 2 = 3 * a := by linear_combination 2 * hq
  have hx : 2 * a ^ 2 / (2 * a ^ 2 + a - 2) = 2 * a / 3 := by
    rw [hK, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have hy : -(2 * a - 1) / (2 * a * (a - 1)) * (2 * a / 3 - 2 * a) = 2 * (a + 2) / 3 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by positivity) ha1) (by norm_num)]
    linear_combination (-4 * a) * hq
  rw [D_eq ha h, hx, hy]

/-- a² - a - 1 = 0 のとき，D(2a/3, 2(a + 2)/3) について DA→·DB→ = 0 なので ∠ADB = π/2。 -/
theorem angle_ADB {a : ℝ} (hq : a ^ 2 - a - 1 = 0) :
    ∠ (A a) !₂[2 * a / 3, 2 * (a + 2) / 3] (B a) = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, inner_eq]
  simp only [A, B, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (-16 / 9) * hq

/-- 円周角の定理（の逆）と外接円の一意性：P₁，P₂，P₃ が相異なり ∠P₁P₃P₂ = π/2 のとき，
P₃ は P₁P₂ を直径とする円の上にあるので，P₁，P₂，P₃ から等距離 r にある点 O（外接円の中心）は
P₁P₂ の中点で，r = P₁P₂/2。 -/
theorem circumcircle_iff_of_angle {P₁ P₂ P₃ : Plane} (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃)
    (h23 : P₂ ≠ P₃) (hangle : ∠ P₁ P₃ P₂ = π / 2) (O : Plane) (r : ℝ) :
    (dist O P₁ = r ∧ dist O P₂ = r ∧ dist O P₃ = r) ↔
      O = midpoint ℝ P₁ P₂ ∧ r = dist P₁ P₂ / 2 := by
  have hP₃ : P₃ ∈ EuclideanGeometry.Sphere.ofDiameter P₁ P₂ :=
    EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter.1 hangle
  have hd := EuclideanGeometry.Sphere.isDiameter_ofDiameter P₁ P₂
  constructor
  · rintro ⟨h1, h2, h3⟩
    -- 3点を通る円はただ1つなので，P₁P₂ を直径とする円に一致する
    have hs : (⟨O, r⟩ : EuclideanGeometry.Sphere Plane) =
        EuclideanGeometry.Sphere.ofDiameter P₁ P₂ := by
      by_contra hne
      rcases EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
          finrank_euclideanSpace_fin hne h12
          (EuclideanGeometry.mem_sphere.2 (by rw [dist_comm]; exact h1))
          (EuclideanGeometry.mem_sphere.2 (by rw [dist_comm]; exact h2))
          (EuclideanGeometry.mem_sphere.2 (by rw [dist_comm]; exact h3))
          hd.left_mem hd.right_mem hP₃ with h | h
      · exact h13 h.symm
      · exact h23 h.symm
    exact ⟨congrArg EuclideanGeometry.Sphere.center hs,
      congrArg EuclideanGeometry.Sphere.radius hs⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> rw [dist_comm]
    · exact EuclideanGeometry.mem_sphere.1 hd.left_mem
    · exact EuclideanGeometry.mem_sphere.1 hd.right_mem
    · exact EuclideanGeometry.mem_sphere.1 hP₃

/-- AB の中点は (a/2, 0)。 -/
theorem midpoint_AB (a : ℝ) : midpoint ℝ (A a) (B a) = !₂[a / 2, 0] := by
  ext i
  fin_cases i
  · simp [midpoint_eq_smul_add, A, B]
    ring
  · simp [midpoint_eq_smul_add, A, B]

/-- a > 0 のとき，AB = 3a。 -/
theorem dist_AB {a : ℝ} (ha : 0 < a) : dist (A a) (B a) = 3 * a := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_sq]
  simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- a > 1 のとき，直線 ℓ₁，ℓ₂ と交点 D がとれる。 -/
theorem exists_setting {a : ℝ} (ha : 1 < a) : ∃ ℓ₁ ℓ₂ D, Setting a ℓ₁ ℓ₂ D := by
  refine ⟨_, _, !₂[2 * a ^ 2 / (2 * a ^ 2 + a - 2),
    -(2 * a - 1) / (2 * a * (a - 1)) * (2 * a ^ 2 / (2 * a ^ 2 + a - 2) - 2 * a)],
    (isL1_iff ha _).2 rfl, (isL2_iff ha _).2 rfl, ?_⟩
  rw [coe_tangent_A ha, coe_tangent_B (by linarith), inter_tangents ha]

/-- 任意の点 D から x 軸へ垂線を下ろせる。 -/
theorem exists_isFoot (D : Plane) : ∃ H, IsFoot D H := by
  exact ⟨_, (isFoot_iff D _).2 rfl⟩

/-- (1) 直線 ℓ₁ の方程式は y = -(2a - 1)/(2a(a - 1)) · (x - 2a)。 -/
theorem part1 (a : ℝ) (ha : 1 < a) (ℓ₁ : AffineSubspace ℝ Plane) (h : IsL1 a ℓ₁) :
    (ℓ₁ : Set Plane) = {X | X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a)} := by
  rw [(isL1_iff ha ℓ₁).1 h, coe_tangent_A ha]

/-- (2) △BDH と △ADH の面積の比が 5 : 4 となるのは a = (1 + √5)/2 のときである。 -/
theorem part2 (a : ℝ) (ha : 1 < a) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (D H : Plane)
    (h : Setting a ℓ₁ ℓ₂ D) (hH : IsFoot D H) :
    4 * area (B a) D H = 5 * area (A a) D H ↔ a = (1 + √5) / 2 := by
  have hK : 0 < 2 * a ^ 2 + a - 2 := by nlinarith
  rw [(isFoot_iff D H).1 hH, area_eq _ _ (by simp [B]), area_eq _ _ (by simp [A])]
  have hD := D_eq ha h
  subst hD
  simp only [B, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set x := 2 * a ^ 2 / (2 * a ^ 2 + a - 2) with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x < 2 * a := by
    rw [hx, div_lt_iff₀ hK]
    nlinarith
  -- D は x 軸上にない（DH > 0）
  have hy : 0 < |-(2 * a - 1) / (2 * a * (a - 1)) * (x - 2 * a)| :=
    abs_pos.2 (mul_ne_zero (div_ne_zero (by linarith) (mul_ne_zero (by positivity)
      (sub_ne_zero.2 ha.ne'))) (by linarith))
  -- 高さ DH が共通なので，面積比は BH : AH
  have key : 4 * (|-a - x| * |-(2 * a - 1) / (2 * a * (a - 1)) * (x - 2 * a)| / 2) =
      5 * (|2 * a - x| * |-(2 * a - 1) / (2 * a * (a - 1)) * (x - 2 * a)| / 2) ↔
      4 * (x - -a) = 5 * (2 * a - x) := by
    rw [abs_of_neg (by linarith : -a - x < 0), abs_of_pos (by linarith : 0 < 2 * a - x),
      ← sub_eq_zero, ← sub_eq_zero (a := 4 * (x - -a))]
    rw [show 4 * (-(-a - x) * |-(2 * a - 1) / (2 * a * (a - 1)) * (x - 2 * a)| / 2) -
        5 * ((2 * a - x) * |-(2 * a - 1) / (2 * a * (a - 1)) * (x - 2 * a)| / 2) =
        (4 * (x - -a) - 5 * (2 * a - x)) *
          (|-(2 * a - 1) / (2 * a * (a - 1)) * (x - 2 * a)| / 2) by ring,
      mul_eq_zero, or_iff_left (by positivity)]
  rw [key, hx, ratio_iff ha, quadratic_iff ha]

/-- (3) a = (1 + √5)/2（(2) の答えを代入）のとき，∠ADB = π/2 であり，△ABD の外接円
（3頂点 A，B，D を通る円）の中心は ((1 + √5)/4, 0)，半径は 3(1 + √5)/4。 -/
theorem part3 (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (D : Plane)
    (h : Setting ((1 + √5) / 2) ℓ₁ ℓ₂ D) :
    ∠ (A ((1 + √5) / 2)) D (B ((1 + √5) / 2)) = π / 2 ∧
      ∀ (O : Plane) (r : ℝ),
        (dist O (A ((1 + √5) / 2)) = r ∧ dist O (B ((1 + √5) / 2)) = r ∧ dist O D = r) ↔
          O = !₂[(1 + √5) / 4, 0] ∧ r = 3 * (1 + √5) / 4 := by
  have h1 : 1 < (1 + √5) / 2 := by
    have : 1 < √5 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hq := (quadratic_iff h1).2 rfl
  rw [D_eq_of_quadratic h1 hq h]
  set a := (1 + √5) / 2 with ha
  have hangle := angle_ADB hq
  refine ⟨hangle, fun O r ↦ ?_⟩
  -- A，B，D は相異なる
  have hAB : A a ≠ B a := by
    intro h
    have := congrArg (· 0) h
    simp only [A, B, Fin.isValue, Matrix.cons_val_zero] at this
    linarith
  have hAD : A a ≠ !₂[2 * a / 3, 2 * (a + 2) / 3] := by
    intro h
    have := congrArg (· 1) h
    simp only [A, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    linarith
  have hBD : B a ≠ !₂[2 * a / 3, 2 * (a + 2) / 3] := by
    intro h
    have := congrArg (· 1) h
    simp only [B, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
    linarith
  -- 円周角の定理より，外接円は AB を直径とする円
  rw [circumcircle_iff_of_angle hAB hAD hBD hangle, midpoint_AB, dist_AB (by linarith),
    show (1 + √5) / 4 = a / 2 by rw [ha]; ring,
    show 3 * (1 + √5) / 4 = 3 * a / 2 by rw [ha]; ring]

namespace Alt.Distance

/-- 点 P を通る直線 ℓ は，P と ℓ 上の P と異なる点 Q を通る直線 PQ。 -/
theorem exists_eq_affineSpan_pair {P : Plane} {ℓ : AffineSubspace ℝ Plane}
    (hdim : Module.finrank ℝ ℓ.direction = 1) (hP : P ∈ ℓ) :
    ∃ Q, P ≠ Q ∧ ℓ = line[ℝ, P, Q] := by
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 hdim
  have hv' : (v : Plane) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hQ : (v : Plane) +ᵥ P ∈ ℓ := AffineSubspace.vadd_mem_of_mem_direction v.property hP
  have hne : P ≠ (v : Plane) +ᵥ P := fun h ↦ hv' (by
    have := congrArg (· -ᵥ P) h
    simpa using this.symm)
  refine ⟨_, hne, ?_⟩
  have hle : line[ℝ, P, (v : Plane) +ᵥ P] ≤ ℓ := affineSpan_le.2 (Set.pair_subset hP hQ)
  refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨P, left_mem_affineSpan_pair ℝ _ _⟩ hle).symm
  refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
  rw [hdim, direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.2 hne)

/-- 点と直線の距離：Q ≠ A のとき，直線 AQ と C が接する（中心 (1, 1) と直線 AQ の距離が
半径 1 に等しい）のは，u = x_Q - 2a，v = y_Q について v(2a(a - 1)v + (2a - 1)u) = 0 のとき。 -/
theorem encard_inter_C_eq_one_iff (a : ℝ) {Q : Plane} (hQ : A a ≠ Q) :
    ((line[ℝ, A a, Q] : Set Plane) ∩ C).encard = 1 ↔
      Q 1 * (2 * a * (a - 1) * Q 1 + (2 * a - 1) * (Q 0 - 2 * a)) = 0 := by
  have hd : 0 < (Q 0 - 2 * a) ^ 2 + Q 1 ^ 2 := by
    by_contra! h
    refine hQ ?_
    have h0 : Q 0 - 2 * a = 0 := by nlinarith [sq_nonneg (Q 0 - 2 * a), sq_nonneg (Q 1)]
    have h1 : Q 1 = 0 := by nlinarith [sq_nonneg (Q 0 - 2 * a), sq_nonneg (Q 1)]
    ext i
    fin_cases i
    · simp [A]
      linarith
    · simp [A, h1]
  rw [C_eq, NyushiMath.encard_inter_affineSpan_pair_eq_one_iff _ hQ]
  simp only [A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero]
  rw [div_eq_one_iff_eq (Real.sqrt_pos.2 hd).ne', ← Real.sqrt_sq_eq_abs,
    Real.sqrt_inj (sq_nonneg _) hd.le]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

/-- 直線 y = -(2a - 1)/(2a(a - 1)) · (x - 2a) の方程式は 2a(a - 1)y + (2a - 1)(x - 2a) = 0。 -/
theorem mem_l1_iff {a : ℝ} (ha : 1 < a) (X : Plane) :
    X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a) ↔
      2 * a * (a - 1) * X 1 + (2 * a - 1) * (X 0 - 2 * a) = 0 := by
  have hd : 2 * a * (a - 1) ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.2 ha.ne')
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  constructor <;> intro h <;> linear_combination h

/-- A を通る C の接線は，x 軸 y = 0 か直線 y = -(2a - 1)/(2a(a - 1)) · (x - 2a)。 -/
theorem coe_of_isTangentThrough {a : ℝ} (ha : 1 < a) {ℓ : AffineSubspace ℝ Plane}
    (h : IsTangentThrough (A a) ℓ) :
    (ℓ : Set Plane) = {X | X 1 = 0} ∨
      (ℓ : Set Plane) = {X | X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a)} := by
  obtain ⟨hdim, hA, henc⟩ := h
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_affineSpan_pair hdim hA
  rw [encard_inter_C_eq_one_iff a hQ] at henc
  rw [NyushiMath.coe_affineSpan_pair_eq hQ]
  simp only [A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero]
  rcases mul_eq_zero.1 henc with h1 | h2
  · -- v = 0 なら x 軸
    left
    have hu : Q 0 - 2 * a ≠ 0 := by
      intro hu
      refine hQ ?_
      ext i
      fin_cases i
      · simp [A]
        linarith
      · simp [A, h1]
    ext X
    simp only [Set.mem_ofPred_eq, h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hu,
      false_or]
  · -- 2a(a - 1)v + (2a - 1)u = 0 なら傾き -(2a - 1)/(2a(a - 1)) の直線
    right
    have hv : Q 1 ≠ 0 := by
      intro hv
      have hu : Q 0 - 2 * a = 0 := by
        rw [hv, mul_zero, zero_add] at h2
        exact (mul_eq_zero.1 h2).resolve_left (by linarith)
      refine hQ ?_
      ext i
      fin_cases i
      · simp [A]
        linarith
      · simp [A, hv]
    ext X
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_l1_iff ha]
    constructor
    · intro h
      have : Q 1 * (2 * a * (a - 1) * X 1 + (2 * a - 1) * (X 0 - 2 * a)) = 0 := by
        linear_combination (2 * a - 1) * h + X 1 * h2
      exact (mul_eq_zero.1 this).resolve_left hv
    · intro h
      have : (2 * a - 1) * (Q 1 * (X 0 - 2 * a) - (Q 0 - 2 * a) * X 1) = 0 := by
        linear_combination Q 1 * h - X 1 * h2
      exact (mul_eq_zero.1 this).resolve_left (by linarith)

/-- A と (0, (2a - 1)/(a - 1)) を通る直線は A を通る C の接線で，
y = -(2a - 1)/(2a(a - 1)) · (x - 2a)。 -/
theorem isTangentThrough_line {a : ℝ} (ha : 1 < a) :
    IsTangentThrough (A a) line[ℝ, A a, !₂[0, (2 * a - 1) / (a - 1)]] ∧
      (line[ℝ, A a, !₂[0, (2 * a - 1) / (a - 1)]] : Set Plane) =
        {X | X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a)} := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.2 ha.ne'
  have hne : A a ≠ !₂[0, (2 * a - 1) / (a - 1)] := by
    intro h
    have := congrArg (· 0) h
    simp only [A, Fin.isValue, Matrix.cons_val_zero] at this
    linarith
  have ht : IsTangentThrough (A a) line[ℝ, A a, !₂[0, (2 * a - 1) / (a - 1)]] := by
    refine ⟨?_, left_mem_affineSpan_pair ℝ _ _, ?_⟩
    · rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.2 hne)
    · rw [encard_inter_C_eq_one_iff a hne]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
  refine ⟨ht, ?_⟩
  rcases coe_of_isTangentThrough ha ht with h | h
  · -- (0, (2a - 1)/(a - 1)) は x 軸上にないので x 軸ではない
    exfalso
    have hmem : (!₂[0, (2 * a - 1) / (a - 1)] : Plane) ∈
        (line[ℝ, A a, !₂[0, (2 * a - 1) / (a - 1)]] : Set Plane) :=
      right_mem_affineSpan_pair ℝ _ _
    rw [h] at hmem
    simp only [Set.mem_ofPred_eq, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      div_eq_zero_iff, ha1, or_false] at hmem
    linarith
  · exact h

/-- (1) 別解（点と直線の距離）：直線 ℓ₁ の方程式は y = -(2a - 1)/(2a(a - 1)) · (x - 2a)。 -/
theorem part1 (a : ℝ) (ha : 1 < a) (ℓ₁ : AffineSubspace ℝ Plane) (h : IsL1 a ℓ₁) :
    (ℓ₁ : Set Plane) = {X | X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a)} := by
  have hneg : -(2 * a - 1) / (2 * a * (a - 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))
  obtain ⟨ht, m, hm, hother⟩ := h
  rcases coe_of_isTangentThrough ha ht with h0 | h1
  · -- ℓ₁ が x 軸なら，もう1本の接線の傾きは 0 より大きいはずだが負なので矛盾
    exfalso
    have hm0 : m = 0 := hasSlope_unique hm (hasSlope_of_coe (x₀ := 0) (by rw [h0]; simp))
    obtain ⟨hLt, hL⟩ := isTangentThrough_line ha
    have hsL := hasSlope_of_coe hL
    obtain ⟨m', hm', hlt⟩ := hother _ hLt (fun heq ↦ by
      rw [heq] at hsL
      linarith [hasSlope_unique hsL hm])
    linarith [hasSlope_unique hm' hsL]
  · exact h1

end Alt.Distance

namespace Alt.Coordinate

/-- a > 1，a² - a - 1 = 0 のとき，A，B，D(2a/3, 2(a + 2)/3) から等距離 r にある点 O は
(a/2, 0)（AB の中点）で，r = 3a/2。 -/
theorem circumcircle_iff {a : ℝ} (ha : 1 < a) (hq : a ^ 2 - a - 1 = 0) (O : Plane) (r : ℝ) :
    (dist O (A a) = r ∧ dist O (B a) = r ∧ dist O !₂[2 * a / 3, 2 * (a + 2) / 3] = r) ↔
      O = !₂[a / 2, 0] ∧ r = 3 * a / 2 := by
  have ha0 : 0 < a := by linarith
  constructor
  · rintro ⟨hA, hB, hD⟩
    have hr : 0 ≤ r := hA ▸ dist_nonneg
    have eA := dist_sq O (A a)
    have eB := dist_sq O (B a)
    have eD := dist_sq O !₂[2 * a / 3, 2 * (a + 2) / 3]
    rw [hA] at eA
    rw [hB] at eB
    rw [hD] at eD
    simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at eA eB eD
    -- OA = OB より O は AB の垂直二等分線 x = a/2 上
    have hx : O 0 = a / 2 := by
      have : 6 * a * (O 0 - a / 2) = 0 := by linear_combination eA - eB
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    -- OA = OD より y 座標は 0
    have hy : O 1 = 0 := by
      rw [hx] at eA eD
      have : O 1 * (4 * (a + 2) / 3) = 0 := by linear_combination eD - eA - (16 / 9) * hq
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i
      · simpa using hx
      · simpa using hy
    · rw [hx, hy] at eA
      nlinarith
  · rintro ⟨rfl, rfl⟩
    have key : ∀ X : Plane, dist !₂[a / 2, 0] X ^ 2 = (3 * a / 2) ^ 2 →
        dist !₂[a / 2, 0] X = 3 * a / 2 :=
      fun X h ↦ (sq_eq_sq₀ dist_nonneg (by positivity)).1 h
    refine ⟨key _ ?_, key _ ?_, key _ ?_⟩ <;> rw [dist_sq] <;>
      simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · ring
    · ring
    · linear_combination (-16 / 9) * hq

/-- (3) 別解（座標計算）：a = (1 + √5)/2（(2) の答えを代入）のとき，∠ADB = π/2 であり，
△ABD の外接円（3頂点 A，B，D を通る円）の中心は ((1 + √5)/4, 0)，半径は 3(1 + √5)/4。 -/
theorem part3 (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (D : Plane)
    (h : Setting ((1 + √5) / 2) ℓ₁ ℓ₂ D) :
    ∠ (A ((1 + √5) / 2)) D (B ((1 + √5) / 2)) = π / 2 ∧
      ∀ (O : Plane) (r : ℝ),
        (dist O (A ((1 + √5) / 2)) = r ∧ dist O (B ((1 + √5) / 2)) = r ∧ dist O D = r) ↔
          O = !₂[(1 + √5) / 4, 0] ∧ r = 3 * (1 + √5) / 4 := by
  have h1 : 1 < (1 + √5) / 2 := by
    have : 1 < √5 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hq := (quadratic_iff h1).2 rfl
  rw [D_eq_of_quadratic h1 hq h]
  refine ⟨angle_ADB hq, fun O r ↦ ?_⟩
  rw [circumcircle_iff h1 hq, show (1 + √5) / 4 = (1 + √5) / 2 / 2 by ring,
    show 3 * (1 + √5) / 4 = 3 * ((1 + √5) / 2) / 2 by ring]

end Alt.Coordinate

end NyushiMath.Tsukuba.Y2025.General.Problem03
