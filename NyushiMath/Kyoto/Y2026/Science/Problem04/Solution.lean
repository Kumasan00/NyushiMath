module

public import Mathlib

/-!
# 京都大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem04

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 1辺の長さが a の正三角形 ABC（三角形なので a > 0）。 -/
def IsEquilateral (A B C : Plane) (a : ℝ) : Prop :=
  0 < a ∧ dist A B = a ∧ dist B C = a ∧ dist C A = a

/-- 1辺の長さが1の正方形 PQRS：4辺の長さがすべて1で，4つの角がすべて直角。 -/
def IsUnitSquare (P Q R S : Plane) : Prop :=
  dist P Q = 1 ∧ dist Q R = 1 ∧ dist R S = 1 ∧ dist S P = 1 ∧
    ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ ∠ Q R S = π / 2 ∧ ∠ R S P = π / 2

/-- 条件 (∗)：1辺の長さが1の正方形であって，4つの頂点がすべて三角形 ABC の内部または辺上
（凸包）にあるものが存在する。 -/
def Cond (A B C : Plane) : Prop :=
  ∃ P Q R S, IsUnitSquare P Q R S ∧ {P, Q, R, S} ⊆ convexHull ℝ {A, B, C}

/-- 座標による2点間の距離。 -/
theorem dist_eq_sqrt (x y : Plane) : dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- 座標による内積。 -/
theorem inner_eq (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- ∠xyz が直角であることの座標による言い換え。 -/
theorem angle_eq_pi_div_two_iff (x y z : Plane) :
    ∠ x y z = π / 2 ↔ (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    inner_eq]
  simp

/-- √3 について，(√3)² = 3 かつ 3/2 ≤ √3 ≤ 2。 -/
theorem sqrt3_bounds : √3 ^ 2 = 3 ∧ 3 / 2 ≤ √3 ∧ √3 ≤ 2 := by
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  exact ⟨ht, by nlinarith, by nlinarith⟩

/-- 構成：B(0, 0)，C(1 + 2√3/3, 0)，A(1/2 + √3/3, 1 + √3/2) は1辺 1 + 2√3/3 の正三角形。 -/
theorem isEquilateral_example :
    IsEquilateral !₂[1 / 2 + √3 / 3, 1 + √3 / 2] !₂[0, 0] !₂[1 + 2 * √3 / 3, 0]
      (1 + 2 * √3 / 3) := by
  obtain ⟨ht, ht1, ht2⟩ := sqrt3_bounds
  have ha : 0 < 1 + 2 * √3 / 3 := by positivity
  have key : ∀ x : ℝ, x = (1 + 2 * √3 / 3) ^ 2 → √x = 1 + 2 * √3 / 3 := by
    rintro x rfl
    exact Real.sqrt_sq ha.le
  refine ⟨ha, ?_, ?_, ?_⟩ <;> rw [dist_eq_sqrt] <;> refine key _ ?_ <;> simp
  · linear_combination (-1 / 12 : ℝ) * ht
  · ring
  · linear_combination (-1 / 12 : ℝ) * ht

/-- 構成：(√3/3, 0)，(√3/3 + 1, 0)，(√3/3 + 1, 1)，(√3/3, 1) は1辺1の正方形。 -/
theorem isUnitSquare_example :
    IsUnitSquare !₂[√3 / 3, 0] !₂[√3 / 3 + 1, 0] !₂[√3 / 3 + 1, 1] !₂[√3 / 3, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dist_eq_sqrt, angle_eq_pi_div_two_iff]

/-- 構成：上の正方形の頂点は，下の2頂点が辺 BC 上，左上が辺 BA 上，右上が辺 CA 上にあり，
すべて三角形に含まれる。 -/
theorem square_subset_example :
    {!₂[√3 / 3, 0], !₂[√3 / 3 + 1, 0], !₂[√3 / 3 + 1, 1], !₂[√3 / 3, 1]} ⊆
      convexHull ℝ {(!₂[1 / 2 + √3 / 3, 1 + √3 / 2] : Plane), !₂[0, 0], !₂[1 + 2 * √3 / 3, 0]} := by
  obtain ⟨ht, ht1, ht2⟩ := sqrt3_bounds
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine segment_subset_convexHull (x := !₂[0, 0]) (y := !₂[1 + 2 * √3 / 3, 0])
      (by simp) (by simp)
      ⟨√3 - 1, 2 - √3, by linarith, by linarith, by ring, ?_⟩
    ext i; fin_cases i <;> simp
    linear_combination (-2 / 3 : ℝ) * ht
  · refine segment_subset_convexHull (x := !₂[0, 0]) (y := !₂[1 + 2 * √3 / 3, 0])
      (by simp) (by simp)
      ⟨2 - √3, √3 - 1, by linarith, by linarith, by ring, ?_⟩
    ext i; fin_cases i <;> simp
    linear_combination (2 / 3 : ℝ) * ht
  · refine segment_subset_convexHull (x := !₂[1 + 2 * √3 / 3, 0])
      (y := !₂[1 / 2 + √3 / 3, 1 + √3 / 2])
      (by simp) (by simp) ⟨2 * √3 - 3, 4 - 2 * √3, by linarith, by linarith, by ring, ?_⟩
    ext i; fin_cases i <;> simp
    · linear_combination (2 / 3 : ℝ) * ht
    · linear_combination (-1 : ℝ) * ht
  · refine segment_subset_convexHull (x := !₂[0, 0]) (y := !₂[1 / 2 + √3 / 3, 1 + √3 / 2])
      (by simp) (by simp) ⟨2 * √3 - 3, 4 - 2 * √3, by linarith, by linarith, by ring, ?_⟩
    ext i; fin_cases i <;> simp
    · linear_combination (-2 / 3 : ℝ) * ht
    · linear_combination (-1 : ℝ) * ht

/-- 1辺 1 + 2√3/3 の正三角形で条件 (∗) を満たすものがある。 -/
theorem mem_construction :
    1 + 2 * √3 / 3 ∈ {a | ∃ A B C, IsEquilateral A B C a ∧ Cond A B C} :=
  ⟨_, _, _, isEquilateral_example, _, _, _, _, isUnitSquare_example, square_subset_example⟩

/-- 正方形 PQRS は，u = Q - P，v = S - P とおくと，|u| = |v| = 1，u ⊥ v，R = Q + S - P。 -/
theorem square_vertex {P Q R S : Plane} (h : IsUnitSquare P Q R S) :
    ‖Q - P‖ = 1 ∧ ‖S - P‖ = 1 ∧ inner ℝ (Q - P) (S - P) = 0 ∧ R = Q + S - P := by
  obtain ⟨hPQ, -, hRS, hSP, hP, hQ, -, -⟩ := h
  have hu : ‖Q - P‖ = 1 := by rw [← dist_eq_norm, dist_comm, hPQ]
  have hv : ‖S - P‖ = 1 := by rw [← dist_eq_norm, hSP]
  have huv : inner ℝ (Q - P) (S - P) = 0 := by
    rw [real_inner_comm]
    exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hP
  have huw : inner ℝ (P - Q) (R - Q) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hQ
  have hw : inner ℝ (Q - P) (R - Q - (S - P)) = 0 := by
    rw [inner_sub_right, huv, show Q - P = -(P - Q) by abel, inner_neg_left, huw]
    simp
  have key : ‖R - S‖ ^ 2 = ‖Q - P‖ ^ 2 + ‖R - Q - (S - P)‖ ^ 2 := by
    rw [show R - S = (Q - P) + (R - Q - (S - P)) by abel, norm_add_sq_real, hw]
    ring
  rw [← dist_eq_norm, hRS, hu] at key
  have h0 : ‖R - Q - (S - P)‖ = 0 := by nlinarith [norm_nonneg (R - Q - (S - P))]
  refine ⟨hu, hv, huv, ?_⟩
  have := norm_eq_zero.1 h0
  rw [← sub_eq_zero, ← this]
  abel

/-- 正三角形の内部または辺上の点 X は，辺 BC に関して A と同じ側（辺上を含む）にある：
⟨X - B, 2A - B - C⟩ ≥ 0（2A - B - C は BC の中点から A へ向かうベクトルの2倍）。 -/
theorem inner_nonneg_of_mem_convexHull {A B C X : Plane} {a : ℝ} (h : IsEquilateral A B C a)
    (hX : X ∈ convexHull ℝ {A, B, C}) : 0 ≤ inner ℝ (X - B) ((2 : ℝ) • A - B - C) := by
  obtain ⟨-, hAB, hBC, hCA⟩ := h
  have hb : ‖A - B‖ = a := by rw [← dist_eq_norm, hAB]
  have hc : ‖A - C‖ = a := by rw [← dist_eq_norm, dist_comm, hCA]
  have hbc : ‖(A - B) - (A - C)‖ = a := by
    rw [show (A - B) - (A - C) = C - B by abel, ← dist_eq_norm, dist_comm, hBC]
  have hinner : inner ℝ (A - B) (A - C) = a ^ 2 / 2 := by
    have := norm_sub_sq_real (A - B) (A - C)
    rw [hbc, hb, hc] at this
    linarith
  have hw : (2 : ℝ) • A - B - C = (A - B) + (A - C) := by module
  rw [hw]
  change X ∈ {Y : Plane | 0 ≤ inner ℝ (Y - B) ((A - B) + (A - C))}
  refine convexHull_min ?_ ?_ hX
  · intro Y hY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    simp only [Set.mem_ofPred_eq]
    rcases hY with rfl | rfl | rfl
    · rw [inner_add_right, real_inner_self_eq_norm_sq, hb, hinner]
      positivity
    · simp
    · rw [show Y - B = (A - B) - (A - Y) by abel, inner_sub_left, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb, hc,
        real_inner_comm]
      linarith
  · intro x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq] at *
    have : s • x + t • y - B = s • (x - B) + t • (y - B) := by
      rw [smul_sub, smul_sub, show s • x - s • B + (t • y - t • B) = s • x + t • y - (s + t) • B by
        module, hst, one_smul]
    rw [this, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    positivity

/-- 正三角形の内部または辺上の点 X は，3辺それぞれに関して残りの頂点と同じ側にある。 -/
theorem three_nonneg {A B C X : Plane} {a : ℝ} (h : IsEquilateral A B C a)
    (hX : X ∈ convexHull ℝ {A, B, C}) :
    0 ≤ inner ℝ (X - B) ((2 : ℝ) • A - B - C) ∧ 0 ≤ inner ℝ (X - C) ((2 : ℝ) • B - C - A) ∧
      0 ≤ inner ℝ (X - A) ((2 : ℝ) • C - A - B) := by
  obtain ⟨h0, hAB, hBC, hCA⟩ := h
  refine ⟨inner_nonneg_of_mem_convexHull ⟨h0, hAB, hBC, hCA⟩ hX,
    inner_nonneg_of_mem_convexHull (A := B) (B := C) (C := A) ⟨h0, hBC, hCA, hAB⟩ ?_,
    inner_nonneg_of_mem_convexHull (A := C) (B := A) (C := B) ⟨h0, hCA, hAB, hBC⟩ ?_⟩ <;>
  · convert hX using 2
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- 正方形の4頂点 P, P + u, P + v, P + u + v がすべて直線の片側（直線上を含む）にあれば，
頂点 P の直線までの（法線 w 方向の）距離は，正方形のその方向の幅以上：
|⟨u, w⟩| + |⟨v, w⟩| - ⟨u, w⟩ - ⟨v, w⟩ ≤ 2⟨P - B, w⟩。 -/
theorem corner_bound {P u v B w : Plane}
    (h₀ : 0 ≤ inner ℝ (P - B) w) (h₁ : 0 ≤ inner ℝ (P + u - B) w)
    (h₂ : 0 ≤ inner ℝ (P + v - B) w) (h₃ : 0 ≤ inner ℝ (P + u + v - B) w) :
    |inner ℝ u w| + |inner ℝ v w| - inner ℝ u w - inner ℝ v w ≤ 2 * inner ℝ (P - B) w := by
  rw [show P + u - B = (P - B) + u by abel, inner_add_left] at h₁
  rw [show P + v - B = (P - B) + v by abel, inner_add_left] at h₂
  rw [show P + u + v - B = (P - B) + u + v by abel, inner_add_left, inner_add_left] at h₃
  rcases abs_cases (inner ℝ u w) with ⟨hp, _⟩ | ⟨hp, _⟩ <;>
    rcases abs_cases (inner ℝ v w) with ⟨hq, _⟩ | ⟨hq, _⟩ <;> linarith

/-- 正三角形の3辺の内向き法線 w_A = 2A - B - C，w_B，w_C について，|w_A|² = |w_B|² = 3a²，
⟨w_A, w_B⟩ = -3a²/2，w_A + w_B + w_C = 0，および点 P から3辺への（法線方向の）距離の和は
一定値 3a²/2（Viviani の定理）。 -/
theorem gram {A B C P : Plane} {a : ℝ} (h : IsEquilateral A B C a) :
    inner ℝ ((2 : ℝ) • A - B - C) ((2 : ℝ) • A - B - C) = 3 * a ^ 2 ∧
    inner ℝ ((2 : ℝ) • B - C - A) ((2 : ℝ) • B - C - A) = 3 * a ^ 2 ∧
    inner ℝ ((2 : ℝ) • A - B - C) ((2 : ℝ) • B - C - A) = -3 * a ^ 2 / 2 ∧
    ((2 : ℝ) • A - B - C) + ((2 : ℝ) • B - C - A) + ((2 : ℝ) • C - A - B) = 0 ∧
    inner ℝ (P - B) ((2 : ℝ) • A - B - C) + inner ℝ (P - C) ((2 : ℝ) • B - C - A) +
      inner ℝ (P - A) ((2 : ℝ) • C - A - B) = 3 * a ^ 2 / 2 := by
  obtain ⟨-, hAB, hBC, hCA⟩ := h
  set x := B - A
  set y := C - A
  have hx : ‖x‖ = a := by rw [← dist_eq_norm, dist_comm, hAB]
  have hy : ‖y‖ = a := by rw [← dist_eq_norm, hCA]
  have hxy : inner ℝ x y = a ^ 2 / 2 := by
    have := norm_sub_sq_real x y
    rw [show x - y = B - C by simp [x, y], ← dist_eq_norm, hBC, hx, hy] at this
    linarith
  have hA : (2 : ℝ) • A - B - C = -(x + y) := by simp only [x, y]; module
  have hB : (2 : ℝ) • B - C - A = (2 : ℝ) • x - y := by simp only [x, y]; module
  have hC : (2 : ℝ) • C - A - B = (2 : ℝ) • y - x := by simp only [x, y]; module
  have hPB : P - B = (P - A) - x := by simp only [x]; abel
  have hPC : P - C = (P - A) - y := by simp only [y]; abel
  rw [hA, hB, hC, hPB, hPC]
  have hyx : inner ℝ y x = a ^ 2 / 2 := by rw [real_inner_comm]; exact hxy
  have hxx : inner ℝ x x = a ^ 2 := by rw [real_inner_self_eq_norm_sq, hx]
  have hyy : inner ℝ y y = a ^ 2 := by rw [real_inner_self_eq_norm_sq, hy]
  refine ⟨?_, ?_, ?_, by module, ?_⟩ <;>
  · simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxx, hyy, hxy, hyx]
    ring

/-- 平面の正規直交系 u, v による内積の展開（Parseval の等式）。 -/
theorem inner_eq_of_orthonormal {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) (x y : Plane) :
    inner ℝ x y = inner ℝ u x * inner ℝ u y + inner ℝ v x * inner ℝ v y := by
  have hon : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu, hv, huv, real_inner_comm u v]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![u, v]) := by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  have := (OrthonormalBasis.mk hon hsp).sum_inner_mul_inner x y
  simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this
  rw [← this, real_inner_comm u x, real_inner_comm v x]

/-- |p + q| + |p - q| = 2 max(|p|, |q|)。 -/
theorem abs_add_abs_sub (p q : ℝ) : |p + q| + |p - q| = 2 * max |p| |q| := by
  rcases le_total |p| |q| with h | h
  · rw [max_eq_right h]
    rcases abs_cases (p + q) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (p - q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_cases p with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases q with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      linarith
  · rw [max_eq_left h]
    rcases abs_cases (p + q) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (p - q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_cases p with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases q with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      linarith

/-- 正方形の辺と三角形の辺のなす角を θ（0 ≤ θ ≤ π/2）とし，C = r cos θ，S = r sin θ とおくと，
三角形の1辺の長さは C + S + max(C, √3 S) + max(√3 C, S) に比例する。その最小値は
θ = 0, π/6, π/3, π/2 でとる (2 + √3) r（模範解答の cos(π/4 - θ) ≥ cos(π/12) に当たる）。 -/
theorem key_ineq {C S r : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hr : 0 ≤ r) (h : C ^ 2 + S ^ 2 = r ^ 2) :
    (2 + √3) * r ≤ C + S + max C (√3 * S) + max (√3 * C) S := by
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 1 < √3 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rcases le_total (√3 * S) C with h1 | h1
  · -- C ≥ √3 S のとき
    have := le_max_left C (√3 * S)
    have := le_max_left (√3 * C) S
    have hC3 : 3 * S ^ 2 ≤ C ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, ht] at this; exact this
    have hr2 : 2 * S ≤ r := by nlinarith
    have hrC : (2 + √3) * S ≤ r + C := by nlinarith
    suffices (2 + √3) * (r - C) ≤ S by nlinarith
    by_contra hlt
    push Not at hlt
    have hpos : 0 < r + C := by
      rcases eq_or_lt_of_le (add_nonneg hr hC) with h0 | h0
      · nlinarith
      · exact h0
    nlinarith [mul_lt_mul_of_pos_right hlt hpos, mul_le_mul_of_nonneg_left hrC hS]
  · rcases le_total (√3 * C) S with h2 | h2
    · have := le_max_right C (√3 * S)
      have := le_max_right (√3 * C) S
      have hC3 : 3 * C ^ 2 ≤ S ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h2 2
        rw [mul_pow, ht] at this; exact this
      have hr2 : 2 * C ≤ r := by nlinarith
      have hrC : (2 + √3) * C ≤ r + S := by nlinarith
      suffices (2 + √3) * (r - S) ≤ C by nlinarith
      by_contra hlt
      push Not at hlt
      have hpos : 0 < r + S := by
        rcases eq_or_lt_of_le (add_nonneg hr hS) with h0 | h0
        · nlinarith
        · exact h0
      nlinarith [mul_lt_mul_of_pos_right hlt hpos, mul_le_mul_of_nonneg_left hrC hC]
    · have := le_max_right C (√3 * S)
      have := le_max_left (√3 * C) S
      have hcs : √3 * r ^ 2 ≤ 4 * C * S := by
        have e : (√3 * S - C) * (√3 * C - S) = 4 * C * S - √3 * (C ^ 2 + S ^ 2) := by
          linear_combination (C * S) * ht
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
      have hsq : ((2 + √3) * r) ^ 2 ≤ ((1 + √3) * (C + S)) ^ 2 := by nlinarith
      have : (2 + √3) * r ≤ (1 + √3) * (C + S) :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
      nlinarith

/-- 2本の法線 (x₁, y₁)，(x₂, y₂) のなす角が 2π/3 のとき，|x₂| + |x₃| = max(|x₁|, √3 |y₁|)
（x₃ = -x₁ - x₂）。 -/
theorem abs_add_abs_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 < r) (h₁ : x₁ ^ 2 + y₁ ^ 2 = r ^ 2)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 = r ^ 2) (h₁₂ : x₁ * x₂ + y₁ * y₂ = -r ^ 2 / 2) :
    |x₂| + |-x₁ - x₂| = max |x₁| (√3 * |y₁|) := by
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set q := x₁ * y₂ - y₁ * x₂ with hq_def
  have hq : q ^ 2 = 3 / 4 * r ^ 4 := by
    linear_combination (x₂ ^ 2 + y₂ ^ 2) * h₁ + r ^ 2 * h₂ - (x₁ * x₂ + y₁ * y₂ - r ^ 2 / 2) * h₁₂
  have hd : r ^ 2 * (x₁ + 2 * x₂) = -2 * q * y₁ := by
    linear_combination (-(x₁ + 2 * x₂) + x₁) * h₁ + 2 * x₁ * h₁₂
  have hd2 : (x₁ + 2 * x₂) ^ 2 = 3 * y₁ ^ 2 := by
    have : r ^ 4 * (x₁ + 2 * x₂) ^ 2 = r ^ 4 * (3 * y₁ ^ 2) := by
      linear_combination (r ^ 2 * (x₁ + 2 * x₂) - 2 * q * y₁) * hd + 4 * y₁ ^ 2 * hq
    exact mul_left_cancel₀ (by positivity) this
  have habs : |x₁ + 2 * x₂| = √3 * |y₁| := by
    rw [← Real.sqrt_sq_eq_abs, hd2, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
  have e : |x₂| + |-x₁ - x₂| = |-x₁ / 2 + (x₁ + 2 * x₂) / 2| + |-x₁ / 2 - (x₁ + 2 * x₂) / 2| := by
    congr 2 <;> ring
  rw [e, abs_add_abs_sub, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), abs_div, abs_div,
    abs_neg, habs]
  norm_num
  ring_nf

/-- 3辺の法線（長さ r，互いに 2π/3 をなす）の正方形の辺方向 u, v への成分 (xᵢ, yᵢ) について，
Σ(|xᵢ| + |yᵢ|) ≥ (2 + √3) r。 -/
theorem sum_abs_ge {x₁ y₁ x₂ y₂ x₃ y₃ r : ℝ} (hr : 0 < r) (h₁ : x₁ ^ 2 + y₁ ^ 2 = r ^ 2)
    (h₂ : x₂ ^ 2 + y₂ ^ 2 = r ^ 2) (h₁₂ : x₁ * x₂ + y₁ * y₂ = -r ^ 2 / 2)
    (hx : x₁ + x₂ + x₃ = 0) (hy : y₁ + y₂ + y₃ = 0) :
    (2 + √3) * r ≤ |x₁| + |x₂| + |x₃| + (|y₁| + |y₂| + |y₃|) := by
  have hx3 : x₃ = -x₁ - x₂ := by linarith
  have hy3 : y₃ = -y₁ - y₂ := by linarith
  have ex := abs_add_abs_eq hr h₁ h₂ h₁₂
  have ey := abs_add_abs_eq (x₁ := y₁) (y₁ := x₁) (x₂ := y₂) (y₂ := x₂) hr (by linarith)
    (by linarith) (by linarith)
  have := key_ineq (abs_nonneg x₁) (abs_nonneg y₁) hr.le (by rw [sq_abs, sq_abs, h₁])
  rw [hx3, hy3]
  rw [max_comm (√3 * |x₁|)] at this
  linarith

/-- 条件 (∗) を満たす正三角形の1辺の長さは 1 + 2√3/3 以上。 -/
theorem lower_bound {A B C : Plane} {a : ℝ} (hT : IsEquilateral A B C a) (hC : Cond A B C) :
    1 + 2 * √3 / 3 ≤ a := by
  obtain ⟨P, Q, R, S, hsq, hsub⟩ := hC
  obtain ⟨hu, hv, huv, hR⟩ := square_vertex hsq
  obtain ⟨u, rfl⟩ : ∃ u, Q = P + u := ⟨Q - P, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, S = P + v := ⟨S - P, by abel⟩
  simp only [add_sub_cancel_left] at hu hv huv
  have hR' : R = P + u + v := by rw [hR]; abel
  subst hR'
  have hmem : ∀ X ∈ ({P, P + u, P + u + v, P + v} : Set Plane), _ :=
    fun X hX => three_nonneg hT (hsub hX)
  obtain ⟨hP₁, hP₂, hP₃⟩ := hmem P (by simp)
  obtain ⟨hQ₁, hQ₂, hQ₃⟩ := hmem (P + u) (by simp)
  obtain ⟨hR₁, hR₂, hR₃⟩ := hmem (P + u + v) (by simp)
  obtain ⟨hS₁, hS₂, hS₃⟩ := hmem (P + v) (by simp)
  have c₁ := corner_bound hP₁ hQ₁ hS₁ hR₁
  have c₂ := corner_bound hP₂ hQ₂ hS₂ hR₂
  have c₃ := corner_bound hP₃ hQ₃ hS₃ hR₃
  obtain ⟨g₁, g₂, g₁₂, g₀, gP⟩ := gram (P := P) hT
  have su : inner ℝ u ((2 : ℝ) • A - B - C) + inner ℝ u ((2 : ℝ) • B - C - A) +
      inner ℝ u ((2 : ℝ) • C - A - B) = 0 := by
    rw [← inner_add_right, ← inner_add_right, g₀, inner_zero_right]
  have sv : inner ℝ v ((2 : ℝ) • A - B - C) + inner ℝ v ((2 : ℝ) • B - C - A) +
      inner ℝ v ((2 : ℝ) • C - A - B) = 0 := by
    rw [← inner_add_right, ← inner_add_right, g₀, inner_zero_right]
  have pa := inner_eq_of_orthonormal hu hv huv
  rw [pa] at g₁ g₂ g₁₂
  have ha := hT.1
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key := sum_abs_ge (r := √3 * a) (by positivity) (by rw [mul_pow, ht]; linarith)
    (by rw [mul_pow, ht]; linarith) (by rw [mul_pow, ht]; linarith) su sv
  have h3 : (2 * √3 + 3) * a ≤ 3 * a ^ 2 := by nlinarith
  have : 2 * √3 + 3 ≤ 3 * a := by nlinarith
  linarith

/-- 条件 (∗) を満たす正三角形の1辺の長さの最小値は 1 + 2√3/3 である。 -/
theorem main :
    IsLeast {a | ∃ A B C, IsEquilateral A B C a ∧ Cond A B C} (1 + 2 * √3 / 3) :=
  ⟨mem_construction, fun _ ⟨_, _, _, hT, hC⟩ ↦ lower_bound hT hC⟩

end NyushiMath.Kyoto.Y2026.Science.Problem04
