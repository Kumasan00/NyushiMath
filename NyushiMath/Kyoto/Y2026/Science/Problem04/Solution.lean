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
  rcases abs_cases (p + q) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (p - q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases p with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases q with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rcases max_cases |p| |q| with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith

/-- C ≥ √3 S（0 ≤ θ ≤ π/6）のとき，(2 + √3) r ≤ (2 + √3) C + S（等号は θ = 0, π/6）。 -/
theorem key_ineq_of_le {C S r : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hr : 0 ≤ r)
    (h : C ^ 2 + S ^ 2 = r ^ 2) (h1 : √3 * S ≤ C) : (2 + √3) * r ≤ (2 + √3) * C + S := by
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 1 < √3 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hC3 : 3 * S ^ 2 ≤ C ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, ht] at this; exact this
  have hr2 : 2 * S ≤ r := by nlinarith
  have hrC : (2 + √3) * S ≤ r + C := by nlinarith
  suffices (2 + √3) * (r - C) ≤ S by linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < r + C := by
    rcases eq_or_lt_of_le (add_nonneg hr hC) with h0 | h0
    · nlinarith
    · exact h0
  nlinarith [mul_lt_mul_of_pos_right hlt hpos, mul_le_mul_of_nonneg_left hrC hS]

/-- 正方形の辺と三角形の辺のなす角を θ（0 ≤ θ ≤ π/2）とし，C = r cos θ，S = r sin θ とおくと，
三角形の1辺の長さは C + S + max(C, √3 S) + max(√3 C, S) に比例する。その最小値は
θ = 0, π/6, π/3, π/2 でとる (2 + √3) r（模範解答の cos(π/4 - θ) ≥ cos(π/12) に当たる）。 -/
theorem key_ineq {C S r : ℝ} (hC : 0 ≤ C) (hS : 0 ≤ S) (hr : 0 ≤ r) (h : C ^ 2 + S ^ 2 = r ^ 2) :
    (2 + √3) * r ≤ C + S + max C (√3 * S) + max (√3 * C) S := by
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases le_total (√3 * S) C with h1 | h1
  · -- C ≥ √3 S のとき
    have := key_ineq_of_le hC hS hr h h1
    have := le_max_left C (√3 * S)
    have := le_max_left (√3 * C) S
    linarith
  · rcases le_total (√3 * C) S with h2 | h2
    · -- S ≥ √3 C のとき：C と S を入れ替えた場合
      have := key_ineq_of_le hS hC hr (by linarith) h2
      have := le_max_right C (√3 * S)
      have := le_max_right (√3 * C) S
      linarith
    · -- √3 S ≥ C，√3 C ≥ S のとき
      have ht0 : 1 < √3 := by
        rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have := le_max_right C (√3 * S)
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

namespace Alt.SineRule

/-! 各辺に正方形の頂点がある配置に帰着して，正弦定理で1辺の長さを θ の式にする。 -/

/-- 正方形 PQRS の頂点を1つずつずらした QRSP も1辺1の正方形。 -/
theorem isUnitSquare_rotate {P Q R S : Plane} (h : IsUnitSquare P Q R S) :
    IsUnitSquare Q R S P := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨h₂, h₃, h₄, h₁, h₆, h₇, h₈, h₅⟩

/-- 正方形 PQRS を Q，S を通る対角線で折り返した RQPS も1辺1の正方形。 -/
theorem isUnitSquare_reverse {P Q R S : Plane} (h : IsUnitSquare P Q R S) :
    IsUnitSquare R Q P S := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  refine ⟨by rwa [dist_comm], by rwa [dist_comm], by rwa [dist_comm], by rwa [dist_comm],
    by rwa [angle_comm], by rwa [angle_comm], by rwa [angle_comm], by rwa [angle_comm]⟩

/-- 正方形 PQRS の頂点 Q で，‖P - Q‖ = ‖R - Q‖ = 1，⟨P - Q, R - Q⟩ = 0，S = P + (R - Q)。 -/
theorem square_vertex_Q {P Q R S : Plane} (h : IsUnitSquare P Q R S) :
    ‖P - Q‖ = 1 ∧ ‖R - Q‖ = 1 ∧ inner ℝ (P - Q) (R - Q) = 0 ∧ S = P + (R - Q) := by
  obtain ⟨hv, hu, huv, hS⟩ := square_vertex (isUnitSquare_rotate h)
  refine ⟨hu, hv, by rw [real_inner_comm]; exact huv, ?_⟩
  rw [hS]; abel

/-- 線分 AB 上の点 X は，0 ≤ t ≤ 1 として X = A + t(B - A) と表せる。 -/
theorem eq_add_smul_of_mem_segment {A B X : Plane} (h : X ∈ segment ℝ A B) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = A + t • (B - A) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, rfl⟩

/-- 正三角形 ABC の辺のベクトル B - A，C - A について，⟨B - A, B - A⟩ = ⟨C - A, C - A⟩ = a²，
⟨B - A, C - A⟩ = a²/2。 -/
theorem inner_sides {A B C : Plane} {a : ℝ} (hT : IsEquilateral A B C a) :
    inner ℝ (B - A) (B - A) = a ^ 2 ∧ inner ℝ (C - A) (C - A) = a ^ 2 ∧
      inner ℝ (B - A) (C - A) = a ^ 2 / 2 := by
  obtain ⟨-, hAB, hBC, hCA⟩ := hT
  have hx : ‖B - A‖ = a := by rw [← dist_eq_norm, dist_comm, hAB]
  have hy : ‖C - A‖ = a := by rw [← dist_eq_norm, hCA]
  have hxy : ‖(B - A) - (C - A)‖ = a := by
    rw [show (B - A) - (C - A) = B - C by abel, ← dist_eq_norm, hBC]
  have := norm_sub_sq_real (B - A) (C - A)
  rw [hxy, hx, hy] at this
  exact ⟨by rw [real_inner_self_eq_norm_sq, hx], by rw [real_inner_self_eq_norm_sq, hy],
    by linarith⟩

/-- 平面のベクトル z が2辺 BC，CA の内向き法線 2A - B - C，2B - C - A の両方に直交すれば z = 0。 -/
theorem eq_zero_of_inner_eq_zero {A B C z : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (h₁ : inner ℝ z ((2 : ℝ) • A - B - C) = 0) (h₂ : inner ℝ z ((2 : ℝ) • B - C - A) = 0) :
    z = 0 := by
  obtain ⟨g₁, g₂, g₁₂, -, -⟩ := gram (P := A) hT
  have ha := hT.1
  set u := (2 : ℝ) • A - B - C
  set v := (2 : ℝ) • B - C - A
  rw [inner_eq] at h₁ h₂ g₁ g₂ g₁₂
  have hdet : (u 0 * v 1 - u 1 * v 0) ^ 2 = 27 / 4 * a ^ 4 := by
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * g₁ + 3 * a ^ 2 * g₂ -
      (u 0 * v 0 + u 1 * v 1 - 3 * a ^ 2 / 2) * g₁₂
  have hne : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro h
    rw [h] at hdet
    have : 0 < a ^ 4 := by positivity
    linarith
  have hz₀ : z 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h₁ - u 1 * h₂
  have hz₁ : z 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination -v 0 * h₁ + u 0 * h₂
  ext i
  fin_cases i
  · simpa using (mul_eq_zero.1 hz₀).resolve_right hne
  · simpa using (mul_eq_zero.1 hz₁).resolve_right hne

/-- 重心座標：H = 3a²/2 とし，点 Y から3辺への（法線方向の）距離 f₁ = ⟨Y - B, 2A - B - C⟩，
f₂ = ⟨Y - C, 2B - C - A⟩，f₃ = ⟨Y - A, 2C - A - B⟩ を使うと Y = (f₁/H) A + (f₂/H) B + (f₃/H) C。 -/
theorem eq_barycentric {A B C : Plane} {a : ℝ} (hT : IsEquilateral A B C a) (Y : Plane) :
    Y = (inner ℝ (Y - B) ((2 : ℝ) • A - B - C) / (3 * a ^ 2 / 2)) • A +
      (inner ℝ (Y - C) ((2 : ℝ) • B - C - A) / (3 * a ^ 2 / 2)) • B +
      (inner ℝ (Y - A) ((2 : ℝ) • C - A - B) / (3 * a ^ 2 / 2)) • C := by
  have ha := hT.1
  have hH : (3 * a ^ 2 / 2 : ℝ) ≠ 0 := by positivity
  obtain ⟨hxx, hyy, hxy⟩ := inner_sides hT
  have hyx : inner ℝ (C - A) (B - A) = a ^ 2 / 2 := by rw [real_inner_comm]; exact hxy
  obtain ⟨-, -, -, -, gY⟩ := gram (P := Y) hT
  set f₁ := inner ℝ (Y - B) ((2 : ℝ) • A - B - C)
  set f₂ := inner ℝ (Y - C) ((2 : ℝ) • B - C - A)
  set f₃ := inner ℝ (Y - A) ((2 : ℝ) • C - A - B)
  set H := (3 * a ^ 2 / 2 : ℝ)
  -- 3頂点の重み付き和 Z を A + (f₂/H)(B - A) + (f₃/H)(C - A) の形に書く（f₁ + f₂ + f₃ = H）
  have eZ : (f₁ / H) • A + (f₂ / H) • B + (f₃ / H) • C =
      A + (f₂ / H) • (B - A) + (f₃ / H) • (C - A) := by
    have : f₁ / H = 1 - f₂ / H - f₃ / H := by field_simp; linarith
    rw [this]; module
  have eA : (2 : ℝ) • A - B - C = -((B - A) + (C - A)) := by module
  have eB : (2 : ℝ) • B - C - A = (2 : ℝ) • (B - A) - (C - A) := by module
  have i₁ : inner ℝ (B - A) ((2 : ℝ) • A - B - C) = -H := by
    rw [eA, inner_neg_right, inner_add_right, hxx, hxy]; ring
  have i₂ : inner ℝ (C - A) ((2 : ℝ) • A - B - C) = -H := by
    rw [eA, inner_neg_right, inner_add_right, hyx, hyy]; ring
  have i₃ : inner ℝ (B - A) ((2 : ℝ) • B - C - A) = H := by
    rw [eB, inner_sub_right, real_inner_smul_right, hxx, hxy]; ring
  have i₄ : inner ℝ (C - A) ((2 : ℝ) • B - C - A) = 0 := by
    rw [eB, inner_sub_right, real_inner_smul_right, hyx, hyy]; ring
  rw [eZ, ← sub_eq_zero]
  refine eq_zero_of_inner_eq_zero hT ?_ ?_
  · have e : Y - (A + (f₂ / H) • (B - A) + (f₃ / H) • (C - A)) =
        (Y - B) + (1 - f₂ / H) • (B - A) - (f₃ / H) • (C - A) := by module
    rw [e, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, i₁, i₂]
    have : inner ℝ (Y - B) ((2 : ℝ) • A - B - C) = H - f₂ - f₃ := by
      change f₁ = _; linarith
    rw [this]
    field_simp
    ring
  · have e : Y - (A + (f₂ / H) • (B - A) + (f₃ / H) • (C - A)) =
        (Y - C) - (f₂ / H) • (B - A) + (1 - f₃ / H) • (C - A) := by module
    rw [e, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, i₃, i₄,
      show inner ℝ (Y - C) ((2 : ℝ) • B - C - A) = f₂ from rfl]
    field_simp
    ring

/-- 重み λ₁，λ₂，λ₃ ≥ 0（和1）による3点 A，B，C の重み付き和は三角形 ABC の内部または辺上にある。 -/
theorem mem_convexHull_of_weights {A B C : Plane} {l₁ l₂ l₃ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (h₃ : 0 ≤ l₃) (h : l₁ + l₂ + l₃ = 1) :
    l₁ • A + l₂ • B + l₃ • C ∈ convexHull ℝ {A, B, C} := by
  have := (convex_convexHull ℝ ({A, B, C} : Set Plane)).sum_mem (t := Finset.univ)
    (w := ![l₁, l₂, l₃]) (z := ![A, B, C]) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three] using this
  · intro i _; fin_cases i <;> simp [h₁, h₂, h₃]
  · simp [Fin.sum_univ_three, h]
  · intro i _
    fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

/-- 帰着：条件 (∗) を満たす1辺 a の正三角形があれば，1辺が a 以下の正三角形と，その内部または辺上に
4頂点がある1辺1の正方形で，三角形のどの辺にも正方形の頂点があるものがとれる（正方形の頂点のない辺は，
重心に向けて平行移動して小さい正三角形を作り直せる）。ここでは3辺を同時に，正方形の頂点に当たるまで
平行移動する：辺 BC，CA，AB への（法線方向の）距離の4頂点での最小値を m₁，m₂，m₃，3辺への距離の和
（一定値）を H = 3a²/2 とすると，新しい三角形は元の三角形を k = 1 - (m₁ + m₂ + m₃)/H 倍に縮めて
平行移動したもの。 -/
theorem exists_vertex_on_each_side {A B C : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hC : Cond A B C) :
    ∃ A' B' C' a', a' ≤ a ∧ IsEquilateral A' B' C' a' ∧ ∃ P Q R S, IsUnitSquare P Q R S ∧
      {P, Q, R, S} ⊆ convexHull ℝ {A', B', C'} ∧
      (∃ X ∈ ({P, Q, R, S} : Set Plane), X ∈ segment ℝ A' B') ∧
      (∃ X ∈ ({P, Q, R, S} : Set Plane), X ∈ segment ℝ B' C') ∧
      (∃ X ∈ ({P, Q, R, S} : Set Plane), X ∈ segment ℝ C' A') := by
  obtain ⟨P, Q, R, S, hsq, hsub⟩ := hC
  have ha := hT.1
  have hH : (0 : ℝ) < 3 * a ^ 2 / 2 := by positivity
  set H := (3 * a ^ 2 / 2 : ℝ) with hH_def
  set V : Set Plane := {P, Q, R, S} with hV
  have hfin : V.Finite := by simp [V]
  have hne : V.Nonempty := ⟨P, by simp [V]⟩
  -- 各辺への距離の最小値と，それをとる頂点
  obtain ⟨X₁, hX₁, hm₁⟩ := Set.exists_min_image V
    (fun X ↦ inner ℝ (X - B) ((2 : ℝ) • A - B - C)) hfin hne
  obtain ⟨X₂, hX₂, hm₂⟩ := Set.exists_min_image V
    (fun X ↦ inner ℝ (X - C) ((2 : ℝ) • B - C - A)) hfin hne
  obtain ⟨X₃, hX₃, hm₃⟩ := Set.exists_min_image V
    (fun X ↦ inner ℝ (X - A) ((2 : ℝ) • C - A - B)) hfin hne
  set m₁ := inner ℝ (X₁ - B) ((2 : ℝ) • A - B - C)
  set m₂ := inner ℝ (X₂ - C) ((2 : ℝ) • B - C - A)
  set m₃ := inner ℝ (X₃ - A) ((2 : ℝ) • C - A - B)
  have hm₁0 : 0 ≤ m₁ := (three_nonneg hT (hsub hX₁)).1
  have hm₂0 : 0 ≤ m₂ := (three_nonneg hT (hsub hX₂)).2.1
  have hm₃0 : 0 ≤ m₃ := (three_nonneg hT (hsub hX₃)).2.2
  -- m₁ + m₂ + m₃ < H（等号なら P = Q になってしまう）
  have hvi : ∀ X : Plane, inner ℝ (X - B) ((2 : ℝ) • A - B - C) +
      inner ℝ (X - C) ((2 : ℝ) • B - C - A) + inner ℝ (X - A) ((2 : ℝ) • C - A - B) = H :=
    fun X ↦ (gram (P := X) hT).2.2.2.2
  have hP : P ∈ V := by simp [V]
  have hQ : Q ∈ V := by simp [V]
  have hlt : m₁ + m₂ + m₃ < H := by
    rcases (show m₁ + m₂ + m₃ ≤ H by
      linarith [hvi P, hm₁ P hP, hm₂ P hP, hm₃ P hP]).lt_or_eq with h | h
    · exact h
    exfalso
    have e₁ : inner ℝ (P - Q) ((2 : ℝ) • A - B - C) = 0 := by
      rw [show P - Q = (P - B) - (Q - B) by abel, inner_sub_left]
      linarith [hvi P, hm₁ P hP, hm₂ P hP, hm₃ P hP, hvi Q, hm₁ Q hQ, hm₂ Q hQ, hm₃ Q hQ]
    have e₂ : inner ℝ (P - Q) ((2 : ℝ) • B - C - A) = 0 := by
      rw [show P - Q = (P - C) - (Q - C) by abel, inner_sub_left]
      linarith [hvi P, hm₁ P hP, hm₂ P hP, hm₃ P hP, hvi Q, hm₁ Q hQ, hm₂ Q hQ, hm₃ Q hQ]
    have := hsq.1
    rw [sub_eq_zero.1 (eq_zero_of_inner_eq_zero hT e₁ e₂), dist_self] at this
    exact zero_ne_one this
  -- 縮小率 k と平行移動 D
  set k := 1 - (m₁ + m₂ + m₃) / H with hk_def
  have hk : 0 < k := by
    rw [hk_def, sub_pos, div_lt_one hH]; exact hlt
  have hk1 : k ≤ 1 := by
    rw [hk_def]; linarith [div_nonneg (by linarith : 0 ≤ m₁ + m₂ + m₃) hH.le]
  set D := (m₁ / H) • A + (m₂ / H) • B + (m₃ / H) • C
  -- 各頂点 X は新しい三角形の3頂点の重み (fᵢ(X) - mᵢ)/(kH) による重み付き和
  have key : ∀ X ∈ V, X = ((inner ℝ (X - B) ((2 : ℝ) • A - B - C) - m₁) / (k * H)) • (k • A + D) +
      ((inner ℝ (X - C) ((2 : ℝ) • B - C - A) - m₂) / (k * H)) • (k • B + D) +
      ((inner ℝ (X - A) ((2 : ℝ) • C - A - B) - m₃) / (k * H)) • (k • C + D) := by
    intro X _
    have hX := eq_barycentric hT X
    have hv := hvi X
    set f₁ := inner ℝ (X - B) ((2 : ℝ) • A - B - C)
    set f₂ := inner ℝ (X - C) ((2 : ℝ) • B - C - A)
    set f₃ := inner ℝ (X - A) ((2 : ℝ) • C - A - B)
    conv_lhs => rw [hX]
    simp only [D]
    have hf : f₁ = H - f₂ - f₃ := by linarith
    have hH0 : H ≠ 0 := hH.ne'
    have hHm : H - (m₁ + m₂ + m₃) ≠ 0 := by linarith
    match_scalars <;> rw [← hH_def, hk_def, hf] <;> field_simp <;> ring
  -- 重みは 0 以上で，和は 1
  have hkH : k * H = H - (m₁ + m₂ + m₃) := by rw [hk_def]; field_simp
  have hkH0 : 0 < k * H := by positivity
  have hw : ∀ X ∈ V, 0 ≤ (inner ℝ (X - B) ((2 : ℝ) • A - B - C) - m₁) / (k * H) ∧
      0 ≤ (inner ℝ (X - C) ((2 : ℝ) • B - C - A) - m₂) / (k * H) ∧
      0 ≤ (inner ℝ (X - A) ((2 : ℝ) • C - A - B) - m₃) / (k * H) ∧
      (inner ℝ (X - B) ((2 : ℝ) • A - B - C) - m₁) / (k * H) +
        (inner ℝ (X - C) ((2 : ℝ) • B - C - A) - m₂) / (k * H) +
        (inner ℝ (X - A) ((2 : ℝ) • C - A - B) - m₃) / (k * H) = 1 := by
    intro X hX
    refine ⟨div_nonneg (by linarith [hm₁ X hX]) hkH0.le,
      div_nonneg (by linarith [hm₂ X hX]) hkH0.le, div_nonneg (by linarith [hm₃ X hX]) hkH0.le, ?_⟩
    rw [← add_div, ← add_div, div_eq_one_iff_eq hkH0.ne', hkH]
    linarith [hvi X]
  have hA'B' : dist (k • A + D) (k • B + D) = k * a := by
    rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg hk.le, hT.2.1]
  have hB'C' : dist (k • B + D) (k • C + D) = k * a := by
    rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg hk.le, hT.2.2.1]
  have hC'A' : dist (k • C + D) (k • A + D) = k * a := by
    rw [dist_add_right, dist_smul₀, Real.norm_of_nonneg hk.le, hT.2.2.2]
  refine ⟨k • A + D, k • B + D, k • C + D, k * a, mul_le_of_le_one_left ha.le hk1,
    ⟨mul_pos hk ha, hA'B', hB'C', hC'A'⟩, P, Q, R, S, hsq, ?_, ⟨X₃, hX₃, ?_⟩, ⟨X₁, hX₁, ?_⟩,
    ⟨X₂, hX₂, ?_⟩⟩
  · intro X hX
    obtain ⟨h₁, h₂, h₃, h⟩ := hw X hX
    rw [key X hX]
    exact mem_convexHull_of_weights h₁ h₂ h₃ h
  · -- 距離 m₃ をとる頂点 X₃ は辺 A'B' 上
    obtain ⟨h₁, h₂, -, h⟩ := hw X₃ hX₃
    have z : (inner ℝ (X₃ - A) ((2 : ℝ) • C - A - B) - m₃) / (k * H) = 0 := by
      rw [show inner ℝ (X₃ - A) ((2 : ℝ) • C - A - B) = m₃ from rfl, sub_self, zero_div]
    rw [z, add_zero] at h
    have e := key X₃ hX₃
    rw [z, zero_smul, add_zero] at e
    exact ⟨_, _, h₁, h₂, h, e.symm⟩
  · -- 距離 m₁ をとる頂点 X₁ は辺 B'C' 上
    obtain ⟨-, h₂, h₃, h⟩ := hw X₁ hX₁
    have z : (inner ℝ (X₁ - B) ((2 : ℝ) • A - B - C) - m₁) / (k * H) = 0 := by
      rw [show inner ℝ (X₁ - B) ((2 : ℝ) • A - B - C) = m₁ from rfl, sub_self, zero_div]
    rw [z, zero_add] at h
    have e := key X₁ hX₁
    rw [z, zero_smul, zero_add] at e
    exact ⟨_, _, h₂, h₃, h, e.symm⟩
  · -- 距離 m₂ をとる頂点 X₂ は辺 C'A' 上
    obtain ⟨h₁, -, h₃, h⟩ := hw X₂ hX₂
    have z : (inner ℝ (X₂ - C) ((2 : ℝ) • B - C - A) - m₂) / (k * H) = 0 := by
      rw [show inner ℝ (X₂ - C) ((2 : ℝ) • B - C - A) = m₂ from rfl, sub_self, zero_div]
    rw [z, add_zero, add_comm] at h
    have e := key X₂ hX₂
    rw [z, zero_smul, add_zero, add_comm] at e
    exact ⟨_, _, h₃, h₁, h, e.symm⟩

/-- 正三角形 ABC の頂点を1つずつずらした BCA も1辺 a の正三角形。 -/
theorem isEquilateral_rotate {A B C : Plane} {a : ℝ} (hT : IsEquilateral A B C a) :
    IsEquilateral B C A a := by
  obtain ⟨h0, hAB, hBC, hCA⟩ := hT
  exact ⟨h0, hBC, hCA, hAB⟩

/-- 三角形 BCA の内部または辺上の点全体は，三角形 ABC のものと同じ。 -/
theorem convexHull_rotate (A B C : Plane) :
    convexHull ℝ {B, C, A} = convexHull ℝ ({A, B, C} : Set Plane) := by
  congr 1
  ext X
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- 辺 BC 上の点 X について，BC の内向き法線 2A - B - C との内積は ⟨X - B, 2A - B - C⟩ = 0。 -/
theorem inner_eq_zero_of_mem_segment {A B C X : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hX : X ∈ segment ℝ B C) : inner ℝ (X - B) ((2 : ℝ) • A - B - C) = 0 := by
  obtain ⟨-, hAB, -, hCA⟩ := hT
  have hb : ‖A - B‖ = a := by rw [← dist_eq_norm, hAB]
  have hc : ‖A - C‖ = a := by rw [← dist_eq_norm, dist_comm, hCA]
  obtain ⟨r, -, -, hXr⟩ := eq_add_smul_of_mem_segment hX
  rw [show X - B = r • ((A - B) - (A - C)) by rw [hXr]; module,
    show (2 : ℝ) • A - B - C = (A - B) + (A - C) by module, real_inner_smul_left,
    inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hb, hc, real_inner_comm (A - B) (A - C)]
  ring

/-- 正方形の頂点 X は，三角形の2辺 BC，CA の上に同時にはない（そうなら X = C で，X から出る正方形の
直交する2辺 XY，XZ が角 C（π/3）の中に収まってしまう）。ここでは X の隣の頂点を Y，Z とし，2辺 BC，CA の
内向き法線の XY，XZ 方向の成分で示す。 -/
theorem not_mem_two_sides {A B C X Y Z : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hY : Y ∈ convexHull ℝ {A, B, C}) (hZ : Z ∈ convexHull ℝ {A, B, C}) (hy : ‖Y - X‖ = 1)
    (hz : ‖Z - X‖ = 1) (hyz : inner ℝ (Y - X) (Z - X) = 0) (h₁ : X ∈ segment ℝ B C)
    (h₂ : X ∈ segment ℝ C A) : False := by
  have ha := hT.1
  have e₁ := inner_eq_zero_of_mem_segment hT h₁
  have e₂ := inner_eq_zero_of_mem_segment (isEquilateral_rotate hT) h₂
  obtain ⟨hY₁, hY₂, -⟩ := three_nonneg hT hY
  obtain ⟨hZ₁, hZ₂, -⟩ := three_nonneg hT hZ
  obtain ⟨-, -, g, -⟩ := gram (P := X) hT
  have pa := inner_eq_of_orthonormal hy hz hyz ((2 : ℝ) • A - B - C) ((2 : ℝ) • B - C - A)
  have k : ∀ W V : Plane, ∀ w : Plane, inner ℝ (W - V) w = inner ℝ (W - X) w + inner ℝ (X - V) w :=
    fun W V w ↦ by rw [← inner_add_left]; congr 1; abel
  rw [k Y B, e₁, add_zero] at hY₁
  rw [k Z B, e₁, add_zero] at hZ₁
  rw [k Y C, e₂, add_zero] at hY₂
  rw [k Z C, e₂, add_zero] at hZ₂
  rw [g] at pa
  nlinarith [mul_nonneg hY₁ hY₂, mul_nonneg hZ₁ hZ₂, mul_pos ha ha]

/-- 正方形の4頂点がすべて三角形の内部または辺上にあれば，どの頂点も三角形の2辺の上に同時にはない。 -/
theorem vertex_not_mem_two_sides {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hsub : {P, Q, R, S} ⊆ convexHull ℝ {A, B, C}) :
    ∀ X ∈ ({P, Q, R, S} : Set Plane), ¬ (X ∈ segment ℝ A B ∧ X ∈ segment ℝ B C) ∧
      ¬ (X ∈ segment ℝ B C ∧ X ∈ segment ℝ C A) ∧ ¬ (X ∈ segment ℝ C A ∧ X ∈ segment ℝ A B) := by
  -- 各頂点 X について，隣の頂点 Y，Z が ‖Y - X‖ = ‖Z - X‖ = 1，⟨Y - X, Z - X⟩ = 0 を満たす
  have hnb : ∀ X ∈ ({P, Q, R, S} : Set Plane), ∃ Y ∈ ({P, Q, R, S} : Set Plane),
      ∃ Z ∈ ({P, Q, R, S} : Set Plane),
        ‖Y - X‖ = 1 ∧ ‖Z - X‖ = 1 ∧ inner ℝ (Y - X) (Z - X) = 0 := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · obtain ⟨h₁, h₂, h₃, -⟩ := square_vertex hsq
      exact ⟨_, by simp, _, by simp, h₁, h₂, h₃⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := square_vertex (isUnitSquare_rotate hsq)
      exact ⟨_, by simp, _, by simp, h₁, h₂, h₃⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := square_vertex (isUnitSquare_rotate (isUnitSquare_rotate hsq))
      exact ⟨_, by simp, _, by simp, h₁, h₂, h₃⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ :=
        square_vertex (isUnitSquare_rotate (isUnitSquare_rotate (isUnitSquare_rotate hsq)))
      exact ⟨_, by simp, _, by simp, h₁, h₂, h₃⟩
  intro X hX
  obtain ⟨Y, hY, Z, hZ, hy, hz, hyz⟩ := hnb X hX
  have hY' := hsub hY
  have hZ' := hsub hZ
  have hT₁ := isEquilateral_rotate hT
  have hT₂ := isEquilateral_rotate hT₁
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ not_mem_two_sides hT hY' hZ' hy hz hyz h₁ h₂,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [← convexHull_rotate, ← convexHull_rotate] at hY' hZ'
    exact not_mem_two_sides hT₂ hY' hZ' hy hz hyz h₁ h₂
  · rw [← convexHull_rotate] at hY' hZ'
    exact not_mem_two_sides hT₁ hY' hZ' hy hz hyz h₁ h₂

/-- 直角の頂点 Q が三角形のある辺の上にあり，隣の頂点 P，R が残りの2辺の上に1つずつあれば，
三角形と正方形の頂点の名前を付け替えて，Q が辺 AB 上，P が辺 CA 上，R が辺 BC 上にあるようにできる。 -/
theorem config_of_middle {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hS : S ∈ convexHull ℝ {A, B, C})
    (h : (Q ∈ segment ℝ A B ∧ ((P ∈ segment ℝ C A ∧ R ∈ segment ℝ B C) ∨
        (R ∈ segment ℝ C A ∧ P ∈ segment ℝ B C))) ∨
      (Q ∈ segment ℝ B C ∧ ((P ∈ segment ℝ A B ∧ R ∈ segment ℝ C A) ∨
        (R ∈ segment ℝ A B ∧ P ∈ segment ℝ C A))) ∨
      (Q ∈ segment ℝ C A ∧ ((P ∈ segment ℝ B C ∧ R ∈ segment ℝ A B) ∨
        (R ∈ segment ℝ B C ∧ P ∈ segment ℝ A B)))) :
    ∃ A' B' C' P' Q' R' S', IsEquilateral A' B' C' a ∧ IsUnitSquare P' Q' R' S' ∧
      S' ∈ convexHull ℝ {A', B', C'} ∧ Q' ∈ segment ℝ A' B' ∧ P' ∈ segment ℝ C' A' ∧
      R' ∈ segment ℝ B' C' := by
  have hT₁ := isEquilateral_rotate hT
  have hT₂ := isEquilateral_rotate hT₁
  have hS₁ : S ∈ convexHull ℝ {B, C, A} := by rwa [convexHull_rotate]
  have hS₂ : S ∈ convexHull ℝ {C, A, B} := by rwa [convexHull_rotate, convexHull_rotate]
  have hsq' := isUnitSquare_reverse hsq
  rcases h with ⟨hQ, ⟨hP, hR⟩ | ⟨hR, hP⟩⟩ | ⟨hQ, ⟨hP, hR⟩ | ⟨hR, hP⟩⟩ | ⟨hQ, ⟨hP, hR⟩ | ⟨hR, hP⟩⟩
  · exact ⟨A, B, C, P, Q, R, S, hT, hsq, hS, hQ, hP, hR⟩
  · exact ⟨A, B, C, R, Q, P, S, hT, hsq', hS, hQ, hR, hP⟩
  · exact ⟨B, C, A, P, Q, R, S, hT₁, hsq, hS₁, hQ, hP, hR⟩
  · exact ⟨B, C, A, R, Q, P, S, hT₁, hsq', hS₁, hQ, hR, hP⟩
  · exact ⟨C, A, B, P, Q, R, S, hT₂, hsq, hS₂, hQ, hP, hR⟩
  · exact ⟨C, A, B, R, Q, P, S, hT₂, hsq', hS₂, hQ, hR, hP⟩

/-- 帰着：各辺にある正方形の頂点は互いに異なる3つの頂点で，そのうち1つで直角をなす。名前を
付け替えて，直角の頂点 Q が辺 AB 上，P が辺 CA 上，R が辺 BC 上にあり，残りの頂点 S が三角形の内部
または辺上にあるようにできる。 -/
theorem exists_right_angle_on_sides {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hsub : {P, Q, R, S} ⊆ convexHull ℝ {A, B, C})
    (hAB : ∃ X ∈ ({P, Q, R, S} : Set Plane), X ∈ segment ℝ A B)
    (hBC : ∃ X ∈ ({P, Q, R, S} : Set Plane), X ∈ segment ℝ B C)
    (hCA : ∃ X ∈ ({P, Q, R, S} : Set Plane), X ∈ segment ℝ C A) :
    ∃ A' B' C' P' Q' R' S', IsEquilateral A' B' C' a ∧ IsUnitSquare P' Q' R' S' ∧
      S' ∈ convexHull ℝ {A', B', C'} ∧ Q' ∈ segment ℝ A' B' ∧ P' ∈ segment ℝ C' A' ∧
      R' ∈ segment ℝ B' C' := by
  have hv := vertex_not_mem_two_sides hT hsq hsub
  have hsq₁ := isUnitSquare_rotate hsq
  have hsq₂ := isUnitSquare_rotate hsq₁
  have hsq₃ := isUnitSquare_rotate hsq₂
  have hP : P ∈ convexHull ℝ {A, B, C} := hsub (by simp)
  have hQ : Q ∈ convexHull ℝ {A, B, C} := hsub (by simp)
  have hR : R ∈ convexHull ℝ {A, B, C} := hsub (by simp)
  have hS : S ∈ convexHull ℝ {A, B, C} := hsub (by simp)
  obtain ⟨X₁, hX₁, h₁⟩ := hAB
  obtain ⟨X₂, hX₂, h₂⟩ := hBC
  obtain ⟨X₃, hX₃, h₃⟩ := hCA
  -- 3つの頂点 X₁，X₂，X₃ は互いに異なるので，残りの1つの頂点の向かいが直角の頂点になる
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX₁ hX₂ hX₃
  rcases hX₁ with rfl | rfl | rfl | rfl <;> rcases hX₂ with rfl | rfl | rfl | rfl <;>
    rcases hX₃ with rfl | rfl | rfl | rfl <;>
    first
    | exact ((hv _ (by simp)).1 ⟨h₁, h₂⟩).elim
    | exact ((hv _ (by simp)).2.1 ⟨h₂, h₃⟩).elim
    | exact ((hv _ (by simp)).2.2 ⟨h₃, h₁⟩).elim
    | (refine config_of_middle hT hsq hS ?_
       solve_by_elim (maxDepth := 10) only [Or.inl, Or.inr, And.intro, h₁, h₂, h₃])
    | (refine config_of_middle hT hsq₁ hP ?_
       solve_by_elim (maxDepth := 10) only [Or.inl, Or.inr, And.intro, h₁, h₂, h₃])
    | (refine config_of_middle hT hsq₂ hQ ?_
       solve_by_elim (maxDepth := 10) only [Or.inl, Or.inr, And.intro, h₁, h₂, h₃])
    | (refine config_of_middle hT hsq₃ hR ?_
       solve_by_elim (maxDepth := 10) only [Or.inl, Or.inr, And.intro, h₁, h₂, h₃])

/-- Q を通り正方形の辺 QP，QR の向きに座標軸をとる。AB の向きの成分を d₁ = ⟨P - Q, B - A⟩，
d₂ = ⟨R - Q, B - A⟩ とおくと，d₁ ≤ 0 ≤ d₂，d₁² + d₂² = a² で，辺 AB の内向き法線 2C - A - B の成分は
(√3 d₂, -√3 d₁)。 -/
theorem components {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hQ : Q ∈ segment ℝ A B) (hP : P ∈ segment ℝ C A)
    (hR : R ∈ segment ℝ B C) :
    inner ℝ (P - Q) (B - A) ≤ 0 ∧ 0 ≤ inner ℝ (R - Q) (B - A) ∧
      inner ℝ (P - Q) (B - A) ^ 2 + inner ℝ (R - Q) (B - A) ^ 2 = a ^ 2 ∧
      inner ℝ (P - Q) ((2 : ℝ) • C - A - B) = √3 * inner ℝ (R - Q) (B - A) ∧
      inner ℝ (R - Q) ((2 : ℝ) • C - A - B) = -(√3 * inner ℝ (P - Q) (B - A)) := by
  have ha := hT.1
  obtain ⟨hxx, hyy, hxy⟩ := inner_sides hT
  have hyx : inner ℝ (C - A) (B - A) = a ^ 2 / 2 := by rw [real_inner_comm]; exact hxy
  obtain ⟨hu, hv, huv, -⟩ := square_vertex_Q hsq
  obtain ⟨t, -, -, hQt⟩ := eq_add_smul_of_mem_segment hQ
  rw [segment_symm] at hP
  obtain ⟨s, hs0, hs1, hPs⟩ := eq_add_smul_of_mem_segment hP
  obtain ⟨r, hr0, hr1, hRr⟩ := eq_add_smul_of_mem_segment hR
  have eu : P - Q = s • (C - A) - t • (B - A) := by rw [hPs, hQt]; abel
  have ev : R - Q = (1 - t - r) • (B - A) + r • (C - A) := by
    rw [hRr, hQt]; module
  have eN : (2 : ℝ) • C - A - B = (2 : ℝ) • (C - A) - (B - A) := by module
  set x := B - A with hx
  set y := C - A with hy
  -- 成分を s，t，r で表す
  have hd₁ : inner ℝ (P - Q) x = s * a ^ 2 / 2 - t * a ^ 2 := by
    rw [eu]; simp only [inner_sub_left, real_inner_smul_left, hxx, hyx]; ring
  have hd₂ : inner ℝ (R - Q) x = a ^ 2 - r * a ^ 2 / 2 - t * a ^ 2 := by
    rw [ev]; simp only [inner_add_left, real_inner_smul_left, hxx, hyx]; ring
  have hp : inner ℝ (P - Q) ((2 : ℝ) • C - A - B) = 3 / 2 * s * a ^ 2 := by
    rw [eu, eN]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxx,
      hyy, hxy, hyx]
    ring
  have hq : inner ℝ (R - Q) ((2 : ℝ) • C - A - B) = 3 / 2 * r * a ^ 2 := by
    rw [ev, eN]
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxx,
      hyy, hxy, hyx]
    ring
  -- Parseval の等式
  have pa := inner_eq_of_orthonormal hu hv huv
  have e₁ := pa x x
  have e₂ := pa ((2 : ℝ) • C - A - B) ((2 : ℝ) • C - A - B)
  have e₃ := pa x ((2 : ℝ) • C - A - B)
  have hNN : inner ℝ ((2 : ℝ) • C - A - B) ((2 : ℝ) • C - A - B) = 3 * a ^ 2 := by
    rw [eN]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxx,
      hyy, hxy, hyx]
    ring
  have hxN : inner ℝ x ((2 : ℝ) • C - A - B) = 0 := by
    rw [eN]
    simp only [inner_sub_right, real_inner_smul_right, hxx, hxy]
    ring
  rw [hxx] at e₁
  rw [hNN] at e₂
  rw [hxN] at e₃
  set d₁ := inner ℝ (P - Q) x
  set d₂ := inner ℝ (R - Q) x
  set p := inner ℝ (P - Q) ((2 : ℝ) • C - A - B)
  set q := inner ℝ (R - Q) ((2 : ℝ) • C - A - B)
  have E₁ : d₁ ^ 2 + d₂ ^ 2 = a ^ 2 := by linear_combination -e₁
  have E₂ : p ^ 2 + q ^ 2 = 3 * a ^ 2 := by linear_combination -e₂
  have E₃ : d₁ * p + d₂ * q = 0 := by linear_combination -e₃
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have h12 : d₁ ≤ d₂ := by rw [hd₁, hd₂]; nlinarith
  have ha2 : 0 < a ^ 2 := by positivity
  -- 符号：d₁ ≤ 0 ≤ d₂
  have hd₁0 : d₁ ≤ 0 := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ p * d₁ := mul_nonneg hp0 h.le
    have h2 : 0 ≤ q * d₂ := mul_nonneg hq0 (by linarith)
    have hpd : p * d₁ = 0 := by linarith
    have hqd : q * d₂ = 0 := by linarith
    have hp' : p = 0 := (mul_eq_zero.1 hpd).resolve_right h.ne'
    have hq' : q = 0 := (mul_eq_zero.1 hqd).resolve_right (by linarith)
    rw [hp', hq'] at E₂
    linarith
  have hd₂0 : 0 ≤ d₂ := by
    by_contra h
    push Not at h
    have h1 : p * d₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)
    have h2 : q * d₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq0 h.le
    have hpd : p * d₁ = 0 := by linarith
    have hqd : q * d₂ = 0 := by linarith
    have hp' : p = 0 := (mul_eq_zero.1 hpd).resolve_right (by linarith)
    have hq' : q = 0 := (mul_eq_zero.1 hqd).resolve_right h.ne
    rw [hp', hq'] at E₂
    linarith
  -- k = p d₂ - q d₁ について k² = 3a⁴，k ≥ 0 より k = √3 a²
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hk2 : (p * d₂ - q * d₁) ^ 2 = (√3 * a ^ 2) ^ 2 := by
    rw [mul_pow, ht]
    linear_combination (d₁ ^ 2 + d₂ ^ 2) * E₂ + 3 * a ^ 2 * E₁ - (p * d₁ + q * d₂) * E₃
  have hk0 : 0 ≤ p * d₂ - q * d₁ := by
    nlinarith [mul_nonneg hp0 hd₂0, mul_nonneg hq0 (neg_nonneg.2 hd₁0)]
  have hk := (pow_left_inj₀ hk0 (by positivity) two_ne_zero).1 hk2
  refine ⟨hd₁0, hd₂0, E₁, ?_, ?_⟩
  · have : (p - √3 * d₂) * a ^ 2 = 0 := by
      linear_combination -p * E₁ + d₂ * hk + d₁ * E₃
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ha2.ne')
  · have : (q + √3 * d₁) * a ^ 2 = 0 := by
      linear_combination -q * E₁ - d₁ * hk + d₂ * E₃
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_right ha2.ne')

/-- 直角の頂点 Q は三角形の頂点 A，B と異なる（Q = A なら d₁ ≥ 0，Q = B なら d₂ ≤ 0 となり，
P = Q または R = Q になってしまう）。 -/
theorem ne_of_config {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hQ : Q ∈ segment ℝ A B) (hP : P ∈ segment ℝ C A)
    (hR : R ∈ segment ℝ B C) : Q ≠ A ∧ Q ≠ B := by
  have ha := hT.1
  obtain ⟨hxx, -, hxy⟩ := inner_sides hT
  have hyx : inner ℝ (C - A) (B - A) = a ^ 2 / 2 := by rw [real_inner_comm]; exact hxy
  obtain ⟨hd₁0, hd₂0, -⟩ := components hT hsq hQ hP hR
  obtain ⟨hu, hv, -⟩ := square_vertex_Q hsq
  rw [segment_symm] at hP
  obtain ⟨s, hs0, -, hPs⟩ := eq_add_smul_of_mem_segment hP
  obtain ⟨r, hr0, -, hRr⟩ := eq_add_smul_of_mem_segment hR
  constructor
  · rintro rfl
    have hd : inner ℝ (P - Q) (B - Q) = s * a ^ 2 / 2 := by
      rw [show P - Q = s • (C - Q) by rw [hPs]; module]
      simp only [real_inner_smul_left, hyx]; ring
    have hs : s = 0 := by
      have h2 : s * a ^ 2 = 0 := by nlinarith [mul_nonneg hs0 (sq_nonneg a)]
      exact (mul_eq_zero.1 h2).resolve_right (by positivity)
    rw [hPs, hs, zero_smul, add_zero, sub_self, norm_zero] at hu
    exact zero_ne_one hu
  · rintro rfl
    have hd : inner ℝ (R - Q) (Q - A) = -(r * a ^ 2 / 2) := by
      rw [show R - Q = r • ((C - A) - (Q - A)) by rw [hRr]; module]
      simp only [real_inner_smul_left, inner_sub_left, hxx, hyx]; ring
    have hr : r = 0 := by
      have h2 : r * a ^ 2 = 0 := by nlinarith [mul_nonneg hr0 (sq_nonneg a)]
      exact (mul_eq_zero.1 h2).resolve_right (by positivity)
    rw [hRr, hr, zero_smul, add_zero, sub_self, norm_zero] at hv
    exact zero_ne_one hv

/-- θ = ∠AQP とおくと，cos θ = -d₁/a，sin θ = d₂/a。また cos ∠BQR = d₂/a。 -/
theorem cos_sin_angle {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hQ : Q ∈ segment ℝ A B) (hP : P ∈ segment ℝ C A)
    (hR : R ∈ segment ℝ B C) :
    cos (∠ A Q P) = -inner ℝ (P - Q) (B - A) / a ∧ sin (∠ A Q P) = inner ℝ (R - Q) (B - A) / a ∧
      cos (∠ B Q R) = inner ℝ (R - Q) (B - A) / a := by
  have ha := hT.1
  obtain ⟨hQA, hQB⟩ := ne_of_config hT hsq hQ hP hR
  obtain ⟨hd₁0, hd₂0, hd, -⟩ := components hT hsq hQ hP hR
  obtain ⟨hu, hv, -⟩ := square_vertex_Q hsq
  obtain ⟨t, ht0, ht1, hQt⟩ := eq_add_smul_of_mem_segment hQ
  have hx : ‖B - A‖ = a := by rw [← dist_eq_norm, dist_comm, hT.2.1]
  have ht0' : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hQt, ← h, zero_smul, add_zero]) hQA
  have ht1' : 0 < 1 - t := by
    rcases ht1.lt_or_eq with h | h
    · linarith
    · exact absurd (by rw [hQt, h, one_smul]; abel) hQB
  have hcos : cos (∠ A Q P) = -inner ℝ (P - Q) (B - A) / a := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      show A - Q = t • (-(B - A)) by rw [hQt]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ ht0', InnerProductGeometry.cos_angle,
      norm_neg, hx, hu, inner_neg_left, real_inner_comm]
    ring
  refine ⟨hcos, ?_, ?_⟩
  · have h0 : 0 ≤ sin (∠ A Q P) := InnerProductGeometry.sin_angle_nonneg _ _
    have h1 := sin_sq_add_cos_sq (∠ A Q P)
    rw [hcos] at h1
    refine (pow_left_inj₀ h0 (by positivity) two_ne_zero).1 ?_
    field_simp at h1 ⊢
    linarith
  · rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      show B - Q = (1 - t) • (B - A) by rw [hQt]; module,
      InnerProductGeometry.angle_smul_left_of_pos _ _ ht1', InnerProductGeometry.cos_angle,
      hx, hv, real_inner_comm]
    ring

/-- Q における角の関係：∠AQP + ∠PQR + ∠RQB = π で ∠PQR = π/2 だから，∠BQR = π/2 - θ。 -/
theorem angle_BQR {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hQ : Q ∈ segment ℝ A B) (hP : P ∈ segment ℝ C A)
    (hR : R ∈ segment ℝ B C) : ∠ B Q R = π / 2 - ∠ A Q P := by
  have ha := hT.1
  obtain ⟨hd₁0, -⟩ := components hT hsq hQ hP hR
  obtain ⟨hc, hs, hc'⟩ := cos_sin_angle hT hsq hQ hP hR
  have hle : ∠ A Q P ≤ π / 2 := by
    by_contra h
    push Not at h
    have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [angle_le_pi A Q P, pi_pos])
    rw [hc] at this
    have : 0 ≤ -inner ℝ (P - Q) (B - A) / a := div_nonneg (by linarith) ha.le
    linarith
  refine Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
    ⟨by linarith, by linarith [angle_nonneg A Q P, pi_pos]⟩ ?_
  rw [hc', Real.cos_pi_div_two_sub, hs]

/-- θ の範囲：S が辺 CA，BC に関して三角形の側にあることから π/6 ≤ θ ≤ π/3。 -/
theorem angle_range {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hS : S ∈ convexHull ℝ {A, B, C}) (hQ : Q ∈ segment ℝ A B)
    (hP : P ∈ segment ℝ C A) (hR : R ∈ segment ℝ B C) : π / 6 ≤ ∠ A Q P ∧ ∠ A Q P ≤ π / 3 := by
  have ha := hT.1
  obtain ⟨hxx, hyy, hxy⟩ := inner_sides hT
  have hyx : inner ℝ (C - A) (B - A) = a ^ 2 / 2 := by rw [real_inner_comm]; exact hxy
  obtain ⟨-, -, -, hp, hq⟩ := components hT hsq hQ hP hR
  obtain ⟨hc, hs, -⟩ := cos_sin_angle hT hsq hQ hP hR
  obtain ⟨-, -, -, hSPR⟩ := square_vertex_Q hsq
  obtain ⟨h₁, h₂, -⟩ := three_nonneg hT hS
  rw [segment_symm] at hP
  obtain ⟨s, -, -, hPs⟩ := eq_add_smul_of_mem_segment hP
  obtain ⟨r, -, -, hRr⟩ := eq_add_smul_of_mem_segment hR
  have eSC : S - C = (s - 1) • (C - A) + (R - Q) := by rw [hSPR, hPs]; module
  have eSB : S - B = r • ((C - A) - (B - A)) + (P - Q) := by rw [hSPR, hRr]; module
  have eB : (2 : ℝ) • B - C - A = (1 / 2 : ℝ) • ((3 : ℝ) • (B - A) - ((2 : ℝ) • C - A - B)) := by
    module
  have eA : (2 : ℝ) • A - B - C =
      (1 / 2 : ℝ) • (-((3 : ℝ) • (B - A)) - ((2 : ℝ) • C - A - B)) := by
    module
  have eN : (2 : ℝ) • C - A - B = (2 : ℝ) • (C - A) - (B - A) := by module
  rw [eSC, eB] at h₂
  rw [eSB, eA] at h₁
  set x := B - A with hx
  set y := C - A with hy
  set N := (2 : ℝ) • C - A - B with hN
  -- S は辺 CA に関して B の側にある：⟨R - Q, 2B - C - A⟩ ≥ 0
  have hCA : 0 ≤ 3 * inner ℝ (R - Q) x - inner ℝ (R - Q) N := by
    have e0 : inner ℝ ((s - 1) • y) ((1 / 2 : ℝ) • ((3 : ℝ) • x - N)) = 0 := by
      rw [eN]
      simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hyy, hyx]
      ring
    rw [inner_add_left, e0, zero_add, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right] at h₂
    linarith
  -- S は辺 BC に関して A の側にある：⟨P - Q, 2A - B - C⟩ ≥ 0
  have hBC : 0 ≤ -3 * inner ℝ (P - Q) x - inner ℝ (P - Q) N := by
    have e0 : inner ℝ (r • (y - x)) ((1 / 2 : ℝ) • (-((3 : ℝ) • x) - N)) = 0 := by
      rw [eN]
      simp only [inner_neg_right, inner_sub_right, inner_sub_left, real_inner_smul_left,
        real_inner_smul_right, hxx, hyy, hxy, hyx]
      ring
    rw [inner_add_left, e0, zero_add, real_inner_smul_right, inner_sub_right, inner_neg_right,
      real_inner_smul_right] at h₁
    linarith
  rw [hp] at hBC
  rw [hq] at hCA
  -- cos θ，sin θ で書き直す
  have hc' : inner ℝ (P - Q) x = -(a * cos (∠ A Q P)) := by
    rw [hc]; field_simp
  have hs' : inner ℝ (R - Q) x = a * sin (∠ A Q P) := by
    rw [hs]; field_simp
  rw [hc', hs'] at hBC hCA
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < √3 := by positivity
  set θ := ∠ A Q P
  have hθ0 : 0 ≤ θ := angle_nonneg _ _ _
  have hθπ : θ ≤ π := angle_le_pi _ _ _
  have hsc := sin_sq_add_cos_sq θ
  have hsin0 : 0 ≤ sin θ := InnerProductGeometry.sin_angle_nonneg _ _
  -- √3 sin θ ≥ cos θ，√3 cos θ ≥ sin θ
  have k₁ : cos θ ≤ √3 * sin θ := by
    have e : a * (√3 * (√3 * sin θ - cos θ)) = 3 * (a * sin θ) - √3 * (a * cos θ) := by
      linear_combination a * sin θ * ht
    have h : 0 ≤ a * (√3 * (√3 * sin θ - cos θ)) := by rw [e]; linarith
    have := (mul_nonneg_iff_of_pos_left ht0).1 ((mul_nonneg_iff_of_pos_left ha).1 h)
    linarith
  have k₂ : sin θ ≤ √3 * cos θ := by
    have e : a * (√3 * (√3 * cos θ - sin θ)) = 3 * (a * cos θ) - √3 * (a * sin θ) := by
      linear_combination a * cos θ * ht
    have h : 0 ≤ a * (√3 * (√3 * cos θ - sin θ)) := by rw [e]; linarith
    have := (mul_nonneg_iff_of_pos_left ht0).1 ((mul_nonneg_iff_of_pos_left ha).1 h)
    linarith
  have hcos0 : 0 ≤ cos θ := by nlinarith
  constructor
  · -- θ < π/6 なら cos θ > √3/2，sin θ < 1/2 となり √3 sin θ < cos θ
    by_contra h
    push Not at h
    have hc6 := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos]) h
    rw [Real.cos_pi_div_six] at hc6
    have hc2 : (√3 / 2) ^ 2 < cos θ ^ 2 := pow_lt_pow_left₀ hc6 (by positivity) two_ne_zero
    have hs2 : sin θ < 1 / 2 := by
      by_contra h'
      push Not at h'
      have := pow_le_pow_left₀ (by norm_num) h' 2
      have e3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, ht]; norm_num
      norm_num at this
      linarith
    nlinarith [mul_pos ht0 (sub_pos.2 hs2)]
  · -- θ > π/3 なら cos θ < 1/2，sin θ > √3/2 となり √3 cos θ < sin θ
    by_contra h
    push Not at h
    have hc3 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hθπ h
    rw [Real.cos_pi_div_three] at hc3
    have hc2 : cos θ ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hc3 hcos0 two_ne_zero
    have hs2 : √3 / 2 < sin θ := by
      by_contra h'
      push Not at h'
      have := pow_le_pow_left₀ hsin0 h' 2
      have e3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, ht]; norm_num
      norm_num at hc2
      linarith
    nlinarith [mul_pos ht0 (sub_pos.2 hc3)]

/-- 辺 AB 上の点 X（X ≠ A）と辺 CA 上の点 Y（Y ≠ A）について ∠XAY = ∠BAC = π/3。 -/
theorem angle_eq_pi_div_three {A B C X Y : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hX : X ∈ segment ℝ A B) (hXA : X ≠ A) (hY : Y ∈ segment ℝ C A) (hYA : Y ≠ A) :
    ∠ X A Y = π / 3 := by
  have ha := hT.1
  obtain ⟨-, -, hxy⟩ := inner_sides hT
  obtain ⟨t, ht0, -, hXt⟩ := eq_add_smul_of_mem_segment hX
  rw [segment_symm] at hY
  obtain ⟨s, hs0, -, hYs⟩ := eq_add_smul_of_mem_segment hY
  have ht : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hXt, ← h, zero_smul, add_zero]) hXA
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hYs, ← h, zero_smul, add_zero]) hYA
  have hx : ‖B - A‖ = a := by rw [← dist_eq_norm, dist_comm, hT.2.1]
  have hy : ‖C - A‖ = a := by rw [← dist_eq_norm, hT.2.2.2]
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    show X - A = t • (B - A) by rw [hXt]; abel, show Y - A = s • (C - A) by rw [hYs]; abel,
    InnerProductGeometry.angle_smul_left_of_pos _ _ ht,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs]
  refine Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_
  rw [InnerProductGeometry.cos_angle, hx, hy, hxy, Real.cos_pi_div_three]
  field_simp

/-- △APQ に正弦定理を使う：∠QAP = π/3，∠APQ = 2π/3 - θ，PQ = 1 だから AQ = sin(2π/3 - θ)/sin(π/3)。 -/
theorem dist_eq_sin_div_sin {A B C P Q : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hQ : Q ∈ segment ℝ A B) (hQA : Q ≠ A) (hP : P ∈ segment ℝ C A) (hPA : P ≠ A)
    (hPQ : dist P Q = 1) : dist A Q = sin (2 * π / 3 - ∠ A Q P) / sin (π / 3) := by
  have hθA := angle_eq_pi_div_three hT hQ hQA hP hPA
  -- 三角形の内角の和：∠QAP + ∠APQ + ∠PQA = π
  have hsum := angle_add_angle_add_angle_eq_pi (p₁ := Q) (p₂ := A) P hQA.symm
  -- 正弦定理：sin ∠APQ · PQ = sin ∠QAP · QA
  have hsine := sin_angle_mul_dist_eq_sin_angle_mul_dist A P Q
  rw [hPQ, mul_one, hθA] at hsine
  rw [angle_comm P Q A, hθA] at hsum
  have h3 : sin (π / 3) ≠ 0 := by rw [sin_pi_div_three]; positivity
  rw [dist_comm, eq_div_iff h3, show 2 * π / 3 - ∠ A Q P = ∠ A P Q by linarith, hsine, mul_comm]

/-- 1辺の長さ：AB = AQ + BQ に正弦定理の結果を代入し，和積の公式で
AB = (4/√3) sin(5π/12) cos(π/4 - θ)。 -/
theorem side_eq {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hS : S ∈ convexHull ℝ {A, B, C}) (hQ : Q ∈ segment ℝ A B)
    (hP : P ∈ segment ℝ C A) (hR : R ∈ segment ℝ B C) :
    a = 4 / √3 * sin (5 * π / 12) * cos (π / 4 - ∠ A Q P) := by
  have ha := hT.1
  obtain ⟨hQA, hQB⟩ := ne_of_config hT hsq hQ hP hR
  obtain ⟨h6, h3⟩ := angle_range hT hsq hS hQ hP hR
  have hB := angle_BQR hT hsq hQ hP hR
  -- θ ≥ π/6 > 0 だから P ≠ A，θ ≤ π/3 < π/2 だから R ≠ B
  have hPA : P ≠ A := by
    intro h
    rw [h, angle_self_of_ne hQA.symm] at h6
    linarith [pi_pos]
  have hRB : R ≠ B := by
    intro h
    rw [h, angle_self_of_ne hQB.symm] at hB
    linarith [pi_pos]
  have hAQ := dist_eq_sin_div_sin hT hQ hQA hP hPA hsq.1
  have hT' : IsEquilateral B A C a :=
    ⟨ha, by rw [dist_comm]; exact hT.2.1, by rw [dist_comm]; exact hT.2.2.2,
      by rw [dist_comm]; exact hT.2.2.1⟩
  have hBQ := dist_eq_sin_div_sin hT' (by rwa [segment_symm]) hQB
    (by rwa [segment_symm] : R ∈ segment ℝ C B) hRB (by rw [dist_comm]; exact hsq.2.1)
  rw [hB] at hBQ
  have e : a = dist A Q + dist B Q := by
    rw [dist_comm B Q, dist_add_dist_of_mem_segment hQ, hT.2.1]
  have e1 : (2 * π / 3 - ∠ A Q P + (2 * π / 3 - (π / 2 - ∠ A Q P))) / 2 = 5 * π / 12 := by ring
  have e2 : (2 * π / 3 - ∠ A Q P - (2 * π / 3 - (π / 2 - ∠ A Q P))) / 2 = π / 4 - ∠ A Q P := by
    ring
  have ht0 : 0 < √3 := by positivity
  rw [e, hAQ, hBQ, ← add_div, Real.sin_add_sin, e1, e2, sin_pi_div_three]
  field_simp
  ring

/-- π/6 ≤ θ ≤ π/3 より cos(π/4 - θ) ≥ cos(π/12) だから，AB ≥ (4/√3) sin(5π/12) cos(π/12)
= 1 + 2√3/3。 -/
theorem le_side {A B C P Q R S : Plane} {a : ℝ} (hT : IsEquilateral A B C a)
    (hsq : IsUnitSquare P Q R S) (hS : S ∈ convexHull ℝ {A, B, C}) (hQ : Q ∈ segment ℝ A B)
    (hP : P ∈ segment ℝ C A) (hR : R ∈ segment ℝ B C) : 1 + 2 * √3 / 3 ≤ a := by
  have h := side_eq hT hsq hS hQ hP hR
  obtain ⟨h6, h3⟩ := angle_range hT hsq hS hQ hP hR
  set θ := ∠ A Q P
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < √3 := by positivity
  have hsin : sin (5 * π / 12) = cos (π / 12) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; ring
  have hcos : cos (π / 12) ≤ cos (π / 4 - θ) := by
    rw [← Real.cos_abs (π / 4 - θ)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    rw [abs_le]; constructor <;> linarith
  have hc2 : cos (π / 12) ^ 2 = (2 + √3) / 4 := by
    rw [Real.cos_sq, show 2 * (π / 12) = π / 6 by ring, Real.cos_pi_div_six]; ring
  have hc0 : 0 < cos (π / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hle : 4 / √3 * cos (π / 12) * cos (π / 12) ≤ 4 / √3 * cos (π / 12) * cos (π / 4 - θ) :=
    mul_le_mul_of_nonneg_left hcos (by positivity)
  have e : 4 / √3 * cos (π / 12) * cos (π / 12) = 1 + 2 * √3 / 3 := by
    rw [mul_assoc, ← sq, hc2]
    field_simp
    linear_combination (-2 : ℝ) * ht
  rw [h, hsin]
  linarith

/-- 条件 (∗) を満たす正三角形の1辺の長さは 1 + 2√3/3 以上。 -/
theorem lower_bound {A B C : Plane} {a : ℝ} (hT : IsEquilateral A B C a) (hC : Cond A B C) :
    1 + 2 * √3 / 3 ≤ a := by
  obtain ⟨A', B', C', a', ha', hT', P, Q, R, S, hsq, hsub, hAB, hBC, hCA⟩ :=
    exists_vertex_on_each_side hT hC
  obtain ⟨A'', B'', C'', P', Q', R', S', hT'', hsq', hS, hQ, hP, hR⟩ :=
    exists_right_angle_on_sides hT' hsq hsub hAB hBC hCA
  exact (le_side hT'' hsq' hS hQ hP hR).trans ha'

/-- 別解（正弦定理）：条件 (∗) を満たす正三角形の1辺の長さの最小値は 1 + 2√3/3 である。 -/
theorem main :
    IsLeast {a | ∃ A B C, IsEquilateral A B C a ∧ Cond A B C} (1 + 2 * √3 / 3) :=
  ⟨mem_construction, fun _ ⟨_, _, _, hT, hC⟩ ↦ lower_bound hT hC⟩

end Alt.SineRule

end NyushiMath.Kyoto.Y2026.Science.Problem04
