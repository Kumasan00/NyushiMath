module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Trigonometric

/-!
# 早稲田大学 2025年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Commerce/Problem02/README.md)

点 P₁，P₂，P₃，… を `P : ℕ → Plane` の `P 1`，`P 2`，`P 3`，… で表す（`P 0` は使わない）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Commerce.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 直線 y = ax + b。 -/
def ℓ (a b : ℝ) : AffineSubspace ℝ Plane where
  carrier := {p | p 1 = a * p 0 + b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] at *
    rw [h₁, h₂, h₃]
    ring

/-- 直線 y = ax + b は点 (0, b) を通る（空でない）。 -/
instance (a b : ℝ) : Nonempty (ℓ a b) :=
  ⟨!₂[0, b], show (!₂[0, b] : Plane) 1 = a * (!₂[0, b] : Plane) 0 + b by simp⟩

/-- x 軸（直線 y = 0）。 -/
abbrev xAxis : AffineSubspace ℝ Plane := ℓ 0 0

/-- 点 P₁，P₂，P₃，… の条件：すべての正の奇数 n に対して P_n と P_{n+1} は x 軸に関して対称な位置に
あり，すべての正の偶数 n に対して P_n と P_{n+1} は直線 y = ax + b に関して対称な位置にある
（P_n が対称軸上にあるときは P_{n+1} = P_n）。 -/
def IsSeq (a b : ℝ) (P : ℕ → Plane) : Prop :=
  (∀ n, 0 < n → Odd n → P (n + 1) = EuclideanGeometry.reflection xAxis (P n)) ∧
    ∀ n, 0 < n → Even n → P (n + 1) = EuclideanGeometry.reflection (ℓ a b) (P n)

/-- 点 (s, t) と (u, v) は，中点が直線 y = ax + b 上にあり，2点を結ぶ線分がこの直線に垂直なら，
この直線に関して対称。 -/
theorem reflection_ℓ_eq {a b s t u v : ℝ} (hmid : (t + v) / 2 = a * ((s + u) / 2) + b)
    (hperp : (s - u) + a * (t - v) = 0) :
    EuclideanGeometry.reflection (ℓ a b) !₂[s, t] = !₂[u, v] := by
  have hM : (!₂[(s + u) / 2, (t + v) / 2] : Plane) ∈ ℓ a b := by
    change (!₂[(s + u) / 2, (t + v) / 2] : Plane) 1 =
      a * (!₂[(s + u) / 2, (t + v) / 2] : Plane) 0 + b
    simpa using hmid
  have hv : (!₂[(s - u) / 2, (t - v) / 2] : Plane) ∈ (ℓ a b).directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := (AffineSubspace.mem_direction_iff_eq_vsub ⟨_, hM⟩ w).1 hw
    have hp' : p 1 = a * p 0 + b := hp
    have hq' : q 1 = a * q 0 + b := hq
    rw [NyushiMath.inner_eq_fin_two]
    simp only [vsub_eq_sub, PiLp.sub_apply, hp', hq', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (p 0 - q 0) / 2 * hperp
  have h := EuclideanGeometry.reflection_orthogonal_vadd hM hv
  have e₁ : (!₂[(s - u) / 2, (t - v) / 2] : Plane) +ᵥ (!₂[(s + u) / 2, (t + v) / 2] : Plane) =
      !₂[s, t] := by
    rw [vadd_eq_add, NyushiMath.vec_add_fin_two, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  have e₂ : -(!₂[(s - u) / 2, (t - v) / 2] : Plane) +ᵥ (!₂[(s + u) / 2, (t + v) / 2] : Plane) =
      !₂[u, v] := by
    rw [vadd_eq_add, neg_add_eq_sub, NyushiMath.vec_sub_fin_two, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  rwa [e₁, e₂] at h

/-- n が奇数で P_n(s, t) のとき，P_{n+1}(s, -t)（x 軸に関して対称）。 -/
theorem IsSeq.odd_step {a b s t : ℝ} {P : ℕ → Plane} (hP : IsSeq a b P) {n : ℕ} (hn : Odd n)
    (h : P n = !₂[s, t]) : P (n + 1) = !₂[s, -t] := by
  rw [hP.1 n hn.pos hn, h]
  exact reflection_ℓ_eq (by ring) (by ring)

/-- n が偶数で P_n(s, t) のとき，直線 y = ax + b に関して (s, t) と対称な点 (u, v) が P_{n+1}。 -/
theorem IsSeq.even_step {a b s t u v : ℝ} {P : ℕ → Plane} (hP : IsSeq a b P) {n : ℕ} (hn : 0 < n)
    (hn' : Even n) (h : P n = !₂[s, t]) (hmid : (t + v) / 2 = a * ((s + u) / 2) + b)
    (hperp : (s - u) + a * (t - v) = 0) : P (n + 1) = !₂[u, v] := by
  rw [hP.2 n hn hn', h]
  exact reflection_ℓ_eq hmid hperp

/-- (1) の数列では P_{2k+1}(0, 2k)（k についての帰納法。P_{2k+2}(0, -2k)，P_{2k+3}(0, 2k + 2)）。 -/
theorem odd_eq_of_isSeq_zero_one {P : ℕ → Plane} (hP : IsSeq 0 1 P) (h₁ : P 1 = !₂[0, 0]) (k : ℕ) :
    P (2 * k + 1) = !₂[0, 2 * (k : ℝ)] := by
  induction k with
  | zero => simpa using h₁
  | succ k ih =>
    have h₂ := hP.odd_step ⟨k, rfl⟩ ih
    exact hP.even_step (by lia) ⟨k + 1, by ring⟩ h₂ (by push_cast; ring) (by ring)

/-- (1) a = 0，b = 1，P₁(0, 0) であるとき，P₂₀₂₅ の座標は (0, 2024)。 -/
theorem part1 {P : ℕ → Plane} (hP : IsSeq 0 1 P) (h₁ : P 1 = !₂[0, 0]) :
    P 2025 = !₂[0, 2024] := by
  have h := odd_eq_of_isSeq_zero_one hP h₁ 1012
  norm_num at h
  exact h

/-- (2) の数列で，n が奇数で P_n(2, 1) なら，P_{n+1}(2, -1)，P_{n+2}(-1, 2)，P_{n+3}(-1, -2)，
P_{n+4}(-2, -1)，P_{n+5}(-2, 1)，P_{n+6}(1, -2)，P_{n+7}(1, 2) となり，P_{n+8}(2, 1) に戻る。 -/
theorem add_eight_of_isSeq_one_zero {P : ℕ → Plane} (hP : IsSeq 1 0 P) {n : ℕ} (hn : Odd n)
    (h : P n = !₂[2, 1]) : P (n + 8) = !₂[2, 1] := by
  have h₂ : P (n + 1) = !₂[2, -1] := hP.odd_step hn h
  have h₃ : P (n + 2) = !₂[-1, 2] :=
    hP.even_step (by lia) (by grind) h₂ (by norm_num) (by norm_num)
  have h₄ : P (n + 3) = !₂[-1, -2] := hP.odd_step (by grind) h₃
  have h₅ : P (n + 4) = !₂[-2, -1] :=
    hP.even_step (by lia) (by grind) h₄ (by norm_num) (by norm_num)
  have h₆ : P (n + 5) = !₂[-2, - -1] := hP.odd_step (by grind) h₅
  have h₇ : P (n + 6) = !₂[1, -2] :=
    hP.even_step (by lia) (by grind) h₆ (by norm_num) (by norm_num)
  have h₈ : P (n + 7) = !₂[1, - -2] := hP.odd_step (by grind) h₇
  exact hP.even_step (by lia) (by grind) h₈ (by norm_num) (by norm_num)

/-- (2) a = 1，b = 0，P₁(2, 1) であるとき，P₂₀₂₅ の座標は (2, 1)。 -/
theorem part2 {P : ℕ → Plane} (hP : IsSeq 1 0 P) (h₁ : P 1 = !₂[2, 1]) :
    P 2025 = !₂[2, 1] := by
  -- 8 つごとに繰り返し，2025 = 8·253 + 1
  have h (k : ℕ) : P (8 * k + 1) = !₂[2, 1] := by
    induction k with
    | zero => exact h₁
    | succ k ih => exact add_eight_of_isSeq_one_zero hP (n := 8 * k + 1) ⟨4 * k, by ring⟩ ih
  exact h 253

/-- 点 (s, t) と直線 y = √3x に関して対称な点は ((-s + √3t)/2, (√3s + t)/2) なので，n が偶数で
P_n(s, t) のとき，これが P_{n+1}。 -/
theorem IsSeq.even_step_sqrt_three {s t : ℝ} {P : ℕ → Plane} (hP : IsSeq √3 0 P) {n : ℕ}
    (hn : 0 < n) (hn' : Even n) (h : P n = !₂[s, t]) :
    P (n + 1) = !₂[(-s + √3 * t) / 2, (√3 * s + t) / 2] := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact hP.even_step hn hn' h (by linear_combination -t / 4 * h3)
    (by linear_combination -s / 2 * h3)

/-- (3) の数列で，n が奇数で P_n(1, 1) のときの P_{n+1}，…，P_{n+5} の座標。P_{n+6}(1, 1) に戻る。 -/
theorem add_six_of_isSeq_sqrt_three {P : ℕ → Plane} (hP : IsSeq √3 0 P) {n : ℕ} (hn : Odd n)
    (h : P n = !₂[1, 1]) :
    P (n + 1) = !₂[1, -1] ∧ P (n + 2) = !₂[(-1 - √3) / 2, (-1 + √3) / 2] ∧
      P (n + 3) = !₂[(-1 - √3) / 2, (1 - √3) / 2] ∧
      P (n + 4) = !₂[(-1 + √3) / 2, (-1 - √3) / 2] ∧
      P (n + 5) = !₂[(-1 + √3) / 2, (1 + √3) / 2] ∧ P (n + 6) = !₂[1, 1] := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₂ : P (n + 1) = !₂[1, -1] := hP.odd_step hn h
  have h₃ : P (n + 2) = !₂[(-1 - √3) / 2, (-1 + √3) / 2] := by
    rw [hP.even_step_sqrt_three (by lia) (by grind) h₂, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  have h₄ : P (n + 3) = !₂[(-1 - √3) / 2, (1 - √3) / 2] := by
    rw [hP.odd_step (by grind) h₃, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  have h₅ : P (n + 4) = !₂[(-1 + √3) / 2, (-1 - √3) / 2] := by
    rw [hP.even_step_sqrt_three (by lia) (by grind) h₄, NyushiMath.vec_eq_iff_fin_two]
    constructor
    · linear_combination -1 / 4 * h3
    · linear_combination -1 / 4 * h3
  have h₆ : P (n + 5) = !₂[(-1 + √3) / 2, (1 + √3) / 2] := by
    rw [hP.odd_step (by grind) h₅, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  refine ⟨h₂, h₃, h₄, h₅, h₆, ?_⟩
  rw [hP.even_step_sqrt_three (by lia) (by grind) h₆, NyushiMath.vec_eq_iff_fin_two]
  constructor
  · linear_combination 1 / 4 * h3
  · linear_combination 1 / 4 * h3

/-- (3) の数列に現れる点は P₁，…，P₆ の6点だけ。 -/
theorem mem_six_points {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1]) {n : ℕ}
    (hn : 0 < n) :
    P n = !₂[1, 1] ∨ P n = !₂[1, -1] ∨ P n = !₂[(-1 - √3) / 2, (-1 + √3) / 2] ∨
      P n = !₂[(-1 - √3) / 2, (1 - √3) / 2] ∨ P n = !₂[(-1 + √3) / 2, (-1 - √3) / 2] ∨
      P n = !₂[(-1 + √3) / 2, (1 + √3) / 2] := by
  have h (k : ℕ) : P (6 * k + 1) = !₂[1, 1] := by
    induction k with
    | zero => exact h₁
    | succ k ih => exact (add_six_of_isSeq_sqrt_three hP ⟨3 * k, by ring⟩ ih).2.2.2.2.2
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ n = 6 * k + 1 + r :=
    ⟨(n - 1) / 6, (n - 1) % 6, by lia, by lia⟩
  obtain ⟨h₂, h₃, h₄, h₅, h₆, -⟩ := add_six_of_isSeq_sqrt_three hP ⟨3 * k, by ring⟩ (h k)
  interval_cases r
  · exact .inl (h k)
  · exact .inr (.inl h₂)
  · exact .inr (.inr (.inl h₃))
  · exact .inr (.inr (.inr (.inl h₄)))
  · exact .inr (.inr (.inr (.inr (.inl h₅))))
  · exact .inr (.inr (.inr (.inr (.inr h₆))))

/-- (3) の数列の点はすべて原点を中心とする半径 √2 の円周上にある（OP_n² = 2）。 -/
theorem sq_add_sq_eq_two {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1]) {n : ℕ}
    (hn : 0 < n) : P n 0 ^ 2 + P n 1 ^ 2 = 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases mem_six_points hP h₁ hn with h | h | h | h | h | h <;> rw [h] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

/-- (3) の数列の2点について OP_m · OP_n ≧ -√3（なす角は 5π/6 以下で，cos(5π/6) = -√3/2）。 -/
theorem neg_sqrt_three_le_inner {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1])
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : -√3 ≤ P m 0 * P n 0 + P m 1 * P n 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  rcases mem_six_points hP h₁ hm with h | h | h | h | h | h <;>
    rcases mem_six_points hP h₁ hn with h' | h' | h' | h' | h' | h' <;> rw [h, h'] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

/-- (3) a = √3，b = 0，P₁(1, 1) であるとき，P_m と P_n（m，n は正の整数）の距離の最大値は 1 + √3。 -/
theorem part3 {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1]) :
    IsGreatest {d | ∃ m n, 0 < m ∧ 0 < n ∧ d = dist (P m) (P n)} (1 + √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · -- 最大値は P₁ と P₄ の距離
    refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
    obtain ⟨-, -, h₄, -⟩ := add_six_of_isSeq_sqrt_three hP odd_one h₁
    refine (pow_left_inj₀ (by positivity) dist_nonneg two_ne_zero).1 ?_
    rw [NyushiMath.dist_sq_eq_fin_two, h₁, h₄]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 1 / 2 * h3
  · -- 余弦定理：P_mP_n² = 2 + 2 - 2 OP_m · OP_n ≦ 4 + 2√3 = (1 + √3)²
    rintro d ⟨m, n, hm, hn, rfl⟩
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [NyushiMath.dist_sq_eq_fin_two]
    linarith [sq_add_sq_eq_two hP h₁ hm, sq_add_sq_eq_two hP h₁ hn,
      neg_sqrt_three_le_inner hP h₁ hm hn]

/-! ### (3) の別解（偏角） -/

namespace Alt.Polar

open Real

/-- 原点を中心とする半径 √2 の円周上の，偏角 θ の点 A(θ)。 -/
noncomputable def A (θ : ℝ) : Plane := !₂[√2 * cos θ, √2 * sin θ]

/-- n が奇数で P_n = A(θ) のとき，P_{n+1} = A(-θ)。 -/
theorem odd_step {a b θ : ℝ} {P : ℕ → Plane} (hP : IsSeq a b P) {n : ℕ} (hn : Odd n)
    (h : P n = A θ) : P (n + 1) = A (-θ) := by
  rw [hP.odd_step hn h, A, cos_neg, sin_neg, mul_neg]

/-- n が偶数で P_n = A(θ) のとき，直線 y = √3x の偏角は π/3 なので，P_{n+1} = A(2π/3 - θ)。 -/
theorem even_step {θ : ℝ} {P : ℕ → Plane} (hP : IsSeq √3 0 P) {n : ℕ} (hn : 0 < n)
    (hn' : Even n) (h : P n = A θ) : P (n + 1) = A (2 * π / 3 - θ) := by
  rw [hP.even_step_sqrt_three hn hn' h, A, NyushiMath.vec_eq_iff_fin_two, cos_sub, sin_sub,
    NyushiMath.cos_two_pi_div_three, NyushiMath.sin_two_pi_div_three]
  constructor <;> ring

/-- P_{2k+1} = A(π/4 + 2kπ/3)：番号が2つ進むごとに，原点のまわりに 2π/3 だけ回転する。 -/
theorem odd_eq {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1]) (k : ℕ) :
    P (2 * k + 1) = A (π / 4 + k * (2 * π / 3)) := by
  induction k with
  | zero =>
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_zero, zero_add, h₁, A, Nat.cast_zero, zero_mul, add_zero, cos_pi_div_four,
      sin_pi_div_four, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> linear_combination -1 / 2 * h2
  | succ k ih =>
    have h := even_step hP (by lia) ⟨k + 1, by ring⟩ (odd_step hP ⟨k, rfl⟩ ih)
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, h]
    congr 1
    push_cast
    ring

/-- P_{2k+2} = A(-(π/4 + 2kπ/3))。 -/
theorem even_eq {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1]) (k : ℕ) :
    P (2 * k + 2) = A (-(π / 4 + k * (2 * π / 3))) :=
  odd_step hP ⟨k, rfl⟩ (odd_eq hP h₁ k)

/-- 余弦定理：A(θ) と A(φ) の距離の2乗は 4 - 4cos(θ - φ)。 -/
theorem dist_sq_A (θ φ : ℝ) : dist (A θ) (A φ) ^ 2 = 4 - 4 * cos (θ - φ) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [NyushiMath.dist_sq_eq_fin_two, cos_sub]
  simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination ((cos θ - cos φ) ^ 2 + (sin θ - sin φ) ^ 2) * h2 +
    2 * sin_sq_add_cos_sq θ + 2 * sin_sq_add_cos_sq φ

/-- 2π/3 の整数倍だけ回すと，1周（2π）を除いて 0，2π/3，4π/3 のいずれかだけ回したのと同じ。 -/
theorem cos_add_int_mul (α : ℝ) (j : ℤ) :
    cos (α + j * (2 * π / 3)) = cos α ∨ cos (α + j * (2 * π / 3)) = cos (α + 2 * π / 3) ∨
      cos (α + j * (2 * π / 3)) = cos (α + 4 * π / 3) := by
  obtain ⟨q, hq | hq | hq⟩ : ∃ q : ℤ, j = 3 * q ∨ j = 3 * q + 1 ∨ j = 3 * q + 2 :=
    ⟨j / 3, by lia⟩
  · left
    rw [← cos_add_int_mul_two_pi α q, hq]
    congr 1; push_cast; ring
  · right; left
    rw [← cos_add_int_mul_two_pi (α + 2 * π / 3) q, hq]
    congr 1; push_cast; ring
  · right; right
    rw [← cos_add_int_mul_two_pi (α + 4 * π / 3) q, hq]
    congr 1; push_cast; ring

/-- 番号の偶奇が同じ2点のなす角は 0 か 2π/3 で，余弦は -√3/2 以上。 -/
theorem le_cos_of_same (j : ℤ) : -(√3 / 2) ≤ cos (j * (2 * π / 3)) := by
  have h1 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h := cos_add_int_mul 0 j
  rw [zero_add, zero_add, zero_add, cos_zero, NyushiMath.cos_two_pi_div_three,
    NyushiMath.cos_four_pi_div_three] at h
  rcases h with h | h | h <;> rw [h] <;> linarith

/-- 番号の偶奇が異なる2点の偏角の差は π/2，7π/6，11π/6 のいずれかで（なす角は π/2，5π/6，π/6），
余弦は -√3/2 以上。 -/
theorem le_cos_of_ne (j : ℤ) : -(√3 / 2) ≤ cos (π / 2 + j * (2 * π / 3)) := by
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h := cos_add_int_mul (π / 2) j
  rw [cos_pi_div_two, show π / 2 + 2 * π / 3 = 7 * π / 6 by ring,
    show π / 2 + 4 * π / 3 = 11 * π / 6 by ring, NyushiMath.cos_seven_pi_div_six,
    NyushiMath.cos_eleven_pi_div_six] at h
  rcases h with h | h | h <;> rw [h] <;> linarith

/-- (3) 別解（偏角）：P_n = A(θ_n) と表し，なす角の最大値 5π/6 から，P_m と P_n の距離の最大値は
1 + √3。 -/
theorem part3 {P : ℕ → Plane} (hP : IsSeq √3 0 P) (h₁ : P 1 = !₂[1, 1]) :
    IsGreatest {d | ∃ m n, 0 < m ∧ 0 < n ∧ d = dist (P m) (P n)} (1 + √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · refine ⟨1, 4, by norm_num, by norm_num, ?_⟩
    refine (pow_left_inj₀ (by positivity) dist_nonneg two_ne_zero).1 ?_
    have h := dist_sq_A (π / 4 + (0 : ℕ) * (2 * π / 3)) (-(π / 4 + (1 : ℕ) * (2 * π / 3)))
    rw [← odd_eq hP h₁, ← even_eq hP h₁, show π / 4 + (0 : ℕ) * (2 * π / 3) -
      -(π / 4 + (1 : ℕ) * (2 * π / 3)) = 7 * π / 6 by push_cast; ring,
      NyushiMath.cos_seven_pi_div_six] at h
    rw [h]
    linear_combination h3
  · rintro d ⟨m, n, hm, hn, rfl⟩
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    have key {θ φ : ℝ} (h : -(√3 / 2) ≤ cos (θ - φ)) : dist (A θ) (A φ) ^ 2 ≤ (1 + √3) ^ 2 := by
      rw [dist_sq_A]
      linarith
    have hodd (n : ℕ) (hn : 0 < n) : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 :=
      ⟨(n - 1) / 2, by lia⟩
    obtain ⟨k, rfl | rfl⟩ := hodd m hm <;> obtain ⟨l, rfl | rfl⟩ := hodd n hn
    · rw [odd_eq hP h₁, odd_eq hP h₁]
      refine key ((le_cos_of_same (k - l)).trans_eq ?_)
      congr 1; push_cast; ring
    · rw [odd_eq hP h₁, even_eq hP h₁]
      refine key ((le_cos_of_ne (k + l)).trans_eq ?_)
      congr 1; push_cast; ring
    · rw [dist_comm, odd_eq hP h₁, even_eq hP h₁]
      refine key ((le_cos_of_ne (l + k)).trans_eq ?_)
      congr 1; push_cast; ring
    · rw [even_eq hP h₁, even_eq hP h₁]
      refine key ((le_cos_of_same (l - k)).trans_eq ?_)
      congr 1; push_cast; ring

end Alt.Polar

end NyushiMath.Waseda.Y2025.Commerce.Problem02
