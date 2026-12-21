module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 対数をとる漸化式（東北大学 2025年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/LogSequences/README.md)

数列の添字は問題文どおり 1 から始める（`x 0`，`y 0` は使わない）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.LogSequences

/-- 正の実数からなる数列 {xₙ}，{yₙ} の定義：x₁ = 2，y₁ = 1/2，x_{n+1} = xₙ⁵ yₙ²，
y_{n+1} = xₙ yₙ⁶ (n = 1, 2, 3, …)。 -/
def Seq (x y : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < x n ∧ 0 < y n) ∧ x 1 = 2 ∧ y 1 = 1 / 2 ∧
    ∀ n ≥ 1, x (n + 1) = x n ^ 5 * y n ^ 2 ∧ y (n + 1) = x n * y n ^ 6

/-- 条件を満たす正の実数からなる数列 {xₙ}，{yₙ} が存在する。 -/
theorem exists_seq : ∃ x y : ℕ → ℝ, Seq x y := by
  -- p n = (xₙ, yₙ)。p 0 は使わないので (1, 1) とし，p 1 = (2, 1/2) から漸化式どおりに作る。
  let p : ℕ → ℝ × ℝ := fun n ↦ Nat.rec (motive := fun _ ↦ ℝ × ℝ) (1, 1)
    (fun k q ↦ if k = 0 then (2, 1 / 2) else (q.1 ^ 5 * q.2 ^ 2, q.1 * q.2 ^ 6)) n
  have hsucc : ∀ k, p (k + 1) =
      if k = 0 then (2, 1 / 2) else ((p k).1 ^ 5 * (p k).2 ^ 2, (p k).1 * (p k).2 ^ 6) :=
    fun _ ↦ rfl
  have hpos : ∀ n, 0 < (p n).1 ∧ 0 < (p n).2 := by
    intro n
    induction n with
    | zero => exact ⟨one_pos, one_pos⟩
    | succ k ih =>
      obtain ⟨hx, hy⟩ := ih
      rw [hsucc]
      split_ifs
      · norm_num
      · exact ⟨by positivity, by positivity⟩
  refine ⟨fun n ↦ (p n).1, fun n ↦ (p n).2, fun n _ ↦ hpos n, ?_, ?_, fun n hn ↦ ?_⟩
  · rfl
  · rfl
  · beta_reduce
    rw [hsucc n, ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩

/-- 数列 {cₙ} (n = 1, 2, 3, …) が等比数列である：ある r について c_{n+1} = r cₙ (n = 1, 2, 3, …)。 -/
def IsGeometric (c : ℕ → ℝ) : Prop := ∃ r, ∀ n ≥ 1, c (n + 1) = r * c n

/-- 初項の対数：a₁ = log₂ 2 = 1，b₁ = log₂ (1/2) = -1。 -/
theorem logb_init {x y : ℕ → ℝ} (h : Seq x y) :
    Real.logb 2 (x 1) = 1 ∧ Real.logb 2 (y 1) = -1 := by
  obtain ⟨-, hx, hy, -⟩ := h
  rw [hx, hy, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- 漸化式の両辺の対数をとると a_{n+1} = 5aₙ + 2bₙ，b_{n+1} = aₙ + 6bₙ。 -/
theorem logb_succ {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (x (n + 1)) = 5 * Real.logb 2 (x n) + 2 * Real.logb 2 (y n) ∧
      Real.logb 2 (y (n + 1)) = Real.logb 2 (x n) + 6 * Real.logb 2 (y n) := by
  obtain ⟨hpos, -, -, hrec⟩ := h
  obtain ⟨hx, hy⟩ := hpos n hn
  obtain ⟨hx', hy'⟩ := hrec n hn
  rw [hx', hy', Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow]
  constructor <;> push_cast <;> ring

/-- a_{n+1} + k b_{n+1} = (5 + k)aₙ + (2 + 6k)bₙ。 -/
theorem comb_succ {x y : ℕ → ℝ} (h : Seq x y) (k : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (x (n + 1)) + k * Real.logb 2 (y (n + 1)) =
      (5 + k) * Real.logb 2 (x n) + (2 + 6 * k) * Real.logb 2 (y n) := by
  obtain ⟨ha, hb⟩ := logb_succ h hn
  rw [ha, hb]
  ring

/-- a₂ = 3，b₂ = -5，a₃ = 5，b₃ = -27。 -/
theorem logb_two_three {x y : ℕ → ℝ} (h : Seq x y) :
    Real.logb 2 (x 2) = 3 ∧ Real.logb 2 (y 2) = -5 ∧
      Real.logb 2 (x 3) = 5 ∧ Real.logb 2 (y 3) = -27 := by
  obtain ⟨ha₁, hb₁⟩ := logb_init h
  obtain ⟨ha₂, hb₂⟩ := logb_succ h (n := 1) le_rfl
  obtain ⟨ha₃, hb₃⟩ := logb_succ h (n := 2) (by norm_num)
  rw [ha₁, hb₁] at ha₂ hb₂
  norm_num at ha₂ hb₂
  rw [ha₂, hb₂] at ha₃ hb₃
  norm_num at ha₃ hb₃
  exact ⟨ha₂, hb₂, ha₃, hb₃⟩

/-- 等比数列ならば c₂² = c₁c₃。 -/
theorem sq_eq_of_isGeometric {c : ℕ → ℝ} (hc : IsGeometric c) : c 2 ^ 2 = c 1 * c 3 := by
  obtain ⟨r, hr⟩ := hc
  rw [hr 2 (by norm_num), hr 1 le_rfl]
  ring

/-- k = -1 のとき，aₙ - bₙ は公比 4 の等比数列：a_{n+1} - b_{n+1} = 4(aₙ - bₙ)。 -/
theorem sub_succ {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (x (n + 1)) + -1 * Real.logb 2 (y (n + 1)) =
      4 * (Real.logb 2 (x n) + -1 * Real.logb 2 (y n)) := by
  rw [comb_succ h (-1) hn]
  ring

/-- k = 2 のとき，aₙ + 2bₙ は公比 7 の等比数列：a_{n+1} + 2b_{n+1} = 7(aₙ + 2bₙ)。 -/
theorem add_two_mul_succ {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (x (n + 1)) + 2 * Real.logb 2 (y (n + 1)) =
      7 * (Real.logb 2 (x n) + 2 * Real.logb 2 (y n)) := by
  rw [comb_succ h 2 hn]
  ring

/-- (1) aₙ = log₂ xₙ，bₙ = log₂ yₙ とおくと，数列 {aₙ + k bₙ} が等比数列になるのは
k = -1, 2 のとき。 -/
theorem part1 {x y : ℕ → ℝ} (h : Seq x y) (k : ℝ) :
    IsGeometric (fun n ↦ Real.logb 2 (x n) + k * Real.logb 2 (y n)) ↔ k = -1 ∨ k = 2 := by
  constructor
  · intro hg
    have h2 := sq_eq_of_isGeometric hg
    obtain ⟨ha₁, hb₁⟩ := logb_init h
    obtain ⟨ha₂, hb₂, ha₃, hb₃⟩ := logb_two_three h
    simp only [ha₁, hb₁, ha₂, hb₂, ha₃, hb₃] at h2
    have : (k + 1) * (k - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · exact ⟨4, fun n hn ↦ sub_succ h hn⟩
    · exact ⟨7, fun n hn ↦ add_two_mul_succ h hn⟩

/-- 公比 r の等比数列の一般項：c_{m+1} = r^m c₁。 -/
theorem geometric_term {c : ℕ → ℝ} {r : ℝ} (hc : ∀ n ≥ 1, c (n + 1) = r * c n) (m : ℕ) :
    c (m + 1) = r ^ m * c 1 := by
  rw [NyushiMath.eq_mul_pow_of_succ_of_one_le hc (Nat.le_add_left 1 m), Nat.add_sub_cancel,
    mul_comm]

/-- aₙ - bₙ = 2·4^{n-1}，aₙ + 2bₙ = -7^{n-1}（n = m + 1）。 -/
theorem sub_and_add_two_mul {x y : ℕ → ℝ} (h : Seq x y) (m : ℕ) :
    Real.logb 2 (x (m + 1)) + -1 * Real.logb 2 (y (m + 1)) = 4 ^ m * 2 ∧
      Real.logb 2 (x (m + 1)) + 2 * Real.logb 2 (y (m + 1)) = 7 ^ m * (-1) := by
  obtain ⟨ha₁, hb₁⟩ := logb_init h
  rw [geometric_term (c := fun n ↦ Real.logb 2 (x n) + -1 * Real.logb 2 (y n))
      (fun n hn ↦ sub_succ h hn) m,
    geometric_term (c := fun n ↦ Real.logb 2 (x n) + 2 * Real.logb 2 (y n))
      (fun n hn ↦ add_two_mul_succ h hn) m]
  simp only [ha₁, hb₁]
  constructor <;> ring

/-- aₙ = (4ⁿ - 7ⁿ⁻¹)/3（n = m + 1）。 -/
theorem logb_x {x y : ℕ → ℝ} (h : Seq x y) (m : ℕ) :
    Real.logb 2 (x (m + 1)) = ((4 : ℝ) ^ (m + 1) - 7 ^ m) / 3 := by
  obtain ⟨h₁, h₂⟩ := sub_and_add_two_mul h m
  rw [pow_succ]
  linarith

/-- (2) xₙ = 2^{(4ⁿ - 7ⁿ⁻¹)/3}。 -/
theorem part2 {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    x n = (2 : ℝ) ^ (((4 : ℝ) ^ n - 7 ^ (n - 1)) / 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hx := (h.1 (m + 1) hn).1
  rw [Nat.add_sub_cancel, ← logb_x h m, Real.rpow_logb (by norm_num) (by norm_num) hx]

namespace Alt.CoefficientComparison

/-- {aₙ + k bₙ} が公比 r の等比数列ならば，n = 1, 2 で
(5 + k)aₙ + (2 + 6k)bₙ = r aₙ + rk bₙ を比べて r = 5 + k かつ 2 + 6k = rk。 -/
theorem ratio_eq {x y : ℕ → ℝ} (h : Seq x y) {k r : ℝ}
    (hr : ∀ n ≥ 1, Real.logb 2 (x (n + 1)) + k * Real.logb 2 (y (n + 1)) =
      r * (Real.logb 2 (x n) + k * Real.logb 2 (y n))) :
    r = 5 + k ∧ 2 + 6 * k = r * k := by
  have h₁ := hr 1 le_rfl
  have h₂ := hr 2 (by norm_num)
  rw [comb_succ h k le_rfl] at h₁
  rw [comb_succ h k (by norm_num)] at h₂
  obtain ⟨ha₁, hb₁⟩ := logb_init h
  obtain ⟨ha₂, hb₂, -, -⟩ := logb_two_three h
  rw [ha₁, hb₁] at h₁
  rw [ha₂, hb₂] at h₂
  constructor
  · linear_combination (h₂ - 5 * h₁) / 2
  · linear_combination (3 * h₁ - h₂) / 2

/-- k(5 + k) = 2 + 6k ならば a_{n+1} + k b_{n+1} = (5 + k)(aₙ + k bₙ)。 -/
theorem comb_succ_of_eq {x y : ℕ → ℝ} (h : Seq x y) {k : ℝ} (hk : k * (5 + k) = 2 + 6 * k)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (x (n + 1)) + k * Real.logb 2 (y (n + 1)) =
      (5 + k) * (Real.logb 2 (x n) + k * Real.logb 2 (y n)) := by
  rw [comb_succ h k hn, ← hk]
  ring

/-- (1) 別解（係数比較）：aₙ = log₂ xₙ，bₙ = log₂ yₙ とおくと，数列 {aₙ + k bₙ} が
等比数列になるのは k = -1, 2 のとき。 -/
theorem part1 {x y : ℕ → ℝ} (h : Seq x y) (k : ℝ) :
    IsGeometric (fun n ↦ Real.logb 2 (x n) + k * Real.logb 2 (y n)) ↔ k = -1 ∨ k = 2 := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hr₁, hr₂⟩ := ratio_eq h hr
    have : (k + 1) * (k - 2) = 0 := by linear_combination -hr₂ - k * hr₁
    rcases mul_eq_zero.1 this with h' | h'
    · left; linarith
    · right; linarith
  · intro hk'
    have hk : k * (5 + k) = 2 + 6 * k := by rcases hk' with rfl | rfl <;> norm_num
    exact ⟨5 + k, fun n hn ↦ comb_succ_of_eq h hk hn⟩

end Alt.CoefficientComparison

namespace Alt.ThreeTermRecurrence

/-- bₙ を消去すると a_{n+2} = 11a_{n+1} - 28aₙ。 -/
theorem logb_x_add_two {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (x (n + 2)) = 11 * Real.logb 2 (x (n + 1)) - 28 * Real.logb 2 (x n) := by
  obtain ⟨ha, hb⟩ := logb_succ h hn
  obtain ⟨ha', -⟩ := logb_succ h (n := n + 1) (by omega)
  rw [ha', hb]
  linear_combination -6 * ha

/-- 特性方程式 t² = 11t - 28 の解 t = 4, 7 から，aₙ = (4ⁿ - 7ⁿ⁻¹)/3（n = m + 1）。 -/
theorem logb_x_of_add_two {x y : ℕ → ℝ} (h : Seq x y) (m : ℕ) :
    Real.logb 2 (x (m + 1)) = ((4 : ℝ) ^ (m + 1) - 7 ^ m) / 3 := by
  have hrec := NyushiMath.eq_of_add_two_eq (a := fun m ↦ Real.logb 2 (x (m + 1)))
    (p := 11) (q := -28) (α := 4) (β := 7) (by norm_num) (by norm_num) (by norm_num)
    (fun m ↦ by
      have := logb_x_add_two h (n := m + 1) (by omega)
      simp only [show m + 2 + 1 = m + 1 + 2 by omega]
      linear_combination this) m
  obtain ⟨ha₁, -⟩ := logb_init h
  obtain ⟨ha₂, -, -, -⟩ := logb_two_three h
  simp only [zero_add, Nat.reduceAdd, ha₁, ha₂] at hrec
  rw [hrec, pow_succ]
  ring

/-- (2) 別解（3項間漸化式）：xₙ = 2^{(4ⁿ - 7ⁿ⁻¹)/3}。 -/
theorem part2 {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    x n = (2 : ℝ) ^ (((4 : ℝ) ^ n - 7 ^ (n - 1)) / 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hx := (h.1 (m + 1) hn).1
  rw [Nat.add_sub_cancel, ← logb_x_of_add_two h m, Real.rpow_logb (by norm_num) (by norm_num) hx]

end Alt.ThreeTermRecurrence

namespace Alt.Diagonalization

open Matrix

/-- ベクトル (aₙ, bₙ) は v_{n+1} = A vₙ（A = [[5, 2], [1, 6]]）を満たす。 -/
theorem vec_succ {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    ![Real.logb 2 (x (n + 1)), Real.logb 2 (y (n + 1))] =
      !![5, 2; 1, 6] *ᵥ ![Real.logb 2 (x n), Real.logb 2 (y n)] := by
  obtain ⟨ha, hb⟩ := logb_succ h hn
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one, cons_val',
      cons_val_fin_one, mulVec, dotProduct, of_apply, Fin.sum_univ_two, one_mul, ha, hb]

/-- v_{m+1} = A^m v₁，v₁ = (1, -1)。 -/
theorem vec_eq_pow_mulVec {x y : ℕ → ℝ} (h : Seq x y) (m : ℕ) :
    ![Real.logb 2 (x (m + 1)), Real.logb 2 (y (m + 1))] = !![5, 2; 1, 6] ^ m *ᵥ ![1, -1] := by
  induction m with
  | zero =>
    obtain ⟨ha₁, hb₁⟩ := logb_init h
    simp only [zero_add, ha₁, hb₁, pow_zero, one_mulVec]
  | succ m ih => rw [vec_succ h (by omega), ih, mulVec_mulVec, ← pow_succ']

/-- A の対角化：P = [[2, 1], [-1, 1]]（列は固有値 4, 7 の固有ベクトル），
Q = P⁻¹ = [[1/3, -1/3], [1/3, 2/3]] とおくと A^m = P diag(4^m, 7^m) Q。 -/
theorem pow_eq (m : ℕ) :
    (!![5, 2; 1, 6] : Matrix (Fin 2) (Fin 2) ℝ) ^ m =
      !![2, 1; -1, 1] * diagonal ![4 ^ m, 7 ^ m] * !![1 / 3, -1 / 3; 1 / 3, 2 / 3] := by
  have hPQ :
      (!![2, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1 / 3, -1 / 3; 1 / 3, 2 / 3] = 1 := by
    rw [mul_fin_two, one_fin_two]
    norm_num
  have hAP : SemiconjBy (!![2, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) (diagonal ![4, 7])
      !![5, 2; 1, 6] := by
    rw [SemiconjBy, diagonal_vec2, mul_fin_two, mul_fin_two]
    norm_num
  have hd : (![4, 7] : Fin 2 → ℝ) ^ m = ![4 ^ m, 7 ^ m] := by
    ext i
    fin_cases i <;> rfl
  rw [← hd, ← diagonal_pow, (hAP.pow_right m).eq, mul_assoc, hPQ, mul_one]

/-- aₙ = (4ⁿ - 7ⁿ⁻¹)/3（n = m + 1）。 -/
theorem logb_x_of_pow {x y : ℕ → ℝ} (h : Seq x y) (m : ℕ) :
    Real.logb 2 (x (m + 1)) = ((4 : ℝ) ^ (m + 1) - 7 ^ m) / 3 := by
  have := congrFun (vec_eq_pow_mulVec h m) 0
  rw [pow_eq, diagonal_vec2, mul_fin_two, mul_fin_two] at this
  simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one, mulVec,
    dotProduct, of_apply, Fin.sum_univ_two, mul_zero, add_zero, zero_add, mul_one, one_mul] at this
  rw [this, pow_succ]
  ring

/-- (2) 別解（行列の対角化）：xₙ = 2^{(4ⁿ - 7ⁿ⁻¹)/3}。 -/
theorem part2 {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    x n = (2 : ℝ) ^ (((4 : ℝ) ^ n - 7 ^ (n - 1)) / 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hx := (h.1 (m + 1) hn).1
  rw [Nat.add_sub_cancel, ← logb_x_of_pow h m, Real.rpow_logb (by norm_num) (by norm_num) hx]

end Alt.Diagonalization

end NyushiMath.Tohoku.Y2025.Common.LogSequences
