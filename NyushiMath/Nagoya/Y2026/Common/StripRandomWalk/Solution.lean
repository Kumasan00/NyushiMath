module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 帯状領域内の点の移動（名古屋大学 2026年度入試 理系 第4問・文系 第3問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Common/StripRandomWalk/README.md)

点 A の位置は `ℤ × ℤ`（第1成分が x 座標，第2成分が y 座標）で表す。

時刻 0 から時刻 n までの移動の仕方を `s : Fin n → Move` で表す（`s i` は時刻 i から時刻 i + 1
への移動）。3ⁿ 通りの移動の仕方はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Common.StripRandomWalk

open Finset

/-- 規則 (ii) の 3 通りの移動：(x, y) から (x + 1, y) へ（`right`），(x + 1, y + 1) へ（`diag`），
(x, y + 1) へ（`up`）。 -/
inductive Move
  | right | diag | up
  deriving DecidableEq

instance : Fintype Move := ⟨{.right, .diag, .up}, by intro m; cases m <;> decide⟩

/-- 規則 (ii)：移動による点 A の座標の変化。 -/
def Move.vec : Move → ℤ × ℤ
  | .right => (1, 0)
  | .diag => (1, 1)
  | .up => (0, 1)

/-- 規則 (i)(ii)：時刻 0 で原点にあり，移動の仕方 s で動くときの時刻 k の点 A の位置
（時刻 0 から時刻 k までの移動による変化の和）。 -/
def pos {n : ℕ} (s : Fin n → Move) (k : ℕ) : ℤ × ℤ := ∑ i : Fin n with i.val < k, (s i).vec

/-- -1 ≤ y - x ≤ 1 で定まる領域。 -/
def strip : Set (ℤ × ℤ) := {p | -1 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 1}

instance : DecidablePred (· ∈ strip) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- 条件 (∗)：時刻 0 から時刻 n まで点 A はつねに -1 ≤ y - x ≤ 1 で定まる領域にある。 -/
def Cond {n : ℕ} (s : Fin n → Move) : Prop := ∀ k ≤ n, pos s k ∈ strip

instance {n : ℕ} : DecidablePred (Cond (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ k ≤ n, _))

/-- 事象 E の確率：3ⁿ 通りの移動の仕方 s（同様に確からしい）のうち E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Move) → Prop) [DecidablePred E] : ℚ := #{s | E s} / 3 ^ n

/-- P_n：条件 (∗) が成り立つ確率。 -/
def P (n : ℕ) : ℚ := prob n Cond

/-- (2) a_n：条件 (∗) が成り立ち，かつ時刻 n で点 A が直線 y - x = 0 上にある確率。 -/
def a (n : ℕ) : ℚ := prob n fun s ↦ Cond s ∧ (pos s n).2 - (pos s n).1 = 0

/-- (2) b_n：条件 (∗) が成り立ち，かつ時刻 n で点 A が直線 y - x = 1 上または直線 y - x = -1 上に
ある確率。 -/
def b (n : ℕ) : ℚ :=
  prob n fun s ↦ Cond s ∧ ((pos s n).2 - (pos s n).1 = 1 ∨ (pos s n).2 - (pos s n).1 = -1)

/-- 3 通りの移動についての和は 3 項の和。 -/
theorem Move.sum_univ {M : Type*} [AddCommMonoid M] (f : Move → M) :
    ∑ m, f m = f .right + f .diag + f .up := by
  change ∑ m ∈ ({.right, .diag, .up} : Finset Move), f m = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- 時刻 n + 1 までの移動の仕方は，時刻 n までの移動の仕方 s と最後の移動 m の組で表され，
その位置は時刻 n までは s の位置と同じで，時刻 n より後は s の位置に m による変化を足したもの。 -/
theorem pos_snoc {n : ℕ} (s : Fin n → Move) (m : Move) (k : ℕ) :
    pos (Fin.snoc s m : Fin (n + 1) → Move) k = pos s k + if n < k then m.vec else 0 := by
  unfold pos
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- n 回の移動のあと（時刻 k ≥ n）の位置は時刻 n の位置。 -/
theorem pos_of_le {n : ℕ} (s : Fin n → Move) {k : ℕ} (hk : n ≤ k) : pos s k = pos s n := by
  unfold pos
  rw [filter_true_of_mem fun i _ ↦ (by omega : i.val < k),
    filter_true_of_mem fun i _ ↦ (by omega : i.val < n)]

/-- 時刻 n + 1 の位置は，時刻 n の位置に最後の移動による変化を足したもの。 -/
theorem pos_snoc_succ {n : ℕ} (s : Fin n → Move) (m : Move) :
    pos (Fin.snoc s m : Fin (n + 1) → Move) (n + 1) = pos s n + m.vec := by
  rw [pos_snoc, ite_eq_left (by omega), pos_of_le s (by omega)]

/-- 時刻 n + 1 まで条件 (∗) が成り立つのは，時刻 n まで条件 (∗) が成り立ち，かつ時刻 n + 1 の
位置が領域内にあるとき。 -/
theorem cond_snoc {n : ℕ} (s : Fin n → Move) (m : Move) :
    Cond (Fin.snoc s m : Fin (n + 1) → Move) ↔ Cond s ∧ pos s n + m.vec ∈ strip := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have := h k (by omega)
      rwa [pos_snoc, ite_eq_right (by omega), add_zero] at this
    · rw [← pos_snoc_succ]
      exact h (n + 1) le_rfl
  · rintro ⟨h, h'⟩ k hk
    rcases hk.lt_or_eq with hk | rfl
    · rw [pos_snoc, ite_eq_right (by omega), add_zero]
      exact h k (by omega)
    · rwa [pos_snoc_succ]

/-- 移動 m による y - x の変化。 -/
theorem sub_add_vec (p : ℤ × ℤ) (m : Move) :
    (p + m.vec).2 - (p + m.vec).1 = p.2 - p.1 + (m.vec.2 - m.vec.1) := by
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- 条件 (∗) が成り立つとき，時刻 n で y - x は -1，0，1 のいずれか。 -/
theorem sub_cases {n : ℕ} {s : Fin n → Move} (h : Cond s) :
    (pos s n).2 - (pos s n).1 = -1 ∨ (pos s n).2 - (pos s n).1 = 0 ∨
      (pos s n).2 - (pos s n).1 = 1 := by
  have := h n le_rfl
  simp only [strip, Set.mem_ofPred_eq] at this
  omega

/-- 時刻 n + 1 までの移動の仕方の数え上げを，最後の移動で分ける。 -/
theorem card_succ {n : ℕ} (Q : (Fin (n + 1) → Move) → Prop) [DecidablePred Q] :
    #{s | Q s} = ∑ s : Fin n → Move, ∑ m, if Q (Fin.snoc s m) then 1 else 0 := by
  rw [NyushiMath.card_filter_snoc, Finset.sum_comm]
  simp only [card_filter]

/-- 時刻 n + 1 で y - x = 0 となるのは，時刻 n で y - x = 0 から (x + 1, y + 1) へ移るか，
y - x = ±1 から直線 y - x = 0 へ移るとき（それぞれ 1 通り）。 -/
theorem card_a_succ (n : ℕ) :
    #{s : Fin (n + 1) → Move | Cond s ∧ (pos s (n + 1)).2 - (pos s (n + 1)).1 = 0} =
      #{s : Fin n → Move | Cond s ∧ (pos s n).2 - (pos s n).1 = 0} +
        #{s : Fin n → Move | Cond s ∧
          ((pos s n).2 - (pos s n).1 = 1 ∨ (pos s n).2 - (pos s n).1 = -1)} := by
  rw [card_succ, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [cond_snoc, pos_snoc_succ, Move.sum_univ, strip, Set.mem_ofPred_eq, sub_add_vec]
  by_cases hc : Cond s
  · rcases sub_cases hc with h | h | h <;> simp [hc, h, Move.vec]
  · simp [hc]

/-- 時刻 n + 1 で y - x = ±1 となるのは，時刻 n で y - x = 0 から 2 通りの移動のいずれかで移るか，
y - x = ±1 から (x + 1, y + 1) へ移るとき。 -/
theorem card_b_succ (n : ℕ) :
    #{s : Fin (n + 1) → Move | Cond s ∧
      ((pos s (n + 1)).2 - (pos s (n + 1)).1 = 1 ∨ (pos s (n + 1)).2 - (pos s (n + 1)).1 = -1)} =
      2 * #{s : Fin n → Move | Cond s ∧ (pos s n).2 - (pos s n).1 = 0} +
        #{s : Fin n → Move | Cond s ∧
          ((pos s n).2 - (pos s n).1 = 1 ∨ (pos s n).2 - (pos s n).1 = -1)} := by
  rw [card_succ, card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [cond_snoc, pos_snoc_succ, Move.sum_univ, strip, Set.mem_ofPred_eq, sub_add_vec]
  by_cases hc : Cond s
  · rcases sub_cases hc with h | h | h <;> simp [hc, h, Move.vec]
  · simp [hc]

/-- 条件 (∗) が成り立つとき，時刻 n で点 A は直線 y - x = 0 上か y - x = ±1 上のいずれかに
あるので，P_n = a_n + b_n。 -/
theorem P_eq_add (n : ℕ) : P n = a n + b n := by
  have : #{s : Fin n → Move | Cond s} =
      #{s : Fin n → Move | Cond s ∧ (pos s n).2 - (pos s n).1 = 0} +
        #{s : Fin n → Move | Cond s ∧
          ((pos s n).2 - (pos s n).1 = 1 ∨ (pos s n).2 - (pos s n).1 = -1)} := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases hc : Cond s
    · rcases sub_cases hc with h | h | h <;> simp [hc, h]
    · simp [hc]
  unfold P a b prob
  rw [this]
  push_cast
  ring

/-- a_{n+1} = (a_n + b_n)/3（n = 0 も含む）。 -/
theorem a_succ (n : ℕ) : a (n + 1) = (a n + b n) / 3 := by
  unfold a b prob
  rw [card_a_succ]
  push_cast
  field_simp
  ring

/-- b_{n+1} = (2a_n + b_n)/3（n = 0 も含む）。 -/
theorem b_succ (n : ℕ) : b (n + 1) = (2 * a n + b n) / 3 := by
  unfold a b prob
  rw [card_b_succ]
  push_cast
  field_simp
  ring

/-- 時刻 0 で点 A は原点（直線 y - x = 0 上）にあるので a_0 = 1。 -/
theorem a_zero : a 0 = 1 := by
  simp [a, prob, Cond, pos, strip]

/-- 時刻 0 で点 A は原点にあるので b_0 = 0。 -/
theorem b_zero : b 0 = 0 := by
  simp [b, prob, Cond, pos]

/-- (1) P₁ = 1，P₂ = 7/9，P₃ = 17/27。 -/
theorem part1 : P 1 = 1 ∧ P 2 = 7 / 9 ∧ P 3 = 17 / 27 := by
  have ha1 : a 1 = 1 / 3 := by rw [a_succ 0, a_zero, b_zero]; norm_num
  have hb1 : b 1 = 2 / 3 := by rw [b_succ 0, a_zero, b_zero]; norm_num
  have ha2 : a 2 = 1 / 3 := by rw [a_succ 1, ha1, hb1]; norm_num
  have hb2 : b 2 = 4 / 9 := by rw [b_succ 1, ha1, hb1]; norm_num
  have ha3 : a 3 = 7 / 27 := by rw [a_succ 2, ha2, hb2]; norm_num
  have hb3 : b 3 = 10 / 27 := by rw [b_succ 2, ha2, hb2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [P_eq_add, ha1, hb1]; norm_num
  · rw [P_eq_add, ha2, hb2]; norm_num
  · rw [P_eq_add, ha3, hb3]; norm_num

/-- (2) a_{n+1} = (a_n + b_n)/3，b_{n+1} = (2a_n + b_n)/3。 -/
theorem part2 : ∀ n ≥ 1, a (n + 1) = (a n + b n) / 3 ∧ b (n + 1) = (2 * a n + b n) / 3 := by
  exact fun n _ ↦ ⟨a_succ n, b_succ n⟩

/-- (3) P_{n+2} = (2/3)P_{n+1} + (1/9)P_n。 -/
theorem part3 : ∀ n ≥ 1, P (n + 2) = 2 / 3 * P (n + 1) + 1 / 9 * P n := by
  intro n hn
  obtain ⟨ha₁, hb₁⟩ := part2 (n + 1) (by omega)
  obtain ⟨ha₀, hb₀⟩ := part2 n hn
  rw [P_eq_add, P_eq_add, P_eq_add, ha₁, hb₁, ha₀, hb₀]
  ring

/-- α = (1 + √2)/3 は t² = (2/3)t + 1/9 の解。 -/
theorem alpha_sq : ((1 + √2) / 3) ^ 2 = 2 / 3 * ((1 + √2) / 3) + 1 / 9 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ring_nf
  rw [this]
  ring

/-- P₂ = 7/9 ≤ α（√2 ≥ 4/3 より）。 -/
theorem P_two_le : ((7 / 9 : ℚ) : ℝ) ≤ (1 + √2) / 3 := by
  have : (4 / 3 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  push_cast
  linarith

/-- (4) α = (1 + √2)/3 とおくと，1 以上のすべての整数 n に対して P_n ≤ α^(n-1)。 -/
theorem part4 : ∀ n ≥ 1, (P n : ℝ) ≤ ((1 + √2) / 3) ^ (n - 1) := by
  have key : ∀ n, (P (n + 1) : ℝ) ≤ ((1 + √2) / 3) ^ n ∧
      (P (n + 2) : ℝ) ≤ ((1 + √2) / 3) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨h₁, h₂, -⟩ := part1
      simp only [zero_add, pow_zero, pow_one, h₁, h₂, Rat.cast_one, le_refl, true_and]
      exact P_two_le
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (part3 (n + 1) (by omega))
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
      rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h
      rw [h, pow_succ, pow_succ, mul_assoc, ← sq, alpha_sq]
      have h₂ := ih.2
      rw [pow_succ] at h₂
      linarith [ih.1]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using (key k).1

namespace Alt.TransitionMatrix

open Matrix

/-- (2) より，n ≥ 1 に対して (a_{n+1}, b_{n+1})ᵀ = M (a_n, b_n)ᵀ
（M = (1/3)[[1, 1], [2, 1]] は推移行列）。 -/
theorem vec_succ (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    ![(a (n + 1) : K), (b (n + 1) : K)] =
      !![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3] *ᵥ ![(a n : K), (b n : K)] := by
  obtain ⟨ha, hb⟩ := part2 n hn
  rw [ha, hb]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- (a_{k+1}, b_{k+1})ᵀ = Mᵏ (a_1, b_1)ᵀ。 -/
theorem vec_eq (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    ![(a (k + 1) : K), (b (k + 1) : K)] =
      !![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3] ^ k *ᵥ ![(a 1 : K), (b 1 : K)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [vec_succ K (by omega), ih, mulVec_mulVec, ← pow_succ']

/-- P_{k+1} = a_{k+1} + b_{k+1} = (1, 1) Mᵏ (a_1, b_1)ᵀ。 -/
theorem P_eq_dot (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (P (k + 1) : K) =
      ![1, 1] ⬝ᵥ (!![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3] ^ k *ᵥ ![(a 1 : K), (b 1 : K)]) := by
  rw [← vec_eq, P_eq_add]
  simp [dotProduct, Fin.sum_univ_two]

/-- Cayley–Hamilton の定理：M の固有多項式は X² - (2/3)X - 1/9 なので，
M² = (2/3)M + (1/9)I。 -/
theorem M_sq (K : Type*) [Field K] [CharZero K] :
    !![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3] ^ 2 =
      (2 / 3 : K) • !![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3] + (1 / 9 : K) • 1 := by
  have h := aeval_self_charpoly (!![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3])
  have htr : (!![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3]).trace = 2 / 3 := by
    rw [trace_fin_two]; simp; norm_num
  have hdet : (!![(1 / 3 : K), 1 / 3; 2 / 3, 1 / 3]).det = -1 / 9 := by
    rw [det_fin_two]; simp; norm_num
  rw [charpoly_fin_two, htr, hdet] at h
  simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h
  rw [← sub_eq_zero, ← h]
  simp only [smul_mul_assoc, one_mul]
  module

/-- (3) 別解（推移行列）：P_{n+2} = (2/3)P_{n+1} + (1/9)P_n。 -/
theorem part3 : ∀ n ≥ 1, P (n + 2) = 2 / 3 * P (n + 1) + 1 / 9 * P n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := P_eq_dot ℚ (k + 2)
  rw [pow_add, M_sq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    ← pow_succ, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, ← P_eq_dot, ← P_eq_dot] at h
  simp only [Rat.cast_id, smul_eq_mul] at h
  rw [show k + 1 + 2 = k + 2 + 1 by omega, h]

/-- Mᵏ と固有ベクトル：A u = c u なら Aᵏ u = cᵏ u。 -/
theorem pow_mulVec_of_eigen {A : Matrix (Fin 2) (Fin 2) ℝ} {u : Fin 2 → ℝ} {c : ℝ}
    (h : A *ᵥ u = c • u) (k : ℕ) : A ^ k *ᵥ u = c ^ k • u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

/-- M の固有値 α = (1 + √2)/3 の固有ベクトルは (1, √2)ᵀ。 -/
theorem M_mulVec_alpha :
    !![(1 / 3 : ℝ), 1 / 3; 2 / 3, 1 / 3] *ᵥ ![1, √2] = ((1 + √2) / 3) • ![1, √2] := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

/-- M の固有値 β = (1 - √2)/3 の固有ベクトルは (1, -√2)ᵀ。 -/
theorem M_mulVec_beta :
    !![(1 / 3 : ℝ), 1 / 3; 2 / 3, 1 / 3] *ᵥ ![1, -√2] = ((1 - √2) / 3) • ![1, -√2] := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

/-- (a_1, b_1)ᵀ = (1/3, 2/3)ᵀ を固有ベクトルで表すと
((1 + √2)/6)(1, √2)ᵀ + ((1 - √2)/6)(1, -√2)ᵀ。 -/
theorem vec_one_eq :
    ![(a 1 : ℝ), (b 1 : ℝ)] = ((1 + √2) / 6) • ![1, √2] + ((1 - √2) / 6) • ![1, -√2] := by
  have ha : a 1 = 1 / 3 := by rw [a_succ 0, a_zero, b_zero]; norm_num
  have hb : b 1 = 2 / 3 := by rw [b_succ 0, a_zero, b_zero]; norm_num
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [ha, hb]
  ext i
  fin_cases i <;> simp <;> nlinarith

/-- M を対角化して，P_{k+1} = ((3 + 2√2)/6)αᵏ + ((3 - 2√2)/6)βᵏ。 -/
theorem P_eq (k : ℕ) :
    (P (k + 1) : ℝ) =
      (3 + 2 * √2) / 6 * ((1 + √2) / 3) ^ k + (3 - 2 * √2) / 6 * ((1 - √2) / 3) ^ k := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [P_eq_dot, vec_one_eq, mulVec_add, mulVec_smul, mulVec_smul,
    pow_mulVec_of_eigen M_mulVec_alpha, pow_mulVec_of_eigen M_mulVec_beta]
  simp [dotProduct, Fin.sum_univ_two]
  linear_combination (((1 + √2) / 3) ^ k + ((1 - √2) / 3) ^ k) / 6 * h2

/-- |β| ≤ α なので βᵏ ≤ αᵏ。 -/
theorem beta_pow_le (k : ℕ) : ((1 - √2) / 3) ^ k ≤ ((1 + √2) / 3) ^ k := by
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hab : |(1 - √2) / 3| ≤ (1 + √2) / 3 := by
    rw [abs_le]; constructor <;> linarith
  calc ((1 - √2) / 3) ^ k ≤ |((1 - √2) / 3) ^ k| := le_abs_self _
    _ = |(1 - √2) / 3| ^ k := abs_pow _ _
    _ ≤ ((1 + √2) / 3) ^ k := pow_le_pow_left₀ (abs_nonneg _) hab k

/-- (4) 別解（推移行列の対角化）：α = (1 + √2)/3 とおくと，1 以上のすべての整数 n に対して
P_n ≤ α^(n-1)。 -/
theorem part4 : ∀ n ≥ 1, (P n : ℝ) ≤ ((1 + √2) / 3) ^ (n - 1) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [P_eq, Nat.add_sub_cancel]
  -- αᵏ - P_{k+1} = ((3 - 2√2)/6)(αᵏ - βᵏ) ≥ 0
  have h : (0 : ℝ) ≤ 3 - 2 * √2 := by
    have : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  nlinarith [beta_pow_le k]

end Alt.TransitionMatrix

namespace Alt.Complement

/-- 余事象：P_n = 1 - (条件 (∗) が成り立たない移動の仕方の数)/3ⁿ。 -/
theorem P_eq_one_sub (n : ℕ) : P n = 1 - (#{s : Fin n → Move | ¬Cond s} : ℚ) / 3 ^ n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Move))) Cond
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, show Fintype.card Move = 3 from rfl] at h
  have h3 : (3 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold P prob
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h3]
  exact_mod_cast h

/-- 時刻 1 ではどの移動でも条件 (∗) は成り立つ。 -/
theorem cond_one : ∀ s : Fin 1 → Move, Cond s := by
  decide

/-- 時刻 2 までに条件 (∗) が破れるのは，(x + 1, y) への移動が 2 回続くか，(x, y + 1) への移動が
2 回続くとき。 -/
theorem not_cond_two_iff : ∀ s : Fin 2 → Move,
    ¬Cond s ↔ (s 0 = .right ∧ s 1 = .right) ∨ (s 0 = .up ∧ s 1 = .up) := by
  decide

/-- 時刻 3 までに条件 (∗) が破れるのは，最初の 2 回で破れるか，最初の 2 回が (x + 1, y + 1) と
(x + 1, y) への移動 1 回ずつ（順は 2 通り）で 3 回目が (x + 1, y) への移動のとき，または
(x, y + 1) について同様のとき。 -/
theorem not_cond_three_iff : ∀ s : Fin 3 → Move,
    ¬Cond s ↔ (s 0 = .right ∧ s 1 = .right) ∨ (s 0 = .up ∧ s 1 = .up) ∨
      ((s 0 = .diag ∧ s 1 = .right ∨ s 0 = .right ∧ s 1 = .diag) ∧ s 2 = .right) ∨
      ((s 0 = .diag ∧ s 1 = .up ∨ s 0 = .up ∧ s 1 = .diag) ∧ s 2 = .up) := by
  decide

/-- 時刻 1 までに条件 (∗) が破れる移動の仕方はない。 -/
theorem card_not_cond_one : #{s : Fin 1 → Move | ¬Cond s} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun s _ h ↦ h (cond_one s)

/-- 時刻 2 までに条件 (∗) が破れる移動の仕方は 2 通り。 -/
theorem card_not_cond_two : #{s : Fin 2 → Move | ¬Cond s} = 2 := by
  rw [filter_congr fun s _ ↦ not_cond_two_iff s]
  decide

/-- 時刻 3 までに条件 (∗) が破れる移動の仕方は，最初の 2 回で破れるもの 2 · 3 通り（3 回目は任意）と，
3 回目で初めて破れるもの 2 · 2 通りの計 10 通り。 -/
theorem card_not_cond_three : #{s : Fin 3 → Move | ¬Cond s} = 10 := by
  rw [filter_congr fun s _ ↦ not_cond_three_iff s]
  decide

/-- (1) 別解（余事象）：P₁ = 1，P₂ = 7/9，P₃ = 17/27。 -/
theorem part1 : P 1 = 1 ∧ P 2 = 7 / 9 ∧ P 3 = 17 / 27 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [P_eq_one_sub, card_not_cond_one]; norm_num
  · rw [P_eq_one_sub, card_not_cond_two]; norm_num
  · rw [P_eq_one_sub, card_not_cond_three]; norm_num

end Alt.Complement

namespace Alt.GeneralTerm

/-- 解と係数の関係：α = (1 + √2)/3，β = (1 - √2)/3 について α + β = 2/3，αβ = -1/9
（α，β は t² = (2/3)t + 1/9 の 2 解）。 -/
theorem add_eq_and_mul_eq :
    (1 + √2) / 3 + (1 - √2) / 3 = (2 / 3 : ℝ) ∧
      (1 + √2) / 3 * ((1 - √2) / 3) = (-1 / 9 : ℝ) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · ring
  · linear_combination (-1 / 9 : ℝ) * h2

/-- c + d = 2/3，cd = -1/9 のとき，(3) の漸化式は P_{n+2} - cP_{n+1} = d(P_{n+1} - cP_n) と
変形できる（(c, d) = (α, β)，(β, α) に使う）。 -/
theorem P_sub_succ {c d : ℝ} (hs : c + d = 2 / 3) (hp : c * d = -1 / 9) {n : ℕ} (hn : 1 ≤ n) :
    (P (n + 2) : ℝ) - c * P (n + 1) = d * ((P (n + 1) : ℝ) - c * P n) := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (part3 n hn)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
  linear_combination h - (P (n + 1) : ℝ) * hs + (P n : ℝ) * hp

/-- {P_{k+2} - cP_{k+1}} は公比 d の等比数列なので，P_{k+2} - cP_{k+1} = dᵏ(P₂ - cP₁)。 -/
theorem P_sub_eq_pow {c d : ℝ} (hs : c + d = 2 / 3) (hp : c * d = -1 / 9) (k : ℕ) :
    (P (k + 2) : ℝ) - c * P (k + 1) = d ^ k * ((P 2 : ℝ) - c * P 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := P_sub_succ hs hp (n := k + 1) (by omega)
    rw [show k + 1 + 1 = k + 2 by omega] at h ⊢
    rw [h, ih, pow_succ]
    ring

/-- c + d = 2/3，cd = -1/9 のとき，P₂ - cP₁ = 7/9 - c = (3/2)d²(d - c)。 -/
theorem P_two_sub {c d : ℝ} (hs : c + d = 2 / 3) (hp : c * d = -1 / 9) :
    (P 2 : ℝ) - c * P 1 = 3 / 2 * d ^ 2 * (d - c) := by
  obtain ⟨h₁, h₂, -⟩ := part1
  rw [h₁, h₂]
  have hc : c = 2 / 3 - d := by linarith
  subst hc
  -- d は t² = (2/3)t + 1/9 の解
  have hd : d ^ 2 = 2 / 3 * d + 1 / 9 := by linear_combination -hp
  push_cast
  linear_combination (-3 * d - 1) * hd

/-- 一般項：1 以上の整数 n に対して P_n = (3/2)(α^(n+1) + β^(n+1))。 -/
theorem P_eq {n : ℕ} (hn : 1 ≤ n) :
    (P n : ℝ) = 3 / 2 * (((1 + √2) / 3) ^ (n + 1) + ((1 - √2) / 3) ^ (n + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hs, hp⟩ := add_eq_and_mul_eq
  have hs' : (1 - √2) / 3 + (1 + √2) / 3 = (2 / 3 : ℝ) := by linarith
  have hp' : (1 - √2) / 3 * ((1 + √2) / 3) = (-1 / 9 : ℝ) := by linarith
  -- P_{k+2} - αP_{k+1} = βᵏ(P₂ - αP₁)，P_{k+2} - βP_{k+1} = αᵏ(P₂ - βP₁)
  have hα := P_sub_eq_pow hs hp k
  have hβ := P_sub_eq_pow hs' hp' k
  rw [P_two_sub hs hp] at hα
  rw [P_two_sub hs' hp'] at hβ
  -- 辺々引いて α - β (≠ 0) で割る
  have hne : (1 + √2) / 3 - (1 - √2) / 3 ≠ (0 : ℝ) := by
    have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  apply mul_left_cancel₀ hne
  linear_combination hβ - hα

/-- α^(n-1) - P_n = (3/2)β²(α^(n-1) - β^(n-1))（n = k + 1 として，(3/2)(α² + β²) = 1 を使う）。 -/
theorem pow_sub_P (k : ℕ) :
    ((1 + √2) / 3) ^ k - (P (k + 1) : ℝ) =
      3 / 2 * ((1 - √2) / 3) ^ 2 * (((1 + √2) / 3) ^ k - ((1 - √2) / 3) ^ k) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq : ((1 + √2) / 3) ^ 2 + ((1 - √2) / 3) ^ 2 = (2 / 3 : ℝ) := by
    linear_combination (2 / 9 : ℝ) * h2
  rw [P_eq (by omega)]
  linear_combination (-3 / 2 * ((1 + √2) / 3) ^ k) * hsq

/-- (4) 別解（3項間漸化式の一般項）：α = (1 + √2)/3 とおくと，1 以上のすべての整数 n に対して
P_n ≤ α^(n-1)。 -/
theorem part4 : ∀ n ≥ 1, (P n : ℝ) ≤ ((1 + √2) / 3) ^ (n - 1) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  -- |β| ≤ α より βᵏ ≤ αᵏ
  have h := Alt.TransitionMatrix.beta_pow_le k
  have : 0 ≤ 3 / 2 * ((1 - √2) / 3) ^ 2 * (((1 + √2) / 3) ^ k - ((1 - √2) / 3) ^ k) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h)
  linarith [pow_sub_P k]

end Alt.GeneralTerm

end NyushiMath.Nagoya.Y2026.Common.StripRandomWalk
