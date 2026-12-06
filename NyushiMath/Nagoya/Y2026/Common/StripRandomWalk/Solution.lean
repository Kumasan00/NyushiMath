module

public import Mathlib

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
  rw [card_filter, ← (Fin.snocEquiv fun _ ↦ Move).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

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

end NyushiMath.Nagoya.Y2026.Common.StripRandomWalk
