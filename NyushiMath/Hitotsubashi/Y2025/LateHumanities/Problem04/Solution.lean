module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem04/README.md)

硬貨を 7 回投げた結果を `s : Fin 7 → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2⁷ 通りの結果はどれも同様に確からしい。
試行が 7 回より前に終了するときも 7 回目まで硬貨を投げると考え，終了後に投げた結果は
試行に影響しないとする。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem04

/-- 1 回の操作で P を動かす量：表が出れば +1，裏が出れば -1。 -/
def move (b : Bool) : ℤ := if b then 1 else -1

/-- 原点 0 から始めて，P を k 回移動させた後の P の位置：1 回目から k 回目までの移動量の和。 -/
def pos (s : Fin 7 → Bool) (k : ℕ) : ℤ := ∑ i : Fin 7 with i.val < k, move (s i)

/-- P を移動させた回数：P が 3 または -2 に移動したとき，もしくは移動させた回数が 7 回に
なったときに終了するので，pos s k = 3 または pos s k = -2 または k = 7 となる最小の k
（k = 0 では P は原点にあるので終了しない）。 -/
def moves (s : Fin 7 → Bool) : ℕ :=
  Nat.find (p := fun k ↦ (pos s k = 3 ∨ pos s k = -2) ∨ k = 7) ⟨7, Or.inr rfl⟩

/-- 事象 E の確率：2⁷ 通りの硬貨の出方のうち E が起こるものの割合。 -/
def prob (E : (Fin 7 → Bool) → Prop) [DecidablePred E] : ℚ :=
  ((Finset.univ.filter E).card : ℚ) / 2 ^ 7


/-- P を移動させた回数が k であるのは，k 回目の移動の後に初めて終了条件を満たすとき。 -/
theorem moves_eq_iff (s : Fin 7 → Bool) (k : ℕ) :
    moves s = k ↔ ((pos s k = 3 ∨ pos s k = -2) ∨ k = 7) ∧
      ∀ j < k, ¬((pos s j = 3 ∨ pos s j = -2) ∨ j = 7) := by
  unfold moves
  rw [Nat.find_eq_iff]

/-- P を移動させる回数は 7 回以下。 -/
theorem moves_le (s : Fin 7 → Bool) : moves s ≤ 7 :=
  Nat.find_min' _ (Or.inr rfl)

/-- 互いに排反な事象の和の確率は，それぞれの確率の和。 -/
theorem prob_or {E F : (Fin 7 → Bool) → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ s, E s → ¬F s) : prob (fun s ↦ E s ∨ F s) = prob E + prob F := by
  unfold prob
  rw [Finset.filter_or, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun s _ ↦ h s), Nat.cast_add, add_div]

/-- k 回移動させた後の P の位置の偶奇は k の偶奇と一致する。特に P が 3 にあるのは奇数回目。 -/
theorem pos_eq_three_odd (s : Fin 7 → Bool) {k : ℕ} (hk : k ≤ 7) (h : pos s k = 3) :
    k = 3 ∨ k = 5 ∨ k = 7 := by
  have : ∀ s : Fin 7 → Bool, ∀ k < 8, pos s k = 3 → k = 3 ∨ k = 5 ∨ k = 7 := by
    decide +kernel
  exact this s k (by omega) h

/-- (1) の数え上げ：4 回目に初めて終了するのは，1, 2, 3, 4 回目の位置が ±1, 0, -1, -2 となる
2 通りで，残り 3 回の出方と合わせて 16 通り。 -/
theorem card_moves_eq_four : (Finset.univ.filter fun s ↦ moves s = 4).card = 16 := by
  simp only [moves_eq_iff]
  decide +kernel

/-- 同値な事象の確率は等しい。 -/
theorem prob_congr {E F : (Fin 7 → Bool) → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ s, E s ↔ F s) : prob E = prob F := by
  unfold prob
  rw [Finset.filter_congr fun s _ ↦ h s]

/-- 終了時に P が 3 にあるのは，3 回目，5 回目，7 回目のいずれかで終了して 3 にあるとき。 -/
theorem pos_moves_eq_three_iff (s : Fin 7 → Bool) :
    pos s (moves s) = 3 ↔ (moves s = 3 ∧ pos s 3 = 3) ∨ (moves s = 5 ∧ pos s 5 = 3) ∨
      (moves s = 7 ∧ pos s 7 = 3) := by
  constructor
  · intro h
    rcases pos_eq_three_odd s (moves_le s) h with hk | hk | hk <;> rw [hk] at h ⊢ <;> simp [h]
  · rintro (⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩) <;> rw [hk] <;> exact h

/-- 3 回目に終了して 3 にある確率は 1/8（3 回続けて表）。 -/
theorem prob_three_at_three : prob (fun s ↦ moves s = 3 ∧ pos s 3 = 3) = 1 / 8 := by
  have : (Finset.univ.filter fun s ↦ moves s = 3 ∧ pos s 3 = 3).card = 16 := by
    simp only [moves_eq_iff]
    decide +kernel
  rw [prob, this]
  norm_num

/-- 5 回目に終了して 3 にある確率は 3/32（4 回目に 2 にあり，5 回目に表。途中で 3, -2 に
達しない 4 回の出方は 3 通り）。 -/
theorem prob_three_at_five : prob (fun s ↦ moves s = 5 ∧ pos s 5 = 3) = 3 / 32 := by
  have : (Finset.univ.filter fun s ↦ moves s = 5 ∧ pos s 5 = 3).card = 12 := by
    simp only [moves_eq_iff]
    decide +kernel
  rw [prob, this]
  norm_num

/-- 7 回目に終了して 3 にある確率は 1/16（6 回目に 2 にあり，7 回目に表。途中で 3, -2 に
達しない 6 回の出方は 8 通り）。 -/
theorem prob_three_at_seven : prob (fun s ↦ moves s = 7 ∧ pos s 7 = 3) = 1 / 16 := by
  have : (Finset.univ.filter fun s ↦ moves s = 7 ∧ pos s 7 = 3).card = 8 := by
    simp only [moves_eq_iff]
    decide +kernel
  rw [prob, this]
  norm_num

/-- P を 7 回移動させるのは，6 回目までの移動で P が 3 にも -2 にも達しないとき。 -/
theorem moves_eq_seven_iff (s : Fin 7 → Bool) :
    moves s = 7 ↔ ∀ j < 7, pos s j ≠ 3 ∧ pos s j ≠ -2 := by
  rw [moves_eq_iff]
  constructor
  · rintro ⟨-, h⟩ j hj
    have := h j hj
    tauto
  · intro h
    refine ⟨Or.inr rfl, fun j hj ↦ ?_⟩
    have := h j hj
    omega

/-- 6 回目までの移動で P が 3 にも -2 にも達しない出方は，6 回分で 21 通り，
7 回目の出方と合わせて 42 通り。 -/
theorem card_moves_eq_seven :
    (Finset.univ.filter fun s ↦ ∀ j : ℕ, j < 7 → pos s j ≠ 3 ∧ pos s j ≠ -2).card = 42 := by
  decide +kernel

/-- (1) P をちょうど 4 回移動させる確率は 1/8 である。 -/
theorem part1 : prob (fun s ↦ moves s = 4) = 1 / 8 := by
  rw [prob, card_moves_eq_four]
  norm_num

/-- (2) 試行を終了したときに P が 3 にある確率は 9/32 である。 -/
theorem part2 : prob (fun s ↦ pos s (moves s) = 3) = 9 / 32 := by
  rw [prob_congr pos_moves_eq_three_iff, prob_or, prob_or, prob_three_at_three,
    prob_three_at_five, prob_three_at_seven]
  · norm_num
  · rintro s ⟨h₁, -⟩ ⟨h₂, -⟩
    omega
  · rintro s ⟨h₁, -⟩ (⟨h₂, -⟩ | ⟨h₂, -⟩) <;> omega

/-- (3) P を 7 回移動させる確率は 21/64 である。 -/
theorem part3 : prob (fun s ↦ moves s = 7) = 21 / 64 := by
  rw [prob_congr moves_eq_seven_iff, prob, card_moves_eq_seven]
  norm_num

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem04
