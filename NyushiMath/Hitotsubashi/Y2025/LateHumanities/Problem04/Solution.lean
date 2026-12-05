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

/-- 同値な事象の確率は等しい。 -/
theorem prob_congr {E F : (Fin 7 → Bool) → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ s, E s ↔ F s) : prob E = prob F := by
  unfold prob
  rw [Finset.filter_congr fun s _ ↦ h s]

/-- 1 回の移動量は +1 か -1。 -/
theorem move_eq_one_or (b : Bool) : move b = 1 ∨ move b = -1 := by
  cases b <;> simp [move]

/-- 0 回移動させた後の P は原点にある。 -/
theorem pos_zero (s : Fin 7 → Bool) : pos s 0 = 0 := by
  simp [pos]

/-- k + 1 回目の移動の後の位置は，k 回目の後の位置に k + 1 回目の移動量を足したもの。 -/
theorem pos_succ (s : Fin 7 → Bool) {k : ℕ} (hk : k < 7) :
    pos s (k + 1) = pos s k + move (s ⟨k, hk⟩) := by
  have : (Finset.univ.filter fun i : Fin 7 ↦ i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin 7 ↦ i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [pos, pos, this, Finset.sum_insert (by simp), add_comm]

/-- k 回移動させた後の P の位置の偶奇は k の偶奇と一致する（1 回の移動で位置が ±1 変わる）。 -/
theorem pos_emod_two (s : Fin 7 → Bool) {k : ℕ} (hk : k ≤ 7) : pos s k % 2 = (k : ℤ) % 2 := by
  induction k with
  | zero => simp [pos_zero]
  | succ k ih =>
    have h := ih (by omega)
    have hm := move_eq_one_or (s ⟨k, by omega⟩)
    rw [pos_succ s (by omega)]
    push_cast
    omega

/-- k 回移動させた後の P の位置は k 以下。 -/
theorem pos_le (s : Fin 7 → Bool) {k : ℕ} (hk : k ≤ 7) : pos s k ≤ k := by
  induction k with
  | zero => simp [pos_zero]
  | succ k ih =>
    have h := ih (by omega)
    have hm := move_eq_one_or (s ⟨k, by omega⟩)
    rw [pos_succ s (by omega)]
    push_cast
    omega

/-- P が 3 にあるのは 3 回目，5 回目，7 回目の後のいずれか（位置の偶奇は回数の偶奇と一致し，
3 に達するには 3 回以上かかる）。 -/
theorem pos_eq_three_odd (s : Fin 7 → Bool) {k : ℕ} (hk : k ≤ 7) (h : pos s k = 3) :
    k = 3 ∨ k = 5 ∨ k = 7 := by
  have h₁ := pos_emod_two s hk
  have h₂ := pos_le s hk
  rw [h] at h₁ h₂
  omega

/-- 終了時に P が 3 にあるのは，3 回目，5 回目，7 回目のいずれかで終了して 3 にあるとき。 -/
theorem pos_moves_eq_three_iff (s : Fin 7 → Bool) :
    pos s (moves s) = 3 ↔ (moves s = 3 ∧ pos s 3 = 3) ∨ (moves s = 5 ∧ pos s 5 = 3) ∨
      (moves s = 7 ∧ pos s 7 = 3) := by
  constructor
  · intro h
    rcases pos_eq_three_odd s (moves_le s) h with hk | hk | hk <;> rw [hk] at h ⊢ <;> simp [h]
  · rintro (⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩) <;> rw [hk] <;> exact h

/-- n 回目までに 3 にも -2 にも達していなければ，n 回目の後の P は -1 以上 2 以下にある
（1 回に ±1 しか動かないので，3 や -2 を飛び越えられない）。 -/
theorem pos_mem_of_alive (s : Fin 7 → Bool) {n : ℕ} (hn : n ≤ 7)
    (h : ∀ j : ℕ, j ≤ n → pos s j ≠ 3 ∧ pos s j ≠ -2) : -1 ≤ pos s n ∧ pos s n ≤ 2 := by
  induction n with
  | zero => simp [pos_zero]
  | succ n ih =>
    have h₁ := ih (by omega) fun j hj ↦ h j (by omega)
    have h₂ := h (n + 1) le_rfl
    have hm := move_eq_one_or (s ⟨n, by omega⟩)
    rw [pos_succ s (by omega)] at h₂ ⊢
    omega

/-- n 回目までの位置は，n + 1 回目以降の硬貨の出方によらない。 -/
theorem pos_update (s : Fin 7 → Bool) {n k : ℕ} (hn : n < 7) (hk : k ≤ n) (b : Bool) :
    pos (Function.update s ⟨n, hn⟩ b) k = pos s k := by
  unfold pos
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne]
  rintro rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

/-- n + 1 回目の硬貨の出方によらない事象 Q について，Q が起こって n + 1 回目が b である出方の
数の 2 倍は，Q が起こる出方の数（n + 1 回目の表裏を入れ替えると 1 対 1 に対応する）。 -/
theorem card_filter_and_coin {n : ℕ} (hn : n < 7) (Q : (Fin 7 → Bool) → Prop) [DecidablePred Q]
    (hQ : ∀ s c, Q (Function.update s ⟨n, hn⟩ c) ↔ Q s) (b : Bool) :
    (Finset.univ.filter fun s ↦ Q s ∧ s ⟨n, hn⟩ = b).card * 2 =
      (Finset.univ.filter Q).card := by
  set i : Fin 7 := ⟨n, hn⟩
  have hflip : (Finset.univ.filter fun s ↦ Q s ∧ s i = b).card =
      (Finset.univ.filter fun s ↦ Q s ∧ s i = !b).card := by
    refine Finset.card_nbij' (fun s ↦ Function.update s i (!s i))
      (fun s ↦ Function.update s i (!s i)) ?_ ?_ ?_ ?_ <;> intro s hs <;>
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢ <;>
      simp [hQ, hs]
  have hsplit : Finset.univ.filter Q = (Finset.univ.filter fun s ↦ Q s ∧ s i = b) ∪
      (Finset.univ.filter fun s ↦ Q s ∧ s i = !b) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases s i <;> cases b <;> simp
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun s _ h₁ h₂ ↦ by
    cases b <;> simp_all), ← hflip]
  ring

set_option quotPrecheck false in
/-- `N(n, x)`：n 回目までの移動で P が 3 にも -2 にも達せず，n 回目の後に x にある出方の数
（n 回目までの経路の数に，残り 7 - n 回の出方 2^(7 - n) 通りを掛けたもの）。 -/
local notation "N(" n ", " x ")" =>
  Finset.card (Finset.filter (fun s : Fin 7 → Bool ↦
    (∀ j : ℕ, j ≤ n → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s n = x) Finset.univ)

/-- n 回目までに 3 にも -2 にも達せず m = n + 1 回目の後に y にある出方の数の 2 倍は，
n 回目の後に y - 1 にある出方（m 回目が表）と y + 1 にある出方（m 回目が裏）の数の和。 -/
theorem card_step {n m : ℕ} (hm : m = n + 1) (hn : n < 7) {y a b : ℤ} (ha : a = y - 1)
    (hb : b = y + 1) :
    (Finset.univ.filter fun s ↦
        (∀ j : ℕ, j ≤ n → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s m = y).card * 2 =
      N(n, a) + N(n, b) := by
  subst hm ha hb
  have hQ (x : ℤ) (s : Fin 7 → Bool) (c : Bool) :
      ((∀ j : ℕ, j ≤ n → pos (Function.update s ⟨n, hn⟩ c) j ≠ 3 ∧
          pos (Function.update s ⟨n, hn⟩ c) j ≠ -2) ∧
        pos (Function.update s ⟨n, hn⟩ c) n = x) ↔
      ((∀ j : ℕ, j ≤ n → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s n = x) := by
    rw [pos_update s hn le_rfl]
    exact and_congr_left' (forall₂_congr fun j hj ↦ by rw [pos_update s hn hj])
  have hsplit : (Finset.univ.filter fun s ↦
        (∀ j : ℕ, j ≤ n → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s (n + 1) = y) =
      (Finset.univ.filter fun s ↦
        ((∀ j : ℕ, j ≤ n → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s n = y - 1) ∧ s ⟨n, hn⟩ = true) ∪
      (Finset.univ.filter fun s ↦
        ((∀ j : ℕ, j ≤ n → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s n = y + 1) ∧ s ⟨n, hn⟩ = false) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, pos_succ s hn]
    cases s ⟨n, hn⟩ <;>
      simp only [move, ne_eq, Int.reduceNeg, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        and_false, and_true, false_or, or_false, and_congr_right_iff] <;>
      intro <;> omega
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun s _ h₁ h₂ ↦ by
    simp_all), add_mul, card_filter_and_coin hn _ (hQ _), card_filter_and_coin hn _ (hQ _)]

/-- m = n + 1 回目の後に 3 でも -2 でもない y にあれば，m 回目までに 3, -2 に達しない
出方の数の 2 倍は，n 回目の後に y - 1, y + 1 にある出方の数の和（経路の数の漸化式）。 -/
theorem card_alive_succ {n m : ℕ} (hm : m = n + 1) (hn : n < 7) {y a b : ℤ} (hy₁ : y ≠ 3)
    (hy₂ : y ≠ -2) (ha : a = y - 1) (hb : b = y + 1) :
    N(m, y) * 2 = N(n, a) + N(n, b) := by
  rw [← card_step hm hn ha hb]
  congr 2
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨fun j hj ↦ h j (by omega), h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun j hj ↦ ?_, h'⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact h j (by omega)
    · rw [h']
      exact ⟨hy₁, hy₂⟩

/-- 3 にも -2 にも達していない P は -1 以上 2 以下にあるので，それ以外の x では `N(n, x) = 0`。 -/
theorem card_alive_eq_zero {n : ℕ} (hn : n ≤ 7) {x : ℤ} (hx : x < -1 ∨ 2 < x) : N(n, x) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s - ⟨h, rfl⟩
  have := pos_mem_of_alive s hn h
  omega

/-- 0 回目：P は原点にあり，経路は 1 通り（7 回の出方と合わせて 2⁷ 通り）。 -/
theorem card_alive_zero : N(0, 0) = 1 * 2 ^ 7 := by
  rw [Finset.filter_true_of_mem fun s _ ↦ ⟨fun j hj ↦ by
    rw [Nat.le_zero.1 hj, pos_zero]; norm_num, pos_zero s⟩]
  simp

/-- 0 回目に P は原点にあるので，0 以外の x では `N(0, x) = 0`。 -/
theorem card_alive_zero_of_ne {x : ℤ} (hx : x ≠ 0) : N(0, x) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s - ⟨-, rfl⟩
  exact hx (pos_zero s)

/-- 1 回目の後：1, -1 にある経路はそれぞれ 1 通り。 -/
theorem card_alive_one : N(1, 1) = 1 * 2 ^ 6 ∧ N(1, -1) = 1 * 2 ^ 6 := by
  have h₁ := card_alive_succ (n := 0) (m := 1) (y := 1) (a := 0) (b := 2) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := card_alive_succ (n := 0) (m := 1) (y := -1) (a := -2) (b := 0) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := card_alive_zero
  have z₁ := card_alive_zero_of_ne (x := 2) (by norm_num)
  have z₂ := card_alive_zero_of_ne (x := -2) (by norm_num)
  omega

/-- 2 回目の後：2 にある経路は 1 通り（1 から），0 にある経路は 2 通り（-1, 1 から）。 -/
theorem card_alive_two : N(2, 2) = 1 * 2 ^ 5 ∧ N(2, 0) = 2 * 2 ^ 5 := by
  have h₁ := card_alive_succ (n := 1) (m := 2) (y := 2) (a := 1) (b := 3) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := card_alive_succ (n := 1) (m := 2) (y := 0) (a := -1) (b := 1) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := card_alive_one
  have z := card_alive_eq_zero (n := 1) (x := 3) (by norm_num) (by norm_num)
  omega

/-- 3 回目の後：1 にある経路は 2 + 1 = 3 通り，-1 にある経路は 2 通り（-2 からは来られない）。 -/
theorem card_alive_three : N(3, 1) = 3 * 2 ^ 4 ∧ N(3, -1) = 2 * 2 ^ 4 := by
  have h₁ := card_alive_succ (n := 2) (m := 3) (y := 1) (a := 0) (b := 2) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := card_alive_succ (n := 2) (m := 3) (y := -1) (a := -2) (b := 0) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := card_alive_two
  have z := card_alive_eq_zero (n := 2) (x := -2) (by norm_num) (by norm_num)
  omega

/-- 4 回目の後：2 にある経路は 3 通り（3 からは来られない），0 にある経路は 2 + 3 = 5 通り。 -/
theorem card_alive_four : N(4, 2) = 3 * 2 ^ 3 ∧ N(4, 0) = 5 * 2 ^ 3 := by
  have h₁ := card_alive_succ (n := 3) (m := 4) (y := 2) (a := 1) (b := 3) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := card_alive_succ (n := 3) (m := 4) (y := 0) (a := -1) (b := 1) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := card_alive_three
  have z := card_alive_eq_zero (n := 3) (x := 3) (by norm_num) (by norm_num)
  omega

/-- 5 回目の後：1 にある経路は 5 + 3 = 8 通り，-1 にある経路は 5 通り。 -/
theorem card_alive_five : N(5, 1) = 8 * 2 ^ 2 ∧ N(5, -1) = 5 * 2 ^ 2 := by
  have h₁ := card_alive_succ (n := 4) (m := 5) (y := 1) (a := 0) (b := 2) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := card_alive_succ (n := 4) (m := 5) (y := -1) (a := -2) (b := 0) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := card_alive_four
  have z := card_alive_eq_zero (n := 4) (x := -2) (by norm_num) (by norm_num)
  omega

/-- 6 回目の後：2 にある経路は 8 通り，0 にある経路は 5 + 8 = 13 通り。 -/
theorem card_alive_six : N(6, 2) = 8 * 2 ^ 1 ∧ N(6, 0) = 13 * 2 ^ 1 := by
  have h₁ := card_alive_succ (n := 5) (m := 6) (y := 2) (a := 1) (b := 3) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := card_alive_succ (n := 5) (m := 6) (y := 0) (a := -1) (b := 1) rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := card_alive_five
  have z := card_alive_eq_zero (n := 5) (x := 3) (by norm_num) (by norm_num)
  omega

/-- P を 4 回移動させるのは，3 回目までに 3 にも -2 にも達せず，4 回目の後に -2 にあるとき
（4 回目の後の位置は偶数なので 3 ではない）。 -/
theorem moves_eq_four_iff (s : Fin 7 → Bool) :
    moves s = 4 ↔ (∀ j : ℕ, j ≤ 3 → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s 4 = -2 := by
  have hp := pos_emod_two s (k := 4) (by norm_num)
  rw [moves_eq_iff]
  constructor
  · rintro ⟨h₄, h⟩
    exact ⟨fun j hj ↦ by have := h j (by omega); omega, by omega⟩
  · rintro ⟨h, h₄⟩
    exact ⟨Or.inl (Or.inr h₄), fun j hj ↦ by have := h j (by omega); omega⟩

/-- (1) の数え上げ：4 回目に初めて終了するのは，3 回目の後に -1 にあって 4 回目に裏が出るとき。
3 回目の後に -1 にある経路は 2 通りなので，残り 3 回の出方と合わせて 2 · 2³ = 16 通り。 -/
theorem card_moves_eq_four : (Finset.univ.filter fun s ↦ moves s = 4).card = 16 := by
  rw [Finset.filter_congr fun s _ ↦ moves_eq_four_iff s]
  have h := card_step (n := 3) (m := 4) (y := -2) (a := -3) (b := -1) rfl (by norm_num)
    (by norm_num) (by norm_num)
  have h₃ := card_alive_three
  have z := card_alive_eq_zero (n := 3) (x := -3) (by norm_num) (by norm_num)
  omega

/-- m 回目に終了して 3 にあるのは，m - 1 回目までに 3 にも -2 にも達せず，m 回目の後に 3 に
あるとき。 -/
theorem moves_eq_and_pos_eq_three_iff (s : Fin 7 → Bool) {k m : ℕ} (hm : m = k + 1)
    (hk : m ≤ 7) :
    moves s = m ∧ pos s m = 3 ↔ (∀ j : ℕ, j ≤ k → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s m = 3 := by
  rw [moves_eq_iff]
  constructor
  · rintro ⟨⟨-, h⟩, h₃⟩
    exact ⟨fun j hj ↦ by have := h j (by omega); omega, h₃⟩
  · rintro ⟨h, h₃⟩
    exact ⟨⟨Or.inl (Or.inl h₃), fun j hj ↦ by have := h j (by omega); omega⟩, h₃⟩

/-- 3 回目に終了して 3 にある確率は 1/8：2 回目の後に 2 にある経路 1 通りから 3 回目に表が出て，
残り 4 回の出方と合わせて 1 · 2⁴ = 16 通り。 -/
theorem prob_three_at_three : prob (fun s ↦ moves s = 3 ∧ pos s 3 = 3) = 1 / 8 := by
  rw [prob_congr fun s ↦ moves_eq_and_pos_eq_three_iff s (k := 2) (m := 3) rfl (by norm_num)]
  have : (Finset.univ.filter fun s ↦
      (∀ j : ℕ, j ≤ 2 → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s 3 = 3).card = 16 := by
    have h := card_step (n := 2) (m := 3) (y := 3) (a := 2) (b := 4) rfl (by norm_num)
      (by norm_num) (by norm_num)
    have h₃ := card_alive_two
    have z := card_alive_eq_zero (n := 2) (x := 4) (by norm_num) (by norm_num)
    omega
  rw [prob, this]
  norm_num

/-- 5 回目に終了して 3 にある確率は 3/32：4 回目の後に 2 にある経路 3 通りから 5 回目に表が出て，
残り 2 回の出方と合わせて 3 · 2² = 12 通り。 -/
theorem prob_three_at_five : prob (fun s ↦ moves s = 5 ∧ pos s 5 = 3) = 3 / 32 := by
  rw [prob_congr fun s ↦ moves_eq_and_pos_eq_three_iff s (k := 4) (m := 5) rfl (by norm_num)]
  have : (Finset.univ.filter fun s ↦
      (∀ j : ℕ, j ≤ 4 → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s 5 = 3).card = 12 := by
    have h := card_step (n := 4) (m := 5) (y := 3) (a := 2) (b := 4) rfl (by norm_num)
      (by norm_num) (by norm_num)
    have h₃ := card_alive_four
    have z := card_alive_eq_zero (n := 4) (x := 4) (by norm_num) (by norm_num)
    omega
  rw [prob, this]
  norm_num

/-- 7 回目に終了して 3 にある確率は 1/16：6 回目の後に 2 にある経路 8 通りから 7 回目に表が
出る 8 通り。 -/
theorem prob_three_at_seven : prob (fun s ↦ moves s = 7 ∧ pos s 7 = 3) = 1 / 16 := by
  rw [prob_congr fun s ↦ moves_eq_and_pos_eq_three_iff s (k := 6) (m := 7) rfl le_rfl]
  have : (Finset.univ.filter fun s ↦
      (∀ j : ℕ, j ≤ 6 → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s 7 = 3).card = 8 := by
    have h := card_step (n := 6) (m := 7) (y := 3) (a := 2) (b := 4) rfl (by norm_num)
      (by norm_num) (by norm_num)
    have h₃ := card_alive_six
    have z := card_alive_eq_zero (n := 6) (x := 4) (by norm_num) (by norm_num)
    omega
  rw [prob, this]
  norm_num

/-- P を 7 回移動させるのは，6 回目までの移動で P が 3 にも -2 にも達しないとき。 -/
theorem moves_eq_seven_iff (s : Fin 7 → Bool) :
    moves s = 7 ↔ ∀ j : ℕ, j ≤ 6 → pos s j ≠ 3 ∧ pos s j ≠ -2 := by
  rw [moves_eq_iff]
  constructor
  · rintro ⟨-, h⟩ j hj
    have := h j (by omega)
    tauto
  · intro h
    refine ⟨Or.inr rfl, fun j hj ↦ ?_⟩
    have := h j (by omega)
    omega

/-- (3) の数え上げ：6 回目までに 3 にも -2 にも達しなければ 6 回目の後の位置は 0 か 2
（-1 以上 2 以下の偶数）。0 にある経路 13 通りと 2 にある経路 8 通りの計 21 通りで，
7 回目の出方と合わせて 42 通り。 -/
theorem card_moves_eq_seven :
    (Finset.univ.filter fun s ↦ ∀ j : ℕ, j ≤ 6 → pos s j ≠ 3 ∧ pos s j ≠ -2).card = 42 := by
  have hsplit : (Finset.univ.filter fun s ↦ ∀ j : ℕ, j ≤ 6 → pos s j ≠ 3 ∧ pos s j ≠ -2) =
      (Finset.univ.filter fun s ↦ (∀ j : ℕ, j ≤ 6 → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s 6 = 0) ∪
      (Finset.univ.filter fun s ↦ (∀ j : ℕ, j ≤ 6 → pos s j ≠ 3 ∧ pos s j ≠ -2) ∧ pos s 6 = 2) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      have h₁ := pos_mem_of_alive s (by norm_num) h
      have h₂ := pos_emod_two s (k := 6) (by norm_num)
      rcases (show pos s 6 = 0 ∨ pos s 6 = 2 by omega) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun s _ h₁ h₂ ↦ by
    have := h₁.2; have := h₂.2; omega)]
  have h₃ := card_alive_six
  omega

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
