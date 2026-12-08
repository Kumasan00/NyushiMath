module

public import Mathlib

/-!
# 硬貨とさいころによる数直線上の点の移動（東北大学 2025年度入試 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/CoinDiceWalk/README.md)

試行 (∗) を n 回繰り返した結果は `ω : Fin n → Outcome` で表す（`ω i` は i + 1 回目の結果）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.CoinDiceWalk

open Finset

/-- 試行 (∗) の 1 回の結果：表（`heads`），または裏が出てさいころの目が d + 1（`tails d`）。 -/
inductive Outcome
  | heads
  | tails (d : Fin 6)
  deriving DecidableEq, Fintype

/-- 試行 (∗) の 1 回の結果の確率：表は 1/2，裏が出て目が d + 1 は 1/2 · 1/6。 -/
def weight : Outcome → ℚ
  | .heads => 1 / 2
  | .tails _ => 1 / 2 * (1 / 6)

/-- 試行 (∗) で点 P を進める量：表なら +1，裏でさいころの目 d + 1 が奇数なら +1，
偶数なら -2。 -/
def step : Outcome → ℤ
  | .heads => 1
  | .tails d => if Odd ((d : ℕ) + 1) then 1 else -2

/-- 原点を出発して，試行 (∗) を n 回繰り返した結果が ω のときの点 P の位置：各回に進める量の
和。 -/
def pos {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, step (ω i)

/-- 試行 (∗) を n 回繰り返したときに点 P が原点にもどっている確率：n 回後の位置が 0 になる
結果の列 ω それぞれの確率（各回の確率の積）の和。 -/
def p (n : ℕ) : ℚ := ∑ ω : Fin n → Outcome with pos ω = 0, ∏ i, weight (ω i)

/-- 試行 (∗) の結果についての和は，表の場合と裏で目が 1, …, 6 の場合の和。 -/
theorem sum_outcome {M : Type*} [AddCommMonoid M] (f : Outcome → M) :
    ∑ o, f o = f .heads + ∑ d : Fin 6, f (.tails d) := by
  let e : Option (Fin 6) ≃ Outcome :=
    { toFun := fun o ↦ o.elim .heads .tails
      invFun := fun o ↦ match o with | .heads => none | .tails d => some d
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }
  rw [← e.sum_comp, Fintype.sum_option]
  rfl

/-- 1 回の試行で点 P は +1 か -2 だけ進む。 -/
theorem step_eq_one_or (o : Outcome) : step o = 1 ∨ step o = -2 := by
  cases o with
  | heads => simp [step]
  | tails d => simp only [step]; split_ifs <;> simp

/-- 1 回の試行で点 P が -2 だけ進む確率は 1/4。 -/
theorem sum_weight_back : ∑ o with step o = -2, weight o = 1 / 4 := by
  rw [sum_filter, sum_outcome]
  simp [Fin.sum_univ_six, step, weight]
  norm_num

/-- 1 回の試行で点 P が +1 だけ進む確率は 3/4。 -/
theorem sum_weight_forward : ∑ o with ¬step o = -2, weight o = 3 / 4 := by
  rw [sum_filter, sum_outcome]
  simp [Fin.sum_univ_six, step, weight]
  norm_num

/-- n 回後の位置は，-2 進んだ回数を k として n - 3k。 -/
theorem pos_eq {n : ℕ} (ω : Fin n → Outcome) :
    pos ω = n - 3 * #{i | step (ω i) = -2} := by
  have h (i : Fin n) : step (ω i) = 1 - 3 * if step (ω i) = -2 then 1 else 0 := by
    rcases step_eq_one_or (ω i) with h | h <;> simp [h]
  rw [pos, sum_congr rfl fun i _ ↦ h i, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- -2 進む回がちょうど s である結果の列の確率は (1/4)^|s| (3/4)^(n - |s|)。 -/
theorem sum_back_eq {n : ℕ} (s : Finset (Fin n)) :
    ∑ ω : Fin n → Outcome with ({i | step (ω i) = -2} : Finset (Fin n)) = s,
        ∏ i, weight (ω i) = (1 / 4) ^ #s * (3 / 4) ^ (n - #s) := by
  have : ({ω : Fin n → Outcome | ({i | step (ω i) = -2} : Finset (Fin n)) = s} : Finset _) =
      Fintype.piFinset fun i ↦ ({o | step o = -2 ↔ i ∈ s} : Finset Outcome) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
  rw [this, ← prod_univ_sum]
  have h (i : Fin n) :
      ∑ o with step o = -2 ↔ i ∈ s, weight o = if i ∈ s then 1 / 4 else 3 / 4 := by
    by_cases hi : i ∈ s <;> simp [hi, sum_weight_back, sum_weight_forward]
  rw [prod_congr rfl fun i _ ↦ h i, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
    univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
    card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]

/-- -2 進む回数がちょうど k 回である確率は nCk (1/4)^k (3/4)^(n - k)。 -/
theorem sum_card_back_eq (n k : ℕ) :
    ∑ ω : Fin n → Outcome with #{i | step (ω i) = -2} = k, ∏ i, weight (ω i) =
      n.choose k * (1 / 4) ^ k * (3 / 4) ^ (n - k) := by
  rw [← sum_fiberwise_of_maps_to (g := fun ω : Fin n → Outcome ↦
    ({i | step (ω i) = -2} : Finset (Fin n))) (t := powersetCard k univ)
    (fun ω hω ↦ mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hω).2⟩)]
  have h (s : Finset (Fin n)) (hs : s ∈ powersetCard k univ) :
      ∑ ω ∈ ({ω : Fin n → Outcome | #{i | step (ω i) = -2} = k} : Finset _) with
        ({i | step (ω i) = -2} : Finset (Fin n)) = s, ∏ i, weight (ω i) =
        (1 / 4) ^ k * (3 / 4) ^ (n - k) := by
    have hk := (mem_powersetCard.1 hs).2
    rw [filter_filter, ← hk, ← sum_back_eq s]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- n 回後に点 P が原点にあるのは，-2 進んだ回数 k が 3k = n を満たすとき。 -/
theorem pos_eq_zero_iff {n : ℕ} (ω : Fin n → Outcome) :
    pos ω = 0 ↔ 3 * #{i | step (ω i) = -2} = n := by
  rw [pos_eq]
  omega

/-- 3k 回後に点 P が原点にある確率は 3kCk (1/4)^k (3/4)^(2k)。 -/
theorem p_three_mul (k : ℕ) :
    p (3 * k) = (3 * k).choose k * (1 / 4) ^ k * (3 / 4) ^ (2 * k) := by
  have : 3 * k - k = 2 * k := by omega
  rw [p, ← this, ← sum_card_back_eq]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, pos_eq_zero_iff]
  omega

/-- (1) 試行 (∗) を 3 回繰り返したときに点 P が原点にもどっている確率は 27/64。 -/
theorem part1 : p 3 = 27 / 64 := by
  rw [show 3 = 3 * 1 from rfl, p_three_mul]
  norm_num [Nat.choose]

/-- (2) 試行 (∗) を 6 回繰り返したときに点 P が原点にもどっている確率は 1215/4096。 -/
theorem part2 : p 6 = 1215 / 4096 := by
  rw [show 6 = 3 * 2 from rfl, p_three_mul]
  norm_num [Nat.choose]

/-- (3) n が 3 で割り切れない正の整数のとき，試行 (∗) を n 回繰り返したときに点 P が原点に
もどっている確率は 0。 -/
theorem part3 (n : ℕ) (_hn : 0 < n) (h3 : ¬3 ∣ n) : p n = 0 := by
  rw [p, sum_eq_zero]
  intro ω hω
  rw [mem_filter, pos_eq_zero_iff] at hω
  exact absurd ⟨_, hω.2.symm⟩ h3

namespace Alt.GeneratingFunction

/-! 位置の母関数：x の整数べきの多項式（ローラン多項式）で，x^m の係数を「位置 m にある確率」と
する。`AddMonoidAlgebra.single m c` は c x^m を表す。 -/

open AddMonoidAlgebra

/-- 1 回の試行の母関数は (3/4)x + (1/4)x^(-2)。 -/
theorem sum_single_step :
    ∑ o, (single (step o) (weight o) : AddMonoidAlgebra ℚ ℤ) =
      single 1 (3 / 4) + single (-2) (1 / 4) := by
  rw [sum_outcome, Fin.sum_univ_six]
  apply coeff_injective
  ext m
  simp only [step, weight, Fin.val_zero, Fin.val_one, Fin.val_two, coeff_add, coeff_single,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  norm_num
  split_ifs <;> norm_num

/-- n 回の試行の母関数は 1 回の母関数の n 乗で，その x^m の係数は位置が m になる結果の列の
確率の和。 -/
theorem pow_sum_single_step (n : ℕ) :
    (∑ o, (single (step o) (weight o) : AddMonoidAlgebra ℚ ℤ)) ^ n =
      ∑ ω : Fin n → Outcome, single (pos ω) (∏ i, weight (ω i)) := by
  rw [Fintype.sum_pow]
  simp only [prod_single, pos]

/-- 原点にもどっている確率は ((3/4)x + (1/4)x^(-2))^n の定数項。 -/
theorem p_eq_coeff (n : ℕ) :
    p n = ((single 1 (3 / 4) + single (-2) (1 / 4) : AddMonoidAlgebra ℚ ℤ) ^ n).coeff 0 := by
  rw [← sum_single_step, pow_sum_single_step, coeff_sum, Finset.sum_apply', p, sum_filter]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [coeff_single, Finsupp.single_apply]

/-- 二項定理より，((3/4)x + (1/4)x^(-2))^n の定数項は，x の指数 m - 2(n - m) が 0 になる m に
ついての nCm (3/4)^m (1/4)^(n - m) の和。 -/
theorem coeff_pow (n : ℕ) :
    ((single 1 (3 / 4) + single (-2) (1 / 4) : AddMonoidAlgebra ℚ ℤ) ^ n).coeff 0 =
      ∑ m ∈ range (n + 1) with 3 * m = 2 * n,
        (n.choose m : ℚ) * (3 / 4) ^ m * (1 / 4) ^ (n - m) := by
  rw [add_pow, coeff_sum, Finset.sum_apply', sum_filter]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm := mem_range.1 hm
  rw [single_pow, single_pow, single_mul_single, natCast_def, single_mul_single, coeff_single,
    Finsupp.single_apply]
  simp only [nsmul_eq_mul, mul_one, add_zero, Nat.cast_sub (by omega : m ≤ n)]
  split_ifs <;> first | rfl | ring1 | (exfalso; omega)

/-- (1) 別解（母関数）：原点にもどっている確率は ((3/4)x + (1/4)x^(-2))^3 の定数項で，27/64。 -/
theorem part1 : p 3 = 27 / 64 := by
  rw [p_eq_coeff, coeff_pow, show {m ∈ range (3 + 1) | 3 * m = 2 * 3} = {2} by decide]
  norm_num [Nat.choose]

/-- (2) 別解（母関数）：原点にもどっている確率は ((3/4)x + (1/4)x^(-2))^6 の定数項で，
1215/4096。 -/
theorem part2 : p 6 = 1215 / 4096 := by
  rw [p_eq_coeff, coeff_pow, show {m ∈ range (6 + 1) | 3 * m = 2 * 6} = {4} by decide]
  norm_num [Nat.choose]

/-- (3) 別解（母関数）：n が 3 で割り切れないとき，原点にもどっている確率である
((3/4)x + (1/4)x^(-2))^n の定数項は 0。 -/
theorem part3 (n : ℕ) (_hn : 0 < n) (h3 : ¬3 ∣ n) : p n = 0 := by
  rw [p_eq_coeff, coeff_pow, sum_eq_zero]
  intro m hm
  have := (mem_filter.1 hm).2
  omega

end Alt.GeneratingFunction

namespace Alt.Congruence

/-- 1 回の試行で進む量 +1，-2 は，3 を法としてどちらも 1。 -/
theorem step_cast (o : Outcome) : (step o : ZMod 3) = 1 := by
  rcases step_eq_one_or o with h | h <;> rw [h] <;> decide

/-- n 回後の位置は，3 を法として n。 -/
theorem pos_cast {n : ℕ} (ω : Fin n → Outcome) : (pos ω : ZMod 3) = n := by
  rw [pos, Int.cast_sum, sum_congr rfl fun i _ ↦ step_cast (ω i), sum_const, card_univ,
    Fintype.card_fin, nsmul_one]

/-- (3) 別解（合同式）：位置は 3 を法として n と合同なので，n が 3 で割り切れなければ原点に
もどらず，確率は 0。 -/
theorem part3 (n : ℕ) (_hn : 0 < n) (h3 : ¬3 ∣ n) : p n = 0 := by
  rw [p, sum_eq_zero]
  intro ω hω
  have h := pos_cast ω
  rw [(mem_filter.1 hω).2, Int.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff] at h
  exact absurd h h3

end Alt.Congruence

end NyushiMath.Tohoku.Y2025.Common.CoinDiceWalk
