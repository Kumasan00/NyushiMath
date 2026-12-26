module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 日本医科大学 2025年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem01/README.md)

さいころを n 回投げた結果を目の列 `ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果で，
出た目は `ω i + 1`）。6ⁿ 通りの列はどれも同様に確からしい。箱は `Fin 3` で番号付けし，`b : Fin 3` は
箱 b + 1 を表す（箱 1，箱 2，箱 3 が順に `0`，`1`，`2`）。3 つの箱の中の球を `s : Fin 3 → Ball` で表す
（`s b` は箱 b + 1 の中の球）。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem01

open Finset

/-- 球の色：白，黒。 -/
inductive Ball
  | white
  | black
  deriving DecidableEq

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 出た目 n に応じた 1 回の操作：操作の前の箱の中の球が s のときの，操作の後の箱の中の球。
(i) n = 1，2，3 の場合，箱 n の中の球が白球なら黒球と入れかえる（ほかの箱はそのまま）。
(ii) n = 4，5 の場合，黒球が入っているすべての箱の球を白球と入れかえる。
(iii) n = 6 の場合，白球が入っているすべての箱の球を黒球と入れかえる。
どの場合も，入れかえる球がなければ何も操作をしない（s のまま）。 -/
def operate (d : Fin 6) (s : Fin 3 → Ball) : Fin 3 → Ball := fun b ↦
  if face d ≤ 3 then
    if face d = (b : ℕ) + 1 ∧ s b = .white then .black else s b
  else if face d ≤ 5 then
    if s b = .black then .white else s b
  else
    if s b = .white then .black else s b

/-- さいころを n 回投げた目の列が ω のときの箱の中の球：どの箱にも白球が入った状態から出発し，
n - 1 回目までの目（`Fin.init ω`）で決まる状態に，n 回目の目（`ω (Fin.last _)`）に応じた操作を
行う。 -/
def boxes : {n : ℕ} → (Fin n → Fin 6) → Fin 3 → Ball
  | 0, _ => fun _ ↦ .white
  | n + 1, ω => operate (ω (Fin.last n)) (boxes (Fin.init ω))

/-- 事象 E の確率：さいころを 3 回投げた結果の 6³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ 3

/-- 問4 の対象：箱 1 の中の球が黒球であるという条件のもとで，箱 3 の中の球が白球である
条件付き確率。 -/
def condProb : ℚ :=
  prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 2 = .white) / prob (fun ω ↦ boxes ω 0 = .black)

/-- 最後の 1 回の目 d で場合分けする：n + 1 回投げた後の箱の中の球が E を満たす目の列の個数は，
n 回投げた後に d の目の操作をすると E を満たす目の列の個数の，6 通りの d についての和。 -/
theorem card_boxes_succ (n : ℕ) (E : (Fin 3 → Ball) → Prop) [DecidablePred E] :
    #{ω : Fin (n + 1) → Fin 6 | E (boxes ω)} =
      ∑ d, #{τ : Fin n → Fin 6 | E (operate d (boxes τ))} := by
  rw [NyushiMath.card_filter_snoc]
  simp [boxes]

/-- n + 1 回投げた後に 3 つの箱の中の球がすべて白球であるのは，最後に 4，5 の目が出たときで，
2・6ⁿ 通り。 -/
theorem card_www_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | ∀ b, boxes ω b = .white} = 2 * 6 ^ n := by
  have hU : 6 ^ n = ∑ _τ : Fin n → Fin 6, 1 := by simp
  rw [card_boxes_succ n fun s ↦ ∀ b, s b = .white, hU]
  simp only [card_filter, mul_sum, Fin.sum_univ_six, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  cases h0 : boxes τ 0 <;> cases h1 : boxes τ 1 <;> cases h2 : boxes τ 2 <;>
    simp [operate, face, Fin.forall_fin_succ, h0, h1, h2]

/-- n + 1 回投げた後に箱 1 だけが黒球であるのは，n 回投げた後に，すべて白球か箱 1 だけが黒球で，
最後に 1 の目が出たとき。 -/
theorem card_bww_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 |
        boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white} =
      #{τ : Fin n → Fin 6 | ∀ b, boxes τ b = .white} +
      #{τ : Fin n → Fin 6 | boxes τ 0 = .black ∧ boxes τ 1 = .white ∧ boxes τ 2 = .white} := by
  rw [card_boxes_succ n fun s ↦ s 0 = .black ∧ s 1 = .white ∧ s 2 = .white]
  simp only [card_filter, Fin.sum_univ_six, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  cases h0 : boxes τ 0 <;> cases h1 : boxes τ 1 <;> cases h2 : boxes τ 2 <;>
    simp [operate, face, Fin.forall_fin_succ, h0, h1, h2]

/-- n + 1 回投げた後に箱 2 だけが黒球であるのは，n 回投げた後に，すべて白球か箱 2 だけが黒球で，
最後に 2 の目が出たとき。 -/
theorem card_wbw_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 |
        boxes ω 0 = .white ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white} =
      #{τ : Fin n → Fin 6 | ∀ b, boxes τ b = .white} +
      #{τ : Fin n → Fin 6 | boxes τ 0 = .white ∧ boxes τ 1 = .black ∧ boxes τ 2 = .white} := by
  rw [card_boxes_succ n fun s ↦ s 0 = .white ∧ s 1 = .black ∧ s 2 = .white]
  simp only [card_filter, Fin.sum_univ_six, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  cases h0 : boxes τ 0 <;> cases h1 : boxes τ 1 <;> cases h2 : boxes τ 2 <;>
    simp [operate, face, Fin.forall_fin_succ, h0, h1, h2]

/-- n + 1 回投げた後に箱 1，箱 2 だけが黒球であるのは，n 回投げた後に，箱 2 だけが黒球で最後に
1 の目が出たとき，箱 1 だけが黒球で最後に 2 の目が出たとき，箱 1，箱 2 だけが黒球で最後に
1，2 の目が出たとき。 -/
theorem card_bbw_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 |
        boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white} =
      #{τ : Fin n → Fin 6 | boxes τ 0 = .white ∧ boxes τ 1 = .black ∧ boxes τ 2 = .white} +
      #{τ : Fin n → Fin 6 | boxes τ 0 = .black ∧ boxes τ 1 = .white ∧ boxes τ 2 = .white} +
      2 * #{τ : Fin n → Fin 6 |
        boxes τ 0 = .black ∧ boxes τ 1 = .black ∧ boxes τ 2 = .white} := by
  rw [card_boxes_succ n fun s ↦ s 0 = .black ∧ s 1 = .black ∧ s 2 = .white]
  simp only [card_filter, mul_sum, Fin.sum_univ_six, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  cases h0 : boxes τ 0 <;> cases h1 : boxes τ 1 <;> cases h2 : boxes τ 2 <;>
    simp [operate, face, h0, h1, h2]

/-- n + 1 回投げた後に箱 1 の中の球が黒球であるのは，最後に 1，6 の目が出たときと，n 回投げた後に
箱 1 の中の球が黒球で最後に 2，3 の目が出たとき。 -/
theorem card_black_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | boxes ω 0 = .black} =
      2 * 6 ^ n + 2 * #{τ : Fin n → Fin 6 | boxes τ 0 = .black} := by
  have hU : 6 ^ n = ∑ _τ : Fin n → Fin 6, 1 := by simp
  rw [card_boxes_succ n fun s ↦ s 0 = .black, hU]
  simp only [card_filter, mul_sum, Fin.sum_univ_six, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  cases h0 : boxes τ 0 <;> simp [operate, face, h0]

/-- 3 回投げた後に箱 1 だけが黒球であるのは 15 通り（1 回，2 回，3 回投げた後で 1，3，15 通り）。 -/
theorem card_bww_three :
    #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white} = 15 := by
  rw [card_bww_succ, card_bww_succ, card_bww_succ, card_www_succ, card_www_succ]
  simp [boxes]

/-- 3 回投げた後に箱 1，箱 2 だけが黒球であるのは 10 通り（1 回，2 回，3 回投げた後で 0，2，10 通り）。
-/
theorem card_bbw_three :
    #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white} = 10 := by
  rw [card_bbw_succ, card_bbw_succ, card_bbw_succ, card_wbw_succ, card_wbw_succ, card_bww_succ,
    card_bww_succ, card_www_succ]
  simp [boxes]

/-- 3 回投げた後に箱 1 の中の球が黒球であるのは 104 通り（1 回，2 回，3 回投げた後で
2，16，104 通り）。 -/
theorem card_black_three : #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black} = 104 := by
  rw [card_black_succ, card_black_succ, card_black_succ]
  simp [boxes]

/-- 3 回投げた後に箱 1 の中の球が黒球で箱 3 の中の球が白球であるのは，箱 2 の中の球の色で分けて
10 + 15 = 25 通り。 -/
theorem card_black_white_three :
    #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 2 = .white} = 25 := by
  have h : #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 2 = .white} =
      #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white} +
      #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white} := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ ↦ ?_
    cases h1 : boxes ω 1 <;> simp
  rw [h, card_bbw_three, card_bww_three]

/-- 問1 (ア)/(イ) 箱 1，箱 2，箱 3 の中の球がすべて白球である確率は 1/3。 -/
theorem part1 : prob (fun ω ↦ ∀ b, boxes ω b = .white) = 1 / 3 := by
  rw [prob, card_www_succ]
  norm_num

/-- 問2 (ウ)/(エ) 箱 1，箱 2 の中の球が共に黒球で，箱 3 の中の球が白球である確率は 5/108。 -/
theorem part2 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white) = 5 / 108 := by
  rw [prob, card_bbw_three]
  norm_num

/-- 問3 (オ)/(カ) 箱 1 の中の球が黒球で，箱 2，箱 3 の中の球が共に白球である確率は 5/72。 -/
theorem part3 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white) = 5 / 72 := by
  rw [prob, card_bww_three]
  norm_num

/-- 問4 (キ)/(ク) 箱 1 の中の球が黒球であるという条件のもとで，箱 3 の中の球が白球である確率は
25/104。 -/
theorem part4 : condProb = 25 / 104 := by
  rw [condProb, prob, prob, card_black_white_three, card_black_three]
  norm_num

namespace Alt.InclusionExclusion

/-- 箱の集合 S（空でない）の中の球がすべて白球である列の個数の漸化式：n + 1 回投げた後にそうなるのは，
最後に 4，5 の目が出たときと，n 回投げた後にそうなっていて，最後に S に入らない箱の番号の目が
出たとき。 -/
theorem card_white_succ (n : ℕ) (S : Finset (Fin 3)) (hS : S.Nonempty) :
    #{ω : Fin (n + 1) → Fin 6 | ∀ b ∈ S, boxes ω b = .white} =
      2 * 6 ^ n + #Sᶜ * #{τ : Fin n → Fin 6 | ∀ b ∈ S, boxes τ b = .white} := by
  -- 1，2，3 の目（箱 c の番号の目）：c が S に入らず，操作の前に S の箱がすべて白球のときに限る。
  have h₁ (c : Fin 3) (s : Fin 3 → Ball) :
      (∀ b ∈ S, operate (c.castLE (by decide)) s b = .white) ↔
        c ∈ Sᶜ ∧ ∀ b ∈ S, s b = .white := by
    have h (b : Fin 3) : operate (c.castLE (by decide)) s b = .white ↔ c ≠ b ∧ s b = .white := by
      have hc : (c : ℕ) + 1 ≤ 3 := c.isLt
      cases hb : s b <;> simp [operate, face, hb, hc, Fin.ext_iff]
    simp only [h, mem_compl]
    exact ⟨fun H ↦ ⟨fun hc ↦ (H c hc).1 rfl, fun b hb ↦ (H b hb).2⟩,
      fun H b hb ↦ ⟨fun hc ↦ H.1 (hc ▸ hb), H.2 b hb⟩⟩
  -- 4，5 の目：必ずすべて白球になる。
  have h₂ (s : Fin 3 → Ball) (b : Fin 3) : operate 3 s b = .white ∧ operate 4 s b = .white := by
    cases hb : s b <;> simp [operate, face, hb]
  -- 6 の目：すべて黒球になる。
  have h₃ (s : Fin 3 → Ball) : ¬∀ b ∈ S, operate 5 s b = .white := by
    obtain ⟨b, hb⟩ := hS
    intro H
    have := H b hb
    cases hs : s b <;> simp [operate, face, hs] at this
  rw [card_boxes_succ n fun s ↦ ∀ b ∈ S, s b = .white,
    Fin.sum_univ_add (a := 3) (b := 3), add_comm]
  congr 1
  · rw [Fin.sum_univ_three]
    change #{τ | ∀ b ∈ S, operate 3 (boxes τ) b = .white} +
      #{τ | ∀ b ∈ S, operate 4 (boxes τ) b = .white} +
      #{τ | ∀ b ∈ S, operate 5 (boxes τ) b = .white} = _
    simp [h₂, h₃, two_mul]
  · change ∑ c : Fin 3, #{τ | ∀ b ∈ S, operate (c.castLE (by decide)) (boxes τ) b = .white} = _
    have h₄ (c : Fin 3) : #{τ : Fin n → Fin 6 | c ∈ Sᶜ ∧ ∀ b ∈ S, boxes τ b = .white} =
        if c ∈ Sᶜ then #{τ : Fin n → Fin 6 | ∀ b ∈ S, boxes τ b = .white} else 0 := by
      split_ifs with hc <;> simp only [hc, true_and, false_and, filter_false, card_empty]
    simp only [h₁, h₄]
    rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]

/-- 3 回投げた後に，箱の集合 S（空でない）の中の球がすべて白球であるのは，S に入らない箱が k 個のとき
72 + 12k + 2k² + k³ 通り。 -/
theorem card_white_three (S : Finset (Fin 3)) (hS : S.Nonempty) :
    #{ω : Fin 3 → Fin 6 | ∀ b ∈ S, boxes ω b = .white} =
      72 + 12 * #Sᶜ + 2 * #Sᶜ ^ 2 + #Sᶜ ^ 3 := by
  rw [card_white_succ 2 S hS, card_white_succ 1 S hS, card_white_succ 0 S hS]
  simp only [boxes, implies_true, filter_true, card_univ, Fintype.card_unique]
  ring

/-- 3 回投げた後に，指定した 1 つの箱 b の中の球が白球であるのは 112 通り。 -/
theorem card_white_one (b : Fin 3) : #{ω : Fin 3 → Fin 6 | boxes ω b = .white} = 112 := by
  simpa [card_compl] using card_white_three {b} (by simp)

/-- 3 回投げた後に，指定した 2 つの箱 b，c の中の球が共に白球であるのは 87 通り。 -/
theorem card_white_two {b c : Fin 3} (h : b ≠ c) :
    #{ω : Fin 3 → Fin 6 | boxes ω b = .white ∧ boxes ω c = .white} = 87 := by
  have hc : #({b, c} : Finset (Fin 3))ᶜ = 1 := by rw [card_compl, card_pair h, Fintype.card_fin]
  have h₃ := card_white_three {b, c} (by simp)
  rw [hc] at h₃
  simpa using h₃

/-- 3 回投げた後に，3 つの箱の中の球がすべて白球であるのは 72 通り。 -/
theorem card_white_all : #{ω : Fin 3 → Fin 6 | ∀ b, boxes ω b = .white} = 72 := by
  simpa using card_white_three univ univ_nonempty

/-- 問1 (ア)/(イ) 別解（包除原理）：箱 1，箱 2，箱 3 の中の球がすべて白球である確率は 1/3。 -/
theorem part1 : prob (fun ω ↦ ∀ b, boxes ω b = .white) = 1 / 3 := by
  rw [prob, card_white_all]
  norm_num

/-- 問2 (ウ)/(エ) 別解（包除原理）：箱 1，箱 2 の中の球が共に黒球で，箱 3 の中の球が白球である確率は
5/108。箱 3 が白球の列から，箱 1 と箱 3，箱 2 と箱 3 が白球の列を除き，すべて白球の列を戻す。 -/
theorem part2 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white) = 5 / 108 := by
  have h : #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white} +
      (#{ω : Fin 3 → Fin 6 | boxes ω 0 = .white ∧ boxes ω 2 = .white} +
        #{ω : Fin 3 → Fin 6 | boxes ω 1 = .white ∧ boxes ω 2 = .white}) =
      #{ω : Fin 3 → Fin 6 | boxes ω 2 = .white} +
        #{ω : Fin 3 → Fin 6 | ∀ b, boxes ω b = .white} := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ ↦ ?_
    cases h0 : boxes ω 0 <;> cases h1 : boxes ω 1 <;> cases h2 : boxes ω 2 <;>
      simp [Fin.forall_fin_succ, h0, h1, h2]
  rw [card_white_two (by decide), card_white_two (by decide), card_white_one,
    card_white_all] at h
  rw [prob, Nat.eq_sub_of_add_eq h]
  norm_num

/-- 問3 (オ)/(カ) 別解（包除原理）：箱 1 の中の球が黒球で，箱 2，箱 3 の中の球が共に白球である確率は
5/72。箱 2，箱 3 が白球の列から，すべて白球の列を除く。 -/
theorem part3 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white) = 5 / 72 := by
  have h : #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white} +
      #{ω : Fin 3 → Fin 6 | ∀ b, boxes ω b = .white} =
      #{ω : Fin 3 → Fin 6 | boxes ω 1 = .white ∧ boxes ω 2 = .white} := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ ↦ ?_
    cases h0 : boxes ω 0 <;> cases h1 : boxes ω 1 <;> cases h2 : boxes ω 2 <;>
      simp [Fin.forall_fin_succ, h0, h1, h2]
  rw [card_white_two (by decide), card_white_all] at h
  rw [prob, Nat.eq_sub_of_add_eq h]
  norm_num

/-- 問4 (キ)/(ク) 別解（包除原理）：箱 1 の中の球が黒球であるという条件のもとで，箱 3 の中の球が白球
である確率は 25/104。箱 1 が黒球の列は全体から箱 1 が白球の列を，箱 1 が黒球で箱 3 が白球の列は
箱 3 が白球の列から箱 1，箱 3 が白球の列を除いて数える。 -/
theorem part4 : condProb = 25 / 104 := by
  have h : #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 2 = .white} +
      #{ω : Fin 3 → Fin 6 | boxes ω 0 = .white ∧ boxes ω 2 = .white} =
      #{ω : Fin 3 → Fin 6 | boxes ω 2 = .white} := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ ↦ ?_
    cases h0 : boxes ω 0 <;> simp
  have h' : #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black} +
      #{ω : Fin 3 → Fin 6 | boxes ω 0 = .white} = 6 ^ 3 := by
    have hU : 6 ^ 3 = ∑ _ω : Fin 3 → Fin 6, 1 := by simp
    rw [hU]
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ ↦ ?_
    cases h0 : boxes ω 0 <;> simp
  rw [card_white_two (by decide), card_white_one] at h
  rw [card_white_one] at h'
  rw [condProb, prob, prob, Nat.eq_sub_of_add_eq h, Nat.eq_sub_of_add_eq h']
  norm_num

end Alt.InclusionExclusion

namespace Alt.LastReset

/-- 箱の中の球が s の状態から，1，2，3 の目だけが k 回出た後の箱の中の球（`τ i` は i + 1 回目に出た
番号の箱）：番号が出た箱は黒球になり，ほかの箱はそのまま。 -/
def paint (s : Fin 3 → Ball) {k : ℕ} (τ : Fin k → Fin 3) : Fin 3 → Ball := fun b ↦
  if ∃ i, τ i = b then .black else s b

/-- 1，2，3 の目が 1 回も出ていなければ，箱の中の球はそのまま。 -/
theorem paint_zero (s : Fin 3 → Ball) (τ : Fin 0 → Fin 3) : paint s τ = s := by
  ext b
  simp [paint]

/-- 1，2，3 の目が出たときの操作は，その番号の箱だけを黒球にする。 -/
theorem paint_operate (c : Fin 3) (s : Fin 3 → Ball) {k : ℕ} (τ : Fin k → Fin 3) :
    paint (operate (c.castLE (by decide)) s) τ = paint s (Fin.cons c τ : Fin (k + 1) → Fin 3) := by
  have hc : (c : ℕ) + 1 ≤ 3 := c.isLt
  ext b
  by_cases hτ : ∃ i, τ i = b
  · simp [paint, Fin.exists_fin_succ, hτ]
  · by_cases hb : c = b
    · subst hb
      cases hs : s c <;> simp [paint, Fin.exists_fin_succ, operate, face, hc, hs]
    · have hb' : ¬(c : ℕ) = b := fun h ↦ hb (Fin.ext h)
      simp [paint, Fin.exists_fin_succ, operate, face, hc, hτ, hb, hb']

/-- 4，5，6 の目が出たときの一斉操作の後は，それまでの状態によらず，4，5 ならすべて白球，6 なら
すべて黒球になる。 -/
theorem operate_reset (s : Fin 3 → Ball) :
    operate 3 s = (fun _ ↦ .white) ∧ operate 4 s = (fun _ ↦ .white) ∧
      operate 5 s = fun _ ↦ .black := by
  refine ⟨?_, ?_, ?_⟩ <;> ext b <;> cases hs : s b <;> simp [operate, face, hs]

/-- n + 1 回投げた後に 1，2，3 の目だけが k 回続く列を，n + 1 回目の目で分ける：4，5，6 の目なら，
そこが最後の一斉操作で，その前の n 回は何でもよく，最後の状態はその後の k 回だけで決まる。
1，2，3 の目なら，n 回投げた後に 1，2，3 の目だけが k + 1 回続く列になる。 -/
theorem sum_card_succ (n k : ℕ) (E : (Fin 3 → Ball) → Prop) [DecidablePred E] :
    ∑ τ : Fin k → Fin 3, #{σ : Fin (n + 1) → Fin 6 | E (paint (boxes σ) τ)} =
      6 ^ n * (2 * #{τ : Fin k → Fin 3 | E (paint (fun _ ↦ .white) τ)} +
        #{τ : Fin k → Fin 3 | E (paint (fun _ ↦ .black) τ)}) +
      ∑ τ : Fin (k + 1) → Fin 3, #{σ : Fin n → Fin 6 | E (paint (boxes σ) τ)} := by
  -- n + 1 回目の目 d で分け，1，2，3 の目と 4，5，6 の目の和に分ける。
  have h (τ : Fin k → Fin 3) : #{σ : Fin (n + 1) → Fin 6 | E (paint (boxes σ) τ)} =
      ∑ c : Fin 3, #{σ : Fin n → Fin 6 |
          E (paint (boxes σ) (Fin.cons c τ : Fin (k + 1) → Fin 3))} +
        6 ^ n * (2 * (if E (paint (fun _ ↦ .white) τ) then 1 else 0) +
          if E (paint (fun _ ↦ .black) τ) then 1 else 0) := by
    rw [card_boxes_succ n fun s ↦ E (paint s τ), Fin.sum_univ_add (a := 3) (b := 3)]
    congr 1
    · exact sum_congr rfl fun c _ ↦ by
        simp only [← paint_operate]
        rfl
    · rw [Fin.sum_univ_three]
      change #{σ | E (paint (operate 3 (boxes σ)) τ)} + #{σ | E (paint (operate 4 (boxes σ)) τ)} +
        #{σ | E (paint (operate 5 (boxes σ)) τ)} = _
      simp only [operate_reset, card_filter, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, smul_eq_mul]
      ring
  -- 1，2，3 の目 c のあとに τ が続く列は，1，2，3 の目だけの k + 1 回の列。
  have h' : ∑ τ : Fin (k + 1) → Fin 3, #{σ : Fin n → Fin 6 | E (paint (boxes σ) τ)} =
      ∑ τ : Fin k → Fin 3, ∑ c : Fin 3, #{σ : Fin n → Fin 6 |
        E (paint (boxes σ) (Fin.cons c τ : Fin (k + 1) → Fin 3))} := by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) ↦ Fin 3).sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl
  rw [h', sum_congr rfl fun τ _ ↦ h τ, sum_add_distrib, add_comm, ← mul_sum, sum_add_distrib,
    ← mul_sum, card_filter, card_filter]

/-- 3 回の列を，最後に 4，5，6 の目が出た回（なし，1 回目，2 回目，3 回目）で分けて数える。 -/
theorem card_boxes_three (E : (Fin 3 → Ball) → Prop) [DecidablePred E] :
    #{ω : Fin 3 → Fin 6 | E (boxes ω)} =
      #{τ : Fin 3 → Fin 3 | E (paint (fun _ ↦ .white) τ)} +
      (2 * #{τ : Fin 2 → Fin 3 | E (paint (fun _ ↦ .white) τ)} +
        #{τ : Fin 2 → Fin 3 | E (paint (fun _ ↦ .black) τ)}) +
      6 * (2 * #{τ : Fin 1 → Fin 3 | E (paint (fun _ ↦ .white) τ)} +
        #{τ : Fin 1 → Fin 3 | E (paint (fun _ ↦ .black) τ)}) +
      6 ^ 2 * (2 * #{τ : Fin 0 → Fin 3 | E (paint (fun _ ↦ .white) τ)} +
        #{τ : Fin 0 → Fin 3 | E (paint (fun _ ↦ .black) τ)}) := by
  have h₀ : #{ω : Fin 3 → Fin 6 | E (boxes ω)} =
      ∑ τ : Fin 0 → Fin 3, #{σ : Fin 3 → Fin 6 | E (paint (boxes σ) τ)} := by
    simp only [paint_zero, sum_const, card_univ, Fintype.card_unique, one_smul]
  have h₃ : ∑ τ : Fin 3 → Fin 3, #{σ : Fin 0 → Fin 6 | E (paint (boxes σ) τ)} =
      #{τ : Fin 3 → Fin 3 | E (paint (fun _ ↦ .white) τ)} := by
    simp only [boxes, card_filter, univ_unique, sum_singleton]
  rw [h₀, sum_card_succ 2 0, sum_card_succ 1 1, sum_card_succ 0 2, h₃]
  ring

/-- 3 回投げた後に箱 1，箱 2 だけが黒球であるのは，一斉操作がなく 1，2 の目がともに出て 3 の目が出ない
2³ - 2 = 6 通りと，1 回目に 4，5 の目が出て残りの 2 回で 1，2 の目が 1 回ずつ出る 2・2 = 4 通りの，
計 10 通り。 -/
theorem card_bbw_three :
    #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white} = 10 := by
  rw [card_boxes_three fun s ↦ s 0 = .black ∧ s 1 = .black ∧ s 2 = .white]
  decide

/-- 3 回投げた後に箱 1 だけが黒球であるのは，最後の一斉操作（4，5 の目か，なし）の後に 1 の目だけが
1 回以上出たときで，なしが 1 通り，1 回目が 2・1 = 2 通り，2 回目が 6・2・1 = 12 通りの，
計 15 通り。 -/
theorem card_bww_three :
    #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white} = 15 := by
  rw [card_boxes_three fun s ↦ s 0 = .black ∧ s 1 = .white ∧ s 2 = .white]
  decide

/-- 3 回投げた後に箱 1 の中の球が黒球で箱 3 の中の球が白球であるのは，最後の一斉操作（4，5 の目か，
なし）の後に 1，2 の目だけが出て，そのうち 1 の目が 1 回以上出たときで，なしが 2³ - 1 = 7 通り，
1 回目が 2(2² - 1) = 6 通り，2 回目が 6・2・1 = 12 通りの，計 25 通り。 -/
theorem card_black_white_three :
    #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black ∧ boxes ω 2 = .white} = 25 := by
  rw [card_boxes_three fun s ↦ s 0 = .black ∧ s 2 = .white]
  decide

/-- 3 回投げた後に箱 1 の中の球が黒球であるのは，最後の一斉操作が 6 の目なら後は何でもよく
3² + 6・3 + 6² = 63 通り，4，5 の目かなしなら，その後に 1 の目が 1 回以上出たときで，なしが
3³ - 2³ = 19 通り，1 回目が 2(3² - 2²) = 10 通り，2 回目が 6・2・1 = 12 通りの，計 104 通り。 -/
theorem card_black_three : #{ω : Fin 3 → Fin 6 | boxes ω 0 = .black} = 104 := by
  rw [card_boxes_three fun s ↦ s 0 = .black]
  decide

/-- 問2 (ウ)/(エ) 別解（最後の一斉操作で場合分け）：箱 1，箱 2 の中の球が共に黒球で，箱 3 の中の球が
白球である確率は 5/108。 -/
theorem part2 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .black ∧ boxes ω 2 = .white) = 5 / 108 := by
  rw [prob, card_bbw_three]
  norm_num

/-- 問3 (オ)/(カ) 別解（最後の一斉操作で場合分け）：箱 1 の中の球が黒球で，箱 2，箱 3 の中の球が共に
白球である確率は 5/72。 -/
theorem part3 :
    prob (fun ω ↦ boxes ω 0 = .black ∧ boxes ω 1 = .white ∧ boxes ω 2 = .white) = 5 / 72 := by
  rw [prob, card_bww_three]
  norm_num

/-- 問4 (キ)/(ク) 別解（最後の一斉操作で場合分け）：箱 1 の中の球が黒球であるという条件のもとで，
箱 3 の中の球が白球である確率は 25/104。 -/
theorem part4 : condProb = 25 / 104 := by
  rw [condProb, prob, prob, card_black_white_three, card_black_three]
  norm_num

end Alt.LastReset

end NyushiMath.NMS.Y2025.LateMedicine.Problem01
