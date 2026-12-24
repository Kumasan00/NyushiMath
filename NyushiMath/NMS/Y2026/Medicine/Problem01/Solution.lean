module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 日本医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem01/README.md)

さいころを 3 回続けて投げた結果を `ω : Fin 3 → Fin 6` で表す（`ω i` は i + 1 回目の結果で，
出た目は `face (ω i)`）。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem01

open Finset

/-- さいころの目：`d : Fin 6` に対応する目は d + 1（1 から 6）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 出た目が n のときの操作で箱 k に入れる球の個数。［操作 1］n = 1, 2, 3, 4 なら箱 n に 1 個，
［操作 2］n = 5 なら箱 1 と箱 2 に 1 個ずつ，［操作 3］n = 6 なら箱 1 と箱 3 に 1 個ずつ。 -/
def put (n k : ℕ) : ℕ :=
  if n ∈ ({1, 2, 3, 4} : Finset ℕ) then (if k = n then 1 else 0)
  else if n = 5 then (if k = 1 ∨ k = 2 then 1 else 0)
  else if n = 6 then (if k = 1 ∨ k = 3 then 1 else 0)
  else 0

/-- さいころを 3 回続けて投げたとき，箱 k に入っている球の個数 N_k：箱に入れた球はもとに戻さない
ので，各回の操作で入れた球の個数の和。 -/
def N (k : ℕ) (ω : Fin 3 → Fin 6) : ℕ := ∑ i, put (face (ω i)) k

/-- 事象 E の確率：6³ 通りの結果 ω（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ 3

/-- 問4 の対象：N₁ = 1 という条件のもとで，N₂ = 1 である条件付き確率
P(N₁ = 1 かつ N₂ = 1) / P(N₁ = 1)。 -/
def condProb : ℚ := prob (fun ω ↦ N 1 ω = 1 ∧ N 2 ω = 1) / prob (fun ω ↦ N 1 ω = 1)

/-- 1 回の操作で箱 k に入る球は多くても 1 個なので，N_k は箱 k に球が入る目の出た回数。 -/
theorem N_eq_card (k : ℕ) (ω : Fin 3 → Fin 6) : N k ω = #{i | put (face (ω i)) k = 1} := by
  rw [N, card_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold put
  split_ifs <;> simp_all

/-- N_k = 1 となるのは，箱 k に球が入る目が 1 回，残りの 2 回はそれ以外の目が出るときなので，
₃C₁ (箱 k に球が入る目の数) (それ以外の目の数)² 通り。 -/
theorem card_N_eq_one (k : ℕ) :
    #{ω | N k ω = 1} =
      3 * #{d | put (face d) k = 1} * #{d | ¬put (face d) k = 1} ^ 2 := by
  simp only [N_eq_card]
  simpa using NyushiMath.card_card_filter_eq (n := 3) (fun d : Fin 6 ↦ put (face d) k = 1) 1

/-- 問1 (ア)(イ) N₁ = 1 である確率は 3/8。 -/
theorem part1 : prob (fun ω ↦ N 1 ω = 1) = 3 / 8 := by
  -- 箱 1 に球が入るのは 1，5，6 の目，入らないのは 2，3，4 の目
  rw [prob, card_N_eq_one, show #{d | put (face d) 1 = 1} = 3 by decide,
    show #{d | ¬put (face d) 1 = 1} = 3 by decide]
  norm_num

/-- 問2 (ウ)(エ) N₂ = 1 である確率は 4/9。 -/
theorem part2 : prob (fun ω ↦ N 2 ω = 1) = 4 / 9 := by
  -- 箱 2 に球が入るのは 2，5 の目，入らないのは 1，3，4，6 の目
  rw [prob, card_N_eq_one, show #{d | put (face d) 2 = 1} = 2 by decide,
    show #{d | ¬put (face d) 2 = 1} = 4 by decide]
  norm_num

/-- 問3 (オ)(カ) N₄ = 1 である確率は 25/72。 -/
theorem part3 : prob (fun ω ↦ N 4 ω = 1) = 25 / 72 := by
  -- 箱 4 に球が入るのは 4 の目，入らないのは 1，2，3，5，6 の目
  rw [prob, card_N_eq_one, show #{d | put (face d) 4 = 1} = 1 by decide,
    show #{d | ¬put (face d) 4 = 1} = 5 by decide]
  norm_num

/-- N_k を目ごとの出た回数で表す：N_k は，目 d + 1 が出た回数と，その目で箱 k に入る球の個数との
積の和。 -/
theorem N_eq_sum_count (k : ℕ) (ω : Fin 3 → Fin 6) :
    N k ω = ∑ d, #{i | ω i = d} * put (face d) k := by
  rw [N, ← sum_fiberwise univ ω]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2]

/-- 3 回投げるので，各目の出た回数の和は 3。 -/
theorem sum_count (ω : Fin 3 → Fin 6) : ∑ d, #{i | ω i = d} = 3 := by
  rw [← card_eq_sum_card_fiberwise fun i _ ↦ mem_coe.2 (mem_univ (ω i)), card_univ,
    Fintype.card_fin]

/-- N₁ = 1 かつ N₂ = 1 となるのは，(i) 1，2 の目が 1 回ずつと 3 または 4 の目が 1 回，
(ii) 6，2 の目が 1 回ずつと 3 または 4 の目が 1 回，(iii) 5 の目が 1 回と 3 または 4 の目が
2 回出るときのいずれか。 -/
theorem N_one_and_N_two_iff (ω : Fin 3 → Fin 6) :
    N 1 ω = 1 ∧ N 2 ω = 1 ↔
      (#{i | ω i = 0} = 1 ∧ #{i | ω i = 1} = 1 ∧ #{i | ω i = 2} + #{i | ω i = 3} = 1) ∨
      (#{i | ω i = 5} = 1 ∧ #{i | ω i = 1} = 1 ∧ #{i | ω i = 2} + #{i | ω i = 3} = 1) ∨
      ((∀ i, ω i ∈ ({2, 3, 4} : Finset (Fin 6))) ∧ #{i | ω i = 4} = 1) := by
  have h1 : N 1 ω = #{i | ω i = 0} + #{i | ω i = 4} + #{i | ω i = 5} := by
    simp [N_eq_sum_count, Fin.sum_univ_six, put, face]
  have h2 : N 2 ω = #{i | ω i = 1} + #{i | ω i = 4} := by
    simp [N_eq_sum_count, Fin.sum_univ_six, put, face]
  -- どの回も 3，4，5 の目であるのは，1，2，6 の目が出ないとき
  have hR : (∀ i, ω i ∈ ({2, 3, 4} : Finset (Fin 6))) ↔
      #{i | ω i = 0} = 0 ∧ #{i | ω i = 1} = 0 ∧ #{i | ω i = 5} = 0 := by
    simp only [card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, ← forall_and]
    exact forall_congr' fun i ↦ by generalize ω i = d; revert d; decide
  have hs := sum_count ω
  rw [Fin.sum_univ_six] at hs
  rw [h1, h2, hR]
  omega

/-- (i)(ii) の場合の数：a を 1 または 6 の目として，a，2 の目が 1 回ずつと 3 または 4 の目が 1 回
出るのは，3 の目のときと 4 の目のときがそれぞれ 3! 通りで，3!・2 = 12 通り。 -/
theorem card_case_one_two {a : Fin 6} (ha : a = 0 ∨ a = 5) :
    #{ω : Fin 3 → Fin 6 | #{i | ω i = a} = 1 ∧ #{i | ω i = 1} = 1 ∧
      #{i | ω i = 2} + #{i | ω i = 3} = 1} = 12 := by
  rw [NyushiMath.card_eq_sum_multinomial (fun c ↦ c a = 1 ∧ c 1 = 1 ∧ c 2 + c 3 = 1)
    {fun d ↦ if d = a ∨ d = 1 ∨ d = 2 then 1 else 0,
      fun d ↦ if d = a ∨ d = 1 ∨ d = 3 then 1 else 0}]
  · rcases ha with rfl | rfl <;> decide
  · intro c hc
    rw [Fin.sum_univ_six] at hc
    rcases ha with rfl | rfl <;>
      simp [funext_iff, Fin.forall_fin_succ] <;> omega
  · rcases ha with rfl | rfl <;> decide

/-- (iii) の場合の数：5 の目が 1 回，3 または 4 の目が 2 回出るのは 3・1・2² = 12 通り。 -/
theorem card_case_five :
    #{ω : Fin 3 → Fin 6 | (∀ i, ω i ∈ ({2, 3, 4} : Finset (Fin 6))) ∧ #{i | ω i = 4} = 1} =
      12 := by
  rw [NyushiMath.card_forall_and_card_filter_eq (fun d : Fin 6 ↦ d ∈ ({2, 3, 4} : Finset (Fin 6)))
    (fun d ↦ d = 4) 1]
  decide

/-- N₁ = 1 かつ N₂ = 1 である確率は 1/18 + 1/18 + 1/18 = 1/6。 -/
theorem prob_N_one_and_N_two : prob (fun ω ↦ N 1 ω = 1 ∧ N 2 ω = 1) = 1 / 6 := by
  have h : #{ω | N 1 ω = 1 ∧ N 2 ω = 1} = 12 + (12 + 12) := by
    rw [filter_congr fun ω _ ↦ N_one_and_N_two_iff ω, filter_or, filter_or,
      card_union_of_disjoint, card_union_of_disjoint, card_case_one_two (Or.inl rfl),
      card_case_one_two (Or.inr rfl), card_case_five]
    · -- (ii) では 2 の目が出るが，(iii) では出ない
      refine disjoint_filter.2 fun ω _ h h' ↦ ?_
      obtain ⟨i, hi⟩ := card_pos.1 (h.2.1.symm ▸ one_pos)
      simpa [(mem_filter.1 hi).2] using h'.1 i
    · -- (i) では 1，2，3，4 の目だけで 3 回になるので，5，6 の目は出ない
      rw [← filter_or]
      refine disjoint_filter.2 fun ω _ h h' ↦ ?_
      have hs := sum_count ω
      rw [Fin.sum_univ_six] at hs
      omega
  rw [prob, h]
  norm_num

/-- 問4 (キ)(ク) N₁ = 1 という条件のもとで，N₂ = 1 である確率は 4/9。 -/
theorem part4 : condProb = 4 / 9 := by
  rw [condProb, prob_N_one_and_N_two, part1]
  norm_num

namespace Alt.Independence

/-- 6 つの目を，箱 1 に球が入るかどうかの 2 通りと，箱 2 に球が入る目 1 つ・入らない目 2 つの 3 通りの
組に 1 対 1 に対応させられる（箱 1 に入る目 1，5，6 と入らない目 2，3，4 のどちらでも，箱 2 に入る目は
3 つのうち 1 つ）。 -/
theorem exists_equiv : ∃ e : Fin 6 ≃ Fin 2 × Fin 3,
    (∀ d, put (face d) 1 = 1 ↔ (e d).1 = 1) ∧ ∀ d, put (face d) 2 = 1 ↔ (e d).2 = 0 :=
  ⟨Equiv.ofBijective ![(1, 1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 2)] (by decide),
    by simp only [Equiv.ofBijective_apply]; decide, by simp only [Equiv.ofBijective_apply]; decide⟩

/-- 1 回の目を組 (箱 1 についての結果, 箱 2 についての結果) に対応させると，箱 1 についての結果の列で
決まる事象 A と箱 2 についての結果の列で決まる事象 B がともに起こる目の列の個数は，それぞれの
個数の積。 -/
theorem card_and_eq_mul (e : Fin 6 ≃ Fin 2 × Fin 3) (A : (Fin 3 → Fin 2) → Prop)
    (B : (Fin 3 → Fin 3) → Prop) [DecidablePred A] [DecidablePred B] :
    #{ω : Fin 3 → Fin 6 | A (fun i ↦ (e (ω i)).1) ∧ B (fun i ↦ (e (ω i)).2)} =
      #{u | A u} * #{v | B v} := by
  rw [← card_product, ← filter_product, univ_product_univ]
  refine card_equiv ((Equiv.arrowCongr (Equiv.refl _) e).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)) fun ω ↦ ?_
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- N₁ = 1 である事象と N₂ = 1 である事象は独立：
P(N₁ = 1 かつ N₂ = 1) = P(N₁ = 1) P(N₂ = 1)。 -/
theorem prob_and_eq_mul :
    prob (fun ω ↦ N 1 ω = 1 ∧ N 2 ω = 1) =
      prob (fun ω ↦ N 1 ω = 1) * prob (fun ω ↦ N 2 ω = 1) := by
  obtain ⟨e, h₁, h₂⟩ := exists_equiv
  have h := card_and_eq_mul e (fun u ↦ #{i | u i = 1} = 1) (fun v ↦ #{i | v i = 0} = 1)
  have h' := card_and_eq_mul e (fun u ↦ #{i | u i = 1} = 1) (fun _ ↦ True)
  have h'' := card_and_eq_mul e (fun _ ↦ True) (fun v ↦ #{i | v i = 0} = 1)
  simp only [and_true, true_and, filter_true, card_univ, Fintype.card_fun, Fintype.card_fin]
    at h' h''
  simp only [prob, N_eq_card, h₁, h₂]
  rw [h, h', h'']
  push_cast
  ring

/-- 問4 (キ)(ク) 別解（独立性）：N₁ = 1 という条件のもとで，N₂ = 1 である確率は 4/9。 -/
theorem part4 : condProb = 4 / 9 := by
  have h : prob (fun ω ↦ N 1 ω = 1) ≠ 0 := by rw [part1]; norm_num
  rw [condProb, prob_and_eq_mul, mul_div_cancel_left₀ _ h, part2]

end Alt.Independence

end NyushiMath.NMS.Y2026.Medicine.Problem01
