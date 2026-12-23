module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 滋賀医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem01/README.md)

同じ色の玉も区別し，玉に 0 から番号を付ける。はじめに袋に入っている 20 個の玉を番号 0, 1, …, 19 で
表し，そのうち番号が n より小さい n 個を赤玉，残りを白玉とする。3 回の試行の結果は，k + 1 回目
（k = 0, 1, 2）に取り出した玉の番号 `ω k` の列で表す。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem01

open Finset

/-! ### 問題の設定 -/

/-- 番号 b の玉が赤玉である：赤玉は番号 0, 1, …, n - 1 の n 個。 -/
def IsRed (n b : ℕ) : Prop := b < n

instance (n b : ℕ) : Decidable (IsRed n b) := inferInstanceAs (Decidable (b < n))

/-- ちょうど 2 回赤玉が出る：3 回の試行で順に番号 b 0，b 1，b 2 の玉を取り出したとき，赤玉の回が
ちょうど 2 回ある。 -/
def TwoReds (n : ℕ) (b : Fin 3 → ℕ) : Prop := #{k | IsRed n (b k)} = 2

instance (n : ℕ) (b : Fin 3 → ℕ) : Decidable (TwoReds n b) :=
  inferInstanceAs (Decidable (_ = _))

/-- 事象 E の確率：起こりうる結果 ω の全体 Ω（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
def prob {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] : ℚ :=
  #{ω | E ω} / Fintype.card Ω

/-- (1) の試行の結果：取り出した玉をもとに戻すので，各回とも 20 個の玉のどれか 1 個を取り出す。 -/
abbrev DrawsWithReplacement := Fin 3 → Fin 20

/-- (2) の試行の結果：取り出した玉をもとに戻さないので，20 個の玉から異なる 3 個を順に取り出す。 -/
abbrev DrawsWithoutReplacement := Fin 3 ↪ Fin 20

/-- (3) の試行の結果：取り出した玉をもとに戻した上で，1 回ごとに新たに白玉を 1 個入れるので，
k + 1 回目（k = 0, 1, 2）は 20 + k 個の玉のどれか 1 個を取り出す。1 回目，2 回目の後に入れる白玉の
番号を順に 20，21 とする。 -/
abbrev DrawsAddingWhite := (k : Fin 3) → Fin (20 + k)

/-- P_n：玉をもとに戻す試行を 3 回続けて行うとき，ちょうど 2 回赤玉が出る確率。 -/
def P (n : ℕ) : ℚ := prob fun ω : DrawsWithReplacement ↦ TwoReds n fun k ↦ ω k

/-- Q_n：玉をもとに戻さない試行を 3 回続けて行うとき，ちょうど 2 回赤玉が出る確率。 -/
noncomputable def Q (n : ℕ) : ℚ := prob fun ω : DrawsWithoutReplacement ↦ TwoReds n fun k ↦ ω k

/-- R_n：玉をもとに戻した上で新たに白玉を 1 個入れる試行を 3 回続けて行うとき，ちょうど 2 回赤玉が
出る確率。 -/
def R (n : ℕ) : ℚ := prob fun ω : DrawsAddingWhite ↦ TwoReds n fun k ↦ ω k

/-- 問いの対象：赤玉の個数 n（20 個のうちの個数なので 0 ≦ n ≦ 20）のうち，f n を最大にするもの
全体。 -/
def maximizers (f : ℕ → ℚ) : Set ℕ := {n ∈ Set.Icc 0 20 | IsMaxOn f (Set.Icc 0 20) n}

/-! ### 確率の計算 -/

/-- 番号 0, 1, …, m - 1 の m 個の玉のうち赤玉は n 個（n ≦ m）。 -/
theorem card_red {n m : ℕ} (h : n ≤ m) : #{a : Fin m | IsRed n a} = n :=
  Fin.card_filter_val_lt.trans (min_eq_right h)

/-- 番号 0, 1, …, m - 1 の m 個の玉のうち白玉は m - n 個（n ≦ m）。 -/
theorem card_white {n m : ℕ} (h : n ≤ m) : (#{a : Fin m | ¬IsRed n a} : ℚ) = m - n := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun a ↦ IsRed n a)
  rw [card_red h, card_univ, Fintype.card_fin] at this
  rw [eq_sub_iff_add_eq']
  exact_mod_cast this

/-- ちょうど 2 回赤玉が出るのは，赤玉を R，白玉を W として (R, R, W)，(R, W, R)，(W, R, R) の
どれかが出るとき。 -/
theorem twoReds_iff (n : ℕ) (b : Fin 3 → ℕ) :
    TwoReds n b ↔ (IsRed n (b 0) ∧ IsRed n (b 1) ∧ ¬IsRed n (b 2)) ∨
      (IsRed n (b 0) ∧ ¬IsRed n (b 1) ∧ IsRed n (b 2)) ∨
      (¬IsRed n (b 0) ∧ IsRed n (b 1) ∧ IsRed n (b 2)) := by
  rw [TwoReds, card_filter, Fin.sum_univ_three]
  by_cases h₀ : IsRed n (b 0) <;> by_cases h₁ : IsRed n (b 1) <;>
    by_cases h₂ : IsRed n (b 2) <;> simp [h₀, h₁, h₂]

/-- 赤玉がちょうど 2 回出る結果の個数は，(R, R, W)，(R, W, R)，(W, R, R) が出る結果の個数の和。 -/
theorem card_twoReds {Ω : Type} [Fintype Ω] (n : ℕ) (b : Ω → Fin 3 → ℕ) :
    #{ω | TwoReds n (b ω)} =
      #{ω | IsRed n (b ω 0) ∧ IsRed n (b ω 1) ∧ ¬IsRed n (b ω 2)} +
      #{ω | IsRed n (b ω 0) ∧ ¬IsRed n (b ω 1) ∧ IsRed n (b ω 2)} +
      #{ω | ¬IsRed n (b ω 0) ∧ IsRed n (b ω 1) ∧ IsRed n (b ω 2)} := by
  classical
  simp only [twoReds_iff]
  rw [filter_or, filter_or, card_union_of_disjoint, card_union_of_disjoint, add_assoc]
  · exact disjoint_filter.2 fun ω _ h h' ↦ h'.1 h.1
  · rw [← filter_or]
    exact disjoint_filter.2 fun ω _ h h' ↦ h'.elim (fun h' ↦ h'.2.1 h.2.1) fun h' ↦ h'.1 h.1

/-- (1) 反復試行の確率：P_n = ₃C₂ (n/20)² (20 - n)/20 = 3n²(20 - n)/8000。 -/
theorem P_eq {n : ℕ} (hn : n ≤ 20) : P n = 3 * (n : ℚ) ^ 2 * (20 - n) / 8000 := by
  have h : #{ω : DrawsWithReplacement | TwoReds n fun k ↦ ω k} =
      Nat.choose 3 2 * #{a : Fin 20 | IsRed n a} ^ 2 * #{a : Fin 20 | ¬IsRed n a} ^ (3 - 2) :=
    NyushiMath.card_card_filter_eq (fun a : Fin 20 ↦ IsRed n a) 2
  rw [P, prob, h, card_red hn, show Nat.choose 3 2 = 3 from rfl, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [card_white hn]
  norm_num

/-- (2) 添字 σ 0，σ 1 の回に赤玉，σ 2 の回に白玉が出る取り出し方は，並べ方 σ によらず
n(n - 1)(20 - n) 通り（異なる 2 個の赤玉を順に選び，白玉を 1 個選ぶ）。 -/
theorem card_red_red_white {n : ℕ} (hn : n ≤ 20) (σ : Equiv.Perm (Fin 3)) :
    (#{ω : DrawsWithoutReplacement |
      IsRed n (ω (σ 0)) ∧ IsRed n (ω (σ 1)) ∧ ¬IsRed n (ω (σ 2))} : ℚ) =
      n * (n - 1) * (20 - n) := by
  have h : #{ω : DrawsWithoutReplacement |
      IsRed n (ω (σ 0)) ∧ IsRed n (ω (σ 1)) ∧ ¬IsRed n (ω (σ 2))} =
      #(({a : Fin 20 | IsRed n a} : Finset (Fin 20)).offDiag ×ˢ
        ({a : Fin 20 | ¬IsRed n a} : Finset (Fin 20))) := by
    refine card_bij (fun ω _ ↦ ((ω (σ 0), ω (σ 1)), ω (σ 2))) (fun ω hω ↦ ?_)
      (fun ω _ ω' _ h ↦ ?_) fun ⟨⟨a, b⟩, c⟩ h ↦ ?_
    · simpa [mem_offDiag, and_assoc] using hω
    · simp only [Prod.mk.injEq] at h
      have h' (i : Fin 3) : ω (σ i) = ω' (σ i) := by
        fin_cases i
        exacts [h.1.1, h.1.2, h.2]
      ext i
      simpa using congrArg Fin.val (h' (σ.symm i))
    · simp only [mem_product, mem_offDiag, mem_filter, mem_univ, true_and] at h
      obtain ⟨⟨ha, hb, hab⟩, hc⟩ := h
      -- 赤玉と白玉は異なるので，a，b，c は互いに異なる。
      have hac : a ≠ c := fun h ↦ hc (h ▸ ha)
      have hbc : b ≠ c := fun h ↦ hc (h ▸ hb)
      have hinj : Function.Injective ![a, b, c] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      exact ⟨σ.symm.toEmbedding.trans ⟨![a, b, c], hinj⟩, by simp [ha, hb, hc], by simp⟩
  rw [h, card_product, offDiag_card, card_red hn, Nat.cast_mul, card_white hn,
    Nat.cast_sub (Nat.le_mul_self n)]
  push_cast
  ring

/-- (2) Q_n = 3n(n - 1)(20 - n)/(20・19・18)。 -/
theorem Q_eq {n : ℕ} (hn : n ≤ 20) :
    Q n = 3 * n * (n - 1) * (20 - n) / (20 * 19 * 18) := by
  have h₁ : (#{ω : DrawsWithoutReplacement |
      IsRed n (ω 0) ∧ IsRed n (ω 1) ∧ ¬IsRed n (ω 2)} : ℚ) = n * (n - 1) * (20 - n) :=
    card_red_red_white hn 1
  have h₂ : (#{ω : DrawsWithoutReplacement |
      IsRed n (ω 0) ∧ ¬IsRed n (ω 1) ∧ IsRed n (ω 2)} : ℚ) = n * (n - 1) * (20 - n) := by
    rw [← card_red_red_white hn (Equiv.swap 1 2)]
    congr! 3 with ω
    exact and_congr_right fun _ ↦ and_comm
  have h₃ : (#{ω : DrawsWithoutReplacement |
      ¬IsRed n (ω 0) ∧ IsRed n (ω 1) ∧ IsRed n (ω 2)} : ℚ) = n * (n - 1) * (20 - n) := by
    rw [← card_red_red_white hn (finRotate 3)]
    congr! 3 with ω
    exact and_rotate
  rw [Q, prob, card_twoReds n fun (ω : DrawsWithoutReplacement) k ↦ (ω k : ℕ),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    show Nat.descFactorial 20 3 = 20 * 19 * 18 from rfl]
  push_cast
  rw [h₁, h₂, h₃]
  ring

/-- (3) 積の法則：1，2，3 回目に取り出した玉がそれぞれ条件 p，q，r を満たす結果の個数は，各回の
条件を満たす玉の個数の積。 -/
theorem card_adding_white (p q r : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] :
    #{ω : DrawsAddingWhite | p (ω 0) ∧ q (ω 1) ∧ r (ω 2)} =
      #{a : Fin 20 | p a} * #{a : Fin 21 | q a} * #{a : Fin 22 | r a} := by
  classical
  have h : ({ω : DrawsAddingWhite | p (ω 0) ∧ q (ω 1) ∧ r (ω 2)} : Finset _) =
      Fintype.piFinset fun k : Fin 3 ↦
        ({a | (![p, q, r] : Fin 3 → ℕ → Prop) k a} : Finset (Fin (20 + k))) := by
    ext ω
    simp [Fintype.mem_piFinset, Fin.forall_fin_succ]
  rw [h, Fintype.card_piFinset, Fin.prod_univ_three]
  congr!

/-- (3) R_n = {n・n・(22 - n) + n・(21 - n)・n + (20 - n)・n・n}/(20・21・22)
= 3n²(21 - n)/(20・21・22)。 -/
theorem R_eq {n : ℕ} (hn : n ≤ 20) :
    R n = 3 * (n : ℚ) ^ 2 * (21 - n) / (20 * 21 * 22) := by
  rw [R, prob, card_twoReds n fun (ω : DrawsAddingWhite) k ↦ (ω k : ℕ),
    card_adding_white (IsRed n) (IsRed n) (¬IsRed n ·),
    card_adding_white (IsRed n) (¬IsRed n ·) (IsRed n),
    card_adding_white (¬IsRed n ·) (IsRed n) (IsRed n),
    card_red hn, card_red (by lia : n ≤ 21), card_red (by lia : n ≤ 22),
    show Fintype.card DrawsAddingWhite = 20 * 21 * 22 by
      simp [DrawsAddingWhite, Fin.prod_univ_three]]
  push_cast
  rw [card_white hn, card_white (by lia : n ≤ 21), card_white (by lia : n ≤ 22)]
  push_cast
  ring

/-! ### 最大にする n -/

/-- 0 ≦ n ≦ 20 のうち，S の元では f の値が f a（a ∈ S）に等しく，それ以外では f a より小さければ，
f を最大にする n の全体は S。 -/
theorem maximizers_eq_of_lt {f : ℕ → ℚ} {S : Set ℕ} {a : ℕ} (ha : a ∈ S)
    (hS : ∀ n ∈ S, n ≤ 20 ∧ f n = f a) (h : ∀ n ≤ 20, n ∉ S → f n < f a) : maximizers f = S := by
  ext n
  constructor
  · rintro ⟨hn, hmax⟩
    by_contra hnS
    exact (h n hn.2 hnS).not_ge (hmax ⟨a.zero_le, (hS a ha).1⟩)
  · intro hn
    refine ⟨⟨n.zero_le, (hS n hn).1⟩, fun m hm ↦ ?_⟩
    change f m ≤ f n
    rw [(hS n hn).2]
    by_cases hmS : m ∈ S
    · exact (hS m hmS).2.le
    · exact (h m hm.2 hmS).le

/-- 隣り合う項の大小から増加を読む：a ≦ k < b で f k < f (k + 1) なら，f a < f (a + 1) < … < f b。 -/
theorem strictMonoOn_of_succ {f : ℕ → ℚ} {a b : ℕ} (h : ∀ k, a ≤ k → k < b → f k < f (k + 1)) :
    StrictMonoOn f (Set.Icc a b) :=
  strictMonoOn_of_lt_add_one Set.ordConnected_Icc fun k _ hk hk' ↦ h k hk.1 hk'.2

/-- 隣り合う項の大小から減少を読む：a ≦ k < b で f (k + 1) < f k なら，f a > f (a + 1) > … > f b。 -/
theorem strictAntiOn_of_succ {f : ℕ → ℚ} {a b : ℕ} (h : ∀ k, a ≤ k → k < b → f (k + 1) < f k) :
    StrictAntiOn f (Set.Icc a b) :=
  strictAntiOn_of_add_one_lt Set.ordConnected_Icc fun k _ hk hk' ↦ h k hk.1 hk'.2

/-- f 0 < f 1 < … < f a > f (a + 1) > … > f 20 なら，f を最大にする n は a だけ。 -/
theorem maximizers_eq_singleton {f : ℕ → ℚ} {a : ℕ} (ha : a ≤ 20)
    (h₁ : StrictMonoOn f (Set.Icc 0 a)) (h₂ : StrictAntiOn f (Set.Icc a 20)) :
    maximizers f = {a} := by
  refine maximizers_eq_of_lt rfl (by rintro n rfl; exact ⟨ha, rfl⟩) fun n hn hna ↦ ?_
  rcases lt_or_gt_of_ne hna with h | h
  · exact h₁ ⟨n.zero_le, h.le⟩ ⟨a.zero_le, le_rfl⟩ h
  · exact h₂ ⟨le_rfl, ha⟩ ⟨h.le, hn⟩ h

/-- (1) 0 ≦ n ≦ 19 のとき，P_{n+1} - P_n = 3{19 - n(3n - 37)}/8000。 -/
theorem P_succ_sub {n : ℕ} (hn : n < 20) :
    P (n + 1) - P n = 3 * (19 - n * (3 * n - 37)) / 8000 := by
  rw [P_eq hn, P_eq hn.le]
  push_cast
  ring

/-- (2) 0 ≦ n ≦ 19 のとき，Q_{n+1} - Q_n = 9n(13 - n)/(20・19・18)。 -/
theorem Q_succ_sub {n : ℕ} (hn : n < 20) :
    Q (n + 1) - Q n = 9 * n * (13 - n) / (20 * 19 * 18) := by
  rw [Q_eq hn, Q_eq hn.le]
  push_cast
  ring

/-- (3) 0 ≦ n ≦ 19 のとき，R_{n+1} - R_n = 3{20 - 3n(n - 13)}/(20・21・22)。 -/
theorem R_succ_sub {n : ℕ} (hn : n < 20) :
    R (n + 1) - R n = 3 * (20 - 3 * n * (n - 13)) / (20 * 21 * 22) := by
  rw [R_eq hn, R_eq hn.le]
  push_cast
  ring

/-! ### 主定理 -/

/-- (1) P_n を最大にする n は n = 13。 -/
theorem part1 : maximizers P = {13} := by
  refine maximizers_eq_singleton (by norm_num) (strictMonoOn_of_succ fun n _ hn ↦ ?_)
    (strictAntiOn_of_succ fun n hn hn' ↦ ?_)
  · -- 0 ≦ n ≦ 12 のとき n(3n - 37) ≦ 0 なので，差は正。
    have h : (n : ℚ) ≤ 12 := by exact_mod_cast Nat.le_of_lt_succ hn
    have h' : (n : ℚ) * (3 * n - 37) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)
    rw [← sub_pos, P_succ_sub (by lia)]
    linarith
  · -- 13 ≦ n ≦ 19 のとき n(3n - 37) ≧ 13・2 なので，差は負。
    have h : (13 : ℚ) ≤ n := by exact_mod_cast hn
    have h' : (13 : ℚ) * 2 ≤ n * (3 * n - 37) := by gcongr; linarith
    rw [← sub_neg, P_succ_sub hn']
    linarith

/-- (2) Q_n を最大にする n は n = 13，14。 -/
theorem part2 : maximizers Q = {13, 14} := by
  -- Q₀ = Q₁ < Q₂ < … < Q₁₃ = Q₁₄ > Q₁₅ > … > Q₂₀
  have h₀ : Q 0 = Q 1 := by
    have := Q_succ_sub (n := 0) (by norm_num)
    norm_num at this
    linarith
  have h₁₃ : Q 14 = Q 13 := by
    have := Q_succ_sub (n := 13) (by norm_num)
    norm_num at this
    linarith
  have hmono : StrictMonoOn Q (Set.Icc 1 13) := strictMonoOn_of_succ fun n hn hn' ↦ by
    have h : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have h' : (0 : ℚ) < 13 - n := sub_pos.2 (by exact_mod_cast hn')
    rw [← sub_pos, Q_succ_sub (by lia)]
    positivity
  have hanti : StrictAntiOn Q (Set.Icc 14 20) := strictAntiOn_of_succ fun n hn hn' ↦ by
    have h : (14 : ℚ) ≤ n := by exact_mod_cast hn
    have h' : (n : ℚ) * (13 - n) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [← sub_neg, Q_succ_sub hn']
    linarith
  refine maximizers_eq_of_lt (a := 13) (by simp) ?_ fun n hn hnS ↦ ?_
  · rintro n (rfl | rfl)
    exacts [⟨by norm_num, rfl⟩, ⟨by norm_num, h₁₃⟩]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnS
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [h₀]
      exact hmono (by simp) (by simp) (by norm_num)
    rcases le_or_gt n 13 with h | h
    · exact hmono ⟨hpos, h⟩ (by simp) (by lia)
    · rw [← h₁₃]
      exact hanti (by simp) ⟨h, hn⟩ (by lia)

/-- (3) R_n を最大にする n は n = 14。 -/
theorem part3 : maximizers R = {14} := by
  refine maximizers_eq_singleton (by norm_num) (strictMonoOn_of_succ fun n _ hn ↦ ?_)
    (strictAntiOn_of_succ fun n hn hn' ↦ ?_)
  · -- 0 ≦ n ≦ 13 のとき 3n(n - 13) ≦ 0 なので，差は正。
    have h : (n : ℚ) ≤ 13 := by exact_mod_cast Nat.le_of_lt_succ hn
    have h' : (n : ℚ) * (n - 13) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by linarith)
    rw [← sub_pos, R_succ_sub (by lia)]
    linarith
  · -- 14 ≦ n ≦ 19 のとき 3n(n - 13) ≧ 3・14・1 なので，差は負。
    have h : (14 : ℚ) ≤ n := by exact_mod_cast hn
    have h' : (14 : ℚ) * 1 ≤ n * (n - 13) := by gcongr; linarith
    rw [← sub_neg, R_succ_sub hn']
    linarith

/-! ### 別解 -/

namespace Alt.Derivative

/-- 実数 x の 3 次関数 x²(c - x) の導関数は x(2c - 3x)。 -/
theorem hasDerivAt_sq_mul (c x : ℝ) :
    HasDerivAt (fun x ↦ x ^ 2 * (c - x)) (x * (2 * c - 3 * x)) x := by
  convert (hasDerivAt_pow 2 x).mul ((hasDerivAt_id' x).const_sub c) using 1
  push_cast
  ring

/-- x²(c - x) は 0 ≦ x ≦ 2c/3 で狭義単調増加。 -/
theorem strictMonoOn_sq_mul (c : ℝ) :
    StrictMonoOn (fun x ↦ x ^ 2 * (c - x)) (Set.Icc 0 (2 * c / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_sq_mul c x).deriv]
  exact mul_pos hx.1 (by linarith [hx.2])

/-- x²(c - x) は x ≧ 2c/3 で狭義単調減少（c ≧ 0）。 -/
theorem strictAntiOn_sq_mul {c : ℝ} (hc : 0 ≤ c) :
    StrictAntiOn (fun x ↦ x ^ 2 * (c - x)) (Set.Ici (2 * c / 3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_sq_mul c x).deriv]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- x(x - 1)(20 - x) の導関数は -3x² + 42x - 20。 -/
theorem hasDerivAt_mul_sub_one_mul (x : ℝ) :
    HasDerivAt (fun x ↦ x * (x - 1) * (20 - x)) (-3 * x ^ 2 + 42 * x - 20) x := by
  convert ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 1)).mul
    ((hasDerivAt_id' x).const_sub 20) using 1
  simp only [Pi.mul_apply]
  ring

/-- (1) 別解（微分）：P_n を最大にする n は n = 13。 -/
theorem part1 : maximizers P = {13} := by
  -- x²(20 - x) は x = 40/3 で最大なので，候補は 13 と 14。値を比べると 13 のほうが大きい。
  refine maximizers_eq_of_lt rfl (by rintro n rfl; exact ⟨by norm_num, rfl⟩) fun n hn hne ↦ ?_
  have key : (n : ℝ) ^ 2 * (20 - n) < 13 ^ 2 * (20 - 13) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (n : ℝ) < 13 := by exact_mod_cast h
      exact strictMonoOn_sq_mul 20 ⟨n.cast_nonneg, by linarith⟩ ⟨by norm_num, by norm_num⟩ h'
    · have h' : (14 : ℝ) ≤ n := by exact_mod_cast h
      calc (n : ℝ) ^ 2 * (20 - n) ≤ 14 ^ 2 * (20 - 14) :=
            (strictAntiOn_sq_mul (by norm_num : (0 : ℝ) ≤ 20)).antitoneOn
              (by norm_num [Set.mem_Ici]) (by rw [Set.mem_Ici]; linarith) h'
        _ < 13 ^ 2 * (20 - 13) := by norm_num
  have key' : (n : ℚ) ^ 2 * (20 - n) < 13 ^ 2 * (20 - 13) := by exact_mod_cast key
  rw [P_eq hn, P_eq (by norm_num)]
  push_cast
  linarith

/-- (2) 別解（微分）：Q_n を最大にする n は n = 13，14。 -/
theorem part2 : maximizers Q = {13, 14} := by
  have h₁₃ : Q 14 = Q 13 := by
    rw [Q_eq (by norm_num), Q_eq (by norm_num)]
    norm_num
  -- x(x - 1)(20 - x) は 1 ≦ x ≦ 13 で増加，14 ≦ x ≦ 20 で減少する。
  have hmono : StrictMonoOn (fun x : ℝ ↦ x * (x - 1) * (20 - x)) (Set.Icc 1 13) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_mul_sub_one_mul x).deriv]
    linarith [mul_pos (sub_pos.2 hx.1) (sub_pos.2 hx.2)]
  have hanti : StrictAntiOn (fun x : ℝ ↦ x * (x - 1) * (20 - x)) (Set.Icc 14 20) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_mul_sub_one_mul x).deriv]
    linarith [mul_pos (sub_pos.2 hx.1) (by linarith [hx.1] : 0 < x)]
  refine maximizers_eq_of_lt (a := 13) (by simp) ?_ fun n hn hnS ↦ ?_
  · rintro n (rfl | rfl)
    exacts [⟨by norm_num, rfl⟩, ⟨by norm_num, h₁₃⟩]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnS
  have key : (n : ℝ) * (n - 1) * (20 - n) < 13 * (13 - 1) * (20 - 13) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · norm_num
    have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    rcases le_or_gt n 13 with h | h
    · have h' : (n : ℝ) < 13 := by exact_mod_cast lt_of_le_of_ne h hnS.1
      exact hmono ⟨h₁, h'.le⟩ ⟨by norm_num, le_rfl⟩ h'
    · have h' : (14 : ℝ) < n := by exact_mod_cast lt_of_le_of_ne h (Ne.symm hnS.2)
      calc (n : ℝ) * (n - 1) * (20 - n) < 14 * (14 - 1) * (20 - 14) :=
            hanti ⟨le_rfl, by norm_num⟩ ⟨h'.le, by exact_mod_cast hn⟩ h'
        _ = 13 * (13 - 1) * (20 - 13) := by norm_num
  have key' : (n : ℚ) * (n - 1) * (20 - n) < 13 * (13 - 1) * (20 - 13) := by exact_mod_cast key
  rw [Q_eq hn, Q_eq (by norm_num)]
  push_cast
  linarith

/-- (3) 別解（微分）：R_n を最大にする n は n = 14。 -/
theorem part3 : maximizers R = {14} := by
  -- x²(21 - x) は x = 14 で最大。
  refine maximizers_eq_of_lt rfl (by rintro n rfl; exact ⟨by norm_num, rfl⟩) fun n hn hne ↦ ?_
  have key : (n : ℝ) ^ 2 * (21 - n) < 14 ^ 2 * (21 - 14) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (n : ℝ) < 14 := by exact_mod_cast h
      exact strictMonoOn_sq_mul 21 ⟨n.cast_nonneg, by linarith⟩ ⟨by norm_num, by norm_num⟩ h'
    · have h' : (14 : ℝ) < n := by exact_mod_cast h
      exact strictAntiOn_sq_mul (by norm_num : (0 : ℝ) ≤ 21)
        (by norm_num [Set.mem_Ici]) (by rw [Set.mem_Ici]; linarith) h'
  have key' : (n : ℚ) ^ 2 * (21 - n) < 14 ^ 2 * (21 - 14) := by exact_mod_cast key
  rw [R_eq hn, R_eq (by norm_num)]
  push_cast
  linarith

end Alt.Derivative

end NyushiMath.ShigaMed.Y2025.Medicine.Problem01
