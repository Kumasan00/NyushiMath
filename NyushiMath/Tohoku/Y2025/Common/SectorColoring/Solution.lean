module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 円盤の扇形の塗り分け（東北大学 2025年度入試 後期 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/SectorColoring/README.md)

扇形 P_1，…，P_n の塗り方は `c : Fin n → Color` で表す（`c i` は扇形 P_{i+1} の色）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.SectorColoring

/-- 扇形を塗る色：黒，赤，青，黄，緑の 5 色。 -/
inductive Color
  | black
  | red
  | blue
  | yellow
  | green
  deriving DecidableEq

instance : Fintype Color :=
  ⟨{.black, .red, .blue, .yellow, .green}, by intro c; cases c <;> decide⟩

open Finset

/-- 扇形 P_{i+1} と P_{j+1} は隣り合う：P_k と P_{k+1}（1 ≤ k ≤ n - 1），または P_n と P_1。 -/
def Adj {n : ℕ} (i j : Fin n) : Prop :=
  (j : ℕ) = i + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)

/-- 塗り分けの規則：P_1 を黒で塗り，隣り合う 2 つの扇形は互いに異なる色で塗る。 -/
def Rule {n : ℕ} (c : Fin n → Color) : Prop :=
  (∀ i : Fin n, (i : ℕ) = 0 → c i = .black) ∧ ∀ i j : Fin n, Adj i j → c i ≠ c j

instance {n : ℕ} : DecidablePred (Rule (n := n)) := fun c ↦ by
  unfold Rule Adj
  infer_instance

/-- 塗り分け方の総数 a_n。 -/
def a (n : ℕ) : ℕ := #{c : Fin n → Color | Rule c}

/-- 色は 5 色あるので，ある色と異なる色は 4 色。 -/
theorem card_ne (y : Color) : #{x : Color | x ≠ y} = 4 := by
  rw [filter_ne', card_erase_of_mem (mem_univ y), card_univ]
  rfl

/-- 黒でない色 y について，黒とも y とも異なる色は 3 色。 -/
theorem card_ne_ne_black {y : Color} (hy : y ≠ .black) : #{x : Color | x ≠ y ∧ x ≠ .black} = 3 := by
  cases y
  · exact absurd rfl hy
  all_goals rfl

/-- 積の法則：P_1，…，P_{m+1} の塗り方 d（条件 p を満たすもの）ごとに P_{m+2} の色の選び方が
#{x | q d x} 通りあるとき，P_1，…，P_{m+2} の塗り方は Σ_d #{x | q d x} 通り。 -/
theorem card_snoc (m : ℕ) (p : (Fin (m + 1) → Color) → Prop) [DecidablePred p]
    (q : (Fin (m + 1) → Color) → Color → Prop) [∀ d, DecidablePred (q d)] :
    #{c : Fin (m + 2) → Color | p (Fin.init c) ∧ q (Fin.init c) (c (Fin.last (m + 1)))} =
      ∑ d ∈ {d | p d}, #{x | q d x} := by
  rw [← card_sigma]
  symm
  apply card_nbij' (fun x ↦ Fin.snoc (α := fun _ ↦ Color) x.1 x.2)
    (fun c ↦ ⟨Fin.init c, c (Fin.last (m + 1))⟩)
  · rintro ⟨d, x⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at h ⊢
    rw [Fin.init_snoc, Fin.snoc_last]
    exact h
  · intro c h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at h ⊢
    exact h
  · rintro ⟨d, x⟩ -
    simp
  · rintro c -
    simp

/-- 一列の塗り方 P_1，…，P_{m+2}（P_1 を黒，隣り合う P_k と P_{k+1} を異なる色）は，P_1，…，P_{m+1}
の一列の塗り方に，P_{m+1} と異なる P_{m+2} の色を付け加えたもの。 -/
theorem chain_iff_init (m : ℕ) (c : Fin (m + 2) → Color) :
    (c 0 = .black ∧ ∀ k : Fin (m + 1), c k.castSucc ≠ c k.succ) ↔
      (Fin.init c 0 = .black ∧ ∀ k : Fin m, Fin.init c k.castSucc ≠ Fin.init c k.succ) ∧
        c (Fin.last (m + 1)) ≠ Fin.init c (Fin.last m) := by
  rw [Fin.forall_fin_succ', and_assoc, ne_comm (a := c _)]
  rfl

/-- 円形の規則は，一列の規則に「P_{m+1} が黒でない」（P_{m+1} と P_1 が異なる）を加えたもの。 -/
theorem rule_iff_chain (m : ℕ) (c : Fin (m + 1) → Color) :
    Rule c ↔ (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧
      c (Fin.last m) ≠ .black := by
  unfold Rule Adj
  constructor
  · rintro ⟨h0, hadj⟩
    have hc0 := h0 0 rfl
    refine ⟨⟨hc0, fun k ↦ hadj _ _ (Or.inl (by simp))⟩, ?_⟩
    rw [← hc0]
    exact hadj _ _ (Or.inr ⟨by simp, rfl⟩)
  · rintro ⟨⟨hc0, hk⟩, hl⟩
    refine ⟨fun i hi ↦ ?_, fun i j h ↦ ?_⟩
    · rw [show i = 0 from Fin.ext hi]
      exact hc0
    · rcases h with h | ⟨hi, hj⟩
      · have hi : (i : ℕ) < m := by omega
        have := hk ⟨i, hi⟩
        rwa [show (⟨i, hi⟩ : Fin m).castSucc = i from Fin.ext rfl,
          show (⟨i, hi⟩ : Fin m).succ = j from Fin.ext (by simp [h])] at this
      · rw [show i = Fin.last m from Fin.ext (by simp; omega), show j = 0 from Fin.ext hj, hc0]
        exact hl


/-- 円形の規則：P_1，…，P_{m+2} の塗り方は，P_1，…，P_{m+1} の一列の塗り方に，P_{m+1} とも
黒（P_1 の色）とも異なる P_{m+2} の色を付け加えたもの。 -/
theorem rule_iff_init (m : ℕ) (c : Fin (m + 2) → Color) :
    Rule c ↔ (Fin.init c 0 = .black ∧ ∀ k : Fin m, Fin.init c k.castSucc ≠ Fin.init c k.succ) ∧
      (c (Fin.last (m + 1)) ≠ Fin.init c (Fin.last m) ∧ c (Fin.last (m + 1)) ≠ .black) := by
  rw [rule_iff_chain, chain_iff_init, and_assoc]

/-- m ≥ 1 のとき，P_{m+1} が黒である一列の塗り方は，P_1，…，P_m の円形の塗り方と対応する。 -/
theorem chain_iff_rule_init {m : ℕ} (hm : 0 < m) (c : Fin (m + 1) → Color)
    (hl : c (Fin.last m) = .black) :
    (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ↔ Rule (Fin.init c) := by
  unfold Rule Adj
  simp only [Fin.init]
  constructor
  · rintro ⟨hc0, hk⟩
    refine ⟨fun i hi ↦ ?_, fun i j h ↦ ?_⟩
    · rw [show i.castSucc = 0 from Fin.ext hi]
      exact hc0
    · rcases h with h | ⟨hi, hj⟩
      · have := hk i
        rwa [show i.succ = j.castSucc from Fin.ext (by simp [h])] at this
      · have := hk i
        rwa [show i.succ = Fin.last m from Fin.ext (by simp [hi]), hl, ← hc0,
          show (0 : Fin (m + 1)) = j.castSucc from Fin.ext (by simp [hj])] at this
  · rintro ⟨h0, hadj⟩
    have hc0 : c 0 = .black := h0 ⟨0, hm⟩ rfl
    refine ⟨hc0, fun k ↦ ?_⟩
    by_cases hk : (k : ℕ) + 1 < m
    · have := hadj k ⟨k + 1, hk⟩ (Or.inl rfl)
      rwa [show (⟨k + 1, hk⟩ : Fin m).castSucc = k.succ from Fin.ext rfl] at this
    · have := hadj k ⟨0, hm⟩ (Or.inr ⟨by omega, rfl⟩)
      rwa [show (⟨0, hm⟩ : Fin m).castSucc = 0 from Fin.ext rfl, hc0, ← hl,
        show Fin.last m = k.succ from Fin.ext (by simp; omega)] at this

/-- P_{m+1} が黒でない一列の塗り方 P_1，…，P_{m+1} は，円形の塗り方（a_{m+1} 通り）と同じ。 -/
theorem card_chain_last_ne_black (m : ℕ) :
    #{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) ≠ .black} =
      a (m + 1) := by
  rw [a]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  exact (rule_iff_chain m c).symm

/-- m ≥ 1 のとき，P_{m+1} が黒である一列の塗り方は a_m 通り。 -/
theorem card_chain_last_black {m : ℕ} (hm : 0 < m) :
    #{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) = .black} =
      a m := by
  rw [a]
  apply card_nbij' Fin.init (fun c ↦ Fin.snoc (α := fun _ ↦ Color) c .black)
  · intro c h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    exact (chain_iff_rule_init hm c h.2).1 h.1
  · intro c h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    refine ⟨(chain_iff_rule_init hm _ (Fin.snoc_last _ _)).2 (by rwa [Fin.init_snoc]),
      Fin.snoc_last _ _⟩
  · intro c h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    change Fin.snoc (Fin.init c) Color.black = c
    rw [← h.2, Fin.snoc_init_self]
  · intro c _
    exact Fin.init_snoc _ _


/-- P_{m+1} が黒か否かで場合分けすると，a_{m+2} = 4 ×（P_{m+1} が黒の一列の塗り方の数）
+ 3 ×（P_{m+1} が黒でない一列の塗り方の数）。P_{m+2} の色は，P_{m+1} が黒なら黒以外の 4 通り，
黒でなければ「黒と P_{m+1} の色」以外の 3 通り。 -/
theorem a_add_two_eq_card (m : ℕ) :
    a (m + 2) = 4 * #{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) = .black} +
      3 * #{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) ≠ .black} := by
  have h : a (m + 2) = ∑ d ∈ {d : Fin (m + 1) → Color |
      d 0 = .black ∧ ∀ k : Fin m, d k.castSucc ≠ d k.succ},
        #{x | x ≠ d (Fin.last m) ∧ x ≠ .black} := by
    rw [a, ← card_snoc]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact rule_iff_init m c
  have h4 : ∀ d ∈ ({d : Fin (m + 1) → Color |
      (d 0 = .black ∧ ∀ k : Fin m, d k.castSucc ≠ d k.succ) ∧ d (Fin.last m) = .black} : Finset _),
        #{x | x ≠ d (Fin.last m) ∧ x ≠ .black} = 4 := by
    intro d hd
    rw [(mem_filter.1 hd).2.2]
    simp only [and_self]
    exact card_ne _
  have h3 : ∀ d ∈ ({d : Fin (m + 1) → Color |
      (d 0 = .black ∧ ∀ k : Fin m, d k.castSucc ≠ d k.succ) ∧ ¬d (Fin.last m) = .black} : Finset _),
        #{x | x ≠ d (Fin.last m) ∧ x ≠ .black} = 3 :=
    fun d hd ↦ card_ne_ne_black (mem_filter.1 hd).2.2
  rw [h, ← sum_filter_add_sum_filter_not _ (fun d ↦ d (Fin.last m) = .black), filter_filter,
    filter_filter, sum_congr rfl h4, sum_congr rfl h3, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul]
  ring

/-- a_2 = 4：P_1 は黒で，P_2 は黒以外の 4 通り。 -/
theorem a_two : a 2 = 4 := by
  rw [a_add_two_eq_card 0, card_eq_one.2 ⟨fun _ ↦ .black, ?_⟩,
    card_eq_zero.2 (filter_eq_empty_iff.2 ?_)]
  · rintro d - ⟨⟨h0, -⟩, hl⟩
    exact hl h0
  · ext d
    simp [funext_iff, Fin.forall_fin_one]

/-- a_3 = 4·3 = 12：P_2 は黒以外の 4 通りで，P_3 は「黒と P_2 の色」以外の 3 通り。 -/
theorem a_three : a 3 = 12 := by
  rw [a_add_two_eq_card 1, card_eq_zero.2 (filter_eq_empty_iff.2 ?_), card_chain_last_ne_black,
    a_two]
  rintro d - ⟨⟨h0, hk⟩, hl⟩
  exact hk 0 (h0.trans hl.symm)

/-- (*) n ≥ 2 のとき a_{n+2} = 4a_n + 3a_{n+1}：P_{n+1} が黒なら，P_1，…，P_n の塗り方が a_n 通りで
P_{n+2} は黒以外の 4 通り。黒でなければ，P_1，…，P_{n+1} の塗り方が a_{n+1} 通りで P_{n+2} は
「黒と P_{n+1} の色」以外の 3 通り。 -/
theorem a_add_two (n : ℕ) (hn : 2 ≤ n) : a (n + 2) = 4 * a n + 3 * a (n + 1) := by
  rw [a_add_two_eq_card, card_chain_last_black (by omega), card_chain_last_ne_black]

/-- (1) a_2 = 4，a_3 = 12，a_4 = 52，a_5 = 204。 -/
theorem part1 : a 2 = 4 ∧ a 3 = 12 ∧ a 4 = 52 ∧ a 5 = 204 := by
  have h4 : a 4 = 52 := by rw [a_add_two 2 le_rfl, a_two, a_three]
  refine ⟨a_two, a_three, h4, ?_⟩
  rw [a_add_two 3 (by norm_num), a_three, h4]

/-- ① n ≥ 2 のとき a_{n+1} + a_n = 4ⁿ：(*) より a_{n+2} + a_{n+1} = 4(a_{n+1} + a_n) なので
{a_{n+1} + a_n} は公比 4 の等比数列で，a_3 + a_2 = 16。 -/
theorem a_succ_add_a (n : ℕ) (hn : 2 ≤ n) : (a (n + 1) : ℚ) + a n = 4 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := NyushiMath.eq_mul_pow_of_succ (a := fun k ↦ (a (k + 3) : ℚ) + a (k + 2)) (r := 4)
    (fun k ↦ by
      have : (a (k + 4) : ℚ) = 4 * a (k + 2) + 3 * a (k + 3) := by
        exact_mod_cast a_add_two (k + 2) (by omega)
      change (a (k + 4) : ℚ) + a (k + 3) = 4 * ((a (k + 3) : ℚ) + a (k + 2))
      linear_combination this) k
  change (a (k + 3) : ℚ) + a (k + 2) = (a 3 + a 2) * 4 ^ k at h
  rw [h, a_two, a_three, pow_add]
  norm_num
  ring

/-- ② n ≥ 2 のとき a_{n+1} - 4a_n = -4·(-1)ⁿ：(*) より a_{n+2} - 4a_{n+1} = -(a_{n+1} - 4a_n) なので
{a_{n+1} - 4a_n} は公比 -1 の等比数列で，a_3 - 4a_2 = -4。 -/
theorem a_succ_sub_four_mul_a (n : ℕ) (hn : 2 ≤ n) :
    (a (n + 1) : ℚ) - 4 * a n = -4 * (-1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := NyushiMath.eq_mul_pow_of_succ (a := fun k ↦ (a (k + 3) : ℚ) - 4 * a (k + 2)) (r := -1)
    (fun k ↦ by
      have : (a (k + 4) : ℚ) = 4 * a (k + 2) + 3 * a (k + 3) := by
        exact_mod_cast a_add_two (k + 2) (by omega)
      change (a (k + 4) : ℚ) - 4 * a (k + 3) = -1 * ((a (k + 3) : ℚ) - 4 * a (k + 2))
      linear_combination this) k
  change (a (k + 3) : ℚ) - 4 * a (k + 2) = (a 3 - 4 * a 2) * (-1) ^ k at h
  rw [h, a_two, a_three, pow_add]
  norm_num

/-- (2) n ≥ 2 のとき a_n = (4ⁿ + 4·(-1)ⁿ)/5。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = (4 ^ n + 4 * (-1) ^ n) / 5 := by
  linear_combination (a_succ_add_a n hn - a_succ_sub_four_mul_a n hn) / 5

namespace Alt.Chain

/-- P_1，…，P_{m+1} を一列に並べ，P_1 を黒，P_k と P_{k+1}（1 ≤ k ≤ m）を異なる色で塗る方法
（P_{m+1} と P_1 の条件は課さない）は 4^m 通り。 -/
theorem card_chain (m : ℕ) :
    #{c : Fin (m + 1) → Color | c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ} = 4 ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, card_eq_one]
    refine ⟨fun _ ↦ .black, ?_⟩
    ext c
    simp [funext_iff, Fin.forall_fin_one]
  | succ m ih =>
    -- P_{m+2} の色は P_{m+1} の色以外の 4 通り
    have h : ({c : Fin (m + 2) → Color |
        c 0 = .black ∧ ∀ k : Fin (m + 1), c k.castSucc ≠ c k.succ} : Finset _) =
        ({c : Fin (m + 2) → Color |
          (Fin.init c 0 = .black ∧ ∀ k : Fin m, Fin.init c k.castSucc ≠ Fin.init c k.succ) ∧
            c (Fin.last (m + 1)) ≠ Fin.init c (Fin.last m)} : Finset _) := by
      ext c
      simp only [mem_filter, mem_univ, true_and]
      exact chain_iff_init m c
    rw [h, card_snoc m (fun d ↦ d 0 = .black ∧ ∀ k : Fin m, d k.castSucc ≠ d k.succ)
      (fun d x ↦ x ≠ d (Fin.last m)), sum_congr rfl fun d _ ↦ card_ne (d (Fin.last m)),
      sum_const, ih, smul_eq_mul, pow_succ]

/-- 一列の塗り方は，P_{m+1} が黒でないもの（a_{m+1} 通り）と黒であるものに分かれる。 -/
theorem card_chain_eq (m : ℕ) :
    #{c : Fin (m + 1) → Color | c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ} =
      a (m + 1) + #{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) = .black} := by
  rw [add_comm (a (m + 1)), ← card_chain_last_ne_black]
  refine (card_filter_add_card_filter_not
    (p := fun c : Fin (m + 1) → Color ↦ c (Fin.last m) = Color.black)).symm.trans ?_
  rw [filter_filter, filter_filter]

/-- n ≥ 2 のとき a_n + a_{n+1} = 4^n：一列の塗り方 4^n 通りを，P_{n+1} が黒か否かで分ける。 -/
theorem a_add_a_succ (n : ℕ) (hn : 2 ≤ n) : a n + a (n + 1) = 4 ^ n := by
  rw [← card_chain, card_chain_eq, card_chain_last_black (by omega), add_comm]

/-- (1) 別解（一列の塗り方の数え上げ）：a_2 = 4，a_3 = 12，a_4 = 52，a_5 = 204。 -/
theorem part1 : a 2 = 4 ∧ a 3 = 12 ∧ a 4 = 52 ∧ a 5 = 204 := by
  have h2 := a_add_a_succ 2 le_rfl
  have h3 := a_add_a_succ 3 (by norm_num)
  have h4 := a_add_a_succ 4 (by norm_num)
  have := a_two
  refine ⟨this, ?_, ?_, ?_⟩ <;> norm_num at h2 h3 h4 <;> omega

/-- (2) 別解（一列の塗り方の数え上げ）：n ≥ 2 のとき a_n = (4ⁿ + 4·(-1)ⁿ)/5。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = (4 ^ n + 4 * (-1) ^ n) / 5 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [a_two]
    norm_num
  | succ n hn ih =>
    have h : (a n : ℚ) + a (n + 1) = 4 ^ n := by exact_mod_cast a_add_a_succ n hn
    rw [eq_sub_of_add_eq' h, ih]
    ring

end Alt.Chain

namespace Alt.TransferMatrix

/-- 成分がすべて 1 の 5 次正方行列 J。 -/
local notation "J" => (Matrix.of fun (_ _ : Color) ↦ (1 : ℚ))

/-- 隣り合う扇形の色の組 (y, x) が許されるとき 1，そうでないとき 0 を成分とする行列
（転送行列）は J - E で，その (y, x) 成分は y = x なら 0，y ≠ x なら 1。 -/
theorem sub_one_apply (y x : Color) : (J - 1) y x = if y = x then 0 else 1 := by
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  split_ifs <;> norm_num

/-- P_{m+2} の色が x である一列の塗り方 P_1，…，P_{m+2} は，P_{m+1} の色が x でない一列の塗り方
P_1，…，P_{m+1} と対応する。 -/
theorem card_chain_last_eq_succ (m : ℕ) (x : Color) :
    #{c : Fin (m + 2) → Color |
        (c 0 = .black ∧ ∀ k : Fin (m + 1), c k.castSucc ≠ c k.succ) ∧ c (Fin.last (m + 1)) = x} =
      #{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) ≠ x} := by
  have h : ({c : Fin (m + 2) → Color |
      (c 0 = .black ∧ ∀ k : Fin (m + 1), c k.castSucc ≠ c k.succ) ∧
        c (Fin.last (m + 1)) = x} : Finset _) =
      ({c : Fin (m + 2) → Color |
        (Fin.init c 0 = .black ∧ ∀ k : Fin m, Fin.init c k.castSucc ≠ Fin.init c k.succ) ∧
          (c (Fin.last (m + 1)) ≠ Fin.init c (Fin.last m) ∧ c (Fin.last (m + 1)) = x)} :
        Finset _) := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    rw [chain_iff_init, and_assoc]
  have h1 : ∀ d : Fin (m + 1) → Color,
      #{y | y ≠ d (Fin.last m) ∧ y = x} = if d (Fin.last m) ≠ x then 1 else 0 := by
    intro d
    split_ifs with hd
    · rw [card_eq_one]
      refine ⟨x, ?_⟩
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · exact fun hy ↦ hy.2
      · rintro rfl
        exact ⟨fun h ↦ hd h.symm, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro y - ⟨hy, rfl⟩
      exact hd fun h ↦ hy h.symm
  rw [h, card_snoc m (fun d ↦ d 0 = .black ∧ ∀ k : Fin m, d k.castSucc ≠ d k.succ)
    (fun d y ↦ y ≠ d (Fin.last m) ∧ y = x), sum_congr rfl fun d _ ↦ h1 d, ← card_filter,
    filter_filter]

/-- 転送行列の (m+1) 乗の (黒, x) 成分は，P_{m+1} の色が x でない一列の塗り方 P_1，…，P_{m+1} の数
（(J - E)^m の (黒, y) 成分が P_{m+1} の色が y の一列の塗り方の数であるとき）。 -/
theorem pow_succ_apply (m : ℕ) (x : Color)
    (ih : ∀ y, (#{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) = y} : ℚ) =
      ((J - 1) ^ m) .black y) :
    ((J - 1) ^ (m + 1)) .black x = #{c : Fin (m + 1) → Color |
      (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) ≠ x} := by
  rw [pow_succ, Matrix.mul_apply, card_eq_sum_card_fiberwise (f := fun c ↦ c (Fin.last m))
    (t := univ) (fun _ _ ↦ mem_coe.2 (mem_univ _)), Nat.cast_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sub_one_apply, ← ih, filter_filter]
  split_ifs with hy
  · subst hy
    rw [mul_zero, card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ h ↦ h.1.2 h.2), Nat.cast_zero]
  · rw [mul_one]
    congr 2
    ext c
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨⟨h1, hy⟩, rfl⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩

/-- 一列の塗り方 P_1，…，P_{m+1} のうち P_{m+1} の色が x のものの数は (J - E)^m の (黒, x) 成分。 -/
theorem card_chain_last_eq (m : ℕ) (x : Color) :
    (#{c : Fin (m + 1) → Color |
        (c 0 = .black ∧ ∀ k : Fin m, c k.castSucc ≠ c k.succ) ∧ c (Fin.last m) = x} : ℚ) =
      ((J - 1) ^ m) .black x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with hx
    · subst hx
      rw [card_eq_one.2 ⟨fun _ ↦ .black, ?_⟩, Nat.cast_one]
      ext c
      simp [funext_iff, Fin.forall_fin_one]
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 ?_), Nat.cast_zero]
      rintro c - ⟨⟨h0, -⟩, rfl⟩
      exact hx h0.symm
  | succ m ih =>
    rw [card_chain_last_eq_succ, pow_succ_apply m x ih]

/-- a_{n+1} は転送行列の (n+1) 乗の (黒, 黒) 成分。 -/
theorem a_eq_pow_apply (n : ℕ) : (a (n + 1) : ℚ) = ((J - 1) ^ (n + 1)) .black .black := by
  rw [pow_succ_apply n _ (card_chain_last_eq n), card_chain_last_ne_black]

/-- J² = 5J。 -/
theorem J_mul_J : J * J = (5 : ℚ) • J := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, mul_one, sum_const, card_univ,
    nsmul_eq_mul, smul_eq_mul]
  rfl

/-- J² = 5J を用いると (J - E)ⁿ = ((4ⁿ - (-1)ⁿ)/5) J + (-1)ⁿ E（J - E の固有値は 4 と -1）。 -/
theorem pow_eq (n : ℕ) :
    (J - 1) ^ n =
      ((4 ^ n - (-1) ^ n) / 5 : ℚ) • J + ((-1) ^ n : ℚ) • (1 : Matrix Color Color ℚ) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, sub_self, zero_div, zero_smul, zero_add, one_smul]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_sub, smul_mul_assoc, J_mul_J, mul_one, one_mul, smul_smul]
    module

/-- (2) 別解（転送行列法）：n ≥ 2 のとき a_n = (4ⁿ + 4·(-1)ⁿ)/5。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = (4 ^ n + 4 * (-1) ^ n) / 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [a_eq_pow_apply, pow_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul]
  ring

end Alt.TransferMatrix

end NyushiMath.Tohoku.Y2025.Common.SectorColoring
