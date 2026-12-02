module

public import Mathlib

/-!
# 3枚の札の最大番号の期待値（京都大学 2026年度入試 理系 第6問・文系 第5問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Common/MaxCardExpectation/README.md)

札は番号で表し，3枚を同時に取り出す取り出し方は {1, …, n} の3元部分集合で表す。
各取り出し方は同様に確からしいので，X の期待値はすべての取り出し方にわたる X の平均である。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation

/-- 袋の中の札：1 から n までの番号が書かれた n 枚の札（同じ番号の札はない）。 -/
def cards (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- 3枚の札を同時に取り出す取り出し方：札の3元部分集合（どれも同様に確からしい）。 -/
def draws (n : ℕ) : Finset (Finset ℕ) := (cards n).powersetCard 3

/-- 取り出した札 s のうち一番大きな番号 X。 -/
def X (s : Finset ℕ) : ℕ := s.sup id

/-- X の期待値：同様に確からしい取り出し方すべてにわたる X の平均。 -/
def expectation (n : ℕ) : ℚ := (∑ s ∈ draws n, (X s : ℚ)) / ((draws n).card : ℚ)

/-- 取り出し方の総数は ₙC₃ = n(n - 1)(n - 2)/6 通り。 -/
theorem card_draws (n : ℕ) : ((draws n).card : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  rw [draws, Finset.card_powersetCard, cards, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

/-- 取り出した札の番号はどれも X 以下である。 -/
theorem le_X {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : a ≤ X s :=
  Finset.le_sup (f := id) ha

/-- 取り出した札が空でなければ，番号 X の札は取り出した札の中にある。 -/
theorem X_mem {s : Finset ℕ} (hs : s.Nonempty) : X s ∈ s := by
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup s hs id
  rw [X, h]
  exact ha

/-- X = k (1 ≤ k ≤ n) となる取り出し方は，番号 k の札と k - 1 以下の札2枚を取り出す
ときなので，ₖ₋₁C₂ 通り。 -/
theorem card_X_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((draws n).filter (X · = k)).card = (k - 1).choose 2 := by
  have hnot {t : Finset ℕ} (ht : t ∈ (Finset.Icc 1 (k - 1)).powersetCard 2) : k ∉ t := by
    intro h
    have := Finset.mem_Icc.1 ((Finset.mem_powersetCard.1 ht).1 h)
    omega
  have hmem {s : Finset ℕ} (hs : s ∈ (draws n).filter (X · = k)) : k ∈ s := by
    rw [Finset.mem_filter, draws, Finset.mem_powersetCard] at hs
    rw [← hs.2]
    exact X_mem (Finset.card_pos.1 (by omega))
  rw [← Nat.add_sub_cancel (k - 1) 1, ← Nat.card_Icc 1 (k - 1), ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun s _ ↦ s.erase k) (fun t _ ↦ insert k t) ?_ ?_ ?_ ?_
  · intro s hs
    have hk' := hmem hs
    rw [Finset.mem_filter, draws, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsub, hcard⟩, hX⟩ := hs
    refine Finset.mem_powersetCard.2 ⟨fun a ha ↦ ?_, by rw [Finset.card_erase_of_mem hk', hcard]⟩
    obtain ⟨hak, ha⟩ := Finset.mem_erase.1 ha
    have h₁ := le_X ha
    have h₂ := Finset.mem_Icc.1 (hsub ha)
    rw [Finset.mem_Icc]
    omega
  · intro t ht
    have hk' := hnot ht
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 ht
    rw [Finset.mem_filter, draws, Finset.mem_powersetCard]
    refine ⟨⟨fun a ha ↦ ?_, by rw [Finset.card_insert_of_notMem hk', hcard]⟩, ?_⟩
    · rw [cards, Finset.mem_Icc]
      rcases Finset.mem_insert.1 ha with rfl | ha
      · omega
      · have := Finset.mem_Icc.1 (hsub ha)
        omega
    · refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) (le_X (Finset.mem_insert_self k t))
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact le_rfl
      · have := Finset.mem_Icc.1 (hsub ha)
        simp only [id]
        omega
  · intro s hs
    exact Finset.insert_erase (hmem hs)
  · intro t ht
    exact Finset.erase_insert (hnot ht)

/-- X の値は 1 以上 n 以下である。 -/
theorem X_mem_Icc {n : ℕ} {s : Finset ℕ} (hs : s ∈ draws n) : X s ∈ Finset.Icc 1 n := by
  rw [draws, Finset.mem_powersetCard] at hs
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  exact hs.1 (X_mem hne)

/-- X の総和は ∑ₖ k · (X = k となる取り出し方の数) = ∑ₖ k · ₖ₋₁C₂。 -/
theorem sum_X (n : ℕ) :
    ∑ s ∈ draws n, (X s : ℚ) = ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * ((k - 1).choose 2 : ℕ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun s hs ↦ X_mem_Icc hs)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Finset.sum_congr rfl (g := fun _ ↦ (k : ℚ)) (fun s hs ↦ by rw [(Finset.mem_filter.1 hs).2]),
    Finset.sum_const, card_X_eq hk.1 hk.2, nsmul_eq_mul, mul_comm]

/-- ∑_{k=1}^{n} k · ₖ₋₁C₂ = (n + 1)n(n - 1)(n - 2)/8
（k(k - 1)(k - 2) = {(k + 1)k(k - 1)(k - 2) - k(k - 1)(k - 2)(k - 3)}/4 による和の計算）。 -/
theorem sum_mul_choose (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * ((k - 1).choose 2 : ℕ) =
      ((n : ℚ) + 1) * n * (n - 1) * (n - 2) / 8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, Nat.cast_choose_two]
    push_cast
    ring

/-- X の期待値は 3(n + 1)/4 である。 -/
theorem main (n : ℕ) (hn : 3 ≤ n) : expectation n = 3 * ((n : ℚ) + 1) / 4 := by
  have h₁ : (n : ℚ) ≠ 0 := by norm_cast; omega
  have h₂ : (n : ℚ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; norm_cast; omega
  have h₃ : (n : ℚ) - 2 ≠ 0 := by
    rw [sub_ne_zero]; norm_cast; omega
  rw [expectation, sum_X, sum_mul_choose, card_draws]
  field_simp
  ring

end NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation
