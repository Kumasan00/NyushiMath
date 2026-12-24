module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 情報理工学域 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/InfoEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.InfoEng.Problem04

open Filter

/-- 数列 {aₙ}，{bₙ}，{cₙ} の条件：a₁ = 1，b₁ = 2，c₁ = 3，
a_{n+1} = bₙ + cₙ，b_{n+1} = cₙ + aₙ，c_{n+1} = aₙ + bₙ (n = 1, 2, 3, …)。 -/
def Seq (a b c : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ b 1 = 2 ∧ c 1 = 3 ∧
    ∀ n ≥ 1, a (n + 1) = b n + c n ∧ b (n + 1) = c n + a n ∧ c (n + 1) = a n + b n

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a b c, Seq a b c := by
  refine ⟨fun n ↦ 2 ^ n + (-1) ^ n, fun n ↦ 2 ^ n, fun n ↦ 2 ^ n + (-1) ^ (n + 1),
    by norm_num, by norm_num, by norm_num, fun n _ ↦ ⟨?_, ?_, ?_⟩⟩ <;> ring

/-- (i) a₂ = 5，b₂ = 4，c₂ = 3。 -/
theorem part1 {a b c : ℕ → ℝ} (h : Seq a b c) : a 2 = 5 ∧ b 2 = 4 ∧ c 2 = 3 := by
  obtain ⟨ha, hb, hc, hrec⟩ := h
  obtain ⟨h1, h2, h3⟩ := hrec 1 le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hb, hc]; norm_num
  · rw [h2, hc, ha]; norm_num
  · rw [h3, ha, hb]; norm_num

/-- ① - ② より，a_{n+1} - b_{n+1} = -(aₙ - bₙ)。 -/
theorem sub_ab_succ {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) - b (n + 1) = -(a n - b n) := by
  obtain ⟨h1, h2, -⟩ := h.2.2.2 n hn
  rw [h1, h2]; ring

/-- ③ - ② より，c_{n+1} - b_{n+1} = -(cₙ - bₙ)。 -/
theorem sub_cb_succ {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    c (n + 1) - b (n + 1) = -(c n - b n) := by
  obtain ⟨-, h2, h3⟩ := h.2.2.2 n hn
  rw [h2, h3]; ring

/-- (ii) n ≥ 1 のとき，aₙ - bₙ = (-1)ⁿ，cₙ - bₙ = (-1)ⁿ⁻¹。 -/
theorem part2 {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    a n - b n = (-1) ^ n ∧ c n - b n = (-1) ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => rw [h.1, h.2.1, h.2.2.1]; norm_num
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [sub_ab_succ h hn, sub_cb_succ h hn, ih.1, ih.2]
    simp only [Nat.add_sub_cancel]
    constructor <;> ring

/-- (ii) より，b_{n+1} = 2bₙ。 -/
theorem b_succ {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    b (n + 1) = 2 * b n := by
  obtain ⟨hab, hcb⟩ := part2 h hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at hcb
  rw [(h.2.2.2 _ hn).2.1, show a (k + 1) = b (k + 1) + (-1) ^ (k + 1) by linarith,
    show c (k + 1) = b (k + 1) + (-1) ^ k by linarith]
  ring

/-- (iii) n ≥ 1 のとき，bₙ = 2ⁿ。 -/
theorem part3 {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) : b n = 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [h.2.1]; norm_num
  | succ n hn ih => rw [b_succ h hn, ih]; ring

/-- (iv) n ≥ 1 のとき，aₙ = 2ⁿ + (-1)ⁿ，cₙ = 2ⁿ + (-1)ⁿ⁻¹。 -/
theorem part4 {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ n + (-1) ^ n ∧ c n = 2 ^ n + (-1) ^ (n - 1) := by
  obtain ⟨hab, hcb⟩ := part2 h hn
  have hb := part3 h hn
  constructor <;> linarith

/-- n ≥ 1 のとき，aₙ/cₙ ≥ 1/3（項が 0 に収束しない）。 -/
theorem one_third_le_div {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    1 / 3 ≤ a n / c n := by
  obtain ⟨ha, hc⟩ := part4 h hn
  have h2 : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hp : |((-1 : ℝ) ^ n)| = 1 := by simp
  have hq : |((-1 : ℝ) ^ (n - 1))| = 1 := by simp
  have hc0 : 0 < c n := by
    rw [hc]; linarith [neg_abs_le ((-1 : ℝ) ^ (n - 1))]
  rw [le_div_iff₀ hc0, ha, hc]
  linarith [neg_abs_le ((-1 : ℝ) ^ n), le_abs_self ((-1 : ℝ) ^ (n - 1))]

/-- (v) 無限級数 ∑_{n=1}^∞ aₙ/cₙ は +∞ に発散する（部分和 ∑_{n=1}^N aₙ/cₙ が +∞ に発散する）。 -/
theorem part5 {a b c : ℕ → ℝ} (h : Seq a b c) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, a n / c n) atTop atTop := by
  refine tendsto_atTop_mono (fun N ↦ ?_)
    (Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 3) tendsto_natCast_atTop_atTop)
  calc (N : ℝ) * (1 / 3) = ∑ n ∈ Finset.Icc 1 N, (1 / 3 : ℝ) := by simp
    _ ≤ ∑ n ∈ Finset.Icc 1 N, a n / c n :=
      Finset.sum_le_sum fun n hn ↦ one_third_le_div h (Finset.mem_Icc.1 hn).1

end NyushiMath.UEC.Y2025.InfoEng.Problem04
