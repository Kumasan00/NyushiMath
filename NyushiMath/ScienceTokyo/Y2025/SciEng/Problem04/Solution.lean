module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem04

open Real Filter Topology

/-- 数列 {aₙ} の定義：a₁ = a₂ = 1，a_{n+2} = a_{n+1} + aₙ (n = 1, 2, 3, …)。 -/
def SeqA (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ a 2 = 1 ∧ ∀ n ≥ 1, a (n + 2) = a (n + 1) + a n

/-- 数列 {bₙ} の定義：tan bₙ = 1/aₙ，ただし 0 < bₙ < π/2 (n = 1, 2, 3, …)。 -/
def SeqB (a b : ℕ → ℝ) : Prop :=
  ∀ n ≥ 1, tan (b n) = 1 / a n ∧ 0 < b n ∧ b n < π / 2

/-- (1) n ≥ 2 に対して a_{n+1} a_{n-1} - aₙ² = (-1)ⁿ。 -/
theorem part1 (a : ℕ → ℝ) (ha : SeqA a) :
    ∀ n ≥ 2, a (n + 1) * a (n - 1) - a n ^ 2 = (-1) ^ n := by
  obtain ⟨h1, h2, hrec⟩ := ha
  have key : ∀ k ≥ 1, a (k + 2) * a k - a (k + 1) ^ 2 = (-1) ^ (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num [hrec 1 le_rfl, h1, h2]
    | succ k hk ih =>
      -- a_{k+3} a_{k+1} - a_{k+2}² = -(a_{k+2} a_k - a_{k+1}²)
      have e1 := hrec (k + 1) (by omega)
      have e2 := hrec k hk
      rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at *
      rw [pow_succ (-1 : ℝ) (k + 1), ← ih]
      linear_combination a (k + 1) * e1 - a (k + 2) * e2
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simpa [Nat.add_sub_cancel] using key k (by omega)

/-- n ≥ 1 に対して aₙ ≥ 1，a_{n+1} ≥ n（{aₙ} は 1 以上で，n とともに大きくなる）。 -/
theorem one_le_and_le_succ (a : ℕ → ℝ) (ha : SeqA a) :
    ∀ n ≥ 1, 1 ≤ a n ∧ (n : ℝ) ≤ a (n + 1) := by
  obtain ⟨h1, h2, hrec⟩ := ha
  have key : ∀ n : ℕ, n ≥ 1 → (n : ℝ) ≤ a (n + 1) ∧ (n + 1 : ℝ) ≤ a (n + 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [hrec 1 le_rfl, h1, h2]
    | succ k hk ih =>
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      refine ⟨by push_cast; linarith [ih.2], ?_⟩
      rw [hrec (k + 1) (by omega)]
      push_cast
      linarith [ih.1, ih.2]
  intro n hn
  refine ⟨?_, (key n hn).1⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [h1]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := (key k (by omega)).1
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith

/-- n ≥ 1 に対して bₙ = arctan(1/aₙ)。 -/
theorem b_eq_arctan (a b : ℕ → ℝ) (hb : SeqB a b) : ∀ n ≥ 1, b n = arctan (1 / a n) := by
  intro n hn
  obtain ⟨htan, hpos, hlt⟩ := hb n hn
  rw [← htan, arctan_tan (by linarith [pi_pos]) hlt]

/-- {aₙ} に対して条件をみたす {bₙ} が存在する：aₙ ≥ 1 > 0 なので bₙ = arctan(1/aₙ) とおける。 -/
theorem exists_seqB (a : ℕ → ℝ) (ha : SeqA a) : ∃ b, SeqB a b := by
  refine ⟨fun n ↦ arctan (1 / a n), fun n hn ↦ ⟨tan_arctan _, ?_, arctan_lt_pi_div_two _⟩⟩
  have : 0 < a n := by linarith [(one_le_and_le_succ a ha n hn).1]
  exact arctan_pos.2 (by positivity)

/-- m ≥ 1 に対して a_{2m+1} a_{2m+2} - 1 = a_{2m} a_{2m+3}（(1) で n = 2m+1 とした式から）。 -/
theorem mul_sub_one_eq (a : ℕ → ℝ) (ha : SeqA a) :
    ∀ m ≥ 1, a (2 * m + 1) * a (2 * m + 2) - 1 = a (2 * m) * a (2 * m + 3) := by
  intro m hm
  have h := part1 a ha (2 * m + 1) (by omega)
  simp only [Nat.add_sub_cancel, pow_succ, pow_mul] at h
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring] at h
  have hrec2 := ha.2.2 (2 * m) (by omega)
  rw [ha.2.2 (2 * m + 1) (by omega)]
  norm_num at h
  linear_combination -h + a (2 * m + 1) * hrec2

/-- m ≥ 1 に対して b_{2m+1} + b_{2m+2} = b_{2m}（arctan の加法定理）。 -/
theorem b_add (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) :
    ∀ m ≥ 1, b (2 * m + 1) + b (2 * m + 2) = b (2 * m) := by
  intro m hm
  have hpos := one_le_and_le_succ a ha
  have h0 := (hpos (2 * m) (by omega)).1
  have h1 := (hpos (2 * m + 1) (by omega)).1
  have h2 := (hpos (2 * m + 2) (by omega)).1
  have h3 := (hpos (2 * m + 3) (by omega)).1
  have hprod := mul_sub_one_eq a ha m hm
  have hrec := ha.2.2 (2 * m + 1) (by omega)
  rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring] at hrec
  have hlt : 1 / a (2 * m + 1) * (1 / a (2 * m + 2)) < 1 := by
    rw [div_mul_div_comm, one_mul, div_lt_one (by positivity)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < a (2 * m)) (by linarith : (0 : ℝ) < a (2 * m + 3))]
  rw [b_eq_arctan a b hb _ (by omega), b_eq_arctan a b hb _ (by omega),
    b_eq_arctan a b hb _ (by omega), arctan_add hlt]
  congr 1
  have : a (2 * m) * a (2 * m + 3) ≠ 0 := by positivity
  field_simp
  rw [hprod, ← hrec, div_eq_one_iff_eq this]
  ring

/-- (2) m ≥ 1 に対して a_{2m} tan(b_{2m+1} + b_{2m+2}) = 1。 -/
theorem part2 (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) :
    ∀ m ≥ 1, a (2 * m) * tan (b (2 * m + 1) + b (2 * m + 2)) = 1 := by
  intro m hm
  have h0 := (one_le_and_le_succ a ha (2 * m) (by omega)).1
  rw [b_add a b ha hb m hm, (hb (2 * m) (by omega)).1]
  field_simp

/-- b₁ = b₂ = π/4（a₁ = a₂ = 1 より）。 -/
theorem b_one_two (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) : b 1 = π / 4 ∧ b 2 = π / 4 := by
  rw [b_eq_arctan a b hb 1 le_rfl, b_eq_arctan a b hb 2 (by norm_num), ha.1, ha.2.1]
  norm_num [arctan_one]

/-- 部分和は ∑_{m=0}^N b_{2m+1} = π/2 - b_{2N+2}（b_{2m+1} = b_{2m} - b_{2m+2} の和をとる）。 -/
theorem sum_eq (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), b (2 * m + 1) = π / 2 - b (2 * N + 2) := by
  induction N with
  | zero =>
    obtain ⟨h1, h2⟩ := b_one_two a b ha hb
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero]
    rw [h1, h2]
    ring
  | succ N ih =>
    have h := b_add a b ha hb (N + 1) (by omega)
    rw [show 2 * (N + 1) = 2 * N + 2 by ring] at h
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) + 1 = 2 * N + 2 + 1 by ring,
      show 2 * (N + 1) + 2 = 2 * N + 2 + 2 by ring]
    linarith

/-- b_{2N+2} → 0 (N → ∞)（a_{2N+2} → ∞ より 1/a_{2N+2} → 0）。 -/
theorem tendsto_b_zero (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) :
    Tendsto (fun N ↦ b (2 * N + 2)) atTop (𝓝 0) := by
  have hge := one_le_and_le_succ a ha
  have hinf : Tendsto (fun N : ℕ ↦ a (2 * N + 2)) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ ?_) tendsto_natCast_atTop_atTop
    have := (hge (2 * N + 1) (by omega)).2
    push_cast at this
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have h := (continuous_arctan.tendsto 0).comp hinf.inv_tendsto_atTop
  rw [arctan_zero] at h
  refine h.congr fun N ↦ ?_
  simp [b_eq_arctan a b hb (2 * N + 2) (by omega)]

/-- (3) 無限級数 ∑_{m=0}^∞ b_{2m+1} は π/2 に収束する。 -/
theorem part3 (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range (N + 1), b (2 * m + 1)) atTop (𝓝 (π / 2)) := by
  have h := (tendsto_b_zero a b ha hb).const_sub (π / 2)
  rw [sub_zero] at h
  exact h.congr fun N ↦ (sum_eq a b ha hb N).symm

namespace Alt.Determinant

/-- n ≥ 2 に対して，Q = [[1, 1], [1, 0]] の n 乗は Qⁿ = [[a_{n+1}, aₙ], [aₙ, a_{n-1}]]
（Q² = [[2, 1], [1, 1]] から，右から Q を掛けて帰納法）。 -/
theorem pow_eq (a : ℕ → ℝ) (ha : SeqA a) :
    ∀ n ≥ 2, (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ n =
      !![a (n + 1), a n; a n, a (n - 1)] := by
  obtain ⟨h1, h2, hrec⟩ := ha
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hrec 1 le_rfl, h1, h2, sq, Matrix.mul_fin_two]
    norm_num
  | succ n hn ih =>
    rw [pow_succ, ih, hrec n (by omega), show n + 1 - 1 = n by omega]
    have e := hrec (n - 1) (by omega)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at e
    rw [e, Matrix.mul_fin_two]
    simp only [mul_one, mul_zero, add_zero]

/-- (1) 別解（行列式）：n ≥ 2 に対して a_{n+1} a_{n-1} - aₙ² = (-1)ⁿ。 -/
theorem part1 (a : ℕ → ℝ) (ha : SeqA a) :
    ∀ n ≥ 2, a (n + 1) * a (n - 1) - a n ^ 2 = (-1) ^ n := by
  intro n hn
  -- det(Qⁿ) = (det Q)ⁿ = (-1)ⁿ
  have h := Matrix.det_pow (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) n
  rw [pow_eq a ha n hn, Matrix.det_fin_two_of, Matrix.det_fin_two_of] at h
  rw [sq, h]
  norm_num

end Alt.Determinant

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem04
