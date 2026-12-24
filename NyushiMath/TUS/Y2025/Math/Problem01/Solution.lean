module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.RiemannSum
import NyushiMath.Lib.Sum

/-!
# 東京理科大学 2025年度入試 理学部第一部 数学科・応用数学科指定 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/Math/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.Math.Problem01

open Filter Topology

/-- 条件 0 < x ≤ n/2，0 < y ≤ n/2，n/2 ≤ x + y < n をすべてみたす格子点 (x, y) 全体。 -/
def points (n : ℕ) : Set (ℤ × ℤ) :=
  {p | (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ n / 2) ∧ (0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ n / 2) ∧
    ((n : ℝ) / 2 ≤ p.1 + p.2 ∧ (p.1 + p.2 : ℝ) < n)}

/-- 条件をすべてみたす格子点の個数 A_n。 -/
noncomputable def A (n : ℕ) : ℕ := (points n).ncard

/-- (2n + 1)/2 = n + 1/2 なので，A_{2n+1} で数える条件は，整数 x，y については
1 ≤ x ≤ n，1 ≤ y ≤ n，n - y + 1 ≤ x ≤ 2n - y と同値。 -/
theorem mem_points_odd {n : ℕ} {p : ℤ × ℤ} :
    p ∈ points (2 * n + 1) ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) ∧
      ((n : ℤ) - p.2 + 1 ≤ p.1 ∧ p.1 ≤ 2 * n - p.2) := by
  have hx : (p.1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) / 2 ↔ 2 * p.1 ≤ 2 * n + 1 := by
    rw [le_div_iff₀ two_pos, mul_comm]
    exact_mod_cast Iff.rfl
  have hy : (p.2 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) / 2 ↔ 2 * p.2 ≤ 2 * n + 1 := by
    rw [le_div_iff₀ two_pos, mul_comm]
    exact_mod_cast Iff.rfl
  have hl : ((2 * n + 1 : ℕ) : ℝ) / 2 ≤ p.1 + p.2 ↔ 2 * n + 1 ≤ (p.1 + p.2) * 2 := by
    rw [div_le_iff₀ two_pos]
    exact_mod_cast Iff.rfl
  have hu : (p.1 + p.2 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) ↔ p.1 + p.2 < 2 * n + 1 := by
    exact_mod_cast Iff.rfl
  rw [points, Set.mem_ofPred_eq, hx, hy, hl, hu, Int.cast_pos, Int.cast_pos]
  omega

/-- 2n/2 = n なので，A_{2n} で数える条件は，整数 x，y については
1 ≤ x ≤ n，1 ≤ y ≤ n，n - y ≤ x ≤ 2n - y - 1 と同値。 -/
theorem mem_points_even {n : ℕ} {p : ℤ × ℤ} :
    p ∈ points (2 * n) ↔ (1 ≤ p.1 ∧ p.1 ≤ n) ∧ (1 ≤ p.2 ∧ p.2 ≤ n) ∧
      ((n : ℤ) - p.2 ≤ p.1 ∧ p.1 ≤ 2 * n - p.2 - 1) := by
  have h : ((2 * n : ℕ) : ℝ) / 2 = n := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  have hl : (n : ℝ) ≤ p.1 + p.2 ↔ (n : ℤ) ≤ p.1 + p.2 := by exact_mod_cast Iff.rfl
  have hu : (p.1 + p.2 : ℝ) < ((2 * n : ℕ) : ℝ) ↔ p.1 + p.2 < 2 * n := by exact_mod_cast Iff.rfl
  have hx (z : ℤ) : (z : ℝ) ≤ n ↔ z ≤ n := by exact_mod_cast Iff.rfl
  rw [points, Set.mem_ofPred_eq, h, hx, hx, hl, hu, Int.cast_pos, Int.cast_pos]
  omega

/-- 条件をみたす格子点は有限個。 -/
theorem finite_points (n : ℕ) : (points n).Finite := by
  refine (Set.finite_Icc ((0 : ℤ), (0 : ℤ)) ((n : ℤ), (n : ℤ))).subset ?_
  rintro ⟨x, y⟩ ⟨⟨hx, _⟩, ⟨hy, _⟩, _, h⟩
  simp only at hx hy h
  have hx' : 0 < x := by exact_mod_cast hx
  have hy' : 0 < y := by exact_mod_cast hy
  have h' : x + y < n := by exact_mod_cast h
  simp only [Set.mem_Icc, Prod.mk_le_mk]
  omega

/-- (1) A_5 = 3，A_6 = 7，A_7 = 6。 -/
theorem part1 : A 5 = 3 ∧ A 6 = 7 ∧ A 7 = 6 := by
  -- 条件をみたす格子点を図示して書き出す。
  have h₅ : points 5 = ↑({(1, 2), (2, 1), (2, 2)} : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    rw [show 5 = 2 * 2 + 1 from rfl, mem_points_odd]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  have h₆ : points 6 =
      ↑({(2, 1), (3, 1), (1, 2), (2, 2), (3, 2), (1, 3), (2, 3)} : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    rw [show 6 = 2 * 3 from rfl, mem_points_even]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  have h₇ : points 7 =
      ↑({(3, 1), (2, 2), (3, 2), (1, 3), (2, 3), (3, 3)} : Finset (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    rw [show 7 = 2 * 3 + 1 from rfl, mem_points_odd]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [A, h₅, Set.ncard_coe_finset]
    rfl
  · rw [A, h₆, Set.ncard_coe_finset]
    rfl
  · rw [A, h₇, Set.ncard_coe_finset]
    rfl

/-- 格子点の集合 S の直線 y = k 上の部分が a ≤ x ≤ b の範囲の点全体なら，その個数は b - a + 1
（a ≤ b + 1 のとき）。 -/
theorem ncard_row {S : Set (ℤ × ℤ)} {k a b : ℤ} (h : ∀ x, (x, k) ∈ S ↔ a ≤ x ∧ x ≤ b)
    (hab : a ≤ b + 1) : ({p ∈ S | p.2 = k}.ncard : ℤ) = b - a + 1 := by
  have hS : {p ∈ S | p.2 = k} = (fun x : ℤ ↦ (x, k)) '' ↑(Finset.Icc a b) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_image, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, rfl⟩
      exact ⟨x, (h x).1 hxy, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨(h x).2 hx, rfl⟩
  rw [hS, Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Set.ncard_coe_finset,
    Int.card_Icc]
  omega

/-- 1 ≤ k ≤ n のとき，A_{2n+1} で数える格子点のうち直線 y = k 上にあるものは，
n - k + 1 ≤ x ≤ n の k 個。 -/
theorem ncard_row_odd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    {p ∈ points (2 * n + 1) | p.2 = k}.ncard = k := by
  have h := ncard_row (S := points (2 * n + 1)) (k := k) (a := n - k + 1) (b := n)
    (fun x ↦ by rw [mem_points_odd]; dsimp only; omega) (by omega)
  omega

/-- (i) 1 ≤ k ≤ n - 1 のとき，A_{2n} で数える格子点のうち直線 y = k 上にあるものは，
n - k ≤ x ≤ n の k + 1 個。 -/
theorem ncard_row_even_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    {p ∈ points (2 * n) | p.2 = k}.ncard = k + 1 := by
  have h := ncard_row (S := points (2 * n)) (k := k) (a := n - k) (b := n)
    (fun x ↦ by rw [mem_points_even]; dsimp only; omega) (by omega)
  omega

/-- (ii) A_{2n} で数える格子点のうち直線 y = n 上にあるものは，1 ≤ x ≤ n - 1 の n - 1 個。 -/
theorem ncard_row_even_self {n : ℕ} (hn : 1 ≤ n) :
    ({p ∈ points (2 * n) | p.2 = n}.ncard : ℤ) = n - 1 := by
  have h := ncard_row (S := points (2 * n)) (k := n) (a := 1) (b := n - 1)
    (fun x ↦ by rw [mem_points_even]; dsimp only; omega) (by omega)
  omega

/-- A_{2n+1} は，直線 y = k 上の個数 k を k = 1, …, n について足して n(n + 1)/2。 -/
theorem A_odd (n : ℕ) : (A (2 * n + 1) : ℝ) = n * (n + 1) / 2 := by
  have h : A (2 * n + 1) = ∑ k ∈ Finset.Icc 1 n, k := by
    rw [A, NyushiMath.ncard_eq_sum_ncard_slice (finite_points _) Prod.snd (Finset.Icc 1 n)
      fun p hp ↦ ⟨p.2.toNat, by
        rw [mem_points_odd] at hp
        rw [Finset.mem_Icc]
        omega⟩]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk, hkn⟩ := Finset.mem_Icc.1 hk
    exact ncard_row_odd hk hkn
  rw [h, Nat.cast_sum, NyushiMath.sum_Icc_id]

/-- n ≥ 1 のとき，A_{2n} は，直線 y = k 上の個数 k + 1 を k = 1, …, n - 1 について足し，直線 y = n 上の
個数 n - 1 を加えて (n + 4)(n - 1)/2。 -/
theorem A_even {n : ℕ} (hn : 1 ≤ n) : (A (2 * n) : ℝ) = (n + 4) * (n - 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : A (2 * (m + 1)) = ∑ k ∈ Finset.Icc 1 m, (k + 1) + m := by
    rw [A, NyushiMath.ncard_eq_sum_ncard_slice (finite_points _) Prod.snd (Finset.Icc 1 (m + 1))
      fun p hp ↦ ⟨p.2.toNat, by
        rw [mem_points_even] at hp
        rw [Finset.mem_Icc]
        omega⟩, Finset.sum_Icc_succ_top (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk, hkm⟩ := Finset.mem_Icc.1 hk
      exact ncard_row_even_of_lt hk (by omega)
    · have := ncard_row_even_self hn
      omega
  rw [h]
  push_cast
  rw [Finset.sum_add_distrib, NyushiMath.sum_Icc_id, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- (2) 自然数 n に対して A_{2n+1} = n(n + 1)/2，2 以上の自然数 n に対して
A_{2n} = (n + 4)(n - 1)/2。 -/
theorem part2 :
    (∀ n : ℕ, 1 ≤ n → (A (2 * n + 1) : ℝ) = n * (n + 1) / 2) ∧
      ∀ n : ℕ, 2 ≤ n → (A (2 * n) : ℝ) = (n + 4) * (n - 1) / 2 :=
  ⟨fun n _ ↦ A_odd n, fun _ hn ↦ A_even (by omega)⟩

/-- 自然数 n に対して 1/A_{2n+1} = 2・1/(n(n + 1))。 -/
theorem one_div_A_odd {n : ℕ} (hn : 1 ≤ n) :
    1 / (A (2 * n + 1) : ℝ) = 2 * (1 / (n * (n + 1))) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [part2.1 n hn]
  field_simp

/-- (3) 自然数 m に対して，1/A_{2n+1} の n = 1 から m までの和は 2m/(m + 1)。 -/
theorem part3 {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, 1 / (A (2 * n + 1) : ℝ) = 2 * m / (m + 1) := by
  have hm₁ : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_congr rfl fun n hn ↦ one_div_A_odd (Finset.mem_Icc.1 hn).1, ← Finset.mul_sum,
    NyushiMath.sum_Icc_one_div_mul_succ]
  field_simp
  ring

/-- 2 以上の自然数 n に対して 1/A_{2n} = 2/((n - 1)(n + 4)) = (2/5)(1/(n - 1) - 1/(n + 4))。 -/
theorem one_div_A_even {n : ℕ} (hn : 2 ≤ n) :
    1 / (A (2 * n) : ℝ) = 2 / 5 * (1 / ((n : ℝ) - 1) - 1 / (n + 4)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (n : ℝ) + 4 ≠ 0 := by linarith
  rw [part2.2 n hn]
  field_simp
  ring

/-- 途中が消えて，1/A_{2n} の n = 2 から m までの和は
(2/5){1 + 1/2 + 1/3 + 1/4 + 1/5 - (1/m + 1/(m + 1) + 1/(m + 2) + 1/(m + 3) + 1/(m + 4))}。 -/
theorem sum_one_div_A_even {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m, 1 / (A (2 * n) : ℝ) =
      2 / 5 * (1 + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 5 -
        (1 / m + 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 2 : ℕ) : ℝ) + 1 / ((m + 3 : ℕ) : ℝ) +
          1 / ((m + 4 : ℕ) : ℝ))) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, one_div_A_even (by omega)]
    push_cast
    rw [add_sub_cancel_right]
    ring

/-- (4) 1/A_{2n} の n = 2 から m までの和は，m → ∞ のとき 137/150 に収束する。 -/
theorem part4 :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 2 m, 1 / (A (2 * n) : ℝ)) atTop (𝓝 (137 / 150)) := by
  have h (j : ℕ) : Tendsto (fun m : ℕ ↦ 1 / ((m + j : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun m : ℕ ↦ 1 / (m : ℝ)) j).2
      tendsto_one_div_atTop_nhds_zero_nat
  have hlim := ((((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)).const_sub
    (1 + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 5)).const_mul (2 / 5 : ℝ)
  rw [show (2 / 5 : ℝ) * (1 + 1 / 2 + 1 / 3 + 1 / 4 + 1 / 5 - (0 + 0 + 0 + 0 + 0)) = 137 / 150 by
    norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [sum_one_div_A_even hm, add_zero]

/-- A_{4m+1}/A_{2n+1} = 2m(2m + 1)/(n(n + 1)) なので，
log(A_{4m+1}/A_{2n+1}) = log 2 + log(m/n) + log((2m + 1)/(n + 1))。 -/
theorem log_A_div_A {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Real.log ((A (4 * m + 1) : ℝ) / A (2 * n + 1)) =
      Real.log 2 + Real.log (m / n) + Real.log ((2 * m + 1) / (n + 1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show 4 * m + 1 = 2 * (2 * m) + 1 by ring, part2.1 (2 * m) (by omega), part2.1 n hn,
    ← Real.log_mul two_ne_zero (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp

/-- n = m のとき log(m/n) = 0 で，n = m + k とおくと log(m/(m + k)) = -log(1 + k/m) なので，
log(m/n) の n = m から 2m までの和は -Σ_{k=1}^m log(1 + k/m)。 -/
theorem sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc m (2 * m), Real.log ((m : ℝ) / n) =
      -∑ k ∈ Finset.Icc 1 m, Real.log (1 + k / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : ∑ n ∈ Finset.Ioc m (2 * m), Real.log ((m : ℝ) / n) =
      ∑ k ∈ Finset.Icc 1 m, Real.log ((m : ℝ) / ((k + m : ℕ) : ℝ)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_add' (fun n : ℕ ↦ Real.log ((m : ℝ) / n)) 1 (m + 1) m]
    congr 1
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega), div_self hm'.ne', Real.log_one, zero_add, h,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.log_inv]
  congr 1
  push_cast
  field_simp
  ring

/-- n = 2m のとき log((2m + 1)/(n + 1)) = 0 で，n = m + k - 1 とおくと
log((2m + 1)/(m + k)) = log(2 + 1/m) - log(1 + k/m) なので，
log((2m + 1)/(n + 1)) の n = m から 2m までの和は m log(2 + 1/m) - Σ_{k=1}^m log(1 + k/m)。 -/
theorem sum_log_succ_div {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc m (2 * m), Real.log ((2 * m + 1) / ((n : ℝ) + 1)) =
      m * Real.log (2 + 1 / m) - ∑ k ∈ Finset.Icc 1 m, Real.log (1 + k / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : ∑ n ∈ Finset.Ico m (2 * m), Real.log ((2 * m + 1) / ((n : ℝ) + 1)) =
      ∑ k ∈ Finset.Icc 1 m, Real.log ((2 * m + 1) / ((k + m : ℕ) : ℝ)) := by
    have h' := Finset.sum_Ico_add' (fun n : ℕ ↦ Real.log ((2 * m + 1) / (n : ℝ))) m (2 * m) 1
    simp only [Nat.cast_add_one] at h'
    rw [h', ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_add' (fun n : ℕ ↦ Real.log ((2 * m + 1) / (n : ℝ))) 1 (m + 1) m]
    congr 1
    ext n
    simp only [Finset.mem_Ico]
    omega
  rw [← Finset.sum_Ico_add_eq_sum_Icc (by omega), h, Nat.cast_mul, Nat.cast_ofNat,
    div_self (by positivity), Real.log_one, add_zero]
  have hc : (m : ℝ) * Real.log (2 + 1 / m) = ∑ _k ∈ Finset.Icc 1 m, Real.log (2 + 1 / (m : ℝ)) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

/-- 自然数 m に対して，(1/m) Σ_{n=m}^{2m} log(A_{4m+1}/A_{2n+1}) =
(1 + 1/m) log 2 + log(2 + 1/m) - 2・(1/m) Σ_{k=1}^m log(1 + k/m)。 -/
theorem mean_log_eq {m : ℕ} (hm : 1 ≤ m) :
    1 / (m : ℝ) * ∑ n ∈ Finset.Icc m (2 * m), Real.log ((A (4 * m + 1) : ℝ) / A (2 * n + 1)) =
      (1 + 1 / m) * Real.log 2 + Real.log (2 + 1 / m) -
        2 * (1 / m * ∑ k ∈ Finset.Icc 1 m, Real.log (1 + k / m)) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_congr rfl fun n hn ↦ log_A_div_A hm (hm.trans (Finset.mem_Icc.1 hn).1),
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_log_div hm, sum_log_succ_div hm,
    Finset.sum_const, Nat.card_Icc, show 2 * m + 1 - m = m + 1 by omega, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- ∫₀¹ log(1 + x) dx = 2 log 2 - 1。 -/
theorem integral_log_one_add : ∫ x in (0 : ℝ)..1, Real.log (1 + x) = 2 * Real.log 2 - 1 := by
  rw [intervalIntegral.integral_comp_add_left Real.log, integral_log, add_zero, Real.log_one,
    one_add_one_eq_two]
  ring

/-- 区分求積法により，(1/m) Σ_{k=1}^m log(1 + k/m) → ∫₀¹ log(1 + x) dx = 2 log 2 - 1。 -/
theorem tendsto_mean_log_one_add :
    Tendsto (fun m : ℕ ↦ 1 / (m : ℝ) * ∑ k ∈ Finset.Icc 1 m, Real.log (1 + k / m)) atTop
      (𝓝 (2 * Real.log 2 - 1)) := by
  have hf : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Icc 0 1) :=
    ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.1]
  rw [← integral_log_one_add]
  exact NyushiMath.tendsto_sum_Icc_div hf

/-- (5) log(A_{4m+1}/A_{2n+1}) の n = m から 2m までの和の 1/m 倍は，m → ∞ のとき
2 - 2 log 2 に収束する。 -/
theorem part5 :
    Tendsto (fun m : ℕ ↦ 1 / (m : ℝ) *
      ∑ n ∈ Finset.Icc m (2 * m), Real.log ((A (4 * m + 1) : ℝ) / A (2 * n + 1)))
      atTop (𝓝 (2 - 2 * Real.log 2)) := by
  have h₀ : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h₁ : Tendsto (fun m : ℕ ↦ Real.log (2 + 1 / (m : ℝ))) atTop (𝓝 (Real.log (2 + 0))) :=
    (h₀.const_add 2).log (by norm_num)
  have hlim := (((h₀.const_add 1).mul_const (Real.log 2)).add h₁).sub
    (tendsto_mean_log_one_add.const_mul 2)
  rw [show (1 + 0) * Real.log 2 + Real.log (2 + 0) - 2 * (2 * Real.log 2 - 1) =
    2 - 2 * Real.log 2 by rw [add_zero, add_zero]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [mean_log_eq hm]

namespace Alt.Symmetry

/-- 正方形 1 ≤ x ≤ n，1 ≤ y ≤ n に含まれる格子点は n² 個。 -/
theorem ncard_square (n : ℕ) :
    {p : ℤ × ℤ | (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n}.ncard = n ^ 2 := by
  have h : {p : ℤ × ℤ | (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n} =
      ↑(Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  rw [h, Set.ncard_coe_finset, Finset.card_product, Int.card_Icc]
  simp [sq]

/-- 正方形 1 ≤ x ≤ n，1 ≤ y ≤ n の格子点のうち，対角線 x + y = n + 1 上のものは n 個。 -/
theorem ncard_diagonal (n : ℕ) :
    {p : ℤ × ℤ | ((1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1 + p.2 = n + 1}.ncard = n := by
  have h : {p : ℤ × ℤ | ((1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1 + p.2 = n + 1} =
      (fun x : ℤ ↦ (x, (n : ℤ) + 1 - x)) '' ↑(Finset.Icc (1 : ℤ) n) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_Icc, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨x, by omega, rfl, by omega⟩
    · rintro ⟨a, h, rfl, rfl⟩
      omega
  rw [h, Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Set.ncard_coe_finset,
    Int.card_Icc]
  simp

/-- A_{2n+1} で数える格子点は，正方形 1 ≤ x ≤ n，1 ≤ y ≤ n の x + y ≥ n + 1 の部分にある。これと，
正方形の中心に関して対称に移した部分（x + y ≤ n + 1）を合わせると正方形全体になり，重なりは対角線
x + y = n + 1 なので，2A_{2n+1} = n² + n。 -/
theorem two_mul_A_odd (n : ℕ) : 2 * A (2 * n + 1) = n ^ 2 + n := by
  set f : ℤ × ℤ → ℤ × ℤ := fun p ↦ ((n : ℤ) + 1 - p.1, (n : ℤ) + 1 - p.2) with hf
  have hcard : (f '' points (2 * n + 1)).ncard = A (2 * n + 1) := by
    refine Set.ncard_image_of_injective _ fun p q h ↦ ?_
    simp only [hf, Prod.mk.injEq] at h
    ext <;> omega
  have hmem (p : ℤ × ℤ) : p ∈ f '' points (2 * n + 1) ↔
      ((1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1 + p.2 ≤ n + 1 := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_points_odd] at hq
      simp only [hf]
      omega
    · intro h
      refine ⟨f p, ?_, by simp [hf]⟩
      rw [mem_points_odd]
      simp only [hf]
      omega
  have hunion : points (2 * n + 1) ∪ f '' points (2 * n + 1) =
      {p : ℤ × ℤ | (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n} := by
    ext p
    rw [Set.mem_union, hmem, mem_points_odd, Set.mem_ofPred_eq]
    omega
  have hinter : points (2 * n + 1) ∩ f '' points (2 * n + 1) =
      {p : ℤ × ℤ | ((1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n) ∧ p.1 + p.2 = n + 1} := by
    ext p
    rw [Set.mem_inter_iff, hmem, mem_points_odd, Set.mem_ofPred_eq]
    omega
  have h := Set.ncard_union_add_ncard_inter _ _ (finite_points (2 * n + 1))
    ((finite_points (2 * n + 1)).image f)
  rw [hunion, hinter, ncard_square, ncard_diagonal, hcard, A] at h
  rw [A]
  omega

/-- A_{2n} で数える格子点に点 (n, n) を加えたものは，A_{2n+1} で数える格子点に直線 x + y = n 上の
n - 1 個を加えたものと一致するので，A_{2n} + 2 = A_{2n+1} + n。 -/
theorem A_even_add_two {n : ℕ} (hn : 1 ≤ n) : A (2 * n) + 2 = A (2 * n + 1) + n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set D : Set (ℤ × ℤ) := {p | ((1 ≤ p.1 ∧ p.1 ≤ m) ∧ 1 ≤ p.2 ∧ p.2 ≤ m) ∧ p.1 + p.2 = m + 1}
    with hD
  have hDfin : D.Finite :=
    (Set.finite_Icc ((1 : ℤ), (1 : ℤ)) ((m : ℤ), (m : ℤ))).subset fun p hp ↦
      ⟨⟨hp.1.1.1, hp.1.2.1⟩, ⟨hp.1.1.2, hp.1.2.2⟩⟩
  have hnot : (((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)) ∉ points (2 * (m + 1)) := by
    rw [mem_points_even]
    dsimp only
    omega
  have hdisj : Disjoint (points (2 * (m + 1) + 1)) D := by
    rw [Set.disjoint_left]
    intro p hp hpD
    rw [mem_points_odd] at hp
    rw [hD, Set.mem_ofPred_eq] at hpD
    omega
  have h : insert (((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)) (points (2 * (m + 1))) =
      points (2 * (m + 1) + 1) ∪ D := by
    ext ⟨x, y⟩
    rw [Set.mem_insert_iff, Set.mem_union, mem_points_even, mem_points_odd, hD, Set.mem_ofPred_eq,
      Prod.mk.injEq]
    dsimp only
    omega
  have h' := congrArg Set.ncard h
  rw [Set.ncard_insert_of_notMem hnot (finite_points _),
    Set.ncard_union_eq hdisj (finite_points _) hDfin, ncard_diagonal] at h'
  rw [A, A]
  omega

/-- (2) 別解（正方形の対称性）：自然数 n に対して A_{2n+1} = n(n + 1)/2，2 以上の自然数 n に対して
A_{2n} = (n + 4)(n - 1)/2。 -/
theorem part2 :
    (∀ n : ℕ, 1 ≤ n → (A (2 * n + 1) : ℝ) = n * (n + 1) / 2) ∧
      ∀ n : ℕ, 2 ≤ n → (A (2 * n) : ℝ) = (n + 4) * (n - 1) / 2 := by
  have h (n : ℕ) : 2 * (A (2 * n + 1) : ℝ) = n ^ 2 + n := by exact_mod_cast two_mul_A_odd n
  refine ⟨fun n _ ↦ by linarith [h n], fun n hn ↦ ?_⟩
  have h' : (A (2 * n) : ℝ) + 2 = A (2 * n + 1) + n := by
    exact_mod_cast A_even_add_two (by omega : 1 ≤ n)
  linarith [h n]

end Alt.Symmetry

namespace Alt.Stirling

/-- スターリングの公式から，(1/N) log N! - log N → -1。 -/
theorem tendsto_log_factorial :
    Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) * Real.log (N.factorial : ℝ) - Real.log N) atTop
      (𝓝 (-1)) := by
  have h₀ : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- log(N!/(√(2N)(N/e)^N)) → log √π なので，1/N 倍すると 0 に収束する。
  have hs : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ) * Real.log (Stirling.stirlingSeq N)) atTop (𝓝 0) := by
    simpa using h₀.mul (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity))
  have hl : Tendsto (fun N : ℕ ↦ Real.log N / N) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hlim := ((hs.add (h₀.mul_const (1 / 2 * Real.log 2))).add (hl.const_mul (1 / 2))).sub_const 1
  rw [show (0 : ℝ) + 0 * (1 / 2 * Real.log 2) + 1 / 2 * 0 - 1 = -1 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero hN',
    Real.log_div hN' (Real.exp_pos 1).ne', Real.log_exp]
  field_simp
  ring

/-- n = m から 2m までの log n の和は log (2m)! - log m! + log m。 -/
theorem sum_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc m (2 * m), Real.log n =
      Real.log ((2 * m).factorial : ℝ) - Real.log (m.factorial : ℝ) + Real.log m := by
  rw [← Real.sum_log_eq_log_factorial, ← Real.sum_log_eq_log_factorial,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) (by omega : m ≤ 2 * m),
    ← Finset.add_sum_Ioc_eq_sum_Icc (by omega)]
  ring

/-- n = m から 2m までの log(n + 1) の和は log (2m)! + log(2m + 1) - log m!。 -/
theorem sum_log_succ (m : ℕ) :
    ∑ n ∈ Finset.Icc m (2 * m), Real.log ((n : ℝ) + 1) =
      Real.log ((2 * m).factorial : ℝ) + Real.log (2 * m + 1) - Real.log (m.factorial : ℝ) := by
  have h : ∑ n ∈ Finset.Icc m (2 * m), Real.log ((n : ℝ) + 1) =
      ∑ n ∈ Finset.Ioc m (2 * m + 1), Real.log n := by
    have h' := Finset.sum_Ico_add' (fun n : ℕ ↦ Real.log n) m (2 * m + 1) 1
    simp only [Nat.cast_add_one] at h'
    rw [← Finset.Ico_add_one_right_eq_Icc, h', Finset.Ico_add_one_add_one_eq_Ioc]
  have h₁ := (Real.sum_log_eq_log_factorial (N := 2 * m + 1)).symm
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) (by omega : m ≤ 2 * m + 1),
    Real.sum_log_eq_log_factorial, Nat.factorial_succ, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)] at h₁
  push_cast at h₁
  rw [h]
  linarith

/-- 自然数 m に対して，ε(N) = (1/N) log N! - log N とおくと，
(1/m) Σ_{n=m}^{2m} log(A_{4m+1}/A_{2n+1}) =
2ε(m) - 4ε(2m) + log(2 + 1/m) - 3 log 2 + (1/m) log 2。 -/
theorem mean_log_eq {m : ℕ} (hm : 1 ≤ m) :
    1 / (m : ℝ) * ∑ n ∈ Finset.Icc m (2 * m), Real.log ((A (4 * m + 1) : ℝ) / A (2 * n + 1)) =
      2 * (1 / (m : ℝ) * Real.log (m.factorial : ℝ) - Real.log m) -
        4 * (1 / ((2 * m : ℕ) : ℝ) * Real.log ((2 * m).factorial : ℝ) -
          Real.log ((2 * m : ℕ) : ℝ)) +
        Real.log (2 + 1 / m) - 3 * Real.log 2 + 1 / m * Real.log 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ n ∈ Finset.Icc m (2 * m), Real.log ((A (4 * m + 1) : ℝ) / A (2 * n + 1)) =
      Real.log 2 + Real.log m + Real.log (2 * m + 1) - Real.log n - Real.log ((n : ℝ) + 1) := by
    intro n hn
    have hn₁ : 1 ≤ n := hm.trans (Finset.mem_Icc.1 hn).1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₁
    rw [log_A_div_A hm hn₁, Real.log_div hm'.ne' hn'.ne',
      Real.log_div (by positivity) (by positivity)]
    ring
  have h₂ : Real.log (2 + 1 / (m : ℝ)) = Real.log (2 * m + 1) - Real.log m := by
    rw [← Real.log_div (by positivity) hm'.ne']
    congr 1
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_log hm,
    sum_log_succ, Finset.sum_const, Nat.card_Icc, show 2 * m + 1 - m = m + 1 by omega,
    nsmul_eq_mul, h₂]
  push_cast
  rw [Real.log_mul two_ne_zero hm'.ne']
  field_simp
  ring

/-- (5) 別解（スターリングの公式）：log(A_{4m+1}/A_{2n+1}) の n = m から 2m までの和の 1/m 倍は，m → ∞ のとき
2 - 2 log 2 に収束する。 -/
theorem part5 :
    Tendsto (fun m : ℕ ↦ 1 / (m : ℝ) *
      ∑ n ∈ Finset.Icc m (2 * m), Real.log ((A (4 * m + 1) : ℝ) / A (2 * n + 1)))
      atTop (𝓝 (2 - 2 * Real.log 2)) := by
  have h₀ : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h₁ : Tendsto (fun m : ℕ ↦ Real.log (2 + 1 / (m : ℝ))) atTop (𝓝 (Real.log (2 + 0))) :=
    (h₀.const_add 2).log (by norm_num)
  have h₂ := tendsto_log_factorial.comp
    (tendsto_id.const_mul_atTop' (two_pos : 0 < 2) : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)
  have hlim := ((((tendsto_log_factorial.const_mul 2).sub (h₂.const_mul 4)).add h₁).sub_const
    (3 * Real.log 2)).add (h₀.mul_const (Real.log 2))
  rw [show 2 * -1 - 4 * -1 + Real.log (2 + 0) - 3 * Real.log 2 + 0 * Real.log 2 =
    2 - 2 * Real.log 2 by rw [add_zero]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [mean_log_eq hm]
  rfl

end Alt.Stirling

end NyushiMath.TUS.Y2025.Math.Problem01
