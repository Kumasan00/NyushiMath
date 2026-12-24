module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem04/README.md)

複素数 `u` と実数 `r` についての不等式 u > r は，「`u` は実数（虚部が 0）で，実部が `r` より大きい」
と表す。N_n 個の実数 θ_{n,k}（k = 1, 2, …, N_n）は `θ n : ℕ → ℝ` で表し，`Set.Icc 1 (N n)` の外の
番号での値は使わない。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem04

open Complex Filter Topology
open scoped ComplexConjugate

/-- z の条件：|z| = 1，かつ (z - z̄)/(2i) > 0。 -/
def Admissible (z : ℂ) : Prop :=
  ‖z‖ = 1 ∧ ((z - conj z) / (2 * I)).im = 0 ∧ 0 < ((z - conj z) / (2 * I)).re

/-- 規則 (R_n[z]) の点 A を表す複素数 α_n = z^{4n}。 -/
def α (n : ℕ) (z : ℂ) : ℂ := z ^ (4 * n)

/-- 規則 (R_n[z]) の点 B を表す複素数 β_n = |z + 1|² z^{4n+1}。 -/
noncomputable def β (n : ℕ) (z : ℂ) : ℂ := (‖z + 1‖ : ℂ) ^ 2 * z ^ (4 * n + 1)

/-- 規則 (R_n[z]) の点 C を表す複素数 γ_n = z^{4n+2}。 -/
def γ (n : ℕ) (z : ℂ) : ℂ := z ^ (4 * n + 2)

/-- 規則 (R_n[z]) により定まる，三角形 ABC の重心を表す複素数 w_n。 -/
noncomputable def w (n : ℕ) (z : ℂ) : ℂ := (α n z + β n z + γ n z) / 3

/-- 規則 (R_n[z]) の3点 A，B，C は三角形をなす（同一直線上にない）。 -/
theorem affineIndependent_abc {z : ℂ} (hz : Admissible z) (n : ℕ) :
    AffineIndependent ℝ ![α n z, β n z, γ n z] := by
  sorry

/-- w_n が2つの条件 (i) w_n + w̄_n = 0，(ii) (w_n - w̄_n)/(2i) > 2/3 を共に満たす複素数 z の全体。 -/
def solutions (n : ℕ) : Set ℂ :=
  {z | Admissible z ∧ w n z + conj (w n z) = 0 ∧
    ((w n z - conj (w n z)) / (2 * I)).im = 0 ∧ 2 / 3 < ((w n z - conj (w n z)) / (2 * I)).re}

/-- 偏角が θ の複素数 cos θ + i sin θ（z_{n,k} は θ = θ_{n,k} の場合）。 -/
noncomputable def point (θ : ℝ) : ℂ := Real.cos θ + I * Real.sin θ

/-- N_n と θ_{n,k} の条件：(i)，(ii) を共に満たす複素数 z の個数は（有限で）N であり，それら N 個の
複素数は cos θ_k + i sin θ_k（k = 1, 2, …, N，0 < θ_1 < θ_2 < … < θ_N < π）と表される。 -/
def IsArgs (n N : ℕ) (θ : ℕ → ℝ) : Prop :=
  (solutions n).encard = N ∧ (∀ k ∈ Set.Icc 1 N, 0 < θ k ∧ θ k < Real.pi) ∧
    StrictMonoOn θ (Set.Icc 1 N) ∧ (fun k ↦ point (θ k)) '' Set.Icc 1 N = solutions n

/-- 1 以上の各整数 n に対して，N_n と θ_{n,k} が存在する。 -/
theorem exists_isArgs {n : ℕ} (hn : 1 ≤ n) : ∃ N θ, IsArgs n N θ := by
  sorry

/-- 問1 N_n = n，θ_{n,k} = (4k - 3)π/(2(4n + 1))（k = 1, 2, …, n）。 -/
theorem part1 {n N : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (h : IsArgs n N θ) :
    N = n ∧ ∀ k ∈ Set.Icc 1 n, θ k = (4 * k - 3) / (2 * (4 * n + 1)) * Real.pi := by
  sorry

/-- 問2 (z_{n,k})^{4n+1} = i（k = 1, 2, …, N_n）。 -/
theorem part2 {n N : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (h : IsArgs n N θ) :
    ∀ k ∈ Set.Icc 1 N, point (θ k) ^ (4 * n + 1) = I := by
  sorry

/-- 問3 (k - 1)π/(2N_n) ≦ θ_{n,k} ≦ kπ/(2N_n)（k = 1, 2, …, N_n）。 -/
theorem part3 {n N : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (h : IsArgs n N θ) :
    ∀ k ∈ Set.Icc 1 N,
      (k - 1) / (2 * N) * Real.pi ≤ θ k ∧ θ k ≤ k / (2 * N) * Real.pi := by
  sorry

/-- 問4 w_{n,k} を z = z_{n,k} に対する w_n とすると，n → ∞ のとき
(1/N_n) ∑_{k=1}^{N_n} w_{n,k}/i → (2/3)(1 + 4/π)。 -/
theorem part4 {N : ℕ → ℕ} {θ : ℕ → ℕ → ℝ} (h : ∀ n, 1 ≤ n → IsArgs n (N n) (θ n)) :
    Tendsto (fun n ↦ 1 / (N n : ℂ) * ∑ k ∈ Finset.Icc 1 (N n), w n (point (θ n k)) / I)
      atTop (𝓝 ((2 / 3 * (1 + 4 / Real.pi) : ℝ) : ℂ)) := by
  sorry

end NyushiMath.NMS.Y2025.LateMedicine.Problem04
