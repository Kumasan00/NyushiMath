module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence
import NyushiMath.Lib.RootsOfUnity

/-!
# 横浜国立大学 2026年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem03/README.md)

ルーレット A を 1 回まわした結果は `x : Fin m` で表し，出た整数は `num x = x + 1`（1 から m まで）
とする。A を n 回まわした結果は `ω : Fin n → Fin m`（`ω i` は i + 1 回目の結果）で表し，
mⁿ 通りの列はどれも同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem03

open Finset

/-- ルーレット A の結果 `x : Fin m` で出た整数（1 から m まで）：x + 1。 -/
def num {m : ℕ} (x : Fin m) : ℕ := x + 1

/-- M(m, n)：A を n 回まわした結果が ω のとき，記録した n 個の整数の合計。 -/
def M {m n : ℕ} (ω : Fin n → Fin m) : ℕ := ∑ i, num (ω i)

/-- 事象 E の確率：A を n 回まわした結果の mⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (m n : ℕ) (E : (Fin n → Fin m) → Prop) [DecidablePred E] : ℚ :=
  #{ω | E ω} / m ^ n

/-- n + 1 回まわした結果 ω のあとに x を続けた列の合計は，ω の合計に x で出た整数を足したもの。 -/
theorem M_snoc {m n : ℕ} (ω : Fin n → Fin m) (x : Fin m) :
    M (Fin.snoc (α := fun _ ↦ Fin m) ω x) = M ω + num x := by
  simp [M, Fin.sum_univ_castSucc]

/-- n + 1 回目で場合分けして数える：n + 1 回まわした結果のうち合計が P を満たすものの個数は，
n 回目までの結果 ω ごとの，n + 1 回目の結果 x で M(ω) + (x で出た整数) が P を満たすものの
個数の和。 -/
theorem card_succ {m n : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    #{ω : Fin (n + 1) → Fin m | P (M ω)} = ∑ ω : Fin n → Fin m, #{x : Fin m | P (M ω + num x)} := by
  rw [NyushiMath.card_filter_snoc]
  simp only [M_snoc, card_filter]
  exact sum_comm

/-- 余事象の確率：E が起こらない確率は 1 - (E の確率)。 -/
theorem prob_not {m n : ℕ} (hm : 0 < m) (E : (Fin n → Fin m) → Prop) [DecidablePred E] :
    prob m n (fun ω ↦ ¬E ω) = 1 - prob m n E := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := NyushiMath.prob_compl (K := ℚ) E
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  unfold prob
  exact_mod_cast h

/-- (1) M(2, 2) が 2 で割り切れる確率は 1/2。 -/
theorem part1 : prob 2 2 (fun ω ↦ 2 ∣ M ω) = 1 / 2 := by
  -- 4 通りの出方のうち，合計が 2（1 + 1）または 4（2 + 2）となる 2 通り
  have h : #{ω : Fin 2 → Fin 2 | 2 ∣ M ω} = 2 := by decide
  rw [prob, h]
  norm_num

/-- 1, 2, 3 のうち c に足して 2 で割り切れるものは，c が偶数なら 2 の 1 個，奇数なら 1, 3 の
2 個。 -/
theorem card_two_dvd_add (c : ℕ) :
    #{x : Fin 3 | 2 ∣ c + num x} = if 2 ∣ c then 1 else 2 := by
  have h : ∀ x : Fin 3, 2 ∣ c + num x ↔ 2 ∣ c % 2 + num x := fun x ↦ by
    simp only [Nat.dvd_iff_mod_eq_zero]; omega
  rw [filter_congr fun x _ ↦ h x]
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    simp only [hc, Nat.dvd_iff_mod_eq_zero] <;> decide

/-- M(3, n) が 2 で割り切れる確率を pₙ とすると，pₙ₊₁ = (1/3)pₙ + (2/3)(1 - pₙ)：n 回目までの
合計が偶数なら n + 1 回目に 2（確率 1/3），奇数なら 1 か 3（確率 2/3）が出ればよい。 -/
theorem prob_two_dvd_succ (n : ℕ) :
    prob 3 (n + 1) (fun ω ↦ 2 ∣ M ω) =
      1 / 3 * prob 3 n (fun ω ↦ 2 ∣ M ω) + 2 / 3 * (1 - prob 3 n (fun ω ↦ 2 ∣ M ω)) := by
  rw [← prob_not (by norm_num)]
  unfold prob
  rw [card_succ]
  simp only [card_two_dvd_add, sum_ite, sum_const, smul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp

/-- p₁ = 1/3：1 回目に 2 が出るとき。 -/
theorem prob_two_dvd_one : prob 3 1 (fun ω ↦ 2 ∣ M ω) = 1 / 3 := by
  have h : #{ω : Fin 1 → Fin 3 | 2 ∣ M ω} = 1 := by decide
  rw [prob, h]
  norm_num

/-- (2) M(3, n) が 2 で割り切れる確率は (1/2){1 + (-1/3)ⁿ}。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob 3 n (fun ω ↦ 2 ∣ M ω) = 1 / 2 * (1 + (-1 / 3) ^ n) := by
  -- pₙ₊₁ = -(1/3)pₙ + 2/3 より pₙ₊₁ - 1/2 = -(1/3)(pₙ - 1/2)
  have h := NyushiMath.eq_of_succ_eq_mul_add_of_one_le (a := fun k ↦ prob 3 k (fun ω ↦ 2 ∣ M ω))
    (p := -1 / 3) (q := 2 / 3) (by norm_num) (fun k _ ↦ by
      simp only [prob_two_dvd_succ k]
      ring) hn
  rw [h, prob_two_dvd_one, ← pow_sub_one_mul (by omega : n ≠ 0)]
  ring

/-- 1 から m までのうち c に足して m で割り切れるものはちょうど 1 個（m - (c を m で割った余り)）。 -/
theorem card_dvd_add {m : ℕ} (hm : 0 < m) (c : ℕ) : #{x : Fin m | m ∣ c + num x} = 1 := by
  have hc := Nat.mod_lt c hm
  rw [card_eq_one]
  refine ⟨⟨m - 1 - c % m, by omega⟩, ?_⟩
  ext x
  have hx := x.isLt
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
  -- c = m q + r（0 ≤ r < m）で，m ∣ c + x + 1 ⇔ m ∣ r + x + 1 ⇔ r + x + 1 = m
  have key : m ∣ c + num x ↔ m ∣ c % m + (x + 1) := by
    conv_lhs => rw [← Nat.div_add_mod c m, add_assoc]
    exact Nat.dvd_add_right (dvd_mul_right m _)
  rw [key]
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · have : m * (k + 1 + 1) = m * k + 2 * m := by ring
      omega
  · intro h
    exact ⟨1, by omega⟩

/-- (3) M(m, n) が m で割り切れる確率は 1/m。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    prob m n (fun ω ↦ m ∣ M ω) = 1 / m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- n 回目までの合計がどうであっても，n + 1 回目に条件を満たす出方はちょうど 1 通り
  -- （確率 1/m）なので，qₙ₊₁ = (1/m)qₙ + (1/m)(1 - qₙ) = 1/m
  unfold prob
  rw [card_succ]
  simp only [card_dvd_add hm, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, mul_one]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  rw [pow_succ]
  field_simp

/-- 1 から 2026 までのうち c に足して 3 で割った余りが j となるものの個数：2026 = 675 × 3 + 1
より，3 で割った余りが 1 の数が 676 個，2 の数と 0 の数が 675 個ずつあるので，c + 1 を 3 で
割った余りが j なら 676 個，そうでなければ 675 個。 -/
theorem card_mod_three (c : ℕ) {j : ℕ} (hj : j < 3) :
    #{x : Fin 2026 | (c + num x) % 3 = j} = 675 + if (c + 1) % 3 = j then 1 else 0 := by
  -- x で出た整数は k + 1（0 ≤ k < 2026）で，(c + k + 1) を 3 で割った余りが j ⇔ k ≡ 2(c + 1) + j
  have h1 : #{x : Fin 2026 | (c + num x) % 3 = j} =
      #{k ∈ range 2026 | (c + (k + 1)) % 3 = j} := by
    simp only [card_filter]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ if (c + (k + 1)) % 3 = j then 1 else 0) 2026
  have h2 : #{k ∈ range 2026 | (c + (k + 1)) % 3 = j} =
      #{k ∈ range 2026 | k ≡ 2 * (c + 1) + j [MOD 3]} :=
    congrArg card <| filter_congr fun k _ ↦ by unfold Nat.ModEq; omega
  rw [h1, h2, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by norm_num)]
  split_ifs <;> omega

/-- M(2026, n) を 3 で割った余りが 0, 1, 2 となる確率を rₙ, sₙ, tₙ とし，a = 675/2026，
b = 1/2026 とおくと，rₙ₊₁ = a rₙ + a sₙ + (a + b) tₙ = a + b tₙ，sₙ₊₁ = a + b rₙ，
tₙ₊₁ = a + b sₙ：n + 1 回目の合計を 3 で割った余りが j' となるのは，n 回目までの合計 c が
c + 1 ≡ j'（余り j）なら確率 a + b，そうでなければ確率 a。 -/
theorem prob_mod_three_succ (n : ℕ) {j j' : ℕ} (hj' : j' < 3)
    (h : ∀ c, (c + 1) % 3 = j' ↔ c % 3 = j) :
    prob 2026 (n + 1) (fun ω ↦ M ω % 3 = j') =
      675 / 2026 + 1 / 2026 * prob 2026 n (fun ω ↦ M ω % 3 = j) := by
  unfold prob
  rw [card_succ (· % 3 = j')]
  simp only [card_mod_three _ hj', h, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul, sum_boole]
  push_cast
  rw [pow_succ]
  field_simp

/-- rₙ₊₃ - 1/3 = b³(rₙ - 1/3)：rₙ₊₃ = a + b tₙ₊₂ = a + b(a + b sₙ₊₁) = a + ba + b²(a + b rₙ)
= b³ rₙ + a(1 + b + b²) で，a = (1 - b)/3。 -/
theorem prob_mod_three_add_three (n : ℕ) :
    prob 2026 (n + 3) (fun ω ↦ M ω % 3 = 0) - 1 / 3 =
      (1 / 2026) ^ 3 * (prob 2026 n (fun ω ↦ M ω % 3 = 0) - 1 / 3) := by
  have hr := prob_mod_three_succ (n + 2) (j := 2) (j' := 0) (by norm_num) (fun c ↦ by omega)
  have ht := prob_mod_three_succ (n + 1) (j := 1) (j' := 2) (by norm_num) (fun c ↦ by omega)
  have hs := prob_mod_three_succ n (j := 0) (j' := 1) (by norm_num) (fun c ↦ by omega)
  rw [hr, ht, hs]
  ring

/-- r₁ = a = 675/2026：1 回目に 3, 6, …, 2025 が出るとき。 -/
theorem prob_mod_three_one : prob 2026 1 (fun ω ↦ M ω % 3 = 0) = 675 / 2026 := by
  rw [prob_mod_three_succ 0 (j := 2) (j' := 0) (by norm_num) (fun c ↦ by omega)]
  simp [prob, M]

/-- (4) n を 3 で割った余りが 1 のとき，M(2026, n) が 3 で割り切れる確率は
(1/3)(1 - 1/2026ⁿ)。 -/
theorem part4 (n : ℕ) (hn : 0 < n) (hn3 : n % 3 = 1) :
    prob 2026 n (fun ω ↦ 3 ∣ M ω) = 1 / 3 * (1 - 1 / 2026 ^ n) := by
  have h : prob 2026 n (fun ω ↦ 3 ∣ M ω) = prob 2026 n (fun ω ↦ M ω % 3 = 0) := by
    simp only [prob, Nat.dvd_iff_mod_eq_zero]
  -- n = 3k + 1 とおくと，r₃ₖ₊₁ - 1/3 は公比 b³ の等比数列なので r₃ₖ₊₁ - 1/3 = b³ᵏ(r₁ - 1/3)
  have key := NyushiMath.eq_mul_pow_of_succ
    (a := fun k ↦ prob 2026 (3 * k + 1) (fun ω ↦ M ω % 3 = 0) - 1 / 3) (r := (1 / 2026) ^ 3)
    fun k ↦ by
      have h3 := prob_mod_three_add_three (3 * k + 1)
      rwa [show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring] at h3
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
  have hk : prob 2026 (3 * k + 1) (fun ω ↦ M ω % 3 = 0) - 1 / 3 =
      (prob 2026 1 (fun ω ↦ M ω % 3 = 0) - 1 / 3) * ((1 / 2026) ^ 3) ^ k := key k
  rw [h, sub_eq_iff_eq_add.1 hk, prob_mod_three_one, ← pow_mul, one_div_pow, pow_add]
  ring

namespace Alt.RootsOfUnity

/-- ∑_{x} w^{(x で出た整数)} = w(1 + w + ⋯ + w^{N-1})。 -/
theorem sum_pow_num {K : Type*} [Field K] (w : K) (N : ℕ) :
    ∑ x : Fin N, w ^ num x = w * ∑ i ∈ range N, w ^ i := by
  rw [mul_sum]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ w ^ (i + 1)) N |>.trans
    (sum_congr rfl fun i _ ↦ by ring)

/-- (2) 別解（1 の 2 乗根）：ζ = -1 とすると 2 × (個数) = 3ⁿ + (-1)ⁿ。 -/
theorem part2 (n : ℕ) (_hn : 0 < n) :
    prob 3 n (fun ω ↦ 2 ∣ M ω) = 1 / 2 * (1 + (-1 / 3) ^ n) := by
  have h := NyushiMath.card_two_dvd_sum_eq (K := ℚ) (num (m := 3)) n
  have h3 : ∑ x : Fin 3, (-1 : ℚ) ^ num x = -1 := by
    simp [Fin.sum_univ_three, num]
    norm_num
  rw [h3, Fintype.card_fin] at h
  unfold prob M
  rw [div_pow]
  field_simp
  push_cast at h
  linear_combination (3 : ℚ) ^ n * h

/-- (3) 別解（1 の m 乗根）：ζ を 1 の原始 m 乗根とすると，m × (個数) = mⁿ（k ≠ 0 の項は
1 + ζᵏ + ⋯ + ζ^{k(m-1)} = 0 により消える）。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    prob m n (fun ω ↦ m ∣ M ω) = 1 / m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have h := NyushiMath.card_dvd_sum_eq hζ (num (m := m)) n
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ'] at h
  have h0 : ∀ k ∈ range m', (∑ x : Fin (m' + 1), (ζ ^ (k + 1)) ^ num x) ^ n = 0 := by
    intro k hk
    have hk' : ¬(m' + 1 ∣ k + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by simp at hk; omega)
    have hs : ∑ i ∈ range (m' + 1), (ζ ^ (k + 1)) ^ i = 0 := by
      simp_rw [← pow_mul, mul_comm (k + 1), pow_mul]
      rw [NyushiMath.sum_pow_pow_eq_ite hζ, ite_eq_right_iff.mpr fun h ↦ absurd h hk']
    rw [sum_pow_num, hs, mul_zero, zero_pow hn.ne']
  rw [sum_congr rfl h0, sum_const_zero, zero_add] at h
  simp only [pow_zero, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have h' : (m' + 1) * #{ω : Fin n → Fin (m' + 1) | m' + 1 ∣ M ω} = (m' + 1) ^ n := by
    exact_mod_cast h
  unfold prob
  have hm' : ((m' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff (pow_ne_zero _ hm') hm']
  rw [one_mul, ← Nat.cast_pow, ← h']
  push_cast
  ring

/-- w³ = 1，w ≠ 1 なら ∑_{x} w^{(x で出た整数)} = w：w(1 + w + ⋯ + w²⁰²⁵) =
w(w²⁰²⁶ - 1)/(w - 1) で，w²⁰²⁶ = w。 -/
theorem sum_pow_num_2026 {w : ℂ} (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) :
    ∑ x : Fin 2026, w ^ num x = w := by
  have h2026 : w ^ 2026 = w := by
    rw [show 2026 = 3 * 675 + 1 by norm_num, pow_add, pow_mul, hw3, one_pow, one_mul, pow_one]
  rw [sum_pow_num, geom_sum_eq hw1, h2026, div_self (sub_ne_zero.mpr hw1), mul_one]

/-- (4) 別解（1 の 3 乗根）：ζ を 1 の原始 3 乗根とすると，3 × (個数) = 2026ⁿ + ζⁿ + ζ²ⁿ で，
n ≡ 1 (mod 3) なら ζⁿ + ζ²ⁿ = ζ + ζ² = -1。 -/
theorem part4 (n : ℕ) (hn : 0 < n) (hn3 : n % 3 = 1) :
    prob 2026 n (fun ω ↦ 3 ∣ M ω) = 1 / 3 * (1 - 1 / 2026 ^ n) := by
  have hζ := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have h := NyushiMath.card_three_dvd_sum_eq hζ (num (m := 2026)) n
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by norm_num)
  have hζ2 : ζ ^ 2 ≠ 1 := fun h' ↦ by
    have := (hζ.pow_eq_one_iff_dvd 2).mp h'
    omega
  have hζ3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hsum : 1 + ζ + ζ ^ 2 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ] using this
  rw [Fintype.card_fin, sum_pow_num_2026 hζ3 hζ1,
    sum_pow_num_2026 (by rw [← pow_mul, mul_comm, pow_mul, hζ3, one_pow]) hζ2] at h
  simp only [← M.eq_1] at h
  obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
  have h1 : ζ ^ (3 * q + 1) = ζ := by rw [pow_add, pow_mul, hζ3, one_pow, one_mul, pow_one]
  have h2 : (ζ ^ 2) ^ (3 * q + 1) = ζ ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, h1]
  rw [h1, h2] at h
  have h' : 3 * #{ω : Fin (3 * q + 1) → Fin 2026 | 3 ∣ M ω} + 1 = 2026 ^ (3 * q + 1) := by
    have : (3 : ℂ) * #{ω : Fin (3 * q + 1) → Fin 2026 | 3 ∣ M ω} + 1 =
        2026 ^ (3 * q + 1) := by
      linear_combination h + hsum
    exact_mod_cast this
  unfold prob
  have hpow : ((2026 : ℕ) : ℚ) ^ (3 * q + 1) ≠ 0 := by positivity
  rw [div_eq_iff hpow]
  have h'' : (3 : ℚ) * #{ω : Fin (3 * q + 1) → Fin 2026 | 3 ∣ M ω} + 1 = 2026 ^ (3 * q + 1) := by
    exact_mod_cast h'
  field_simp
  linear_combination (2026 : ℚ) ^ (3 * q + 1) * h''

end Alt.RootsOfUnity

namespace Alt.Conditioning

/-- n + 1 回の結果のうち，i + 1 回目にはじめて z 以外が出て，合計が P を満たすものの個数は，ほかの
n 回の結果 τ（i 回目までは z ばかり）ごとの，i + 1 回目の結果 x（z 以外）で，τ の合計に x で出た
整数を足したものが P を満たすものの個数の和。 -/
theorem card_first_ne {m n : ℕ} (z : Fin m) (i : Fin (n + 1)) (P : ℕ → Prop) [DecidablePred P] :
    #{ω : Fin (n + 1) → Fin m | (ω i ≠ z ∧ ∀ j < i, ω j = z) ∧ P (M ω)} =
      ∑ τ : Fin n → Fin m with ∀ j, i.succAbove j < i → τ j = z,
        #{x : Fin m | x ≠ z ∧ P (M τ + num x)} := by
  rw [card_filter, ← (Fin.insertNthEquiv (fun _ ↦ Fin m) i).sum_comp, Fintype.sum_prod_type,
    sum_comm, sum_filter]
  refine sum_congr rfl fun τ _ ↦ ?_
  have hM : ∀ x, M (Fin.insertNth (α := fun _ ↦ Fin m) i x τ) = M τ + num x := fun x ↦ by
    simp [M, Fin.sum_univ_succAbove _ i, add_comm]
  have hz : ∀ x, (∀ j < i, Fin.insertNth (α := fun _ ↦ Fin m) i x τ j = z) ↔
      ∀ j, i.succAbove j < i → τ j = z := fun x ↦ by
    rw [Fin.forall_iff_succAbove i]
    simp
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, hM, hz]
  split_ifs with h
  · simp only [eq_true h, and_true, card_filter]
  · simp only [eq_false h, and_false, false_and, ite_false, sum_const_zero]

/-- z 以外が 1 回でも出る結果は，はじめて z 以外が出る回によって分けられる。 -/
theorem card_exists_ne {m n : ℕ} (z : Fin m) (E : (Fin n → Fin m) → Prop) [DecidablePred E] :
    #{ω : Fin n → Fin m | (∃ i, ω i ≠ z) ∧ E ω} =
      ∑ i, #{ω : Fin n → Fin m | (ω i ≠ z ∧ ∀ j < i, ω j = z) ∧ E ω} := by
  rw [← card_biUnion]
  · congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨h, hE⟩
      obtain ⟨i, hi, hmin⟩ := WellFounded.has_min wellFounded_lt {i | ω i ≠ z} h
      exact ⟨i, ⟨hi, fun j hj ↦ not_not.1 fun h ↦ hmin j h hj⟩, hE⟩
    · rintro ⟨i, ⟨hi, -⟩, hE⟩
      exact ⟨⟨i, hi⟩, hE⟩
  · intro i _ i' _ hne
    rw [Function.onFun, disjoint_left]
    intro ω h h'
    simp only [mem_filter, mem_univ, true_and] at h h'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h.1.1 (h'.1.2 i hlt)
    · exact h'.1.1 (h.1.2 i' hlt)

/-- z 以外の整数を d で割った余りが均等（どの c についても，c に足して d で割り切れるものが z 以外の
1/d）ならば，z 以外が 1 回でも出る結果のうち，合計が d で割り切れるものは 1/d：はじめて z 以外が
出る回のほかの回の結果を固定すると，その回に出る整数の余りが均等だから。 -/
theorem card_dvd_of_uniform {m d : ℕ} (z : Fin m)
    (h : ∀ c, d * #{x : Fin m | x ≠ z ∧ d ∣ c + num x} = #{x : Fin m | x ≠ z}) (n : ℕ) :
    d * #{ω : Fin n → Fin m | (∃ i, ω i ≠ z) ∧ d ∣ M ω} =
      #{ω : Fin n → Fin m | ∃ i, ω i ≠ z} := by
  obtain _ | n := n
  · simp
  have h₁ := card_exists_ne (n := n + 1) z fun _ ↦ True
  simp only [and_true] at h₁
  rw [card_exists_ne, h₁, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h₂ := card_first_ne z i fun _ ↦ True
  simp only [and_true] at h₂
  rw [card_first_ne z i (d ∣ ·), h₂, mul_sum]
  exact sum_congr rfl fun τ _ ↦ h _

/-- z 以外が 1 回でも出る結果は，mⁿ 通りから「すべて z」の 1 通りを除いたもの。 -/
theorem card_exists_ne_add_one {m : ℕ} (z : Fin m) (n : ℕ) :
    #{ω : Fin n → Fin m | ∃ i, ω i ≠ z} + 1 = m ^ n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin m)))
    fun ω ↦ ∃ i, ω i ≠ z
  have h₁ : ({ω | ¬∃ i, ω i ≠ z} : Finset (Fin n → Fin m)) = {fun _ ↦ z} := by
    ext ω
    simp [funext_iff]
  rwa [h₁, card_singleton, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h

/-- 合計が d で割り切れる結果を，z 以外が 1 回でも出るものと，すべて z のもの（合計は
n × (z で出る整数)）に分けて数える。 -/
theorem card_dvd_eq {m : ℕ} (z : Fin m) (n d : ℕ) :
    #{ω : Fin n → Fin m | d ∣ M ω} =
      #{ω : Fin n → Fin m | (∃ i, ω i ≠ z) ∧ d ∣ M ω} + if d ∣ n * num z then 1 else 0 := by
  rw [← card_filter_add_card_filter_not (s := ({ω | d ∣ M ω} : Finset (Fin n → Fin m)))
    fun ω ↦ ∃ i, ω i ≠ z, filter_filter, filter_filter]
  congr 1
  · exact congrArg card (filter_congr fun ω _ ↦ and_comm)
  · have h : ∀ ω : Fin n → Fin m, (d ∣ M ω ∧ ¬∃ i, ω i ≠ z) ↔
        d ∣ n * num z ∧ ω = fun _ ↦ z := fun ω ↦ by
      have hω : (¬∃ i, ω i ≠ z) ↔ ω = fun _ ↦ z := by simp [funext_iff]
      rw [hω]
      refine and_congr_left ?_
      rintro rfl
      simp [M]
    simp only [h]
    split_ifs with hd
    · refine card_eq_one.2 ⟨fun _ ↦ z, ?_⟩
      ext ω
      simp [hd]
    · simp [hd]

/-- (2) 別解（均等に出る部分で条件づけ）：1，2 が 1 回でも出れば合計が偶数になる確率は 1/2，
すべて 3（確率 1/3ⁿ）なら合計 3n の偶奇は n の偶奇なので，確率は
(1/2)(1 - 1/3ⁿ) + (n が偶数なら 1/3ⁿ) = (1/2){1 + (-1/3)ⁿ}。 -/
theorem part2 (n : ℕ) (_hn : 0 < n) :
    prob 3 n (fun ω ↦ 2 ∣ M ω) = 1 / 2 * (1 + (-1 / 3) ^ n) := by
  -- 1，2 の偶奇は均等
  have hu : ∀ c, 2 * #{x : Fin 3 | x ≠ 2 ∧ 2 ∣ c + num x} = #{x : Fin 3 | x ≠ 2} := fun c ↦ by
    have h : ∀ x : Fin 3, 2 ∣ c + num x ↔ 2 ∣ c % 2 + num x := fun x ↦ by
      simp only [Nat.dvd_iff_mod_eq_zero]; omega
    simp only [h]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
      simp only [hc, Nat.dvd_iff_mod_eq_zero] <;> decide
  have h₁ := card_dvd_of_uniform 2 hu n
  have h₂ := card_exists_ne_add_one (2 : Fin 3) n
  have h₁' : (2 : ℚ) * #{ω : Fin n → Fin 3 | (∃ i, ω i ≠ 2) ∧ 2 ∣ M ω} + 1 = 3 ^ n := by
    exact_mod_cast h₁ ▸ h₂
  have h₃ : 2 ∣ n * num (2 : Fin 3) ↔ Even n := by
    rw [even_iff_two_dvd, show num (2 : Fin 3) = 3 from rfl]
    omega
  rw [prob, card_dvd_eq 2, div_pow, div_eq_iff (by positivity)]
  push_cast
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ (by positivity), one_mul, ← h₁']
  simp only [h₃]
  split_ifs with hn
  · rw [hn.neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.1 hn).neg_one_pow]
    ring

/-- (4) 別解（均等に出る部分で条件づけ）：1 から 2025 までが 1 回でも出れば合計が 3 で割り切れる
確率は 1/3，すべて 2026（確率 1/2026ⁿ）なら合計 2026n を 3 で割った余りは n と同じく 1 で
割り切れないので，確率は (1/3)(1 - 1/2026ⁿ)。 -/
theorem part4 (n : ℕ) (_hn : 0 < n) (hn3 : n % 3 = 1) :
    prob 2026 n (fun ω ↦ 3 ∣ M ω) = 1 / 3 * (1 - 1 / 2026 ^ n) := by
  -- 1 から 2025 までを 3 で割った余りは均等（675 個ずつ）
  have hz : num (Fin.last 2025) = 2026 := rfl
  have hu : ∀ c, 3 * #{x : Fin 2026 | x ≠ Fin.last 2025 ∧ 3 ∣ c + num x} =
      #{x : Fin 2026 | x ≠ Fin.last 2025} := fun c ↦ by
    have h : #{x : Fin 2026 | 3 ∣ c + num x} = _ :=
      (congrArg card (filter_congr fun x _ ↦ Nat.dvd_iff_mod_eq_zero)).trans
        (card_mod_three c (j := 0) (by norm_num))
    have h' : ({x | x ≠ Fin.last 2025 ∧ 3 ∣ c + num x} : Finset (Fin 2026)) =
        ({x | 3 ∣ c + num x} : Finset (Fin 2026)).erase (Fin.last 2025) := by
      ext x
      simp
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, h',
      card_erase_eq_ite, h]
    simp only [mem_filter, mem_univ, true_and, hz]
    split_ifs <;> omega
  have h₁ := card_dvd_of_uniform (Fin.last 2025) hu n
  have h₂ := card_exists_ne_add_one (Fin.last 2025) n
  have h₁' : (3 : ℚ) * #{ω : Fin n → Fin 2026 | (∃ i, ω i ≠ Fin.last 2025) ∧ 3 ∣ M ω} + 1 =
      2026 ^ n := by
    exact_mod_cast h₁ ▸ h₂
  have h₃ : ¬3 ∣ n * num (Fin.last 2025) := by
    rw [hz]
    omega
  rw [prob, card_dvd_eq (Fin.last 2025), ite_eq_right_iff.2 fun h ↦ absurd h h₃, add_zero,
    div_eq_iff (by positivity)]
  simp only [Nat.cast_ofNat]
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ (by positivity), one_mul, ← h₁']
  ring

end Alt.Conditioning

end NyushiMath.YNU.Y2026.LateHumanities.Problem03
