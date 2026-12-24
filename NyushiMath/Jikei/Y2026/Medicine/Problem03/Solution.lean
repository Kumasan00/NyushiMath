module

public import Mathlib

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem03

open Real Set

/-- 数列 {a_n}（n = 1, 2, 3, …）の条件：a_1 = 1，a_{n+1} = a_n + gcd(p, a_n)。 -/
def Seq (p : ℕ) (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n ≥ 1, a (n + 1) = a n + Nat.gcd p (a n)

/-- 問いの対象：n = 1, 2, 3, … のうち，cos((a_{n+p}/a_n)π) を最大にする n 全体。 -/
def maximizers (p : ℕ) (a : ℕ → ℕ) : Set ℕ :=
  {n ∈ Ici 1 | IsMaxOn (fun n ↦ cos ((a (n + p) : ℝ) / a n * π)) (Ici 1) n}

/-- 1 ≦ n ≦ p - 1 のとき a_n = n（p は素数だから gcd(p, n) = 1）。 -/
theorem a_eq_self {p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : Seq p a) {n : ℕ} (hn : 1 ≤ n)
    (hnp : n < p) : a n = n := by
  induction n, hn using Nat.le_induction with
  | base => exact ha.1
  | succ k hk ih =>
    have hgcd : Nat.gcd p k = 1 := Nat.coprime_of_lt_prime (by lia) (by lia) hp
    rw [ha.2 k hk, ih (by lia), hgcd]

/-- a_p = p（a_{p-1} = p - 1 と gcd(p, p - 1) = 1 による）。 -/
theorem a_prime {p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : Seq p a) : a p = p := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.two_le; lia⟩
  have hk : 1 ≤ k := by have := hp.two_le; lia
  rw [ha.2 k hk, a_eq_self hp ha hk (by lia), Nat.gcd_comm,
    Nat.coprime_self_add_right.2 (Nat.coprime_one_right k)]

/-- n ≧ p のとき a_n = (n - p + 1)p（p から先は p の倍数で，公差 p で増える）。 -/
theorem a_eq_mul {p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : Seq p a) {n : ℕ} (hn : p ≤ n) :
    a n = (n - p + 1) * p := by
  induction n, hn using Nat.le_induction with
  | base => rw [a_prime hp ha, Nat.sub_self, zero_add, one_mul]
  | succ k hk ih =>
    rw [ha.2 k (hp.one_le.trans hk), ih, Nat.gcd_mul_left_right, Nat.sub_add_comm hk]
    ring

/-- 1 ≦ n ≦ p - 1 のとき a_{n+p}/a_n = p + p/n。 -/
theorem ratio_of_lt {p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : Seq p a) {n : ℕ} (hn : 1 ≤ n)
    (hnp : n < p) : (a (n + p) : ℝ) / a n = p + p / n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [a_eq_self hp ha hn hnp, a_eq_mul hp ha (Nat.le_add_left p n), Nat.add_sub_cancel]
  push_cast
  field_simp

/-- n ≧ p のとき a_{n+p}/a_n = 1 + p/(n - p + 1)。 -/
theorem ratio_of_le {p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : Seq p a) {n : ℕ} (hn : p ≤ n) :
    (a (n + p) : ℝ) / a n = 1 + p / (n - p + 1 : ℕ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hm0 : ((n - p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hnum : n + p - p + 1 = (n - p + 1) + p := by lia
  rw [a_eq_mul hp ha hn, a_eq_mul hp ha (Nat.le_add_left p n), hnum, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hp0, Nat.cast_add, add_div, div_self hm0]

/-- cos(xπ) = 1 となるのは x が偶数のとき。 -/
theorem cos_mul_pi_eq_one_iff (x : ℝ) : cos (x * π) = 1 ↔ ∃ k : ℤ, x = 2 * k := by
  rw [cos_eq_one_iff]
  refine exists_congr fun k ↦ ?_
  rw [← mul_assoc, mul_left_inj' pi_ne_zero, eq_comm, mul_comm (k : ℝ)]

/-- p は素数だから，自然数 m に対し p/m が整数になるのは m = 1，p のときだけ。 -/
theorem eq_one_or_eq_of_div_eq_int {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (h : (p : ℝ) / m = k) : m = 1 ∨ m = p := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hm0] at h
  have h' : (p : ℤ) = k * m := by exact_mod_cast h
  exact (Nat.dvd_prime hp).1 (Int.natCast_dvd_natCast.1 (Dvd.intro_left k h'.symm))

/-- 1 ≦ n ≦ p - 1 のとき，a_{n+p}/a_n が偶数になるのは n = 1 のときだけ（値は 2p）。 -/
theorem ratio_even_iff_of_lt {p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : Seq p a) {n : ℕ}
    (hn : 1 ≤ n) (hnp : n < p) : (∃ k : ℤ, (a (n + p) : ℝ) / a n = 2 * k) ↔ n = 1 := by
  rw [ratio_of_lt hp ha hn hnp]
  constructor
  · rintro ⟨k, hk⟩
    have h : (p : ℝ) / n = (2 * k - p : ℤ) := by push_cast; linarith
    exact (eq_one_or_eq_of_div_eq_int hp hn h).resolve_right hnp.ne
  · rintro rfl
    exact ⟨p, by push_cast; ring⟩

/-- n ≧ p のとき，a_{n+p}/a_n が偶数になるのは n - p + 1 = 1，p，すなわち n = p，2p - 1 のとき
だけ（値は p + 1，2。p は奇数だから p + 1 は偶数）。 -/
theorem ratio_even_iff_of_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {a : ℕ → ℕ} (ha : Seq p a)
    {n : ℕ} (hn : p ≤ n) :
    (∃ k : ℤ, (a (n + p) : ℝ) / a n = 2 * k) ↔ n = p ∨ n = 2 * p - 1 := by
  rw [ratio_of_le hp ha hn]
  constructor
  · rintro ⟨k, hk⟩
    have h : (p : ℝ) / (n - p + 1 : ℕ) = (2 * k - 1 : ℤ) := by push_cast at hk ⊢; linarith
    have := eq_one_or_eq_of_div_eq_int hp (Nat.le_add_left 1 (n - p)) h
    lia
  · rintro (h | h)
    · obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by lia)
      have hm : n - p + 1 = 1 := by lia
      refine ⟨j + 1, ?_⟩
      rw [hm, hj]
      push_cast
      ring
    · have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      have hm : n - p + 1 = p := by lia
      refine ⟨1, ?_⟩
      rw [hm, div_self hp0]
      norm_num

/-- n ≧ 1 のとき，cos((a_{n+p}/a_n)π) = 1 となるのは n = 1，p，2p - 1 のとき。 -/
theorem cos_eq_one_iff_mem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {a : ℕ → ℕ} (ha : Seq p a)
    {n : ℕ} (hn : 1 ≤ n) :
    cos ((a (n + p) : ℝ) / a n * π) = 1 ↔ n = 1 ∨ n = p ∨ n = 2 * p - 1 := by
  rw [cos_mul_pi_eq_one_iff]
  rcases lt_or_ge n p with hnp | hnp
  · rw [ratio_even_iff_of_lt hp ha hn hnp]
    lia
  · rw [ratio_even_iff_of_le hp hp3 ha hnp]
    lia

/-- cos((a_{n+p}/a_n)π) を最大にする n は n = 1，p，2p - 1。 -/
theorem main (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (a : ℕ → ℕ) (ha : Seq p a) :
    maximizers p a = {1, p, 2 * p - 1} := by
  ext n
  simp only [maximizers, mem_ofPred_eq, mem_Ici, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hn, hmax⟩
    -- n = 1 で値 1 をとるから，最大値は 1
    have h₁ := (cos_eq_one_iff_mem hp hp3 ha le_rfl).2 (Or.inl rfl)
    exact (cos_eq_one_iff_mem hp hp3 ha hn).1
      (le_antisymm (cos_le_one _) (h₁.symm.trans_le (hmax self_mem_Ici)))
  · intro h
    have hn : 1 ≤ n := by lia
    refine ⟨hn, fun m _ ↦ ?_⟩
    exact (cos_le_one _).trans_eq ((cos_eq_one_iff_mem hp hp3 ha hn).2 h).symm

end NyushiMath.Jikei.Y2026.Medicine.Problem03
