module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第5問 [I]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem05I/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05I

/-- 1, 2, …, m をそれぞれその個数ずつ（k を k 個ずつ），小さいものから順に並べた有限列。 -/
def block (m : ℕ) : List ℕ := (List.range' 1 m).flatMap fun k ↦ List.replicate k k

/-- a の条件：正の整数 k を k 個ずつ，小さいものから順に並べた数列で，a_n がその第 n 項
（n ≥ 1）である。どの m についても，a_1, a_2, … は 1, 2, …, m を k 個ずつ並べた列で始まる。 -/
def IsSeq (a : ℕ → ℕ) : Prop := ∀ m i (h : i < (block m).length), a (i + 1) = (block m)[i]

/-- 1, 2, …, m をそれぞれその個数ずつ並べた部分の長さ（の2倍）は m(m + 1)。 -/
theorem two_mul_length (m : ℕ) : 2 * (block m).length = m * (m + 1) := by
  unfold block
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, List.flatMap_append, List.length_append, mul_add, ih]
    simp
    ring

/-- 1, 2, …, M をそれぞれその個数ずつ並べた部分で，第 i + 1 項は
j(j + 1)/2 < i + 1 ≤ (j + 1)(j + 2)/2 のとき（j + 1 ≤ M）j + 1。 -/
theorem getD_flatMap_replicate {M j i : ℕ} (hj : j + 1 ≤ M) (h₁ : j * (j + 1) < 2 * (i + 1))
    (h₂ : 2 * (i + 1) ≤ (j + 1) * (j + 2)) :
    (block M).getD i 0 = j + 1 := by
  unfold block
  induction M with
  | zero => omega
  | succ M ih =>
    have hlen := two_mul_length M
    unfold block at hlen
    rw [List.range'_concat, List.flatMap_append]
    rcases Nat.lt_or_ge (j + 1) (M + 1) with h | h
    · have hjM : (j + 1) * (j + 2) ≤ M * (M + 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [List.getD_append _ _ _ _ (by omega), ih (by omega)]
    · have hjM : j = M := by omega
      subst hjM
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have : (j + 1) * (j + 2) = j * (j + 1) + 2 * (j + 1) := by ring
      rw [List.getD_replicate]
      · omega
      · omega

/-- m ≤ m' なら，1, …, m を並べた列は 1, …, m' を並べた列の先頭部分。 -/
theorem block_prefix {m m' : ℕ} (h : m ≤ m') : block m <+: block m' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [block, block, ← List.range'_append, List.flatMap_append]
  exact List.prefix_append _ _

/-- 1, …, i + 1 を並べた列は i + 1 項以上ある。 -/
theorem lt_length_block (i : ℕ) : i < (block (i + 1)).length := by
  have := two_mul_length (i + 1)
  nlinarith

/-- 条件を満たす数列は存在する：第 n 項として，1, 2, …, n を k 個ずつ並べた列（n 項以上ある）の
第 n 項をとればよい。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  refine ⟨fun n ↦ (block n).getD (n - 1) 0, fun m i h ↦ ?_⟩
  simp only [Nat.add_sub_cancel, List.getD_eq_getElem _ _ (lt_length_block i)]
  rcases le_total m (i + 1) with hm | hm
  · exact ((block_prefix hm).getElem h).symm
  · exact (block_prefix hm).getElem (lt_length_block i)

/-- k(k + 1)/2 < n ≤ (k + 1)(k + 2)/2 のとき a_n = k + 1（第 n 項は k + 1 の並ぶ部分にある）。 -/
theorem a_eq {a : ℕ → ℕ} (ha : IsSeq a) {n k : ℕ} (h₁ : k * (k + 1) < 2 * n)
    (h₂ : 2 * n ≤ (k + 1) * (k + 2)) : a n = k + 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h₁
    · omega⟩
  have hlen := two_mul_length (k + 1)
  have hi : i < (block (k + 1)).length := by nlinarith
  rw [ha (k + 1) i hi, ← List.getD_eq_getElem _ 0 hi]
  exact getD_flatMap_replicate le_rfl (by omega) (by omega)

/-- (1) a_2026 = 64。 -/
theorem part1 (a : ℕ → ℕ) (ha : IsSeq a) : a 2026 = 64 :=
  a_eq ha (k := 63) (by norm_num) (by norm_num)

/-- n ≥ 1 のとき，k(k + 1)/2 < n ≤ (k + 1)(k + 2)/2 となる k がある。 -/
theorem exists_block {n : ℕ} (hn : 1 ≤ n) :
    ∃ k, k * (k + 1) < 2 * n ∧ 2 * n ≤ (k + 1) * (k + 2) := by
  have hP : ∃ m, 2 * n ≤ (m + 1) * (m + 2) := ⟨n, by nlinarith⟩
  classical
  refine ⟨Nat.find hP, ?_, Nat.find_spec hP⟩
  rcases h : Nat.find hP with _ | j
  · omega
  · have := Nat.find_min hP (show j < Nat.find hP by omega)
    push Not at this
    simpa [add_mul, mul_add, mul_comm, add_comm, add_left_comm, add_assoc] using this

/-- k(k + 1) < 2n ≤ (k + 1)(k + 2) のとき [√(2n) + 1/2] = k + 1。 -/
theorem floor_sqrt_add_half {n k : ℕ} (h₁ : k * (k + 1) < 2 * n)
    (h₂ : 2 * n ≤ (k + 1) * (k + 2)) : ⌊√(2 * (n : ℝ)) + 1 / 2⌋ = (k + 1 : ℤ) := by
  have h₁' : (k : ℝ) * (k + 1) + 1 ≤ 2 * n := by exact_mod_cast h₁
  have h₂' : 2 * (n : ℝ) ≤ (k + 1) * (k + 2) := by exact_mod_cast h₂
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · have : (k : ℝ) + 1 / 2 ≤ √(2 * n) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · have : √(2 * (n : ℝ)) < k + 3 / 2 := (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
    linarith

/-- (2) の対象：どのような n に対しても a_n = [√(2n) + p] が成り立つ。 -/
def Holds (a : ℕ → ℕ) (p : ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = ⌊√(2 * n) + p⌋

/-- 条件が成り立てば p ≤ 1/2（n = (m + 1)(m + 2)/2 で [√(2n) + p] = m + 1 から）。 -/
theorem le_half_of_holds {a : ℕ → ℕ} (ha : IsSeq a) {p : ℝ} (h : Holds a p) : p ≤ 1 / 2 := by
  by_contra hp
  push Not at hp
  obtain ⟨m, hm⟩ := exists_nat_gt (p ^ 2 / (2 * p - 1))
  rw [div_lt_iff₀ (by linarith)] at hm
  obtain ⟨n, hn⟩ := Nat.even_mul_succ_self (m + 1)
  have h2n : 2 * n = (m + 1) * (m + 2) := by rw [← two_mul] at hn; rw [← hn]
  have hval := h n (by nlinarith)
  rw [a_eq ha (k := m) (by nlinarith) h2n.le] at hval
  have hlt := (Int.floor_eq_iff.mp hval.symm).2
  push_cast at hlt
  have hs : √(2 * (n : ℝ)) ^ 2 = (m + 1) * (m + 2) := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast h2n
  have hs0 := Real.sqrt_nonneg (2 * (n : ℝ))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_self_lt_mul_self hs0 (show √(2 * (n : ℝ)) < m + 2 - p by linarith)]

/-- 条件が成り立てば 1/2 ≤ p（n = m(m + 1)/2 + 1 で [√(2n) + p] = m + 1 から）。 -/
theorem half_le_of_holds {a : ℕ → ℕ} (ha : IsSeq a) {p : ℝ} (h : Holds a p) : 1 / 2 ≤ p := by
  by_contra hp
  push Not at hp
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (1 - 2 * p))
  rw [div_lt_iff₀ (by linarith)] at hm
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self m
  have h2n : 2 * (r + 1) = m * (m + 1) + 2 := by omega
  have hval := h (r + 1) (by omega)
  rw [a_eq ha (k := m) (by omega) (by nlinarith)] at hval
  have hle := (Int.floor_eq_iff.mp hval.symm).1
  push_cast at hle
  have hs : √(2 * ((r + 1 : ℕ) : ℝ)) ^ 2 = m * (m + 1) + 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast h2n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at hs
  nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ m + 1 - p)
    (show (m : ℝ) + 1 - p ≤ √(2 * ((r : ℝ) + 1)) by linarith), sq_nonneg p]

/-- (2) どのような n に対しても a_n = [√(2n) + p] が成り立つ実数 p は 1/2。 -/
theorem part2 (a : ℕ → ℕ) (ha : IsSeq a) (p : ℝ) : Holds a p ↔ p = 1 / 2 := by
  constructor
  · intro h
    exact le_antisymm (le_half_of_holds ha h) (half_le_of_holds ha h)
  · rintro rfl n hn
    obtain ⟨k, h₁, h₂⟩ := exists_block hn
    rw [a_eq ha h₁ h₂, floor_sqrt_add_half h₁ h₂]
    push_cast
    ring

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05I
