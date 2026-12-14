module

public import Mathlib

/-!
# 京都大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem03

/-- N は 0 以上の整数 m と 0 以上の整数 k を用いて N = 3m + pk と表すことができる。 -/
def Representable (p N : ℕ) : Prop := ∃ m k : ℕ, N = 3 * m + p * k

/-- p は 3 より大きい素数なので，p ≡ 1 または p ≡ 2 (mod 3)。 -/
theorem mod_three_of_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 3 = 1 ∨ p % 3 = 2 := by
  have h : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega

/-- (1) p が 3 より大きい素数のとき，2p 以上の整数 N は N = 3m + pk（m, k は 0 以上の整数）と
表すことができる。 -/
theorem part1 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (N : ℕ) (hN : 2 * p ≤ N) :
    Representable p N := by
  -- p は 3 の倍数でないので，N, N - p, N - 2p のいずれかが 3 の倍数
  have hp3 := mod_three_of_prime hp h3
  rcases (by omega : N % 3 = 0 ∨ (N - p) % 3 = 0 ∨ (N - 2 * p) % 3 = 0) with h | h | h
  · exact ⟨N / 3, 0, by omega⟩
  · exact ⟨(N - p) / 3, 1, by omega⟩
  · exact ⟨(N - 2 * p) / 3, 2, by omega⟩

/-- (1) より，表すことができない N は 2p - 1 以下。 -/
theorem lt_of_not_representable {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {N : ℕ}
    (h : ¬ Representable p N) : N < 2 * p := by
  by_contra hN
  exact h (part1 p hp h3 N (by omega))

/-- N ≤ 2p - 1 のとき，k = 0, 1 だけを考えればよく，N が表せないのは N と N - p
（N ≥ p のとき）がいずれも 3 の倍数でないとき。 -/
theorem not_representable_iff_of_lt {p N : ℕ} (hN : N < 2 * p) :
    ¬ Representable p N ↔ N % 3 ≠ 0 ∧ (p ≤ N → (N - p) % 3 ≠ 0) := by
  constructor
  · intro h
    refine ⟨fun h0 ↦ h ⟨N / 3, 0, by omega⟩, fun hpN h1 ↦ h ⟨(N - p) / 3, 1, by omega⟩⟩
  · rintro ⟨h0, h1⟩ ⟨m, k, rfl⟩
    have hk : k < 2 := by
      by_contra hk
      have : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    interval_cases k
    · omega
    · exact h1 (by omega) (by omega)

/-- 0 ≤ i < n で i ≡ r (mod 3) となる i の個数は ⌊(n + 2 - r)/3⌋。 -/
theorem card_filter_mod_three (n r : ℕ) (hr : r < 3) :
    ((Finset.range n).filter (fun i ↦ i % 3 = r)).card = (n + 2 - r) / 3 := by
  have h := Nat.count_modEq_card n (r := 3) (by norm_num) r
  rw [Nat.count_eq_card_filter_range] at h
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hr] at h
  rw [h]
  split_ifs <;> omega

/-- 表すことができない N の集合は，0 ≤ N ≤ 2p - 1 のうち (2) の条件をみたすもの。 -/
theorem not_representable_eq {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    {N : ℕ | ¬ Representable p N} =
      ↑((Finset.range (2 * p)).filter (fun N ↦ N % 3 ≠ 0 ∧ (p ≤ N → (N - p) % 3 ≠ 0))) := by
  ext N
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
  constructor
  · intro h
    have hN := lt_of_not_representable hp h3 h
    exact ⟨hN, (not_representable_iff_of_lt hN).1 h⟩
  · rintro ⟨hN, h⟩
    exact (not_representable_iff_of_lt hN).2 h

/-- 個数は，N ≤ p - 1 で 3 の倍数でないもの（N ≡ 1, 2）と，p ≤ N ≤ 2p - 1 で N, N - p が
いずれも 3 の倍数でないもの（N - p ≡ p）の和。 -/
theorem card_not_representable {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    ((Finset.range (2 * p)).filter (fun N ↦ N % 3 ≠ 0 ∧ (p ≤ N → (N - p) % 3 ≠ 0))).card =
      ((Finset.range p).filter (fun i ↦ i % 3 = 1)).card +
        ((Finset.range p).filter (fun i ↦ i % 3 = 2)).card +
        ((Finset.range p).filter (fun i ↦ i % 3 = p % 3)).card := by
  have hp3 := mod_three_of_prime hp h3
  simp only [Finset.card_filter]
  rw [two_mul, Finset.sum_range_add]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    split_ifs <;> omega
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega

/-- (2) N = 3m + pk（m, k は 0 以上の整数）と表すことができない 0 以上の整数 N の個数は p - 1。 -/
theorem part2 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    {N : ℕ | ¬ Representable p N}.ncard = p - 1 := by
  rw [not_representable_eq hp h3, Set.ncard_coe_finset, card_not_representable hp h3,
    card_filter_mod_three p 1 (by omega), card_filter_mod_three p 2 (by omega),
    card_filter_mod_three p (p % 3) (Nat.mod_lt _ (by omega))]
  rcases mod_three_of_prime hp h3 with h | h <;> omega

namespace Alt.Frobenius

/-- N = 3m + pk と表せることは，N が 3 と p の生成する加法的部分モノイドに属することと同じ。 -/
theorem representable_iff_mem_closure (p N : ℕ) :
    Representable p N ↔ N ∈ AddSubmonoid.closure ({3, p} : Set ℕ) := by
  rw [AddSubmonoid.mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨m, k, rfl⟩
    exact ⟨m, k, by ring⟩
  · rintro ⟨m, k, rfl⟩
    exact ⟨m, k, by ring⟩

/-- p が 3 より大きい素数なら，3 と p は互いに素。 -/
theorem coprime_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : Nat.Coprime 3 p :=
  (Nat.coprime_primes Nat.prime_three hp).2 (by omega)

/-- Frobenius の硬貨問題（Chicken McNugget の定理）より，3 と p で表せない最大の数は
3p - 3 - p。 -/
theorem frobeniusNumber_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    FrobeniusNumber (3 * p - 3 - p) {3, p} :=
  frobeniusNumber_pair (coprime_three hp h3) (by norm_num) (by omega)

/-- (1) 別解（Frobenius の硬貨問題）：p が 3 より大きい素数のとき，2p 以上の整数 N は
N = 3m + pk（m, k は 0 以上の整数）と表すことができる。 -/
theorem part1 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (N : ℕ) (hN : 2 * p ≤ N) :
    Representable p N := by
  -- 表せない最大の数 3p - 3 - p = 2p - 3 より大きい N は表せる
  rw [representable_iff_mem_closure]
  exact (frobeniusNumber_iff.1 (frobeniusNumber_three hp h3)).2 N (by omega)

/-- 互いに素な a, b（1 < a, 1 < b）と F = ab - a - b について，0 ≤ N ≤ F のとき，
N と F - N のちょうど一方が a, b の 0 以上の整数係数の1次結合で表せる（Sylvester の対称性）。 -/
theorem mem_closure_iff_sub_notMem {a b : ℕ} (cop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b)
    {N : ℕ} (hN : N ≤ a * b - a - b) :
    N ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
      a * b - a - b - N ∉ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  have hab : a + b ≤ a * b := Nat.add_le_mul ha hb
  constructor
  · -- 両方表せると，和の F も表せて，F が表せないことに反する
    intro hN' hF'
    have hF := (frobeniusNumber_iff.1 (frobeniusNumber_pair cop ha hb)).1
    apply hF
    have := add_mem hN' hF'
    rwa [Nat.add_sub_cancel' hN] at this
  · -- a x ≡ N (mod b) となる 0 ≤ x < b をとる
    intro hF'
    obtain ⟨x, hxb, hx⟩ := Nat.exists_mul_mod_eq_of_coprime N cop (by omega)
    rw [AddSubmonoid.mem_closure_pair]
    simp only [smul_eq_mul]
    by_cases hxN : a * x ≤ N
    · -- a x ≤ N なら N = a x + b y（y ≥ 0）
      have hdvd : b ∣ N - a * x := (Nat.modEq_iff_dvd' hxN).1 hx
      obtain ⟨y, hy⟩ := hdvd
      exact ⟨x, y, by rw [mul_comm x a, mul_comm y b, ← hy]; omega⟩
    · -- a x > N なら a x - N = by（y ≥ 1）で，F - N = a(b - 1 - x) + b(y - 1) と表せる
      exfalso
      apply hF'
      have hdvd : b ∣ a * x - N := (Nat.modEq_iff_dvd' (by omega)).1 hx.symm
      obtain ⟨y, hy⟩ := hdvd
      have hy1 : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with h | h
        · rw [h, mul_zero] at hy
          omega
        · exact h
      have hy' : (a : ℤ) * x - N = b * y := by
        have h := congrArg (Nat.cast (R := ℤ)) hy
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul] at h
      rw [AddSubmonoid.mem_closure_pair]
      refine ⟨b - 1 - x, y - 1, ?_⟩
      simp only [smul_eq_mul]
      rw [← Nat.cast_inj (R := ℤ), Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hy1,
        Nat.cast_sub hN, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
      push_cast
      linear_combination (-1 : ℤ) * hy'

/-- 0 ≤ N ≤ F（F = 2p - 3）で表せる数と表せない数は，N ↦ F - N で1対1に対応する。
よって両者の個数は等しい。 -/
theorem ncard_representable_eq {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    {N : ℕ | N ≤ 3 * p - 3 - p ∧ Representable p N}.ncard =
      {N : ℕ | N ≤ 3 * p - 3 - p ∧ ¬ Representable p N}.ncard := by
  have cop := coprime_three hp h3
  refine Set.ncard_congr (fun N _ ↦ 3 * p - 3 - p - N) ?_ ?_ ?_
  · rintro N ⟨hN, hrep⟩
    refine ⟨Nat.sub_le _ _, ?_⟩
    rw [representable_iff_mem_closure] at hrep ⊢
    exact (mem_closure_iff_sub_notMem cop (by norm_num) (by omega) hN).1 hrep
  · rintro N N' ⟨hN, -⟩ ⟨hN', -⟩ h
    omega
  · rintro M ⟨hM, hrep⟩
    refine ⟨3 * p - 3 - p - M, ⟨Nat.sub_le _ _, ?_⟩, by omega⟩
    rw [representable_iff_mem_closure] at hrep ⊢
    rw [mem_closure_iff_sub_notMem cop (by norm_num) (by omega) (Nat.sub_le _ _),
      Nat.sub_sub_self hM]
    exact hrep

/-- (2) 別解（Frobenius の硬貨問題）：N = 3m + pk（m, k は 0 以上の整数）と表すことが
できない 0 以上の整数 N の個数は p - 1。 -/
theorem part2 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    {N : ℕ | ¬ Representable p N}.ncard = p - 1 := by
  -- F = 3p - 3 - p（= 2p - 3）とおく。表せない数は F 以下
  have hle :
      {N : ℕ | ¬ Representable p N} = {N : ℕ | N ≤ 3 * p - 3 - p ∧ ¬ Representable p N} := by
    ext N
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    by_contra hN
    rw [representable_iff_mem_closure] at h
    exact h ((frobeniusNumber_iff.1 (frobeniusNumber_three hp h3)).2 N (by omega))
  -- 0 ≤ N ≤ F の F + 1 個は，表せる数と表せない数に分かれる
  have hunion : {N : ℕ | N ≤ 3 * p - 3 - p ∧ Representable p N} ∪
      {N : ℕ | N ≤ 3 * p - 3 - p ∧ ¬ Representable p N} = Set.Iic (3 * p - 3 - p) := by
    ext N
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic]
    tauto
  have hdisj : Disjoint {N : ℕ | N ≤ 3 * p - 3 - p ∧ Representable p N}
      {N : ℕ | N ≤ 3 * p - 3 - p ∧ ¬ Representable p N} :=
    Set.disjoint_left.2 fun N h1 h2 ↦ h2.2 h1.2
  have hfin := Set.finite_Iic (3 * p - 3 - p)
  have hcard := Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1)
  rw [hunion, Set.ncard_Iic_nat, ncard_representable_eq hp h3] at hcard
  rw [hle]
  omega

end Alt.Frobenius

end NyushiMath.Kyoto.Y2026.Humanities.Problem03
