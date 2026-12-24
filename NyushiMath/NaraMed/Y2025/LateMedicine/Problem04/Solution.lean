module

public import Mathlib

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem04/README.md)

有理数の有理数乗 aᵇ は，`ℝ` での累乗 `(a : ℝ) ^ (b : ℝ)` で表す。
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem04

/-- a，b の条件：a，b は正の有理数で，a < b かつ aᵇ = bᵃ。 -/
def Admissible (a b : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ a < b ∧ (a : ℝ) ^ (b : ℝ) = (b : ℝ) ^ (a : ℝ)

/-- θ の定め方：θ は正の有理数で，b = a(1 + θ)。 -/
def IsTheta (a b θ : ℚ) : Prop := 0 < θ ∧ b = a * (1 + θ)

/-- 正の有理数 x の既約分数表示：x = m/n（m，n は互いに素な正整数）。 -/
def IsReduced (x : ℚ) (m n : ℕ) : Prop := 0 < m ∧ 0 < n ∧ m.Coprime n ∧ x = m / n

/-- 条件を満たす a，b は存在する（a = 2，b = 4）。 -/
theorem admissible_two_four : Admissible 2 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h₁ : ((2 : ℚ) : ℝ) ^ ((4 : ℚ) : ℝ) = 2 ^ 4 := by
    rw [← Real.rpow_natCast]; norm_num
  have h₂ : ((4 : ℚ) : ℝ) ^ ((2 : ℚ) : ℝ) = 4 ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  rw [h₁, h₂]
  norm_num

/-- 条件を満たす a，b に対し，b = a(1 + θ) となる正の有理数 θ が存在する。 -/
theorem exists_isTheta {a b : ℚ} (h : Admissible a b) : ∃ θ, IsTheta a b θ := by
  obtain ⟨ha, _, hab, _⟩ := h
  refine ⟨(b - a) / a, div_pos (sub_pos.2 hab) ha, ?_⟩
  field_simp
  ring

/-- 正の有理数は既約分数で表せる。 -/
theorem exists_isReduced {x : ℚ} (hx : 0 < x) : ∃ m n, IsReduced x m n := by
  have hnum : 0 < x.num := Rat.num_pos.2 hx
  refine ⟨x.num.natAbs, x.den, Int.natAbs_pos.2 hnum.ne', x.den_pos, x.reduced, ?_⟩
  have h : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  rw [h, Rat.num_div_den]

/-- aᵇ = bᵃ に b = a(1 + θ) を代入して両辺を 1/a 乗すると，a^(1 + θ) = a(1 + θ)。 -/
theorem rpow_one_add {a b θ : ℚ} (h : Admissible a b) (hθ : IsTheta a b θ) :
    (a : ℝ) ^ (1 + θ : ℝ) = a * (1 + θ) := by
  obtain ⟨ha, hb, _, hab⟩ := h
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbθ : (b : ℝ) = a * (1 + θ) := by exact_mod_cast hθ.2
  have h₁ : ((a : ℝ) ^ (1 + θ : ℝ)) ^ (a : ℝ) = (b : ℝ) ^ (a : ℝ) := by
    rw [← Real.rpow_mul ha'.le, mul_comm, ← hbθ, hab]
  rw [← hbθ]
  exact (Real.rpow_left_inj (Real.rpow_nonneg ha'.le _) hb'.le ha'.ne').1 h₁

/-- (1) b = a(1 + θ) のとき，a^θ = 1 + θ。 -/
theorem part1 {a b θ : ℚ} (h : Admissible a b) (hθ : IsTheta a b θ) :
    (a : ℝ) ^ (θ : ℝ) = 1 + θ := by
  have ha : (0 : ℝ) < a := by exact_mod_cast h.1
  have h₁ := rpow_one_add h hθ
  rw [Real.rpow_add ha, Real.rpow_one] at h₁
  exact mul_left_cancel₀ ha.ne' h₁

/-- a = p/q，θ = r/s を a^θ = 1 + θ に代入して両辺を s 乗すると，(p/q)ʳ = ((r + s)/s)ˢ。 -/
theorem div_pow_eq_div_pow {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    (p / q : ℚ) ^ r = ((r + s) / s) ^ s := by
  have ha : (0 : ℝ) < a := by exact_mod_cast h.1
  have hs : (s : ℚ) ≠ 0 := by exact_mod_cast hrs.2.1.ne'
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hθs : (θ : ℝ) * s = r := by
    rw [hrs.2.2.2]
    push_cast
    exact div_mul_cancel₀ _ hs'
  have h₁ : (a : ℝ) ^ r = (1 + θ) ^ s := by
    rw [← part1 h hθ, ← Real.rpow_natCast (_ ^ (θ : ℝ)), ← Real.rpow_mul ha.le, hθs,
      Real.rpow_natCast]
  have h₂ : a ^ r = (1 + θ) ^ s := by exact_mod_cast h₁
  rw [← hpq.2.2.2, h₂, hrs.2.2.2, add_div, div_self hs, add_comm]

/-- (2) a = p/q，θ = r/s（既約分数）のとき，pʳ = (r + s)ˢ，qʳ = sˢ。 -/
theorem part2 {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    p ^ r = (r + s) ^ s ∧ q ^ r = s ^ s := by
  have h₁ := div_pow_eq_div_pow h hθ hpq hrs
  obtain ⟨_, hq, hpq, _⟩ := hpq
  obtain ⟨_, hs, hrs, _⟩ := hrs
  -- 両辺とも既約分数だから，分子どうし・分母どうしが等しい
  have hcop : (r + s).Coprime s := Nat.coprime_add_self_left.2 hrs
  rw [div_pow, div_pow] at h₁
  have h₂ := Rat.div_int_inj (a := ((p ^ r : ℕ) : ℤ)) (b := ((q ^ r : ℕ) : ℤ))
    (c := (((r + s) ^ s : ℕ) : ℤ)) (d := ((s ^ s : ℕ) : ℤ))
    (by exact_mod_cast pow_pos hq r) (by exact_mod_cast pow_pos hs s)
    (hpq.pow r r) (hcop.pow s s) (by push_cast; exact h₁)
  exact_mod_cast h₂

/-- 正整数 x，n について，x の素因数分解に現れる指数がすべて n の倍数ならば，x は正整数の n 乗。 -/
theorem exists_eq_pow_of_dvd_factorization {x n : ℕ} (hx : 0 < x)
    (h : ∀ l, n ∣ x.factorization l) : ∃ c, 0 < c ∧ x = c ^ n := by
  refine ⟨x.factorization.prod fun l e ↦ l ^ (e / n), ?_, ?_⟩
  · exact Finset.prod_pos fun l hl ↦ pow_pos (Nat.prime_of_mem_primeFactors hl).pos _
  · conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx.ne']
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ ↦ by rw [← pow_mul, Nat.div_mul_cancel (h l)]

/-- 正整数 x，y と互いに素な正整数 m，n について，xᵐ = yⁿ ならば，正整数 c を用いて x = cⁿ，y = cᵐ
と表せる。各素数の指数を比べると，x の指数はすべて n の倍数になる。 -/
theorem exists_eq_pow_of_pow_eq_pow {x y m n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hmn : m.Coprime n) (h : x ^ m = y ^ n) : ∃ c, 0 < c ∧ x = c ^ n ∧ y = c ^ m := by
  have hdvd (l : ℕ) : n ∣ x.factorization l := by
    have hl : m * x.factorization l = n * y.factorization l := by
      simpa [Nat.factorization_pow] using congrArg (fun z ↦ z.factorization l) h
    exact hmn.symm.dvd_of_dvd_mul_left ⟨_, hl⟩
  obtain ⟨c, hc, rfl⟩ := exists_eq_pow_of_dvd_factorization hx hdvd
  refine ⟨c, hc, rfl, Nat.pow_left_injective hn.ne' ?_⟩
  change y ^ n = (c ^ m) ^ n
  rw [← h, ← pow_mul, ← pow_mul, mul_comm]

/-- (3) 正整数 u，v を用いて p = uˢ，r + s = uʳ，かつ q = vˢ，s = vʳ と表せる。 -/
theorem part3 {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (p = u ^ s ∧ r + s = u ^ r) ∧ q = v ^ s ∧ s = v ^ r := by
  obtain ⟨h₁, h₂⟩ := part2 h hθ hpq hrs
  obtain ⟨hp, hq, _, _⟩ := hpq
  obtain ⟨_, hs, hcop, _⟩ := hrs
  obtain ⟨u, hu, hpu, hru⟩ := exists_eq_pow_of_pow_eq_pow hp hs hcop h₁
  obtain ⟨v, hv, hqv, hsv⟩ := exists_eq_pow_of_pow_eq_pow hq hs hcop h₂
  exact ⟨u, v, hu, hv, ⟨hpu, hru⟩, hqv, hsv⟩

/-- r ≧ 2，v ≧ 1 のとき，二項展開から (v + 1)ʳ ≧ vʳ + rv + 1 > vʳ + r。 -/
theorem pow_add_lt_add_one_pow {v r : ℕ} (hv : 0 < v) (hr : 2 ≤ r) :
    v ^ r + r < (v + 1) ^ r := by
  have hsub : ({0, 1, r} : Finset ℕ) ⊆ Finset.range (r + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]
    omega
  have h₁ : 1 + (v * r + v ^ r) ≤ (v + 1) ^ r := by
    rw [add_pow]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    simp
  have h₂ : r ≤ v * r := Nat.le_mul_of_pos_left r hv
  omega

/-- uʳ = r + vʳ（u，v，r は正整数）ならば r = 1。r ≧ 2 とすると，u ≧ v + 1 から uʳ > vʳ + r となって
矛盾する。 -/
theorem eq_one_of_pow_eq_add_pow {u v r : ℕ} (hv : 0 < v) (hr : 0 < r)
    (h : r + v ^ r = u ^ r) : r = 1 := by
  by_contra hr₁
  have huv : v < u := lt_of_pow_lt_pow_left₀ r (Nat.zero_le u) (by omega)
  have h₁ : (v + 1) ^ r ≤ u ^ r := Nat.pow_le_pow_left huv r
  have h₂ := pow_add_lt_add_one_pow hv (show 2 ≤ r by omega)
  omega

/-- (4) r = 1 であり，a = (1 + 1/s)ˢ，b = (1 + 1/s)ˢ⁺¹ と表せる。 -/
theorem part4 {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    r = 1 ∧ a = (1 + 1 / s) ^ s ∧ b = (1 + 1 / s) ^ (s + 1) := by
  obtain ⟨u, v, _, hv, ⟨_, hu⟩, _, hs⟩ := part3 h hθ hpq hrs
  have hr : r = 1 := eq_one_of_pow_eq_add_pow (u := u) hv hrs.1 (by rw [← hs, hu])
  obtain ⟨hp, hq⟩ := part2 h hθ hpq hrs
  subst hr
  have hs₀ : (s : ℚ) ≠ 0 := by exact_mod_cast hrs.2.1.ne'
  have hθs : 1 + θ = 1 + 1 / s := by rw [hrs.2.2.2, Nat.cast_one]
  have ha : a = (1 + 1 / s) ^ s := by
    rw [pow_one] at hp hq
    rw [hpq.2.2.2, hp, hq, one_add_div hs₀, div_pow, add_comm 1 s]
    push_cast
    rfl
  exact ⟨rfl, ha, by rw [hθ.2, hθs, ha, pow_succ]⟩

namespace Alt.Bezout

/-- 有理数 c の n 乗（n ≧ 1）が正整数 x で，c > 0 ならば，c は正整数。 -/
theorem exists_nat_eq_of_pow_eq {c : ℚ} {x n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (h : c ^ n = x) : ∃ k : ℕ, 0 < k ∧ c = k := by
  have hden : c.den = 1 := by
    have h₁ : c.den ^ n = 1 := by rw [← Rat.den_pow, h, Rat.den_natCast]
    exact (Nat.pow_eq_one.1 h₁).resolve_right hn.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hc).le
  have hck : c = k := by
    rw [← Rat.intCast_num_of_den_eq_one hden, hk, Int.cast_natCast]
  exact ⟨k, by rw [hck] at hc; exact_mod_cast hc, hck⟩

/-- 正整数 x，y と互いに素な正整数 m，n について xᵐ = yⁿ とする。mi + nj = 1 となる整数 i，j をとり
c = yⁱxʲ とおくと x = cⁿ，y = cᵐ で，c は n 乗が整数の正の有理数だから正整数。 -/
theorem exists_eq_pow_of_pow_eq_pow {x y m n : ℕ} (hx : 0 < x) (hy : 0 < y) (hn : 0 < n)
    (hmn : m.Coprime n) (h : x ^ m = y ^ n) : ∃ c, 0 < c ∧ x = c ^ n ∧ y = c ^ m := by
  have hx₀ : (0 : ℚ) < x := by exact_mod_cast hx
  have hy₀ : (0 : ℚ) < y := by exact_mod_cast hy
  have h₀ : (x : ℚ) ^ (m : ℤ) = (y : ℚ) ^ (n : ℤ) := by exact_mod_cast h
  obtain ⟨i, j, hij⟩ := Nat.isCoprime_iff_coprime.2 hmn
  have hxc : ((y : ℚ) ^ i * (x : ℚ) ^ j) ^ n = x := by
    calc ((y : ℚ) ^ i * (x : ℚ) ^ j) ^ n
        = ((y : ℚ) ^ (n : ℤ)) ^ i * (x : ℚ) ^ (j * n) := by
          rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
            mul_comm i]
      _ = (x : ℚ) ^ (i * m + j * n) := by
          rw [← h₀, ← zpow_mul, mul_comm (m : ℤ), ← zpow_add₀ hx₀.ne']
      _ = x := by rw [hij, zpow_one]
  have hyc : ((y : ℚ) ^ i * (x : ℚ) ^ j) ^ m = y := by
    calc ((y : ℚ) ^ i * (x : ℚ) ^ j) ^ m
        = (y : ℚ) ^ (i * m) * ((x : ℚ) ^ (m : ℤ)) ^ j := by
          rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
            mul_comm j]
      _ = (y : ℚ) ^ (i * m + j * n) := by
          rw [h₀, ← zpow_mul, mul_comm (n : ℤ), ← zpow_add₀ hy₀.ne']
      _ = y := by rw [hij, zpow_one]
  obtain ⟨c, hc, hcq⟩ := exists_nat_eq_of_pow_eq (by positivity) hn hxc
  rw [hcq] at hxc hyc
  exact ⟨c, hc, by exact_mod_cast hxc.symm, by exact_mod_cast hyc.symm⟩

/-- (3) 別解（ベズーの等式）：正整数 u，v を用いて p = uˢ，r + s = uʳ，かつ q = vˢ，s = vʳ と
表せる。 -/
theorem part3 {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (p = u ^ s ∧ r + s = u ^ r) ∧ q = v ^ s ∧ s = v ^ r := by
  obtain ⟨h₁, h₂⟩ := part2 h hθ hpq hrs
  obtain ⟨hp, hq, _, _⟩ := hpq
  obtain ⟨_, hs, hcop, _⟩ := hrs
  obtain ⟨u, hu, hpu, hru⟩ := exists_eq_pow_of_pow_eq_pow hp (Nat.add_pos_right r hs) hs hcop h₁
  obtain ⟨v, hv, hqv, hsv⟩ := exists_eq_pow_of_pow_eq_pow hq hs hs hcop h₂
  exact ⟨u, v, hu, hv, ⟨hpu, hru⟩, hqv, hsv⟩

end Alt.Bezout

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem04
