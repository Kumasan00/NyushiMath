module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第9問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem09/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem09

/-- 二項定理と，ₚCⱼ（1 ≤ j ≤ p - 1）が p の倍数であることから，
(x + y)ᵖ = xᵖ + pxyN + yᵖ となる整数 N がある。 -/
theorem add_pow_prime {p : ℕ} (hp : p.Prime) (x y : ℤ) :
    ∃ N : ℤ, (x + y) ^ p = x ^ p + p * x * y * N + y ^ p := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  -- 両端以外の項 ₚCⱼ xʲ yᵖ⁻ʲ（1 ≤ j ≤ p - 1）はどれも pxy の倍数
  have hdvd : (p : ℤ) * x * y ∣
      ∑ m ∈ Finset.range q, x ^ (m + 1) * y ^ (p - (m + 1)) * (p.choose (m + 1) : ℤ) := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hm := Finset.mem_range.1 hm
    have h₁ : x ∣ x ^ (m + 1) := dvd_pow_self x (by omega)
    have h₂ : y ∣ y ^ (p - (m + 1)) := dvd_pow_self y (by omega)
    have h₃ : (p : ℤ) ∣ (p.choose (m + 1) : ℤ) :=
      Int.natCast_dvd_natCast.2 (hp.dvd_choose_self (by omega) (by omega))
    have := mul_dvd_mul (mul_dvd_mul h₁ h₂) h₃
    rwa [mul_comm, ← mul_assoc] at this
  obtain ⟨N, hN⟩ := hdvd
  refine ⟨N, ?_⟩
  have h := add_pow x y p
  rw [Finset.sum_range_succ] at h
  nth_rw 2 [hq] at h
  rw [Finset.sum_range_succ', hN] at h
  rw [h]
  simp
  ring

/-- (r + qp)ᵖ - rᵖ は p² の倍数（二項展開の rᵖ 以外の項はどれも p² の倍数）。 -/
theorem sq_dvd_add_mul_pow_sub {p : ℕ} (hp : p.Prime) (r q : ℤ) :
    (p : ℤ) ^ 2 ∣ (r + q * p) ^ p - r ^ p := by
  obtain ⟨N, hN⟩ := add_pow_prime hp r (q * p)
  obtain ⟨M, hM⟩ : (p : ℤ) ^ 2 ∣ (q * p) ^ p := by
    rw [mul_pow]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ hp.two_le) _
  exact ⟨r * q * N + M, by rw [hN, hM]; ring⟩

/-- (1) p が素数のとき，0 以上の整数 n に対して nᵖ - n は p の倍数。 -/
theorem part1 (p : ℕ) (hp : p.Prime) (n : ℕ) : (p : ℤ) ∣ (n : ℤ) ^ p - n := by
  induction n with
  | zero => simp [hp.ne_zero]
  | succ k ih =>
    -- (k + 1)ᵖ - (k + 1) = (kᵖ - k) + pkN
    obtain ⟨N, hN⟩ := add_pow_prime hp (k : ℤ) 1
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + k * N, ?_⟩
    push_cast
    rw [hN]
    linear_combination hM

/-- rᵖ - r = pL のとき，(qp + r)ᵖ - (qp + r) が p² の倍数であることは，L - q が p の倍数であることと
同値（p² を法として (qp + r)ᵖ - (qp + r) ≡ p(L - q)）。 -/
theorem sq_dvd_pow_sub_iff {p : ℕ} (hp : p.Prime) {r L : ℤ} (hL : r ^ p - r = p * L) (q : ℤ) :
    (p : ℤ) ^ 2 ∣ (q * p + r) ^ p - (q * p + r) ↔ (p : ℤ) ∣ L - q := by
  have hp0 : (p : ℤ) ≠ 0 := mod_cast hp.ne_zero
  have h : (q * p + r) ^ p - (q * p + r) = ((r + q * p) ^ p - r ^ p) + p * (L - q) := by
    linear_combination hL
  rw [h, dvd_add_right (sq_dvd_add_mul_pow_sub hp r q), sq, mul_dvd_mul_iff_left hp0]

/-- (2) p が素数のとき，k = 0, 1, …, p - 1 のうち (kp + 1)ᵖ - (kp + 1) が p² の倍数となるものの
個数は 1。 -/
theorem part2 (p : ℕ) (hp : p.Prime) :
    {k : ℕ | k < p ∧ (p : ℤ) ^ 2 ∣ ((k : ℤ) * p + 1) ^ p - ((k : ℤ) * p + 1)}.ncard = 1 := by
  -- p² の倍数となるのは k が p の倍数のとき，つまり k = 0 のときだけ
  have h : {k : ℕ | k < p ∧ (p : ℤ) ^ 2 ∣ ((k : ℤ) * p + 1) ^ p - ((k : ℤ) * p + 1)} = {0} := by
    ext k
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      sq_dvd_pow_sub_iff hp (r := 1) (L := 0) (by simp) (k : ℤ), zero_sub, dvd_neg,
      Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨hk, hd⟩
      exact Nat.eq_zero_of_dvd_of_lt hd hk
    · rintro rfl
      exact ⟨hp.pos, dvd_zero p⟩
  rw [h, Set.ncard_singleton]

/-- 各 r に対して，q = 0, 1, …, p - 1 のうち (qp + r)ᵖ - (qp + r) が p² の倍数となるものは
ただ1つ（rᵖ - r = pL として，L を p で割った余り）。 -/
theorem existsUnique_quotient {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃! q : ℕ, q < p ∧ (p : ℤ) ^ 2 ∣ ((q : ℤ) * p + r) ^ p - ((q : ℤ) * p + r) := by
  have hp0 : (0 : ℤ) < p := mod_cast hp.pos
  obtain ⟨L, hL⟩ := part1 p hp r
  simp only [sq_dvd_pow_sub_iff hp hL]
  refine existsUnique_of_exists_of_unique ⟨(L % p).toNat, ?_, ?_⟩ ?_
  · have := Int.emod_lt_of_pos L hp0
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg L hp0.ne')]
    exact Int.dvd_self_sub_emod
  · rintro q q' ⟨hq, hd⟩ ⟨hq', hd'⟩
    have h : (q : ℤ) ≡ q' [ZMOD p] := by
      rw [Int.modEq_iff_dvd]
      convert dvd_sub hd hd' using 1
      ring
    exact (Int.natCast_modEq_iff.1 h).eq_of_lt_of_lt hq hq'

/-- (3) p が素数のとき，m = 0, 1, …, p² - 1 のうち mᵖ - m が p² の倍数となるものの個数は p。 -/
theorem part3 (p : ℕ) (hp : p.Prime) :
    {m : ℕ | m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ (m : ℤ) ^ p - m}.ncard = p := by
  -- 余り r = 0, 1, …, p - 1 ごとにただ1つ決まる商を q r とする
  choose q hq hq' using existsUnique_quotient hp
  have h : {m : ℕ | m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ (m : ℤ) ^ p - m} =
      (fun r ↦ q r * p + r) '' Set.Iio p := by
    ext m
    constructor
    · rintro ⟨hm, hd⟩
      have hm' : m = m / p * p + m % p := (Nat.div_add_mod' m p).symm
      have : m / p = q (m % p) := by
        refine hq' _ _ ⟨Nat.div_lt_of_lt_mul (by rwa [sq] at hm), ?_⟩
        rw [hm'] at hd
        exact_mod_cast hd
      exact ⟨m % p, Nat.mod_lt m hp.pos, by rw [this] at hm'; exact hm'.symm⟩
    · rintro ⟨r, hr, rfl⟩
      have hr : r < p := hr
      refine ⟨?_, by exact_mod_cast (hq r).2⟩
      have := (hq r).1
      nlinarith
  have hinj : Set.InjOn (fun r ↦ q r * p + r) (Set.Iio p) := by
    intro r hr r' hr' h
    have h' := congrArg (· % p) h
    simpa [Nat.mul_add_mod_of_lt, Nat.mod_eq_of_lt (show r < p from hr),
      Nat.mod_eq_of_lt (show r' < p from hr')] using h'
  rw [h, hinj.ncard_image, ← Finset.coe_range, Set.ncard_coe_finset,
    Finset.card_range]

namespace Alt.FiniteField

/-- (1) 別解（有限体）：ℤ/pℤ は体で，0 でない元は位数 p - 1 の乗法群をなすから，すべての元 x で
xᵖ = x（フェルマーの小定理）。 -/
theorem part1 (p : ℕ) (hp : p.Prime) (n : ℕ) : (p : ℤ) ∣ (n : ℤ) ^ p - n := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

end Alt.FiniteField

namespace Alt.Explicit

/-- m ≡ r (mod p) のとき，mᵖ - m が p² の倍数であることは，m - rᵖ が p² の倍数であることと同値
（mᵖ ≡ rᵖ (mod p²) だから）。 -/
theorem sq_dvd_pow_sub_iff_of_dvd {p : ℕ} (hp : p.Prime) {m r : ℤ} (h : (p : ℤ) ∣ m - r) :
    (p : ℤ) ^ 2 ∣ m ^ p - m ↔ (p : ℤ) ^ 2 ∣ m - r ^ p := by
  obtain ⟨q, hq⟩ := h
  have hm : m = r + q * p := by linear_combination hq
  have h' := sq_dvd_add_mul_pow_sub hp r q
  rw [← hm] at h'
  have e : m ^ p - m = (m ^ p - r ^ p) - (m - r ^ p) := by ring
  rw [e, dvd_sub_right h']

/-- (3) 別解（解の具体形）：mᵖ - m が p² の倍数となる m は，rᵖ（r = 0, 1, …, p - 1）を
p² で割った余りの p 個。 -/
theorem part3 (p : ℕ) (hp : p.Prime) :
    {m : ℕ | m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ (m : ℤ) ^ p - m}.ncard = p := by
  have h : {m : ℕ | m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ (m : ℤ) ^ p - m} =
      (fun r ↦ r ^ p % p ^ 2) '' Set.Iio p := by
    ext m
    constructor
    · -- m を p で割った余りを r とすると m ≡ rᵖ (mod p²)
      rintro ⟨hm, hd⟩
      refine ⟨m % p, Nat.mod_lt m hp.pos, ?_⟩
      have h₁ : (p : ℤ) ∣ (m : ℤ) - (m % p : ℕ) := Nat.modEq_iff_dvd.1 (Nat.mod_modEq m p)
      have h₂ : (m % p) ^ p ≡ m [MOD p ^ 2] := by
        refine Nat.modEq_iff_dvd.2 ?_
        push_cast
        exact (sq_dvd_pow_sub_iff_of_dvd hp h₁).1 hd
      exact (show (m % p) ^ p % p ^ 2 = m % p ^ 2 from h₂).trans (Nat.mod_eq_of_lt hm)
    · -- rᵖ を p² で割った余り m は，(1) より m ≡ rᵖ ≡ r (mod p) を満たす
      rintro ⟨r, _, rfl⟩
      refine ⟨Nat.mod_lt _ (pow_pos hp.pos 2), ?_⟩
      have h₁ : (p : ℤ) ^ 2 ∣ ((r ^ p % p ^ 2 : ℕ) : ℤ) - (r : ℤ) ^ p := by
        have := Nat.modEq_iff_dvd.1 (Nat.mod_modEq (r ^ p) (p ^ 2)).symm
        exact_mod_cast this
      have h₂ : (p : ℤ) ∣ ((r ^ p % p ^ 2 : ℕ) : ℤ) - r := by
        have := dvd_add ((dvd_pow_self (p : ℤ) two_ne_zero).trans h₁) (part1 p hp r)
        rwa [sub_add_sub_cancel] at this
      exact (sq_dvd_pow_sub_iff_of_dvd hp h₂).2 h₁
  -- (1) より rᵖ ≡ r (mod p) だから，r が違えば余りも違う
  have hinj : Set.InjOn (fun r ↦ r ^ p % p ^ 2) (Set.Iio p) := by
    intro r hr r' hr' h
    have h₁ : r ^ p ≡ r' ^ p [MOD p] := Nat.ModEq.of_dvd (dvd_pow_self p two_ne_zero) h
    have h₂ (n : ℕ) : n ≡ n ^ p [MOD p] := Nat.modEq_iff_dvd.2 (mod_cast part1 p hp n)
    exact (((h₂ r).trans h₁).trans (h₂ r').symm).eq_of_lt_of_lt hr hr'
  rw [h, hinj.ncard_image, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

end Alt.Explicit

namespace Alt.CyclicGroup

/-- m = 0, 1, …, p² - 1 のうち mᵖ - m が p² の倍数となるものは，ℤ/p²ℤ で xᵖ = x を満たす元 x と
1対1に対応する。 -/
theorem setOf_eq_image_val {p : ℕ} (hp : p.Prime) :
    {m : ℕ | m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ (m : ℤ) ^ p - m} =
      ZMod.val '' {x : ZMod (p ^ 2) | x ^ p = x} := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  ext m
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨(m : ZMod (p ^ 2)), ?_, ZMod.val_cast_of_lt hm⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m : ℤ) ^ p - m) (p ^ 2)).2 (mod_cast hd)
    push_cast at h
    exact sub_eq_zero.1 h
  · rintro ⟨x, hx, rfl⟩
    have hx : x ^ p = x := hx
    refine ⟨ZMod.val_lt x, ?_⟩
    have h : (((x.val : ℤ) ^ p - x.val : ℤ) : ZMod (p ^ 2)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, hx, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h

/-- ℤ/p²ℤ の単元でない元 x は p の倍数で x² = 0 だから，xᵖ = x ならば x = 0。 -/
theorem eq_zero_of_not_isUnit {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 2)} (hu : ¬IsUnit x)
    (hx : x ^ p = x) : x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hdvd : p ∣ x.val := by
    by_contra h
    refine hu ?_
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact (((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm).pow_right 2
  obtain ⟨t, ht⟩ := hdvd
  have hx2 : x ^ 2 = 0 := by
    rw [← ZMod.natCast_zmod_val x, ht, ← Nat.cast_pow, mul_pow, Nat.cast_mul, ZMod.natCast_self,
      zero_mul]
  rw [← hx]
  exact pow_eq_zero_of_le hp.two_le hx2

/-- ℤ/p²ℤ で xᵖ = x を満たす元は，0 と，u^(p-1) = 1 を満たす単元 u。 -/
theorem setOf_pow_eq_self {p : ℕ} (hp : p.Prime) :
    {x : ZMod (p ^ 2) | x ^ p = x} =
      insert 0 (Units.val '' {u : (ZMod (p ^ 2))ˣ | u ^ (p - 1) = 1}) := by
  ext x
  constructor
  · intro hx
    have hx : x ^ p = x := hx
    by_cases hu : IsUnit x
    · obtain ⟨u, rfl⟩ := hu
      refine Or.inr ⟨u, ?_, rfl⟩
      have h : u ^ (p - 1) * u = u := by
        rw [pow_sub_one_mul hp.ne_zero]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val, hx])
      exact mul_eq_right.1 h
    · exact Or.inl (eq_zero_of_not_isUnit hp hu hx)
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact zero_pow hp.ne_zero
    · have hu : u ^ (p - 1) = 1 := hu
      change (u : ZMod (p ^ 2)) ^ p = u
      rw [← Units.val_pow_eq_pow_val, ← pow_sub_one_mul hp.ne_zero, hu, one_mul]

/-- (ℤ/p²ℤ)ˣ は位数 p(p - 1) の巡回群だから，u^(p-1) = 1 を満たす元 u は
gcd(p(p - 1), p - 1) = p - 1 個。 -/
theorem ncard_units_pow_eq_one {p : ℕ} (hp : p.Prime) :
    {u : (ZMod (p ^ 2))ˣ | u ^ (p - 1) = 1}.ncard = p - 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hc : IsCyclic (ZMod (p ^ 2))ˣ := by
    rcases eq_or_ne p 2 with rfl | h2
    · exact ZMod.isCyclic_units_four
    · exact ZMod.isCyclic_units_of_prime_pow p hp h2 2
  have h := IsCyclic.card_powMonoidHom_ker (ZMod (p ^ 2))ˣ (p - 1)
  rw [Nat.card_eq_fintype_card (α := (ZMod (p ^ 2))ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp two_pos, Nat.gcd_mul_left_left] at h
  have e : {u : (ZMod (p ^ 2))ˣ | u ^ (p - 1) = 1} =
      ((powMonoidHom (p - 1) : (ZMod (p ^ 2))ˣ →* (ZMod (p ^ 2))ˣ).ker : Set (ZMod (p ^ 2))ˣ) := by
    ext u
    simp [MonoidHom.mem_ker]
  rw [e, ← Nat.card_coe_set_eq]
  exact h

/-- (3) 別解（巡回群）：ℤ/p²ℤ で xᵖ = x を満たす元は，0 と，位数 p(p - 1) の巡回群 (ℤ/p²ℤ)ˣ で
u^(p-1) = 1 を満たす p - 1 個の単元 u の，合わせて p 個。 -/
theorem part3 (p : ℕ) (hp : p.Prime) :
    {m : ℕ | m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ (m : ℤ) ^ p - m}.ncard = p := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp.one_lt⟩
  rw [setOf_eq_image_val hp, Set.ncard_image_of_injective _ (ZMod.val_injective _),
    setOf_pow_eq_self hp, Set.ncard_insert_of_notMem (by rintro ⟨u, -, hu⟩; exact u.ne_zero hu),
    Set.ncard_image_of_injective _ Units.val_injective, ncard_units_pow_eq_one hp]
  have := hp.pos
  omega

end Alt.CyclicGroup

end NyushiMath.Chiba.Y2026.General.Problem09
