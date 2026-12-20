module

public import Mathlib

/-!
# 互いに素な3つ組（名古屋大学 2026年度入試 理系 第3問 (1)(2)・文系 第2問 (1)(3)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Common/CoprimeTriples/README.md)

理系 (1)(2) と文系 (1)(3) が共通。理系 (3) は `NyushiMath.Nagoya.Y2026.Science.Problem03`、
文系 (2) は `NyushiMath.Nagoya.Y2026.Humanities.Problem02` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Common.CoprimeTriples

open scoped Nat

/-- 条件 (∗)：a, b, c は 1 以上の整数であり，a と b，a と c，b と c の最大公約数はそれぞれ 1。 -/
def Cond (a b c : ℤ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ Int.gcd a b = 1 ∧ Int.gcd a c = 1 ∧ Int.gcd b c = 1

/-- 条件 (∗) は a と b を入れ替えても成り立つ。 -/
theorem cond_swap₁₂ {a b c : ℤ} (h : Cond a b c) : Cond b a c := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  exact ⟨hb, ha, hc, Int.gcd_comm a b ▸ hab, hbc, hac⟩

/-- 条件 (∗) は b と c を入れ替えても成り立つ。 -/
theorem cond_swap₂₃ {a b c : ℤ} (h : Cond a b c) : Cond a c b := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  exact ⟨ha, hc, hb, hac, hab, Int.gcd_comm b c ▸ hbc⟩

/-- x ∣ a，y ∣ b，z ∣ c かつ xyz = abc ≠ 0 ならば x = a，y = b，z = c。 -/
theorem eq_of_dvd_of_mul_eq {x y z a b c : ℕ} (hx : x ∣ a) (hy : y ∣ b) (hz : z ∣ c)
    (h : x * y * z = a * b * c) (h0 : a * b * c ≠ 0) : x = a ∧ y = b ∧ z = c := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  obtain ⟨m, rfl⟩ := hz
  have hxyz : 0 < x * y * z := Nat.pos_of_ne_zero (h ▸ h0)
  have : k * l * m = 1 :=
    Nat.eq_of_mul_eq_mul_left hxyz (by rw [mul_one]; nth_rw 2 [h]; ring)
  simp only [mul_eq_one] at this
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := this
  simp

variable {n : ℕ}

/-- n の素因数 p を g で 3 群に分けたとき，第 i 群の p^(n における p の指数) の積は正。 -/
theorem prod_fiber_pos (g : n.primeFactors → Fin 3) (i : Fin 3) :
    0 < ∏ p : n.primeFactors with g p = i, (p : ℕ) ^ n.factorization p :=
  Finset.prod_pos fun p _ ↦ pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _

/-- 異なる群の積どうしは互いに素。 -/
theorem coprime_prod_fiber (g : n.primeFactors → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    Nat.Coprime (∏ p : n.primeFactors with g p = i, (p : ℕ) ^ n.factorization p)
      (∏ p : n.primeFactors with g p = j, (p : ℕ) ^ n.factorization p) := by
  refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors p.property)
    (Nat.prime_of_mem_primeFactors q.property) fun h ↦ hij ?_
  rw [← hp, ← hq, Subtype.ext h]

/-- 3 群の積をすべてかけると n（n の素因数分解）。 -/
theorem prod_fiber_mul (hn : n ≠ 0) (g : n.primeFactors → Fin 3) :
    (∏ p : n.primeFactors with g p = 0, (p : ℕ) ^ n.factorization p) *
      (∏ p : n.primeFactors with g p = 1, (p : ℕ) ^ n.factorization p) *
      (∏ p : n.primeFactors with g p = 2, (p : ℕ) ^ n.factorization p) = n := by
  have := Finset.prod_fiberwise Finset.univ g fun p : n.primeFactors ↦ (p : ℕ) ^ n.factorization p
  rw [Fin.prod_univ_three] at this
  rw [this, Finset.prod_coe_sort n.primeFactors fun p ↦ p ^ n.factorization p]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]

/-- n の素因数 p が第 i 群の積を割り切るのは，p が第 i 群に属するとき，かつそのときに限る。 -/
theorem dvd_prod_fiber_iff (g : n.primeFactors → Fin 3) (i : Fin 3) (p : n.primeFactors) :
    (p : ℕ) ∣ ∏ q : n.primeFactors with g q = i, (q : ℕ) ^ n.factorization q ↔ g p = i := by
  obtain ⟨hp, hpn, hn⟩ := Nat.mem_primeFactors.1 p.property
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h
    have : p = q := Subtype.ext <|
      (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors q.property)).1
        (hp.dvd_of_dvd_pow hpq)
    subst this
    simpa using hq
  · intro h
    exact (dvd_pow_self _ (hp.factorization_pos_of_dvd hn hpn).ne').trans
      (Finset.dvd_prod_of_mem _ (by simpa using h))

/-- 第 i 群の素数がどれも w を割り切らなければ，第 i 群の積が x * w を割り切るとき x も割り切る。 -/
theorem prod_fiber_dvd (g : n.primeFactors → Fin 3) (i : Fin 3) {x w : ℕ}
    (hw : ∀ p, g p = i → ¬ (p : ℕ) ∣ w)
    (h : (∏ p : n.primeFactors with g p = i, (p : ℕ) ^ n.factorization p) ∣ x * w) :
    (∏ p : n.primeFactors with g p = i, (p : ℕ) ^ n.factorization p) ∣ x := by
  refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.prod_left fun p hp ↦ ?_) h
  refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd ?_).2 (hw p ?_))
  · exact Nat.prime_of_mem_primeFactors p.property
  · simpa using hp

/-- (∗) かつ abc = n をみたす (a, b, c) は，n の素因数 p を「a, b, c のどれを割り切るか」で
3 群に分けたときの各群の積に等しい。 -/
theorem exists_fiber_eq (hn : n ≠ 0) {a b c : ℕ} (hab : a.Coprime b) (hac : a.Coprime c)
    (hbc : b.Coprime c) (h : a * b * c = n) :
    ∃ g : n.primeFactors → Fin 3,
      (∏ p : n.primeFactors with g p = 0, (p : ℕ) ^ n.factorization p) = a ∧
      (∏ p : n.primeFactors with g p = 1, (p : ℕ) ^ n.factorization p) = b ∧
      (∏ p : n.primeFactors with g p = 2, (p : ℕ) ^ n.factorization p) = c := by
  classical
  let g : n.primeFactors → Fin 3 := fun p ↦ if (p : ℕ) ∣ a then 0 else if (p : ℕ) ∣ b then 1 else 2
  have hmul := prod_fiber_mul hn g
  refine ⟨g, eq_of_dvd_of_mul_eq ?_ ?_ ?_ (hmul.trans h.symm) (h ▸ hn)⟩
  · refine prod_fiber_dvd g 0 (fun p hp ↦ ?_) (show _ ∣ a * (b * c) by
      rw [← mul_assoc, h]
      exact (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans (dvd_of_eq hmul))
    have hpa : (p : ℕ) ∣ a := by
      by_contra hpa
      simp only [g, hpa, ite_false] at hp
      split_ifs at hp <;> exact absurd hp (by decide)
    exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors p.property)).1
      (Nat.Coprime.coprime_dvd_left hpa (hab.mul_right hac))
  · refine prod_fiber_dvd g 1 (fun p hp ↦ ?_) (show _ ∣ b * (a * c) by
      rw [show b * (a * c) = a * b * c by ring, h]
      exact (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans (dvd_of_eq hmul))
    have hpb : (p : ℕ) ∣ b := by
      simp only [g] at hp
      split_ifs at hp with h₁ h₂
      · exact absurd hp (by decide)
      · exact h₂
      · exact absurd hp (by decide)
    exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors p.property)).1
      (Nat.Coprime.coprime_dvd_left hpb (hab.symm.mul_right hbc))
  · refine prod_fiber_dvd g 2 (fun p hp ↦ ?_) (show _ ∣ c * (a * b) by
      rw [mul_comm, h]
      exact (dvd_mul_left _ _).trans (dvd_of_eq hmul))
    have hp' := Nat.prime_of_mem_primeFactors p.property
    simp only [g] at hp
    split_ifs at hp with h₁ h₂
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rw [hp'.dvd_mul]
      tauto

/-- 120 = 2³·3·5 より，120 の素因数は 2, 3, 5 の 3 個。 -/
theorem primeFactors_120 : Nat.primeFactors 120 = {2, 3, 5} := by
  rw [show (120 : ℕ) = 2 ^ 3 * 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.prime_three.primeFactors,
    Nat.prime_five.primeFactors]
  rfl

/-- 120 = 2³·3·5 より，120 における 2, 3, 5 の指数は 3, 1, 1。 -/
theorem factorization_120 :
    Nat.factorization 120 2 = 3 ∧ Nat.factorization 120 3 = 1 ∧ Nat.factorization 120 5 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (120 : ℕ) = 2 ^ 3 * 15 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  · rw [show (120 : ℕ) = 3 * 40 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  · rw [show (120 : ℕ) = 5 * 24 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.prime_five.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

/-- 2 は 120 の素因数。 -/
theorem two_mem_primeFactors_120 : 2 ∈ Nat.primeFactors 120 := by simp [primeFactors_120]

/-- 3 は 120 の素因数。 -/
theorem three_mem_primeFactors_120 : 3 ∈ Nat.primeFactors 120 := by simp [primeFactors_120]

/-- 5 は 120 の素因数。 -/
theorem five_mem_primeFactors_120 : 5 ∈ Nat.primeFactors 120 := by simp [primeFactors_120]

/-- n = 120 のとき，2³，3，5 を g で 3 群に分けると，第 m 群の積は第 m 群に入る素数べきの積
（入るものがなければ 1）。 -/
theorem prod_fiber_120 (g : (120 : ℕ).primeFactors → Fin 3) (m : Fin 3) :
    ∏ p : (120 : ℕ).primeFactors with g p = m, (p : ℕ) ^ (120 : ℕ).factorization p =
      (if g ⟨2, two_mem_primeFactors_120⟩ = m then 8 else 1) *
        (if g ⟨3, three_mem_primeFactors_120⟩ = m then 3 else 1) *
        (if g ⟨5, five_mem_primeFactors_120⟩ = m then 5 else 1) := by
  have huniv : (Finset.univ : Finset (120 : ℕ).primeFactors) =
      {⟨2, two_mem_primeFactors_120⟩, ⟨3, three_mem_primeFactors_120⟩,
        ⟨5, five_mem_primeFactors_120⟩} := by
    ext ⟨p, hp⟩
    rw [primeFactors_120] at hp
    simpa using hp
  obtain ⟨h₂, h₃, h₅⟩ := factorization_120
  rw [Finset.prod_filter, huniv, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_singleton]
  simp only [h₂, h₃, h₅]
  split_ifs <;> norm_num

/-- 120 = 2³·3·5。(∗) かつ abc = 120 のとき，2³，3，5 を含む数をそれぞれ i, j, k 番目とすると，
m 番目の数は m 番目に入る素数べきの積（入るものがなければ 1）。 -/
theorem exists_eq_prod {a b c : ℕ} (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (h : a * b * c = 120) :
    ∃ i j k : Fin 3, ∀ m : Fin 3, ![a, b, c] m =
      (if i = m then 8 else 1) * (if j = m then 3 else 1) * (if k = m then 5 else 1) := by
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_fiber_eq (by norm_num) hab hac hbc h
  refine ⟨g ⟨2, two_mem_primeFactors_120⟩, g ⟨3, three_mem_primeFactors_120⟩,
    g ⟨5, five_mem_primeFactors_120⟩, fun m ↦ ?_⟩
  fin_cases m
  · rw [← prod_fiber_120]; exact h₀.symm
  · rw [← prod_fiber_120]; exact h₁.symm
  · rw [← prod_fiber_120]; exact h₂.symm

/-- (1) 条件 (∗) かつ abc = 120，a ≤ b ≤ c をみたす組 (a, b, c) は
(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)。 -/
theorem part1 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      {(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Cond]
  constructor
  · rintro ⟨⟨ha, hb, hc, hab, hac, hbc⟩, h, hle₁, hle₂⟩
    lift a to ℕ using by omega
    lift b to ℕ using by omega
    lift c to ℕ using by omega
    simp only [Int.gcd_natCast_natCast] at hab hac hbc
    obtain ⟨i, j, k, hm⟩ := exists_eq_prod hab hac hbc (by exact_mod_cast h)
    have ha' : a = _ := hm 0
    have hb' : b = _ := hm 1
    have hc' : c = _ := hm 2
    subst ha' hb' hc'
    clear hm hab hac hbc h ha hb hc
    -- 2³，3，5 の入れ方 27 通りのうち a ≤ b ≤ c をみたすものは，1 の個数が 2 個のとき
    -- (1, 1, 120)，1 個のとき (1, 3, 40)，(1, 5, 24)，(1, 8, 15)，0 個のとき (3, 5, 8)
    fin_cases i <;> fin_cases j <;> fin_cases k <;> revert hle₁ hle₂ <;> norm_num
  · rintro (h | h | h | h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num

/-- N! の素因数は N 以下の素数全体。 -/
theorem coe_primeFactors_factorial (N : ℕ) :
    ((N !).primeFactors : Set ℕ) = {p | p.Prime ∧ p ≤ N} := by
  ext p
  simp only [Finset.mem_coe, Nat.mem_primeFactors, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hd, -⟩
    exact ⟨hp, hp.dvd_factorial.1 hd⟩
  · rintro ⟨hp, hle⟩
    exact ⟨hp, hp.dvd_factorial.2 hle, Nat.factorial_ne_zero N⟩

/-- 分け方 g が異なれば，3 群の積の組も異なる。 -/
theorem fiber_injective {g g' : n.primeFactors → Fin 3}
    (h : ∀ i, (∏ p : n.primeFactors with g p = i, (p : ℕ) ^ n.factorization p) =
      ∏ p : n.primeFactors with g' p = i, (p : ℕ) ^ n.factorization p) : g = g' := by
  funext p
  have := (dvd_prod_fiber_iff g (g p) p).2 rfl
  rw [h] at this
  exact ((dvd_prod_fiber_iff g' (g p) p).1 this).symm

/-- n ≥ 1 のとき，条件 (∗) かつ abc = n をみたす組の個数は 3^(n の素因数の個数)。 -/
theorem ncard_eq (hn : n ≠ 0) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ)}.ncard =
      3 ^ n.primeFactors.card := by
  have hset : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ)} =
      Set.range fun g : n.primeFactors → Fin 3 ↦
        (((∏ p : n.primeFactors with g p = 0, (p : ℕ) ^ n.factorization p : ℕ) : ℤ),
          ((∏ p : n.primeFactors with g p = 1, (p : ℕ) ^ n.factorization p : ℕ) : ℤ),
          ((∏ p : n.primeFactors with g p = 2, (p : ℕ) ^ n.factorization p : ℕ) : ℤ)) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, Cond]
    constructor
    · rintro ⟨⟨ha, hb, hc, hab, hac, hbc⟩, h⟩
      lift a to ℕ using by omega
      lift b to ℕ using by omega
      lift c to ℕ using by omega
      simp only [Int.gcd_natCast_natCast] at hab hac hbc
      obtain ⟨g, h₀, h₁, h₂⟩ := exists_fiber_eq hn hab hac hbc (by exact_mod_cast h)
      exact ⟨g, by rw [h₀], by rw [h₁], by rw [h₂]⟩
    · rintro ⟨g, rfl, rfl, rfl⟩
      simp only [Int.gcd_natCast_natCast, Nat.one_le_cast]
      exact ⟨⟨prod_fiber_pos g 0, prod_fiber_pos g 1, prod_fiber_pos g 2,
        coprime_prod_fiber g (by decide), coprime_prod_fiber g (by decide),
        coprime_prod_fiber g (by decide)⟩, by exact_mod_cast prod_fiber_mul hn g⟩
  rw [hset, Set.ncard_range_of_injective]
  · rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_coe]
  · intro g g' h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact fiber_injective fun i ↦ by fin_cases i; exacts [h.1, h.2.1, h.2.2]


/-- (2) N ≥ 2 のとき，条件 (∗) かつ abc = N! をみたす組 (a, b, c) の個数は 3^m
（m は N 以下の素数の個数）。 -/
theorem part2 (N : ℕ) (_hN : 2 ≤ N) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ)}.ncard =
      3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard := by
  rw [ncard_eq (Nat.factorial_ne_zero N), ← coe_primeFactors_factorial, Set.ncard_coe_finset]

namespace Alt.Bound

/-! a ≤ b ≤ c より a³ ≤ abc = 120，b² ≤ abc = 120 なので a ≤ 4，b ≤ 10。c = 120/(ab) と
して，残る a, b を調べる。 -/

/-- 1 ≤ a ≤ b ≤ c，abc = 120 ならば，a³ ≤ 120 より a ≤ 4，b² ≤ 120 より b ≤ 10。 -/
theorem le_four_and_le_ten {a b c : ℤ} (ha : 1 ≤ a) (hle₁ : a ≤ b) (hle₂ : b ≤ c)
    (h : a * b * c = 120) : a ≤ 4 ∧ b ≤ 10 := by
  have hb : 1 ≤ b := ha.trans hle₁
  have hc : 1 ≤ c := hb.trans hle₂
  have h₁ : a * a * a ≤ a * b * c :=
    mul_le_mul (mul_le_mul_of_nonneg_left hle₁ (by omega)) (hle₁.trans hle₂) (by omega)
      (by positivity)
  have h₂ : b * b ≤ a * b * c :=
    calc b * b ≤ a * b * b := by nlinarith
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hle₂ (by positivity)
  constructor <;> nlinarith

/-- (1) 別解（大きさによる絞り込み）：条件 (∗) かつ abc = 120，a ≤ b ≤ c をみたす組 (a, b, c) は
(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)。 -/
theorem part1 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      {(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Cond]
  constructor
  · rintro ⟨⟨ha, hb, hc, hab, hac, hbc⟩, h, hle₁, hle₂⟩
    obtain ⟨ha4, hb10⟩ := le_four_and_le_ten ha hle₁ hle₂ h
    have hc' : c = 120 / (a * b) := by
      rw [← h]; exact (Int.mul_ediv_cancel_left c (by positivity)).symm
    subst hc'
    clear hc
    interval_cases a <;> interval_cases b <;> revert h hab hac hbc hle₂ <;> norm_num
  · rintro (h | h | h | h | h) <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num

end Alt.Bound

end NyushiMath.Nagoya.Y2026.Common.CoprimeTriples
