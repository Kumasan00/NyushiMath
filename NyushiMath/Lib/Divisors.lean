module

public import Mathlib

/-!
# 素因数分解と約数

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 素因数分解の一意性：相異なる素数の累乗の積 ∏ pᵢ^aᵢ の指数は一つに決まる。これから，
  ∏ pᵢ^aᵢ が平方数であるのは指数 aᵢ がすべて偶数のとき。
- 約数の個数・総和の公式：∏ pᵢ^aᵢ の正の約数の個数は ∏ (aᵢ + 1)，総和は ∏ (1 + pᵢ + ⋯ + pᵢ^aᵢ)。

Mathlib の `Nat.card_divisors`・`Nat.isSquare_iff_even_factorization` などは `Nat.factorization`
（`Finsupp`）と `Nat.primeFactors` の形で書かれている。ここでは相異なる素数 pᵢ（i ∈ s）の累乗の積
∏_{i ∈ s} pᵢ^aᵢ の形で書く。具体的な数には `s = Finset.univ`，`p = ![2, 3, 5]` などとして使い，
`Fin.prod_univ_three` などで積を展開する。
-/

@[expose] public section

namespace NyushiMath

open Finset

variable {ι : Type*} {s : Finset ι} {p : ι → ℕ}

/-- 素因数分解の指数：相異なる素数 pᵢ（i ∈ s）について，∏ pᵢ^aᵢ を素因数分解したときの pⱼ の指数は
aⱼ。 -/
theorem factorization_prod_pow_apply (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s)
    (a : ι → ℕ) {j : ι} (hj : j ∈ s) : (∏ i ∈ s, p i ^ a i).factorization (p j) = a j := by
  rw [Nat.factorization_prod fun i hi ↦ pow_ne_zero _ (hp i hi).ne_zero, _root_.sum_apply,
    sum_eq_single j]
  · rw [(hp j hj).factorization_pow, Finsupp.single_eq_same]
  · intro i hi hij
    rw [(hp i hi).factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h ↦ hij (hinj hi hj h.symm)
  · exact fun h ↦ absurd hj h

/-- 素因数分解の一意性（指数の比較）：相異なる素数 pᵢ（i ∈ s）について，∏ pᵢ^aᵢ = ∏ pᵢ^bᵢ ならば
各 j ∈ s で aⱼ = bⱼ。`factorization_prod_pow_apply` で両辺の pⱼ の指数を比べる。 -/
theorem eq_of_prod_pow_eq (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) {a b : ι → ℕ}
    (h : ∏ i ∈ s, p i ^ a i = ∏ i ∈ s, p i ^ b i) {j : ι} (hj : j ∈ s) : a j = b j := by
  rw [← factorization_prod_pow_apply hp hinj a hj, h, factorization_prod_pow_apply hp hinj b hj]

/-- 平方数の素因数分解：相異なる素数 pᵢ（i ∈ s）について，∏ pᵢ^aᵢ が平方数であるのは，指数 aᵢ が
すべて偶数のとき。 -/
theorem isSquare_prod_pow_iff (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) (a : ι → ℕ) :
    IsSquare (∏ i ∈ s, p i ^ a i) ↔ ∀ i ∈ s, Even (a i) := by
  constructor
  · intro h i hi
    rw [← factorization_prod_pow_apply hp hinj a hi]
    exact Nat.isSquare_iff_even_factorization.1 h _ (hp i hi)
  · intro h
    refine ⟨∏ i ∈ s, p i ^ (a i / 2), ?_⟩
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [← pow_add, ← two_mul, Nat.two_mul_div_two_of_even (h i hi)]

/-- 相異なる素数の累乗は互いに素：pⱼ，pᵢ（i ∈ s，j ∉ s）が相異なる素数ならば，pⱼ^aⱼ と
∏_{i ∈ s} pᵢ^aᵢ は互いに素。約数の個数・総和の公式の帰納法で使う。 -/
private theorem coprime_pow_prod_pow [DecidableEq ι] {j : ι} (hp : ∀ i ∈ insert j s, (p i).Prime)
    (hj : j ∉ s) (hinj : Set.InjOn p (insert j s : Finset ι)) (a : ι → ℕ) :
    (p j ^ a j).Coprime (∏ i ∈ s, p i ^ a i) := by
  refine Nat.Coprime.prod_right fun i hi ↦ Nat.Coprime.pow _ _ ?_
  refine (Nat.coprime_primes (hp j (mem_insert_self j s)) (hp i (mem_insert_of_mem hi))).2 ?_
  intro h
  exact hj (hinj (mem_coe.2 (mem_insert_self j s)) (mem_coe.2 (mem_insert_of_mem hi)) h ▸ hi)

/-- 約数の個数の公式：相異なる素数 pᵢ（i ∈ s）について，∏ pᵢ^aᵢ の正の約数の個数は ∏ (aᵢ + 1)。 -/
theorem card_divisors_prod_pow (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) (a : ι → ℕ) :
    #(∏ i ∈ s, p i ^ a i).divisors = ∏ i ∈ s, (a i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, (coprime_pow_prod_pow hp hj hinj a).card_divisors_mul,
      Nat.divisors_prime_pow (hp j (mem_insert_self j s)), card_map, card_range,
      ih (fun i hi ↦ hp i (mem_insert_of_mem hi)) (hinj.mono (subset_insert j s))]

/-- 約数の総和の公式：相異なる素数 pᵢ（i ∈ s）について，∏ pᵢ^aᵢ の正の約数の総和は
∏ (1 + pᵢ + pᵢ² + ⋯ + pᵢ^aᵢ)。 -/
theorem sum_divisors_prod_pow (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) (a : ι → ℕ) :
    ∑ d ∈ (∏ i ∈ s, p i ^ a i).divisors, d = ∏ i ∈ s, ∑ k ∈ range (a i + 1), p i ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, (coprime_pow_prod_pow hp hj hinj a).sum_divisors_mul,
      Nat.sum_divisors_prime_pow (hp j (mem_insert_self j s)),
      ih (fun i hi ↦ hp i (mem_insert_of_mem hi)) (hinj.mono (subset_insert j s))]

/-- 約数の個数の公式（2つの素数）：相異なる素数 p，q について，pᵃ qᵇ の正の約数の個数は
(a + 1)(b + 1)。`card_divisors_prod_pow` で素数が 2 つの場合。 -/
theorem card_divisors_pow_mul_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℕ) : #(p ^ a * q ^ b).divisors = (a + 1) * (b + 1) := by
  have := card_divisors_prod_pow (s := univ) (p := ![p, q]) (by simp [Fin.forall_fin_two, hp, hq])
    (by simp [Set.InjOn, Fin.forall_fin_two, hpq, hpq.symm]) ![a, b]
  simpa using this

end NyushiMath
