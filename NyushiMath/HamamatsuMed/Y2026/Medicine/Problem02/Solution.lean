module

public import Mathlib

/-!
# 浜松医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2026/Medicine/Problem02/README.md)

素数 p₁，p₂，…，pₙ を `p : Fin n → ℕ`，整数を係数とする多項式 f(x) を `f : ℤ[X]` で表す。
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2026.Medicine.Problem02

open Polynomial

/-- 整数 a が，条件 S を満たす素数のみを用いて素因数分解できる：a は S を満たす1個以上の素数の積
（同じ素数をくり返し用いてよい），またはその (-1) 倍として表せる。 -/
def IsFactorableBy (S : ℕ → Prop) (a : ℤ) : Prop :=
  ∃ s : Multiset ℕ, s ≠ 0 ∧ (∀ q ∈ s, q.Prime ∧ S q) ∧ (a = s.prod ∨ a = -s.prod)

/-- 整数 a は素因数分解が可能である（用いる素数に制限をつけない）。 -/
def IsFactorable (a : ℤ) : Prop := IsFactorableBy (fun _ ↦ True) a

/-- 答案 A で選ぶ整数 k = p₁p₂⋯pₙf(0)。 -/
def answerK {n : ℕ} (p : Fin n → ℕ) (f : ℤ[X]) : ℤ := (∏ i, (p i : ℤ)) * f.eval 0

/-- 答案 A の誤り（「f(k) は整数であるから素因数分解が可能」）：f(x) = x のとき，答案 A の k では
f(k) の素因数分解は可能でない。 -/
theorem answerA_not_isFactorable {n : ℕ} (p : Fin n → ℕ) :
    ¬ IsFactorable ((X : ℤ[X]).eval (answerK p X)) := by
  -- k = p₁⋯pₙ・0 = 0 なので f(k) = 0
  have hk : (X : ℤ[X]).eval (answerK p X) = 0 := by simp [answerK]
  rw [hk]
  rintro ⟨s, -, hs, h⟩
  -- 素数の積は 0 でない
  have h0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ Nat.not_prime_zero (hs 0 h).1
  omega

/-- 答案 A の誤り（「p₁，…，pₙ のみを用いて素因数分解することはできない」）：n = 1，p₁ = 2，
f(x) = x² - 4x + 2 のとき，答案 A の k では f(k) は p₁ のみを用いて素因数分解できる。 -/
theorem answerA_isFactorableBy :
    IsFactorableBy (fun q ↦ ∃ i, q = ![2] i)
      ((X ^ 2 - 4 * X + 2 : ℤ[X]).eval (answerK ![2] (X ^ 2 - 4 * X + 2))) := by
  -- f(0) = 2 より k = 2・2 = 4，f(4) = 16 - 16 + 2 = 2
  have hk : (X ^ 2 - 4 * X + 2 : ℤ[X]).eval (answerK ![2] (X ^ 2 - 4 * X + 2)) = 2 := by
    norm_num [answerK]
  rw [hk]
  refine ⟨{2}, by simp, fun q hq ↦ ?_, by simp⟩
  obtain rfl := Multiset.mem_singleton.1 hq
  exact ⟨Nat.prime_two, 0, rfl⟩

/-- 0，±1 以外の整数は素因数分解が可能である。 -/
theorem isFactorable_of_ne {a : ℤ} (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : a ≠ -1) : IsFactorable a := by
  have hprod : (a.natAbs.primeFactorsList : Multiset ℕ).prod = a.natAbs := by
    rw [Multiset.prod_coe, Nat.prod_primeFactorsList (Int.natAbs_ne_zero.2 h0)]
  refine ⟨a.natAbs.primeFactorsList, ?_, fun q hq ↦ ?_, ?_⟩
  · intro hs
    rw [hs, Multiset.prod_zero] at hprod
    omega
  · exact ⟨Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.1 hq), trivial⟩
  · rw [hprod]
    omega

/-- 条件 S を満たさない素数 q で割り切れる整数は，S を満たす素数のみを用いて素因数分解することは
できない（素因数分解の一意性）。 -/
theorem not_isFactorableBy_of_dvd {S : ℕ → Prop} {a : ℤ} {q : ℕ} (hq : q.Prime) (hS : ¬ S q)
    (hqa : (q : ℤ) ∣ a) : ¬ IsFactorableBy S a := by
  rintro ⟨s, -, hs, h⟩
  have hdvd : q ∣ s.prod := by
    rcases h with rfl | rfl
    · exact Int.natCast_dvd_natCast.1 hqa
    · exact Int.natCast_dvd_natCast.1 ((dvd_neg).1 hqa)
  -- 素数の積を割り切る素数 q は，その素数のどれかに等しい
  obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_multiset_dvd hdvd
  exact hS ((Nat.prime_dvd_prime_iff_eq hq (hs r hr).1).1 hqr ▸ (hs r hr).2)

/-- 次数が 1 以上の多項式 f(x) と定数 c に対して，f(x) = c を満たす整数 x は有限個である。 -/
theorem finite_eval_eq {f : ℤ[X]} (hf : 1 ≤ f.natDegree) (c : ℤ) :
    {x : ℤ | f.eval x = c}.Finite := by
  have hne : f - C c ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.1 h, natDegree_C] at hf
    omega
  refine (finite_setOfPred_isRoot hne).subset fun x hx ↦ ?_
  simpa [IsRoot, sub_eq_zero] using hx

/-- 整数 b に対して，f(t + bPf(t)) = f(t)(aP + 1) となる整数 a が存在する。 -/
theorem exists_eval_eq_mul (f : ℤ[X]) (t P b : ℤ) :
    ∃ a : ℤ, f.eval (t + b * P * f.eval t) = f.eval t * (a * P + 1) := by
  -- f(k) - f(t) は k - t = bPf(t) で割り切れる
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub (t + b * P * f.eval t) t f
  exact ⟨b * c, by linear_combination hc⟩

/-- aP + 1（P = p₁p₂⋯pₙ）はどの pᵢ でも割り切れないから，±1 でなければ，p₁，…，pₙ 以外の
素因数をもつ。 -/
theorem exists_new_prime_dvd {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, (p i).Prime) {a : ℤ}
    (h1 : a * ∏ i, (p i : ℤ) + 1 ≠ 1) (h2 : a * ∏ i, (p i : ℤ) + 1 ≠ -1) :
    ∃ q : ℕ, q.Prime ∧ (¬ ∃ i, q = p i) ∧ (q : ℤ) ∣ a * ∏ i, (p i : ℤ) + 1 := by
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd
    (n := (a * ∏ i, (p i : ℤ) + 1).natAbs) (by omega)
  have hdvd' := Int.natCast_dvd.2 hdvd
  refine ⟨q, hq, ?_, hdvd'⟩
  rintro ⟨i, rfl⟩
  -- pᵢ は aP を割り切るから，pᵢ ∣ 1 となって矛盾
  have hP : (p i : ℤ) ∣ a * ∏ i, (p i : ℤ) :=
    (Finset.dvd_prod_of_mem (fun i ↦ (p i : ℤ)) (Finset.mem_univ i)).mul_left a
  exact (Nat.prime_iff_prime_int.1 (hp i)).not_dvd_one ((dvd_add_right hP).1 hdvd')

/-- f(t) ≠ 0 となる整数 t があれば，k = t + mPf(t)（P = p₁p₂⋯pₙ，m は自然数）の形の整数 k で，
f(k) は素因数分解が可能であるが，p₁，…，pₙ のみを用いて素因数分解することはできないものが
ある。 -/
theorem exists_of_eval_ne_zero {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, (p i).Prime) {f : ℤ[X]}
    (hf : 1 ≤ f.natDegree) {t : ℤ} (ht : f.eval t ≠ 0) :
    ∃ k : ℤ, IsFactorable (f.eval k) ∧ ¬ IsFactorableBy (fun q ↦ ∃ i, q = p i) (f.eval k) := by
  set P : ℤ := ∏ i, (p i : ℤ) with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ mod_cast (hp i).ne_zero
  -- m が異なれば k = t + mPf(t) も異なるから，f(k) が 0，±1，±f(t) のどれでもない m がとれる
  have hinj : Function.Injective fun m : ℕ ↦ t + m * P * f.eval t := fun m₁ m₂ h ↦ by
    simpa [hP, ht] using h
  have hfin := (finite_eval_eq hf 0).union ((finite_eval_eq hf 1).union
    ((finite_eval_eq hf (-1)).union
    ((finite_eval_eq hf (f.eval t)).union (finite_eval_eq hf (-f.eval t)))))
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finite hfin
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hm
  obtain ⟨h0, h1, h2, h3, h4⟩ := hm
  refine ⟨t + m * P * f.eval t, isFactorable_of_ne h0 h1 h2, ?_⟩
  -- f(k) = f(t)(aP + 1) で，aP + 1 ≠ ±1
  obtain ⟨a, ha⟩ := exists_eval_eq_mul f t P m
  rw [ha] at h3 h4 ⊢
  obtain ⟨q, hq, hqp, hdvd⟩ := exists_new_prime_dvd hp (a := a)
    (fun h ↦ h3 (by rw [h, mul_one])) (fun h ↦ h4 (by rw [h, mul_neg_one]))
  exact not_isFactorableBy_of_dvd hq hqp (hdvd.mul_left _)

/-- 枠内の問題（修正した答案で証明する命題）：n 個の素数 p₁，…，pₙ と，整数を係数とする次数が
1 以上の多項式 f(x) に対して，整数 k が存在して，f(k) は素因数分解が可能であるが，p₁，…，pₙ
のみを用いて素因数分解することはできない。 -/
theorem main {n : ℕ} (_hn : 0 < n) (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (f : ℤ[X]) (hf : 1 ≤ f.natDegree) :
    ∃ k : ℤ, IsFactorable (f.eval k) ∧ ¬ IsFactorableBy (fun q ↦ ∃ i, q = p i) (f.eval k) := by
  -- f(x) = 0 の整数解は有限個だから，f(t) ≠ 0 となる整数 t がある
  obtain ⟨t, ht⟩ := (finite_eval_eq hf 0).exists_notMem
  exact exists_of_eval_ne_zero hp hf ht

namespace Alt.NewPrime

/-- f(0) = 0 のとき，p₁，…，pₙ 以外の素数 q で f(q) ≠ 0 となるものをとると，f(q) は q の倍数で，
素因数分解が可能であるが，p₁，…，pₙ のみを用いて素因数分解することはできない。 -/
theorem exists_of_eval_zero {n : ℕ} (p : Fin n → ℕ) {f : ℤ[X]} (hf : 1 ≤ f.natDegree)
    (h0 : f.eval 0 = 0) :
    ∃ k : ℤ, IsFactorable (f.eval k) ∧ ¬ IsFactorableBy (fun q ↦ ∃ i, q = p i) (f.eval k) := by
  -- 素数は無限にあるから，p₁，…，pₙ 以外で f(q) ≠ 0 となる素数 q がある
  have hfin := (Set.finite_range p).union
    ((finite_eval_eq hf 0).preimage (Nat.cast_injective (R := ℤ)).injOn)
  obtain ⟨q, hq, hqn⟩ := Nat.infinite_setOfPred_prime.exists_notMem_finite hfin
  simp only [Set.mem_union, Set.mem_range, Set.mem_preimage, Set.mem_ofPred_eq, not_or] at hq hqn
  -- f(x) = x g(x) と表せるから，q は f(q) を割り切る
  have hdvd : (q : ℤ) ∣ f.eval (q : ℤ) := by
    simpa [h0] using sub_dvd_eval_sub (q : ℤ) 0 f
  have hunit := (Nat.prime_iff_prime_int.1 hq).not_dvd_one
  refine ⟨q, isFactorable_of_ne hqn.2 (fun h ↦ hunit (h ▸ hdvd))
    (fun h ↦ hunit ((dvd_neg).1 (h ▸ hdvd))), ?_⟩
  exact not_isFactorableBy_of_dvd hq (fun ⟨i, hi⟩ ↦ hqn.1 ⟨i, hi.symm⟩) hdvd

/-- 枠内の問題 別解（f(0) = 0 のとき新しい素数を代入）：n 個の素数 p₁，…，pₙ と，整数を係数とする
次数が 1 以上の多項式 f(x) に対して，整数 k が存在して，f(k) は素因数分解が可能であるが，
p₁，…，pₙ のみを用いて素因数分解することはできない。 -/
theorem main {n : ℕ} (_hn : 0 < n) (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (f : ℤ[X]) (hf : 1 ≤ f.natDegree) :
    ∃ k : ℤ, IsFactorable (f.eval k) ∧ ¬ IsFactorableBy (fun q ↦ ∃ i, q = p i) (f.eval k) := by
  by_cases h0 : f.eval 0 = 0
  · exact exists_of_eval_zero p hf h0
  · -- f(0) ≠ 0 のときは，答案 A の k を自然数倍した k = mp₁p₂⋯pₙf(0) でよい
    exact exists_of_eval_ne_zero hp hf h0

end Alt.NewPrime

namespace Alt.LowestTerm

/-- 0 でない多項式 f(x) は，f(x) = xᵈg(x)，g(0) ≠ 0 と表せる（g(0) は 0 でない係数のうち次数が
最小のもの）。 -/
theorem exists_eq_X_pow_mul {f : ℤ[X]} (hf : f ≠ 0) :
    ∃ (d : ℕ) (g : ℤ[X]), f = X ^ d * g ∧ g.eval 0 ≠ 0 := by
  obtain ⟨g, hg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf 0
  rw [C_0, sub_zero] at hg hnd
  refine ⟨_, g, hg, fun h ↦ hnd (X_dvd_iff.2 ?_)⟩
  rwa [coeff_zero_eq_eval_zero]

/-- 枠内の問題 別解（最低次の項に着目）：n 個の素数 p₁，…，pₙ と，整数を係数とする次数が 1 以上の
多項式 f(x) に対して，整数 k が存在して，f(k) は素因数分解が可能であるが，p₁，…，pₙ のみを
用いて素因数分解することはできない。 -/
theorem main {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (f : ℤ[X]) (hf : 1 ≤ f.natDegree) :
    ∃ k : ℤ, IsFactorable (f.eval k) ∧ ¬ IsFactorableBy (fun q ↦ ∃ i, q = p i) (f.eval k) := by
  obtain ⟨d, g, hfg, hg0⟩ := exists_eq_X_pow_mul (f := f) (by rintro rfl; simp at hf)
  rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
  · -- f(x) = axᵈ のとき：d ≧ 1 なので，p₁，…，pₙ 以外の素数を代入する
    refine NewPrime.exists_of_eval_zero p hf ?_
    have hd : d ≠ 0 := by
      rintro rfl
      rw [hfg, pow_zero, one_mul] at hf
      omega
    simp [hfg, hd]
  -- 項が2つ以上のとき：k = Pʲg(0)（j ≧ 1）とする
  set P : ℤ := ∏ i, (p i : ℤ) with hPdef
  have hP : 1 < P := by
    have hP' : 1 < ∏ i, p i := by
      have : p ⟨0, hn⟩ ≤ ∏ i, p i := Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (hp i).pos)
        (Finset.dvd_prod_of_mem p (Finset.mem_univ _))
      exact (hp _).one_lt.trans_le this
    rw [hPdef]
    exact_mod_cast hP'
  -- k = Pʲg(0) はすべて異なるから，f(k) ≠ 0，±1，g(k) ≠ ±g(0) となる j がとれる
  have hinj : Function.Injective fun j : ℕ ↦ P ^ (j + 1) * g.eval 0 := fun i j h ↦ by
    have := pow_right_injective₀ (by omega) hP.ne' (mul_right_cancel₀ hg0 h)
    omega
  have hfin := (finite_eval_eq hf 0).union ((finite_eval_eq hf 1).union
    ((finite_eval_eq hf (-1)).union
    ((finite_eval_eq hg (g.eval 0)).union (finite_eval_eq hg (-g.eval 0)))))
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finite hfin
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hj
  obtain ⟨h0, h1, h2, h3, h4⟩ := hj
  refine ⟨P ^ (j + 1) * g.eval 0, isFactorable_of_ne h0 h1 h2, ?_⟩
  -- f(k) = kᵈg(0)(aP + 1) で，aP + 1 ≠ ±1
  obtain ⟨a, ha⟩ := exists_eval_eq_mul g 0 P (P ^ j)
  rw [zero_add, ← pow_succ] at ha
  rw [ha] at h3 h4
  obtain ⟨q, hq, hqp, hdvd⟩ := exists_new_prime_dvd hp (a := a)
    (fun h ↦ h3 (by rw [h, mul_one])) (fun h ↦ h4 (by rw [h, mul_neg_one]))
  refine not_isFactorableBy_of_dvd hq hqp ?_
  rw [hfg, eval_mul, ha]
  exact (hdvd.mul_left _).mul_left _

end Alt.LowestTerm

end NyushiMath.HamamatsuMed.Y2026.Medicine.Problem02
