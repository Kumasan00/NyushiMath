module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Polynomial
import NyushiMath.Lib.RootsOfUnity
import NyushiMath.Lib.Vieta

/-!
# 滋賀医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem04/README.md)

実多項式を `ℝ[X]`，整多項式を `ℤ[X]` の元で表す。f(x)，g(x) は `ℤ[X]` の元とし，実多項式，複素数係数の
多項式とみるときは `map` で係数を移す。方程式の複素数の解は，複素数係数の多項式とみたものの値が 0 に
なる複素数とする。複素数平面上の図示は，解の集合を `ℂ` の部分集合として定めることで表す。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem04

open Polynomial ComplexConjugate

/-- 多項式 f(x) = x⁴ + x² + 1。 -/
noncomputable def f : ℤ[X] := X ^ 4 + X ^ 2 + 1

/-- 多項式 g(x) = x⁴ - x² + 1。 -/
noncomputable def g : ℤ[X] := X ^ 4 - X ^ 2 + 1

/-- p(x) は，s に属する多項式（同じものをくり返し用いてよい）の積の形に表され，そのどれもが
1次以上3次以下である。係数の範囲 R は，実多項式なら ℝ，整多項式なら ℤ。 -/
def IsProductForm {R : Type*} [CommRing R] (p : R[X]) (s : Multiset R[X]) : Prop :=
  (∀ q ∈ s, 1 ≤ q.natDegree ∧ q.natDegree ≤ 3) ∧ p = s.prod

/-- (1) 実多項式 h(x) に対して，複素数 α が方程式 h(x) = 0 の解ならば，α の共役複素数もこの方程式の
解である。 -/
theorem part1 (h : ℝ[X]) (α : ℂ) (hα : (h.map (algebraMap ℝ ℂ)).eval α = 0) :
    (h.map (algebraMap ℝ ℂ)).eval (conj α) = 0 := by
  -- h(x) = Σ rₖxᵏ（rₖ は実数）とすると，h(α) = Σ rₖαᵏ。
  have hsum (z : ℂ) : (h.map (algebraMap ℝ ℂ)).eval z =
      ∑ k ∈ Finset.range (h.natDegree + 1), (h.coeff k : ℂ) * z ^ k := by
    rw [eval_map, eval₂_eq_sum_range]
    rfl
  -- 両辺の共役をとると，rₖ は実数なので h(ᾱ) = Σ rₖᾱᵏ は h(α) の共役に等しい。
  have hconj : ∑ k ∈ Finset.range (h.natDegree + 1), (h.coeff k : ℂ) * conj α ^ k =
      conj (∑ k ∈ Finset.range (h.natDegree + 1), (h.coeff k : ℂ) * α ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, Complex.conj_ofReal]
  rw [hsum, hconj, ← hsum, hα, map_zero]

/-- 複素数 z での f(x) の値は z⁴ + z² + 1。 -/
theorem eval_f (z : ℂ) : (f.map (Int.castRingHom ℂ)).eval z = z ^ 4 + z ^ 2 + 1 := by
  simp [f]

/-- 複素数 z での g(x) の値は z⁴ - z² + 1。 -/
theorem eval_g (z : ℂ) : (g.map (Int.castRingHom ℂ)).eval z = z ^ 4 - z ^ 2 + 1 := by
  simp [g]

/-- (√3)² = 3（複素数として）。 -/
theorem sqrt_three_sq : (√3 : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- 2次方程式 z² + bz + 1 = 0 の解は，b² - 4 = s² のとき z = (-b ± s)/2。 -/
theorem monic_quadratic_iff {b s : ℂ} (h : b ^ 2 - 4 = s ^ 2) (z : ℂ) :
    z ^ 2 + b * z + 1 = 0 ↔ z = (-b + s) / 2 ∨ z = (-b - s) / 2 := by
  have hd : discrim 1 b 1 = s * s := by
    rw [discrim]
    linear_combination h
  simpa [sq] using quadratic_eq_zero_iff one_ne_zero hd z

/-- z⁴ + z² + 1 = (z² + 1)² - z² = (z² + z + 1)(z² - z + 1) = 0 の解。 -/
theorem f_root_iff (z : ℂ) : z ^ 4 + z ^ 2 + 1 = 0 ↔
    (z = (-1 + √3 * Complex.I) / 2 ∨ z = (-1 - √3 * Complex.I) / 2) ∨
      (z = (1 + √3 * Complex.I) / 2 ∨ z = (1 - √3 * Complex.I) / 2) := by
  have hs : (√3 * Complex.I : ℂ) ^ 2 = -3 := by
    rw [mul_pow, sqrt_three_sq, Complex.I_sq]
    norm_num
  have h₁ := monic_quadratic_iff (b := 1) (s := √3 * Complex.I) (by rw [hs]; norm_num) z
  have h₂ := monic_quadratic_iff (b := -1) (s := √3 * Complex.I) (by rw [hs]; norm_num) z
  rw [neg_neg] at h₂
  rw [← h₁, ← h₂, ← mul_eq_zero]
  ring_nf

/-- z⁴ - z² + 1 = (z² + 1)² - 3z² = (z² + √3 z + 1)(z² - √3 z + 1) = 0 の解。 -/
theorem g_root_iff (z : ℂ) : z ^ 4 - z ^ 2 + 1 = 0 ↔
    (z = (-√3 + Complex.I) / 2 ∨ z = (-√3 - Complex.I) / 2) ∨
      (z = (√3 + Complex.I) / 2 ∨ z = (√3 - Complex.I) / 2) := by
  have hs := sqrt_three_sq
  have h₁ := monic_quadratic_iff (b := √3) (s := Complex.I)
    (by rw [hs, Complex.I_sq]; norm_num) z
  have h₂ := monic_quadratic_iff (b := -√3) (s := Complex.I)
    (by rw [neg_sq, hs, Complex.I_sq]; norm_num) z
  rw [neg_neg] at h₂
  rw [← h₁, ← h₂, ← mul_eq_zero, show z ^ 4 - z ^ 2 + 1 =
    (z ^ 2 + √3 * z + 1) * (z ^ 2 + -√3 * z + 1) by linear_combination z ^ 2 * hs]

/-- (2) 方程式 f(x) = 0 の複素数の解は (-1 ± √3 i)/2，(1 ± √3 i)/2，方程式 g(x) = 0 の複素数の解は
(-√3 ± i)/2，(√3 ± i)/2 である。 -/
theorem part2 :
    {z : ℂ | (f.map (Int.castRingHom ℂ)).eval z = 0} =
        {(-1 + √3 * Complex.I) / 2, (-1 - √3 * Complex.I) / 2,
          (1 + √3 * Complex.I) / 2, (1 - √3 * Complex.I) / 2} ∧
      {z : ℂ | (g.map (Int.castRingHom ℂ)).eval z = 0} =
        {(-√3 + Complex.I) / 2, (-√3 - Complex.I) / 2,
          (√3 + Complex.I) / 2, (√3 - Complex.I) / 2} := by
  constructor
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eval_f, f_root_iff,
      or_assoc]
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eval_g, g_root_iff,
      or_assoc]

/-- 実数 b について，x² + bx + 1 は2次式。 -/
theorem natDegree_monic_quadratic (b : ℝ) : (X ^ 2 + C b * X + 1 : ℝ[X]).natDegree = 2 := by
  compute_degree!

/-- (3) 1次以上3次以下の実多項式の積の形に表すと，f(x) = (x² + x + 1)(x² - x + 1)，
g(x) = (x² + √3 x + 1)(x² - √3 x + 1) である。 -/
theorem part3 :
    IsProductForm (f.map (Int.castRingHom ℝ)) {X ^ 2 + X + 1, X ^ 2 - X + 1} ∧
      IsProductForm (g.map (Int.castRingHom ℝ))
        {X ^ 2 + C √3 * X + 1, X ^ 2 - C √3 * X + 1} := by
  constructor
  · have h₁ : (X ^ 2 + X + 1 : ℝ[X]).natDegree = 2 := by
      simpa using natDegree_monic_quadratic 1
    have h₂ : (X ^ 2 - X + 1 : ℝ[X]).natDegree = 2 := by
      simpa [← sub_eq_add_neg] using natDegree_monic_quadratic (-1)
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hq with rfl | hq
      · omega
      · rw [Multiset.mem_singleton.1 hq]
        omega
    · simp [f]
      ring
  · have h₁ := natDegree_monic_quadratic √3
    have h₂ : (X ^ 2 - C √3 * X + 1 : ℝ[X]).natDegree = 2 := by
      simpa [← sub_eq_add_neg] using natDegree_monic_quadratic (-√3)
    have hs : (C √3 : ℝ[X]) ^ 2 = 3 := by
      rw [← C_pow, Real.sq_sqrt (by norm_num)]
      rfl
    refine ⟨fun q hq ↦ ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hq with rfl | hq
      · omega
      · rw [Multiset.mem_singleton.1 hq]
        omega
    · simp [g]
      linear_combination X ^ 2 * hs

/-- g(x) は4次式。 -/
theorem natDegree_g : g.natDegree = 4 := by
  unfold g
  compute_degree!

/-- g(x) が1次以上3次以下の整多項式の積の形に表されるならば，g(x) は（2次式）×（2次式）または
（1次式）×（3次式）の形に表される。 -/
theorem exists_mul_of_isProductForm {s : Multiset ℤ[X]} (hs : IsProductForm g s) :
    ∃ p q : ℤ[X], g = p * q ∧
      (p.natDegree = 2 ∧ q.natDegree = 2 ∨ p.natDegree = 1 ∧ q.natDegree = 3) := by
  obtain ⟨hdeg, hprod⟩ := hs
  have hg : g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_g]; norm_num)
  -- g(x) は定数でないので，因数が少なくとも1つある。それを p(x)，残りの積を q(x) とする。
  have hne : s ≠ 0 := by
    rintro rfl
    have h := natDegree_g
    rw [hprod, Multiset.prod_zero, natDegree_one] at h
    norm_num at h
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [Multiset.prod_cons] at hprod
  have hsum : p.natDegree + t.prod.natDegree = 4 := by
    rw [← natDegree_mul (left_ne_zero_of_mul (hprod ▸ hg)) (right_ne_zero_of_mul (hprod ▸ hg)),
      ← hprod, natDegree_g]
  obtain ⟨h₁, h₃⟩ := hdeg p hp
  obtain h | h | h : p.natDegree = 1 ∨ p.natDegree = 2 ∨ p.natDegree = 3 := by omega
  · exact ⟨p, t.prod, hprod, Or.inr ⟨h, by omega⟩⟩
  · exact ⟨p, t.prod, hprod, Or.inl ⟨h, by omega⟩⟩
  · exact ⟨t.prod, p, by rw [hprod, mul_comm], Or.inr ⟨by omega, h⟩⟩

/-- g(x) の因数 p(x) について，方程式 p(x) = 0 の解は方程式 g(x) = 0 の解である。 -/
theorem g_root_of_factor {p q : ℤ[X]} (hg : g = p * q) {z : ℂ}
    (hz : (p.map (Int.castRingHom ℂ)).eval z = 0) : z ^ 4 - z ^ 2 + 1 = 0 := by
  rw [← eval_g, hg, Polynomial.map_mul, eval_mul, hz, zero_mul]

/-- 方程式 g(x) = 0 の解 z は虚数で，z + z̄ = ±√3。 -/
theorem g_root_conj {z : ℂ} (hz : z ^ 4 - z ^ 2 + 1 = 0) :
    z ≠ conj z ∧ (z + conj z = √3 ∨ z + conj z = -√3) := by
  have him : z.im ≠ 0 := by
    rcases (g_root_iff z).1 hz with (rfl | rfl) | (rfl | rfl) <;> simp
  refine ⟨fun h ↦ him (Complex.conj_eq_iff_im.1 h.symm), ?_⟩
  rcases (g_root_iff z).1 hz with (rfl | rfl) | (rfl | rfl)
  · right; rw [Complex.add_conj]; simp; ring
  · right; rw [Complex.add_conj]; simp; ring
  · left; rw [Complex.add_conj]; simp; ring
  · left; rw [Complex.add_conj]; simp; ring

/-- [1] g(x) は（2次の整多項式）×（2次の整多項式）の形に表せない：2次の因数は，g(x) = 0 の解 z を
用いて a(x - z)(x - z̄) = a(x² ± √3 x + 1) と書けるが，a と ±√3 a はともに整数にはならない。 -/
theorem not_two_mul_two {p q : ℤ[X]} (hg : g = p * q) (hp : p.natDegree = 2) : False := by
  -- p(x) = ax² + bx + c（a，b，c は整数，a ≠ 0）
  have hlead : p.coeff 2 ≠ 0 := by
    rw [← hp]
    exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have ha : (p.coeff 2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 hlead
  have hdeg : (p.map (Int.castRingHom ℂ)).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hp]
  have heval (z : ℂ) : (p.map (Int.castRingHom ℂ)).eval z =
      p.coeff 2 * z ^ 2 + p.coeff 1 * z + p.coeff 0 := by
    simpa using NyushiMath.eval_eq_of_natDegree_eq_two hdeg z
  -- p(x) = 0 の解の1つを z とすると，(1) より z̄ も解。
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (Int.castRingHom ℂ))
    (degree_ne_of_natDegree_ne (by rw [hdeg]; norm_num))
  have hz' : (p.map (Int.castRingHom ℂ)).eval (conj z) = 0 := by
    have hmap : (p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) = p.map (Int.castRingHom ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [← hmap] at hz ⊢
    exact part1 _ z hz
  -- 解と係数の関係より -b/a = z + z̄ = ±√3 となり，√3 が無理数であることに反する。
  obtain ⟨hne, hsum⟩ := g_root_conj (g_root_of_factor hg hz)
  have hv := (NyushiMath.vieta_quadratic ha hne ((heval z).symm.trans hz)
    ((heval _).symm.trans hz')).1
  have hirr : Irrational √3 := by simpa using Nat.prime_three.irrational_sqrt
  rcases hsum with h | h
  · refine hirr ⟨-p.coeff 1 / p.coeff 2, ?_⟩
    have h' : (√3 : ℂ) = -p.coeff 1 / p.coeff 2 := h.symm.trans hv
    push_cast
    exact_mod_cast h'.symm
  · refine hirr ⟨p.coeff 1 / p.coeff 2, ?_⟩
    have h' : (√3 : ℂ) = p.coeff 1 / p.coeff 2 := by linear_combination -h.symm.trans hv
    push_cast
    exact_mod_cast h'.symm

/-- [2] g(x) は（1次の整多項式）×（3次の整多項式）の形に表せない：1次の整多項式 ax + b の
解 -b/a は実数だが，g(x) = 0 の解はすべて虚数である。 -/
theorem not_one_mul_three {p q : ℤ[X]} (hg : g = p * q) (hp : p.natDegree = 1) : False := by
  have hlead : p.coeff 1 ≠ 0 := by
    rw [← hp]
    exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have ha : (p.coeff 1 : ℂ) ≠ 0 := Int.cast_ne_zero.2 hlead
  have hz : (p.map (Int.castRingHom ℂ)).eval (-p.coeff 0 / p.coeff 1 : ℂ) = 0 := by
    rw [eval_map, eval₂_eq_sum_range, hp]
    simp [Finset.sum_range_succ, mul_div_cancel₀ _ ha]
  refine (g_root_conj (g_root_of_factor hg hz)).1 ?_
  simp

/-- (4) g(x) は1次以上3次以下の整多項式の積の形に表せない。 -/
theorem part4 : ¬ ∃ s : Multiset ℤ[X], IsProductForm g s := by
  rintro ⟨s, hs⟩
  obtain ⟨p, q, hg, ⟨hp, _⟩ | ⟨hp, _⟩⟩ := exists_mul_of_isProductForm hs
  · exact not_two_mul_two hg hp
  · exact not_one_mul_three hg hp

namespace Alt.Division

/-- (1) 別解（2次式での割り算）：α が虚数のとき，h(x) を実数係数の2次式 (x - α)(x - ᾱ) で割った余りは
0 になる。 -/
theorem part1 (h : ℝ[X]) (α : ℂ) (hα : (h.map (algebraMap ℝ ℂ)).eval α = 0) :
    (h.map (algebraMap ℝ ℂ)).eval (conj α) = 0 := by
  -- α が実数なら ᾱ = α。
  by_cases him : α.im = 0
  · rwa [Complex.conj_eq_iff_im.2 him]
  -- d(x) = (x - α)(x - ᾱ) = x² - 2Re(α)x + |α|² は実多項式。
  set d : ℝ[X] := X ^ 2 + C (-(2 * α.re)) * X + C (α.re ^ 2 + α.im ^ 2) with hd
  have hdeg : d.natDegree = 2 := by rw [hd]; compute_degree!
  have hmonic : d.Monic := by rw [hd]; monicity!
  have hdval (z : ℂ) : (d.map (algebraMap ℝ ℂ)).eval z = (z - α) * (z - conj α) := by
    have h₁ : α + conj α = 2 * α.re := by simpa using Complex.add_conj α
    have h₂ : α * conj α = α.re ^ 2 + α.im ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_apply]
      push_cast
      ring
    simp only [hd, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      eval_add, eval_mul, eval_pow, eval_X, eval_C, Complex.coe_algebraMap]
    push_cast
    linear_combination z * h₁ - h₂
  -- h(x) = (ax + b) + d(x)Q(x)（a，b は実数）とおける。
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, h %ₘ d = C a * X + C b :=
    exists_eq_X_add_C_of_natDegree_le_one (by
      have := natDegree_modByMonic_lt h hmonic (by rintro h1; simp [h1] at hdeg)
      omega)
  have hval (z : ℂ) : (h.map (algebraMap ℝ ℂ)).eval z =
      a * z + b + (z - α) * (z - conj α) * ((h /ₘ d).map (algebraMap ℝ ℂ)).eval z := by
    conv_lhs => rw [← modByMonic_add_div h d, hab]
    rw [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hdval]
    simp
  -- x = α を代入すると aα + b = 0。α は虚数なので a = b = 0。
  have h0 : (a : ℂ) * α + b = 0 := by simpa [hval] using hα
  have ha : a = 0 := by simpa [him] using congrArg Complex.im h0
  have hb : b = 0 := by simpa [ha] using h0
  simp [hval, ha, hb]

end Alt.Division

namespace Alt.RootsOfUnity

/-- 1 の原始 6 乗根 cos(π/3) + i sin(π/3) = (1 + √3 i)/2。 -/
theorem isPrimitiveRoot_six : IsPrimitiveRoot ((1 + √3 * Complex.I) / 2 : ℂ) 6 := by
  have h := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  have he : (2 * Real.pi * Complex.I / (6 : ℕ) : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at h
  convert h using 1
  push_cast
  ring

/-- z⁴ + z² + 1 = 0 の解：(z² - 1)(z⁴ + z² + 1) = z⁶ - 1 より，1 の 6 乗根のうち ±1 以外の4つ。 -/
theorem f_root_iff (z : ℂ) : z ^ 4 + z ^ 2 + 1 = 0 ↔
    z = (-1 + √3 * Complex.I) / 2 ∨ z = (-1 - √3 * Complex.I) / 2 ∨
      z = (1 + √3 * Complex.I) / 2 ∨ z = (1 - √3 * Complex.I) / 2 := by
  have hs : (√3 * Complex.I : ℂ) ^ 2 = -3 := by
    rw [mul_pow, sqrt_three_sq, Complex.I_sq]
    norm_num
  -- ω = (1 + √3 i)/2 の累乗 1，ω，ω²，ω³，ω⁴，ω⁵ の値。
  set ω : ℂ := (1 + √3 * Complex.I) / 2 with hω
  have h2 : ω ^ 2 = (-1 + √3 * Complex.I) / 2 := by rw [hω]; linear_combination hs / 4
  have h3 : ω ^ 3 = -1 := by rw [pow_succ, h2, hω]; linear_combination hs / 4
  have h4 : ω ^ 4 = (-1 - √3 * Complex.I) / 2 := by rw [pow_succ, h3, hω]; ring
  have h5 : ω ^ 5 = (1 - √3 * Complex.I) / 2 := by
    rw [show ω ^ 5 = ω ^ 3 * ω ^ 2 by ring, h3, h2]
    ring
  have hprod := NyushiMath.pow_sub_one_eq_prod (by norm_num) isPrimitiveRoot_six z
  rw [← hω] at hprod
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, h2, h3, h4,
    h5] at hprod
  constructor
  · intro hz
    -- z = ±1 は z⁴ + z² + 1 = 3 となるので解でない。
    have h1 : z - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hz
      norm_num at hz
    have h1' : z - -1 ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hz
      norm_num at hz
    have h6 : z ^ 6 - 1 = 0 := by linear_combination (z ^ 2 - 1) * hz
    rw [hprod] at h6
    simp only [mul_eq_zero, h1, h1', sub_eq_zero (b := ω), false_or, or_false] at h6
    simp only [sub_eq_zero] at h6
    tauto
  · intro hz
    -- 4つの値は 1 の 6 乗根で z² ≠ 1 なので，z⁶ - 1 = (z² - 1)(z⁴ + z² + 1) = 0 より解である。
    have h6 : (z ^ 2 - 1) * (z ^ 4 + z ^ 2 + 1) = 0 := by
      rw [show (z ^ 2 - 1) * (z ^ 4 + z ^ 2 + 1) = z ^ 6 - 1 by ring, hprod]
      rcases hz with h | h | h | h <;> simp [h]
    refine (mul_eq_zero.1 h6).resolve_left fun h ↦ ?_
    have hprim := isPrimitiveRoot_six
    rw [← hω] at hprim
    have hne (k : ℕ) (hk : ¬ 6 ∣ k * 2) : (ω ^ k) ^ 2 - 1 ≠ 0 := by
      rw [← pow_mul, sub_ne_zero]
      exact fun h' ↦ hk ((hprim.pow_eq_one_iff_dvd _).1 h')
    rcases hz with rfl | rfl | rfl | rfl
    · exact hne 2 (by norm_num) (by rw [h2]; exact h)
    · exact hne 4 (by norm_num) (by rw [h4]; exact h)
    · exact hne 1 (by norm_num) (by rw [pow_one]; exact h)
    · exact hne 5 (by norm_num) (by rw [h5]; exact h)

/-- (2) 別解（1 の 6 乗根）：f(z) = 0 の解は 1 の 6 乗根のうち ±1 以外の4つで，g(z) = f(iz) より
g(z) = 0 の解は f の解を i で割ったものである。 -/
theorem part2 :
    {z : ℂ | (f.map (Int.castRingHom ℂ)).eval z = 0} =
        {(-1 + √3 * Complex.I) / 2, (-1 - √3 * Complex.I) / 2,
          (1 + √3 * Complex.I) / 2, (1 - √3 * Complex.I) / 2} ∧
      {z : ℂ | (g.map (Int.castRingHom ℂ)).eval z = 0} =
        {(-√3 + Complex.I) / 2, (-√3 - Complex.I) / 2,
          (√3 + Complex.I) / 2, (√3 - Complex.I) / 2} := by
  constructor
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eval_f, f_root_iff]
  · ext z
    have hI := Complex.I_sq
    -- iz = w ⇔ z = -iw
    have hdiv (w v : ℂ) (h : v = -Complex.I * w) : Complex.I * z = w ↔ z = v := by
      rw [h]
      constructor
      · rintro rfl
        linear_combination z * hI
      · rintro rfl
        linear_combination -w * hI
    have hgf : z ^ 4 - z ^ 2 + 1 = (Complex.I * z) ^ 4 + (Complex.I * z) ^ 2 + 1 := by
      linear_combination (-(z ^ 4) * (Complex.I ^ 2 - 1) - z ^ 2) * hI
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eval_g]
    rw [hgf, f_root_iff,
      hdiv _ ((√3 + Complex.I) / 2) (by linear_combination √3 / 2 * hI),
      hdiv _ ((-√3 + Complex.I) / 2) (by linear_combination -√3 / 2 * hI),
      hdiv _ ((√3 - Complex.I) / 2) (by linear_combination √3 / 2 * hI),
      hdiv _ ((-√3 - Complex.I) / 2) (by linear_combination -√3 / 2 * hI)]
    tauto

end Alt.RootsOfUnity

namespace Alt.Coefficients

/-- g(x) は（2次の整多項式）×（2次の整多項式）の形に表せない：
g(x) = (ax² + bx + c)(dx² + ex + k) の係数を比べる。 -/
theorem not_two_mul_two {p q : ℤ[X]} (hg : g = p * q) (hp : p.natDegree = 2)
    (hq : q.natDegree = 2) : False := by
  have hid (x : ℤ) : x ^ 4 - x ^ 2 + 1 = (p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0) *
      (q.coeff 2 * x ^ 2 + q.coeff 1 * x + q.coeff 0) := by
    rw [← NyushiMath.eval_eq_of_natDegree_eq_two hp, ← NyushiMath.eval_eq_of_natDegree_eq_two hq,
      ← eval_mul, ← hg]
    simp [g]
  generalize p.coeff 2 = a, p.coeff 1 = b, p.coeff 0 = c, q.coeff 2 = d, q.coeff 1 = e,
    q.coeff 0 = k at hid
  -- 係数の比較：ad = 1，ae + bd = 0，ak + be + cd = -1，bk + ce = 0，ck = 1
  have h0 := hid 0
  have h1 := hid 1
  have h2 := hid (-1)
  have h3 := hid 2
  have h4 := hid (-2)
  have had : a * d = 1 := by linarith
  have hck : c * k = 1 := by linarith
  have h₃ : a * e + b * d = 0 := by linarith
  have h₂ : a * k + b * e + c * d = -1 := by linarith
  -- (a, d) = ±(1, 1)，(c, k) = ±(1, 1) で，e = -b。b² = 3 または b² = -1 となり矛盾。
  have hsq : b ^ 2 = 3 ∨ b ^ 2 = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain rfl : e = -b := by linarith
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  rcases hsq with h | h
  · have hb₁ : b < 2 := by nlinarith
    have hb₂ : -2 < b := by nlinarith
    interval_cases b <;> norm_num at h
  · nlinarith [sq_nonneg b]

/-- g(x) は（1次の整多項式）×（3次の整多項式）の形に表せない：最高次の係数と定数項の比較から
1次の因数は ±(x ± 1) に限られるが，g(1) = g(-1) = 1 ≠ 0。 -/
theorem not_one_mul_three {p q : ℤ[X]} (hg : g = p * q) (hp : p.natDegree = 1)
    (hq : q.natDegree = 3) : False := by
  have hpval (x : ℤ) : p.eval x = p.coeff 1 * x + p.coeff 0 := by
    rw [eval_eq_sum_range, hp]
    simp [Finset.sum_range_succ, add_comm]
  have hval (x : ℤ) : x ^ 4 - x ^ 2 + 1 = p.eval x * q.eval x := by
    rw [← eval_mul, ← hg]
    simp [g]
  -- 最高次の係数の積は 1，定数項の積は 1。
  have hlead : p.coeff 1 * q.coeff 3 = 1 := by
    have h : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hg, leadingCoeff, natDegree_g]
      simp [g, coeff_X_pow, coeff_one]
    rwa [leadingCoeff, leadingCoeff, hp, hq] at h
  have hconst : p.coeff 0 * q.eval 0 = 1 := by
    have h := hval 0
    rw [hpval] at h
    linarith
  have h₁ := hval 1
  have h₂ := hval (-1)
  rw [hpval] at h₁ h₂
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hlead with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hconst with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
    rw [ha, hb] at h₁ h₂
  · norm_num at h₂
  · norm_num at h₁
  · norm_num at h₁
  · norm_num at h₂

/-- (4) 別解（係数比較）：（2次式）×（2次式）は整数の係数を比べると b² = 3 または b² = -1 となり，
（1次式）×（3次式）は x = ±1 が解になって，いずれも矛盾する。 -/
theorem part4 : ¬ ∃ s : Multiset ℤ[X], IsProductForm g s := by
  rintro ⟨s, hs⟩
  obtain ⟨p, q, hg, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩ := exists_mul_of_isProductForm hs
  · exact not_two_mul_two hg hp hq
  · exact not_one_mul_three hg hp hq

end Alt.Coefficients

namespace Alt.Cyclotomic

/-- g(x) は円分多項式 Φ₁₂(x) に等しい（Φ₁₂(x) = Φ₆(x²)，Φ₆(x) = x² - x + 1）。 -/
theorem g_eq_cyclotomic : g = cyclotomic 12 ℤ := by
  rw [show 12 = 6 * 2 from rfl, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by norm_num) ℤ,
    cyclotomic_six]
  simp [g]
  ring

/-- (4) 別解（円分多項式）：g(x) = Φ₁₂(x) は整数係数で既約なので，1次以上3次以下の整多項式の積には
分解しない。 -/
theorem part4 : ¬ ∃ s : Multiset ℤ[X], IsProductForm g s := by
  rintro ⟨s, hs⟩
  obtain ⟨p, q, hg, hdeg⟩ := exists_mul_of_isProductForm hs
  have hirr : Irreducible g := g_eq_cyclotomic ▸ cyclotomic.irreducible (by norm_num)
  rcases hirr.isUnit_or_isUnit hg with h | h
  · have := natDegree_eq_zero_of_isUnit h
    omega
  · have := natDegree_eq_zero_of_isUnit h
    omega

end Alt.Cyclotomic

end NyushiMath.ShigaMed.Y2025.Medicine.Problem04
