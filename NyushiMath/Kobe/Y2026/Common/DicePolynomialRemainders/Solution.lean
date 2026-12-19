module

public import Mathlib

/-!
# さいころで定めた多項式の余り（神戸大学 2026年度入試 理系 第1問 (1)(2)・文系 第2問 (1)(2)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Common/DicePolynomialRemainders/README.md)

さいころ 1 個を 3 回続けて投げた結果は，出た目の組 (a, b, c) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
多項式は実数係数の多項式 `ℝ[X]` とし，余りは Mathlib のモニック多項式による割り算の余り `%ₘ`
で表す（g(x) はモニックなので，これは f = gq + r，deg r < deg g を満たす r。
`f_eq_g_mul_add_r` を参照）。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders

open Polynomial

/-- さいころ 1 個を 3 回続けて投げたときの目の組 (a, b, c) の全体：a, b, c はそれぞれ 1 以上
6 以下の整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b, c) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- 多項式 f(x) = 2x³ + ax² + 3x + b。 -/
noncomputable def f (a b : ℕ) : ℝ[X] := 2 * X ^ 3 + C (a : ℝ) * X ^ 2 + 3 * X + C (b : ℝ)

/-- 多項式 g(x) = x² + cx + 1。 -/
noncomputable def g (c : ℕ) : ℝ[X] := X ^ 2 + C (c : ℝ) * X + 1

/-- f(x) を g(x) で割ったときの余り r(x)。 -/
noncomputable def r (a b c : ℕ) : ℝ[X] := f a b %ₘ g c

/-- g(x) = x² + cx + 1 は最高次の係数が 1 の多項式（モニック）。 -/
theorem monic_g (c : ℕ) : (g c).Monic := by
  unfold g
  monicity!

/-- r(x) は f(x) を g(x) で割った余り：商を q(x) とすると f = gq + r で，r の次数は g の次数
より小さい。 -/
theorem f_eq_g_mul_add_r (a b c : ℕ) :
    f a b = g c * (f a b /ₘ g c) + r a b c ∧ (r a b c).degree < (g c).degree :=
  ⟨by rw [r, add_comm]; exact (modByMonic_add_div (f a b) (g c)).symm,
    degree_modByMonic_lt _ (monic_g c)⟩

/-- 割り算の実行：f(x) = g(x)(2x + a - 2c) + (1 - ac + 2c²)x + b - a + 2c。 -/
theorem f_eq (a b c : ℕ) :
    f a b = g c * (2 * X + C ((a : ℝ) - 2 * c)) +
      (C (1 - (a : ℝ) * c + 2 * c ^ 2) * X + C ((b : ℝ) - a + 2 * c)) := by
  unfold f g
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- 余りは r(x) = (1 - ac + 2c²)x + b - a + 2c。 -/
theorem r_eq (a b c : ℕ) :
    r a b c = C (1 - (a : ℝ) * c + 2 * c ^ 2) * X + C ((b : ℝ) - a + 2 * c) := by
  have hg : (g c).degree = 2 := by unfold g; compute_degree!
  refine (div_modByMonic_unique (2 * X + C ((a : ℝ) - 2 * c)) _ (monic_g c) ⟨?_, ?_⟩).2
  · rw [f_eq]; ring
  · rw [hg]
    exact (degree_linear_le).trans_lt (by norm_num)

/-- 1次以下の多項式 px + q が 0 であるのは，p = 0 かつ q = 0 のとき。 -/
theorem linear_eq_zero_iff (p q : ℝ) : C p * X + C q = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun P : ℝ[X] ↦ P.coeff 1) h
    have h0 := congrArg (fun P : ℝ[X] ↦ P.coeff 0) h
    exact ⟨by simpa using h1, by simpa using h0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- 1次以下の多項式 px + q が 0 でなく次数が 0 であるのは，p = 0 かつ q ≠ 0 のとき。 -/
theorem linear_ne_zero_and_natDegree_eq_zero_iff (p q : ℝ) :
    (C p * X + C q ≠ 0 ∧ (C p * X + C q).natDegree = 0) ↔ p = 0 ∧ q ≠ 0 := by
  rw [Ne, linear_eq_zero_iff]
  by_cases hp : p = 0
  · subst hp
    simp
  · rw [natDegree_linear hp]
    simp [hp]

/-- a, c が 0 以上の整数のとき，1 - ac + 2c² = 0，すなわち c(a - 2c) = 1 となるのは
c = 1，a = 3 のときに限る。 -/
theorem one_sub_mul_add_two_mul_sq_eq_zero_iff (a c : ℕ) :
    1 - (a : ℝ) * c + 2 * c ^ 2 = 0 ↔ c = 1 ∧ a = 3 := by
  constructor
  · intro h
    -- c(a - 2c) = 1
    have h' : (c : ℤ) * (a - 2 * c) = 1 := by
      have : (((c : ℤ) * (a - 2 * c) : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    -- c は 1 の約数で 0 以上だから c = 1，よって a - 2c = 1
    have hc : (c : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg c) h'
    rw [hc] at h'
    omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- r(x) = 0 となるのは (a, b, c) = (3, 1, 1) のときに限る。 -/
theorem r_eq_zero_iff (a b c : ℕ) : r a b c = 0 ↔ a = 3 ∧ b = 1 ∧ c = 1 := by
  rw [r_eq, linear_eq_zero_iff, one_sub_mul_add_two_mul_sq_eq_zero_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    refine ⟨rfl, ?_, rfl⟩
    have : (b : ℝ) = 1 := by push_cast at h; linarith
    exact_mod_cast this
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- r(x) が 0 でなく次数が 0 となるのは，a = 3，c = 1，b ≠ 1 のときに限る。 -/
theorem r_ne_zero_and_natDegree_eq_zero_iff (a b c : ℕ) :
    (r a b c ≠ 0 ∧ (r a b c).natDegree = 0) ↔ a = 3 ∧ b ≠ 1 ∧ c = 1 := by
  rw [r_eq, linear_ne_zero_and_natDegree_eq_zero_iff, one_sub_mul_add_two_mul_sq_eq_zero_iff]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    refine ⟨rfl, fun hb ↦ h ?_, rfl⟩
    subst hb
    norm_num
  · rintro ⟨rfl, hb, rfl⟩
    refine ⟨⟨rfl, rfl⟩, fun h ↦ hb ?_⟩
    have : (b : ℝ) = 1 := by push_cast at h; linarith
    exact_mod_cast this

/-- (1) r(x) が 0 である確率は 1/216。 -/
theorem part1 : prob (fun (a, b, c) ↦ r a b c = 0) = 1 / 216 := by
  -- r(x) = 0 となる目の組は (3, 1, 1) の 1 通り
  have h : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | r t.1 t.2.1 t.2.2 = 0} = {(3, 1, 1)} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, r_eq_zero_iff]
    constructor
    · exact fun h ↦ h.2
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨by decide, rfl, rfl, rfl⟩
  rw [prob, h, Set.ncard_singleton]
  norm_num

/-- (2) r(x) が 0 でなく，かつ，r(x) の次数が 0 である確率は 5/216。 -/
theorem part2 : prob (fun (a, b, c) ↦ r a b c ≠ 0 ∧ (r a b c).natDegree = 0) = 5 / 216 := by
  -- 条件を満たす目の組は (3, b, 1)（b = 2, 3, 4, 5, 6）の 5 通り
  have h : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      r t.1 t.2.1 t.2.2 ≠ 0 ∧ (r t.1 t.2.1 t.2.2).natDegree = 0} =
      ↑({(3, 2, 1), (3, 3, 1), (3, 4, 1), (3, 5, 1), (3, 6, 1)} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, r_ne_zero_and_natDegree_eq_zero_iff, outcomes, Finset.coe_product,
      Finset.coe_Icc, Set.mem_prod, Set.mem_Icc, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [prob, h, Set.ncard_coe_finset]
  norm_num

end NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders
