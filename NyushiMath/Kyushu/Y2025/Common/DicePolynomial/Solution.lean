module

public import Mathlib

/-!
# さいころの出目で定まる整式（九州大学 2025年度入試 理系 第5問・文系 第4問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Common/DicePolynomial/README.md)

さいころ 1 個を 3 回続けて投げた結果は，出た目の組 (a, b, c) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Common.DicePolynomial

/-- さいころ 1 個を 3 回続けて投げたときの目の組 (a, b, c) の全体：a, b, c はそれぞれ 1 以上
6 以下の整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b, c) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- 整式 f(x) = (x² - ax + b)(x - c)（x は実数）。 -/
def f (a b c : ℕ) (x : ℝ) : ℝ := (x ^ 2 - a * x + b) * (x - c)

/-! ### (1) -/

/-- f(x) = 0 となるのは x = c または x² - ax + b = 0 のとき。 -/
theorem f_eq_zero_iff (a b c : ℕ) (x : ℝ) :
    f a b c x = 0 ↔ x = c ∨ x ^ 2 - a * x + b = 0 := by
  unfold f
  rw [mul_eq_zero, sub_eq_zero (a := x), or_comm]

/-- 判別式 a² - 4b が負なら，x² - ax + b = 0 は実数解をもたない。 -/
theorem quad_ne_zero_of_lt {a b : ℕ} (h : a ^ 2 < 4 * b) (x : ℝ) :
    x ^ 2 - a * x + b ≠ 0 := by
  have h' : (a : ℝ) ^ 2 < 4 * b := by exact_mod_cast h
  intro h0
  nlinarith [sq_nonneg (x - a / 2)]

/-- 判別式 a² - 4b が 0 なら，x² - ax + b = 0 の実数解は重解 x = a/2 だけ。 -/
theorem quad_eq_zero_iff_of_eq {a b : ℕ} (h : a ^ 2 = 4 * b) (x : ℝ) :
    x ^ 2 - a * x + b = 0 ↔ x = a / 2 := by
  have h' : (a : ℝ) ^ 2 = 4 * b := by exact_mod_cast h
  have : x ^ 2 - a * x + b = (x - a / 2) ^ 2 := by linear_combination -h' / 4
  rw [this, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- 判別式 a² - 4b が正なら，x² - ax + b = 0 は異なる 2 つの実数解をもつ。 -/
theorem exists_two_roots_of_gt {a b : ℕ} (h : 4 * b < a ^ 2) :
    ∃ r s : ℝ, r ≠ s ∧ r ^ 2 - a * r + b = 0 ∧ s ^ 2 - a * s + b = 0 := by
  have hD : (0 : ℝ) < a ^ 2 - 4 * b := by
    have : ((4 * b : ℕ) : ℝ) < (a ^ 2 : ℕ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hd : 0 < Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_pos.2 hD
  have hd2 : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hD.le
  refine ⟨(a + Real.sqrt (a ^ 2 - 4 * b)) / 2, (a - Real.sqrt (a ^ 2 - 4 * b)) / 2, ?_, ?_, ?_⟩
  · intro h0
    linarith
  · linear_combination hd2 / 4
  · linear_combination hd2 / 4

/-- f(x) = 0 をみたす実数 x がちょうど 1 個であるのは，x² - ax + b = 0 が実数解をもたない
（a² < 4b）か，重解 x = a/2 が c に等しい（a² = 4b かつ a = 2c）ときである。 -/
theorem ncard_eq_one_iff (a b c : ℕ) :
    {x : ℝ | f a b c x = 0}.ncard = 1 ↔ a ^ 2 < 4 * b ∨ (a ^ 2 = 4 * b ∧ a = 2 * c) := by
  rcases lt_trichotomy (a ^ 2) (4 * b) with h | h | h
  · have hS : {x : ℝ | f a b c x = 0} = {(c : ℝ)} := by
      ext x
      simp [f_eq_zero_iff, quad_ne_zero_of_lt h x]
    simp [hS, h]
  · have hS : {x : ℝ | f a b c x = 0} = {(c : ℝ), (a : ℝ) / 2} := by
      ext x
      simp [f_eq_zero_iff, quad_eq_zero_iff_of_eq h x]
    rw [hS]
    simp only [h, lt_irrefl, true_and, false_or]
    constructor
    · intro h1
      by_contra hne
      have hca : (c : ℝ) ≠ a / 2 := by
        intro h2
        apply hne
        have : (a : ℝ) = 2 * c := by linarith
        exact_mod_cast this
      rw [Set.ncard_pair hca] at h1
      exact absurd h1 (by norm_num)
    · intro h1
      have : (a : ℝ) / 2 = c := by
        rw [h1]
        push_cast
        ring
      rw [this, Set.pair_eq_singleton, Set.ncard_singleton]
  · obtain ⟨r, s, hrs, hr, hs⟩ := exists_two_roots_of_gt h
    have hn : ¬ (a ^ 2 < 4 * b ∨ (a ^ 2 = 4 * b ∧ a = 2 * c)) := by
      rintro (h' | ⟨h', -⟩)
      · exact lt_asymm h h'
      · exact h.ne' h'
    simp only [hn, iff_false]
    intro h1
    obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp h1
    have hr' : r ∈ {x : ℝ | f a b c x = 0} := (f_eq_zero_iff a b c r).2 (Or.inr hr)
    have hs' : s ∈ {x : ℝ | f a b c x = 0} := (f_eq_zero_iff a b c s).2 (Or.inr hs)
    rw [hx₀] at hr' hs'
    exact hrs (hr'.trans hs'.symm)

/-- 1 ≤ a, b ≤ 6 のうち a² < 4b をみたす (a, b) は 17 組（a = 1, 2, 3, 4 に対して b はそれぞれ
6, 5, 4, 2 通り）。 -/
theorem card_discrim_neg :
    ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ ↦ p.1 ^ 2 < 4 * p.2)).card = 17 := by
  decide

/-- a² < 4b をみたす目の組は 17 × 6 = 102 通り（c は任意）。 -/
theorem ncard_discrim_neg :
    {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 < 4 * t.2.1}.ncard = 102 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 < 4 * t.2.1} =
      ↑((((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ ↦ p.1 ^ 2 < 4 * p.2)) ×ˢ
        Finset.Icc 1 6).map (Equiv.prodAssoc ℕ ℕ ℕ).toEmbedding) := by
    ext ⟨a, b, c⟩
    simp [outcomes]
    tauto
  rw [hS, Set.ncard_coe_finset, Finset.card_map, Finset.card_product, card_discrim_neg]
  rfl

/-- 1 ≤ a, b, c ≤ 6 のうち a² = 4b かつ a = 2c をみたすのは (a, b, c) = (2, 1, 1), (4, 4, 2)。 -/
theorem double_root_iff {a b c : ℕ} (hb : b ∈ Finset.Icc 1 6) (hc : c ∈ Finset.Icc 1 6) :
    (a ^ 2 = 4 * b ∧ a = 2 * c) ↔ (a, b, c) = (2, 1, 1) ∨ (a, b, c) = (4, 4, 2) := by
  rw [Finset.mem_Icc] at hb hc
  obtain ⟨hc₁, hc₂⟩ := hc
  constructor
  · rintro ⟨h, rfl⟩
    have hb' : b = c ^ 2 := by nlinarith
    subst hb'
    have : c ≤ 2 := by nlinarith
    interval_cases c <;> simp
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num

/-- a² = 4b かつ a = 2c をみたす目の組は 2 通り。 -/
theorem ncard_double_root :
    {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 = 4 * t.2.1 ∧ t.1 = 2 * t.2.2}.ncard = 2 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 = 4 * t.2.1 ∧ t.1 = 2 * t.2.2} =
      {(2, 1, 1), (4, 4, 2)} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, outcomes, Finset.mem_product, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, hb, hc⟩, h⟩
      exact (double_root_iff hb hc).1 h
    · intro h
      have h' := h
      rcases h' with h' | h' <;> simp only [Prod.mk.injEq] at h' <;>
        obtain ⟨rfl, rfl, rfl⟩ := h' <;> simp
  rw [hS, Set.ncard_pair (by simp)]

/-- (1) f(x) = 0 をみたす実数 x の個数が 1 個である確率は 13/27。 -/
theorem part1 : prob (fun (a, b, c) ↦ {x : ℝ | f a b c x = 0}.ncard = 1) = 13 / 27 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      (fun (a, b, c) ↦ {x : ℝ | f a b c x = 0}.ncard = 1) t} =
      {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 < 4 * t.2.1} ∪
        {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 = 4 * t.2.1 ∧ t.1 = 2 * t.2.2} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, ncard_eq_one_iff]
    tauto
  have hdisj : Disjoint {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 < 4 * t.2.1}
      {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | t.1 ^ 2 = 4 * t.2.1 ∧ t.1 = 2 * t.2.2} := by
    rw [Set.disjoint_left]
    rintro t ⟨-, h₁⟩ ⟨-, h₂, -⟩
    exact h₁.ne h₂
  unfold prob
  rw [hS, Set.ncard_union_eq hdisj (outcomes.finite_toSet.subset (fun _ h ↦ h.1))
    (outcomes.finite_toSet.subset (fun _ h ↦ h.1)), ncard_discrim_neg, ncard_double_root]
  norm_num

/-! ### (2) -/

/-- 自然数 n について，n² - an + b = 0（実数の等式）は n² + b = an（自然数の等式）と同値。 -/
theorem nat_quad_eq_zero_iff (a b n : ℕ) : (n : ℝ) ^ 2 - a * n + b = 0 ↔ n ^ 2 + b = a * n := by
  constructor
  · intro h
    have : ((n ^ 2 + b : ℕ) : ℝ) = (a * n : ℕ) := by
      push_cast
      linarith
    exact_mod_cast this
  · intro h
    have : ((n ^ 2 + b : ℕ) : ℝ) = (a * n : ℕ) := by rw [h]
    push_cast at this
    linarith

/-- 解と係数の関係：異なる自然数 p, q がともに x² - ax + b = 0 の解なら，a = p + q，b = pq。 -/
theorem vieta {a b p q : ℕ} (hpq : p ≠ q) (hp : p ^ 2 + b = a * p) (hq : q ^ 2 + b = a * q) :
    a = p + q ∧ b = p * q := by
  have hp' : (p : ℤ) ^ 2 + b = a * p := by exact_mod_cast hp
  have hq' : (q : ℤ) ^ 2 + b = a * q := by exact_mod_cast hq
  have ha : (a : ℤ) = p + q := by
    have hne : (p : ℤ) - q ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpq)
    apply mul_left_cancel₀ hne
    linear_combination hq' - hp'
  have hb : (b : ℤ) = p * q := by linear_combination hp' + p * ha
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- x² - (p + q)x + pq = (x - p)(x - q) より，自然数 n が x² - (p + q)x + pq = 0 の解であるのは
n = p または n = q のとき。 -/
theorem quad_eq_zero_iff_of_vieta (p q n : ℕ) :
    n ^ 2 + p * q = (p + q) * n ↔ n = p ∨ n = q := by
  have : n ^ 2 + p * q = (p + q) * n ↔ ((n : ℤ) - p) * (n - q) = 0 := by
    constructor
    · intro h
      have h' : ((n ^ 2 + p * q : ℕ) : ℤ) = ((p + q) * n : ℕ) := by rw [h]
      push_cast at h'
      linear_combination h'
    · intro h
      have h' : ((n ^ 2 + p * q : ℕ) : ℤ) = ((p + q) * n : ℕ) := by
        push_cast
        linear_combination h
      exact_mod_cast h'
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_cast

/-- f(x) = 0 をみたす自然数 x がちょうど 3 個であるのは，x² - ax + b = 0 が c と異なる 2 つの
自然数解 p < q をもつ（a = p + q，b = pq）ときである。 -/
theorem ncard_eq_three_iff {a b c : ℕ} (hc : 1 ≤ c) :
    {n : ℕ | 1 ≤ n ∧ f a b c n = 0}.ncard = 3 ↔
      ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ a = p + q ∧ b = p * q ∧ c ≠ p ∧ c ≠ q := by
  have hmem : ∀ n : ℕ, n ∈ {n : ℕ | 1 ≤ n ∧ f a b c n = 0} ↔
      1 ≤ n ∧ (n = c ∨ n ^ 2 + b = a * n) := by
    intro n
    simp only [Set.mem_ofPred_eq, f_eq_zero_iff, Nat.cast_inj, nat_quad_eq_zero_iff]
  -- c と異なる 2 つの自然数解から p < q をとる
  have key : ∀ u v : ℕ, u ≠ v → u ∈ {n : ℕ | 1 ≤ n ∧ f a b c n = 0} →
      v ∈ {n : ℕ | 1 ≤ n ∧ f a b c n = 0} → c ≠ u → c ≠ v →
      ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ a = p + q ∧ b = p * q ∧ c ≠ p ∧ c ≠ q := by
    intro u v huv hu hv hcu hcv
    obtain ⟨hu₁, hu₂⟩ := (hmem u).1 hu
    obtain ⟨hv₁, hv₂⟩ := (hmem v).1 hv
    have hu₃ : u ^ 2 + b = a * u := hu₂.resolve_left (Ne.symm hcu)
    have hv₃ : v ^ 2 + b = a * v := hv₂.resolve_left (Ne.symm hcv)
    obtain ⟨ha, hb⟩ := vieta huv hu₃ hv₃
    rcases huv.lt_or_gt with h | h
    · exact ⟨u, v, hu₁, h, ha, hb, hcu, hcv⟩
    · exact ⟨v, u, hv₁, h, by rw [ha, add_comm], by rw [hb, mul_comm], hcv, hcu⟩
  constructor
  · intro h
    obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Set.ncard_eq_three.mp h
    have hcS : c ∈ {n : ℕ | 1 ≤ n ∧ f a b c n = 0} := (hmem c).2 ⟨hc, Or.inl rfl⟩
    have hx : x ∈ {n : ℕ | 1 ≤ n ∧ f a b c n = 0} := by rw [hS]; simp
    have hy : y ∈ {n : ℕ | 1 ≤ n ∧ f a b c n = 0} := by rw [hS]; simp
    have hz : z ∈ {n : ℕ | 1 ≤ n ∧ f a b c n = 0} := by rw [hS]; simp
    rw [hS] at hcS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcS
    rcases hcS with rfl | rfl | rfl
    · exact key y z hyz hy hz hxy hxz
    · exact key x z hxz hx hz (Ne.symm hxy) hyz
    · exact key x y hxy hx hy (Ne.symm hxz) (Ne.symm hyz)
  · rintro ⟨p, q, hp, hpq, rfl, rfl, hcp, hcq⟩
    have hS : {n : ℕ | 1 ≤ n ∧ f (p + q) (p * q) c n = 0} = {p, q, c} := by
      ext n
      rw [hmem, quad_eq_zero_iff_of_vieta]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, h | h | h⟩ <;> simp [h]
      · rintro (rfl | rfl | rfl)
        · exact ⟨hp, Or.inr (Or.inl rfl)⟩
        · exact ⟨by omega, Or.inr (Or.inr rfl)⟩
        · exact ⟨hc, Or.inl rfl⟩
    rw [hS, Set.ncard_eq_three]
    exact ⟨p, q, c, hpq.ne, Ne.symm hcp, Ne.symm hcq, rfl⟩

/-- 1 ≤ p < q，p + q ≤ 6，pq ≤ 6 をみたす自然数の組 (p, q) は (1, 2), (1, 3), (1, 4), (1, 5),
(2, 3) の 5 組。 -/
theorem pairs_of_le_six {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (ha : p + q ≤ 6) (hb : p * q ≤ 6) :
    (p, q) = (1, 2) ∨ (p, q) = (1, 3) ∨ (p, q) = (1, 4) ∨ (p, q) = (1, 5) ∨ (p, q) = (2, 3) := by
  have hp' : p ≤ 2 := by omega
  have hq' : q ≤ 5 := by omega
  interval_cases p <;> interval_cases q <;> simp_all

/-- (2) の条件をみたす目の組は，(p, q) の 5 組それぞれについて c が p, q 以外の 4 通りで，
5 × 4 = 20 通り。 -/
theorem ncard_part2 :
    {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ t.1 = p + q ∧ t.2.1 = p * q ∧ t.2.2 ≠ p ∧ t.2.2 ≠ q}.ncard =
      20 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ t.1 = p + q ∧ t.2.1 = p * q ∧ t.2.2 ≠ p ∧ t.2.2 ≠ q} =
      ↑({3} ×ˢ {2} ×ˢ {3, 4, 5, 6} ∪ {4} ×ˢ {3} ×ˢ {2, 4, 5, 6} ∪ {5} ×ˢ {4} ×ˢ {2, 3, 5, 6} ∪
        {6} ×ˢ {5} ×ˢ {2, 3, 4, 6} ∪ ({5} ×ˢ {6} ×ˢ {1, 4, 5, 6} : Finset (ℕ × ℕ × ℕ))) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe, outcomes,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, ⟨hc₁, hc₂⟩⟩, p, q, hp, hpq, rfl, rfl, hcp, hcq⟩
      rcases pairs_of_le_six hp hpq ha₂ hb₂ with h | h | h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> omega
    · rintro ((((⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩) | ⟨rfl, rfl, hc⟩) | ⟨rfl, rfl, hc⟩) |
        ⟨rfl, rfl, hc⟩)
      · exact ⟨by omega, 1, 2, by omega⟩
      · exact ⟨by omega, 1, 3, by omega⟩
      · exact ⟨by omega, 1, 4, by omega⟩
      · exact ⟨by omega, 1, 5, by omega⟩
      · exact ⟨by omega, 2, 3, by omega⟩
  rw [hS, Set.ncard_coe_finset]
  -- (a, b) の異なる 5 つの部分に分けて数える
  repeat rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left])]
  simp

/-- (2) f(x) = 0 をみたす自然数 x の個数が 3 個である確率は 5/54。 -/
theorem part2 : prob (fun (a, b, c) ↦ {n : ℕ | 1 ≤ n ∧ f a b c n = 0}.ncard = 3) = 5 / 54 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      (fun (a, b, c) ↦ {n : ℕ | 1 ≤ n ∧ f a b c n = 0}.ncard = 3) t} =
      {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
        ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ t.1 = p + q ∧ t.2.1 = p * q ∧ t.2.2 ≠ p ∧ t.2.2 ≠ q} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, and_congr_right_iff]
    intro ht
    simp only [outcomes, Finset.mem_product, Finset.mem_Icc] at ht
    exact ncard_eq_three_iff ht.2.2.1
  unfold prob
  rw [hS, ncard_part2]
  norm_num

namespace Alt.Discriminant

/-- x² - ax + b = 0 が異なる 2 つの自然数解 p < q をもつ（a = p + q，b = pq）なら，判別式
a² - 4b は正の平方数（(q - p)²）である。 -/
theorem discrim_pos_isSquare {p q : ℕ} (hpq : p < q) :
    4 * (p * q) < (p + q) ^ 2 ∧ IsSquare ((p + q) ^ 2 - 4 * (p * q)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
  have h : (p + (p + d + 1)) ^ 2 = 4 * (p * (p + d + 1)) + (d + 1) ^ 2 := by ring
  rw [h, Nat.add_sub_cancel_left]
  exact ⟨Nat.lt_add_of_pos_right (by positivity), ⟨d + 1, sq (d + 1)⟩⟩

/-- 判別式の表：1 ≤ a, b ≤ 6 のうち判別式 a² - 4b が正の平方数となるのは，(a, b) = (3, 2),
(4, 3), (5, 4), (5, 6), (6, 5) の 5 組（順に D = 1, 4, 9, 1, 16）。 -/
theorem discrim_table :
    (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
        (fun ab : ℕ × ℕ ↦ 4 * ab.2 < ab.1 ^ 2 ∧ IsSquare (ab.1 ^ 2 - 4 * ab.2)) =
      {(3, 2), (4, 3), (5, 4), (5, 6), (6, 5)} := by
  decide +kernel

/-- 解の公式：a² - 4b = k² のとき，自然数 n が x² - ax + b = 0 の解であるのは
n = (a - k)/2 または n = (a + k)/2，すなわち 2n + k = a または 2n = a + k のとき。 -/
theorem quad_eq_zero_iff_of_discrim {a b k n : ℕ} (hD : a ^ 2 = 4 * b + k ^ 2) :
    n ^ 2 + b = a * n ↔ 2 * n + k = a ∨ 2 * n = a + k := by
  have hD' : (a : ℤ) ^ 2 = 4 * b + k ^ 2 := by exact_mod_cast hD
  have : n ^ 2 + b = a * n ↔ ((2 * n + k : ℤ) - a) * (2 * n - (a + k)) = 0 := by
    constructor
    · intro h
      have h' : ((n ^ 2 + b : ℕ) : ℤ) = (a * n : ℕ) := by rw [h]
      push_cast at h'
      linear_combination 4 * h' + hD'
    · intro h
      have h4 : (4 : ℤ) * (n ^ 2 + b) = 4 * (a * n) := by linear_combination h - hD'
      have h' : ((n ^ 2 + b : ℕ) : ℤ) = (a * n : ℕ) := by
        push_cast
        exact mul_left_cancel₀ (by norm_num) h4
      exact_mod_cast h'
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_cast

/-- 表の 5 組 (a, b) について，x² - ax + b = 0 の異なる 2 つの自然数解 p < q は，解の公式より
順に (1, 2), (1, 3), (1, 4), (2, 3), (1, 5)。 -/
theorem roots_of_mem_table {p q : ℕ} (hpq : p < q)
    (h : (p + q, p * q) ∈ ({(3, 2), (4, 3), (5, 4), (5, 6), (6, 5)} : Finset (ℕ × ℕ))) :
    (p, q) = (1, 2) ∨ (p, q) = (1, 3) ∨ (p, q) = (1, 4) ∨ (p, q) = (2, 3) ∨ (p, q) = (1, 5) := by
  have hp : p ^ 2 + p * q = (p + q) * p := by ring
  have hq : q ^ 2 + p * q = (p + q) * q := by ring
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hD : (p + q) ^ 2 = 4 * (p * q) + 1 ^ 2 := by rw [ha, hb]; norm_num
    have := (quad_eq_zero_iff_of_discrim hD).1 hp
    have := (quad_eq_zero_iff_of_discrim hD).1 hq
    simp only [Prod.mk.injEq]
    omega
  · have hD : (p + q) ^ 2 = 4 * (p * q) + 2 ^ 2 := by rw [ha, hb]; norm_num
    have := (quad_eq_zero_iff_of_discrim hD).1 hp
    have := (quad_eq_zero_iff_of_discrim hD).1 hq
    simp only [Prod.mk.injEq]
    omega
  · have hD : (p + q) ^ 2 = 4 * (p * q) + 3 ^ 2 := by rw [ha, hb]; norm_num
    have := (quad_eq_zero_iff_of_discrim hD).1 hp
    have := (quad_eq_zero_iff_of_discrim hD).1 hq
    simp only [Prod.mk.injEq]
    omega
  · have hD : (p + q) ^ 2 = 4 * (p * q) + 1 ^ 2 := by rw [ha, hb]; norm_num
    have := (quad_eq_zero_iff_of_discrim hD).1 hp
    have := (quad_eq_zero_iff_of_discrim hD).1 hq
    simp only [Prod.mk.injEq]
    omega
  · have hD : (p + q) ^ 2 = 4 * (p * q) + 4 ^ 2 := by rw [ha, hb]; norm_num
    have := (quad_eq_zero_iff_of_discrim hD).1 hp
    have := (quad_eq_zero_iff_of_discrim hD).1 hq
    simp only [Prod.mk.injEq]
    omega

/-- (2) の条件をみたす目の組は，判別式の表の 5 組 (a, b) それぞれについて c が 2 つの解以外の
4 通りで，5 × 4 = 20 通り。 -/
theorem ncard_part2 :
    {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ t.1 = p + q ∧ t.2.1 = p * q ∧ t.2.2 ≠ p ∧ t.2.2 ≠ q}.ncard =
      20 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ t.1 = p + q ∧ t.2.1 = p * q ∧ t.2.2 ≠ p ∧ t.2.2 ≠ q} =
      ↑({3} ×ˢ {2} ×ˢ {3, 4, 5, 6} ∪ {4} ×ˢ {3} ×ˢ {2, 4, 5, 6} ∪ {5} ×ˢ {4} ×ˢ {2, 3, 5, 6} ∪
        {5} ×ˢ {6} ×ˢ {1, 4, 5, 6} ∪ ({6} ×ˢ {5} ×ˢ {2, 3, 4, 6} : Finset (ℕ × ℕ × ℕ))) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe, outcomes,
      Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, ⟨hc₁, hc₂⟩⟩, p, q, hp, hpq, rfl, rfl, hcp, hcq⟩
      -- 判別式 (p + q)² - 4pq が正の平方数なので，(a, b) は表の 5 組のどれか
      have hab : (p + q, p * q) ∈ ({(3, 2), (4, 3), (5, 4), (5, 6), (6, 5)} : Finset (ℕ × ℕ)) := by
        rw [← discrim_table, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_Icc]
        exact ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, discrim_pos_isSquare hpq⟩
      rcases roots_of_mem_table hpq hab with h | h | h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> omega
    · rintro ((((⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩) | ⟨rfl, rfl, hc⟩) | ⟨rfl, rfl, hc⟩) |
        ⟨rfl, rfl, hc⟩)
      · exact ⟨by omega, 1, 2, by omega⟩
      · exact ⟨by omega, 1, 3, by omega⟩
      · exact ⟨by omega, 1, 4, by omega⟩
      · exact ⟨by omega, 2, 3, by omega⟩
      · exact ⟨by omega, 1, 5, by omega⟩
  rw [hS, Set.ncard_coe_finset]
  -- (a, b) の異なる 5 つの部分に分けて数える
  repeat rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left])]
  simp

/-- (2) 別解（判別式）：f(x) = 0 をみたす自然数 x の個数が 3 個である確率は 5/54。 -/
theorem part2 : prob (fun (a, b, c) ↦ {n : ℕ | 1 ≤ n ∧ f a b c n = 0}.ncard = 3) = 5 / 54 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      (fun (a, b, c) ↦ {n : ℕ | 1 ≤ n ∧ f a b c n = 0}.ncard = 3) t} =
      {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
        ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ t.1 = p + q ∧ t.2.1 = p * q ∧ t.2.2 ≠ p ∧ t.2.2 ≠ q} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, and_congr_right_iff]
    intro ht
    simp only [outcomes, Finset.mem_product, Finset.mem_Icc] at ht
    exact ncard_eq_three_iff ht.2.2.1
  unfold prob
  rw [hS, ncard_part2]
  norm_num

end Alt.Discriminant

end NyushiMath.Kyushu.Y2025.Common.DicePolynomial
