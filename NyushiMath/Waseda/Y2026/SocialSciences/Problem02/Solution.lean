module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 早稲田大学 2026年度入試 社会科学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SocialSciences/Problem02/README.md)

さいころの 6 つの面を `Fin 6` で表し，面 d に書かれた目を `eye d` とする。さいころを n 回投げた結果は
`ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目に出た面）。6ⁿ 通りの結果はどれも同様に確からしい。

(3) は投げる回数に上限がないので，0 以外の目が出たあとも投げ続けるとみて，結果を無限列
`ω : ℕ → Fin 6` で表す（`ω i` は i + 1 回目に出た面）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SocialSciences.Problem02

open Finset MeasureTheory

/-- さいころの面 d に書かれた目：3つの面に 0，2つの面に 1，1つの面に 2。 -/
def eye : Fin 6 → ℕ := ![0, 0, 0, 1, 1, 2]

/-- n 回投げた結果が ω のとき，目 a が出た回数。 -/
def count {n : ℕ} (ω : Fin n → Fin 6) (a : ℕ) : ℕ := #{i | eye (ω i) = a}

/-- (1) の対象：n 回投げたときの 0，1，2 の目が出た回数の組 (x, y, z) のうち，y ≧ z となるもの全体。 -/
def triples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {t ∈ univ.image fun ω : Fin n → Fin 6 ↦ (count ω 0, count ω 1, count ω 2) | t.2.1 ≥ t.2.2}

open scoped Classical in
/-- 事象 E の確率：n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
noncomputable def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) : ℚ := #{ω | E ω} / 6 ^ n

/-- さいころを投げ続けた結果 ω の確率：各回は独立で，6つの面がすべて同じ確率で出る。 -/
noncomputable def P : Measure (ℕ → Fin 6) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- i + 1 回目に初めて 0 以外の目が出る。 -/
def FirstNonzero (ω : ℕ → Fin 6) (i : ℕ) : Prop :=
  eye (ω i) ≠ 0 ∧ ∀ j < i, eye (ω j) = 0

/-! ### (1) の補題 -/

/-- 0，1，2 の目が出た回数の組 (x, y, z) は，x + y + z = n を満たす 0 以上の整数の組全体を動く。 -/
theorem exists_count_iff {n x y z : ℕ} :
    (∃ ω : Fin n → Fin 6, count ω 0 = x ∧ count ω 1 = y ∧ count ω 2 = z) ↔ x + y + z = n := by
  constructor
  · rintro ⟨ω, rfl, rfl, rfl⟩
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := {0, 1, 2})
      (f := fun i ↦ eye (ω i)) fun i _ ↦ by
        have : ∀ d, eye d ∈ ({0, 1, 2} : Finset ℕ) := by decide
        exact this (ω i)
    rw [card_univ, Fintype.card_fin, sum_insert (by decide), sum_insert (by decide),
      sum_singleton] at h
    unfold count
    omega
  · intro h
    -- 0，1，2 の並べ方で，それぞれ x，y，z 個使うものがある。
    have hs : 0 < #{s : Fin n → Fin 3 | ∀ a, #{i | s i = a} = ![x, y, z] a} := by
      have hc := NyushiMath.card_eq_multinomial n (![x, y, z] : Fin 3 → ℕ)
        (by simpa [Fin.sum_univ_three] using h)
      have hpos := hc.symm ▸ Nat.multinomial_pos univ ![x, y, z]
      convert hpos
    obtain ⟨s, hs⟩ := card_pos.1 hs
    replace hs := (mem_filter.1 hs).2
    have he : ∀ a b : Fin 3, eye (![0, 3, 5] a) = b ↔ a = b := by decide
    refine ⟨fun i ↦ ![0, 3, 5] (s i), ?_, ?_, ?_⟩
    · simpa [count, ← he] using hs 0
    · simpa [count, ← he] using hs 1
    · simpa [count, ← he] using hs 2

/-- x + y + z = n を満たす 0 以上の整数の組 (x, y, z) は (n + 2)(n + 1)/2 個。 -/
theorem ncard_all (n : ℕ) :
    ({t | t.1 + t.2.1 + t.2.2 = n} : Set (ℕ × ℕ × ℕ)).ncard = (n + 2) * (n + 1) / 2 := by
  have h : ({t | t.1 + t.2.1 + t.2.2 = n} : Set (ℕ × ℕ × ℕ)) =
      (fun v : Fin 3 → ℕ ↦ (v 0, v 1, v 2)) '' {v | ∑ i, v i = n} := by
    ext ⟨x, y, z⟩
    constructor
    · intro h
      exact ⟨![x, y, z], by simpa [Fin.sum_univ_three] using h, rfl⟩
    · rintro ⟨v, hv, hv'⟩
      simp only [Prod.mk.injEq] at hv'
      obtain ⟨rfl, rfl, rfl⟩ := hv'
      simpa [Fin.sum_univ_three] using hv
  rw [h, Set.ncard_image_of_injective _ fun v w hvw ↦ ?_, NyushiMath.ncard_sum_eq,
    show n + 3 - 1 = n + 2 by omega, Nat.choose_symm_add, Nat.choose_two_right]
  · rfl
  · simp only [Prod.mk.injEq] at hvw
    ext i
    fin_cases i
    exacts [hvw.1, hvw.2.1, hvw.2.2]

/-- (1) で数える組は，x + y + z = n，y ≧ z を満たす 0 以上の整数の組 (x, y, z)。 -/
theorem mem_triples_iff {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ triples n ↔ t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 := by
  obtain ⟨x, y, z⟩ := t
  simp [triples, ← exists_count_iff]

/-- y = z となる組は，y = z = k（0 ≦ k ≦ n/2）の ⌊n/2⌋ + 1 個。 -/
theorem ncard_eq (n : ℕ) :
    ({t | t.1 + t.2.1 + t.2.2 = n ∧ t.2.1 = t.2.2} : Set (ℕ × ℕ × ℕ)).ncard = n / 2 + 1 := by
  have h : ({t | t.1 + t.2.1 + t.2.2 = n ∧ t.2.1 = t.2.2} : Set (ℕ × ℕ × ℕ)) =
      (range (n / 2 + 1)).image fun k ↦ (n - 2 * k, k, k) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, coe_image, coe_range, Set.mem_image, Set.mem_Iio, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨y, by omega, by omega, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl, rfl⟩
      exact ⟨by omega, rfl⟩
  rw [h, Set.ncard_coe_finset, card_image_of_injective _ fun a b hab ↦ (Prod.mk.inj
    (Prod.mk.inj hab).2).1, card_range]

/-- y と z を入れかえる対応により，y > z となる組と y < z となる組は同数。 -/
theorem ncard_gt_eq_ncard_lt (n : ℕ) :
    ({t | t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 < t.2.1} : Set (ℕ × ℕ × ℕ)).ncard =
      ({t | t.1 + t.2.1 + t.2.2 = n ∧ t.2.1 < t.2.2} : Set (ℕ × ℕ × ℕ)).ncard := by
  refine Set.ncard_congr (fun t _ ↦ (t.1, t.2.2, t.2.1)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨h, h'⟩
    exact ⟨by simp only at h ⊢; omega, h'⟩
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2, h.2.1⟩
  · rintro ⟨x, y, z⟩ ⟨h, h'⟩
    exact ⟨(x, z, y), ⟨by simp only at h ⊢; omega, h'⟩, rfl⟩

/-- 組の総数を A，y = z となる組の個数を B とすると，y ≧ z となる組の個数は (A + B)/2。 -/
theorem two_mul_card_triples (n : ℕ) :
    2 * #(triples n) = (n + 2) * (n + 1) / 2 + (n / 2 + 1) := by
  have hfin : ({t | t.1 + t.2.1 + t.2.2 = n} : Set (ℕ × ℕ × ℕ)).Finite :=
    ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
      fun t (ht : _ = n) ↦ by simp only [Set.mem_prod, Set.mem_Iic]; omega
  have hsub (Q : ℕ × ℕ × ℕ → Prop) : {t | t.1 + t.2.1 + t.2.2 = n ∧ Q t}.Finite :=
    hfin.subset fun t ht ↦ ht.1
  -- y ≧ z は，y > z と y = z に分かれる。
  have h₁ : #(triples n) =
      ({t | t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 < t.2.1} : Set (ℕ × ℕ × ℕ)).ncard + (n / 2 + 1) := by
    rw [← ncard_eq, ← Set.ncard_union_eq _ (hsub _) (hsub _), ← Set.ncard_coe_finset]
    · congr 1
      ext t
      simp only [mem_coe, mem_triples_iff, Set.mem_union, Set.mem_ofPred_eq]
      omega
    · exact Set.disjoint_left.2 fun t h h' ↦ h.2.ne' h'.2
  -- 組の全体は，y ≧ z と y < z に分かれる。
  have h₂ : (n + 2) * (n + 1) / 2 = #(triples n) +
      ({t | t.1 + t.2.1 + t.2.2 = n ∧ t.2.1 < t.2.2} : Set (ℕ × ℕ × ℕ)).ncard := by
    rw [← ncard_all, ← Set.ncard_coe_finset (triples n),
      ← Set.ncard_union_eq _ (finite_toSet _) (hsub _)]
    · congr 1
      ext t
      simp only [mem_coe, mem_triples_iff, Set.mem_union, Set.mem_ofPred_eq]
      omega
    · exact Set.disjoint_left.2 fun t h h' ↦ (mem_triples_iff.1 h).2.not_gt h'.2
  have h₃ := ncard_gt_eq_ncard_lt n
  omega

/-- (1) y ≧ z となる組 (x, y, z) の総数は，n が奇数のとき (n + 1)(n + 3)/4，n が偶数のとき
(n + 2)²/4。 -/
theorem part1 (n : ℕ) :
    (Odd n → (#(triples n) : ℚ) = (n + 1) * (n + 3) / 4) ∧
      (Even n → (#(triples n) : ℚ) = (n + 2) ^ 2 / 4) := by
  have h := two_mul_card_triples n
  constructor
  · rintro ⟨m, rfl⟩
    rw [show (2 * m + 1 + 2) * (2 * m + 1 + 1) = 2 * ((2 * m + 3) * (m + 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos, show (2 * m + 1) / 2 = m by omega] at h
    have h' : (2 : ℚ) * #(triples (2 * m + 1)) = (2 * m + 3) * (m + 1) + (m + 1) := by
      exact_mod_cast h
    push_cast
    linarith
  · rintro ⟨m, rfl⟩
    rw [show (m + m + 2) * (m + m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring,
      Nat.mul_div_cancel_left _ two_pos, show (m + m) / 2 = m by omega] at h
    have h' : (2 : ℚ) * #(triples (m + m)) = (m + 1) * (2 * m + 1) + (m + 1) := by
      exact_mod_cast h
    push_cast
    linarith

/-! ### (2) の補題 -/

/-- 最大値が 1 であるのは，出た目がすべて 1 以下で，すべて 0 ではないとき。 -/
theorem isGreatest_one_iff {n : ℕ} (ω : Fin n → Fin 6) :
    IsGreatest (Set.range fun i ↦ eye (ω i)) 1 ↔
      (∀ i, eye (ω i) ≤ 1) ∧ ¬∀ i, eye (ω i) = 0 := by
  simp only [IsGreatest, mem_upperBounds, Set.forall_mem_range]
  rw [Set.mem_range, not_forall]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨h, i, by omega⟩
  · rintro ⟨h, i, hi⟩
    exact ⟨⟨i, by have := h i; omega⟩, h⟩

/-- 出た目がすべて 1 以下である確率は (5/6)ⁿ。 -/
theorem prob_forall_le_one (n : ℕ) : prob n (fun ω ↦ ∀ i, eye (ω i) ≤ 1) = (5 / 6) ^ n := by
  classical
  have h := NyushiMath.card_forall (n := n) fun _ d ↦ eye d ≤ 1
  rw [prod_const, card_univ, Fintype.card_fin, show #{d | eye d ≤ 1} = 5 by decide] at h
  rw [prob, div_pow]
  congr 1
  exact_mod_cast (by convert h)

/-- 出た目がすべて 0 である確率は (1/2)ⁿ。 -/
theorem prob_forall_eq_zero (n : ℕ) : prob n (fun ω ↦ ∀ i, eye (ω i) = 0) = (1 / 2) ^ n := by
  classical
  have h := NyushiMath.card_forall (n := n) fun _ d ↦ eye d = 0
  rw [prod_const, card_univ, Fintype.card_fin, show #{d | eye d = 0} = 3 by decide] at h
  rw [prob, show (1 / 2 : ℚ) = 3 / 6 by norm_num, div_pow]
  congr 1
  exact_mod_cast (by convert h)

/-- (2) n 回投げたとき，出た目の最大値が 1 となる確率は (5/6)ⁿ - (1/2)ⁿ。 -/
theorem part2 (n : ℕ) :
    prob n (fun ω ↦ IsGreatest (Set.range fun i ↦ eye (ω i)) 1) = (5 / 6) ^ n - (1 / 2) ^ n := by
  classical
  rw [← prob_forall_le_one, ← prob_forall_eq_zero, eq_sub_iff_add_eq]
  simp only [prob, isGreatest_one_iff]
  rw [← add_div, ← Nat.cast_add, ← card_union_of_disjoint]
  · congr 3
    ext ω
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact fun i ↦ by rw [h i]; exact zero_le_one
    · exact fun h ↦ (em (∀ i, eye (ω i) = 0)).symm.imp (⟨h, ·⟩) id
  · exact disjoint_filter.2 fun ω _ h h' ↦ h.2 h'

/-! ### (3) の補題 -/

/-- 1 回目の結果が c で，2 回目以降の結果が ω である目の列。 -/
def cons (c : Fin 6) (ω : ℕ → Fin 6) : ℕ → Fin 6
  | 0 => c
  | i + 1 => ω i

/-- P は確率（全体の確率が 1）である。 -/
instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- さいころを 1 回投げて，決まった目が出る確率は 1/6。 -/
theorem uniformOn_singleton_die (c : Fin 6) :
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6)) {c} = 1 / 6 := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  simp

/-- 1 回目の目と 2 回目以降の目の列を並べる対応は可測。 -/
theorem measurable_cons : Measurable fun p : Fin 6 × (ℕ → Fin 6) ↦ cons p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

/-- 1 回目の目と 2 回目以降の目の列は独立で，2 回目以降の目の列の確率は P と同じ。 -/
theorem map_cons :
    ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6))).prod P).map
      (fun p : Fin 6 × (ℕ → Fin 6) ↦ cons p.1 p.2) = P := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_cons (.pi s.countable_toSet ht)]
  -- 1 回目の条件と 2 回目以降の条件に分ける。
  have hset : (fun p : Fin 6 × (ℕ → Fin 6) ↦ cons p.1 p.2) ⁻¹' (Set.pi s t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (s.preimage Nat.succ Nat.succ_injective.injOn : Finset ℕ) (fun i ↦ t (i + 1)) := by
    ext ⟨c, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun i hi ↦ h (i + 1) hi⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => rwa [ite_eq_left hi] at h0
      | succ i => exact h i hi
  rw [hset, Measure.prod_prod, P, Measure.infinitePi_pi _ fun i _ ↦ (Set.toFinite _).measurableSet]
  classical
  rw [prod_preimage' Nat.succ s Nat.succ_injective.injOn
    (fun i ↦ ProbabilityTheory.uniformOn Set.univ (t i))]
  by_cases h0 : 0 ∈ s
  · rw [ite_eq_left h0, ← mul_prod_erase s _ h0]
    congr 2
    ext i
    cases i <;> simp
  · rw [ite_eq_right h0, measure_univ, one_mul]
    congr 1
    ext i
    cases i <;> simp [h0]

/-- 1 回目の結果 c で場合分けすると，P(S) = Σ_c (1/6)P(1 回目が c のときに S が起こる)。 -/
theorem prob_first (S : Set (ℕ → Fin 6)) : P S = ∑ c : Fin 6, 1 / 6 * P {ω | cons c ω ∈ S} := by
  let e : (Fin 6 × (ℕ → Fin 6)) ≃ᵐ (ℕ → Fin 6) :=
    { toFun := fun p ↦ cons p.1 p.2
      invFun := fun ω ↦ (ω 0, fun i ↦ ω (i + 1))
      left_inv := fun _ ↦ rfl
      right_inv := fun ω ↦ by ext i; cases i <;> rfl
      measurable_toFun := measurable_cons
      measurable_invFun := by
        change Measurable fun ω : ℕ → Fin 6 ↦ (ω 0, fun i ↦ ω (i + 1))
        fun_prop }
  have he : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6))).prod P (e ⁻¹' S) = P S := by
    rw [← e.map_apply]
    exact congrArg (· S) map_cons
  have hD (c : Fin 6) : (e ⁻¹' S) ∩ Prod.fst ⁻¹' {c} = {c} ×ˢ {ω | cons c ω ∈ S} := by
    ext ⟨d, ω⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  rw [← he]
  have := sum_measure_preimage_singleton (μ := ((ProbabilityTheory.uniformOn
    (Set.univ : Set (Fin 6))).prod P).restrict (e ⁻¹' S)) (f := Prod.fst) univ
    fun c _ ↦ measurable_fst (measurableSet_singleton c)
  simp only [coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at this
  rw [← this]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Measure.restrict_apply (measurable_fst (measurableSet_singleton c)), Set.inter_comm, hD,
    Measure.prod_prod, uniformOn_singleton_die]

/-- `prob_first` の実数版。 -/
theorem probReal_first (S : Set (ℕ → Fin 6)) :
    P.real S = ∑ c : Fin 6, 1 / 6 * P.real {ω | cons c ω ∈ S} := by
  rw [measureReal_def, prob_first, ENNReal.toReal_sum fun c _ ↦ by finiteness]
  simp [measureReal_def]

/-- (3) の事象：奇数回目に初めて 0 以外の目が出て，その目が 2。 -/
def oddTwo : Set (ℕ → Fin 6) := {ω | ∃ i, Odd (i + 1) ∧ FirstNonzero ω i ∧ eye (ω i) = 2}

/-- 偶数回目に初めて 0 以外の目が出て，その目が 2 である事象。 -/
def evenTwo : Set (ℕ → Fin 6) := {ω | ∃ i, Even (i + 1) ∧ FirstNonzero ω i ∧ eye (ω i) = 2}

/-- 1 回目に初めて 0 以外の目が出るのは，1 回目の目が 0 でないとき。 -/
theorem firstNonzero_cons_zero {c : Fin 6} {ω : ℕ → Fin 6} :
    FirstNonzero (cons c ω) 0 ↔ eye c ≠ 0 := by
  simp [FirstNonzero, cons]

/-- i + 2 回目に初めて 0 以外の目が出るのは，1 回目の目が 0 で，2 回目を新たに 1 回目とみなすと
i + 1 回目に初めて 0 以外の目が出るとき。 -/
theorem firstNonzero_cons_succ {c : Fin 6} {ω : ℕ → Fin 6} {i : ℕ} :
    FirstNonzero (cons c ω) (i + 1) ↔ eye c = 0 ∧ FirstNonzero ω i := by
  simp only [FirstNonzero, Nat.forall_lt_succ_left, cons]
  tauto

/-- (3) の事象が起こるのは，1 回目に 2 の目が出るか，1 回目に 0 の目が出て，2 回目を新たに 1 回目と
みなすと偶数回目に初めて 0 以外の目 2 が出るとき。 -/
theorem cons_mem_oddTwo {c : Fin 6} {ω : ℕ → Fin 6} :
    cons c ω ∈ oddTwo ↔ eye c = 2 ∨ eye c = 0 ∧ ω ∈ evenTwo := by
  constructor
  · rintro ⟨i, hi, h, h2⟩
    cases i with
    | zero => exact .inl h2
    | succ i =>
      rw [firstNonzero_cons_succ] at h
      exact .inr ⟨h.1, i, (Nat.odd_add_one.1 hi |> Nat.not_odd_iff_even.1), h.2, h2⟩
  · rintro (h | ⟨h0, i, hi, h, h2⟩)
    · exact ⟨0, odd_one, firstNonzero_cons_zero.2 (by omega), h⟩
    · exact ⟨i + 1, hi.add_one, firstNonzero_cons_succ.2 ⟨h0, h⟩, h2⟩

/-- 偶数回目に初めて 0 以外の目 2 が出るのは，1 回目に 0 の目が出て，2 回目を新たに 1 回目とみなすと
(3) の事象が起こるとき。 -/
theorem cons_mem_evenTwo {c : Fin 6} {ω : ℕ → Fin 6} :
    cons c ω ∈ evenTwo ↔ eye c = 0 ∧ ω ∈ oddTwo := by
  constructor
  · rintro ⟨i, hi, h, h2⟩
    cases i with
    | zero => exact absurd hi (by decide)
    | succ i =>
      rw [firstNonzero_cons_succ] at h
      exact ⟨h.1, i, (Nat.even_add_one.1 hi |> Nat.not_even_iff_odd.1), h.2, h2⟩
  · rintro ⟨h0, i, hi, h, h2⟩
    exact ⟨i + 1, hi.add_one, firstNonzero_cons_succ.2 ⟨h0, h⟩, h2⟩

/-- 1 回目の目で場合分けすると，(3) の確率 p は，1/6（1 回目に 2 の目）と，1/2（1 回目に 0 の目）に
偶数回目の確率をかけたものの和。 -/
theorem prob_oddTwo : P.real oddTwo = 1 / 6 + 1 / 2 * P.real evenTwo := by
  rw [probReal_first]
  simp only [cons_mem_oddTwo]
  simp [Fin.sum_univ_six, eye]
  ring

/-- 偶数回目に初めて 0 以外の目 2 が出る確率は，1/2（1 回目に 0 の目）に (3) の確率をかけたもの。 -/
theorem prob_evenTwo : P.real evenTwo = 1 / 2 * P.real oddTwo := by
  rw [probReal_first]
  simp only [cons_mem_evenTwo]
  simp [Fin.sum_univ_six, eye]
  ring

/-- (3) 奇数回目に初めて 0 以外の目が出て，その目が 2 である確率は 2/9。 -/
theorem part3 :
    P.real {ω | ∃ i, Odd (i + 1) ∧ FirstNonzero ω i ∧ eye (ω i) = 2} = 2 / 9 := by
  -- 1 回目に 2 の目が出るか，1，2 回目に 0 の目が出て，そこから (3) の事象が起こるから，p = 1/6 + p/4。
  have h₁ := prob_oddTwo
  have h₂ := prob_evenTwo
  change P.real oddTwo = 2 / 9
  linarith

/-! ### (1) の別解：z の値で分けて数える -/

namespace Alt.Slice

/-- z = k のとき，x + y = n - k，y ≧ k を満たす (x, y) は，y = k, …, n - k の n - 2k + 1 個。よって
y ≧ z となる組の総数は，k = 0, …, ⌊n/2⌋ にわたる n - 2k + 1 の和。 -/
theorem card_triples (n : ℕ) : #(triples n) = ∑ k ∈ range (n / 2 + 1), (n + 1 - 2 * k) := by
  rw [card_eq_sum_card_fiberwise (f := fun t ↦ t.2.2) (t := range (n / 2 + 1)) fun t ht ↦ by
    have := mem_triples_iff.1 ht
    simp only [coe_range, Set.mem_Iio]
    omega]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk := mem_range.1 hk
  have h : {t ∈ triples n | t.2.2 = k} = (Icc k (n - k)).image fun y ↦ (n - k - y, y, k) := by
    ext ⟨x, y, z⟩
    simp only [mem_filter, mem_triples_iff, mem_image, mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h, h'⟩, rfl⟩
      exact ⟨y, by omega, by omega, rfl, rfl⟩
    · rintro ⟨y, h, rfl, rfl, rfl⟩
      omega
  rw [h, card_image_of_injective _ fun a b hab ↦ (Prod.mk.inj (Prod.mk.inj hab).2).1, Nat.card_Icc]
  omega

/-- 等差数列の和：n - 2k + 1（k = 0, …, m）の和は (m + 1)(n + 1 - m)（2m ≦ n）。 -/
theorem sum_eq {n m : ℕ} (hm : 2 * m ≤ n) :
    ((∑ k ∈ range (m + 1), (n + 1 - 2 * k) : ℕ) : ℚ) = (m + 1) * (n + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_add, ih (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

/-- (1) 別解（z の値で分けて数える）：y ≧ z となる組 (x, y, z) の総数は，n が奇数のとき
(n + 1)(n + 3)/4，n が偶数のとき (n + 2)²/4。 -/
theorem part1 (n : ℕ) :
    (Odd n → (#(triples n) : ℚ) = (n + 1) * (n + 3) / 4) ∧
      (Even n → (#(triples n) : ℚ) = (n + 2) ^ 2 / 4) := by
  rw [card_triples, sum_eq (Nat.mul_div_le n 2)]
  constructor
  · rintro ⟨m, rfl⟩
    rw [show (2 * m + 1) / 2 = m by omega]
    push_cast
    ring
  · rintro ⟨m, rfl⟩
    rw [show (m + m) / 2 = m by omega]
    push_cast
    ring

end Alt.Slice

/-! ### (3) の別解：無限級数 -/

namespace Alt.Series

/-- 1 回目から 2n 回目まで 0 の目が出て，2n + 1 回目に 2 の目が出る事象は可測。 -/
theorem measurableSet_first_two_at (n : ℕ) :
    MeasurableSet {ω : ℕ → Fin 6 | FirstNonzero ω (2 * n) ∧ eye (ω (2 * n)) = 2} := by
  have h (i : ℕ) (Q : Fin 6 → Prop) : MeasurableSet {ω : ℕ → Fin 6 | Q (ω i)} :=
    measurable_pi_apply i (Set.toFinite {d | Q d}).measurableSet
  have h0 : MeasurableSet {ω : ℕ → Fin 6 | ∀ j < 2 * n, eye (ω j) = 0} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun j ↦ .iInter fun _ ↦ h j (eye · = 0)
  exact ((h (2 * n) (eye · ≠ 0)).inter h0).inter (h (2 * n) (eye · = 2))

/-- 1 回目から 2n 回目まで 0 の目が出て，2n + 1 回目に 2 の目が出る確率は (1/6)(1/4)ⁿ。 -/
theorem prob_first_two_at (n : ℕ) :
    P.real {ω | FirstNonzero ω (2 * n) ∧ eye (ω (2 * n)) = 2} = 1 / 6 * (1 / 4) ^ n := by
  have hset : {ω | FirstNonzero ω (2 * n) ∧ eye (ω (2 * n)) = 2} =
      Set.pi (range (2 * n + 1)) fun i ↦ {d | eye d = if i < 2 * n then 0 else 2} := by
    ext ω
    simp only [FirstNonzero, Set.mem_ofPred_eq, Set.mem_pi, coe_range, Set.mem_Iio,
      Nat.forall_lt_succ_right, lt_irrefl, ↓reduceIte]
    constructor
    · rintro ⟨⟨_, h⟩, h2⟩
      exact ⟨fun j hj ↦ by rw [h j hj, ite_eq_left hj], h2⟩
    · rintro ⟨h, h2⟩
      exact ⟨⟨by omega, fun j hj ↦ by rw [h j hj, ite_eq_left hj]⟩, h2⟩
  have h0 : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6))).real {d | eye d = 0} =
      1 / 2 := by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ,
      show {d | eye d = 0} = (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) by
        ext d; revert d; simp [Fin.forall_fin_succ, eye],
      Measure.count_apply_finset]
    norm_num
  have h2 : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6))).real {d | eye d = 2} =
      1 / 6 := by
    rw [show {d | eye d = 2} = {5} by ext d; revert d; simp [Fin.forall_fin_succ, eye],
      measureReal_def, uniformOn_singleton_die]
    simp
  rw [hset, measureReal_def, P,
    Measure.infinitePi_pi _ fun i _ ↦ (Set.toFinite _).measurableSet, ENNReal.toReal_prod]
  simp only [← measureReal_def]
  rw [prod_range_succ, prod_congr rfl fun i hi ↦ by rw [ite_eq_left (mem_range.1 hi), h0],
    ite_eq_right (lt_irrefl _), h2, prod_const, card_range, pow_mul]
  norm_num [mul_comm]

/-- 初めて 0 以外の目が出る回はただ 1 つ。 -/
theorem firstNonzero_unique {ω : ℕ → Fin 6} {i j : ℕ} (hi : FirstNonzero ω i)
    (hj : FirstNonzero ω j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2 i h) hi.1
  · exact h
  · exact absurd (hi.2 j h) hj.1

/-- (3) 別解（無限級数）：奇数回目に初めて 0 以外の目が出て，その目が 2 である確率は 2/9。 -/
theorem part3 :
    P.real {ω | ∃ i, Odd (i + 1) ∧ FirstNonzero ω i ∧ eye (ω i) = 2} = 2 / 9 := by
  have hU : {ω | ∃ i, Odd (i + 1) ∧ FirstNonzero ω i ∧ eye (ω i) = 2} =
      ⋃ n, {ω | FirstNonzero ω (2 * n) ∧ eye (ω (2 * n)) = 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, ⟨n, hn⟩, h⟩
      obtain rfl : i = 2 * n := by omega
      exact ⟨n, h⟩
    · rintro ⟨n, h⟩
      exact ⟨2 * n, ⟨n, rfl⟩, h⟩
  -- 各 n の事象は互いに排反だから，確率は無限等比級数の和になる。
  have h : P.real (⋃ n, {ω | FirstNonzero ω (2 * n) ∧ eye (ω (2 * n)) = 2}) =
      ∑' n, P.real {ω | FirstNonzero ω (2 * n) ∧ eye (ω (2 * n)) = 2} := by
    simp only [measureReal_def]
    rw [measure_iUnion, ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _]
    · exact fun m n hmn ↦ Set.disjoint_left.2 fun ω h h' ↦ hmn (by
        have := firstNonzero_unique h.1 h'.1
        omega)
    · exact measurableSet_first_two_at
  simp only [prob_first_two_at] at h
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 6)
  rw [hU, h, hg.tsum_eq]
  norm_num

end Alt.Series

end NyushiMath.Waseda.Y2026.SocialSciences.Problem02
