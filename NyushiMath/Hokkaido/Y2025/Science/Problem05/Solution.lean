module

public import Mathlib

/-!
# 北海道大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem05

/-- (1) の選び方全体：k < a < b < c ≤ k + n を満たす整数 a, b, c の組 (a, b, c)。 -/
def choices (n : ℕ) (k : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {(a, b, c) : ℤ × ℤ × ℤ | k < a ∧ a < b ∧ b < c ∧ c ≤ k + n}

/-- (2) の条件：整数 a, b, c は 1 ≤ a < b < c ≤ 2n を満たす。 -/
def Admissible (n : ℕ) (a b c : ℤ) : Prop := 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 2 * n

/-- (2) の L：Admissible n a b c かつ a + b > c となる (a, b, c) の選び方の総数。 -/
noncomputable def L (n : ℕ) : ℕ :=
  {(a, b, c) : ℤ × ℤ × ℤ | Admissible n a b c ∧ a + b > c}.ncard

/-- (1) の1ステップ：k < a < b < c ≤ k + n を満たす (a, b, c) は，k + 1 から k + n までの
n 個の整数から異なる 3 個を選ぶ選び方と 1 対 1 に対応するので，その総数は ₙC₃。 -/
theorem ncard_choices (n : ℕ) (k : ℤ) : (choices n k).ncard = n.choose 3 := by
  have hT : ((Finset.Ioc k (k + n)).powersetCard 3 : Set (Finset ℤ)).ncard = n.choose 3 := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, Int.card_Ioc]
    congr 1
    omega
  rw [← hT]
  apply Set.ncard_congr (fun p _ => ({p.1, p.2.1, p.2.2} : Finset ℤ))
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3, h4⟩
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Ioc]
      omega
    · rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩ h
    simp only at h
    have ha : a ∈ ({a', b', c'} : Finset ℤ) := h ▸ by simp
    have hb : b ∈ ({a', b', c'} : Finset ℤ) := h ▸ by simp
    have hc : c ∈ ({a', b', c'} : Finset ℤ) := h ▸ by simp
    have ha' : a' ∈ ({a, b, c} : Finset ℤ) := h.symm ▸ by simp
    have hb' : b' ∈ ({a, b, c} : Finset ℤ) := h.symm ▸ by simp
    have hc' : c' ∈ ({a, b, c} : Finset ℤ) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc ha' hb' hc'
    simp only [Prod.mk.injEq]
    omega
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at ht
    obtain ⟨hsub, hcard⟩ := ht
    set g := t.orderEmbOfFin hcard
    have hmem : ∀ i, g i ∈ Finset.Ioc k (k + n) := fun i => hsub (t.orderEmbOfFin_mem hcard i)
    have h0 := hmem 0
    have h2 := hmem 2
    simp only [Finset.mem_Ioc] at h0 h2
    have h01 : g 0 < g 1 := g.strictMono (by decide)
    have h12 : g 1 < g 2 := g.strictMono (by decide)
    refine ⟨(g 0, g 1, g 2), ⟨by omega, h01, h12, by omega⟩, ?_⟩
    ext x
    have hr := t.range_orderEmbOfFin hcard
    constructor
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact t.orderEmbOfFin_mem hcard _
    · intro hx
      have : x ∈ Set.range g := by rw [hr]; exact hx
      obtain ⟨i, rfl⟩ := this
      fin_cases i <;> simp

/-- (1) の1ステップ：ₙC₃ = n(n - 1)(n - 2)/6。 -/
theorem cast_choose_three (n : ℕ) :
    ((n.choose 3 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

/-- (1) k < a < b < c ≤ k + n を満たす整数 a, b, c の選び方の総数は n(n - 1)(n - 2)/6。 -/
theorem part1 (n : ℕ) (_hn : 3 ≤ n) (k : ℤ) :
    ((choices n k).ncard : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  rw [ncard_choices, cast_choose_three]

/-- (2) の1ステップ：n < a < b < c ≤ 2n を満たす (a, b, c) は，a + b > 2n ≥ c より
1 ≤ a < b < c ≤ 2n かつ a + b > c を満たす。 -/
theorem choices_subset (n : ℕ) :
    choices n n ⊆ {(a, b, c) : ℤ × ℤ × ℤ | Admissible n a b c ∧ a + b > c} := by
  rintro ⟨a, b, c⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨⟨by omega, h2, h3, by omega⟩, by omega⟩

/-- (2) の1ステップ：(a, b, c) = (n, n + 1, n + 2) は 1 ≤ a < b < c ≤ 2n かつ a + b > c を満たす。 -/
theorem extra_mem (n : ℕ) (hn : 3 ≤ n) :
    ((n : ℤ), (n : ℤ) + 1, (n : ℤ) + 2) ∈
      {(a, b, c) : ℤ × ℤ × ℤ | Admissible n a b c ∧ a + b > c} :=
  ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- (2) の1ステップ：(a, b, c) = (n, n + 1, n + 2) は n < a を満たさない。 -/
theorem extra_notMem (n : ℕ) : ((n : ℤ), (n : ℤ) + 1, (n : ℤ) + 2) ∉ choices n n := by
  rintro ⟨h1, -⟩
  exact lt_irrefl _ h1

/-- 1 ≤ a < b < c ≤ 2n かつ a + b > c を満たす (a, b, c) は有限個。 -/
theorem finite_setL (n : ℕ) :
    {(a, b, c) : ℤ × ℤ × ℤ | Admissible n a b c ∧ a + b > c}.Finite := by
  apply ((Set.finite_Icc (1 : ℤ) (2 * n)).prod
    ((Set.finite_Icc (1 : ℤ) (2 * n)).prod (Set.finite_Icc (1 : ℤ) (2 * n)))).subset
  rintro ⟨a, b, c⟩ ⟨⟨h1, h2, h3, h4⟩, -⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- (2) L > ₙC₃。 -/
theorem part2 (n : ℕ) (hn : 3 ≤ n) : L n > Nat.choose n 3 := by
  have hsub : insert ((n : ℤ), (n : ℤ) + 1, (n : ℤ) + 2) (choices n n) ⊆
      {(a, b, c) : ℤ × ℤ × ℤ | Admissible n a b c ∧ a + b > c} :=
    Set.insert_subset (extra_mem n hn) (choices_subset n)
  have hle := Set.ncard_le_ncard hsub (finite_setL n)
  rw [Set.ncard_insert_of_notMem (extra_notMem n) ((finite_setL n).subset (choices_subset n)),
    ncard_choices] at hle
  exact hle

namespace Alt.FixMax

/-- (1) 別解の1ステップ：k < a < b ≤ k + (m + 1) を満たす (a, b) は，b ≤ k + m のものと
b = k + m + 1（a は k + 1 から k + m までの m 個）のものに分かれる。 -/
theorem pairs_succ (m : ℕ) (k : ℤ) :
    {(a, b) : ℤ × ℤ | k < a ∧ a < b ∧ b ≤ k + (m + 1 : ℕ)} =
      {(a, b) : ℤ × ℤ | k < a ∧ a < b ∧ b ≤ k + m} ∪
        (fun a => (a, k + m + 1)) '' Set.Ioc k (k + m) := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_Ioc, Prod.mk.injEq]
  push_cast
  constructor
  · intro h
    by_cases hb : b ≤ k + m
    · exact Or.inl ⟨h.1, h.2.1, hb⟩
    · exact Or.inr ⟨⟨h.1, by omega⟩, rfl, by omega⟩
  · rintro (h | h) <;> omega

/-- (1) 別解の1ステップ：k < a < b ≤ k + m を満たす整数 a, b の選び方の総数は ₘC₂
（最大の b を固定して数え，ₘC₂ + m = ₘ₊₁C₂ を使う）。 -/
theorem ncard_pairs (m : ℕ) (k : ℤ) :
    {(a, b) : ℤ × ℤ | k < a ∧ a < b ∧ b ≤ k + m}.ncard = m.choose 2 := by
  induction m with
  | zero =>
    have h : {(a, b) : ℤ × ℤ | k < a ∧ a < b ∧ b ≤ k + (0 : ℕ)} = ∅ := by
      ext ⟨a, b⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      push_cast
      omega
    rw [h, Set.ncard_empty]
    rfl
  | succ m ih =>
    have hfin : {(a, b) : ℤ × ℤ | k < a ∧ a < b ∧ b ≤ k + m}.Finite := by
      apply ((Set.finite_Ioc k (k + m)).prod (Set.finite_Ioc k (k + m))).subset
      rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
      simp only [Set.mem_prod, Set.mem_Ioc]
      omega
    rw [pairs_succ, Set.ncard_union_eq _ hfin ((Set.finite_Ioc _ _).image _),
      Set.ncard_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), ih,
      Set.ncard_eq_toFinset_card' (Set.Ioc k (k + m)), Set.toFinset_Ioc, Int.card_Ioc,
      Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_sub_cancel_left, Int.toNat_natCast]
    · exact Nat.add_comm _ _
    · rw [Set.disjoint_left]
      rintro ⟨a, b⟩ ⟨h1, h2, h3⟩ ⟨x, -, hx⟩
      simp only [Prod.mk.injEq] at hx
      omega

/-- (1) 別解の1ステップ：k < a < b < c ≤ k + (m + 1) を満たす (a, b, c) は，c ≤ k + m のものと
c = k + m + 1（(a, b) は k < a < b ≤ k + m を満たす）のものに分かれる。 -/
theorem choices_succ (m : ℕ) (k : ℤ) :
    choices (m + 1) k = choices m k ∪
      (fun p : ℤ × ℤ => (p.1, p.2, k + m + 1)) ''
        {(a, b) : ℤ × ℤ | k < a ∧ a < b ∧ b ≤ k + m} := by
  ext ⟨a, b, c⟩
  simp only [choices, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.mk.injEq,
    Prod.exists]
  push_cast
  constructor
  · intro h
    by_cases hc : c ≤ k + m
    · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, hc⟩
    · exact Or.inr ⟨⟨h.1, h.2.1, by omega⟩, rfl, rfl, by omega⟩
  · rintro (h | h) <;> omega

/-- (1) 別解の1ステップ：最大の c を固定して数えると，選び方の総数は ₙC₃
（ₘC₃ + ₘC₂ = ₘ₊₁C₃ を使う）。 -/
theorem ncard_choices (n : ℕ) (k : ℤ) : (choices n k).ncard = n.choose 3 := by
  induction n with
  | zero =>
    have h : choices 0 k = ∅ := by
      ext ⟨a, b, c⟩
      simp only [choices, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      push_cast
      omega
    rw [h, Set.ncard_empty]
    rfl
  | succ m ih =>
    have hfin : (choices m k).Finite := by
      apply ((Set.finite_Ioc k (k + m)).prod
        ((Set.finite_Ioc k (k + m)).prod (Set.finite_Ioc k (k + m)))).subset
      rintro ⟨a, b, c⟩ ⟨h1, h2, h3, h4⟩
      simp only [Set.mem_prod, Set.mem_Ioc]
      omega
    have hfin2 : {(a, b) : ℤ × ℤ | k < a ∧ a < b ∧ b ≤ k + m}.Finite := by
      apply ((Set.finite_Ioc k (k + m)).prod (Set.finite_Ioc k (k + m))).subset
      rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
      simp only [Set.mem_prod, Set.mem_Ioc]
      omega
    rw [choices_succ, Set.ncard_union_eq _ hfin (hfin2.image _),
      Set.ncard_image_of_injective _ ?_, ih, ncard_pairs, Nat.choose_succ_succ' m 2]
    · exact Nat.add_comm _ _
    · intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    · rw [Set.disjoint_left]
      rintro ⟨a, b, c⟩ ⟨h1, h2, h3, h4⟩ ⟨p, -, hp⟩
      simp only [Prod.mk.injEq] at hp
      omega

/-- (1) 別解（最大値の固定）：k < a < b < c ≤ k + n を満たす整数 a, b, c の選び方の総数は
n(n - 1)(n - 2)/6。 -/
theorem part1 (n : ℕ) (_hn : 3 ≤ n) (k : ℤ) :
    ((choices n k).ncard : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  rw [ncard_choices, cast_choose_three]

end Alt.FixMax

end NyushiMath.Hokkaido.Y2025.Science.Problem05
