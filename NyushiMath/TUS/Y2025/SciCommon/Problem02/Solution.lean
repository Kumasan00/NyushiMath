module

public import Mathlib
import NyushiMath.Lib.Sum

/-!
# 東京理科大学 2025年度入試 理学部第一部 学部共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/SciCommon/Problem02/README.md)

a_1, a_2, …, a_n を `a : Fin n → ℕ`，b_1, b_2, …, b_n を `b : Fin n → ℕ` で表す。
`a i`，`b i` は第 i + 1 項。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.SciCommon.Problem02

/-- a_1, …, a_n は自然数 1, 2, …, 2n から異なる n 個を選んで並べたもの，b_1, …, b_n は
選ばれなかった n 個を（重複なく）並べたものである。 -/
def IsArrangement {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  (∀ i, a i ∈ Set.Icc 1 (2 * n)) ∧ a.Injective ∧
    b.Injective ∧ Set.range b = Set.Icc 1 (2 * n) \ Set.range a

/-- 和 ∑ a_i b_i。 -/
def S {n : ℕ} (a b : Fin n → ℕ) : ℝ := ∑ i, (a i : ℝ) * b i

/-- (2) の対象：a_i，b_i のあらゆる取り方にわたる ∑ a_i b_i の値の集合。 -/
def values (n : ℕ) : Set ℝ := {s | ∃ a b : Fin n → ℕ, IsArrangement a b ∧ S a b = s}

/-- (3) の対象：すべての a_i が奇数という条件のもとでの ∑ a_i b_i の値の集合。 -/
def oddValues (n : ℕ) : Set ℝ :=
  {s | ∃ a b : Fin n → ℕ, IsArrangement a b ∧ (∀ i, Odd (a i)) ∧ S a b = s}

/-- (3) の「最小値を与える a_i，b_i」：すべての a_i が奇数である取り方のうち，
∑ a_i b_i がその条件のもとでの最小値になるもの。 -/
def IsMinimizer {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  IsArrangement a b ∧ (∀ i, Odd (a i)) ∧ IsLeast (oddValues n) (S a b)

/-- a_1, …, a_n, b_1, …, b_n は全体で 1, 2, …, 2n を1回ずつ並べたものだから，
∑ f(a_i) + ∑ f(b_i) = ∑_{k=1}^{2n} f(k)。 -/
theorem sum_add_sum {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) (f : ℕ → ℝ) :
    ∑ i, f (a i) + ∑ i, f (b i) = ∑ k ∈ Finset.Icc 1 (2 * n), f k := by
  obtain ⟨ha, hainj, hbinj, hb⟩ := h
  have hunion : Finset.Icc 1 (2 * n) = Finset.univ.image a ∪ Finset.univ.image b := by
    rw [← Finset.coe_inj]
    push_cast
    rw [Set.image_univ, Set.image_univ, hb, Set.union_sdiff_cancel (Set.range_subset_iff.2 ha)]
  have hdisj : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    rw [← Finset.disjoint_coe]
    push_cast
    rw [Set.image_univ, Set.image_univ, hb]
    exact Set.disjoint_sdiff_right
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hainj.injOn, Finset.sum_image hbinj.injOn]

/-- ∑ a_i² + ∑ b_i² = ∑_{k=1}^{2n} k² = n(2n + 1)(4n + 1)/3。 -/
theorem sum_sq_add_sum_sq {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) :
    ∑ i, (a i : ℝ) ^ 2 + ∑ i, (b i : ℝ) ^ 2 = n * (2 * n + 1) * (4 * n + 1) / 3 := by
  rw [sum_add_sum h fun k ↦ (k : ℝ) ^ 2, NyushiMath.sum_Icc_sq]
  push_cast
  ring

/-- (1) ∑ a_i b_i + (1/2) ∑ (a_i - b_i)² = n(2n + 1)(4n + 1)/6。 -/
theorem part1 {n : ℕ} (_hn : 1 ≤ n) {a b : Fin n → ℕ} (h : IsArrangement a b) :
    S a b + 1 / 2 * ∑ i, ((a i : ℝ) - b i) ^ 2 = n * (2 * n + 1) * (4 * n + 1) / 6 := by
  have hsq := sum_sq_add_sum_sq h
  have hexpand : ∑ i, ((a i : ℝ) - b i) ^ 2 =
      ∑ i, (a i : ℝ) ^ 2 + ∑ i, (b i : ℝ) ^ 2 - 2 * S a b := by
    rw [S, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- どの a_i，b_j も異なる。 -/
theorem ne_of_isArrangement {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) (i j : Fin n) :
    a i ≠ b j := by
  have hj : b j ∈ Set.range b := ⟨j, rfl⟩
  rw [h.2.2.2] at hj
  exact fun hij ↦ hj.2 ⟨i, hij⟩

/-- a_i，b_i は異なる自然数だから (a_i - b_i)² ≧ 1 で，∑ (a_i - b_i)² ≧ n。 -/
theorem le_sum_sub_sq {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) :
    (n : ℝ) ≤ ∑ i, ((a i : ℝ) - b i) ^ 2 := by
  have hone (i : Fin n) : (1 : ℝ) ≤ ((a i : ℝ) - b i) ^ 2 := by
    have hne : (a i : ℤ) - b i ≠ 0 :=
      sub_ne_zero.2 (Nat.cast_injective.ne (ne_of_isArrangement h i i))
    have := pow_pos (abs_pos.2 hne) 2
    rw [sq_abs] at this
    exact_mod_cast this
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hone i

/-- a_i = 2i，b_i = 2i - 1（i = 1, …, n）は条件を満たす。 -/
theorem isArrangement_even_odd (n : ℕ) :
    IsArrangement (fun i : Fin n ↦ 2 * (i : ℕ) + 2) fun i ↦ 2 * (i : ℕ) + 1 := by
  refine ⟨fun i ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩,
    fun i j hij ↦ Fin.ext (by simpa using hij),
    fun i j hij ↦ Fin.ext (by simpa using hij), Set.ext fun k ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, fun ⟨j, hj⟩ ↦ by dsimp only at hj; omega⟩
  · rintro ⟨⟨hk₁, hk₂⟩, hk⟩
    -- k が偶数なら a_i = k となる i があるので，k は奇数。
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd k
    · exact absurd ⟨⟨m - 1, by omega⟩, by dsimp only; omega⟩ hk
    · exact ⟨⟨m, by omega⟩, by dsimp only; omega⟩

/-- (2) ∑ a_i b_i の最大値は n(n + 1)(4n - 1)/3。 -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (values n) (n * (n + 1) * (4 * n - 1) / 3) := by
  constructor
  · refine ⟨_, _, isArrangement_even_odd n, ?_⟩
    have h := part1 hn (isArrangement_even_odd n)
    have hsum : ∑ i : Fin n, (((2 * (i : ℕ) + 2 : ℕ) : ℝ) - (2 * (i : ℕ) + 1 : ℕ)) ^ 2 = n := by
      rw [Finset.sum_congr rfl fun i _ ↦ show _ = (1 : ℝ) by push_cast; ring]
      simp
    rw [hsum] at h
    linarith
  · rintro _ ⟨a, b, h, rfl⟩
    have h₁ := part1 hn h
    have h₂ := le_sum_sub_sq h
    linarith

/-- b_i と b_j を取り換えても条件を満たす（b の並べ替えは自由）。 -/
theorem IsArrangement.comp_perm {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b)
    (τ : Equiv.Perm (Fin n)) : IsArrangement a (b ∘ τ) :=
  ⟨h.1, h.2.1, h.2.2.1.comp τ.injective, by rw [τ.surjective.range_comp, h.2.2.2]⟩

/-- a_i < a_j，b_i < b_j のとき，b_i と b_j を取り換えると ∑ a_i b_i は
(a_j - a_i)(b_j - b_i) > 0 だけ減る。 -/
theorem S_swap_lt {n : ℕ} {a b : Fin n → ℕ} {i j : Fin n} (ha : a i < a j) (hb : b i < b j) :
    S a (b ∘ Equiv.swap i j) < S a b := by
  have hij : i ≠ j := fun hij ↦ ha.ne (congrArg a hij)
  have hdiff : S a b - S a (b ∘ Equiv.swap i j) = ((a j : ℝ) - a i) * (b j - b i) := by
    -- i，j 以外の項は打ち消し合う。
    rw [S, S, ← Finset.sum_sub_distrib, Fintype.sum_eq_add i j hij]
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · rintro k ⟨hki, hkj⟩
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]
  have ha' : (a i : ℝ) < a j := by exact_mod_cast ha
  have hb' : (b i : ℝ) < b j := by exact_mod_cast hb
  linarith [mul_pos (sub_pos.2 ha') (sub_pos.2 hb')]

/-- 最小値を与える a_i，b_i は，大小の順が逆：a_i < a_j ならば b_i > b_j。 -/
theorem IsMinimizer.lt_of_lt {n : ℕ} {a b : Fin n → ℕ} (h : IsMinimizer a b) {i j : Fin n}
    (hij : a i < a j) : b j < b i := by
  by_contra! hb
  have hne : b i ≠ b j := h.1.2.2.1.ne fun h' ↦ hij.ne (congrArg a h')
  exact (S_swap_lt hij (lt_of_le_of_ne hb hne)).not_ge
    (h.2.2.2 ⟨a, _, h.1.comp_perm (Equiv.swap i j), h.2.1, rfl⟩)

/-- すべての a_i が奇数ならば，a_i は 1, 3, …, 2n - 1 の並べ替えである：添え字を付け替えると
a_i = 2i - 1（i = 1, …, n）となる。 -/
theorem exists_perm_odd {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) (hodd : ∀ i, Odd (a i)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, a (σ i) = 2 * (i : ℕ) + 1 := by
  have hk (i : Fin n) : ∃ k : Fin n, a i = 2 * (k : ℕ) + 1 := by
    obtain ⟨m, hm⟩ := hodd i
    have := (h.1 i).2
    exact ⟨⟨m, by omega⟩, hm⟩
  choose k hk using hk
  have hinj : k.Injective := fun i j hij ↦ h.2.1 (by rw [hk, hk, hij])
  refine ⟨(Equiv.ofBijective k (Finite.injective_iff_bijective.1 hinj)).symm, fun i ↦ ?_⟩
  rw [hk]
  congr 2
  exact congrArg Fin.val (Equiv.ofBijective_apply_symm_apply k _ i)

/-- すべての a_i が奇数ならば，b_i は偶数 2, 4, …, 2n のどれかである。 -/
theorem exists_eq_even {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) (hodd : ∀ i, Odd (a i))
    (i : Fin n) : ∃ k : Fin n, b i + 2 * (k : ℕ) = 2 * n := by
  obtain ⟨σ, hσ⟩ := exists_perm_odd h hodd
  have hi : b i ∈ Set.range b := ⟨i, rfl⟩
  rw [h.2.2.2] at hi
  obtain ⟨⟨h₁, h₂⟩, -⟩ := hi
  -- b_i が奇数 2m + 1 なら a のどれかと一致してしまう。
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd (b i)
  · exact ⟨⟨n - m, by omega⟩, by dsimp only; omega⟩
  · exact absurd ((hσ ⟨m, by omega⟩).trans hm.symm) (ne_of_isArrangement h _ i)

/-- すべての a_i が奇数で，b_i の大小の順が a_i の逆ならば，添え字を付け替えると
a_i = 2i - 1，b_i = 2n + 2 - 2i（i = 1, …, n）となる。 -/
theorem exists_perm_of_anti {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b)
    (hodd : ∀ i, Odd (a i)) (hanti : ∀ i j, a i < a j → b j < b i) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      a (σ i) = 2 * (i : ℕ) + 1 ∧ b (σ i) + 2 * (i : ℕ) = 2 * n := by
  obtain ⟨σ, hσ⟩ := exists_perm_odd h hodd
  choose k hk using fun i ↦ exists_eq_even h hodd (σ i)
  -- k は {0, …, n - 1} からそれ自身への単調増加な写像だから，恒等写像。
  have hmono : StrictMono k := fun i j hij ↦ by
    have := hanti (σ i) (σ j) (by rw [hσ, hσ]; omega)
    have := hk i
    have := hk j
    omega
  have hid : k = id := (StrictMono.range_inj_of_wellFoundedLT hmono strictMono_id).1 (by
    rw [(Finite.injective_iff_surjective.1 hmono.injective).range_eq, Set.range_id])
  refine ⟨σ, fun i ↦ ⟨hσ i, ?_⟩⟩
  simpa [hid] using hk i

/-- a_i = 2i - 1，b_i = 2n + 2 - 2i のとき ∑ a_i b_i = n(n + 1)(2n + 1)/3。 -/
theorem S_eq_of_perm {n : ℕ} {a b : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, a (σ i) = 2 * (i : ℕ) + 1 ∧ b (σ i) + 2 * (i : ℕ) = 2 * n) :
    S a b = n * (n + 1) * (2 * n + 1) / 3 := by
  have hterm (i : Fin n) : (a (σ i) : ℝ) * b (σ i) =
      -4 * ((1 + i : ℕ) : ℝ) ^ 2 + (4 * n + 6) * ((1 + i : ℕ) : ℝ) - (2 * n + 2) := by
    have hb : (b (σ i) : ℝ) = 2 * n - 2 * (i : ℕ) :=
      eq_sub_of_add_eq (by exact_mod_cast (hσ i).2)
    rw [(hσ i).1, hb]
    push_cast
    ring
  -- i = 1, …, n の和に直して，∑ i，∑ i² の公式を使う。
  have hsum : S a b = ∑ k ∈ Finset.Icc 1 n, (-4 * (k : ℝ) ^ 2 + (4 * n + 6) * k - (2 * n + 2)) := by
    rw [S, ← Equiv.sum_comp σ, Finset.sum_congr rfl fun i _ ↦ hterm i,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ -4 * ((1 + k : ℕ) : ℝ) ^ 2 + (4 * n + 6) * ((1 + k : ℕ) : ℝ) - (2 * n + 2)) n
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    NyushiMath.sum_Icc_sq, NyushiMath.sum_Icc_id, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- a_i = 2i - 1，b_i = 2n + 2 - 2i のとき，1/(a_i(2n - 1 - b_i)) = 1/((2i - 1)(2i - 3))
= (1/2)(1/(2i - 3) - 1/(2i - 1)) だから，和は -n/(2n - 1)。 -/
theorem sum_one_div_of_perm {n : ℕ} {a b : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, a (σ i) = 2 * (i : ℕ) + 1 ∧ b (σ i) + 2 * (i : ℕ) = 2 * n) :
    ∑ i, 1 / ((a i : ℝ) * (2 * n - 1 - b i)) = -n / (2 * n - 1) := by
  -- 2k - 1 は奇数だから 0 でない。
  have hne (k : ℕ) : 2 * (k : ℝ) - 1 ≠ 0 := by
    intro hk
    have : 2 * k = 1 := by exact_mod_cast sub_eq_zero.1 hk
    omega
  have hterm (i : Fin n) : 1 / ((a (σ i) : ℝ) * (2 * n - 1 - b (σ i))) =
      1 / 2 * (1 / (2 * ((i : ℕ) : ℝ) - 1) - 1 / (2 * (((i : ℕ) + 1 : ℕ) : ℝ) - 1)) := by
    have hb : (b (σ i) : ℝ) = 2 * n - 2 * (i : ℕ) :=
      eq_sub_of_add_eq (by exact_mod_cast (hσ i).2)
    have h₁ := hne i
    have h₂ : 2 * ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h₃ : 2 * (((i : ℕ) + 1 : ℕ) : ℝ) - 1 = 2 * ((i : ℕ) : ℝ) + 1 := by push_cast; ring
    have h₄ : 2 * (n : ℝ) - 1 - (2 * n - 2 * (i : ℕ)) = 2 * ((i : ℕ) : ℝ) - 1 := by ring
    rw [(hσ i).1, hb, h₄, h₃]
    push_cast
    field_simp
    ring
  have hn' := hne n
  rw [← Equiv.sum_comp σ, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range
      (fun k ↦ 1 / (2 * (k : ℝ) - 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) - 1)) n,
    Finset.sum_range_sub' fun k : ℕ ↦ 1 / (2 * (k : ℝ) - 1)]
  rw [Nat.cast_zero, mul_zero, zero_sub]
  field_simp
  ring

/-- a_i = 2i - 1，b_i = 2n + 2 - 2i（i = 1, …, n）は条件を満たす。 -/
theorem isArrangement_odd_even (n : ℕ) :
    IsArrangement (fun i : Fin n ↦ 2 * (i : ℕ) + 1) fun i ↦ 2 * (n - i) := by
  refine ⟨fun i ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩,
    fun i j hij ↦ Fin.ext (by simpa using hij),
    fun i j hij ↦ Fin.ext (by dsimp only at hij; omega), Set.ext fun k ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, fun ⟨j, hj⟩ ↦ by dsimp only at hj; omega⟩
  · rintro ⟨⟨hk₁, hk₂⟩, hk⟩
    -- k が奇数なら a_i = k となる i があるので，k は偶数。
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd k
    · exact ⟨⟨n - m, by omega⟩, by dsimp only; omega⟩
    · exact absurd ⟨⟨m, by omega⟩, by dsimp only; omega⟩ hk

/-- a_i，b_i の取り方は有限通りだから，(3) の最小値は存在する。 -/
theorem exists_isMinimizer (n : ℕ) : ∃ a b : Fin n → ℕ, IsMinimizer a b := by
  have hfin : (oddValues n).Finite := by
    have hbox : {f : Fin n → ℕ | ∀ i, f i ∈ Set.Icc 1 (2 * n)}.Finite :=
      Set.Finite.pi' fun _ ↦ Set.finite_Icc _ _
    refine (hbox.image2 S hbox).subset ?_
    rintro _ ⟨a, b, h, -, rfl⟩
    refine ⟨a, h.1, b, fun i ↦ ?_, rfl⟩
    have hi : b i ∈ Set.range b := ⟨i, rfl⟩
    rw [h.2.2.2] at hi
    exact hi.1
  have hne : (oddValues n).Nonempty :=
    ⟨_, _, _, isArrangement_odd_even n, fun i ↦ ⟨i, rfl⟩, rfl⟩
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image _ id hfin hne
  obtain ⟨a, b, h, hodd, rfl⟩ := hs
  exact ⟨a, b, h, hodd, ⟨a, b, h, hodd, rfl⟩, hmin⟩

/-- (3) すべての a_i が奇数という条件のもとで，∑ a_i b_i の最小値は n(n + 1)(2n + 1)/3 であり，
最小値を与える a_i，b_i に対し ∑ 1/(a_i(2n - 1 - b_i)) = -n/(2n - 1)。 -/
theorem part3 {n : ℕ} (_hn : 1 ≤ n) :
    IsLeast (oddValues n) (n * (n + 1) * (2 * n + 1) / 3) ∧
      ∀ a b : Fin n → ℕ, IsMinimizer a b →
        ∑ i, 1 / ((a i : ℝ) * (2 * n - 1 - b i)) = -n / (2 * n - 1) := by
  constructor
  · obtain ⟨a, b, h⟩ := exists_isMinimizer n
    obtain ⟨σ, hσ⟩ := exists_perm_of_anti h.1 h.2.1 fun _ _ ↦ h.lt_of_lt
    exact S_eq_of_perm hσ ▸ h.2.2
  · intro a b h
    obtain ⟨σ, hσ⟩ := exists_perm_of_anti h.1 h.2.1 fun _ _ ↦ h.lt_of_lt
    exact sum_one_div_of_perm hσ

namespace Alt.SumSq

/-- ∑ (a_i + b_i) = 1 + 2 + … + 2n = n(2n + 1)。 -/
theorem sum_add {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) :
    ∑ i, ((a i : ℝ) + b i) = n * (2 * n + 1) := by
  rw [Finset.sum_add_distrib, sum_add_sum h fun k ↦ (k : ℝ), NyushiMath.sum_Icc_id]
  push_cast
  ring

/-- ∑ a_i b_i = n(n + 1)(2n + 1)/3 + (1/2) ∑ (a_i + b_i - (2n + 1))²。 -/
theorem S_eq {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) :
    S a b = n * (n + 1) * (2 * n + 1) / 3 + 1 / 2 * ∑ i, ((a i : ℝ) + b i - (2 * n + 1)) ^ 2 := by
  have hsq := sum_sq_add_sum_sq h
  have hexpand : ∑ i, ((a i : ℝ) + b i - (2 * n + 1)) ^ 2 =
      (∑ i, (a i : ℝ) ^ 2 + ∑ i, (b i : ℝ) ^ 2) + 2 * S a b
        - 2 * (2 * n + 1) * ∑ i, ((a i : ℝ) + b i) + n * (2 * n + 1) ^ 2 := by
    have hconst : (n : ℝ) * (2 * n + 1) ^ 2 = ∑ _i : Fin n, (2 * (n : ℝ) + 1) ^ 2 := by simp
    rw [S, hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsq, sum_add h] at hexpand
  linarith

/-- (3) 別解（a_i + b_i の平方の和）：すべての a_i が奇数という条件のもとで，∑ a_i b_i の最小値は
n(n + 1)(2n + 1)/3 であり，最小値を与える a_i，b_i に対し
∑ 1/(a_i(2n - 1 - b_i)) = -n/(2n - 1)。 -/
theorem part3 {n : ℕ} (_hn : 1 ≤ n) :
    IsLeast (oddValues n) (n * (n + 1) * (2 * n + 1) / 3) ∧
      ∀ a b : Fin n → ℕ, IsMinimizer a b →
        ∑ i, 1 / ((a i : ℝ) * (2 * n - 1 - b i)) = -n / (2 * n - 1) := by
  have hleast : IsLeast (oddValues n) (n * (n + 1) * (2 * n + 1) / 3) := by
    constructor
    · refine ⟨_, _, isArrangement_odd_even n, fun i ↦ ⟨i, rfl⟩, ?_⟩
      exact S_eq_of_perm (σ := Equiv.refl _) fun i ↦ ⟨rfl, by dsimp; omega⟩
    · rintro _ ⟨a, b, h, -, rfl⟩
      rw [S_eq h]
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        sq_nonneg ((a i : ℝ) + b i - (2 * n + 1))
      linarith
  refine ⟨hleast, fun a b h ↦ ?_⟩
  -- 最小となるのは，すべての i で a_i + b_i = 2n + 1 のとき。
  have hzero : ∑ i, ((a i : ℝ) + b i - (2 * n + 1)) ^ 2 = 0 := by
    linarith [S_eq h.1, h.2.2.unique hleast]
  have hab (i : Fin n) : a i + b i = 2 * n + 1 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 hzero i (Finset.mem_univ i)
    exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  obtain ⟨σ, hσ⟩ := exists_perm_odd h.1 h.2.1
  exact sum_one_div_of_perm fun i ↦ ⟨hσ i, by have := hab (σ i); have := hσ i; omega⟩

end Alt.SumSq

namespace Alt.Rearrangement

/-- 並べ替え不等式：すべての a_i が奇数ならば ∑ a_i b_i ≧ n(n + 1)(2n + 1)/3 で，
等号が成り立つならば b_i の大小の順は a_i の逆である。 -/
theorem le_S_and_anti {n : ℕ} {a b : Fin n → ℕ} (h : IsArrangement a b) (hodd : ∀ i, Odd (a i)) :
    (n : ℝ) * (n + 1) * (2 * n + 1) / 3 ≤ S a b ∧
      (S a b = n * (n + 1) * (2 * n + 1) / 3 → ∀ i j, a i < a j → b j < b i) := by
  obtain ⟨σ, hσ⟩ := exists_perm_odd h hodd
  choose k hk using fun i ↦ exists_eq_even h hodd (σ i)
  have hinj : k.Injective := fun i j hij ↦ by
    have hi := hk i
    have hj := hk j
    rw [hij] at hi
    exact σ.injective (h.2.2.1 (by omega))
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective k (Finite.injective_iff_bijective.1 hinj)
  -- f は小さい順，g は大きい順で，a，b は並べ替えて f，g ∘ ρ。
  let f : Fin n → ℝ := fun i ↦ ((2 * (i : ℕ) + 1 : ℕ) : ℝ)
  let g : Fin n → ℝ := fun i ↦ ((2 * (n - i) : ℕ) : ℝ)
  have hfg : Antivary f g := by
    refine Monotone.antivary (fun i j hij ↦ ?_) fun i j hij ↦ ?_ <;>
    · have : (i : ℕ) ≤ j := hij
      simp only [f, g, Nat.cast_le]
      omega
  have hmin : ∑ i, f i * g i = n * (n + 1) * (2 * n + 1) / 3 :=
    S_eq_of_perm (a := fun i ↦ 2 * (i : ℕ) + 1) (b := fun i ↦ 2 * (n - i)) (σ := Equiv.refl _)
      fun i ↦ ⟨rfl, by dsimp; omega⟩
  have hf (i : Fin n) : (a (σ i) : ℝ) = f i := congrArg Nat.cast (hσ i)
  have hg (i : Fin n) : (b (σ i) : ℝ) = g (ρ i) :=
    congrArg Nat.cast (show b (σ i) = 2 * (n - k i) by have := hk i; omega)
  have hS : S a b = ∑ i, f i * g (ρ i) := by
    rw [S, ← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hf, hg]
  rw [hS, ← hmin]
  refine ⟨hfg.sum_mul_le_sum_mul_comp_perm, fun heq i j hij ↦ ?_⟩
  have hanti := hfg.sum_mul_eq_sum_mul_comp_perm_iff.1 heq
  by_contra! hb
  have hne : b i ≠ b j := h.2.2.1.ne fun h' ↦ hij.ne (congrArg a h')
  have hlt : g (ρ (σ.symm i)) < g (ρ (σ.symm j)) := by
    rw [← hg, ← hg, σ.apply_symm_apply, σ.apply_symm_apply]
    exact_mod_cast lt_of_le_of_ne hb hne
  have hle := hanti hlt
  rw [← hf, ← hf, σ.apply_symm_apply, σ.apply_symm_apply, Nat.cast_le] at hle
  omega

/-- (3) 別解（並べ替え不等式）：すべての a_i が奇数という条件のもとで，∑ a_i b_i の最小値は
n(n + 1)(2n + 1)/3 であり，最小値を与える a_i，b_i に対し
∑ 1/(a_i(2n - 1 - b_i)) = -n/(2n - 1)。 -/
theorem part3 {n : ℕ} (_hn : 1 ≤ n) :
    IsLeast (oddValues n) (n * (n + 1) * (2 * n + 1) / 3) ∧
      ∀ a b : Fin n → ℕ, IsMinimizer a b →
        ∑ i, 1 / ((a i : ℝ) * (2 * n - 1 - b i)) = -n / (2 * n - 1) := by
  have hleast : IsLeast (oddValues n) (n * (n + 1) * (2 * n + 1) / 3) := by
    constructor
    · refine ⟨_, _, isArrangement_odd_even n, fun i ↦ ⟨i, rfl⟩, ?_⟩
      exact S_eq_of_perm (σ := Equiv.refl _) fun i ↦ ⟨rfl, by dsimp; omega⟩
    · rintro _ ⟨a, b, h, hodd, rfl⟩
      exact (le_S_and_anti h hodd).1
  refine ⟨hleast, fun a b h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_anti h.1 h.2.1
    ((le_S_and_anti h.1 h.2.1).2 (h.2.2.unique hleast))
  exact sum_one_div_of_perm hσ

end Alt.Rearrangement

end NyushiMath.TUS.Y2025.SciCommon.Problem02
