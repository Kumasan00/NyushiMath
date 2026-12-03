module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/MedDent/Problem02/README.md)

項数 n の数列 a_1, a_2, …, a_n を `a : Fin n → ℕ` で表す。`a i` は第 i + 1 項。
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.MedDent.Problem02

/-- (C1) 各項は 1 以上 6 以下の自然数である。 -/
def C1 {n : ℕ} (a : Fin n → ℕ) : Prop := ∀ i, 1 ≤ a i ∧ a i ≤ 6

/-- (C2) どの 2 項の和も 7 にならない（異なる 2 項 a_i, a_j（i ≠ j）の和）。 -/
def C2 {n : ℕ} (a : Fin n → ℕ) : Prop := ∀ i j, i ≠ j → a i + a j ≠ 7

/-- (C3) 各項の値のうち，異なるものがちょうど 2 種類である。 -/
def C3 {n : ℕ} (a : Fin n → ℕ) : Prop := (Set.range a).ncard = 2

/-- 項数 n の数列のうち (C1)，(C2) を満たすものの総数 p_n。 -/
noncomputable def p (n : ℕ) : ℕ := {a : Fin n → ℕ | C1 a ∧ C2 a}.ncard

/-- 項数 n の数列のうち (C1)，(C2)，(C3) を満たすものの総数 q_n。 -/
noncomputable def q (n : ℕ) : ℕ := {a : Fin n → ℕ | C1 a ∧ C2 a ∧ C3 a}.ncard

/-- 値の集合が T に一致する数列の全体は，各項が T に属し像が T に一致する数列の有限集合に等しい。 -/
theorem setOf_range_eq (n : ℕ) (T : Finset ℕ) :
    {a : Fin n → ℕ | Set.range a = ↑T} =
      ↑((Fintype.piFinset fun _ : Fin n ↦ T).filter fun a ↦ Finset.univ.image a = T) := by
  ext a
  have hr : Set.range a = ↑(Finset.univ.image a) := by simp
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Fintype.mem_piFinset, hr, Finset.coe_inj]
  constructor
  · intro h
    exact ⟨fun i ↦ h ▸ Finset.mem_image_of_mem a (Finset.mem_univ i), h⟩
  · exact fun h ↦ h.2

/-- 値の集合で数列を分類する：値の集合が 𝒜 のいずれかに一致する数列の総数は，
𝒜 の各集合 T について「値の集合が T である数列の総数」を足したもの。 -/
theorem ncard_exists_range_eq (n : ℕ) (𝒜 : Finset (Finset ℕ)) :
    {a : Fin n → ℕ | ∃ T ∈ 𝒜, Set.range a = ↑T}.ncard =
      ∑ T ∈ 𝒜, {a : Fin n → ℕ | Set.range a = ↑T}.ncard := by
  have h : {a : Fin n → ℕ | ∃ T ∈ 𝒜, Set.range a = ↑T} =
      ↑(𝒜.biUnion fun T ↦
        (Fintype.piFinset fun _ : Fin n ↦ T).filter fun a ↦ Finset.univ.image a = T) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, exists_prop]
    exact exists_congr fun T ↦ and_congr_right fun _ ↦ Set.ext_iff.mp (setOf_range_eq n T) a
  rw [h, Set.ncard_coe_finset, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun T _ ↦ by rw [setOf_range_eq, Set.ncard_coe_finset]
  · intro T _ T' _ hTT'
    rw [Function.onFun, Finset.disjoint_left]
    intro a h h'
    rw [Finset.mem_filter] at h h'
    exact hTT' (h.2.symm.trans h'.2)

/-- 各項が S に属する項数 n の数列は |S|^n 通り。 -/
theorem ncard_range_subset (n : ℕ) (S : Finset ℕ) :
    {a : Fin n → ℕ | Set.range a ⊆ ↑S}.ncard = S.card ^ n := by
  have h : {a : Fin n → ℕ | Set.range a ⊆ ↑S} = ↑(Fintype.piFinset fun _ : Fin n ↦ S) := by
    ext a
    simp [Set.range_subset_iff]
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- 各項が S に属する数列を値の集合で分類すると，S の部分集合 T についての和が |S|^n になる。 -/
theorem sum_powerset_ncard_range_eq (n : ℕ) (S : Finset ℕ) :
    ∑ T ∈ S.powerset, {a : Fin n → ℕ | Set.range a = ↑T}.ncard = S.card ^ n := by
  rw [← ncard_exists_range_eq, ← ncard_range_subset]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Finset.mem_powerset]
  constructor
  · rintro ⟨T, hT, h⟩
    rw [h]
    exact_mod_cast hT
  · intro h
    refine ⟨Finset.univ.image a, ?_, by simp⟩
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact h ⟨i, rfl⟩

/-- 1 元集合 {x} の部分集合は ∅ と {x} の 2 つ。 -/
theorem sum_powerset_singleton (f : Finset ℕ → ℕ) (x : ℕ) :
    ∑ t ∈ ({x} : Finset ℕ).powerset, f t = f ∅ + f {x} := by
  have h := Finset.sum_powerset_insert (Finset.notMem_empty x) f
  simpa using h

/-- n ≥ 1 のとき，値の集合が空である数列はない。 -/
theorem ncard_range_eq_empty {n : ℕ} (hn : 0 < n) :
    {a : Fin n → ℕ | Set.range a = ↑(∅ : Finset ℕ)}.ncard = 0 := by
  have h : {a : Fin n → ℕ | Set.range a = ↑(∅ : Finset ℕ)} = ∅ := by
    ext a
    simp only [Finset.coe_empty, Set.range_eq_empty_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_isEmpty_iff]
    exact ⟨⟨0, hn⟩⟩
  rw [h, Set.ncard_empty]

/-- n ≥ 1 のとき，1 種類の値 x だけからなる数列は 1 通り。 -/
theorem ncard_range_eq_singleton {n : ℕ} (hn : 0 < n) (x : ℕ) :
    {a : Fin n → ℕ | Set.range a = ↑({x} : Finset ℕ)}.ncard = 1 := by
  have h := sum_powerset_ncard_range_eq n {x}
  rw [sum_powerset_singleton, ncard_range_eq_empty hn] at h
  simpa using h

/-- n ≥ 1 のとき，異なる 2 数 x, y のいずれもが現れ，それ以外は現れない数列は 2^n - 2 通り
（x, y のいずれかを項とする 2^n 通りから，すべての項が等しい 2 通りを除く）。 -/
theorem ncard_range_eq_pair {n : ℕ} (hn : 0 < n) {x y : ℕ} (hxy : x ≠ y) :
    {a : Fin n → ℕ | Set.range a = ↑({x, y} : Finset ℕ)}.ncard + 2 = 2 ^ n := by
  have h := sum_powerset_ncard_range_eq n {x, y}
  rw [Finset.sum_powerset_insert (by simpa using hxy), sum_powerset_singleton,
    sum_powerset_singleton, Finset.card_pair hxy] at h
  simp only [Finset.insert_empty, ncard_range_eq_empty hn,
    ncard_range_eq_singleton hn] at h
  omega

/-- n ≥ 1 のとき，異なる 3 数 x, y, z のいずれもが現れ，それ以外は現れない数列は
3^n - 3(2^n - 2) - 3 通り。 -/
theorem ncard_range_eq_triple {n : ℕ} (hn : 0 < n) {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    ({a : Fin n → ℕ | Set.range a = ↑({x, y, z} : Finset ℕ)}.ncard : ℤ) =
      3 ^ n - 3 * 2 ^ n + 3 := by
  have h := sum_powerset_ncard_range_eq n {x, y, z}
  have hx : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
  have hy : y ∉ ({z} : Finset ℕ) := by simpa using hyz
  rw [Finset.sum_powerset_insert hx, Finset.sum_powerset_insert hy,
    Finset.sum_powerset_insert hy, sum_powerset_singleton, sum_powerset_singleton,
    sum_powerset_singleton, sum_powerset_singleton, Finset.card_insert_of_notMem hx,
    Finset.card_pair hyz] at h
  simp only [Finset.insert_empty, ncard_range_eq_empty hn,
    ncard_range_eq_singleton hn] at h
  have h₁ := ncard_range_eq_pair hn hyz
  have h₂ := ncard_range_eq_pair hn hxy
  have h₃ := ncard_range_eq_pair hn hxz
  rw [show (2 : ℕ) + 1 = 3 from rfl] at h
  have e : {a : Fin n → ℕ | Set.range a = ↑({x, y, z} : Finset ℕ)}.ncard + 3 * 2 ^ n =
      3 ^ n + 3 := by
    omega
  have e' : ({a : Fin n → ℕ | Set.range a = ↑({x, y, z} : Finset ℕ)}.ncard : ℤ) + 3 * 2 ^ n =
      3 ^ n + 3 := by
    exact_mod_cast e
  linarith

/-- (C1)，(C2) を満たすことは，値の集合が「1 以上 6 以下で，どの 2 数（同じ数どうしも含む）の和も
7 でない」集合であることと同値（同じ数どうしの和は偶数なので 7 にならない）。 -/
theorem C1_and_C2_iff {n : ℕ} (a : Fin n → ℕ) :
    C1 a ∧ C2 a ↔ ∃ T ∈ (Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7,
      Set.range a = ↑T := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Finset.univ.image a, ?_, by simp⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (h1 i)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hij : i = j
      · subst hij
        omega
      · exact h2 i j hij
  · rintro ⟨T, hT, hr⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    have hmem : ∀ i, a i ∈ T := fun i ↦ by
      have : a i ∈ Set.range a := ⟨i, rfl⟩
      rw [hr] at this
      exact this
    exact ⟨fun i ↦ Finset.mem_Icc.mp (hT.1 (hmem i)), fun i j _ ↦ hT.2 _ (hmem i) _ (hmem j)⟩

/-- (C1)，(C2)，(C3) を満たすことは，値の集合が (C1)，(C2) の条件を満たす 2 元集合であることと
同値。 -/
theorem C1_and_C2_and_C3_iff {n : ℕ} (a : Fin n → ℕ) :
    C1 a ∧ C2 a ∧ C3 a ↔
      ∃ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
        fun T ↦ T.card = 2, Set.range a = ↑T := by
  rw [← and_assoc, C1_and_C2_iff, C3]
  constructor
  · rintro ⟨⟨T, hT, h⟩, h3⟩
    rw [h, Set.ncard_coe_finset] at h3
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, h3⟩, h⟩
  · rintro ⟨T, hT, h⟩
    rw [Finset.mem_filter] at hT
    exact ⟨⟨T, hT.1, h⟩, by rw [h, Set.ncard_coe_finset, hT.2]⟩

/-- 値の集合で分類すると，p_n は (C1)，(C2) を満たす値の集合 T についての
「値の集合が T である数列の総数」の和。 -/
theorem p_eq_sum (n : ℕ) :
    p n = ∑ T ∈ (Finset.Icc 1 6).powerset.filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7),
      {a : Fin n → ℕ | Set.range a = ↑T}.ncard := by
  rw [p, ← ncard_exists_range_eq]
  exact congrArg Set.ncard (Set.ext fun a ↦ C1_and_C2_iff a)

/-- 値の集合で分類すると，q_n は (C1)，(C2) を満たす 2 元の値の集合 T についての
「値の集合が T である数列の総数」の和。 -/
theorem q_eq_sum (n : ℕ) :
    q n = ∑ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      (fun T ↦ T.card = 2), {a : Fin n → ℕ | Set.range a = ↑T}.ncard := by
  rw [q, ← ncard_exists_range_eq]
  exact congrArg Set.ncard (Set.ext fun a ↦ C1_and_C2_and_C3_iff a)

/-- 1 以上 6 以下で和が 7 にならない値 1 つの選び方は 6 通り。 -/
theorem card_admissible_one :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = 1).card = 6 := by
  decide

/-- 1 以上 6 以下で和が 7 にならない異なる 2 数の選び方は ₆C₂ - 3 = 12 通り。 -/
theorem card_admissible_two :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = 2).card = 12 := by
  decide

/-- 1 以上 6 以下でどの 2 数の和も 7 にならない異なる 3 数の選び方は 8 通り。 -/
theorem card_admissible_three :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = 3).card = 8 := by
  decide

/-- 値の集合として空集合は 1 通り（n ≥ 1 では数列が存在しない）。 -/
theorem card_admissible_zero :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = 0).card = 1 := by
  decide

/-- 1 以上 6 以下で，どの 2 数の和も 7 にならない数の集合は 3 個以下の数からなる
（4 種類以上の値が現れると，いずれか 2 項の和が 7 になる）。 -/
theorem card_lt_four_of_admissible :
    ∀ T ∈ (Finset.Icc 1 6).powerset.filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7),
      T.card ∈ Finset.range 4 := by
  decide

/-- 値の種類の数 m = 1, 2, 3 で分類して足し合わせると，p_n = 6 + 12(2^n - 2) + 8(3^n - 3・2^n + 3)
= 8・3^n - 12・2^n + 6（m ≥ 4 の数列はない）。 -/
theorem p_eq (n : ℕ) (hn : 2 ≤ n) : (p n : ℤ) = 8 * 3 ^ n - 12 * 2 ^ n + 6 := by
  have hn' : 0 < n := by omega
  rw [p_eq_sum, Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to card_lt_four_of_admissible]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 : ∀ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      (fun T ↦ T.card = 0), ({a : Fin n → ℕ | Set.range a = ↑T}.ncard : ℤ) = 0 := by
    intro T hT
    rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hT).2, ncard_range_eq_empty hn']
    rfl
  have h1 : ∀ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      (fun T ↦ T.card = 1), ({a : Fin n → ℕ | Set.range a = ↑T}.ncard : ℤ) = 1 := by
    intro T hT
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
    rw [ncard_range_eq_singleton hn']
    rfl
  have h2 : ∀ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      (fun T ↦ T.card = 2), ({a : Fin n → ℕ | Set.range a = ↑T}.ncard : ℤ) = 2 ^ n - 2 := by
    intro T hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hT).2
    have h : ({a : Fin n → ℕ | Set.range a = ↑({x, y} : Finset ℕ)}.ncard : ℤ) + 2 = 2 ^ n := by
      exact_mod_cast ncard_range_eq_pair hn' hxy
    linarith
  have h3 : ∀ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      (fun T ↦ T.card = 3),
      ({a : Fin n → ℕ | Set.range a = ↑T}.ncard : ℤ) = 3 ^ n - 3 * 2 ^ n + 3 := by
    intro T hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_filter.mp hT).2
    exact ncard_range_eq_triple hn' hxy hxz hyz
  rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_congr rfl h3]
  simp only [Finset.sum_const, card_admissible_one, card_admissible_two,
    card_admissible_three, nsmul_eq_mul]
  push_cast
  ring

/-- (1) p_2 = 30，p_3 = 126。 -/
theorem part1 : p 2 = 30 ∧ p 3 = 126 := by
  have h2 := p_eq 2 le_rfl
  have h3 := p_eq 3 (by norm_num)
  norm_num at h2 h3
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- (2) q_n = 12(2^n - 2)。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (q n : ℤ) = 12 * (2 ^ n - 2) := by
  have h2 : ∀ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      (fun T ↦ T.card = 2), ({a : Fin n → ℕ | Set.range a = ↑T}.ncard : ℤ) = 2 ^ n - 2 := by
    intro T hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hT).2
    have h : ({a : Fin n → ℕ | Set.range a = ↑({x, y} : Finset ℕ)}.ncard : ℤ) + 2 = 2 ^ n := by
      exact_mod_cast ncard_range_eq_pair (by omega) hxy
    linarith
  rw [q_eq_sum, Nat.cast_sum, Finset.sum_congr rfl h2, Finset.sum_const, card_admissible_two,
    nsmul_eq_mul]
  push_cast
  ring

/-- (3) p_n = 8・3^n - 12・2^n + 6。 -/
theorem part3 (n : ℕ) (hn : 2 ≤ n) : (p n : ℤ) = 8 * 3 ^ n - 12 * 2 ^ n + 6 := by
  exact p_eq n hn

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem02
