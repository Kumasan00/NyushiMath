module

public import Mathlib
public import NyushiMath.Nagoya.Y2026.Common.CoprimeTriples.Solution

/-!
# 名古屋大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Science/Problem03/README.md)

(1)(2) は文系 第2問 (1)(3) と共通。条件 (∗) と (1)(2) は `NyushiMath.Nagoya.Y2026.Common.CoprimeTriples` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Science.Problem03

open scoped Nat
open NyushiMath.Nagoya.Y2026.Common.CoprimeTriples

/-- (1) 条件 (∗) かつ abc = 120，a ≤ b ≤ c をみたす組 (a, b, c) は
(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)。 -/
theorem part1 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      {(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)} :=
  Common.CoprimeTriples.part1

/-- (2) N ≥ 2 のとき，条件 (∗) かつ abc = N! をみたす組 (a, b, c) の個数は 3^m
（m は N 以下の素数の個数）。 -/
theorem part2 (N : ℕ) (hN : 2 ≤ N) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ)}.ncard =
      3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard :=
  Common.CoprimeTriples.part2 N hN

/-- 条件 (∗) は a と b を入れ替えても成り立つ。 -/
theorem cond_swap₁₂ {a b c : ℤ} (h : Cond a b c) : Cond b a c := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  exact ⟨hb, ha, hc, Int.gcd_comm a b ▸ hab, hbc, hac⟩

/-- 条件 (∗) は b と c を入れ替えても成り立つ。 -/
theorem cond_swap₂₃ {a b c : ℤ} (h : Cond a b c) : Cond a c b := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  exact ⟨ha, hc, hb, hac, hab, Int.gcd_comm b c ▸ hbc⟩

/-- 条件 (∗) は a, b, c を並べ替えても変わらない。 -/
theorem cond_perm (a b c : ℤ) :
    (Cond a c b ↔ Cond a b c) ∧ (Cond b a c ↔ Cond a b c) ∧ (Cond c a b ↔ Cond a b c) ∧
      (Cond b c a ↔ Cond a b c) ∧ (Cond c b a ↔ Cond a b c) :=
  ⟨⟨cond_swap₂₃, cond_swap₂₃⟩, ⟨cond_swap₁₂, cond_swap₁₂⟩,
    ⟨fun h ↦ cond_swap₂₃ (cond_swap₁₂ h), fun h ↦ cond_swap₁₂ (cond_swap₂₃ h)⟩,
    ⟨fun h ↦ cond_swap₁₂ (cond_swap₂₃ h), fun h ↦ cond_swap₂₃ (cond_swap₁₂ h)⟩,
    ⟨fun h ↦ cond_swap₁₂ (cond_swap₂₃ (cond_swap₁₂ h)),
      fun h ↦ cond_swap₁₂ (cond_swap₂₃ (cond_swap₁₂ h))⟩⟩

/-- 条件 (∗) のもとで a = b ならば a = 1（a と a の最大公約数は a）。 -/
theorem eq_one_of_cond_of_eq {a b c : ℤ} (h : Cond a b c) (hab : a = b) : a = 1 := by
  obtain ⟨ha, -, -, h, -, -⟩ := h
  subst hab
  rw [Int.gcd_self] at h
  omega

/-- 条件 (∗) かつ abc = n のとき，a, b, c のうち2つが等しければ，その2つは 1 で，
組は (1, 1, n), (1, n, 1), (n, 1, 1) のいずれか。 -/
theorem mem_of_cond_of_not_distinct {a b c n : ℤ} (h : Cond a b c) (hp : a * b * c = n)
    (hd : a = b ∨ a = c ∨ b = c) : (a, b, c) ∈ ({(1, 1, n), (1, n, 1), (n, 1, 1)} : Set _) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rcases hd with hd | hd | hd
  · have ha := eq_one_of_cond_of_eq h hd
    subst ha; subst hd
    left; simp_all
  · have ha := eq_one_of_cond_of_eq (cond_swap₂₃ h) hd
    subst ha; subst hd
    right; left; simp_all
  · have hb := eq_one_of_cond_of_eq (cond_swap₂₃ (cond_swap₁₂ h)) hd
    subst hb; subst hd
    right; right; simp_all

/-- n > 1 のとき，条件 (∗) かつ abc = n，a ≤ b ≤ c をみたす組は，(1, 1, n) と，
a < b < c をみたす組。 -/
theorem sorted_eq_insert {n : ℤ} (hn : 1 < n) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      insert (1, 1, n) {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 < t.2.1 ∧ t.2.1 < t.2.2} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hp, h₁, h₂⟩
    by_cases hd : a = b ∨ a = c ∨ b = c
    · have := mem_of_cond_of_not_distinct h hp hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
      left; omega
    · right; exact ⟨h, hp, by omega, by omega⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨h, hp, h₁, h₂⟩)
    · exact ⟨⟨le_rfl, le_rfl, hn.le, by simp, by simp, by simp⟩, by ring, le_rfl, hn.le⟩
    · exact ⟨h, hp, h₁.le, h₂.le⟩

/-- n > 1 のとき，a ≤ b ≤ c をみたす組の個数は，a < b < c をみたす組の個数に 1 を足したもの。 -/
theorem encard_sorted {n : ℤ} (hn : 1 < n) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}.encard =
      {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 < t.2.1 ∧ t.2.1 < t.2.2}.encard + 1 := by
  rw [sorted_eq_insert hn, Set.encard_insert_of_notMem]
  simp

/-- n ≠ 1 のとき，(1, 1, n), (1, n, 1), (n, 1, 1) は相異なる3組。 -/
theorem encard_three {n : ℤ} (hn : n ≠ 1) :
    ({(1, 1, n), (1, n, 1), (n, 1, 1)} : Set (ℤ × ℤ × ℤ)).encard = 3 := by
  rw [Set.encard_insert_of_notMem, Set.encard_pair]
  · rfl
  · simp [Ne.symm hn]
  · simp [Ne.symm hn]

/-- 条件 (∗) かつ abc = n をみたす組は，a, b, c のうち2つが等しい (1, 1, n), (1, n, 1),
(n, 1, 1) と，a, b, c が互いに異なる組に分かれる。 -/
theorem set_eq_union {n : ℤ} (hn : 1 < n) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n} =
      {(1, 1, n), (1, n, 1), (n, 1, 1)} ∪
        {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hp⟩
    by_cases hd : a = b ∨ a = c ∨ b = c
    · exact Or.inl (mem_of_cond_of_not_distinct h hp hd)
    · exact Or.inr ⟨h, hp, by omega, by omega, by omega⟩
  · rintro (h | ⟨h, hp, -⟩)
    · have h1 : Cond 1 1 n := ⟨le_rfl, le_rfl, hn.le, by simp, by simp, by simp⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨h1, by ring⟩
      · exact ⟨cond_swap₂₃ h1, by ring⟩
      · exact ⟨cond_swap₁₂ (cond_swap₂₃ h1), by ring⟩
    · exact ⟨h, hp⟩

/-- 条件 (∗) かつ abc = n で a, b, c が互いに異なる組は，大小の順 a < b < c, a < c < b,
b < a < c, b < c < a, c < a < b, c < b < a で6つに分かれ，それぞれ a < b < c をみたす組を
並べ替えたものなので，その個数は a < b < c をみたす組の個数の6倍。 -/
theorem encard_distinct (n : ℤ) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}.encard =
      6 * {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 < t.2.1 ∧ t.2.1 < t.2.2}.encard := by
  set U := {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
    t.1 < t.2.1 ∧ t.2.1 < t.2.2} with hU
  have heq : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} =
      ((((U ∪ (fun t ↦ (t.1, t.2.2, t.2.1)) ⁻¹' U) ∪
          (fun t ↦ (t.2.1, t.1, t.2.2)) ⁻¹' U) ∪
          (fun t ↦ (t.2.2, t.1, t.2.1)) ⁻¹' U) ∪
          (fun t ↦ (t.2.1, t.2.2, t.1)) ⁻¹' U) ∪
          (fun t ↦ (t.2.2, t.2.1, t.1)) ⁻¹' U := by
    ext ⟨a, b, c⟩
    simp only [hU, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := cond_perm a b c
    rw [e₁, e₂, e₃, e₄, e₅, show a * c * b = a * b * c by ring, show b * a * c = a * b * c by ring,
      show c * a * b = a * b * c by ring, show b * c * a = a * b * c by ring,
      show c * b * a = a * b * c by ring]
    by_cases h : Cond a b c ∧ a * b * c = n
    · simp only [h, true_and]
      omega
    · tauto
  have key (f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (hi : f.Injective) (hs : f.Surjective) :
      (f ⁻¹' U).encard = U.encard :=
    Set.encard_preimage_of_injective_subset_range hi fun x _ ↦ hs x
  rw [heq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq,
    Set.encard_union_eq,
    key (fun t ↦ (t.1, t.2.2, t.2.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(a, c, b), rfl⟩,
    key (fun t ↦ (t.2.1, t.1, t.2.2))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(b, a, c), rfl⟩,
    key (fun t ↦ (t.2.2, t.1, t.2.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(b, c, a), rfl⟩,
    key (fun t ↦ (t.2.1, t.2.2, t.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(c, a, b), rfl⟩,
    key (fun t ↦ (t.2.2, t.2.1, t.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(c, b, a), rfl⟩]
  · ring
  all_goals
    refine Set.disjoint_left.2 ?_
    rintro ⟨a, b, c⟩ h₁ h₂
    simp only [hU, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at h₁ h₂
    omega

/-- n > 1 のとき，条件 (∗) かつ abc = n をみたす組の個数は，a < b < c をみたす組の個数の
6倍に 3 を足したもの。 -/
theorem encard_all {n : ℤ} (hn : 1 < n) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n}.encard =
      6 * {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 < t.2.1 ∧ t.2.1 < t.2.2}.encard + 3 := by
  rw [set_eq_union hn, Set.encard_union_eq, encard_three hn.ne', encard_distinct, add_comm]
  refine Set.disjoint_left.2 ?_
  rintro ⟨a, b, c⟩ h₁ h₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
    at h₁ h₂
  omega

/-- (3) N ≥ 2 のとき，条件 (∗) かつ abc = N!，a ≤ b ≤ c をみたす組 (a, b, c) の個数は
(3^m + 3)/6（m は N 以下の素数の個数）。 -/
theorem part3 (N : ℕ) (hN : 2 ≤ N) :
    ({t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}.ncard : ℚ) =
      (3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard + 3) / 6 := by
  have hn : (1 : ℤ) < N ! := by exact_mod_cast Nat.one_lt_factorial.2 hN
  have h₂ := part2 N hN
  set m := {p : ℕ | p.Prime ∧ p ≤ N}.ncard
  have hS := Set.finite_of_ncard_ne_zero (h₂ ▸ (pow_pos (by norm_num) m).ne')
  have hU : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hT : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have e₁ := encard_all hn
  rw [← hS.cast_ncard_eq, ← hU.cast_ncard_eq, h₂] at e₁
  have e₂ := encard_sorted hn
  rw [← hT.cast_ncard_eq, ← hU.cast_ncard_eq] at e₂
  norm_cast at e₁ e₂
  rw [e₂, eq_div_iff (by norm_num)]
  exact_mod_cast (by omega : (_ + 1) * 6 = 3 ^ m + 3)

namespace Alt.NonemptyGroups

/-! a ≤ b ≤ c のとき，n の素因数をもつ数（1 でない数）が c だけ，b と c，a と b と c のどれかで
分けて数える。m を n の素因数の個数とすると，c だけがもつのは (1, 1, n) の 1 通り，b と c が
分け合うのは，素因数の振り分け 2^m 通りから一方に偏る2通りを除き，b < c で半分にして
2^(m−1) − 1 通り，a, b, c が分け合うのは，3^m − 3 − 3(2^m − 2) 通りを 3! で割って
(3^(m−1) − 2^m + 1)/2 通り。合計は (3^(m−1) + 1)/2 = (3^m + 3)/6。 -/

/-- 1 < n のとき，条件 (∗) かつ abc = n，a ≤ b ≤ c をみたす組は，素因数をもつのが c だけの
(1, 1, n) と，b と c が分け合う組（1 = a < b < c）と，a, b, c が分け合う組（1 < a < b < c）に
分かれる（2つが等しければ，その2つは 1）。 -/
theorem encard_sorted_eq {n : ℤ} (hn : 1 < n) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}.encard =
      1 + {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          t.1 = 1 ∧ 1 < t.2.1 ∧ t.2.1 < t.2.2}.encard +
        {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          1 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}.encard := by
  have heq : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      ({(1, 1, n)} ∪ {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          t.1 = 1 ∧ 1 < t.2.1 ∧ t.2.1 < t.2.2}) ∪
        {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          1 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hp, h₁, h₂⟩
      have e₁ : a = b → a = 1 := eq_one_of_cond_of_eq h
      have e₂ : b = c → b = 1 := eq_one_of_cond_of_eq (cond_swap₂₃ (cond_swap₁₂ h))
      rcases h.1.eq_or_lt with rfl | ha
      · rcases h.2.1.eq_or_lt with rfl | hb
        · -- c だけが素因数をもつ
          left; left
          exact ⟨rfl, rfl, by simpa using hp⟩
        · -- b と c が分け合う
          left; right
          exact ⟨h, hp, rfl, hb, lt_of_le_of_ne h₂ fun e ↦ by have := e₂ e; omega⟩
      · -- a, b, c が分け合う
        right
        exact ⟨h, hp, ha, lt_of_le_of_ne h₁ fun e ↦ by have := e₁ e; omega,
          lt_of_le_of_ne h₂ fun e ↦ by have := e₂ e; omega⟩
    · rintro ((⟨rfl, rfl, rfl⟩ | ⟨h, hp, h₀, h₁, h₂⟩) | ⟨h, hp, h₀, h₁, h₂⟩)
      · exact ⟨⟨le_rfl, le_rfl, hn.le, by simp, by simp, by simp⟩, by ring, le_rfl, hn.le⟩
      · exact ⟨h, hp, by omega, h₂.le⟩
      · exact ⟨h, hp, h₁.le, h₂.le⟩
  rw [heq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_singleton]
  all_goals
    refine Set.disjoint_left.2 ?_
    rintro ⟨a, b, c⟩ h₁ h₂
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
      at h₁ h₂
    omega

/-- n ≥ 1 のとき，条件 (∗) かつ abc = n，a = 1 をみたす組 (1, b, c) の個数は
2^(n の素因数の個数)（素因数を b と c に振り分ける）。 -/
theorem ncard_fst_eq_one {n : ℕ} (hn : n ≠ 0) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧ t.1 = 1}.ncard =
      2 ^ n.primeFactors.card := by
  have hset : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
      t.1 = 1} =
      (fun g : n.primeFactors → Fin 3 ↦
        (((∏ p : n.primeFactors with g p = 0, (p : ℕ) ^ n.factorization p : ℕ) : ℤ),
          ((∏ p : n.primeFactors with g p = 1, (p : ℕ) ^ n.factorization p : ℕ) : ℤ),
          ((∏ p : n.primeFactors with g p = 2, (p : ℕ) ^ n.factorization p : ℕ) : ℤ))) ''
        ↑(Fintype.piFinset fun _ : n.primeFactors ↦ ({0}ᶜ : Finset (Fin 3))) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_compl, Finset.mem_singleton, Prod.mk.injEq, Cond]
    constructor
    · rintro ⟨⟨ha, hb, hc, hab, hac, hbc⟩, h, ha₁⟩
      lift a to ℕ using by omega
      lift b to ℕ using by omega
      lift c to ℕ using by omega
      simp only [Int.gcd_natCast_natCast] at hab hac hbc
      have ha₁' : a = 1 := by exact_mod_cast ha₁
      obtain ⟨g, h₀, h₁, h₂⟩ := exists_fiber_eq hn hab hac hbc (by exact_mod_cast h)
      -- a = 1 なので，どの素因数も a には入らない
      have hg (p : n.primeFactors) : g p ≠ 0 := by
        intro hp
        have := (dvd_prod_fiber_iff g 0 p).2 hp
        rw [h₀, ha₁'] at this
        exact (Nat.prime_of_mem_primeFactors p.property).one_lt.ne' (Nat.dvd_one.1 this)
      exact ⟨g, hg, by rw [h₀], by rw [h₁], by rw [h₂]⟩
    · rintro ⟨g, hg, rfl, rfl, rfl⟩
      have h₀ : ∏ p : n.primeFactors with g p = 0, (p : ℕ) ^ n.factorization p = 1 :=
        Finset.prod_eq_one fun p hp ↦ absurd (Finset.mem_filter.1 hp).2 (hg p)
      simp only [Int.gcd_natCast_natCast, Nat.one_le_cast]
      exact ⟨⟨prod_fiber_pos g 0, prod_fiber_pos g 1, prod_fiber_pos g 2,
        coprime_prod_fiber g (by decide), coprime_prod_fiber g (by decide),
        coprime_prod_fiber g (by decide)⟩, by exact_mod_cast prod_fiber_mul hn g,
        by exact_mod_cast h₀⟩
  rw [hset, Set.ncard_image_of_injective, Set.ncard_coe_finset, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  · rfl
  · intro g g' h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact fiber_injective fun i ↦ by fin_cases i; exacts [h.1, h.2.1, h.2.2]

/-- 1 < n のとき，条件 (∗) かつ abc = n，a = 1 をみたす組は，b と c の一方に素因数が偏る
(1, 1, n)，(1, n, 1) と，1 < b，1 < c の組に分かれる。 -/
theorem encard_fst_eq_one {n : ℤ} (hn : 1 < n) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧ t.1 = 1}.encard =
      2 + {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.encard := by
  have heq : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧ t.1 = 1} =
      {(1, 1, n), (1, n, 1)} ∪ {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧
        t.1 * t.2.1 * t.2.2 = n ∧ t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, hp, rfl⟩
      rcases h.2.1.eq_or_lt with rfl | hb
      · exact Or.inl (Or.inl ⟨rfl, rfl, by simpa using hp⟩)
      rcases h.2.2.1.eq_or_lt with rfl | hc
      · exact Or.inl (Or.inr ⟨rfl, by simpa using hp, rfl⟩)
      exact Or.inr ⟨h, hp, rfl, hb, hc⟩
    · rintro ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨h, hp, h₀, -⟩)
      · exact ⟨⟨le_rfl, le_rfl, hn.le, by simp, by simp, by simp⟩, by ring, rfl⟩
      · exact ⟨⟨le_rfl, hn.le, le_rfl, by simp, by simp, by simp⟩, by ring, rfl⟩
      · exact ⟨h, hp, h₀⟩
  rw [heq, Set.encard_union_eq, Set.encard_pair]
  · simp [hn.ne']
  · refine Set.disjoint_left.2 ?_
    rintro ⟨a, b, c⟩ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
      at h₁ h₂
    omega

/-- 条件 (∗) かつ abc = n，a = 1，1 < b，1 < c をみたす組は，b < c の組と，それの b と c を
入れ替えた組に分かれる（b = c なら b = 1 なので b ≠ c）。その個数は 1 = a < b < c をみたす組の
個数の2倍。 -/
theorem encard_bc_eq (n : ℤ) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.encard =
      2 * {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 = 1 ∧ 1 < t.2.1 ∧ t.2.1 < t.2.2}.encard := by
  set U := {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
    t.1 = 1 ∧ 1 < t.2.1 ∧ t.2.1 < t.2.2} with hU
  have heq : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2} =
      U ∪ (fun t ↦ (t.1, t.2.2, t.2.1)) ⁻¹' U := by
    ext ⟨a, b, c⟩
    simp only [hU, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [(cond_perm a b c).1, show a * c * b = a * b * c by ring]
    constructor
    · rintro ⟨h, hp, ha, hb, hc⟩
      have e : b = c → b = 1 := eq_one_of_cond_of_eq (cond_swap₂₃ (cond_swap₁₂ h))
      rcases lt_or_gt_of_ne (show b ≠ c from fun h' ↦ by have := e h'; omega) with hbc | hbc
      · exact Or.inl ⟨h, hp, ha, hb, hbc⟩
      · exact Or.inr ⟨h, hp, ha, hc, hbc⟩
    · rintro (⟨h, hp, ha, hb, hbc⟩ | ⟨h, hp, ha, hc, hcb⟩)
      · exact ⟨h, hp, ha, hb, by omega⟩
      · exact ⟨h, hp, ha, by omega, hc⟩
  rw [heq, Set.encard_union_eq, Set.encard_preimage_of_injective_subset_range
    (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
    fun ⟨a, b, c⟩ _ ↦ ⟨(a, c, b), rfl⟩, two_mul]
  refine Set.disjoint_left.2 ?_
  rintro ⟨a, b, c⟩ h₁ h₂
  simp only [hU, Set.mem_preimage, Set.mem_ofPred_eq] at h₁ h₂
  omega

/-- 1 < n のとき，条件 (∗) かつ abc = n をみたす組は，素因数をもつのが1つだけの (1, 1, n)，
(1, n, 1)，(n, 1, 1) と，2つが分け合う組（1 になるのが a, b, c のどれかで3通りあり，どれも
a = 1，1 < b，1 < c の組を並べ替えたもの）と，a, b, c が分け合う組に分かれる。 -/
theorem encard_all_eq {n : ℤ} (hn : 1 < n) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n}.encard =
      3 + 3 * {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.encard +
        {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.encard := by
  set P := {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
    t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2} with hP
  have heq : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n} =
      ((({(1, 1, n), (1, n, 1), (n, 1, 1)} ∪ P) ∪ (fun t ↦ (t.2.1, t.1, t.2.2)) ⁻¹' P) ∪
        (fun t ↦ (t.2.2, t.1, t.2.1)) ⁻¹' P) ∪
        {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
          1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2} := by
    ext ⟨a, b, c⟩
    simp only [hP, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    obtain ⟨-, e₂, e₃, -, -⟩ := cond_perm a b c
    rw [e₂, e₃, show b * a * c = a * b * c by ring, show c * a * b = a * b * c by ring]
    constructor
    · rintro ⟨h, hp⟩
      rcases h.1.eq_or_lt with rfl | ha <;> rcases h.2.1.eq_or_lt with rfl | hb <;>
        rcases h.2.2.1.eq_or_lt with rfl | hc
      · norm_num at hp; omega
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl, by simpa using hp⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, by simpa using hp, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hp, rfl, hb, hc⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨by simpa using hp, rfl, rfl⟩)))))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hp, rfl, ha, hc⟩))
      · exact Or.inl (Or.inr ⟨h, hp, rfl, ha, hb⟩)
      · exact Or.inr ⟨h, hp, ha, hb, hc⟩
    · have h1 : Cond 1 1 n := ⟨le_rfl, le_rfl, hn.le, by simp, by simp, by simp⟩
      rintro (((((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨h, hp, -⟩) |
        ⟨h, hp, -⟩) | ⟨h, hp, -⟩) | ⟨h, hp, -⟩)
      · exact ⟨h1, by ring⟩
      · exact ⟨cond_swap₂₃ h1, by ring⟩
      · exact ⟨cond_swap₁₂ (cond_swap₂₃ h1), by ring⟩
      all_goals exact ⟨h, hp⟩
  have key (f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (hi : f.Injective) (hs : f.Surjective) :
      (f ⁻¹' P).encard = P.encard :=
    Set.encard_preimage_of_injective_subset_range hi fun x _ ↦ hs x
  rw [heq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq,
    encard_three hn.ne',
    key (fun t ↦ (t.2.1, t.1, t.2.2))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(b, a, c), rfl⟩,
    key (fun t ↦ (t.2.2, t.1, t.2.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(b, c, a), rfl⟩]
  · ring
  all_goals
    refine Set.disjoint_left.2 ?_
    rintro ⟨a, b, c⟩ h₁ h₂
    simp only [hP, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    omega

/-- 条件 (∗) かつ abc = n，1 < a，1 < b，1 < c をみたす組は，a, b, c が互いに異なり（2つが
等しければ，その2つは 1），大小の順で6つに分かれ，それぞれ 1 < a < b < c をみたす組を並べ替えた
ものなので，その個数は 1 < a < b < c をみたす組の個数の6倍。 -/
theorem encard_abc_eq (n : ℤ) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.encard =
      6 * {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        1 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}.encard := by
  set U := {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
    1 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2} with hU
  have heq : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = n ∧
        1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2} =
      ((((U ∪ (fun t ↦ (t.1, t.2.2, t.2.1)) ⁻¹' U) ∪
          (fun t ↦ (t.2.1, t.1, t.2.2)) ⁻¹' U) ∪
          (fun t ↦ (t.2.2, t.1, t.2.1)) ⁻¹' U) ∪
          (fun t ↦ (t.2.1, t.2.2, t.1)) ⁻¹' U) ∪
          (fun t ↦ (t.2.2, t.2.1, t.1)) ⁻¹' U := by
    ext ⟨a, b, c⟩
    simp only [hU, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := cond_perm a b c
    rw [e₁, e₂, e₃, e₄, e₅, show a * c * b = a * b * c by ring, show b * a * c = a * b * c by ring,
      show c * a * b = a * b * c by ring, show b * c * a = a * b * c by ring,
      show c * b * a = a * b * c by ring]
    by_cases h : Cond a b c ∧ a * b * c = n
    · simp only [h, true_and]
      have d₁ : a = b → a = 1 := eq_one_of_cond_of_eq h.1
      have d₂ : a = c → a = 1 := eq_one_of_cond_of_eq (cond_swap₂₃ h.1)
      have d₃ : b = c → b = 1 := eq_one_of_cond_of_eq (cond_swap₂₃ (cond_swap₁₂ h.1))
      constructor
      · rintro ⟨ha, hb, hc⟩
        have : a ≠ b := fun e ↦ by have := d₁ e; omega
        have : a ≠ c := fun e ↦ by have := d₂ e; omega
        have : b ≠ c := fun e ↦ by have := d₃ e; omega
        omega
      · omega
    · tauto
  have key (f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (hi : f.Injective) (hs : f.Surjective) :
      (f ⁻¹' U).encard = U.encard :=
    Set.encard_preimage_of_injective_subset_range hi fun x _ ↦ hs x
  rw [heq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq,
    Set.encard_union_eq,
    key (fun t ↦ (t.1, t.2.2, t.2.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(a, c, b), rfl⟩,
    key (fun t ↦ (t.2.1, t.1, t.2.2))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(b, a, c), rfl⟩,
    key (fun t ↦ (t.2.2, t.1, t.2.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(b, c, a), rfl⟩,
    key (fun t ↦ (t.2.1, t.2.2, t.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(c, a, b), rfl⟩,
    key (fun t ↦ (t.2.2, t.2.1, t.1))
      (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
      fun ⟨a, b, c⟩ ↦ ⟨(c, b, a), rfl⟩]
  · ring
  all_goals
    refine Set.disjoint_left.2 ?_
    rintro ⟨a, b, c⟩ h₁ h₂
    simp only [hU, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at h₁ h₂
    omega

/-- b と c が分け合う組：1 < n のとき，条件 (∗) かつ abc = n，1 = a < b < c をみたす組の個数を
2倍して 2 を足すと 2^k（k は n の素因数の個数）。つまりその個数は 2^(k−1) − 1。 -/
theorem ncard_bc {n : ℕ} (hn : 1 < n) :
    2 * {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
        t.1 = 1 ∧ 1 < t.2.1 ∧ t.2.1 < t.2.2}.ncard + 2 = 2 ^ n.primeFactors.card := by
  have hn' : (1 : ℤ) < n := by exact_mod_cast hn
  have h₁ := ncard_fst_eq_one (n := n) (by omega)
  have hA := Set.finite_of_ncard_ne_zero (h₁ ▸ (pow_pos (by norm_num) _).ne')
  have hP : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
      t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.Finite :=
    hA.subset fun t ht ↦ ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have hU : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
      t.1 = 1 ∧ 1 < t.2.1 ∧ t.2.1 < t.2.2}.Finite :=
    hA.subset fun t ht ↦ ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have e₁ := encard_fst_eq_one hn'
  rw [← hA.cast_ncard_eq, ← hP.cast_ncard_eq, h₁] at e₁
  have e₂ := encard_bc_eq (n : ℤ)
  rw [← hP.cast_ncard_eq, ← hU.cast_ncard_eq] at e₂
  norm_cast at e₁ e₂
  omega

/-- a, b, c が分け合う組：1 < n のとき，条件 (∗) かつ abc = n，1 < a < b < c をみたす組の個数を
6倍して 3·2^k を足すと 3^k + 3（k は n の素因数の個数）。つまりその個数は
(3^(k−1) − 2^k + 1)/2。 -/
theorem ncard_abc {n : ℕ} (hn : 1 < n) :
    6 * {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
        1 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}.ncard + 3 * 2 ^ n.primeFactors.card =
      3 ^ n.primeFactors.card + 3 := by
  have hn' : (1 : ℤ) < n := by exact_mod_cast hn
  have h₀ := ncard_eq (n := n) (by omega)
  have h₁ := ncard_fst_eq_one (n := n) (by omega)
  have hS := Set.finite_of_ncard_ne_zero (h₀ ▸ (pow_pos (by norm_num) _).ne')
  have hA : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
      t.1 = 1}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hP : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
      t.1 = 1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hQ : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
      1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hU : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (n : ℤ) ∧
      1 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have e₁ := encard_fst_eq_one hn'
  rw [← hA.cast_ncard_eq, ← hP.cast_ncard_eq, h₁] at e₁
  have e₂ := encard_all_eq hn'
  rw [← hS.cast_ncard_eq, ← hP.cast_ncard_eq, ← hQ.cast_ncard_eq, h₀] at e₂
  have e₃ := encard_abc_eq (n : ℤ)
  rw [← hQ.cast_ncard_eq, ← hU.cast_ncard_eq] at e₃
  norm_cast at e₁ e₂ e₃
  omega

/-- (3) 別解（素因数をもつ数の個数で分ける）：N ≥ 2 のとき，条件 (∗) かつ abc = N!，a ≤ b ≤ c を
みたす組 (a, b, c) の個数は (3^m + 3)/6（m は N 以下の素数の個数）。 -/
theorem part3 (N : ℕ) (hN : 2 ≤ N) :
    ({t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}.ncard : ℚ) =
      (3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard + 3) / 6 := by
  have hn : 1 < N ! := Nat.one_lt_factorial.2 hN
  have hm : (N !).primeFactors.card = {p : ℕ | p.Prime ∧ p ≤ N}.ncard := by
    rw [← coe_primeFactors_factorial, Set.ncard_coe_finset]
  have h₂ := ncard_bc hn
  have h₃ := ncard_abc hn
  rw [hm] at h₂ h₃
  set m := {p : ℕ | p.Prime ∧ p ≤ N}.ncard
  have hS := Set.finite_of_ncard_ne_zero ((part2 N hN) ▸ (pow_pos (by norm_num) m).ne')
  have hT : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hU₂ : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
      t.1 = 1 ∧ 1 < t.2.1 ∧ t.2.1 < t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have hU₃ : {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
      1 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}.Finite := hS.subset fun t ht ↦ ⟨ht.1, ht.2.1⟩
  have e := encard_sorted_eq (n := (N ! : ℤ)) (by exact_mod_cast hn)
  rw [← hT.cast_ncard_eq, ← hU₂.cast_ncard_eq, ← hU₃.cast_ncard_eq] at e
  norm_cast at e
  rw [e, eq_div_iff (by norm_num)]
  exact_mod_cast (by omega : (1 + _ + _) * 6 = 3 ^ m + 3)

end Alt.NonemptyGroups

end NyushiMath.Nagoya.Y2026.Science.Problem03
