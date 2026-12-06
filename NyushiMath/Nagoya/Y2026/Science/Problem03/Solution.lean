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

end NyushiMath.Nagoya.Y2026.Science.Problem03
