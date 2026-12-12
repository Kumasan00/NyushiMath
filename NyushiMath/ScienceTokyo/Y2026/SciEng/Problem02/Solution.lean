module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem02

/-- (2) の点全体：x, y, z はすべて正の整数で，x + y + z < n をみたす空間の点 (x, y, z)。 -/
def pointsLt (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < n}

/-- (3) の点全体：x, y, z はすべて正の整数で，x + y + z = 3n かつ x < y < z をみたす
空間の点 (x, y, z)。 -/
def pointsEq (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 3 * n ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2}

/-- (1) 1 ≤ r < n のとき ₙCᵣ = ₙ₋₁Cᵣ + ₙ₋₁Cᵣ₋₁ かつ ₙ₊₁Cᵣ₊₁ = Σ_{k=r}^{n} ₖCᵣ。 -/
theorem part1 (n : ℕ) (_hn : 4 ≤ n) (r : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < n) :
    n.choose r = (n - 1).choose r + (n - 1).choose (r - 1) ∧
      (n + 1).choose (r + 1) = ∑ k ∈ Finset.Icc r n, k.choose r := by
  refine ⟨?_, (Nat.sum_Icc_choose n r).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ, add_comm]

/-- (x, y, z) に {x, x + y, x + y + z} を対応させると，x + y + z < n をみたす点と
1, 2, …, n - 1 から3個を選ぶ選び方が1対1に対応するので，点の個数は ₙ₋₁C₃。 -/
theorem ncard_pointsLt (n : ℕ) : (pointsLt n).ncard = (n - 1).choose 3 := by
  have hcard : (Finset.powersetCard 3 (Finset.Icc (1 : ℤ) (n - 1))).card = (n - 1).choose 3 := by
    rw [Finset.card_powersetCard, Int.card_Icc]
    congr 1
    omega
  rw [← hcard, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ ↦ {p.1, p.1 + p.2.1, p.1 + p.2.1 + p.2.2}) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩
    dsimp only at hx hy hz h
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      Finset.card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩⟩
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hx, hy, hz, -⟩ ⟨hx', hy', hz', -⟩ h
    dsimp only at hx hy hz hx' hy' hz' h
    have h₁ : x ∈ ({x', x' + y', x' + y' + z'} : Finset ℤ) := h ▸ by simp
    have h₂ : x + y ∈ ({x', x' + y', x' + y' + z'} : Finset ℤ) := h ▸ by simp
    have h₃ : x + y + z ∈ ({x', x' + y', x' + y' + z'} : Finset ℤ) := h ▸ by simp
    have h₄ : x' ∈ ({x, x + y, x + y + z} : Finset ℤ) := h.symm ▸ by simp
    have h₅ : x' + y' ∈ ({x, x + y, x + y + z} : Finset ℤ) := h.symm ▸ by simp
    have h₆ : x' + y' + z' ∈ ({x, x + y, x + y + z} : Finset ℤ) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Prod.mk.injEq]
    omega
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hs⟩ := hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hs
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc] at hsub
    refine ⟨(min a (min b c), a + b + c - min a (min b c) - max a (max b c) - min a (min b c),
      max a (max b c) - (a + b + c - min a (min b c) - max a (max b c))), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals dsimp only
    · omega
    · omega
    · omega
    · omega
    · ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

/-- n ≥ 4 のとき ₙ₋₁C₃ = (n - 1)(n - 2)(n - 3)/6。 -/
theorem choose_three_eq (n : ℕ) (hn : 4 ≤ n) :
    (((n - 1).choose 3 : ℕ) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div, Nat.cast_sub (by omega)]
  simp [descPochhammer_succ_right, Nat.factorial]
  ring

/-- (2) x + y + z < n をみたす点の個数は (n - 1)(n - 2)(n - 3)/6。 -/
theorem part2 (n : ℕ) (hn : 4 ≤ n) :
    ((pointsLt n).ncard : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 6 := by
  rw [ncard_pointsLt, choose_three_eq n hn]

/-- 正の整数 x, y, z で x + y + z = 0 となるものはないので，n = 0 のとき点はない。 -/
theorem pointsEq_zero : pointsEq 0 = ∅ := by
  ext ⟨x, y, z⟩
  simp only [pointsEq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  omega

/-- 点は有限個。 -/
theorem pointsEq_finite (n : ℕ) : (pointsEq n).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) (3 * n)).prod ((Set.finite_Icc (0 : ℤ) (3 * n)).prod
    (Set.finite_Icc (0 : ℤ) (3 * n)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h, -, -⟩
  dsimp only at hx hy hz h
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- n + 1 の場合の点で x ≥ 2 のものは (x - 1, y - 1, z - 1) が n の場合の点になるので，
n + 1 の場合の点は，n の場合の点の各座標に 1 を足したものと，x = 1 のものに分かれる。 -/
theorem pointsEq_succ (n : ℕ) :
    pointsEq (n + 1) = (fun p : ℤ × ℤ × ℤ ↦ (p.1 + 1, p.2.1 + 1, p.2.2 + 1)) '' pointsEq n ∪
      {p ∈ pointsEq (n + 1) | p.1 = 1} := by
  ext ⟨x, y, z⟩
  simp only [pointsEq, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq,
    Prod.exists]
  push_cast
  constructor
  · rintro ⟨hx, hy, hz, h, hxy, hyz⟩
    by_cases hx1 : x = 1
    · exact Or.inr ⟨⟨hx, hy, hz, h, hxy, hyz⟩, hx1⟩
    · exact Or.inl ⟨x - 1, y - 1, z - 1,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · rintro (⟨a, b, c, ⟨ha, hb, hc, h, hab, hbc⟩, rfl, rfl, rfl⟩ | ⟨h, -⟩)
    · omega
    · exact h

/-- x = 1 のとき，y は 1 < y < 3n + 2 - y すなわち 2 ≤ y ≤ (3n + 1)/2 の整数で，
z = 3n + 2 - y と定まるので，n + 1 の場合の点で x = 1 のものは ⌊(3n - 1)/2⌋ 個。 -/
theorem ncard_pointsEq_succ_x_eq_one (n : ℕ) :
    {p ∈ pointsEq (n + 1) | p.1 = 1}.ncard = (3 * n - 1) / 2 := by
  have : {p ∈ pointsEq (n + 1) | p.1 = 1} =
      ↑((Finset.Icc (2 : ℤ) ((3 * n + 1) / 2)).image fun y : ℤ ↦ ((1 : ℤ), y, 3 * n + 2 - y)) := by
    ext ⟨x, y, z⟩
    simp only [pointsEq, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_Icc, Prod.mk.injEq]
    push_cast
    omega
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; exact h.2.1), Int.card_Icc]
  omega

/-- 漸化式：(n + 1 の場合の個数) = (n の場合の個数) + ⌊(3n - 1)/2⌋。 -/
theorem ncard_pointsEq_succ (n : ℕ) :
    (pointsEq (n + 1)).ncard = (pointsEq n).ncard + (3 * n - 1) / 2 := by
  have hinj : Function.Injective fun p : ℤ × ℤ × ℤ ↦ (p.1 + 1, p.2.1 + 1, p.2.2 + 1) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simpa only [Prod.mk.injEq, add_left_inj] using h
  have hdisj : Disjoint ((fun p : ℤ × ℤ × ℤ ↦ (p.1 + 1, p.2.1 + 1, p.2.2 + 1)) '' pointsEq n)
      {p ∈ pointsEq (n + 1) | p.1 = 1} := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a, b, c⟩, ⟨ha, -⟩, rfl⟩ ⟨-, h⟩
    dsimp only at ha h
    omega
  rw [pointsEq_succ n, Set.ncard_union_eq hdisj ((pointsEq_finite n).image _)
    ((pointsEq_finite (n + 1)).sep _), Set.ncard_image_of_injective _ hinj,
    ncard_pointsEq_succ_x_eq_one]

/-- 漸化式から，2m + 1 の場合の個数は 3m²，2m + 2 の場合の個数は 3m² + 3m + 1。 -/
theorem ncard_pointsEq_odd_even (m : ℕ) :
    (pointsEq (2 * m + 1)).ncard = 3 * m ^ 2 ∧
      (pointsEq (2 * m + 2)).ncard = 3 * m ^ 2 + 3 * m + 1 := by
  induction m with
  | zero =>
    have h₁ : (pointsEq (2 * 0 + 1)).ncard = 3 * 0 ^ 2 := by
      rw [ncard_pointsEq_succ]
      simp [pointsEq_zero]
    refine ⟨h₁, ?_⟩
    rw [show 2 * 0 + 2 = 2 * 0 + 1 + 1 by rfl, ncard_pointsEq_succ, h₁]
  | succ m ih =>
    have h₁ : (pointsEq (2 * (m + 1) + 1)).ncard = 3 * (m + 1) ^ 2 := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring, ncard_pointsEq_succ, ih.2,
        show (3 * (2 * m + 2) - 1) / 2 = 3 * m + 2 by omega]
      ring
    refine ⟨h₁, ?_⟩
    rw [show 2 * (m + 1) + 2 = 2 * (m + 1) + 1 + 1 by ring, ncard_pointsEq_succ, h₁,
      show (3 * (2 * (m + 1) + 1) - 1) / 2 = 3 * m + 4 by omega]
    ring

/-- (3) x + y + z = 3n かつ x < y < z をみたす点の個数は，n が偶数のとき (3n² - 6n + 4)/4，
n が奇数のとき (3n² - 6n + 3)/4。 -/
theorem part3 (n : ℕ) (hn : 4 ≤ n) :
    (Even n → ((pointsEq n).ncard : ℚ) = (3 * (n : ℚ) ^ 2 - 6 * n + 4) / 4) ∧
      (Odd n → ((pointsEq n).ncard : ℚ) = (3 * (n : ℚ) ^ 2 - 6 * n + 3) / 4) := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show m + 1 + (m + 1) = 2 * m + 2 by ring, (ncard_pointsEq_odd_even m).2]
    push_cast
    ring
  · rintro ⟨m, rfl⟩
    rw [(ncard_pointsEq_odd_even m).1]
    push_cast
    ring


namespace Alt.InclusionExclusion

/-- 別解で数える対象：x + y + z = 3n をみたす正の整数の順序付き3組 (x, y, z) 全体。 -/
def triples (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 3 * n}

/-- 順序付き3組は有限個。 -/
theorem triples_finite (n : ℕ) : (triples n).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) (3 * n)).prod ((Set.finite_Icc (0 : ℤ) (3 * n)).prod
    (Set.finite_Icc (0 : ℤ) (3 * n)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩
  dsimp only at hx hy hz h
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- (x, y, z) に仕切りの位置 {x, x + y} を対応させると，順序付き3組と 1, 2, …, 3n - 1 から
2個を選ぶ選び方が1対1に対応するので，順序付き3組は ₃ₙ₋₁C₂ 個。 -/
theorem ncard_triples (n : ℕ) (hn : 1 ≤ n) : (triples n).ncard = (3 * n - 1).choose 2 := by
  have hcard : (Finset.powersetCard 2 (Finset.Icc (1 : ℤ) (3 * n - 1))).card =
      (3 * n - 1).choose 2 := by
    rw [Finset.card_powersetCard, Int.card_Icc]
    congr 1
    omega
  rw [← hcard, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ ↦ {p.1, p.1 + p.2.1}) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩
    dsimp only at hx hy hz h
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, Finset.card_pair (by omega)⟩
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hx, hy, hz, h⟩ ⟨hx', hy', hz', h'⟩ he
    dsimp only at hx hy hz h hx' hy' hz' h' he
    have h₁ : x ∈ ({x', x' + y'} : Finset ℤ) := he ▸ by simp
    have h₂ : x + y ∈ ({x', x' + y'} : Finset ℤ) := he ▸ by simp
    have h₃ : x' ∈ ({x, x + y} : Finset ℤ) := he.symm ▸ by simp
    have h₄ : x' + y' ∈ ({x, x + y} : Finset ℤ) := he.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃ h₄
    simp only [Prod.mk.injEq]
    omega
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hs⟩ := hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc] at hsub
    refine ⟨(min a b, max a b - min a b, 3 * n - max a b), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals dsimp only
    · omega
    · omega
    · omega
    · omega
    · ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega

/-- x = y をみたす順序付き3組は (x, x, 3n - 2x)（1 ≤ x ≤ (3n - 1)/2）で，⌊(3n - 1)/2⌋ 個。 -/
theorem ncard_eq₁₂ (n : ℕ) (hn : 1 ≤ n) :
    {p ∈ triples n | p.1 = p.2.1}.ncard = (3 * n - 1) / 2 := by
  have : {p ∈ triples n | p.1 = p.2.1} =
      ↑((Finset.Icc (1 : ℤ) ((3 * n - 1) / 2)).image fun x : ℤ ↦ (x, x, 3 * n - 2 * x)) := by
    ext ⟨x, y, z⟩
    simp only [triples, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy, hz, h⟩, he⟩
      exact ⟨x, ⟨by omega, by omega⟩, rfl, by omega, by omega⟩
    · rintro ⟨a, ⟨h₁, h₂⟩, rfl, rfl, rfl⟩
      omega
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; exact h.1), Int.card_Icc]
  omega

/-- y = z をみたす順序付き3組は (3n - 2y, y, y)（1 ≤ y ≤ (3n - 1)/2）で，⌊(3n - 1)/2⌋ 個。 -/
theorem ncard_eq₂₃ (n : ℕ) (hn : 1 ≤ n) :
    {p ∈ triples n | p.2.1 = p.2.2}.ncard = (3 * n - 1) / 2 := by
  have : {p ∈ triples n | p.2.1 = p.2.2} =
      ↑((Finset.Icc (1 : ℤ) ((3 * n - 1) / 2)).image fun y : ℤ ↦ (3 * n - 2 * y, y, y)) := by
    ext ⟨x, y, z⟩
    simp only [triples, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy, hz, h⟩, he⟩
      exact ⟨y, ⟨by omega, by omega⟩, by omega, rfl, by omega⟩
    · rintro ⟨a, ⟨h₁, h₂⟩, rfl, rfl, rfl⟩
      omega
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; exact h.2.1), Int.card_Icc]
  omega

/-- z = x をみたす順序付き3組は (x, 3n - 2x, x)（1 ≤ x ≤ (3n - 1)/2）で，⌊(3n - 1)/2⌋ 個。 -/
theorem ncard_eq₃₁ (n : ℕ) (hn : 1 ≤ n) :
    {p ∈ triples n | p.2.2 = p.1}.ncard = (3 * n - 1) / 2 := by
  have : {p ∈ triples n | p.2.2 = p.1} =
      ↑((Finset.Icc (1 : ℤ) ((3 * n - 1) / 2)).image fun x : ℤ ↦ (x, 3 * n - 2 * x, x)) := by
    ext ⟨x, y, z⟩
    simp only [triples, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy, hz, h⟩, he⟩
      exact ⟨x, ⟨by omega, by omega⟩, rfl, by omega, by omega⟩
    · rintro ⟨a, ⟨h₁, h₂⟩, rfl, rfl, rfl⟩
      omega
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun a b h ↦ by simp only [Prod.mk.injEq] at h; exact h.1), Int.card_Icc]
  omega

/-- x = y かつ y = z をみたす順序付き3組は (n, n, n) だけ。 -/
theorem eq₁₂_inter_eq₂₃ (n : ℕ) (hn : 1 ≤ n) :
    {p ∈ triples n | p.1 = p.2.1} ∩ {p ∈ triples n | p.2.1 = p.2.2} =
      {((n : ℤ), (n : ℤ), (n : ℤ))} := by
  ext ⟨x, y, z⟩
  simp only [triples, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- y = z かつ z = x をみたす順序付き3組は (n, n, n) だけ。 -/
theorem eq₂₃_inter_eq₃₁ (n : ℕ) (hn : 1 ≤ n) :
    {p ∈ triples n | p.2.1 = p.2.2} ∩ {p ∈ triples n | p.2.2 = p.1} =
      {((n : ℤ), (n : ℤ), (n : ℤ))} := by
  ext ⟨x, y, z⟩
  simp only [triples, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- z = x かつ x = y をみたす順序付き3組は (n, n, n) だけ。 -/
theorem eq₃₁_inter_eq₁₂ (n : ℕ) (hn : 1 ≤ n) :
    {p ∈ triples n | p.2.2 = p.1} ∩ {p ∈ triples n | p.1 = p.2.1} =
      {((n : ℤ), (n : ℤ), (n : ℤ))} := by
  ext ⟨x, y, z⟩
  simp only [triples, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- x = y，y = z，z = x をすべてみたす順序付き3組は (n, n, n) だけ。 -/
theorem eq₁₂_inter_eq₂₃_inter_eq₃₁ (n : ℕ) (hn : 1 ≤ n) :
    {p ∈ triples n | p.1 = p.2.1} ∩ {p ∈ triples n | p.2.1 = p.2.2} ∩
      {p ∈ triples n | p.2.2 = p.1} = {((n : ℤ), (n : ℤ), (n : ℤ))} := by
  ext ⟨x, y, z⟩
  simp only [triples, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- 包除原理（3つの有限集合）：|A ∪ B ∪ C| = |A| + |B| + |C| - |A ∩ B| - |B ∩ C| - |C ∩ A| +
|A ∩ B ∩ C|。 -/
theorem ncard_union_three {α : Type*} {A B C : Set α} (hA : A.Finite) (hB : B.Finite)
    (hC : C.Finite) :
    ((A ∪ B ∪ C).ncard : ℤ) = A.ncard + B.ncard + C.ncard - (A ∩ B).ncard - (B ∩ C).ncard -
      (C ∩ A).ncard + (A ∩ B ∩ C).ncard := by
  have h₁ := Set.ncard_union_add_ncard_inter A B hA hB
  have h₂ := Set.ncard_union_add_ncard_inter (A ∪ B) C (hA.union hB) hC
  have h₃ := Set.ncard_union_add_ncard_inter (A ∩ C) (B ∩ C) (hA.inter_of_left C)
    (hB.inter_of_left C)
  rw [← Set.union_inter_distrib_right] at h₃
  have e₁ : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext; simp only [Set.mem_inter_iff]; tauto
  have e₂ : A ∩ C = C ∩ A := Set.inter_comm A C
  rw [e₁, e₂] at h₃
  rw [Set.inter_comm B C] at h₃ ⊢
  omega

/-- 包除原理より，x，y，z のどれか2つが一致する順序付き3組は 3⌊(3n - 1)/2⌋ - 2 個。 -/
theorem ncard_some_eq (n : ℕ) (hn : 1 ≤ n) :
    (({p ∈ triples n | p.1 = p.2.1} ∪ {p ∈ triples n | p.2.1 = p.2.2} ∪
      {p ∈ triples n | p.2.2 = p.1}).ncard : ℤ) = 3 * ((3 * n - 1) / 2 : ℕ) - 2 := by
  rw [ncard_union_three ((triples_finite n).sep _) ((triples_finite n).sep _)
    ((triples_finite n).sep _), ncard_eq₁₂ n hn, ncard_eq₂₃ n hn, ncard_eq₃₁ n hn,
    eq₁₂_inter_eq₂₃_inter_eq₃₁ n hn, eq₁₂_inter_eq₂₃ n hn, eq₂₃_inter_eq₃₁ n hn,
    eq₃₁_inter_eq₁₂ n hn]
  simp only [Set.ncard_singleton]
  push_cast
  ring

/-- x，y，z が相異なる順序付き3組は，₃ₙ₋₁C₂ - 3⌊(3n - 1)/2⌋ + 2 個。 -/
theorem ncard_distinct (n : ℕ) (hn : 1 ≤ n) :
    ({p ∈ triples n | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1}.ncard : ℤ) =
      ((3 * n - 1).choose 2 : ℕ) - 3 * ((3 * n - 1) / 2 : ℕ) + 2 := by
  have hsub : {p ∈ triples n | p.1 = p.2.1} ∪ {p ∈ triples n | p.2.1 = p.2.2} ∪
      {p ∈ triples n | p.2.2 = p.1} ⊆ triples n := by
    rintro p ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  have hdiff : triples n \ ({p ∈ triples n | p.1 = p.2.1} ∪ {p ∈ triples n | p.2.1 = p.2.2} ∪
      {p ∈ triples n | p.2.2 = p.1}) =
      {p ∈ triples n | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1} := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have h := Set.ncard_sdiff_add_ncard_of_subset hsub (triples_finite n)
  rw [hdiff, ncard_triples n hn] at h
  have h' := ncard_some_eq n hn
  omega

/-- 逆写像 g をもつ写像 f（座標の並べ替えなど）で (3) の点に移る順序付き3組は，(3) の点と同じ個数ある。 -/
theorem ncard_preimage_pointsEq (n : ℕ) (f g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (hfg : ∀ p, f (g p) = p)
    (hgf : ∀ p, g (f p) = p) : (f ⁻¹' pointsEq n).ncard = (pointsEq n).ncard :=
  Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hgf)
    fun p _ ↦ ⟨g p, hfg p⟩

/-- 逆写像 g をもつ写像 f（座標の並べ替えなど）で (3) の点に移る順序付き3組は有限個。 -/
theorem finite_preimage_pointsEq (n : ℕ) (f g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (hgf : ∀ p, g (f p) = p) : (f ⁻¹' pointsEq n).Finite :=
  (pointsEq_finite n).preimage (Function.LeftInverse.injective hgf).injOn

/-- 相異なる順序付き3組を，大小の並び（x < y < z，x < z < y，y < x < z，y < z < x，z < x < y，
z < y < x）の6通りに分けると，それぞれ (3) の点と1対1に対応するので，相異なる順序付き3組の
個数は (3) の点の個数の6倍。 -/
theorem ncard_distinct_eq_six_mul (n : ℕ) :
    {p ∈ triples n | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1}.ncard = 6 * (pointsEq n).ncard := by
  have hD : {p ∈ triples n | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1} =
      pointsEq n ∪ (fun p : ℤ × ℤ × ℤ ↦ (p.1, p.2.2, p.2.1)) ⁻¹' pointsEq n ∪
        (fun p : ℤ × ℤ × ℤ ↦ (p.2.1, p.1, p.2.2)) ⁻¹' pointsEq n ∪
        (fun p : ℤ × ℤ × ℤ ↦ (p.2.1, p.2.2, p.1)) ⁻¹' pointsEq n ∪
        (fun p : ℤ × ℤ × ℤ ↦ (p.2.2, p.1, p.2.1)) ⁻¹' pointsEq n ∪
        (fun p : ℤ × ℤ × ℤ ↦ (p.2.2, p.2.1, p.1)) ⁻¹' pointsEq n := by
    ext ⟨x, y, z⟩
    simp only [triples, pointsEq, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    omega
  have := (pointsEq_finite n).to_subtype
  have := (finite_preimage_pointsEq n (fun p ↦ (p.1, p.2.2, p.2.1)) (fun p ↦ (p.1, p.2.2, p.2.1))
    fun _ ↦ rfl).to_subtype
  have := (finite_preimage_pointsEq n (fun p ↦ (p.2.1, p.1, p.2.2)) (fun p ↦ (p.2.1, p.1, p.2.2))
    fun _ ↦ rfl).to_subtype
  have := (finite_preimage_pointsEq n (fun p ↦ (p.2.1, p.2.2, p.1)) (fun p ↦ (p.2.2, p.1, p.2.1))
    fun _ ↦ rfl).to_subtype
  have := (finite_preimage_pointsEq n (fun p ↦ (p.2.2, p.1, p.2.1)) (fun p ↦ (p.2.1, p.2.2, p.1))
    fun _ ↦ rfl).to_subtype
  have := (finite_preimage_pointsEq n (fun p ↦ (p.2.2, p.2.1, p.1)) (fun p ↦ (p.2.2, p.2.1, p.1))
    fun _ ↦ rfl).to_subtype
  rw [hD, Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_union_eq,
    Set.ncard_union_eq,
    ncard_preimage_pointsEq n (fun p ↦ (p.1, p.2.2, p.2.1)) (fun p ↦ (p.1, p.2.2, p.2.1))
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    ncard_preimage_pointsEq n (fun p ↦ (p.2.1, p.1, p.2.2)) (fun p ↦ (p.2.1, p.1, p.2.2))
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    ncard_preimage_pointsEq n (fun p ↦ (p.2.1, p.2.2, p.1)) (fun p ↦ (p.2.2, p.1, p.2.1))
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    ncard_preimage_pointsEq n (fun p ↦ (p.2.2, p.1, p.2.1)) (fun p ↦ (p.2.1, p.2.2, p.1))
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    ncard_preimage_pointsEq n (fun p ↦ (p.2.2, p.2.1, p.1)) (fun p ↦ (p.2.2, p.2.1, p.1))
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
  · ring
  all_goals
    rw [Set.disjoint_left]
    rintro ⟨x, y, z⟩ h₁ h₂
    simp only [pointsEq, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at h₁ h₂
    omega

/-- (3) 別解（包除原理）：x + y + z = 3n かつ x < y < z をみたす点の個数は，n が偶数のとき
(3n² - 6n + 4)/4，n が奇数のとき (3n² - 6n + 3)/4。 -/
theorem part3 (n : ℕ) (hn : 4 ≤ n) :
    (Even n → ((pointsEq n).ncard : ℚ) = (3 * (n : ℚ) ^ 2 - 6 * n + 4) / 4) ∧
      (Odd n → ((pointsEq n).ncard : ℚ) = (3 * (n : ℚ) ^ 2 - 6 * n + 3) / 4) := by
  have h := ncard_distinct n (by omega)
  rw [ncard_distinct_eq_six_mul] at h
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 3 * (m + 1 + (m + 1)) - 1 = 6 * m + 5 by omega,
      show (6 * m + 5) / 2 = 3 * m + 2 by omega] at h
    have h' : 6 * ((pointsEq (m + 1 + (m + 1))).ncard : ℚ) =
        (((6 * m + 5).choose 2 : ℕ) : ℚ) - 3 * (3 * m + 2) + 2 := by
      exact_mod_cast h
    rw [Nat.cast_choose_two] at h'
    push_cast at h' ⊢
    linarith
  · rintro ⟨m, rfl⟩
    rw [show 3 * (2 * m + 1) - 1 = 6 * m + 2 by omega,
      show (6 * m + 2) / 2 = 3 * m + 1 by omega] at h
    have h' : 6 * ((pointsEq (2 * m + 1)).ncard : ℚ) =
        (((6 * m + 2).choose 2 : ℕ) : ℚ) - 3 * (3 * m + 1) + 2 := by
      exact_mod_cast h
    rw [Nat.cast_choose_two] at h'
    push_cast at h' ⊢
    linarith

end Alt.InclusionExclusion

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem02
