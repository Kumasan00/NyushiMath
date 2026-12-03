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

/-- ₖCᵣ = ₖ₊₁Cᵣ₊₁ - ₖCᵣ₊₁ を k = r + 1, …, n で足し合わせると，r ≤ n のとき
Σ_{k=r}^{n} ₖCᵣ = ₙ₊₁Cᵣ₊₁。 -/
theorem sum_Icc_choose_eq {r n : ℕ} (h : r ≤ n) :
    ∑ k ∈ Finset.Icc r n, k.choose r = (n + 1).choose (r + 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ (n + 1), add_comm]

/-- (1) 1 ≤ r < n のとき ₙCᵣ = ₙ₋₁Cᵣ + ₙ₋₁Cᵣ₋₁ かつ ₙ₊₁Cᵣ₊₁ = Σ_{k=r}^{n} ₖCᵣ。 -/
theorem part1 (n : ℕ) (_hn : 4 ≤ n) (r : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < n) :
    n.choose r = (n - 1).choose r + (n - 1).choose (r - 1) ∧
      (n + 1).choose (r + 1) = ∑ k ∈ Finset.Icc r n, k.choose r := by
  refine ⟨?_, (sum_Icc_choose_eq hr₂.le).symm⟩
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
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, Nat.cast_choose ℚ (by omega : 3 ≤ m + 3),
    show m + 3 - 3 = m by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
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

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem02
