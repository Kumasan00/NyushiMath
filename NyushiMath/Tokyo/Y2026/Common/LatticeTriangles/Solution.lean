module

public import Mathlib

/-!
# 格子点から選ぶ三角形（東京大学 2026年度入試 理科・文科 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Common/LatticeTriangles/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Common.LatticeTriangles

open Finset

/-- 3n 個の格子点の集合 {(x, y) | 1 ≤ x ≤ 3, 1 ≤ y ≤ n}。 -/
def grid (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 1 3 ×ˢ Finset.Icc 1 (n : ℤ)

/-- 集合はちょうど3点からなり，その3点は座標平面上で同一直線上にない。 -/
def IsTriangle (s : Finset (ℤ × ℤ)) : Prop :=
  s.card = 3 ∧
    ¬ Collinear ℝ (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ) '' (s : Set (ℤ × ℤ)))

open scoped Classical in
/-- 相異なる3点を等確率で選ぶとき，三角形の3頂点となる確率 p_n。 -/
noncomputable def p (n : ℕ) : ℚ :=
  (((grid n).powersetCard 3).filter IsTriangle).card / ((grid n).powersetCard 3).card

/-! ### 同一直線上にある条件 -/

/-- 外積 (b - a) × (c - a)。これが 0 であることが a, b, c が同一直線上にある条件。 -/
def cross (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

/-- どの3点をとっても外積が 0 である平面の点集合は同一直線上にある。 -/
theorem collinear_of_cross {S : Set (ℝ × ℝ)} (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)) : Collinear ℝ S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact collinear_empty ℝ _
  rw [collinear_iff_of_mem ha]
  by_cases hS : ∃ b ∈ S, b ≠ a
  · obtain ⟨b, hb, hab⟩ := hS
    -- c - a は b - a の実数倍
    refine ⟨b - a, fun c hc ↦ ?_⟩
    have e := h a ha b hb c hc
    by_cases h₁ : b.1 - a.1 = 0
    · have h₂ : b.2 - a.2 ≠ 0 := fun h₂ ↦ hab (Prod.ext (by linarith) (by linarith))
      have : c.1 - a.1 = 0 := by
        rw [h₁, zero_mul] at e
        exact (mul_eq_zero.1 e.symm).resolve_right h₂
      refine ⟨(c.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩ <;> simp only [vadd_eq_add,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
        Prod.snd_sub]
      · rw [h₁]; linarith
      · field_simp; ring
    · refine ⟨(c.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩ <;> simp only [vadd_eq_add,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
        Prod.snd_sub]
      · field_simp; ring
      · field_simp; linarith
  · push Not at hS
    exact ⟨0, fun c hc ↦ ⟨0, by simp [hS c hc]⟩⟩

/-- 平面の点集合が同一直線上にあることは，どの3点をとっても外積が 0 であることと同値。 -/
theorem collinear_iff_cross (S : Set (ℝ × ℝ)) :
    Collinear ℝ S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2) := by
  refine ⟨fun h a ha b hb c hc ↦ ?_, collinear_of_cross⟩
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd S).1 h
  obtain ⟨r, rfl⟩ := hv a ha
  obtain ⟨s, rfl⟩ := hv b hb
  obtain ⟨t, rfl⟩ := hv c hc
  simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- 3点集合が三角形にならないことは，その3点が同一直線上にあることと同値。 -/
theorem not_isTriangle_iff (s : Finset (ℤ × ℤ)) (hs : s.card = 3) :
    ¬ IsTriangle s ↔ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, cross a b c = 0 := by
  simp only [IsTriangle, hs, true_and, not_not, collinear_iff_cross]
  simp only [Set.forall_mem_image, mem_coe, Prod.map_fst, Prod.map_snd]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ forall₂_congr fun c _ ↦ ?_
  rw [cross, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-! ### 同一直線上にある3点の組の分類 -/

/-- 同一直線上にある3点の組（三角形にならない組）全体。 -/
def collinearTriples (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  ((grid n).powersetCard 3).filter fun s ↦ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, cross a b c = 0

/-- 縦の直線 x = x₀ 上の3点の組全体。 -/
def vertical (n : ℕ) (x₀ : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  ((Icc 1 (n : ℤ)).powersetCard 3).image (Finset.image (x₀, ·))

/-- 和 a + c が偶数となる y 座標の組 (a, c)。 -/
def evenPairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Icc 1 (n : ℤ) ×ˢ Icc 1 (n : ℤ)).filter fun q ↦ (q.1 + q.2) % 2 = 0

/-- 各列から1点ずつとった等間隔の3点 (1, a), (2, (a + c)/2), (3, c)。 -/
def diagonalTriple (q : ℤ × ℤ) : Finset (ℤ × ℤ) := {(1, q.1), (2, (q.1 + q.2) / 2), (3, q.2)}

/-- 縦でない直線上にある3点の組全体。 -/
def diagonal (n : ℕ) : Finset (Finset (ℤ × ℤ)) := (evenPairs n).image diagonalTriple

/-- 縦の直線上の3点の組は同一直線上にある。 -/
theorem vertical_subset {n : ℕ} {x₀ : ℤ} (hx : x₀ ∈ Icc 1 3) :
    vertical n x₀ ⊆ collinearTriples n := by
  intro s hs
  simp only [vertical, mem_image, mem_powersetCard] at hs
  obtain ⟨t, ⟨ht, htc⟩, rfl⟩ := hs
  simp only [collinearTriples, mem_filter, mem_powersetCard, mem_image]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ hq
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    exact mem_product.2 ⟨hx, ht hy⟩
  · rw [card_image_of_injective _ (Prod.mk_right_injective x₀), htc]
  · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    simp [cross]

/-- 等間隔の3点は同一直線上にある。 -/
theorem diagonal_subset (n : ℕ) : diagonal n ⊆ collinearTriples n := by
  intro s hs
  simp only [diagonal, evenPairs, mem_image, mem_filter, mem_product, mem_Icc] at hs
  obtain ⟨⟨a, c⟩, ⟨⟨⟨ha₁, ha₂⟩, hc₁, hc₂⟩, hac⟩, rfl⟩ := hs
  simp only [collinearTriples, diagonalTriple, mem_filter, mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [insert_subset_iff, singleton_subset_iff, grid, mem_product, mem_Icc]
    omega
  · rw [card_eq_three]
    exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, cross]
    omega

/-- 縦の直線上の3点 (x₀, y₁), (x₀, y₂), (x₀, y₃)。 -/
theorem mem_vertical {n : ℕ} {x₀ y₁ y₂ y₃ : ℤ} (hx : x₀ ∈ Icc 1 3) (h₁ : y₁ ∈ Icc 1 (n : ℤ))
    (h₂ : y₂ ∈ Icc 1 (n : ℤ)) (h₃ : y₃ ∈ Icc 1 (n : ℤ)) (h₁₂ : y₁ ≠ y₂) (h₁₃ : y₁ ≠ y₃)
    (h₂₃ : y₂ ≠ y₃) : {(x₀, y₁), (x₀, y₂), (x₀, y₃)} ∈ (Icc 1 3).biUnion (vertical n) := by
  simp only [mem_biUnion, vertical, mem_image, mem_powersetCard]
  refine ⟨x₀, hx, {y₁, y₂, y₃}, ⟨?_, ?_⟩, by simp⟩
  · simp [insert_subset_iff, h₁, h₂, h₃]
  · rw [card_eq_three]
    exact ⟨_, _, _, h₁₂, h₁₃, h₂₃, rfl⟩

/-- 高々3点の集合が (1, a), (2, b), (3, c)（a + c = 2b）を含めば，等間隔の3点の組である。 -/
theorem mem_diagonal_of_mem {n : ℕ} {s : Finset (ℤ × ℤ)} {a b c : ℤ} (hs : s.card ≤ 3)
    (h₁ : (1, a) ∈ s) (h₂ : (2, b) ∈ s) (h₃ : (3, c) ∈ s) (ha : a ∈ Icc 1 (n : ℤ))
    (hc : c ∈ Icc 1 (n : ℤ)) (hb : a + c = 2 * b) : s ∈ diagonal n := by
  have hsub : diagonalTriple (a, c) ⊆ s := by
    simp [diagonalTriple, insert_subset_iff, show (a + c) / 2 = b by omega, h₁, h₂, h₃]
  have hcard : (diagonalTriple (a, c)).card = 3 := by
    rw [diagonalTriple, card_eq_three]
    exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  rw [← eq_of_subset_of_card_le hsub (hcard ▸ hs)]
  refine mem_image_of_mem _ (mem_filter.2 ⟨mem_product.2 ⟨ha, hc⟩, ?_⟩)
  dsimp only
  omega

/-- `mem_diagonal_of_mem` を y 座標 a, b, c を指定して適用する。 -/
local macro "diagonal_tac" a:term:max b:term:max c:term:max : tactic =>
  `(tactic| (refine mem_union_right _ (mem_diagonal_of_mem (a := $a) (b := $b) (c := $c)
    card_le_three ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (try simp only [mem_insert, mem_singleton, Prod.mk.injEq, mem_Icc, true_or, or_true]) <;>
    omega))

/-- 同一直線上の3点は，縦の直線上にあるか，各列から1点ずつ等間隔にとったものである。 -/
theorem collinearTriples_subset (n : ℕ) :
    collinearTriples n ⊆ (Icc 1 3).biUnion (vertical n) ∪ diagonal n := by
  intro s hs
  simp only [collinearTriples, mem_filter, mem_powersetCard, card_eq_three] at hs
  obtain ⟨⟨hsub, ⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨x₃, y₃⟩, h₁₂, h₁₃, h₂₃, rfl⟩, h⟩ := hs
  have e := h (x₁, y₁) (by simp) (x₂, y₂) (by simp) (x₃, y₃) (by simp)
  simp only [insert_subset_iff, singleton_subset_iff, grid, mem_product, mem_Icc] at hsub
  obtain ⟨⟨⟨hx₁, hx₁'⟩, hy₁⟩, ⟨⟨hx₂, hx₂'⟩, hy₂⟩, ⟨⟨hx₃, hx₃'⟩, hy₃⟩⟩ := hsub
  simp only [ne_eq, Prod.mk.injEq] at h₁₂ h₁₃ h₂₃
  simp only [cross] at e
  clear h
  by_cases hv : x₁ = x₂ ∧ x₂ = x₃
  · obtain ⟨rfl, rfl⟩ := hv
    exact mem_union_left _ (mem_vertical (mem_Icc.2 ⟨hx₁, hx₁'⟩) (mem_Icc.2 hy₁)
      (mem_Icc.2 hy₂) (mem_Icc.2 hy₃) (by omega) (by omega) (by omega))
  -- 縦に並ばないなら，x 座標は 1, 2, 3 の並べ替えである
  have : x₁ = 1 ∧ x₂ = 2 ∧ x₃ = 3 ∨ x₁ = 1 ∧ x₂ = 3 ∧ x₃ = 2 ∨ x₁ = 2 ∧ x₂ = 1 ∧ x₃ = 3 ∨
      x₁ = 2 ∧ x₂ = 3 ∧ x₃ = 1 ∨ x₁ = 3 ∧ x₂ = 1 ∧ x₃ = 2 ∨ x₁ = 3 ∧ x₂ = 2 ∧ x₃ = 1 := by
    interval_cases x₁ <;> interval_cases x₂ <;> interval_cases x₃ <;> omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · diagonal_tac y₁ y₂ y₃
  · diagonal_tac y₁ y₃ y₂
  · diagonal_tac y₂ y₁ y₃
  · diagonal_tac y₃ y₁ y₂
  · diagonal_tac y₂ y₃ y₁
  · diagonal_tac y₃ y₂ y₁

/-- 同一直線上の3点の組は，縦の直線上の組と等間隔の組に分かれる。 -/
theorem collinearTriples_eq (n : ℕ) :
    collinearTriples n = (Icc 1 3).biUnion (vertical n) ∪ diagonal n :=
  (collinearTriples_subset n).antisymm <|
    union_subset (biUnion_subset.2 fun _ hx ↦ vertical_subset hx) (diagonal_subset n)

/-! ### 個数の計算 -/

/-- 縦の直線 x = x₀ 上の組に属する点の x 座標は x₀。 -/
theorem fst_of_mem_vertical {n : ℕ} {x₀ : ℤ} {s : Finset (ℤ × ℤ)} (hs : s ∈ vertical n x₀)
    {q : ℤ × ℤ} (hq : q ∈ s) : q.1 = x₀ := by
  obtain ⟨t, -, rfl⟩ := mem_image.1 hs
  obtain ⟨y, -, rfl⟩ := mem_image.1 hq
  rfl

/-- 縦の直線 x = x₀ 上の3点の組は C(n, 3) 個。 -/
theorem card_vertical (n : ℕ) (x₀ : ℤ) : (vertical n x₀).card = n.choose 3 := by
  rw [vertical, card_image_of_injective _ (image_injective (Prod.mk_right_injective x₀)),
    card_powersetCard, Int.card_Icc]
  simp

/-- 等間隔の3点の組は，和が偶数の組 (a, c) と1対1に対応する。 -/
theorem card_diagonal (n : ℕ) : (diagonal n).card = (evenPairs n).card := by
  refine card_image_of_injOn fun q _ q' _ h ↦ ?_
  have h₁ : (1, q.1) ∈ diagonalTriple q' := h ▸ by simp [diagonalTriple]
  have h₃ : (3, q.2) ∈ diagonalTriple q' := h ▸ by simp [diagonalTriple]
  simp only [diagonalTriple, mem_insert, mem_singleton, Prod.mk.injEq] at h₁ h₃
  exact Prod.ext (by omega) (by omega)

/-- 同一直線上の3点の組は 3·C(n, 3) + #(和が偶数の組) 個。 -/
theorem card_collinearTriples (n : ℕ) :
    (collinearTriples n).card = 3 * n.choose 3 + (evenPairs n).card := by
  rw [collinearTriples_eq, card_union_of_disjoint, card_biUnion, card_diagonal]
  · simp [card_vertical]
  · intro x _ x' _ hxx'
    refine disjoint_left.2 fun s hs hs' ↦ hxx' ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    obtain ⟨y, hy⟩ : t.Nonempty := card_pos.1 (by rw [(mem_powersetCard.1 ht).2]; norm_num)
    rw [← fst_of_mem_vertical hs' (mem_image_of_mem _ hy)]
  · refine disjoint_biUnion_left _ _ _ |>.2 fun x _ ↦ disjoint_left.2 fun s hs hs' ↦ ?_
    obtain ⟨q, -, rfl⟩ := mem_image.1 hs'
    have h₁ := fst_of_mem_vertical hs (q := (1, q.1)) (by simp [diagonalTriple])
    have h₂ := fst_of_mem_vertical hs (q := (2, (q.1 + q.2) / 2)) (by simp [diagonalTriple])
    simp at h₁ h₂
    omega

/-- 3点の選び方の総数は C(3n, 3)。 -/
theorem card_triples (n : ℕ) : ((grid n).powersetCard 3).card = (3 * n).choose 3 := by
  rw [card_powersetCard, grid, card_product, Int.card_Icc, Int.card_Icc]
  simp

open scoped Classical in
/-- p_n = (C(3n, 3) - 3·C(n, 3) - #(和が偶数の組)) / C(3n, 3)。 -/
theorem p_eq (n : ℕ) :
    p n = (((3 * n).choose 3 : ℚ) - (3 * n.choose 3 + (evenPairs n).card)) /
      (3 * n).choose 3 := by
  have h := card_filter_add_card_filter_not (s := (grid n).powersetCard 3) IsTriangle
  rw [filter_congr fun s hs ↦ not_isTriangle_iff s (mem_powersetCard.mp hs).2, ← collinearTriples,
    card_collinearTriples, card_triples] at h
  rw [p, card_triples, ← h]
  push_cast
  ring

/-- (1) p₅ = 412/455。 -/
theorem part1 : p 5 = 412 / 455 := by
  rw [p_eq, show (evenPairs 5).card = 13 by decide]
  norm_num [Nat.choose]

/-- C(n, 3) = n(n - 1)(n - 2)/6。 -/
theorem cast_choose_three (n : ℕ) : (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

/-- n = 2m のとき，和が偶数の組 (a, c) は 2m² 個（a を決めると c は m 通り）。 -/
theorem card_evenPairs_two_mul (m : ℕ) : (evenPairs (2 * m)).card = 2 * m ^ 2 := by
  have : evenPairs (2 * m) =
      (Icc 1 (2 * m : ℤ) ×ˢ Icc 1 (m : ℤ)).image fun q ↦ (q.1, 2 * q.2 - q.1 % 2) := by
    ext ⟨a, c⟩
    simp only [evenPairs, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq,
      Prod.exists]
    push_cast
    constructor
    · intro h
      exact ⟨(c + a % 2) / 2, by omega⟩
    · rintro ⟨k, h, -, rfl⟩
      omega
  rw [this, card_image_of_injOn, card_product, Int.card_Icc, Int.card_Icc]
  · simp only [add_sub_cancel_right, Int.toNat_natCast]
    rw [show (2 * m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    ring
  · rintro ⟨a, k⟩ _ ⟨a', k'⟩ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega

/-- (2) m ≥ 2 のとき p_{2m} = m(16m - 7)/((6m - 1)(3m - 1))。 -/
theorem part2 (m : ℕ) (hm : 2 ≤ m) :
    p (2 * m) = m * (16 * m - 7) / ((6 * m - 1) * (3 * m - 1)) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  rw [p_eq, card_evenPairs_two_mul, cast_choose_three, cast_choose_three]
  push_cast
  have h₁ : (0 : ℚ) < 6 * m - 1 := by linarith
  have h₂ : (0 : ℚ) < 3 * m - 1 := by linarith
  rw [div_eq_div_iff ?_ (by positivity)]
  · ring
  · refine (div_pos (mul_pos (mul_pos ?_ ?_) ?_) (by norm_num)).ne' <;> linarith


/-! ### 別解（傾きごとに数える） -/

namespace Alt.Slope

/-- 各列から1点ずつとった一直線上の3点 (1, a), (2, a + k), (3, a + 2k) を，
左端の高さ a と傾き k の組 (a, k) で表したもの全体。 -/
def slopePairs (n : ℕ) : Finset (ℤ × ℤ) :=
  (Icc 1 (n : ℤ) ×ˢ Icc (-(n : ℤ)) n).filter fun q ↦ 1 ≤ q.1 + 2 * q.2 ∧ q.1 + 2 * q.2 ≤ n

/-- 和が偶数の組 (a, c) は，c = a + 2k により組 (a, k) と1対1に対応する。 -/
theorem card_evenPairs_eq (n : ℕ) : (evenPairs n).card = (slopePairs n).card := by
  refine card_nbij' (fun q ↦ (q.1, (q.2 - q.1) / 2)) (fun q ↦ (q.1, q.1 + 2 * q.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, c⟩ h
    simp only [evenPairs, slopePairs, coe_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq] at h ⊢
    omega
  · rintro ⟨a, k⟩ h
    simp only [evenPairs, slopePairs, coe_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq] at h ⊢
    omega
  · rintro ⟨a, c⟩ h
    simp only [evenPairs, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, k⟩ -
    simp only [Prod.mk.injEq, true_and]
    omega

/-- 傾き k（2|k| < n）の直線上に並ぶ3点の組は n - 2|k| 個。
k ≥ 0 なら 1 ≤ a ≤ n - 2k，k < 0 なら 1 - 2k ≤ a ≤ n。 -/
theorem card_slope (n : ℕ) (k : ℤ) (hk : 2 * k.natAbs < n) :
    ((slopePairs n).filter (·.2 = k)).card = n - 2 * k.natAbs := by
  rcases le_or_gt 0 k with h | h
  · have : (slopePairs n).filter (·.2 = k) = (Icc 1 (n - 2 * k)).image (·, k) := by
      ext ⟨a, k'⟩
      simp only [slopePairs, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨h₁, h₂⟩, -, -⟩, h₃, h₄⟩, rfl⟩
        exact ⟨a, by omega, rfl, rfl⟩
      · rintro ⟨a', h', rfl, rfl⟩
        omega
    rw [this, card_image_of_injective _ (Prod.mk_left_injective k), Int.card_Icc]
    omega
  · have : (slopePairs n).filter (·.2 = k) = (Icc (1 - 2 * k) n).image (·, k) := by
      ext ⟨a, k'⟩
      simp only [slopePairs, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨h₁, h₂⟩, -, -⟩, h₃, h₄⟩, rfl⟩
        exact ⟨a, by omega, rfl, rfl⟩
      · rintro ⟨a', h', rfl, rfl⟩
        omega
    rw [this, card_image_of_injective _ (Prod.mk_left_injective k), Int.card_Icc]
    omega

/-- n = 2m のとき，傾き k は 1 - m ≤ k ≤ m - 1 の範囲にあり，
組 (a, k) の個数は傾きごとの個数 2(m - |k|) の和。 -/
theorem card_slopePairs_eq_sum (m : ℕ) :
    (slopePairs (2 * m)).card = ∑ k ∈ Icc (1 - m : ℤ) (m - 1), 2 * (m - k.natAbs) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Icc (1 - m : ℤ) (m - 1))]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [card_slope _ _ (by omega)]
    omega
  · rintro ⟨a, k⟩ h
    simp only [slopePairs, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h
    simp only [coe_Icc, Set.mem_Icc]
    push_cast at h
    omega

/-- 傾き 1, 2, …, m - 1 の直線上の組の個数の和は Σ 2(m - k) = m(m - 1)。 -/
theorem sum_slope_pos (m : ℕ) : ∑ k ∈ Ico 1 m, 2 * (m - k) = m * (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [sum_Ico_reflect (fun j ↦ 2 * j) 1 (by omega), Nat.add_sub_cancel_left,
    Nat.add_sub_cancel, ← mul_sum, ← sum_range_id_mul_two, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot hm]
  ring

/-- 傾きごとの個数の和：2m + 2 Σ_{k=1}^{m-1} 2(m - k) = 2m²（傾き -k の個数は傾き k の個数に等しい）。 -/
theorem sum_slopes (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Icc (1 - m : ℤ) (m - 1), 2 * (m - k.natAbs) = 2 * m ^ 2 := by
  have hsplit : Icc (1 - m : ℤ) (m - 1) = Icc (1 - m : ℤ) (-1) ∪ insert 0 (Icc 1 (m - 1)) := by
    ext k
    simp only [mem_Icc, mem_union, mem_insert]
    omega
  have hneg : ∑ k ∈ Icc (1 - m : ℤ) (-1), 2 * (m - k.natAbs) = ∑ k ∈ Ico 1 m, 2 * (m - k) := by
    refine sum_nbij' Int.natAbs (fun j ↦ -(j : ℤ)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk
      simp only [mem_Icc, mem_Ico] at hk ⊢
      omega
    · intro j hj
      simp only [mem_Icc, mem_Ico] at hj ⊢
      omega
    · intro k hk
      simp only [mem_Icc] at hk
      omega
    · intro j _
      simp
  have hpos : ∑ k ∈ Icc (1 : ℤ) (m - 1), 2 * (m - k.natAbs) = ∑ k ∈ Ico 1 m, 2 * (m - k) := by
    refine sum_nbij' Int.natAbs (fun j ↦ (j : ℤ)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk
      simp only [mem_Icc, mem_Ico] at hk ⊢
      omega
    · intro j hj
      simp only [mem_Icc, mem_Ico] at hj ⊢
      omega
    · intro k hk
      simp only [mem_Icc] at hk
      omega
    · intro j _
      simp
  rw [hsplit, sum_union, sum_insert (by simp), hneg, hpos, sum_slope_pos]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [Int.natAbs_zero, Nat.sub_zero, Nat.add_sub_cancel_left]
    ring
  · refine disjoint_left.2 fun k hk hk' ↦ ?_
    simp only [mem_Icc, mem_insert] at hk hk'
    omega

/-- (1) 別解（傾きごとに数える）：p₅ = 412/455。 -/
theorem part1 : p 5 = 412 / 455 := by
  have h : (slopePairs 5).card = 13 := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Icc (-2 : ℤ) 2)]
    · rw [sum_congr rfl fun k hk ↦ card_slope 5 k (by rw [mem_Icc] at hk; omega)]
      decide
    · rintro ⟨a, k⟩ h
      simp only [slopePairs, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h
      simp only [coe_Icc, Set.mem_Icc]
      push_cast at h
      omega
  rw [p_eq, card_evenPairs_eq, h]
  norm_num [Nat.choose]

/-- (2) 別解（傾きごとに数える）：m ≥ 2 のとき p_{2m} = m(16m - 7)/((6m - 1)(3m - 1))。 -/
theorem part2 (m : ℕ) (hm : 2 ≤ m) :
    p (2 * m) = m * (16 * m - 7) / ((6 * m - 1) * (3 * m - 1)) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  rw [p_eq, card_evenPairs_eq, card_slopePairs_eq_sum, sum_slopes m (by omega),
    cast_choose_three, cast_choose_three]
  push_cast
  have h₁ : (0 : ℚ) < 6 * m - 1 := by linarith
  have h₂ : (0 : ℚ) < 3 * m - 1 := by linarith
  rw [div_eq_div_iff ?_ (by positivity)]
  · ring
  · refine (div_pos (mul_pos (mul_pos ?_ ?_) ?_) (by norm_num)).ne' <;> linarith

end Alt.Slope

/-! ### 別解（漸化式） -/

namespace Alt.Recurrence

/-- n = 2m + 2 のとき，両端の高さ a, c がともに 2 以上 2m + 1 以下である組は，
高さを 1 ずつ下げると n = 2m の組と1対1に対応する。 -/
theorem card_inner (m : ℕ) :
    ((evenPairs (2 * m + 2)).filter fun q : ℤ × ℤ ↦
      2 ≤ q.1 ∧ q.1 ≤ 2 * m + 1 ∧ 2 ≤ q.2 ∧ q.2 ≤ 2 * m + 1).card = (evenPairs (2 * m)).card := by
  refine card_nbij' (fun q ↦ (q.1 - 1, q.2 - 1)) (fun q ↦ (q.1 + 1, q.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, c⟩ h
    simp only [evenPairs, coe_filter, mem_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq] at h ⊢
    push_cast at h ⊢
    omega
  · rintro ⟨a, c⟩ h
    simp only [evenPairs, coe_filter, mem_filter, mem_product, mem_Icc,
      Set.mem_ofPred_eq] at h ⊢
    push_cast at h ⊢
    omega
  · rintro ⟨a, c⟩ -
    simp
  · rintro ⟨a, c⟩ -
    simp

/-- n = 2m + 2 のとき，a または c が 1 か 2m + 2 である組は 4m + 2 個。
a = 1（c は奇数）が m + 1 個，a = 2m + 2（c は偶数）が m + 1 個，
残りで c = 1（a は 3 以上の奇数）が m 個，c = 2m + 2（a は 2m 以下の偶数）が m 個。 -/
theorem card_border (m : ℕ) :
    ((evenPairs (2 * m + 2)).filter fun q : ℤ × ℤ ↦
      ¬ (2 ≤ q.1 ∧ q.1 ≤ 2 * m + 1 ∧ 2 ≤ q.2 ∧ q.2 ≤ 2 * m + 1)).card = 4 * m + 2 := by
  have h : ((evenPairs (2 * m + 2)).filter fun q : ℤ × ℤ ↦
      ¬ (2 ≤ q.1 ∧ q.1 ≤ 2 * m + 1 ∧ 2 ≤ q.2 ∧ q.2 ≤ 2 * m + 1)) =
      (Icc (0 : ℤ) m).image (fun j ↦ ((1 : ℤ), 2 * j + 1)) ∪
        (Icc (0 : ℤ) m).image (fun j ↦ (2 * (m : ℤ) + 2, 2 * j + 2)) ∪
        (Icc (1 : ℤ) m).image (fun j ↦ (2 * j + 1, (1 : ℤ))) ∪
        (Icc (1 : ℤ) m).image (fun j ↦ (2 * j, 2 * (m : ℤ) + 2)) := by
    ext ⟨a, c⟩
    simp only [evenPairs, mem_filter, mem_product, mem_Icc, mem_union, mem_image,
      Prod.mk.injEq]
    push_cast
    constructor
    · rintro ⟨⟨⟨⟨ha₁, ha₂⟩, hc₁, hc₂⟩, hp⟩, hn⟩
      rcases (show a = 1 ∨ a = 2 * m + 2 ∨ c = 1 ∨ c = 2 * m + 2 by omega) with h | h | h | h
      · exact Or.inl <| Or.inl <| Or.inl ⟨(c - 1) / 2, by omega, by omega, by omega⟩
      · exact Or.inl <| Or.inl <| Or.inr ⟨(c - 2) / 2, by omega, by omega, by omega⟩
      · by_cases ha : a = 1
        · exact Or.inl <| Or.inl <| Or.inl ⟨0, by omega, by omega, by omega⟩
        · by_cases ha' : a = 2 * m + 2
          · exact Or.inl <| Or.inl <| Or.inr ⟨(c - 2) / 2, by omega, by omega, by omega⟩
          · exact Or.inl <| Or.inr ⟨(a - 1) / 2, by omega, by omega, by omega⟩
      · by_cases ha : a = 1
        · exact Or.inl <| Or.inl <| Or.inl ⟨(c - 1) / 2, by omega, by omega, by omega⟩
        · by_cases ha' : a = 2 * m + 2
          · exact Or.inl <| Or.inl <| Or.inr ⟨(c - 2) / 2, by omega, by omega, by omega⟩
          · exact Or.inr ⟨a / 2, by omega, by omega, by omega⟩
    · rintro (((⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩) | ⟨j, hj, rfl, rfl⟩) |
        ⟨j, hj, rfl, rfl⟩) <;> omega
  rw [h, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective, card_image_of_injective, card_image_of_injective,
    card_image_of_injective, Int.card_Icc, Int.card_Icc]
  · omega
  -- 残りは，4つの対応 j ↦ (a, c) が単射であることと，4つの部分が互いに交わらないこと
  all_goals first
    | (intro j j' hj; simp only [Prod.mk.injEq] at hj; omega)
    | (rw [disjoint_left]
       rintro ⟨a, c⟩ hq hq'
       simp only [mem_union, mem_image, mem_Icc, Prod.mk.injEq] at hq hq'
       obtain ⟨j', hj', h₁, h₂⟩ := hq'
       (try casesm* _ ∨ _) <;> obtain ⟨j, hj, h₃, h₄⟩ := hq <;> omega)

/-- 漸化式 q_{m+1} = q_m + (4(m + 1) - 2)（q_m は n = 2m のときの和が偶数の組 (a, c) の個数）。 -/
theorem card_evenPairs_succ (m : ℕ) :
    (evenPairs (2 * (m + 1))).card = (evenPairs (2 * m)).card + (4 * m + 2) := by
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, ← card_filter_add_card_filter_not
    (p := fun q : ℤ × ℤ ↦ 2 ≤ q.1 ∧ q.1 ≤ 2 * m + 1 ∧ 2 ≤ q.2 ∧ q.2 ≤ 2 * m + 1),
    card_inner, card_border]

/-- 漸化式を解いて q_m = 2m²（q₀ = 0）。 -/
theorem card_evenPairs_eq_two_mul_sq (m : ℕ) : (evenPairs (2 * m)).card = 2 * m ^ 2 := by
  induction m with
  | zero => simp [evenPairs]
  | succ m ih =>
    rw [card_evenPairs_succ, ih]
    ring

/-- (2) 別解（漸化式）：m ≥ 2 のとき p_{2m} = m(16m - 7)/((6m - 1)(3m - 1))。 -/
theorem part2 (m : ℕ) (hm : 2 ≤ m) :
    p (2 * m) = m * (16 * m - 7) / ((6 * m - 1) * (3 * m - 1)) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  rw [p_eq, card_evenPairs_eq_two_mul_sq, cast_choose_three, cast_choose_three]
  push_cast
  have h₁ : (0 : ℚ) < 6 * m - 1 := by linarith
  have h₂ : (0 : ℚ) < 3 * m - 1 := by linarith
  rw [div_eq_div_iff ?_ (by positivity)]
  · ring
  · refine (div_pos (mul_pos (mul_pos ?_ ?_) ?_) (by norm_num)).ne' <;> linarith

end Alt.Recurrence

end NyushiMath.Tokyo.Y2026.Common.LatticeTriangles
