module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Tetrahedron

/-!
# 電気通信大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateScience/Problem03/README.md)

座標空間を `ℝ × ℝ × ℝ`，格子点を整数の組 `p : ℤ × ℤ × ℤ` で表し，格子点 p が図形 K に含まれる
ことを `toSpace p ∈ K` で表す。四面体（内部・面・辺・頂点を含む）は4頂点の凸包 `convexHull` で表す。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateScience.Problem03

/-- 格子点 p = (x, y, z)（x, y, z は整数）を座標空間の点とみたもの。 -/
def toSpace (p : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))

/-- 図形 K に含まれる格子点全体。 -/
def latticePoints (K : Set (ℝ × ℝ × ℝ)) : Set (ℤ × ℤ × ℤ) := {p | toSpace p ∈ K}

/-- 四面体 U：4点 (0, 0, 0)，(2n, 0, 0)，(0, 2n, 0)，(0, 0, 2n) を頂点とする四面体（内部・面・辺・
頂点を含む）。 -/
def U (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ {(0, 0, 0), (2 * (n : ℝ), 0, 0), (0, 2 * (n : ℝ), 0), (0, 0, 2 * (n : ℝ))}

/-- 四面体 V：4点 (0, 2n + 1, 0)，(2n, 2n + 1, 0)，(0, 1, 0)，(0, 2n + 1, 2n) を頂点とする四面体
（内部・面・辺・頂点を含む）。 -/
def V (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ {(0, 2 * (n : ℝ) + 1, 0), (2 * (n : ℝ), 2 * (n : ℝ) + 1, 0), (0, 1, 0),
    (0, 2 * (n : ℝ) + 1, 2 * (n : ℝ))}

/-- U と V の共通部分 W。 -/
def W (n : ℕ) : Set (ℝ × ℝ × ℝ) := U n ∩ V n

/-- L(m)：x ≥ 0，y ≥ 0，x + y ≤ m を満たす整数の組 (x, y) の個数。 -/
noncomputable def L (m : ℕ) : ℕ := {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m}.ncard

/-- S(k)：U に含まれる格子点のうち，平面 z = 2n - k 上にある格子点の個数。 -/
noncomputable def S (n k : ℕ) : ℕ :=
  (latticePoints (U n ∩ {q | q.2.2 = 2 * (n : ℝ) - k})).ncard

/-- T(n)：U に含まれる格子点の個数。 -/
noncomputable def T (n : ℕ) : ℕ := (latticePoints (U n)).ncard

/-- (4) の対象：W に含まれる格子点のうち，z 座標が最大となる格子点全体。 -/
def topPoints (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | p ∈ latticePoints (W n) ∧ ∀ q ∈ latticePoints (W n), q.2.2 ≤ p.2.2}

/-- α(n)：W に含まれる格子点の個数。 -/
noncomputable def α (n : ℕ) : ℕ := (latticePoints (W n)).ncard

/-- x ≥ 0，y ≥ 0，x + y ≤ m を満たす整数の組 (x, y) は有限個。 -/
theorem finite_triangle (m : ℕ) : {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m}.Finite := by
  refine (Set.finite_Icc ((0 : ℤ), (0 : ℤ)) ((m : ℤ), (m : ℤ))).subset ?_
  rintro ⟨x, y⟩ h
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Prod.mk_le_mk] at h ⊢
  omega

/-- (1) L(m) = (m + 1)(m + 2)/2。 -/
theorem part1 (m : ℕ) : (L m : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
  -- A：三角形の部分。B：A を点 (m/2, m/2) に関して対称に移した部分 x ≤ m，y ≤ m，x + y ≥ m。
  set A : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m} with hA
  set B : Set (ℤ × ℤ) := (fun p ↦ ((m : ℤ) - p.1, (m : ℤ) - p.2)) '' A with hB
  have hBcard : B.ncard = A.ncard := by
    refine Set.ncard_image_of_injective _ fun p q h ↦ ?_
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  -- A と B の和集合は正方形 0 ≤ x ≤ m，0 ≤ y ≤ m で，格子点は (m + 1)² 個。
  have hunion : (A ∪ B).ncard = (m + 1) ^ 2 := by
    have h : A ∪ B = ↑(Finset.Icc (0 : ℤ) m ×ˢ Finset.Icc (0 : ℤ) m) := by
      ext ⟨x, y⟩
      simp only [hA, hB, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Prod.exists,
        Prod.mk.injEq, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (h | ⟨a, b, h, rfl, rfl⟩) <;> omega
      · intro h
        by_cases hxy : x + y ≤ m
        · exact Or.inl (by omega)
        · exact Or.inr ⟨m - x, m - y, by omega, by omega, by omega⟩
    rw [h, Set.ncard_coe_finset, Finset.card_product, Int.card_Icc]
    simp [sq]
  -- A と B の共通部分は対角線 x + y = m（0 ≤ x ≤ m）で，格子点は m + 1 個。
  have hinter : (A ∩ B).ncard = m + 1 := by
    have h : A ∩ B = (fun x : ℤ ↦ (x, (m : ℤ) - x)) '' ↑(Finset.Icc (0 : ℤ) m) := by
      ext ⟨x, y⟩
      simp only [hA, hB, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Prod.exists,
        Prod.mk.injEq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · rintro ⟨h, a, b, h', rfl, rfl⟩
        exact ⟨m - a, by omega, rfl, by omega⟩
      · rintro ⟨a, h, rfl, rfl⟩
        exact ⟨by omega, m - a, a, by omega, by omega, rfl⟩
    rw [h, Set.ncard_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, Set.ncard_coe_finset,
      Int.card_Icc]
    simp
  have hfin : A.Finite := finite_triangle m
  have h := Set.ncard_union_add_ncard_inter A B hfin (hfin.image _)
  rw [hunion, hinter, hBcard] at h
  have h' : ((m : ℚ) + 1) ^ 2 + (m + 1) = A.ncard + A.ncard := by exact_mod_cast h
  change (A.ncard : ℚ) = _
  linarith

/-- 格子点 (x, y, z) が U に含まれる条件は x ≥ 0，y ≥ 0，z ≥ 0，x + y + z ≤ 2n。 -/
theorem toSpace_mem_U {n : ℕ} (hn : 0 < n) (p : ℤ × ℤ × ℤ) :
    toSpace p ∈ U n ↔ 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 2 * n := by
  have h2n : (0 : ℝ) < 2 * n := by positivity
  rw [U, show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl,
    NyushiMath.convexHull_tetrahedron_axes h2n h2n h2n]
  simp only [toSpace, Set.mem_ofPred_eq, ← add_div, div_le_one h2n]
  norm_cast

/-- S(k) = L(k)：平面 z = 2n - k による U の切り口は直角二等辺三角形 x ≥ 0，y ≥ 0，x + y ≤ k。 -/
theorem S_eq_L {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ 2 * n) : S n k = L k := by
  have h : latticePoints (U n ∩ {q | q.2.2 = 2 * (n : ℝ) - k}) =
      (fun p : ℤ × ℤ ↦ (p.1, p.2, 2 * (n : ℤ) - k)) ''
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ k} := by
    ext ⟨x, y, z⟩
    have hz : (toSpace (x, y, z)).2.2 = 2 * (n : ℝ) - k ↔ z = 2 * n - k := by
      simp only [toSpace]
      norm_cast
    simp only [latticePoints, Set.mem_ofPred_eq, Set.mem_inter_iff, toSpace_mem_U hn, hz,
      Set.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨x, y, by omega, rfl, rfl, rfl⟩
    · rintro ⟨a, b, h, rfl, rfl, rfl⟩
      omega
  rw [S, h, Set.ncard_image_of_injective _ fun p q h ↦ ?_, L]
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

/-- (2) 0 ≤ k ≤ 2n のとき S(k) = (k + 1)(k + 2)/2。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ 2 * n) :
    (S n k : ℚ) = ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2 := by
  rw [S_eq_L hn hk, part1]

/-- 切り口ごとに数える：有限集合 A の要素 a を f a = k（k = 0, 1, …, N - 1）で分けて数えて足す。 -/
theorem ncard_eq_sum_slice {α : Type*} {A : Set α} (hA : A.Finite) (f : α → ℕ) {N : ℕ}
    (hf : ∀ a ∈ A, f a < N) : A.ncard = ∑ k ∈ Finset.range N, {a ∈ A | f a = k}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, Finset.card_eq_sum_card_fiberwise (f := f)
    (t := Finset.range N) fun a ha ↦ by simpa using hf a (by simpa using ha)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp

/-- x ≥ 0，y ≥ 0，z ≥ 0，x + y + z ≤ N を満たす格子点は有限個。 -/
theorem finite_tetrahedron (N : ℕ) :
    {p : ℤ × ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ N}.Finite := by
  refine (Set.finite_Icc ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ((N : ℤ), (N : ℤ), (N : ℤ))).subset ?_
  rintro ⟨x, y, z⟩ h
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Prod.mk_le_mk] at h ⊢
  omega

/-- 四面体 x ≥ 0，y ≥ 0，z ≥ 0，x + y + z ≤ N の格子点の個数は，平面 z = N - k 上の L(k) 個を
k = 0, 1, …, N について足したもの。 -/
theorem ncard_tetrahedron_eq_sum (N : ℕ) :
    {p : ℤ × ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ N}.ncard =
      ∑ k ∈ Finset.range (N + 1), L k := by
  rw [ncard_eq_sum_slice (finite_tetrahedron N) (fun p ↦ ((N : ℤ) - p.2.2).toNat) (N := N + 1)
    fun p hp ↦ by simp only [Set.mem_ofPred_eq] at hp; omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h : {p ∈ {p : ℤ × ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ N} |
      ((N : ℤ) - p.2.2).toNat = k} =
      (fun p : ℤ × ℤ ↦ (p.1, p.2, (N : ℤ) - k)) '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ k} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hz⟩
      exact ⟨x, y, by omega, rfl, rfl, by omega⟩
    · rintro ⟨a, b, h, rfl, rfl, rfl⟩
      omega
  rw [h, Set.ncard_image_of_injective _ fun p q h ↦ ?_, L]
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

/-- 連続する整数の積の和：
Σ_{k=0}^{N} (k + 1)(k + 2)/2 = (1/6) Σ_{k=0}^{N} {(k + 1)(k + 2)(k + 3) - k(k + 1)(k + 2)}
= (N + 1)(N + 2)(N + 3)/6。 -/
theorem sum_L (N : ℕ) :
    ((∑ k ∈ Finset.range (N + 1), L k : ℕ) : ℚ) =
      ((N : ℚ) + 1) * ((N : ℚ) + 2) * ((N : ℚ) + 3) / 6 := by
  have h (k : ℕ) : (L k : ℚ) = (((k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) + 1) * ((k + 1 : ℕ) + 2)) / 6 -
      ((k : ℚ) * (k + 1) * (k + 2)) / 6 := by
    rw [part1]
    push_cast
    ring
  rw [Nat.cast_sum, Finset.sum_congr rfl fun k _ ↦ h k,
    Finset.sum_range_sub fun k : ℕ ↦ ((k : ℚ) * (k + 1) * (k + 2)) / 6]
  push_cast
  ring

/-- U の格子点は，四面体 x ≥ 0，y ≥ 0，z ≥ 0，x + y + z ≤ 2n の格子点。 -/
theorem latticePoints_U {n : ℕ} (hn : 0 < n) :
    latticePoints (U n) = {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
      p.1 + p.2.1 + p.2.2 ≤ ((2 * n : ℕ) : ℤ)} := by
  ext p
  simp [latticePoints, toSpace_mem_U hn]

/-- (3) T(n) = (2n + 1)(2n + 2)(2n + 3)/6。 -/
theorem part3 (n : ℕ) (hn : 0 < n) :
    (T n : ℚ) = (2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 3) / 6 := by
  rw [T, latticePoints_U hn, ncard_tetrahedron_eq_sum, sum_L]
  push_cast
  ring

/-- 格子点 (x, y, z) が V に含まれる条件は x ≥ 0，z ≥ 0，y ≤ 2n + 1，x - y + z + 1 ≤ 0。 -/
theorem toSpace_mem_V {n : ℕ} (hn : 0 < n) (p : ℤ × ℤ × ℤ) :
    toSpace p ∈ V n ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 ≤ 2 * n + 1 ∧ p.1 - p.2.1 + p.2.2 + 1 ≤ 0 := by
  have h2n : (0 : ℝ) < 2 * n := by positivity
  obtain ⟨x, y, z⟩ := p
  -- 整数の条件を実数の条件に直す。
  have hcast : (0 ≤ x ∧ 0 ≤ z ∧ y ≤ 2 * n + 1 ∧ x - y + z + 1 ≤ 0) ↔
      ((0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ z ∧ (y : ℝ) ≤ 2 * n + 1 ∧ (x : ℝ) - y + z + 1 ≤ 0) := by
    norm_cast
  rw [hcast, V, NyushiMath.mem_convexHull_tetrahedron_iff]
  simp only [toSpace, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨s, t, u, hs, ht, hu, h, hx, hy, hz⟩
    rw [hx, hy, hz]
    have := mul_nonneg h2n.le (sub_nonneg.2 h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [mul_nonneg h2n.le hs, mul_nonneg h2n.le ht, mul_nonneg h2n.le hu]
  · rintro ⟨hx, hz, hy, h⟩
    refine ⟨x / (2 * n), (2 * n + 1 - y) / (2 * n), z / (2 * n), by positivity,
      div_nonneg (by linarith) h2n.le, by positivity, ?_, ?_, ?_, ?_⟩
    · rw [← add_div, ← add_div, div_le_one h2n]
      linarith
    all_goals
      field_simp
      ring

/-- 格子点 (x, y, z) が W に含まれる条件は x ≥ 0，z ≥ 0，x + z + 1 ≤ y ≤ 2n - x - z。 -/
theorem mem_latticePoints_W {n : ℕ} (hn : 0 < n) (p : ℤ × ℤ × ℤ) :
    p ∈ latticePoints (W n) ↔
      0 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.2 + 1 ≤ p.2.1 ∧ p.2.1 ≤ 2 * n - p.1 - p.2.2 := by
  rw [latticePoints, Set.mem_ofPred_eq, W, Set.mem_inter_iff, toSpace_mem_U hn, toSpace_mem_V hn]
  omega

/-- (4) W に含まれる格子点のうち z 座標が最大となるものは (0, n, n - 1) と (0, n + 1, n - 1)。 -/
theorem part4 (n : ℕ) (hn : 0 < n) :
    topPoints n = {(0, (n : ℤ), (n : ℤ) - 1), (0, (n : ℤ) + 1, (n : ℤ) - 1)} := by
  ext ⟨x, y, z⟩
  simp only [topPoints, Set.mem_ofPred_eq, mem_latticePoints_W hn, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · -- (0, n, n - 1) ∈ W より z ≥ n - 1。一方 x + z + 1 ≤ 2n - x - z より z ≤ n - 1/2 なので，
    -- z = n - 1，x = 0，n ≤ y ≤ n + 1。
    rintro ⟨h, hmax⟩
    have hz := hmax (0, n, n - 1) (by dsimp only; omega)
    dsimp only at hz
    omega
  · -- W の格子点は z ≤ n - 1/2 を満たすので，z = n - 1 が最大。
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      exact ⟨by omega, fun q hq ↦ by omega⟩

/-- W の y ≤ n の部分 W' の格子点は，(x, y, z) ↦ (x, n - y, z) により，四面体 x ≥ 0，y ≥ 0，z ≥ 0，
x + y + z ≤ n - 1 の格子点と1対1に対応する。 -/
theorem ncard_W_half {n : ℕ} (hn : 0 < n) :
    {p ∈ latticePoints (W n) | p.2.1 ≤ n}.ncard =
      {p : ℤ × ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
        p.1 + p.2.1 + p.2.2 ≤ (n - 1 : ℕ)}.ncard := by
  have h : {p ∈ latticePoints (W n) | p.2.1 ≤ n} =
      (fun p : ℤ × ℤ × ℤ ↦ (p.1, (n : ℤ) - p.2.1, p.2.2)) ''
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ (n - 1 : ℕ)} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, mem_latticePoints_W hn, Set.mem_image, Prod.exists,
      Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨x, n - y, z, by omega, rfl, by omega, rfl⟩
    · rintro ⟨a, b, c, h, rfl, rfl, rfl⟩
      omega
  rw [h, Set.ncard_image_of_injective _ fun p q h ↦ ?_]
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (by omega) h.2.2)

/-- W の格子点は有限個。 -/
theorem finite_latticePoints_W {n : ℕ} (hn : 0 < n) : (latticePoints (W n)).Finite := by
  refine (finite_tetrahedron (2 * n)).subset fun p hp ↦ ?_
  rw [mem_latticePoints_W hn] at hp
  simp only [Set.mem_ofPred_eq]
  omega

/-- W は平面 y = n + 1/2 に関して対称なので，α(n) は W' の格子点の個数の 2 倍。 -/
theorem α_eq_two_mul {n : ℕ} (hn : 0 < n) :
    α n = 2 * {p ∈ latticePoints (W n) | p.2.1 ≤ n}.ncard := by
  set A := {p ∈ latticePoints (W n) | p.2.1 ≤ n} with hA
  have hunion : latticePoints (W n) =
      A ∪ (fun p : ℤ × ℤ × ℤ ↦ (p.1, 2 * (n : ℤ) + 1 - p.2.1, p.2.2)) '' A := by
    ext ⟨x, y, z⟩
    simp only [hA, Set.mem_union, Set.mem_ofPred_eq, mem_latticePoints_W hn, Set.mem_image,
      Prod.exists, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hy : y ≤ n
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr ⟨x, 2 * n + 1 - y, z, by omega, rfl, by omega, rfl⟩
    · rintro (h | ⟨a, b, c, h, rfl, rfl, rfl⟩) <;> omega
  have hdisj : Disjoint A
      ((fun p : ℤ × ℤ × ℤ ↦ (p.1, 2 * (n : ℤ) + 1 - p.2.1, p.2.2)) '' A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨-, h⟩ ⟨q, ⟨-, hq⟩, rfl⟩
    dsimp only at h
    omega
  have hfin : A.Finite := (finite_latticePoints_W hn).subset fun p hp ↦ hp.1
  rw [α, hunion, Set.ncard_union_eq hdisj hfin (hfin.image _),
    Set.ncard_image_of_injective _ fun p q h ↦ ?_, two_mul]
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (by omega) h.2.2)

/-- (5) α(n) = n(n + 1)(n + 2)/3。 -/
theorem part5 (n : ℕ) (hn : 0 < n) :
    (α n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 3 := by
  rw [α_eq_two_mul hn, ncard_W_half hn, ncard_tetrahedron_eq_sum, Nat.cast_mul, sum_L,
    Nat.cast_sub hn]
  push_cast
  ring

namespace Alt.Slice

/-- W と平面 z = l の交わりにおいて，直線 x = b（0 ≤ b ≤ n - l - 1）上の格子点は
b + l + 1 ≤ y ≤ 2n - l - b の 2(n - l - b) 個。 -/
theorem ncard_line {n : ℕ} (hn : 0 < n) {l b : ℕ} (h : l + b < n) :
    {p ∈ {p ∈ latticePoints (W n) | p.2.2.toNat = l} | p.1.toNat = b}.ncard =
      2 * (n - l - b) := by
  have hs : {p ∈ {p ∈ latticePoints (W n) | p.2.2.toNat = l} | p.1.toNat = b} =
      (fun y : ℤ ↦ ((b : ℤ), y, (l : ℤ))) ''
        ↑(Finset.Icc ((b : ℤ) + l + 1) (2 * n - l - b)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, mem_latticePoints_W hn, Set.mem_image, Finset.coe_Icc,
      Set.mem_Icc, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨y, by omega, by omega, rfl, by omega⟩
    · rintro ⟨a, h, rfl, rfl, rfl⟩
      omega
  rw [hs, Set.ncard_image_of_injective _ fun a b h ↦ by simpa using h, Set.ncard_coe_finset,
    Int.card_Icc]
  omega

/-- Σ_{b=0}^{m-1} 2(m - b) = 2(m + (m - 1) + … + 1) = m(m + 1)。 -/
theorem sum_two_mul_sub (m : ℕ) : ∑ b ∈ Finset.range m, 2 * (m - b) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun b _ ↦ by rw [Nat.add_sub_add_right], ih]
    simp only [Nat.sub_zero]
    ring

/-- W の平面 z = l（0 ≤ l ≤ n - 1）上の格子点は (n - l)(n - l + 1) 個。 -/
theorem ncard_plane {n : ℕ} (hn : 0 < n) {l : ℕ} (hl : l < n) :
    {p ∈ latticePoints (W n) | p.2.2.toNat = l}.ncard = (n - l) * (n - l + 1) := by
  have hfin : {p ∈ latticePoints (W n) | p.2.2.toNat = l}.Finite :=
    (finite_latticePoints_W hn).subset fun p hp ↦ hp.1
  rw [ncard_eq_sum_slice hfin (fun p ↦ p.1.toNat) (N := n - l) fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, mem_latticePoints_W hn] at hp; omega,
    ← sum_two_mul_sub]
  refine Finset.sum_congr rfl fun b hb ↦ ncard_line hn ?_
  rw [Finset.mem_range] at hb
  omega

/-- Σ_{l=0}^{n-1} (n - l)(n - l + 1) = n(n + 1) + (n - 1)n + … + 1・2 = n(n + 1)(n + 2)/3。 -/
theorem sum_sub_mul (n : ℕ) :
    ((∑ l ∈ Finset.range n, (n - l) * (n - l + 1) : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun b _ ↦ by rw [Nat.add_sub_add_right],
      Nat.cast_add, ih]
    simp only [Nat.sub_zero]
    push_cast
    ring

/-- (5) 別解（平面 z = l と直線 x = b で切って数える）：α(n) = n(n + 1)(n + 2)/3。 -/
theorem part5 (n : ℕ) (hn : 0 < n) :
    (α n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 3 := by
  rw [← sum_sub_mul, α, ncard_eq_sum_slice (finite_latticePoints_W hn) (fun p ↦ p.2.2.toNat)
    (N := n) fun p hp ↦ by rw [mem_latticePoints_W hn] at hp; omega]
  congr 1
  exact Finset.sum_congr rfl fun l hl ↦ ncard_plane hn (Finset.mem_range.1 hl)

end Alt.Slice

namespace Alt.StarsAndBars

/-- x ≥ 0，y ≥ 0，x + y ≤ m を満たす整数の組 (x, y) は，w = m - x - y とおくと x + y + w = m を満たす
0以上の整数の組 (x, y, w) と1対1に対応し，その個数は重複組合せの ₘ₊₂Cₘ。 -/
theorem L_eq_choose (m : ℕ) : L m = (m + 2).choose m := by
  have h : {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m} =
      (fun x : Fin 3 → ℕ ↦ ((x 0 : ℤ), (x 1 : ℤ))) '' {x | ∑ i, x i = m} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.sum_univ_three, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨![x.toNat, y.toNat, (m - x - y).toNat], ?_⟩
      simp only [Matrix.cons_val]
      omega
    · rintro ⟨a, h, rfl, rfl⟩
      omega
  rw [L, h, Set.InjOn.ncard_image fun a ha b hb hab ↦ ?_, NyushiMath.ncard_sum_eq 3 m]
  · rfl
  · simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Prod.mk.injEq] at ha hb hab
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- x ≥ 0，y ≥ 0，z ≥ 0，x + y + z ≤ N を満たす格子点 (x, y, z) は，w = N - x - y - z とおくと
x + y + z + w = N を満たす0以上の整数の組 (x, y, z, w) と1対1に対応し，その個数は重複組合せの
ₙ₊₃Cₙ（n = N）。 -/
theorem ncard_tetrahedron_eq_choose (N : ℕ) :
    {p : ℤ × ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ N}.ncard =
      (N + 3).choose N := by
  have h : {p : ℤ × ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ N} =
      (fun x : Fin 4 → ℕ ↦ ((x 0 : ℤ), (x 1 : ℤ), (x 2 : ℤ))) '' {x | ∑ i, x i = N} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Fin.sum_univ_four, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨![x.toNat, y.toNat, z.toNat, (N - x - y - z).toNat], ?_⟩
      simp only [Matrix.cons_val]
      omega
    · rintro ⟨a, h, rfl, rfl, rfl⟩
      omega
  rw [h, Set.InjOn.ncard_image fun a ha b hb hab ↦ ?_, NyushiMath.ncard_sum_eq 4 N]
  · rfl
  · simp only [Set.mem_ofPred_eq, Fin.sum_univ_four, Prod.mk.injEq] at ha hb hab
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- ₙ₊₃Cₙ = ₙ₊₃C₃ = (n + 1)(n + 2)(n + 3)/6（n = N）。 -/
theorem cast_choose_three (N : ℕ) :
    ((N + 3).choose N : ℚ) = ((N : ℚ) + 1) * ((N : ℚ) + 2) * ((N : ℚ) + 3) / 6 := by
  rw [Nat.choose_symm_add, Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]
  ring

/-- (1) 別解（重複組合せ）：L(m) = (m + 1)(m + 2)/2。 -/
theorem part1 (m : ℕ) : (L m : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
  rw [L_eq_choose, Nat.choose_symm_add, Nat.cast_choose_two]
  push_cast
  ring

/-- (3) 別解（重複組合せ）：T(n) = (2n + 1)(2n + 2)(2n + 3)/6。 -/
theorem part3 (n : ℕ) (hn : 0 < n) :
    (T n : ℚ) = (2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 3) / 6 := by
  rw [T, latticePoints_U hn, ncard_tetrahedron_eq_choose, cast_choose_three]
  push_cast
  ring

/-- (5) 別解（重複組合せ）：α(n) = n(n + 1)(n + 2)/3。 -/
theorem part5 (n : ℕ) (hn : 0 < n) :
    (α n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 3 := by
  rw [α_eq_two_mul hn, ncard_W_half hn, ncard_tetrahedron_eq_choose, Nat.cast_mul,
    cast_choose_three, Nat.cast_sub hn]
  push_cast
  ring

end Alt.StarsAndBars

end NyushiMath.UEC.Y2026.LateScience.Problem03
