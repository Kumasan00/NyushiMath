module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Sum
import NyushiMath.Lib.Triangle

/-!
# 横浜国立大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem02

open Filter Topology

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 条件 (ii)：3 辺の長さがそれぞれ x，y，z である三角形が存在する：平面上の 3 点 A，B，C で，
一直線上になく，BC = x，CA = y，AB = z となるものがある。 -/
def ExistsTriangle (x y z : ℝ) : Prop :=
  ∃ A B C : Plane, AffineIndependent ℝ ![A, B, C] ∧ dist B C = x ∧ dist C A = y ∧ dist A B = z

/-- (i) をみたす正の整数の組 (x, y, z) 全体：x，y，z は正の整数で x + y + z = n。 -/
def triples (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n}

/-- (i) かつ (ii) をみたす正の整数の組 (x, y, z) 全体。 -/
def triangleTriples (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ ExistsTriangle x y z}

/-- a_n：(i) をみたす組 (x, y, z) の個数。 -/
noncomputable def a (n : ℕ) : ℕ := (triples n).ncard

/-- b_n：(i) かつ (ii) をみたす組 (x, y, z) の個数。 -/
noncomputable def b (n : ℕ) : ℕ := (triangleTriples n).ncard

/-- (2) の対象：(i) かつ (ii) をみたす組 (x, y, z) について，x がとりうる値全体。 -/
def xValues (n : ℕ) : Set ℚ := (fun p : ℤ × ℤ × ℤ ↦ (p.1 : ℚ)) '' triangleTriples n

/-! ### 条件の言い換え -/

/-- 三角形の成立条件：3 辺の長さが x，y，z の三角形が存在するのは，x < y + z，y < z + x，
z < x + y のとき。 -/
theorem existsTriangle_iff (x y z : ℝ) :
    ExistsTriangle x y z ↔ x < y + z ∧ y < z + x ∧ z < x + y :=
  NyushiMath.exists_triangle_iff_fin_two

/-- x + y + z = n のもとで，(ii) は 2x < n，2y < n，2z < n（各辺が他の 2 辺の和より小さい）と
同値。 -/
theorem mem_triangleTriples_iff {n : ℕ} {x y z : ℤ} :
    (x, y, z) ∈ triangleTriples n ↔
      (x, y, z) ∈ triples n ∧ 2 * x < n ∧ 2 * y < n ∧ 2 * z < n := by
  simp only [triangleTriples, triples, Set.mem_ofPred_eq, existsTriangle_iff]
  constructor
  · rintro ⟨hx, hy, hz, hs, h₁, h₂, h₃⟩
    have h₁' : x < y + z := by exact_mod_cast h₁
    have h₂' : y < z + x := by exact_mod_cast h₂
    have h₃' : z < x + y := by exact_mod_cast h₃
    exact ⟨⟨hx, hy, hz, hs⟩, by omega, by omega, by omega⟩
  · rintro ⟨⟨hx, hy, hz, hs⟩, h₁, h₂, h₃⟩
    refine ⟨hx, hy, hz, hs, ?_, ?_, ?_⟩ <;> norm_cast <;> omega

/-! ### a_n の計算 -/

/-- x + y + z = m をみたす正の整数の組は，m 個の ○ の間の m - 1 か所から仕切りを入れる 2 か所を
選ぶ方法と対応し，その個数は ₘ₋₁C₂。 -/
theorem ncard_triples {m : ℕ} (hm : 1 ≤ m) : (triples m).ncard = (m - 1).choose 2 :=
  NyushiMath.ncard_pos_triple_sum_eq hm

/-- a_n = ₙ₋₁C₂。 -/
theorem a_eq {n : ℕ} (hn : 1 ≤ n) : a n = (n - 1).choose 2 := ncard_triples hn

/-! ### b_n の計算 -/

/-- (i) をみたす組は有限個。 -/
theorem finite_triples (n : ℕ) : (triples n).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) n).prod ((Set.finite_Icc (0 : ℤ) n).prod
    (Set.finite_Icc (0 : ℤ) n))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hs⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- x が n/2 以上となる組（三角形を作れない）は，w = x - (n - [n/2] - 1) とおくと，
y + z + w = [n/2] + 1 をみたす正の整数の組と 1 対 1 に対応し，その個数は [n/2]C₂。 -/
theorem ncard_bad_fst (n : ℕ) :
    {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1}.ncard = (n / 2).choose 2 := by
  have h : {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1} =
      (fun p : ℤ × ℤ × ℤ ↦ (p.1 + ((n : ℤ) - (n / 2 : ℕ) - 1), p.2)) '' triples (n / 2 + 1) := by
    ext ⟨x, y, z⟩
    simp only [triples, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨hx, hy, hz, hs⟩, h⟩
      exact ⟨x - ((n : ℤ) - (n / 2 : ℕ) - 1), y, z, ⟨by omega, hy, hz, by push_cast; omega⟩,
        by ring, rfl, rfl⟩
    · rintro ⟨w, y, z, ⟨hw, hy, hz, hs⟩, rfl, rfl, rfl⟩
      push_cast at hs
      omega
  rw [h, Set.ncard_image_of_injective _ (fun p q hpq ↦ by
    simp only [Prod.mk.injEq, add_left_inj] at hpq; exact Prod.ext hpq.1 hpq.2),
    ncard_triples (by omega)]
  rfl

/-- y が n/2 以上となる組の個数も [n/2]C₂（x と y を入れかえる）。 -/
theorem ncard_bad_snd (n : ℕ) :
    {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.1}.ncard = (n / 2).choose 2 := by
  have h : {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.1} =
      (fun p : ℤ × ℤ × ℤ ↦ (p.2.1, p.1, p.2.2)) ''
        {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1} := by
    ext ⟨x, y, z⟩
    simp only [triples, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨hx, hy, hz, hs⟩, h⟩
      exact ⟨y, x, z, ⟨⟨hy, hx, hz, by omega⟩, h⟩, rfl, rfl, rfl⟩
    · rintro ⟨y, x, z, ⟨⟨hy, hx, hz, hs⟩, h⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hx, hy, hz, by omega⟩, h⟩
  rw [h, Set.ncard_image_of_injective _ (fun p q hpq ↦ by
    simp only [Prod.mk.injEq] at hpq; ext <;> simp [hpq]), ncard_bad_fst]

/-- z が n/2 以上となる組の個数も [n/2]C₂（x と z を入れかえる）。 -/
theorem ncard_bad_thd (n : ℕ) :
    {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.2}.ncard = (n / 2).choose 2 := by
  have h : {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.2} =
      (fun p : ℤ × ℤ × ℤ ↦ (p.2.2, p.2.1, p.1)) ''
        {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1} := by
    ext ⟨x, y, z⟩
    simp only [triples, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨hx, hy, hz, hs⟩, h⟩
      exact ⟨z, y, x, ⟨⟨hz, hy, hx, by omega⟩, h⟩, rfl, rfl, rfl⟩
    · rintro ⟨z, y, x, ⟨⟨hz, hy, hx, hs⟩, h⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hx, hy, hz, by omega⟩, h⟩
  rw [h, Set.ncard_image_of_injective _ (fun p q hpq ↦ by
    simp only [Prod.mk.injEq] at hpq; ext <;> simp [hpq]), ncard_bad_fst]

/-- (i) をみたす組は，三角形を作れるもの，x が n/2 以上のもの，y が n/2 以上のもの，
z が n/2 以上のものに重複なく分かれるので，a_n = b_n + 3 · [n/2]C₂。 -/
theorem a_eq_b_add (n : ℕ) : a n = b n + 3 * (n / 2).choose 2 := by
  have hdecomp : triples n = triangleTriples n ∪
      {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1} ∪
      {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.1} ∪
      {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.2} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_union, mem_triangleTriples_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hc
      simp only [not_or, not_and, not_le] at hc
      exact hc.1.1.1 h (hc.1.1.2 h) (hc.1.2 h) (hc.2 h)
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hfin := finite_triples n
  have hTf : (triangleTriples n).Finite := hfin.subset fun p hp ↦ by
    obtain ⟨x, y, z⟩ := p
    exact (mem_triangleTriples_iff.1 hp).1
  have hXf : {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1}.Finite :=
    hfin.subset fun _ hp ↦ hp.1
  have hYf : {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.1}.Finite :=
    hfin.subset fun _ hp ↦ hp.1
  have hZf : {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.2}.Finite :=
    hfin.subset fun _ hp ↦ hp.1
  -- 2 つ以上の辺が n/2 以上になることはなく，三角形を作れる組はどれにも入らない。
  have hd : ∀ {s t : Set (ℤ × ℤ × ℤ)}, (∀ x y z : ℤ, (x, y, z) ∈ s → (x, y, z) ∈ t → False) →
      Disjoint s t := fun h ↦ Set.disjoint_left.2 fun p hs ht ↦ by
    obtain ⟨x, y, z⟩ := p
    exact h x y z hs ht
  have hd1 : Disjoint (triangleTriples n)
      {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1} := hd fun x y z hs ht ↦ by
    simp only [mem_triangleTriples_iff, Set.mem_ofPred_eq] at hs ht
    omega
  have hd2 : Disjoint (triangleTriples n ∪ {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1})
      {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.1} := hd fun x y z hs ht ↦ by
    simp only [Set.mem_union, mem_triangleTriples_iff, triples, Set.mem_ofPred_eq] at hs ht
    omega
  have hd3 : Disjoint (triangleTriples n ∪ {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.1} ∪
      {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.1})
      {p : ℤ × ℤ × ℤ | p ∈ triples n ∧ (n : ℤ) ≤ 2 * p.2.2} := hd fun x y z hs ht ↦ by
    simp only [Set.mem_union, mem_triangleTriples_iff, triples, Set.mem_ofPred_eq] at hs ht
    omega
  rw [a, hdecomp, Set.ncard_union_eq hd3 ((hTf.union hXf).union hYf) hZf,
    Set.ncard_union_eq hd2 (hTf.union hXf) hYf, Set.ncard_union_eq hd1 hTf hXf,
    ncard_bad_fst, ncard_bad_snd, ncard_bad_thd, b]
  ring

/-- n = 7 のとき，(i)，(ii) をみたす組は，2x < 7，2y < 7，2z < 7 をみたすもので，
(1, 3, 3)，(3, 1, 3)，(3, 3, 1)，(2, 2, 3)，(2, 3, 2)，(3, 2, 2) の 6 個。 -/
theorem triangleTriples_seven :
    triangleTriples 7 = ↑({(1, 3, 3), (3, 1, 3), (3, 3, 1), (2, 2, 3), (2, 3, 2), (3, 2, 2)} :
      Finset (ℤ × ℤ × ℤ)) := by
  ext ⟨x, y, z⟩
  rw [mem_triangleTriples_iff]
  simp only [triples, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy, hz, hs⟩, h₁, h₂, h₃⟩
    have hx' : x ≤ 3 := by omega
    have hy' : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> omega
  · intro h
    omega

/-- (1) a₇ = 15，b₇ = 6。 -/
theorem part1 : a 7 = 15 ∧ b 7 = 6 := by
  refine ⟨by rw [a_eq (by norm_num)]; rfl, ?_⟩
  rw [b, triangleTriples_seven, Set.ncard_coe_finset]
  rfl

/-- (2) x の最大値は，n が奇数のとき (n - 1)/2，n が 6 以上の偶数のとき n/2 - 1 で，n = 4 のときは
(i) かつ (ii) をみたす組が存在しない。 -/
theorem part2 (n : ℕ) (hn : 3 ≤ n) :
    (Odd n → IsGreatest (xValues n) (((n : ℚ) - 1) / 2)) ∧
      (Even n → 6 ≤ n → IsGreatest (xValues n) ((n : ℚ) / 2 - 1)) ∧
      (n = 4 → triangleTriples n = ∅) := by
  refine ⟨fun hodd ↦ ?_, fun heven h6 ↦ ?_, fun h4 ↦ ?_⟩
  · -- n = 2k + 1 のとき，x < n/2 より x ≤ k で，(k, 1, k) で x = k となる。
    obtain ⟨k, rfl⟩ := hodd
    have hk : (((2 * k + 1 : ℕ) : ℚ) - 1) / 2 = ((k : ℤ) : ℚ) := by push_cast; ring
    rw [hk]
    constructor
    · refine ⟨(k, 1, k), ?_, rfl⟩
      rw [mem_triangleTriples_iff]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> push_cast <;> omega
    · rintro q ⟨⟨x, y, z⟩, hp, rfl⟩
      have h := (mem_triangleTriples_iff.1 hp).2.1
      have : x ≤ k := by push_cast at h; omega
      dsimp only
      exact_mod_cast this
  · -- n = 2k (k ≥ 3) のとき，x < n/2 より x ≤ k - 1 で，(k - 1, 2, k - 1) で x = k - 1 となる。
    obtain ⟨k, rfl⟩ := heven
    have hk : ((k + k : ℕ) : ℚ) / 2 - 1 = (k : ℚ) - 1 := by push_cast; ring
    rw [hk]
    constructor
    · refine ⟨((k : ℤ) - 1, 2, (k : ℤ) - 1), ?_, by simp⟩
      rw [mem_triangleTriples_iff]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> push_cast <;> omega
    · rintro q ⟨⟨x, y, z⟩, hp, rfl⟩
      have h := (mem_triangleTriples_iff.1 hp).2.1
      have : x + 1 ≤ k := by push_cast at h; omega
      have : (x : ℚ) + 1 ≤ k := by exact_mod_cast this
      dsimp only
      linarith
  · -- n = 4 のとき，x，y，z ≤ 1 となり x + y + z = 4 とならない。
    subst h4
    ext ⟨x, y, z⟩
    simp only [mem_triangleTriples_iff, triples, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    omega

/-- (3) a_n = (n - 1)(n - 2)/2 で，b_n は，n が奇数のとき (n + 1)(n - 1)/8，n が偶数のとき
(n - 2)(n - 4)/8。 -/
theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 ∧
      (Odd n → (b n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) - 1) / 8) ∧
      (Even n → (b n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 4) / 8) := by
  have ha : (a n : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by
    rw [a_eq (by omega), Nat.cast_choose_two, Nat.cast_sub (by omega)]
    push_cast
    ring
  -- b_n = a_n - 3 · [n/2]C₂
  have hb : (b n : ℚ) = (a n : ℚ) - 3 * ((n / 2 : ℕ) : ℚ) * (((n / 2 : ℕ) : ℚ) - 1) / 2 := by
    rw [a_eq_b_add]
    push_cast
    rw [Nat.cast_choose_two]
    ring
  refine ⟨ha, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := hodd
    rw [hb, ha, show (2 * k + 1) / 2 = k by omega]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := heven
    rw [hb, ha, show (k + k) / 2 = k by omega]
    push_cast
    ring

/-- n ≥ 3 が奇数のとき，b_n/a_n = (n + 1)/(4(n - 2))。 -/
theorem b_div_a_of_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    (b n : ℝ) / a n = ((n : ℝ) + 1) / (4 * ((n : ℝ) - 2)) := by
  obtain ⟨ha, hodd, -⟩ := part3 n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha' : (a n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by exact_mod_cast ha
  have hb : (b n : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) - 1) / 8 := by exact_mod_cast hodd ho
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [hb, ha']
  field_simp
  ring

/-- n ≥ 3 が偶数のとき，b_n/a_n = (n - 4)/(4(n - 1))。 -/
theorem b_div_a_of_even {n : ℕ} (hn : 3 ≤ n) (he : Even n) :
    (b n : ℝ) / a n = ((n : ℝ) - 4) / (4 * ((n : ℝ) - 1)) := by
  obtain ⟨ha, -, heven⟩ := part3 n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha' : (a n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by exact_mod_cast ha
  have hb : (b n : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 4) / 8 := by exact_mod_cast heven he
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [hb, ha']
  field_simp
  ring

/-- (n + 1)/(4(n - 2)) = (1 + 1/n)/(4(1 - 2/n)) → 1/4（n → ∞）。 -/
theorem tendsto_odd :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (4 * ((n : ℝ) - 2))) atTop (𝓝 (1 / 4)) := by
  convert tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) (-8) 1 (d := 4) (by norm_num) using 2
  ring

/-- (n - 4)/(4(n - 1)) = (1 - 4/n)/(4(1 - 1/n)) → 1/4（n → ∞）。 -/
theorem tendsto_even :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) - 4) / (4 * ((n : ℝ) - 1))) atTop (𝓝 (1 / 4)) := by
  convert tendsto_add_mul_div_add_mul_atTop_nhds (-4 : ℝ) (-4) 1 (d := 4) (by norm_num) using 2
  ring

/-- (4) b_n/a_n → 1/4（n → ∞）。 -/
theorem part4 : Tendsto (fun n ↦ (b n : ℝ) / a n) atTop (𝓝 (1 / 4)) := by
  -- 偶数のときの式 ≤ 1/4 ≤ 奇数のときの式 で，b_n/a_n はその間にある。
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_even tendsto_odd ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hle : ((n : ℝ) - 4) / (4 * ((n : ℝ) - 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hge : 1 / 4 ≤ ((n : ℝ) + 1) / (4 * ((n : ℝ) - 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    rcases Nat.even_or_odd n with he | ho
    · linarith [b_div_a_of_even hn he]
    · linarith [b_div_a_of_odd hn ho]

namespace Alt.DirectCount

open Finset

/-- n = 2m + 1 のとき，2x < n より 1 ≤ x ≤ m で，x を固定すると，2y < n，2z < n，y + z = n - x を
みたす (y, z) は m - x < y ≤ m，z = n - x - y で与えられる。 -/
theorem triangleTriples_odd (m : ℕ) :
    triangleTriples (2 * m + 1) = ↑((Icc 1 m).biUnion fun x : ℕ ↦
      (Ioc ((m : ℤ) - x) m).image fun y : ℤ ↦ ((x : ℤ), y, 2 * (m : ℤ) + 1 - x - y)) := by
  ext ⟨x, y, z⟩
  rw [mem_triangleTriples_iff]
  simp only [triples, Set.mem_ofPred_eq, coe_biUnion, coe_Icc, Set.mem_Icc, coe_image, coe_Ioc,
    Set.mem_iUnion, Set.mem_image, Set.mem_Ioc, Prod.mk.injEq, exists_prop]
  push_cast
  constructor
  · rintro ⟨⟨hx, hy, hz, hs⟩, h₁, h₂, h₃⟩
    lift x to ℕ using hx.le
    exact ⟨x, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl, rfl, by omega⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl, -, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- n = 2m + 1 のとき，x = 1, 2, …, m のそれぞれについて (y, z) は x 個あるので，
b_n = 1 + 2 + ⋯ + m。 -/
theorem b_odd (m : ℕ) : (b (2 * m + 1) : ℚ) = ∑ x ∈ Icc 1 m, (x : ℚ) := by
  rw [b, triangleTriples_odd, Set.ncard_coe_finset, card_biUnion, Nat.cast_sum]
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [mem_Icc] at hx
    rw [card_image_of_injective _ fun y y' h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1]
    have h := Int.card_Ioc_of_le (a := (m : ℤ) - x) (b := m) (by omega)
    have h' : (#(Ioc ((m : ℤ) - x) m) : ℤ) = x := by rw [h]; ring
    exact_mod_cast h'
  · intro x _ x' _ hne
    rw [Function.onFun, disjoint_left]
    rintro p hp hp'
    simp only [mem_image] at hp hp'
    obtain ⟨y, -, rfl⟩ := hp
    obtain ⟨y', -, h⟩ := hp'
    exact hne (by exact_mod_cast (Prod.mk.inj h).1.symm)

/-- n = 2k のとき，2x < n より 1 ≤ x < k で，x を固定すると，2y < n，2z < n，y + z = n - x を
みたす (y, z) は k - x < y < k，z = n - x - y で与えられる。 -/
theorem triangleTriples_even (k : ℕ) :
    triangleTriples (k + k) = ↑((Ico 1 k).biUnion fun x : ℕ ↦
      (Ioo ((k : ℤ) - x) k).image fun y : ℤ ↦ ((x : ℤ), y, 2 * (k : ℤ) - x - y)) := by
  ext ⟨x, y, z⟩
  rw [mem_triangleTriples_iff]
  simp only [triples, Set.mem_ofPred_eq, coe_biUnion, coe_Ico, Set.mem_Ico, coe_image, coe_Ioo,
    Set.mem_iUnion, Set.mem_image, Set.mem_Ioo, Prod.mk.injEq, exists_prop]
  push_cast
  constructor
  · rintro ⟨⟨hx, hy, hz, hs⟩, h₁, h₂, h₃⟩
    lift x to ℕ using hx.le
    exact ⟨x, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl, rfl, by omega⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl, -, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- n = 2k のとき，x = 1, 2, …, k - 1 のそれぞれについて (y, z) は x - 1 個あるので，
b_n = 0 + 1 + ⋯ + (k - 2)。 -/
theorem b_even (k : ℕ) : (b (k + k) : ℚ) = ∑ x ∈ Ico 1 k, ((x : ℚ) - 1) := by
  rw [b, triangleTriples_even, Set.ncard_coe_finset, card_biUnion, Nat.cast_sum]
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [mem_Ico] at hx
    rw [card_image_of_injective _ fun y y' h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1]
    have h := Int.card_Ioo_of_lt (a := (k : ℤ) - x) (b := k) (by omega)
    have h' : (#(Ioo ((k : ℤ) - x) k) : ℤ) = x - 1 := by rw [h]; ring
    exact_mod_cast h'
  · intro x _ x' _ hne
    rw [Function.onFun, disjoint_left]
    rintro p hp hp'
    simp only [mem_image] at hp hp'
    obtain ⟨y, -, rfl⟩ := hp
    obtain ⟨y', -, h⟩ := hp'
    exact hne (by exact_mod_cast (Prod.mk.inj h).1.symm)

/-- (3) 別解（直接数える）：a_n = (n - 1)(n - 2)/2 で，b_n は，n が奇数のとき (n + 1)(n - 1)/8，
n が偶数のとき (n - 2)(n - 4)/8。 -/
theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 ∧
      (Odd n → (b n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) - 1) / 8) ∧
      (Even n → (b n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 4) / 8) := by
  refine ⟨?_, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rw [a_eq (by omega), Nat.cast_choose_two, Nat.cast_sub (by omega)]
    push_cast
    ring
  · -- n = 2m + 1 のとき，b_n = 1 + 2 + ⋯ + m = m(m + 1)/2。
    obtain ⟨m, rfl⟩ := hodd
    rw [b_odd, NyushiMath.sum_Icc_id]
    push_cast
    ring
  · -- n = 2(j + 1) のとき，b_n = 0 + 1 + ⋯ + (j - 1) = (1 + 2 + ⋯ + j) - j。
    obtain ⟨k, rfl⟩ := heven
    obtain _ | j := k
    · omega
    rw [b_even, Ico_add_one_right_eq_Icc, sum_sub_distrib, NyushiMath.sum_Icc_id, sum_const,
      Nat.card_Icc, Nat.add_sub_cancel]
    push_cast
    ring

end Alt.DirectCount

namespace Alt.Substitution

/-- n = 2m + 1 のとき，n - 2x，n - 2y，n - 2z は和が n の正の奇数なので，n - 2x = 2p - 1，
n - 2y = 2q - 1，n - 2z = 2r - 1 とおくと，三角形を作れる組 (x, y, z) は，p + q + r = m + 2 を
みたす正の整数の組 (p, q, r) から (q + r - 1, r + p - 1, p + q - 1) として得られる。 -/
theorem triangleTriples_odd (m : ℕ) :
    triangleTriples (2 * m + 1) =
      (fun p : ℤ × ℤ × ℤ ↦ (p.2.1 + p.2.2 - 1, p.2.2 + p.1 - 1, p.1 + p.2.1 - 1)) ''
        triples (m + 2) := by
  ext ⟨x, y, z⟩
  simp only [mem_triangleTriples_iff, triples, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq,
    Prod.exists]
  push_cast
  constructor
  · rintro ⟨⟨hx, hy, hz, hs⟩, h₁, h₂, h₃⟩
    exact ⟨m + 1 - x, m + 1 - y, m + 1 - z, ⟨by omega, by omega, by omega, by omega⟩,
      by omega, by omega, by omega⟩
  · rintro ⟨p, q, r, ⟨hp, hq, hr, hs⟩, rfl, rfl, rfl⟩
    omega

/-- n = 2k のとき，n - 2x，n - 2y，n - 2z は和が n の正の偶数なので，n - 2x = 2p，n - 2y = 2q，
n - 2z = 2r とおくと，三角形を作れる組 (x, y, z) は，p + q + r = k をみたす正の整数の組
(p, q, r) から (q + r, r + p, p + q) として得られる。 -/
theorem triangleTriples_even (k : ℕ) :
    triangleTriples (k + k) =
      (fun p : ℤ × ℤ × ℤ ↦ (p.2.1 + p.2.2, p.2.2 + p.1, p.1 + p.2.1)) '' triples k := by
  ext ⟨x, y, z⟩
  simp only [mem_triangleTriples_iff, triples, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq,
    Prod.exists]
  push_cast
  constructor
  · rintro ⟨⟨hx, hy, hz, hs⟩, h₁, h₂, h₃⟩
    exact ⟨k - x, k - y, k - z, ⟨by omega, by omega, by omega, by omega⟩,
      by omega, by omega, by omega⟩
  · rintro ⟨p, q, r, ⟨hp, hq, hr, hs⟩, rfl, rfl, rfl⟩
    omega

/-- n = 2m + 1 のとき，(p, q, r) と (x, y, z) は 1 対 1 に対応するので，b_n = ₘ₊₁C₂。 -/
theorem b_odd (m : ℕ) : b (2 * m + 1) = (m + 1).choose 2 := by
  rw [b, triangleTriples_odd, Set.ncard_image_of_injective, ncard_triples (by omega)]
  · rfl
  · rintro ⟨p, q, r⟩ ⟨p', q', r'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

/-- n = 2k（k ≧ 1）のとき，(p, q, r) と (x, y, z) は 1 対 1 に対応するので，b_n = ₖ₋₁C₂。 -/
theorem b_even {k : ℕ} (hk : 1 ≤ k) : b (k + k) = (k - 1).choose 2 := by
  rw [b, triangleTriples_even, Set.ncard_image_of_injective, ncard_triples hk]
  rintro ⟨p, q, r⟩ ⟨p', q', r'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  omega

/-- (3) 別解（p = y + z - x などの置き換え）：a_n = (n - 1)(n - 2)/2 で，b_n は，n が奇数のとき
(n + 1)(n - 1)/8，n が偶数のとき (n - 2)(n - 4)/8。 -/
theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 ∧
      (Odd n → (b n : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) - 1) / 8) ∧
      (Even n → (b n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 4) / 8) := by
  refine ⟨?_, fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rw [a_eq (by omega), Nat.cast_choose_two, Nat.cast_sub (by omega)]
    push_cast
    ring
  · obtain ⟨m, rfl⟩ := hodd
    rw [b_odd, Nat.cast_choose_two]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := heven
    rw [b_even (by omega), Nat.cast_choose_two, Nat.cast_sub (by omega)]
    push_cast
    ring

end Alt.Substitution

end NyushiMath.YNU.Y2026.LateScience.Problem02
