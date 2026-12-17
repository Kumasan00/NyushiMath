module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence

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

/-- 和が 7 になる 2 数の組は {1, 6}, {2, 5}, {3, 4} の 3 組で，1 以上 6 以下の x が属する組は
小さいほうの数 min(x, 7 - x) で表せる。1 以上 6 以下の 2 数 x, y が同じ組に属するのは，
x = y か x + y = 7 のときに限る。 -/
theorem min_eq_min_iff {x y : ℕ} (hx : x ∈ Finset.Icc 1 6) (hy : y ∈ Finset.Icc 1 6) :
    min x (7 - x) = min y (7 - y) ↔ x = y ∨ x + y = 7 := by
  rw [Finset.mem_Icc] at hx hy
  omega

/-- 1 以上 6 以下の数の集合 T について，どの 2 数の和も 7 にならないことは，T の異なる数が
すべて異なる組に属すること（組への対応 x ↦ min(x, 7 - x) が単射であること）と同値。 -/
theorem mem_admissible_iff (T : Finset ℕ) :
    T ∈ (Finset.Icc 1 6).powerset.filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7) ↔
      T ⊆ Finset.Icc 1 6 ∧ Set.InjOn (fun x ↦ min x (7 - x)) T := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_right fun hT ↦ ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
  · rcases (min_eq_min_iff (hT hx) (hT hy)).mp hxy with hxy | hxy
    · exact hxy
    · exact absurd hxy (h x hx y hy)
  · have hxy' : x = y := h hx hy ((min_eq_min_iff (hT hx) (hT hy)).mpr (Or.inr hxy))
    omega

/-- 1 以上 6 以下の x の属する組 min(x, 7 - x) は 1, 2, 3 のいずれか。 -/
theorem min_mem_Icc {x : ℕ} (hx : x ∈ Finset.Icc 1 6) : min x (7 - x) ∈ Finset.Icc 1 3 := by
  rw [Finset.mem_Icc] at hx ⊢
  omega

/-- 1 以上 6 以下の数の集合 T の要素の属する組の全体：組 u（u = 1, 2, 3）が使われるのは，
u か 7 - u が T に属するとき。 -/
theorem mem_image_min_iff {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 6) (u : ℕ) :
    u ∈ T.image (fun x ↦ min x (7 - x)) ↔ u ≤ 3 ∧ (u ∈ T ∨ 7 - u ∈ T) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := Finset.mem_Icc.mp (hT hy)
    refine ⟨by omega, ?_⟩
    by_cases h : y ≤ 3
    · left
      rwa [min_eq_left (by omega)]
    · right
      rwa [min_eq_right (by omega), Nat.sub_sub_self (by omega)]
  · rintro ⟨hu, h | h⟩
    · exact ⟨u, h, by omega⟩
    · have := Finset.mem_Icc.mp (hT h)
      exact ⟨7 - u, h, by omega⟩

/-- 1 以上 6 以下の数の集合 T のうち 4 以上の要素（組の大きいほうの数）の属する組の全体：
組 u（u = 1, 2, 3）が大きいほうの数で使われるのは，7 - u が T に属するとき。 -/
theorem mem_image_min_filter_iff {T : Finset ℕ} (hT : T ⊆ Finset.Icc 1 6) (u : ℕ) :
    u ∈ (T.filter (4 ≤ ·)).image (fun x ↦ min x (7 - x)) ↔ u ≤ 3 ∧ 7 - u ∈ T := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hy
    have := Finset.mem_Icc.mp (hT hy.1)
    rw [min_eq_right (by omega), Nat.sub_sub_self (by omega)]
    exact ⟨by omega, hy.1⟩
  · rintro ⟨hu, h⟩
    have := Finset.mem_Icc.mp (hT h)
    exact ⟨7 - u, Finset.mem_filter.mpr ⟨h, by omega⟩, by omega⟩

/-- 使う組の集合 U と，そのうち大きいほうの数を選ぶ組の集合 V（V ⊆ U ⊆ {1, 2, 3}）から作る集合
(U \ V) ∪ {7 - v | v ∈ V} の要素：U \ V の組の小さいほうの数と，V の組の大きいほうの数。 -/
theorem mem_choice_iff {V : Finset ℕ} (U : Finset ℕ) (hV : V ⊆ Finset.Icc 1 3) (x : ℕ) :
    x ∈ (U \ V) ∪ V.image (7 - ·) ↔ (x ∈ U ∧ x ∉ V) ∨ (4 ≤ x ∧ x ≤ 6 ∧ 7 - x ∈ V) := by
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    have := Finset.mem_Icc.mp (hV hv)
    rw [Nat.sub_sub_self (by omega)]
    exact ⟨by omega, by omega, hv⟩
  · rintro ⟨h4, h6, h⟩
    exact ⟨7 - x, h, by omega⟩

/-- 使う組の集合 U と，そのうち大きいほうの数を選ぶ組の集合 V（V ⊆ U ⊆ {1, 2, 3}）から作る集合
(U \ V) ∪ {7 - v | v ∈ V} は，1 以上 6 以下でどの 2 数の和も 7 にならない（各組から高々 1 つずつ
選んでいる）。 -/
theorem choice_mem_admissible {U V : Finset ℕ} (hU : U ⊆ Finset.Icc 1 3) (hVU : V ⊆ U) :
    (U \ V) ∪ V.image (7 - ·) ∈
      (Finset.Icc 1 6).powerset.filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7) := by
  have hV := hVU.trans hU
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [Finset.mem_Icc]
    rcases (mem_choice_iff U hV x).mp hx with h | h
    · have := Finset.mem_Icc.mp (hU h.1)
      omega
    · omega
  · rcases (mem_choice_iff U hV x).mp hx with hx | hx <;>
      rcases (mem_choice_iff U hV y).mp hy with hy | hy
    · have := Finset.mem_Icc.mp (hU hx.1)
      have := Finset.mem_Icc.mp (hU hy.1)
      omega
    · exact hx.2 (by rw [show x = 7 - y by omega]; exact hy.2.2)
    · exact hy.2 (by rw [show y = 7 - x by omega]; exact hx.2.2)
    · omega

/-- 使う組の集合 U と，そのうち大きいほうの数を選ぶ組の集合 V（V ⊆ U ⊆ {1, 2, 3}）から作った集合
T = (U \ V) ∪ {7 - v | v ∈ V} から，U は T の要素の属する組の全体として，V は T の 4 以上の要素の
属する組の全体として読み取れる。 -/
theorem image_min_choice {U V : Finset ℕ} (hU : U ⊆ Finset.Icc 1 3) (hVU : V ⊆ U) :
    ((U \ V) ∪ V.image (7 - ·)).image (fun x ↦ min x (7 - x)) = U ∧
      (((U \ V) ∪ V.image (7 - ·)).filter (4 ≤ ·)).image (fun x ↦ min x (7 - x)) = V := by
  have hV := hVU.trans hU
  have hT := Finset.mem_powerset.mp (Finset.mem_filter.mp (choice_mem_admissible hU hVU)).1
  constructor
  · ext u
    rw [mem_image_min_iff hT, mem_choice_iff U hV, mem_choice_iff U hV]
    by_cases hu : u ≤ 3
    · have h7 : 7 - (7 - u) = u := by omega
      rw [h7]
      have : ¬ 4 ≤ u := by omega
      have h0 : u ∈ U → 1 ≤ u := fun h ↦ (Finset.mem_Icc.mp (hU h)).1
      have h0' : u ∈ V → 1 ≤ u := fun h ↦ (Finset.mem_Icc.mp (hV h)).1
      have h7U : 7 - u ∉ U := fun h ↦ by have := Finset.mem_Icc.mp (hU h); omega
      by_cases h1 : 1 ≤ u
      · simp only [hu, this, h7U, show 4 ≤ 7 - u by omega, show 7 - u ≤ 6 by omega, true_and,
          false_and, or_false, false_or]
        have := @hVU u
        tauto
      · simp only [hu, this, h7U, true_and, false_and, or_false, false_or]
        constructor
        · rintro (h | h)
          · exact absurd (h0 h.1) h1
          · exact absurd (h0' h.2.2) h1
        · intro h
          exact absurd (h0 h) h1
    · simp only [hu, false_and, false_iff]
      intro h
      have := Finset.mem_Icc.mp (hU h)
      omega
  · ext u
    rw [mem_image_min_filter_iff hT, mem_choice_iff U hV]
    constructor
    · rintro ⟨hu, h | h⟩
      · have := Finset.mem_Icc.mp (hU h.1)
        omega
      · rw [Nat.sub_sub_self (by omega)] at h
        exact h.2.2
    · intro h
      have := Finset.mem_Icc.mp (hV h)
      refine ⟨by omega, Or.inr ⟨by omega, by omega, ?_⟩⟩
      rwa [Nat.sub_sub_self (by omega)]

/-- 1 以上 6 以下でどの 2 数の和も 7 にならない集合 T は，T の要素の属する組の全体 U と，
T の 4 以上の要素の属する組の全体 V から T = (U \ V) ∪ {7 - v | v ∈ V} と復元できる。 -/
theorem choice_image_min {T : Finset ℕ}
    (hT : T ∈ (Finset.Icc 1 6).powerset.filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7)) :
    (T.image (fun x ↦ min x (7 - x)) \ (T.filter (4 ≤ ·)).image (fun x ↦ min x (7 - x))) ∪
      ((T.filter (4 ≤ ·)).image (fun x ↦ min x (7 - x))).image (7 - ·) = T := by
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hT₁, hT₂⟩ := hT
  have hV : (T.filter (4 ≤ ·)).image (fun x ↦ min x (7 - x)) ⊆ Finset.Icc 1 3 :=
    Finset.image_subset_iff.mpr fun x hx ↦ min_mem_Icc (hT₁ (Finset.mem_filter.mp hx).1)
  ext x
  rw [mem_choice_iff _ hV, mem_image_min_iff hT₁, mem_image_min_filter_iff hT₁,
    mem_image_min_filter_iff hT₁]
  rcases (by omega : x ≤ 3 ∨ (4 ≤ x ∧ x ≤ 6) ∨ 7 ≤ x) with h | h | h
  · have h7 : ¬ (x ∈ T ∧ 7 - x ∈ T) := fun h' ↦ hT₂ x h'.1 (7 - x) h'.2 (by omega)
    simp only [h, true_and, show ¬ 4 ≤ x by omega, false_and, or_false]
    tauto
  · rw [Nat.sub_sub_self (by omega)]
    simp only [show ¬ x ≤ 3 by omega, false_and, false_or, h.1, h.2, true_and,
      show 7 - x ≤ 3 by omega]
  · have : x ∉ T := fun hx ↦ by have := Finset.mem_Icc.mp (hT₁ hx); omega
    simp only [this, show ¬ x ≤ 3 by omega, show ¬ x ≤ 6 by omega, false_and, and_false,
      or_false, not_false_eq_true]

/-- 1 以上 6 以下でどの 2 数の和も 7 にならない k 個の数の選び方は ₃C_k・2^k 通り：
和が 7 になる 3 組 {1, 6}, {2, 5}, {3, 4} のうち使う k 組 U の選び方 ₃C_k 通りと，
各組で大きいほうの数を選ぶか（大きいほうを選ぶ組の集合 V ⊆ U）の 2^k 通りの積。 -/
theorem card_admissible (k : ℕ) :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = k).card = Nat.choose 3 k * 2 ^ k := by
  have h : (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = k).card =
        ((Finset.powersetCard k (Finset.Icc 1 3)).sigma fun U ↦ U.powerset).card := by
    apply Finset.card_nbij'
      (fun T ↦ ⟨T.image (fun x ↦ min x (7 - x)),
        (T.filter (4 ≤ ·)).image (fun x ↦ min x (7 - x))⟩)
      (fun p ↦ (p.1 \ p.2) ∪ p.2.image (7 - ·))
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter] at hT
      obtain ⟨hT, hk⟩ := hT
      have hT₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
      refine ⟨⟨Finset.image_subset_iff.mpr fun x hx ↦ min_mem_Icc (hT₁ hx), ?_⟩,
        Finset.image_subset_image (Finset.filter_subset _ _)⟩
      rw [Finset.card_image_of_injOn ((mem_admissible_iff T).mp hT).2, hk]
    · rintro ⟨U, V⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hp
      obtain ⟨⟨hU, hk⟩, hVU⟩ := hp
      have hT := choice_mem_admissible hU hVU
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hT, ?_⟩
      rw [← Finset.card_image_of_injOn ((mem_admissible_iff _).mp hT).2,
        (image_min_choice hU hVU).1, hk]
    · intro T hT
      exact choice_image_min (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).1
    · rintro ⟨U, V⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hp
      obtain ⟨⟨hU, -⟩, hVU⟩ := hp
      obtain ⟨h₁, h₂⟩ := image_min_choice hU hVU
      exact Sigma.ext h₁ (heq_of_eq h₂)
  rw [h, Finset.card_sigma, Finset.sum_congr rfl (g := fun _ ↦ 2 ^ k), Finset.sum_const,
    Finset.card_powersetCard, Nat.card_Icc, smul_eq_mul]
  intro U hU
  rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hU).2]

/-- 1 以上 6 以下で和が 7 にならない値 1 つの選び方は ₃C₁・2 = 6 通り（`card_admissible` で k = 1 の場合）。 -/
theorem card_admissible_one :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = 1).card = 6 := by
  rw [card_admissible]
  rfl

/-- 1 以上 6 以下で和が 7 にならない異なる 2 数の選び方は ₃C₂・2² = 12 通り
（`card_admissible` で k = 2 の場合）。 -/
theorem card_admissible_two :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = 2).card = 12 := by
  rw [card_admissible]
  rfl

/-- 1 以上 6 以下でどの 2 数の和も 7 にならない異なる 3 数の選び方は ₃C₃・2³ = 8 通り
（`card_admissible` で k = 3 の場合）。 -/
theorem card_admissible_three :
    (((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      fun T ↦ T.card = 3).card = 8 := by
  rw [card_admissible]
  rfl

/-- 1 以上 6 以下で，どの 2 数の和も 7 にならない数の集合は 3 個以下の数からなる
（4 個以上の数を選ぶと，鳩の巣原理により 3 組 {1, 6}, {2, 5}, {3, 4} のいずれかから 2 数を
選ぶことになり，その和が 7 になる）。 -/
theorem card_lt_four_of_admissible :
    ∀ T ∈ (Finset.Icc 1 6).powerset.filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7),
      T.card ∈ Finset.range 4 := by
  intro T hT
  obtain ⟨hT₁, hT₂⟩ := (mem_admissible_iff T).mp hT
  have h := Finset.card_le_card_of_injOn _ (fun x hx ↦ min_mem_Icc (hT₁ hx)) hT₂
  rw [Nat.card_Icc] at h
  rw [Finset.mem_range]
  omega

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

namespace Alt

/-- 項数 n の数列のうち (C1)，(C2) を満たし，各項の値のうち異なるものがちょうど k 種類であるものの
総数。k = 2 のときが q_n。 -/
noncomputable def count (n k : ℕ) : ℕ :=
  {a : Fin n → ℕ | C1 a ∧ C2 a ∧ (Set.range a).ncard = k}.ncard

/-- 値の集合で分類すると，ちょうど k 種類の値が現れる数列の総数は，(C1)，(C2) を満たす k 元の
値の集合 T についての「値の集合が T である数列の総数」の和。 -/
theorem count_eq_sum (n k : ℕ) :
    count n k = ∑ T ∈ ((Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7).filter
      (fun T ↦ T.card = k), {a : Fin n → ℕ | Set.range a = ↑T}.ncard := by
  rw [count, ← ncard_exists_range_eq]
  refine congrArg Set.ncard (Set.ext fun a ↦ ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← and_assoc, C1_and_C2_iff]
  constructor
  · rintro ⟨⟨T, hT, h⟩, hk⟩
    rw [h, Set.ncard_coe_finset] at hk
    exact ⟨T, Finset.mem_filter.mpr ⟨hT, hk⟩, h⟩
  · rintro ⟨T, hT, h⟩
    rw [Finset.mem_filter] at hT
    exact ⟨⟨T, hT.1, h⟩, by rw [h, Set.ncard_coe_finset, hT.2]⟩

/-- n ≥ 1 のとき，(C1)，(C2) を満たし，すべての項が等しい数列は 6 通り。 -/
theorem count_one {n : ℕ} (hn : 0 < n) : count n 1 = 6 := by
  rw [count_eq_sum, ← card_admissible_one, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hT).2
  exact ncard_range_eq_singleton hn x

/-- 現れる値は 1 種類，2 種類，3 種類のいずれかなので，3 種類のものを r_n 個とすると
p_n = 6 + q_n + r_n。 -/
theorem p_eq_add {n : ℕ} (hn : 0 < n) : p n = 6 + q n + count n 3 := by
  have h0 : count n 0 = 0 := by
    rw [count_eq_sum]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hT).2, ncard_range_eq_empty hn]
  have h2 : count n 2 = q n := rfl
  rw [p_eq_sum, ← Finset.sum_fiberwise_of_maps_to card_lt_four_of_admissible]
  simp only [← count_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, h0, count_one hn, h2,
    zero_add]

end Alt

namespace Alt.Recurrence

/-- (C1)，(C2) を満たす k 種類の値 S に，S にない値 x を新しく加えてよいのは，1 以上 6 以下の数から
S の数 k 個と，それらとの和が 7 になる数 k 個を除いた 6 - 2k 通り。 -/
theorem card_new_value {S : Finset ℕ}
    (hS : S ∈ (Finset.Icc 1 6).powerset.filter fun T ↦ ∀ x ∈ T, ∀ y ∈ T, x + y ≠ 7) :
    ((Finset.Icc 1 6).filter fun x ↦ x ∉ S ∧ ∀ y ∈ S, y + x ≠ 7).card + 2 * S.card = 6 := by
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hS, h7⟩ := hS
  have hb : ∀ y ∈ S, 1 ≤ y ∧ y ≤ 6 := fun y hy ↦ Finset.mem_Icc.mp (hS hy)
  have hc : (S.image (7 - ·)).card = S.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    have := hb x hx
    have := hb y hy
    omega
  have hd : Disjoint S (S.image (7 - ·)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := hb y hy
    exact h7 y hy _ hx (by omega)
  have hsub : S ∪ S.image (7 - ·) ⊆ Finset.Icc 1 6 := by
    refine Finset.union_subset hS (Finset.image_subset_iff.mpr fun y hy ↦ ?_)
    have := hb y hy
    exact Finset.mem_Icc.mpr (by omega)
  have he : (Finset.Icc 1 6).filter (fun x ↦ x ∉ S ∧ ∀ y ∈ S, y + x ≠ 7) =
      Finset.Icc 1 6 \ (S ∪ S.image (7 - ·)) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or]
    refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
    rw [Finset.mem_Icc] at hx
    constructor
    · rintro h ⟨y, hy, rfl⟩
      exact h y hy (by have := hb y hy; omega)
    · exact fun h y hy hxy ↦ h ⟨y, hy, by omega⟩
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint hd, hc, Nat.card_Icc] at h
  rw [he]
  omega

/-- 数列 b の末尾に x を足した数列が (C1)，(C2) を満たすのは，b が (C1)，(C2) を満たし，x が
1 以上 6 以下で b のどの項との和も 7 にならないとき。 -/
theorem C1_and_C2_snoc_iff {n : ℕ} (b : Fin n → ℕ) (x : ℕ) :
    C1 (Fin.snoc b x : Fin (n + 1) → ℕ) ∧ C2 (Fin.snoc b x : Fin (n + 1) → ℕ) ↔
      (C1 b ∧ C2 b) ∧ x ∈ Finset.Icc 1 6 ∧ ∀ i, b i + x ≠ 7 := by
  simp only [C1, C2, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Finset.mem_Icc,
    ne_eq, Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm,
    not_true_eq_false, not_false_eq_true, true_implies, false_implies, and_true, add_comm x]
  constructor
  · rintro ⟨⟨h1, hx⟩, h2, -⟩
    exact ⟨⟨h1, fun i ↦ (h2 i).1⟩, hx, fun i ↦ (h2 i).2⟩
  · rintro ⟨⟨h1, h2⟩, hx, h⟩
    exact ⟨⟨h1, hx⟩, fun i ↦ ⟨h2 i, h i⟩, h⟩

/-- 末尾に 1 項足す遷移：(C1)，(C2) を満たす数列 b に 1 項足して，ちょうど k + 1 種類の値が現れる
数列にする仕方は，b に k + 1 種類の値が現れているなら，そのいずれかを足す k + 1 通り，k 種類の値が
現れているなら，新しい値を足す m = 6 - 2k 通りで，それ以外のときはない。 -/
theorem card_next {n k m : ℕ} (hm : m + 2 * k = 6) {b : Fin n → ℕ} (hb : C1 b ∧ C2 b) :
    ((Finset.Icc 1 6).filter fun x ↦
      (∀ i, b i + x ≠ 7) ∧ (insert x (Finset.univ.image b)).card = k + 1).card =
      (if (Finset.univ.image b).card = k + 1 then k + 1 else 0) +
        if (Finset.univ.image b).card = k then m else 0 := by
  obtain ⟨S, hS, hr⟩ := (C1_and_C2_iff b).mp hb
  obtain rfl : Finset.univ.image b = S := by
    rw [← Finset.coe_inj, ← hr]
    simp
  have hnew := card_new_value hS
  have hS' := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hS'.1
  -- 足す値 x が，すでに現れている値か，新しい値かで分ける。
  rw [← Finset.card_filter_add_card_filter_not (fun x ↦ x ∈ Finset.univ.image b),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · split_ifs with h
    · rw [← h]
      congr 1
      ext x
      rw [Finset.mem_filter]
      refine ⟨fun hx ↦ hx.2.2, fun hx ↦ ⟨hsub hx, ⟨fun i ↦ ?_, ?_⟩, hx⟩⟩
      · exact hS'.2 _ (Finset.mem_image_of_mem b (Finset.mem_univ i)) x hx
      · rw [Finset.insert_eq_of_mem hx, h]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x - ⟨⟨-, hx⟩, hx'⟩
      exact h (by rwa [Finset.insert_eq_of_mem hx'] at hx)
  · split_ifs with h
    · rw [h] at hnew
      refine (congrArg Finset.card ?_).trans (Nat.add_right_cancel (hnew.trans hm.symm))
      refine Finset.filter_congr fun x _ ↦ ⟨fun hx ↦ ⟨hx.2, ?_⟩, fun hx ↦ ⟨⟨fun i ↦ ?_, ?_⟩, hx.1⟩⟩
      · intro y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        exact hx.1.1 i
      · exact hx.2 _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
      · rw [Finset.card_insert_of_notMem hx.1, h]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x - ⟨⟨-, hx⟩, hx'⟩
      rw [Finset.card_insert_of_notMem hx'] at hx
      exact h (Nat.succ_injective hx)

open Classical in
/-- ちょうど k 種類の値が現れる数列の総数を，1 以上 6 以下の数の列の有限集合の要素数で表す。 -/
theorem count_eq_card (n k : ℕ) :
    count n k = (((Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 6).filter
      fun a ↦ C1 a ∧ C2 a).filter fun a ↦ (Finset.univ.image a).card = k).card := by
  rw [count, ← Set.ncard_coe_finset]
  congr 1
  ext a
  have hr : Set.range a = ↑(Finset.univ.image a) := by simp
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_filter, Fintype.mem_piFinset, hr,
    Set.ncard_coe_finset, Finset.mem_Icc]
  exact ⟨fun h ↦ ⟨⟨h.1, h.1, h.2.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.2.1, h.1.2.2, h.2⟩⟩

/-- 値の種類数の漸化式：項数 n + 1 でちょうど k + 1 種類の値が現れる数列は，始めの n 項に k + 1 種類の
値が現れるものが 1 つにつき k + 1 通り，k 種類の値が現れるものが 1 つにつき m = 6 - 2k 通りある。 -/
theorem count_succ {k m : ℕ} (hm : m + 2 * k = 6) (n : ℕ) :
    count (n + 1) (k + 1) = (k + 1) * count n (k + 1) + m * count n k := by
  classical
  have h : count (n + 1) (k + 1) = (((Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 6).filter
      fun b ↦ C1 b ∧ C2 b).sigma fun b ↦ (Finset.Icc 1 6).filter fun x ↦
        (∀ i, b i + x ≠ 7) ∧ (insert x (Finset.univ.image b)).card = k + 1).card := by
    have hi : ∀ (b : Fin n → ℕ) (x : ℕ), Finset.univ.image (Fin.snoc b x : Fin (n + 1) → ℕ) =
        insert x (Finset.univ.image b) := fun b x ↦ by
      rw [← Finset.coe_inj]
      simp [Fin.range_snoc]
    rw [count_eq_card]
    apply Finset.card_nbij' (fun a ↦ ⟨Fin.init a, a (Fin.last n)⟩)
      (fun p ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℕ))
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ha
      obtain ⟨⟨-, h12⟩, hk⟩ := ha
      rw [← Fin.snoc_init_self a] at h12 hk
      rw [C1_and_C2_snoc_iff] at h12
      rw [hi] at hk
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter,
        Fintype.mem_piFinset]
      exact ⟨⟨fun i ↦ Finset.mem_Icc.mpr (h12.1.1 i), h12.1⟩, h12.2.1, h12.2.2, hk⟩
    · rintro ⟨b, x⟩ hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨-, hb⟩, hx, h7, hk⟩ := hp
      have h12 := (C1_and_C2_snoc_iff b x).mpr ⟨hb, hx, h7⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset, hi]
      exact ⟨⟨fun i ↦ Finset.mem_Icc.mpr (h12.1 i), h12⟩, hk⟩
    · intro a _
      exact Fin.snoc_init_self a
    · rintro ⟨b, x⟩ _
      simp
  rw [h, Finset.card_sigma,
    Finset.sum_congr rfl fun b hb ↦ card_next hm (Finset.mem_filter.mp hb).2,
    Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, ← count_eq_card, ← count_eq_card, smul_eq_mul, smul_eq_mul,
    mul_comm (count n (k + 1)), mul_comm (count n k)]

/-- 1 項だけの数列には 1 種類の値しか現れない。 -/
theorem count_one_left {k : ℕ} (hk : k ≠ 1) : count 1 k = 0 := by
  have h : {a : Fin 1 → ℕ | C1 a ∧ C2 a ∧ (Set.range a).ncard = k} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.range_unique,
      Set.ncard_singleton]
    exact fun h ↦ hk h.2.2.symm
  rw [count, h, Set.ncard_empty]

/-- q_n の漸化式 q_{n+1} = 2q_n + 24（n ≥ 1）：1 種類の値だけが現れる 6 個の数列から 4 通りずつ，
2 種類の値が現れる数列から 2 通りずつできる。 -/
theorem q_succ {n : ℕ} (hn : 0 < n) : q (n + 1) = 2 * q n + 24 := by
  have h : q (n + 1) = 2 * q n + 4 * count n 1 := count_succ (k := 1) (m := 4) rfl n
  rw [h, count_one hn]

/-- r_n（ちょうど 3 種類の値が現れる数列の総数）の漸化式 r_{n+1} = 3r_n + 2q_n：2 種類の値が現れる
数列から 2 通りずつ，3 種類の値が現れる数列から 3 通りずつできる。 -/
theorem count_three_succ (n : ℕ) : count (n + 1) 3 = 3 * count n 3 + 2 * q n :=
  count_succ (k := 2) (m := 2) rfl n

/-- (2) 別解（漸化式）：q_n = 12(2^n - 2)。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (q n : ℤ) = 12 * (2 ^ n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- q_1 = 0，q_{n+1} = 2q_n + 24 を解く。
  have h := NyushiMath.eq_of_succ_eq_mul_add (a := fun m ↦ (q (m + 1) : ℚ)) (p := 2) (q := 24)
    (by norm_num) (fun m ↦ by exact_mod_cast q_succ m.succ_pos) m
  have h1 : q 1 = 0 := count_one_left (k := 2) (by norm_num)
  simp only [zero_add, h1] at h
  have h' : (q (m + 1) : ℚ) = 12 * (2 ^ (m + 1) - 2) := by
    rw [h]
    ring
  exact_mod_cast h'

/-- n ≥ 2 のとき r_n = 8・3^n - 24・2^n + 24。漸化式 r_{n+1} = 3r_n + 2q_n と q_{n+1} = 2q_n + 24 から
s_n = r_n + 2q_n は s_{n+1} = 3s_n + 48 を満たす。 -/
theorem count_three_eq (n : ℕ) (hn : 2 ≤ n) :
    (count n 3 : ℤ) = 8 * 3 ^ n - 24 * 2 ^ n + 24 := by
  have hq := part2 n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := NyushiMath.eq_of_succ_eq_mul_add
    (a := fun m ↦ (count (m + 1) 3 + 2 * q (m + 1) : ℚ)) (p := 3) (q := 48) (by norm_num)
    (fun m ↦ by
      have h₁ : (q (m + 1 + 1) : ℚ) = 2 * q (m + 1) + 24 := by exact_mod_cast q_succ m.succ_pos
      have h₂ : (count (m + 1 + 1) 3 : ℚ) = 3 * count (m + 1) 3 + 2 * q (m + 1) := by
        exact_mod_cast count_three_succ (m + 1)
      rw [h₁, h₂]
      ring) m
  have h1 : q 1 = 0 := count_one_left (k := 2) (by norm_num)
  have h1' : count 1 3 = 0 := count_one_left (by norm_num)
  simp only [zero_add, h1, h1'] at h
  have h' : (count (m + 1) 3 + 2 * q (m + 1) : ℚ) = 8 * 3 ^ (m + 1) - 24 := by
    rw [h]
    ring
  have h'' : (count (m + 1) 3 + 2 * q (m + 1) : ℤ) = 8 * 3 ^ (m + 1) - 24 := by exact_mod_cast h'
  linear_combination h'' - 2 * hq

/-- (3) 別解（漸化式）：p_n = 8・3^n - 12・2^n + 6。 -/
theorem part3 (n : ℕ) (hn : 2 ≤ n) : (p n : ℤ) = 8 * 3 ^ n - 12 * 2 ^ n + 6 := by
  rw [p_eq_add (by omega)]
  push_cast
  rw [part2 n hn, count_three_eq n hn]
  ring

end Alt.Recurrence

namespace Alt.Binomial

/-- 異なる m 個の数 v 0, …, v (m - 1) のすべてが現れ，それ以外は現れない数列は，各数の番号の列のうち
どの番号も 1 回以上現れるものと 1 対 1 に対応する。 -/
theorem ncard_range_eq_card {m : ℕ} (n : ℕ) {v : Fin m → ℕ} (hv : Function.Injective v) :
    {a : Fin n → ℕ | Set.range a = Set.range v}.ncard =
      (Finset.univ.filter fun s : Fin n → Fin m ↦
        ∀ j, 1 ≤ (Finset.univ.filter fun i ↦ s i = j).card).card := by
  have h : {a : Fin n → ℕ | Set.range a = Set.range v} =
      (v ∘ ·) '' {s : Fin n → Fin m | Function.Surjective s} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro ha
      choose s hs using fun i ↦ (ha ▸ Set.mem_range_self i : a i ∈ Set.range v)
      refine ⟨s, fun j ↦ ?_, funext hs⟩
      obtain ⟨i, hi⟩ := (ha ▸ Set.mem_range_self j : v j ∈ Set.range a)
      exact ⟨i, hv ((hs i).trans hi)⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs.range_comp v
  rw [h, Set.ncard_image_of_injective _ hv.comp_left, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [Function.Surjective, Nat.one_le_iff_ne_zero, Finset.filter_eq_empty_iff]

/-- 項数 n の番号の列で，各番号の現れる回数の和は n。 -/
theorem sum_card_eq {m n : ℕ} (s : Fin n → Fin m) :
    ∑ j, (Finset.univ.filter fun i ↦ s i = j).card = n := by
  rw [← Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _, Finset.card_univ,
    Fintype.card_fin]

/-- 二項定理 Σ_{k=0}^{n} ₙCₖ x^(n-k) = (1 + x)^n から両端の k = 0, n の項を除くと，n ≥ 1 のとき
Σ_{k=1}^{n-1} ₙCₖ x^(n-k) = (1 + x)^n - x^n - 1。 -/
theorem sum_choose_mul_pow {n : ℕ} (hn : 0 < n) (x : ℤ) :
    ∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℤ) * x ^ (n - k) = (1 + x) ^ n - x ^ n - 1 := by
  have h := add_pow 1 x n
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, ← Finset.add_sum_Ioo_eq_sum_Ico hn] at h
  simp only [one_pow, one_mul, Nat.sub_zero, Nat.sub_self, pow_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, mul_one] at h
  rw [h, Finset.sum_congr rfl fun k _ ↦ mul_comm ((n.choose k : ℤ)) (x ^ (n - k))]
  ring

/-- 異なる 2 数 x, y のいずれもが現れ，それ以外は現れない数列の総数：x がちょうど k 回
（1 ≤ k ≤ n - 1），y が残りの n - k 回現れるものが ₙCₖ 通りなので，Σ_{k=1}^{n-1} ₙCₖ 通り。 -/
theorem ncard_range_eq_pair_sum (n : ℕ) {x y : ℕ} (hxy : x ≠ y) :
    {a : Fin n → ℕ | Set.range a = ↑({x, y} : Finset ℕ)}.ncard =
      ∑ k ∈ Finset.Ioo 0 n, n.choose k := by
  have hv : Function.Injective ![x, y] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy, hxy.symm]
  have hr : (↑({x, y} : Finset ℕ) : Set ℕ) = Set.range ![x, y] := by
    ext u
    simp [eq_comm, or_comm]
  have hs : ∀ s : Fin n → Fin 2, (Finset.univ.filter fun i ↦ s i = 0).card +
      (Finset.univ.filter fun i ↦ s i = 1).card = n := fun s ↦ by
    rw [← Fin.sum_univ_two fun j ↦ (Finset.univ.filter fun i ↦ s i = j).card, sum_card_eq]
  rw [hr, ncard_range_eq_card n hv, Finset.card_eq_sum_card_fiberwise
    (f := fun s ↦ (Finset.univ.filter fun i ↦ s i = 0).card) (t := Finset.Ioo 0 n)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    rw [← NyushiMath.card_eq_choose n k (n - k) (by omega), Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun s _ ↦ ?_
    have := hs s
    rw [Fin.forall_fin_two]
    omega
  · intro s h
    have := hs s
    rw [Finset.mem_coe, Finset.mem_filter, Fin.forall_fin_two] at h
    simp only [Finset.mem_coe, Finset.mem_Ioo]
    omega

/-- 異なる 3 数 x, y, z のいずれもが現れ，それ以外は現れない数列の総数：x がちょうど k 回，y が
ちょうど l 回（k, l ≥ 1，k + l ≤ n - 1），z が残りの n - k - l 回現れるものが ₙCₖ・ₙ₋ₖCₗ 通りなので，
Σ_{k=1}^{n-1} ₙCₖ Σ_{l=1}^{n-k-1} ₙ₋ₖCₗ 通り（k = n - 1 のとき内側の和は空）。 -/
theorem ncard_range_eq_triple_sum (n : ℕ) {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    {a : Fin n → ℕ | Set.range a = ↑({x, y, z} : Finset ℕ)}.ncard =
      ∑ k ∈ Finset.Ioo 0 n, n.choose k * ∑ l ∈ Finset.Ioo 0 (n - k), (n - k).choose l := by
  have hv : Function.Injective ![x, y, z] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm]
  have hr : (↑({x, y, z} : Finset ℕ) : Set ℕ) = Set.range ![x, y, z] := by
    ext u
    simp [eq_comm, or_comm, or_left_comm]
  have hs : ∀ s : Fin n → Fin 3, (Finset.univ.filter fun i ↦ s i = 0).card +
      (Finset.univ.filter fun i ↦ s i = 1).card +
      (Finset.univ.filter fun i ↦ s i = 2).card = n := fun s ↦ by
    rw [← Fin.sum_univ_three fun j ↦ (Finset.univ.filter fun i ↦ s i = j).card, sum_card_eq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma', hr, ncard_range_eq_card n hv, Finset.card_eq_sum_card_fiberwise
    (f := fun s ↦ (⟨(Finset.univ.filter fun i ↦ s i = 0).card,
      (Finset.univ.filter fun i ↦ s i = 1).card⟩ : Σ _ : ℕ, ℕ))
    (t := (Finset.Ioo 0 n).sigma fun k ↦ Finset.Ioo 0 (n - k))]
  · refine Finset.sum_congr rfl fun ⟨k, l⟩ hkl ↦ ?_
    simp only [Finset.mem_sigma, Finset.mem_Ioo] at hkl
    have hm : Nat.multinomial Finset.univ ![k, l, n - k - l] =
        n.choose k * (n - k).choose l := by
      rw [show (Finset.univ : Finset (Fin 3)) = insert 0 {1, 2} from rfl,
        Nat.multinomial_insert (by decide), Nat.binomial_eq_choose (by decide),
        Finset.sum_pair (by decide)]
      simp only [Matrix.cons_val]
      rw [show l + (n - k - l) = n - k by omega, show k + (n - k) = n by omega]
    have hc := NyushiMath.card_eq_multinomial n ![k, l, n - k - l] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      omega)
    rw [← hm, ← hc, Finset.filter_filter]
    congr 1
    ext s
    have := hs s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_succ,
      Fin.isValue, Sigma.mk.injEq, heq_eq_eq, Matrix.cons_val, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
    omega
  · intro s h
    have := hs s
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
    have := h 0
    have := h 1
    have := h 2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioo]
    omega

/-- 二項係数の和：n ≥ 1 のとき Σ_{k=1}^{n-1} ₙCₖ = 2^n - 2（`sum_choose_mul_pow` で x = 1 の場合）。 -/
theorem sum_choose {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℤ) = 2 ^ n - 2 := by
  have h := sum_choose_mul_pow hn 1
  simp only [one_pow, mul_one] at h
  rw [h]
  ring

/-- 二項定理で 2 回まとめる：n ≥ 1 のとき
Σ_{k=1}^{n-1} ₙCₖ Σ_{l=1}^{n-k-1} ₙ₋ₖCₗ = Σ_{k=1}^{n-1} ₙCₖ (2^(n-k) - 2) = 3^n - 3・2^n + 3。 -/
theorem sum_choose_mul_sum_choose {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Ioo 0 n, (n.choose k : ℤ) * ∑ l ∈ Finset.Ioo 0 (n - k), ((n - k).choose l : ℤ) =
      3 ^ n - 3 * 2 ^ n + 3 := by
  have h : ∀ k ∈ Finset.Ioo 0 n,
      (n.choose k : ℤ) * ∑ l ∈ Finset.Ioo 0 (n - k), ((n - k).choose l : ℤ) =
        n.choose k * 2 ^ (n - k) - n.choose k * 2 := fun k hk ↦ by
    rw [sum_choose (by have := Finset.mem_Ioo.mp hk; omega), mul_sub]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_choose_mul_pow hn,
    sum_choose hn]
  norm_num
  ring

/-- (2) 別解（二項定理）：q_n = 12(2^n - 2)。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (q n : ℤ) = 12 * (2 ^ n - 2) := by
  rw [q_eq_sum, Finset.sum_congr rfl (g := fun _ ↦ ∑ k ∈ Finset.Ioo 0 n, n.choose k),
    Finset.sum_const, card_admissible_two, smul_eq_mul]
  · push_cast
    rw [sum_choose (by omega)]
  · intro T hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hT).2
    exact ncard_range_eq_pair_sum n hxy

/-- ちょうど 3 種類の値が現れる数列の総数は，n ≥ 1 のとき 8(3^n - 3・2^n + 3)。 -/
theorem count_three_eq {n : ℕ} (hn : 0 < n) :
    (count n 3 : ℤ) = 8 * (3 ^ n - 3 * 2 ^ n + 3) := by
  rw [count_eq_sum, Finset.sum_congr rfl (g := fun _ ↦
    ∑ k ∈ Finset.Ioo 0 n, n.choose k * ∑ l ∈ Finset.Ioo 0 (n - k), (n - k).choose l),
    Finset.sum_const, card_admissible_three, smul_eq_mul]
  · push_cast
    rw [sum_choose_mul_sum_choose hn]
  · intro T hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_filter.mp hT).2
    exact ncard_range_eq_triple_sum n hxy hxz hyz

/-- (3) 別解（二項定理）：p_n = 8・3^n - 12・2^n + 6。 -/
theorem part3 (n : ℕ) (hn : 2 ≤ n) : (p n : ℤ) = 8 * 3 ^ n - 12 * 2 ^ n + 6 := by
  rw [p_eq_add (by omega)]
  push_cast
  rw [part2 n hn, count_three_eq (by omega)]
  ring

end Alt.Binomial

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem02
