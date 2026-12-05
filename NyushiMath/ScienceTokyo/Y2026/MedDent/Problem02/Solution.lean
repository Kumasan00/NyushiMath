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

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem02
