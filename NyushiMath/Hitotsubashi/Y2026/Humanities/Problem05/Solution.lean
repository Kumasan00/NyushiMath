module

public import Mathlib

/-!
# 一橋大学 2026年度入試 文系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem05/README.md)

4 本のひもを `Fin 4` で，ひも i の 2 つの端を `(i, 0)`，`(i, 1)` で表す。8 つの端を 2 つずつ
4 つの組に分ける分け方は，端全体の分割で各組が 2 元のもので表し，どの分け方も
同様に確からしいとする。輪は，同じ組の端どうしを結んだときにひとつながりになるひものまとまり
（ひもを頂点とするグラフの連結成分）として数える。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem05

/-- 8 つの端：`(i, j)` はひも i の j 番目の端。 -/
abbrev StringEnd := Fin 4 × Fin 2

/-- 8 つの端を 2 つずつ 4 つの組に分ける分け方：端全体の分割で，どの組も 2 つの端からなるもの
（どれも同様に確からしい）。 -/
def Grouping := {P : Finpartition (Finset.univ : Finset StringEnd) // ∀ p ∈ P.parts, p.card = 2}

instance : Fintype Grouping := by unfold Grouping; infer_instance

/-- ひも i とひも j が結ばれている：i の端と j の端で同じ組に属するものがある。
ひもを頂点とし，結ばれているひもを辺で結んだグラフ（自分自身と結ばれる場合は辺にしない）。 -/
def tied (P : Grouping) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ ∃ a b, ∃ p ∈ P.1.parts, (i, a) ∈ p ∧ (j, b) ∈ p

/-- 輪の数 N：結ばれてひとつながりになったひものまとまり（グラフ `tied P` の連結成分）の数。 -/
noncomputable def N (P : Grouping) : ℕ := Nat.card (tied P).ConnectedComponent

/-- 分け方が事象 E に入る確率：同様に確からしい分け方のうち E を満たすものの割合。 -/
noncomputable def prob (E : Grouping → Prop) : ℚ :=
  Nat.card {P : Grouping // E P} / Nat.card Grouping

/-- N の期待値：同様に確からしい分け方すべてにわたる N の平均。 -/
noncomputable def expectation : ℚ := (∑ P : Grouping, (N P : ℚ)) / Nat.card Grouping

open Finset

/-- どの端についても，その端が属する組は 2 つの端からなる。 -/
theorem card_part (P : Grouping) (x : StringEnd) : (P.1.part x).card = 2 :=
  P.2 _ (P.1.part_mem.2 (mem_univ x))

/-- 端 x が属する組から x を除くと，ちょうど 1 つの端が残る。 -/
theorem exists_partner (P : Grouping) (x : StringEnd) : ∃ y, (P.1.part x).erase x = {y} :=
  card_eq_one.1 (by rw [card_erase_of_mem (P.1.mem_part (mem_univ x)), card_part])

/-- 証明用：分け方 P で端 x と同じ組に属するもう一方の端（x の相手）。 -/
noncomputable def partner (P : Grouping) (x : StringEnd) : StringEnd :=
  (exists_partner P x).choose

/-- 端 x が属する組は {x, x の相手}。 -/
theorem part_eq (P : Grouping) (x : StringEnd) : P.1.part x = {x, partner P x} := by
  conv_lhs => rw [← insert_erase (P.1.mem_part (mem_univ x)), (exists_partner P x).choose_spec]
  rfl

/-- 端 x の相手は x 自身ではない。 -/
theorem partner_ne (P : Grouping) (x : StringEnd) : partner P x ≠ x := by
  have h : partner P x ∈ (P.1.part x).erase x := by
    rw [(exists_partner P x).choose_spec]
    exact mem_singleton_self _
  exact (mem_erase.1 h).1

/-- 端 y が端 x と同じ組に属するのは，y が x 自身か x の相手のとき。 -/
theorem mem_part_iff (P : Grouping) (x y : StringEnd) :
    y ∈ P.1.part x ↔ y = x ∨ y = partner P x := by
  rw [part_eq]
  simp

/-- 相手の相手はもとの端。 -/
theorem partner_partner (P : Grouping) (x : StringEnd) : partner P (partner P x) = x := by
  have h₁ : partner P x ∈ P.1.part x := (mem_part_iff P _ _).2 (Or.inr rfl)
  have h₂ : P.1.part (partner P x) = P.1.part x :=
    P.1.part_eq_of_mem (P.1.part_mem.2 (mem_univ x)) h₁
  have h₃ : x ∈ P.1.part (partner P x) := by
    rw [h₂]
    exact P.1.mem_part (mem_univ x)
  exact (((mem_part_iff P _ _).1 h₃).resolve_left fun h ↦ partner_ne P x h.symm).symm

/-- 異なる 2 つの端 x，y が同じ組に属するのは，y が x の相手のとき。 -/
theorem same_part_iff (P : Grouping) {x y : StringEnd} (hxy : x ≠ y) :
    (∃ p ∈ P.1.parts, x ∈ p ∧ y ∈ p) ↔ partner P x = y := by
  constructor
  · rintro ⟨p, hp, hx, hy⟩
    rw [← P.1.part_eq_of_mem hp hx, mem_part_iff] at hy
    exact (hy.resolve_left hxy.symm).symm
  · rintro rfl
    exact ⟨P.1.part x, P.1.part_mem.2 (mem_univ x), P.1.mem_part (mem_univ x),
      (mem_part_iff P _ _).2 (Or.inr rfl)⟩

/-- 証明用：各端の相手を m で与えたときの，ひもを頂点とするグラフ（ひも i の端の相手が
ひも j の端であるとき i，j を辺で結ぶ）。 -/
def tiedOf (m : StringEnd → StringEnd) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ ∃ a b, m (i, a) = (j, b)

/-- グラフ `tiedOf m` で 2 本のひもが結ばれているかは計算で判定できる。 -/
instance (m : StringEnd → StringEnd) : DecidableRel (tiedOf m).Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ ((∃ a b, m (i, a) = (j, b)) ∨ ∃ a b, m (j, a) = (i, b)))
    (by rw [tiedOf, SimpleGraph.fromRel_adj])

/-- ひもが結ばれているのは，一方のひもの端の相手が他方のひもの端であるとき。 -/
theorem tied_eq (P : Grouping) : tied P = tiedOf (partner P) := by
  ext i j
  simp only [tied, tiedOf, SimpleGraph.fromRel_adj]
  refine and_congr_right fun hij ↦ ?_
  have h : ∀ i j : Fin 4, i ≠ j → ∀ a b,
      (∃ p ∈ P.1.parts, (i, a) ∈ p ∧ (j, b) ∈ p) ↔ partner P (i, a) = (j, b) :=
    fun i j hij a b ↦ same_part_iff P (by simp [hij])
  simp only [h i j hij, h j i (Ne.symm hij)]

/-- 証明用：各端の相手を m で与えたときの輪の数。 -/
def ringCount (m : StringEnd → StringEnd) : ℕ := Fintype.card (tiedOf m).ConnectedComponent

/-- 輪の数 N は，各端の相手で決まる。 -/
theorem N_eq (P : Grouping) : N P = ringCount (partner P) := by
  rw [N, tied_eq, Nat.card_eq_fintype_card, ringCount]

/-- 相手の相手が自分自身で，相手が自分自身でない対応 m は，ある分け方の相手の対応になる。 -/
theorem exists_partner_eq {m : StringEnd → StringEnd} (hm : ∀ x, m (m x) = x)
    (hm' : ∀ x, m x ≠ x) : ∃ P : Grouping, partner P = m := by
  classical
  let s : Setoid StringEnd :=
    { r := fun x y ↦ y = x ∨ y = m x
      iseqv := ⟨fun _ ↦ Or.inl rfl,
        fun {x y} h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (h ▸ (hm x).symm)),
        fun {x y z} h₁ h₂ ↦ by
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [hm]⟩ }
  have hmem : ∀ x y, y ∈ (Finpartition.ofSetoid s).part x ↔ y = x ∨ y = m x :=
    fun _ _ ↦ Finpartition.mem_part_ofSetoid_iff_rel
  have hpart : ∀ x, (Finpartition.ofSetoid s).part x = {x, m x} := by
    intro x
    ext y
    rw [hmem]
    simp
  let P : Grouping := ⟨Finpartition.ofSetoid s, fun p hp ↦ by
    obtain ⟨x, -, rfl⟩ := (Finpartition.ofSetoid s).part_surjOn hp
    rw [hpart, card_pair (hm' x).symm]⟩
  refine ⟨P, funext fun x ↦ ?_⟩
  have h := (mem_part_iff P x (partner P x)).2 (Or.inr rfl)
  exact ((hmem x _).1 h).resolve_left (partner_ne P x)

/-- 分け方は各端の相手で決まる。 -/
theorem partner_injective : Function.Injective partner := by
  intro P Q h
  apply Subtype.ext
  apply Finpartition.ext
  ext p
  have key : ∀ R : Grouping, p ∈ R.1.parts ↔ ∃ x, {x, partner R x} = p := by
    intro R
    constructor
    · intro hp
      obtain ⟨x, -, hx⟩ := R.1.part_surjOn hp
      exact ⟨x, by rw [← part_eq, hx]⟩
    · rintro ⟨x, rfl⟩
      rw [← part_eq]
      exact R.1.part_mem.2 (mem_univ x)
  rw [key, key, h]

/-- 証明用：端の列 l の先頭の端を，残りの端のうち k 番目のものと組にすることを，
ks の各 k について繰り返してできる対応（各端をその相手に移す写像）。 -/
def pairing : List StringEnd → List ℕ → StringEnd → StringEnd
  | x :: rest, k :: ks, z =>
    if z = x then rest.getD k x
    else if z = rest.getD k x then x
    else pairing (rest.erase (rest.getD k x)) ks z
  | _, _, z => z

/-- 証明用：8 つの端を並べた列。 -/
def ends : List StringEnd := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]

/-- 証明用：分け方の番号 [i, j, k, 0]（0 ≤ i < 7，0 ≤ j < 5，0 ≤ k < 3）の一覧。 -/
def codes : List (List ℕ) :=
  (List.range 7).flatMap fun i ↦ (List.range 5).flatMap fun j ↦
    (List.range 3).map fun k ↦ [i, j, k, 0]

/-- 証明用：分け方の一覧。端 (0, 0) の相手が 7 通り，残りの先頭の端の相手が 5 通り，
その残りの先頭の端の相手が 3 通りの 7・5・3・1 通りについて，端 (0, 0), (0, 1), …, (3, 1) の
相手を並べた列。 -/
def pairingSet : Finset (List StringEnd) :=
  (codes.map fun c ↦ ends.map (pairing ends c)).toFinset

/-- 証明用：端 (0, 0), (0, 1), …, (3, 1) の相手を並べた列 l から，各端をその相手に移す写像。 -/
def ofList (l : List StringEnd) (x : StringEnd) : StringEnd := l.getD (x.1.val * 2 + x.2.val) x

/-- 各端の相手を並べた列から，もとの対応が戻る。 -/
theorem ofList_map (m : StringEnd → StringEnd) : ofList (ends.map m) = m := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- 相手の相手が自分自身で，相手が自分自身でない対応は，一覧 `pairingSet` のどれかである。 -/
theorem map_mem_pairingSet {m : StringEnd → StringEnd} (hm : ∀ x, m (m x) = x)
    (hm' : ∀ x, m x ≠ x) : ends.map m ∈ pairingSet := by
  -- 端 (0, 0), (0, 1), …, (3, 1) の相手 a0, a1, …, a7 を順に決め，矛盾しないものを全通り調べる
  have key :
      ∀ a0 : StringEnd, a0 ≠ (0, 0) →
      ∀ a1 : StringEnd, a1 ≠ (0, 1) → (a0 = (0, 1) ↔ a1 = (0, 0)) →
      ∀ a2 : StringEnd, a2 ≠ (1, 0) → (a0 = (1, 0) ↔ a2 = (0, 0)) → (a1 = (1, 0) ↔ a2 = (0, 1)) →
      ∀ a3 : StringEnd, a3 ≠ (1, 1) → (a0 = (1, 1) ↔ a3 = (0, 0)) → (a1 = (1, 1) ↔ a3 = (0, 1)) →
        (a2 = (1, 1) ↔ a3 = (1, 0)) →
      ∀ a4 : StringEnd, a4 ≠ (2, 0) → (a0 = (2, 0) ↔ a4 = (0, 0)) → (a1 = (2, 0) ↔ a4 = (0, 1)) →
        (a2 = (2, 0) ↔ a4 = (1, 0)) → (a3 = (2, 0) ↔ a4 = (1, 1)) →
      ∀ a5 : StringEnd, a5 ≠ (2, 1) → (a0 = (2, 1) ↔ a5 = (0, 0)) → (a1 = (2, 1) ↔ a5 = (0, 1)) →
        (a2 = (2, 1) ↔ a5 = (1, 0)) → (a3 = (2, 1) ↔ a5 = (1, 1)) → (a4 = (2, 1) ↔ a5 = (2, 0)) →
      ∀ a6 : StringEnd, a6 ≠ (3, 0) → (a0 = (3, 0) ↔ a6 = (0, 0)) → (a1 = (3, 0) ↔ a6 = (0, 1)) →
        (a2 = (3, 0) ↔ a6 = (1, 0)) → (a3 = (3, 0) ↔ a6 = (1, 1)) → (a4 = (3, 0) ↔ a6 = (2, 0)) →
        (a5 = (3, 0) ↔ a6 = (2, 1)) →
      ∀ a7 : StringEnd, a7 ≠ (3, 1) → (a0 = (3, 1) ↔ a7 = (0, 0)) → (a1 = (3, 1) ↔ a7 = (0, 1)) →
        (a2 = (3, 1) ↔ a7 = (1, 0)) → (a3 = (3, 1) ↔ a7 = (1, 1)) → (a4 = (3, 1) ↔ a7 = (2, 0)) →
        (a5 = (3, 1) ↔ a7 = (2, 1)) → (a6 = (3, 1) ↔ a7 = (3, 0)) →
        [a0, a1, a2, a3, a4, a5, a6, a7] ∈ pairingSet := by
    set_option synthInstance.maxSize 20000 in decide +kernel
  have hiff : ∀ x y, m x = y ↔ m y = x :=
    fun x y ↦ ⟨by rintro rfl; exact hm x, by rintro rfl; exact hm y⟩
  change [m (0, 0), m (0, 1), m (1, 0), m (1, 1), m (2, 0), m (2, 1), m (3, 0), m (3, 1)] ∈ _
  apply key <;> first | exact hm' _ | exact hiff _ _

/-- 一覧 `pairingSet` の列 l は，どれも相手の相手が自分自身で相手が自分自身でない対応を表し，
その対応の相手を並べ直すと l に戻る。 -/
theorem pairingSet_spec : ∀ l ∈ pairingSet,
    (∀ x, ofList l (ofList l x) = x ∧ ofList l x ≠ x) ∧ ends.map (ofList l) = l := by
  decide +kernel

/-- 証明用：分け方と一覧 `pairingSet` の列との 1 対 1 の対応（各端の相手を並べる）。 -/
noncomputable def equivPairingSet : Grouping ≃ {l // l ∈ pairingSet} :=
  Equiv.ofBijective
    (fun P ↦ ⟨ends.map (partner P), map_mem_pairingSet (partner_partner P) (partner_ne P)⟩)
    ⟨fun P Q h ↦ partner_injective (by
        rw [← ofList_map (partner P), ← ofList_map (partner Q)]
        exact congrArg (ofList ∘ Subtype.val) h),
      fun ⟨l, hl⟩ ↦
        let ⟨P, hP⟩ := exists_partner_eq (fun x ↦ ((pairingSet_spec l hl).1 x).1)
          (fun x ↦ ((pairingSet_spec l hl).1 x).2)
        ⟨P, Subtype.ext (by simp only [hP]; exact (pairingSet_spec l hl).2)⟩⟩

/-- 分け方全体にわたる和は，一覧 `pairingSet` の列にわたる和に等しい。 -/
theorem sum_grouping {α : Type*} [AddCommMonoid α] (f : List StringEnd → α) :
    ∑ P : Grouping, f (ends.map (partner P)) = ∑ l ∈ pairingSet, f l := by
  rw [← Finset.sum_coe_sort pairingSet f]
  exact Fintype.sum_equiv equivPairingSet _ _ fun _ ↦ rfl

/-- 輪の数が条件 q を満たす分け方の数は，一覧 `pairingSet` のうち条件を満たすものの数。 -/
theorem card_N (q : ℕ → Prop) [DecidablePred q] :
    Nat.card {P : Grouping // q (N P)} =
      ∑ l ∈ pairingSet, if q (ringCount (ofList l)) then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
    ← sum_grouping fun l ↦ if q (ringCount (ofList l)) then 1 else 0]
  simp only [N_eq, ofList_map]

/-- 分け方の総数は 7・5・3・1 = 105。 -/
theorem card_grouping : Nat.card Grouping = 105 := by
  rw [Nat.card_congr equivPairingSet, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

/-- N = 4 となる分け方は 1 通り（どのひもも自分自身の両端が組になる）。 -/
theorem card_N_eq_four : Nat.card {P : Grouping // N P = 4} = 1 := by
  rw [card_N (· = 4)]
  decide +kernel

/-- N = 3 となる分け方は 12 通り（2 本で輪を作るひもの選び方 6 通り，その輪の作り方 2 通り）。 -/
theorem card_N_eq_three : Nat.card {P : Grouping // N P = 3} = 12 := by
  rw [card_N (· = 3)]
  decide +kernel

/-- N = 2 となる分け方は 44 通り（3 本 + 1 本の輪が 4・8 = 32 通り，2 本 + 2 本の輪が
3・2・2 = 12 通り）。 -/
theorem card_N_eq_two : Nat.card {P : Grouping // N P = 2} = 44 := by
  rw [card_N (· = 2)]
  decide +kernel

/-- N = 1 となる分け方は 48 通り（4 本すべてで輪を作る方法 2³・3! = 48 通り）。 -/
theorem card_N_eq_one : Nat.card {P : Grouping // N P = 1} = 48 := by
  rw [card_N (· = 1)]
  decide +kernel

/-- N は 1 以上 4 以下。 -/
theorem N_mem (P : Grouping) : N P ∈ ({1, 2, 3, 4} : Finset ℕ) := by
  have h : ∀ l ∈ pairingSet, ringCount (ofList l) ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    decide +kernel
  rw [N_eq, ← ofList_map (partner P)]
  exact h _ (map_mem_pairingSet (partner_partner P) (partner_ne P))

/-- N の総和は 4・1 + 3・12 + 2・44 + 1・48 = 176。 -/
theorem sum_N : ∑ P : Grouping, N P = 176 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := N) (t := {1, 2, 3, 4}) fun P _ ↦ N_mem P]
  have h : ∀ k, ∑ P ∈ univ.filter (N · = k), N P = k * Nat.card {P : Grouping // N P = k} := by
    intro k
    rw [Finset.sum_congr rfl fun P hP ↦ (mem_filter.1 hP).2, sum_const, smul_eq_mul, mul_comm,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [h]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    card_N_eq_one, card_N_eq_two, card_N_eq_three, card_N_eq_four]
  norm_num

/-- (1) N = 4 となる確率は 1/105。 -/
theorem part1 : prob (N · = 4) = 1 / 105 := by
  rw [prob, card_N_eq_four, card_grouping]
  norm_num

/-- (2) N = 1 となる確率は 16/35。 -/
theorem part2 : prob (N · = 1) = 16 / 35 := by
  rw [prob, card_N_eq_one, card_grouping]
  norm_num

/-- (3) N の期待値は 176/105。 -/
theorem part3 : expectation = 176 / 105 := by
  rw [expectation, ← Nat.cast_sum, sum_N, card_grouping]
  norm_num

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem05
