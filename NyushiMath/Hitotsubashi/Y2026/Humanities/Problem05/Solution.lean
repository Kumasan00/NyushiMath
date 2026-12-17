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
  SimpleGraph.fromRel fun i j ↦ ∃ a b, ∃ p ∈ P.val.parts, (i, a) ∈ p ∧ (j, b) ∈ p

/-- 輪の数 N：結ばれてひとつながりになったひものまとまり（グラフ `tied P` の連結成分）の数。 -/
noncomputable def N (P : Grouping) : ℕ := Nat.card (tied P).ConnectedComponent

/-- 分け方が事象 E に入る確率：同様に確からしい分け方のうち E を満たすものの割合。 -/
noncomputable def prob (E : Grouping → Prop) : ℚ :=
  Nat.card {P : Grouping // E P} / Nat.card Grouping

/-- N の期待値：同様に確からしい分け方すべてにわたる N の平均。 -/
noncomputable def expectation : ℚ := (∑ P : Grouping, (N P : ℚ)) / Nat.card Grouping

open Finset

/-- どの端についても，その端が属する組は 2 つの端からなる。 -/
theorem card_part (P : Grouping) (x : StringEnd) : (P.val.part x).card = 2 :=
  P.property _ (P.val.part_mem.2 (mem_univ x))

/-- 端 x が属する組から x を除くと，ちょうど 1 つの端が残る。 -/
theorem exists_partner (P : Grouping) (x : StringEnd) : ∃ y, (P.val.part x).erase x = {y} :=
  card_eq_one.1 (by rw [card_erase_of_mem (P.val.mem_part (mem_univ x)), card_part])

/-- 証明用：分け方 P で端 x と同じ組に属するもう一方の端（x の相手）。 -/
noncomputable def partner (P : Grouping) (x : StringEnd) : StringEnd :=
  (exists_partner P x).choose

/-- 端 x が属する組は {x, x の相手}。 -/
theorem part_eq (P : Grouping) (x : StringEnd) : P.val.part x = {x, partner P x} := by
  conv_lhs => rw [← insert_erase (P.val.mem_part (mem_univ x)), (exists_partner P x).choose_spec]
  rfl

/-- 端 x の相手は x 自身ではない。 -/
theorem partner_ne (P : Grouping) (x : StringEnd) : partner P x ≠ x := by
  have h : partner P x ∈ (P.val.part x).erase x := by
    rw [(exists_partner P x).choose_spec]
    exact mem_singleton_self _
  exact (mem_erase.1 h).1

/-- 端 y が端 x と同じ組に属するのは，y が x 自身か x の相手のとき。 -/
theorem mem_part_iff (P : Grouping) (x y : StringEnd) :
    y ∈ P.val.part x ↔ y = x ∨ y = partner P x := by
  rw [part_eq]
  simp

/-- 相手の相手はもとの端。 -/
theorem partner_partner (P : Grouping) (x : StringEnd) : partner P (partner P x) = x := by
  have h₁ : partner P x ∈ P.val.part x := (mem_part_iff P _ _).2 (Or.inr rfl)
  have h₂ : P.val.part (partner P x) = P.val.part x :=
    P.val.part_eq_of_mem (P.val.part_mem.2 (mem_univ x)) h₁
  have h₃ : x ∈ P.val.part (partner P x) := by
    rw [h₂]
    exact P.val.mem_part (mem_univ x)
  exact (((mem_part_iff P _ _).1 h₃).resolve_left fun h ↦ partner_ne P x h.symm).symm

/-- 異なる 2 つの端 x，y が同じ組に属するのは，y が x の相手のとき。 -/
theorem same_part_iff (P : Grouping) {x y : StringEnd} (hxy : x ≠ y) :
    (∃ p ∈ P.val.parts, x ∈ p ∧ y ∈ p) ↔ partner P x = y := by
  constructor
  · rintro ⟨p, hp, hx, hy⟩
    rw [← P.val.part_eq_of_mem hp hx, mem_part_iff] at hy
    exact (hy.resolve_left hxy.symm).symm
  · rintro rfl
    exact ⟨P.val.part x, P.val.part_mem.2 (mem_univ x), P.val.mem_part (mem_univ x),
      (mem_part_iff P _ _).2 (Or.inr rfl)⟩

/-- 証明用：各端の相手を m で与えたときの，ひもを頂点とするグラフ（ひも i の端の相手が
ひも j の端であるとき i，j を辺で結ぶ）。 -/
def tiedOf (m : StringEnd → StringEnd) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ ∃ a b, m (i, a) = (j, b)

/-- ひもが結ばれているのは，一方のひもの端の相手が他方のひもの端であるとき。 -/
theorem tied_eq (P : Grouping) : tied P = tiedOf (partner P) := by
  ext i j
  simp only [tied, tiedOf, SimpleGraph.fromRel_adj]
  refine and_congr_right fun hij ↦ ?_
  have h : ∀ i j : Fin 4, i ≠ j → ∀ a b,
      (∃ p ∈ P.val.parts, (i, a) ∈ p ∧ (j, b) ∈ p) ↔ partner P (i, a) = (j, b) :=
    fun i j hij a b ↦ same_part_iff P (by simp [hij])
  simp only [h i j hij, h j i (Ne.symm hij)]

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
  have key : ∀ R : Grouping, p ∈ R.val.parts ↔ ∃ x, {x, partner R x} = p := by
    intro R
    constructor
    · intro hp
      obtain ⟨x, -, hx⟩ := R.val.part_surjOn hp
      exact ⟨x, by rw [← part_eq, hx]⟩
    · rintro ⟨x, rfl⟩
      rw [← part_eq]
      exact R.val.part_mem.2 (mem_univ x)
  rw [key, key, h]

/-! ### ひも k 本の場合の漸化式

本番の方法：端を 1 つ固定し，その相手で場合分けする。相手が同じひもの他端なら輪が 1 つでき，
残りはひもが 1 本少ない問題になる。そうでなければ 2 本のひもがつながって 1 本の長いひもとみなせ，
輪の数は変わらず，残りはひもが 1 本少ない問題になる。これを一般の本数のひもで扱うため，
端の集合を一般の有限集合 α とし，ひもを「各端を同じひもの他端に移す対応」で表す。 -/

section General

/-- 証明用：端の集合 α の組み方（各端をその相手に移す対応）。相手の相手は自分自身で，相手は自分自身でない。
ひもの両端の対応（各端を同じひものもう一方の端に移す対応）もこの形で表す。 -/
def Pairing (α : Type*) := {m : α → α // (∀ x, m (m x) = x) ∧ ∀ x, m x ≠ x}

instance (α : Type*) [Fintype α] [DecidableEq α] : Fintype (Pairing α) := by
  unfold Pairing; infer_instance

namespace Pairing

variable {α : Type*} (m : Pairing α)

/-- 相手の相手はもとの端。 -/
theorem invol (x : α) : m.val (m.val x) = x := m.property.1 x

/-- 相手は自分自身でない。 -/
theorem ne (x : α) : m.val x ≠ x := m.property.2 x

/-- x の相手が y であるのは，y の相手が x であるとき。 -/
theorem eq_iff {x y : α} : m.val x = y ↔ m.val y = x :=
  ⟨fun h ↦ h ▸ m.invol x, fun h ↦ h ▸ m.invol y⟩

end Pairing

variable {α : Type*}

/-- 証明用：端を頂点とし，同じひもの両端（ひもの対応 s）と同じ組の端（組み方 m）を辺で結んだグラフ。 -/
def endGraph (s m : Pairing α) : SimpleGraph α :=
  SimpleGraph.fromRel fun x y ↦ s.val x = y ∨ m.val x = y

/-- 証明用：ひもの対応が s，組み方が m のときの輪の数（グラフ `endGraph s m` の連結成分の数）。 -/
noncomputable def loops (s m : Pairing α) : ℕ := Nat.card (endGraph s m).ConnectedComponent

/-- 端 x と端 y が辺で結ばれるのは，y が x と同じひもの他端か，x と同じ組の端のとき。 -/
theorem endGraph_adj (s m : Pairing α) {x y : α} :
    (endGraph s m).Adj x y ↔ s.val x = y ∨ m.val x = y := by
  rw [endGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.imp s.eq_iff.1 m.eq_iff.1
  · intro h
    exact ⟨fun e ↦ by subst e; exact h.elim (s.ne _) (m.ne _), Or.inl h⟩

/-! #### 連結成分の数の比較 -/

/-- 証明用：H の頂点を f で G の頂点に移し，H の連結成分を G の連結成分に移す写像。 -/
noncomputable def ccMap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : W → V)
    (hf : ∀ a b, H.Reachable a b ↔ G.Reachable (f a) (f b)) :
    H.ConnectedComponent → G.ConnectedComponent :=
  SimpleGraph.ConnectedComponent.lift (fun a ↦ G.connectedComponentMk (f a))
    fun a b p _ ↦ SimpleGraph.ConnectedComponent.sound ((hf a b).1 p.reachable)

/-- 2 点がつながっているかどうかを f が保つとき，連結成分の写像 `ccMap` は単射。 -/
theorem ccMap_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : W → V)
    (hf : ∀ a b, H.Reachable a b ↔ G.Reachable (f a) (f b)) :
    Function.Injective (ccMap f hf) := by
  intro c d h
  induction c using SimpleGraph.ConnectedComponent.ind
  induction d using SimpleGraph.ConnectedComponent.ind
  simp only [ccMap, SimpleGraph.ConnectedComponent.lift_mk,
    SimpleGraph.ConnectedComponent.eq] at h ⊢
  exact (hf _ _).2 h

/-- f が 2 点がつながっているかどうかを保ち，G のどの頂点も f の像のどれかとつながっていれば，
H と G の連結成分の数は等しい。 -/
theorem card_cc_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : W → V)
    (hf : ∀ a b, H.Reachable a b ↔ G.Reachable (f a) (f b))
    (hs : ∀ v, ∃ a, G.Reachable (f a) v) :
    Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent := by
  refine Nat.card_congr (Equiv.ofBijective (ccMap f hf) ⟨ccMap_injective f hf, fun c ↦ ?_⟩)
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    obtain ⟨a, ha⟩ := hs v
    exact ⟨H.connectedComponentMk a, SimpleGraph.ConnectedComponent.sound ha⟩

/-- f が 2 点がつながっているかどうかを保ち，G の頂点 x は f の像のどれともつながっておらず，
x とつながっていない頂点はどれも f の像のどれかとつながっていれば，G の連結成分の数は
H の連結成分の数より 1 多い。 -/
theorem card_cc_eq_add_one {V W : Type*} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : ∀ a b, H.Reachable a b ↔ G.Reachable (f a) (f b)) (x : V)
    (hx : ∀ a, ¬G.Reachable (f a) x) (hs : ∀ v, ¬G.Reachable x v → ∃ a, G.Reachable (f a) v) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent + 1 := by
  rw [← Finite.card_option]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun o ↦ o.elim (G.connectedComponentMk x) (ccMap f hf)) ⟨?_, fun c ↦ ?_⟩)).symm
  · have hne : ∀ c, ccMap f hf c ≠ G.connectedComponentMk x := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h a =>
        simp only [ccMap, SimpleGraph.ConnectedComponent.lift_mk, ne_eq,
          SimpleGraph.ConnectedComponent.eq]
        exact hx a
    rintro (_ | c) (_ | d) h
    · rfl
    · exact absurd h.symm (hne d)
    · exact absurd h (hne c)
    · exact congrArg some (ccMap_injective f hf h)
  · induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      by_cases hv : G.Reachable x v
      · exact ⟨none, SimpleGraph.ConnectedComponent.sound hv⟩
      · obtain ⟨a, ha⟩ := hs v hv
        exact ⟨some (H.connectedComponentMk a), SimpleGraph.ConnectedComponent.sound ha⟩

/-! #### 端を 1 つ固定し，その相手で場合分けする -/

variable [DecidableEq α]

/-- 証明用：端 x と端 c を除いた残りの端。 -/
abbrev Rest (x c : α) := {y : α // y ≠ x ∧ y ≠ c}

/-- x と c を除いた残りの端は，全体より 2 個少ない。 -/
theorem card_rest [Fintype α] {x c : α} (hxc : x ≠ c) :
    Fintype.card (Rest x c) = Fintype.card α - 2 := by
  rw [Fintype.card_subtype]
  have h : ({y | y ≠ x ∧ y ≠ c} : Finset α) = (univ.erase x).erase c := by
    ext y
    simp [and_comm]
  rw [h, card_erase_of_mem (by simpa using hxc.symm), card_erase_of_mem (mem_univ x),
    card_univ, Nat.sub_sub]

/-- 証明用：x と c が組になっている組み方 m を，残りの端の組み方に制限したもの。 -/
def restrict {x c : α} (m : Pairing α) (h : m.val x = c) : Pairing (Rest x c) :=
  ⟨fun y ↦ ⟨m.val y.val, fun e ↦ y.property.2 (by rw [← m.invol y.val, e, h]),
      fun e ↦ y.property.1 (by rw [← m.invol y.val, e, ← h, m.invol])⟩,
    fun y ↦ Subtype.ext (m.invol y.val), fun y e ↦ m.ne y.val (congrArg Subtype.val e)⟩

/-- 証明用：残りの端の組み方 m' に，x と c の組を加えた組み方。 -/
def extend {x c : α} (hxc : x ≠ c) (m' : Pairing (Rest x c)) : Pairing α :=
  ⟨fun y ↦ if hx : y = x then c else if hc : y = c then x else (m'.val ⟨y, hx, hc⟩).val, by
    intro y
    by_cases hx : y = x
    · simp [hx, Ne.symm hxc]
    by_cases hc : y = c
    · simp [hc, Ne.symm hxc]
    · have h := (m'.val ⟨y, hx, hc⟩).property
      simp [hx, hc, h.1, h.2, m'.invol], by
    intro y
    by_cases hx : y = x
    · simp [hx, Ne.symm hxc]
    by_cases hc : y = c
    · simpa [hc, Ne.symm hxc] using hxc
    · simp only [hx, hc, dite_false]
      exact fun e ↦ m'.ne _ (Subtype.ext e)⟩

/-- 証明用：x の相手が c である組み方と，残りの端の組み方との 1 対 1 の対応。 -/
def fiberEquiv {x c : α} (hxc : x ≠ c) : {m : Pairing α // m.val x = c} ≃ Pairing (Rest x c) where
  toFun m := restrict m.val m.property
  invFun m' := ⟨extend hxc m', by simp [extend]⟩
  left_inv m := by
    obtain ⟨m, h⟩ := m
    apply Subtype.ext
    apply Subtype.ext
    funext y
    by_cases hx : y = x
    · subst hx
      simp [extend, h]
    by_cases hc : y = c
    · subst hc
      simp [extend, ← h, m.invol]
    · simp [extend, restrict, hx, hc]
  right_inv m' := by
    apply Subtype.ext
    funext y
    apply Subtype.ext
    simp [extend, restrict, y.property.1, y.property.2]

/-- 証明用：端 x と端 c を結んで除いたときの，残りの端 y と同じひもの他端。y のひもの他端 s y が x なら
c のひもの他端 s c，s y が c なら x のひもの他端 s x（x を端にもつひもと c を端にもつひもが
つながって 1 本のひもになる）。 -/
def contractFun (s : Pairing α) (x c y : α) : α :=
  if s.val y = x then s.val c else if s.val y = c then s.val x else s.val y

/-- 残りの端の，つないだあとのひもの他端も残りの端。 -/
theorem contractFun_mem (s : Pairing α) {x c y : α} (hy : y ≠ x ∧ y ≠ c) :
    contractFun s x c y ≠ x ∧ contractFun s x c y ≠ c := by
  obtain ⟨σ, hi, hn⟩ := s
  unfold contractFun
  dsimp only
  split_ifs <;> grind

/-- つないだあとのひもの他端の他端はもとの端。 -/
theorem contractFun_invol (s : Pairing α) {x c y : α} (hxc : x ≠ c) (hy : y ≠ x ∧ y ≠ c) :
    contractFun s x c (contractFun s x c y) = y := by
  obtain ⟨σ, hi, hn⟩ := s
  unfold contractFun
  dsimp only
  split_ifs <;> grind

/-- つないだあとのひもの他端はもとの端と異なる。 -/
theorem contractFun_ne (s : Pairing α) {x c y : α} (hxc : x ≠ c) :
    contractFun s x c y ≠ y := by
  obtain ⟨σ, hi, hn⟩ := s
  unfold contractFun
  dsimp only
  split_ifs <;> grind

/-- 証明用：端 x と端 c を結んで除いたときの，残りの端のひもの対応。x を端にもつひもと c を端にもつ
ひもがつながって 1 本のひもになる（x，c が同じひもの両端なら，残りのひもはそのまま）。 -/
def contract (s : Pairing α) {x c : α} (hxc : x ≠ c) : Pairing (Rest x c) :=
  ⟨fun y ↦ ⟨contractFun s x c y.val, contractFun_mem s y.property⟩,
    fun y ↦ Subtype.ext (contractFun_invol s hxc y.property),
    fun _ e ↦ contractFun_ne s hxc (congrArg Subtype.val e)⟩

/-- 残りの端で辺で結ばれた 2 つの端は，もとの端でもつながっている（つないだひもの辺 s x – s c は，
もとの道 s x – x – c – s c）。 -/
theorem reachable_of_rest_adj (s m : Pairing α) {x c : α} (hxc : x ≠ c) (h : m.val x = c)
    {a b : Rest x c} (hab : (endGraph (contract s hxc) (restrict m h)).Adj a b) :
    (endGraph s m).Reachable a.val b.val := by
  have adj_s : ∀ {u v}, s.val u = v → (endGraph s m).Reachable u v :=
    fun e ↦ ((endGraph_adj s m).2 (Or.inl e)).reachable
  have adj_m : ∀ {u v}, m.val u = v → (endGraph s m).Reachable u v :=
    fun e ↦ ((endGraph_adj s m).2 (Or.inr e)).reachable
  rw [endGraph_adj] at hab
  rcases hab with hab | hab
  · have hb := congrArg Subtype.val hab
    simp only [contract, contractFun] at hb
    split_ifs at hb with h1 h2
    · exact (adj_s h1).trans ((adj_m h).trans (adj_s hb))
    · exact (adj_s h2).trans ((adj_m (m.eq_iff.1 h)).trans (adj_s hb))
    · exact adj_s hb
  · exact adj_m (congrArg Subtype.val hab)

/-- 残りの端でつながっている 2 つの端は，もとの端でもつながっている。 -/
theorem reachable_of_rest (s m : Pairing α) {x c : α} (hxc : x ≠ c) (h : m.val x = c)
    {a b : Rest x c} (hab : (endGraph (contract s hxc) (restrict m h)).Reachable a b) :
    (endGraph s m).Reachable a.val b.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab ⊢
  exact Relation.ReflTransGen.lift' Subtype.val (fun _ _ h' ↦
    (SimpleGraph.reachable_iff_reflTransGen _ _).1 (reachable_of_rest_adj s m hxc h h')) _ _ hab

/-! #### 相手が同じひもの他端のとき -/

omit [DecidableEq α] in
/-- x と c が同じひもの両端で組になっているとき，残りの端から辺をたどっても残りの端にとどまる。 -/
theorem rest_of_adj_self (s m : Pairing α) {x c : α} (hs : s.val x = c) (h : m.val x = c) {u v : α}
    (huv : (endGraph s m).Adj u v) (hu : u ≠ x ∧ u ≠ c) : v ≠ x ∧ v ≠ c := by
  rw [endGraph_adj] at huv
  obtain ⟨σ, hi, hn⟩ := s
  obtain ⟨μ, hi', hn'⟩ := m
  dsimp only at *
  grind

/-- x と c が同じひもの両端で組になっているとき，残りの端どうしの辺は残りの端の辺でもある。 -/
theorem rest_adj_of_adj_self (s m : Pairing α) {x c : α} (hxc : x ≠ c) (h : m.val x = c) {u v : α}
    (huv : (endGraph s m).Adj u v) (hu : u ≠ x ∧ u ≠ c) (hv : v ≠ x ∧ v ≠ c) :
    (endGraph (contract s hxc) (restrict m h)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [endGraph_adj] at huv ⊢
  rcases huv with e | e
  · left
    apply Subtype.ext
    simp only [contract, contractFun]
    rw [e]
    simp [hv.1, hv.2]
  · exact Or.inr (Subtype.ext e)

/-- x と c が同じひもの両端で組になっているとき，残りの端 a とつながっている端は残りの端で，
残りの端だけでも a とつながっている。 -/
theorem reachable_rest_of_reachable_self (s m : Pairing α) {x c : α} (hxc : x ≠ c)
    (hs : s.val x = c) (h : m.val x = c) (a : Rest x c) {v : α}
    (hv : (endGraph s m).Reachable a.val v) :
    ∃ hv' : v ≠ x ∧ v ≠ c, (endGraph (contract s hxc) (restrict m h)).Reachable a ⟨v, hv'⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hv
  induction hv with
  | refl => exact ⟨a.property, .refl _⟩
  | tail _ huv ih =>
    obtain ⟨hv, ih⟩ := ih
    have hw := rest_of_adj_self s m hs h huv hv
    exact ⟨hw, ih.trans (rest_adj_of_adj_self s m hxc h huv hv hw).reachable⟩

/-- x の相手が同じひもの他端 c のとき，x と c のひもで輪が 1 つでき，輪の数は残りの端（ひもは
1 本少ない）の輪の数より 1 多い。 -/
theorem loops_self [Finite α] (s m : Pairing α) {x c : α} (hxc : x ≠ c) (hs : s.val x = c)
    (h : m.val x = c) : loops s m = loops (contract s hxc) (restrict m h) + 1 := by
  have hf : ∀ a b : Rest x c, (endGraph (contract s hxc) (restrict m h)).Reachable a b ↔
      (endGraph s m).Reachable a.val b.val := fun a b ↦
    ⟨reachable_of_rest s m hxc h, fun hab ↦ (reachable_rest_of_reachable_self s m hxc hs h a hab).2⟩
  apply card_cc_eq_add_one Subtype.val hf x
  · intro a ha
    exact (reachable_rest_of_reachable_self s m hxc hs h a ha).1.1 rfl
  · intro v hv
    have hvx : v ≠ x := fun e ↦ hv (e ▸ .refl _)
    have hvc : v ≠ c := fun e ↦ hv (e ▸ ((endGraph_adj s m).2 (Or.inl hs)).reachable)
    exact ⟨⟨v, hvx, hvc⟩, .refl _⟩

/-! #### 相手が別のひもの端のとき -/

/-- 証明用：x と c を結んで除いたとき，端を残りの端に移す写像（x は s x へ，c は s c へ，
他はそのまま）。 -/
def retract (s : Pairing α) {x c : α} (hc : s.val x ≠ c) (y : α) : Rest x c :=
  if hx : y = x then ⟨s.val x, s.ne x, hc⟩
  else if hy : y = c then ⟨s.val c, fun e ↦ hc (by rw [← e, s.invol]), s.ne c⟩ else ⟨y, hx, hy⟩

/-- 写像 `retract` の値。 -/
theorem retract_val (s : Pairing α) {x c : α} (hc : s.val x ≠ c) (y : α) :
    (retract s hc y).val = if y = x then s.val x else if y = c then s.val c else y := by
  unfold retract
  split_ifs <;> rfl

/-- 残りの端は `retract` で動かない。 -/
theorem retract_rest (s : Pairing α) {x c : α} (hc : s.val x ≠ c) (a : Rest x c) :
    retract s hc a.val = a := by
  simp [retract, a.property.1, a.property.2]

/-- どの端も，`retract` で移した先の端とつながっている。 -/
theorem reachable_retract (s m : Pairing α) {x c : α} (hc : s.val x ≠ c) (y : α) :
    (endGraph s m).Reachable y (retract s hc y).val := by
  rw [retract_val]
  split_ifs with hx hy
  · exact hx ▸ ((endGraph_adj s m).2 (Or.inl rfl)).reachable
  · exact hy ▸ ((endGraph_adj s m).2 (Or.inl rfl)).reachable
  · rfl

/-- x と c が別のひもの端のとき，辺で結ばれた 2 つの端を `retract` で移すと，残りの端で
つながっている。 -/
theorem reachable_retract_of_adj (s m : Pairing α) {x c : α} (hxc : x ≠ c) (hc : s.val x ≠ c)
    (h : m.val x = c) {u v : α} (huv : (endGraph s m).Adj u v) :
    (endGraph (contract s hxc) (restrict m h)).Reachable (retract s hc u) (retract s hc v) := by
  suffices retract s hc u = retract s hc v ∨
      (endGraph (contract s hxc) (restrict m h)).Adj (retract s hc u) (retract s hc v) by
    rcases this with e | e
    · rw [e]
    · exact e.reachable
  rw [endGraph_adj, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  simp only [contract, restrict, retract_val, contractFun]
  rw [endGraph_adj] at huv
  obtain ⟨σ, hi, hn⟩ := s
  obtain ⟨μ, hi', hn'⟩ := m
  dsimp only at *
  split_ifs <;> grind

/-- x の相手が別のひもの端 c のとき，x のひもと c のひもがつながって 1 本のひもとみなせ，輪の数は
残りの端（ひもは 1 本少ない）の輪の数に等しい。 -/
theorem loops_merge (s m : Pairing α) {x c : α} (hxc : x ≠ c) (hc : s.val x ≠ c)
    (h : m.val x = c) : loops s m = loops (contract s hxc) (restrict m h) := by
  symm
  apply card_cc_eq Subtype.val
  · intro a b
    refine ⟨reachable_of_rest s m hxc h, fun hab ↦ ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hab
    have := Relation.ReflTransGen.lift' (retract s hc) (fun _ _ h' ↦
      (SimpleGraph.reachable_iff_reflTransGen _ _).1
        (reachable_retract_of_adj s m hxc hc h h')) _ _ hab
    rwa [Function.onFun, retract_rest, retract_rest,
      ← SimpleGraph.reachable_iff_reflTransGen] at this
  · intro v
    exact ⟨retract s hc v, (reachable_retract s m hc v).symm⟩

/-! #### 漸化式 -/

/-- 証明用：ひも k 本（端 2k 個）のとき，組み方すべてにわたる g(輪の数) の和。ひも k + 1 本のとき，
端を 1 つ固定すると，その相手は同じひもの他端（1 通り。輪が 1 つでき，残りはひも k 本）か
別のひもの端（2k 通り。2 本のひもがつながって 1 本とみなせ，残りはひも k 本）なので，
`ringSum (k + 1) g = ringSum k (g (· + 1)) + 2k · ringSum k g`。 -/
def ringSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, g => g 0
  | k + 1, g => ringSum k (fun n ↦ g (n + 1)) + 2 * k * ringSum k g

/-- 組み方の総数の漸化式：ひも k + 1 本の組み方の数は，ひも k 本の組み方の数の 2k + 1 倍。 -/
theorem ringSum_one (k : ℕ) :
    ringSum (k + 1) (fun _ ↦ 1) = (2 * k + 1) * ringSum k (fun _ ↦ 1) := by
  rw [ringSum]
  ring

/-- 端 x を固定し，組み方を x の相手 c で分ける。 -/
theorem sum_eq_sum_partner [Fintype α] (x : α) (f : Pairing α → ℕ) :
    ∑ m, f m = ∑ c, ∑ m : {m : Pairing α // m.val x = c}, f m.val :=
  (Fintype.sum_fiberwise (fun m : Pairing α ↦ m.val x) f).symm

/-- x の相手が x 自身である組み方はない。 -/
theorem sum_partner_self [Fintype α] (x : α) (f : Pairing α → ℕ) :
    ∑ m : {m : Pairing α // m.val x = x}, f m.val = 0 := by
  have : IsEmpty {m : Pairing α // m.val x = x} := ⟨fun m ↦ m.val.ne x m.property⟩
  exact Fintype.sum_empty _

/-- x の相手が同じひもの他端 s x である組み方についての和は，残りの端（ひもは 1 本少ない）の
組み方についての，輪の数に 1 を足したものの和。 -/
theorem sum_partner_same [Fintype α] (s : Pairing α) (x : α) (g : ℕ → ℕ) :
    ∑ m : {m : Pairing α // m.val x = s.val x}, g (loops s m.val) =
      ∑ m' : Pairing (Rest x (s.val x)), g (loops (contract s (s.ne x).symm) m' + 1) :=
  Fintype.sum_equiv (fiberEquiv (s.ne x).symm) _ _ fun m ↦ by
    rw [loops_self s m.val (s.ne x).symm rfl m.property]
    rfl

/-- x の相手が別のひもの端 c である組み方についての和は，残りの端（2 本のひもがつながり，ひもは
1 本少ない）の組み方についての和。 -/
theorem sum_partner_other [Fintype α] (s : Pairing α) {x c : α} (hxc : x ≠ c) (hc : s.val x ≠ c)
    (g : ℕ → ℕ) :
    ∑ m : {m : Pairing α // m.val x = c}, g (loops s m.val) =
      ∑ m' : Pairing (Rest x c), g (loops (contract s hxc) m') :=
  Fintype.sum_equiv (fiberEquiv hxc) _ _ fun m ↦ by
    rw [loops_merge s m.val hxc hc m.property]
    rfl

/-- ひも k 本（端 2k 個）のとき，組み方すべてにわたる g(輪の数) の和は `ringSum k g`。 -/
theorem sum_loops (k : ℕ) : ∀ {α : Type} [Fintype α] [DecidableEq α] (s : Pairing α),
    Fintype.card α = 2 * k → ∀ g : ℕ → ℕ, ∑ m : Pairing α, g (loops s m) = ringSum k g := by
  induction k with
  | zero =>
    intro α _ _ s hα g
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hα
    have : Unique (Pairing α) := ⟨⟨s⟩, fun m ↦ Subtype.ext (funext fun x ↦ isEmptyElim x)⟩
    rw [Fintype.sum_unique, loops, Nat.card_of_isEmpty, ringSum]
  | succ k ih =>
    intro α _ _ s hα g
    obtain ⟨x⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    have hrest : ∀ c, x ≠ c → Fintype.card (Rest x c) = 2 * k := fun c hxc ↦ by
      rw [card_rest hxc]
      omega
    have hother : ∀ c ∈ (univ.erase (s.val x)).erase x,
        ∑ m : {m : Pairing α // m.val x = c}, g (loops s m.val) = ringSum k g := by
      intro c hc
      obtain ⟨hcx, hcs⟩ := mem_erase.1 hc
      rw [sum_partner_other s (Ne.symm hcx) (Ne.symm (mem_erase.1 hcs).1),
        ih _ (hrest c (Ne.symm hcx))]
    rw [sum_eq_sum_partner x, ← add_sum_erase _ _ (mem_univ (s.val x)), sum_partner_same,
      ih _ (hrest _ (s.ne x).symm) (fun n ↦ g (n + 1)),
      ← add_sum_erase _ _ (mem_erase.2 ⟨(s.ne x).symm, mem_univ x⟩),
      sum_partner_self x (fun m ↦ g (loops s m)), zero_add,
      sum_congr rfl hother, sum_const, smul_eq_mul,
      card_erase_of_mem (mem_erase.2 ⟨(s.ne x).symm, mem_univ x⟩), card_erase_of_mem (mem_univ _),
      card_univ, hα, ringSum]
    congr 1

end General

/-! ### 4 本のひもへの適用 -/

/-- 証明用：4 本のひもの両端の対応（端 (i, j) を同じひもの他端 (i, 1 - j) に移す）。 -/
def otherEnd : Pairing StringEnd := ⟨fun x ↦ (x.1, 1 - x.2), by decide, by decide⟩

/-- 証明用：分け方 P の組み方（各端をその相手に移す対応）。 -/
noncomputable def partnerPairing (P : Grouping) : Pairing StringEnd :=
  ⟨partner P, partner_partner P, partner_ne P⟩

/-- 分け方と組み方は 1 対 1 に対応する。 -/
theorem partnerPairing_bijective : Function.Bijective partnerPairing :=
  ⟨fun _ _ h ↦ partner_injective (congrArg Subtype.val h), fun m ↦
    let ⟨P, hP⟩ := exists_partner_eq m.property.1 m.property.2
    ⟨P, Subtype.ext hP⟩⟩

/-- 輪の数 N は，端を頂点とするグラフ `endGraph otherEnd (partnerPairing P)` の連結成分の数
（ひもの両端はつながっているので，ひものまとまりと端のまとまりは対応する）。 -/
theorem N_eq_loops (P : Grouping) : N P = loops otherEnd (partnerPairing P) := by
  rw [N, tied_eq, loops]
  symm
  have h0 : ∀ u : StringEnd, (endGraph otherEnd (partnerPairing P)).Reachable u (u.1, 0) := by
    rintro ⟨i, j⟩
    fin_cases j
    · rfl
    · exact ((endGraph_adj _ _).2 (Or.inl rfl)).reachable
  apply card_cc_eq Prod.fst
  · intro a b
    constructor
    · intro hab
      rw [SimpleGraph.reachable_iff_reflTransGen] at hab ⊢
      refine Relation.ReflTransGen.lift' Prod.fst (fun u v huv ↦ ?_) _ _ hab
      rw [endGraph_adj] at huv
      rcases huv with e | e
      · rw [Function.onFun, ← e]
        rfl
      · by_cases huv : u.1 = v.1
        · rw [Function.onFun, huv]
        · refine .single ?_
          rw [tiedOf, SimpleGraph.fromRel_adj]
          exact ⟨huv, Or.inl ⟨u.2, v.2, e⟩⟩
    · intro hab
      have key : (endGraph otherEnd (partnerPairing P)).Reachable (a.1, 0) (b.1, 0) := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hab ⊢
        refine Relation.ReflTransGen.lift' (fun i ↦ ((i, 0) : StringEnd)) (fun i j hij ↦ ?_) _ _ hab
        rw [tiedOf, SimpleGraph.fromRel_adj] at hij
        rw [Function.onFun, ← SimpleGraph.reachable_iff_reflTransGen]
        obtain ⟨-, ⟨a', b', e⟩ | ⟨a', b', e⟩⟩ := hij
        · exact (h0 (i, a')).symm.trans
            (((endGraph_adj _ _).2 (Or.inr e)).reachable.trans (h0 (j, b')))
        · exact (h0 (i, b')).symm.trans
            (((endGraph_adj _ _).2 (Or.inr e)).reachable.symm.trans (h0 (j, a')))
      exact (h0 a).trans (key.trans (h0 b).symm)
  · intro i
    exact ⟨(i, 0), .refl _⟩

/-- 分け方全体にわたる和は，組み方全体にわたる和に等しい。 -/
theorem sum_grouping (f : Pairing StringEnd → ℕ) :
    ∑ P : Grouping, f (partnerPairing P) = ∑ m, f m :=
  Fintype.sum_bijective _ partnerPairing_bijective _ _ fun _ ↦ rfl

/-- 8 つの端は 2・4 個。 -/
theorem card_stringEnd : Fintype.card StringEnd = 2 * 4 := by
  simp

/-- 輪の数が条件 q を満たす分け方の数は，漸化式 `ringSum` で求まる。 -/
theorem card_N (q : ℕ → Prop) [DecidablePred q] :
    Nat.card {P : Grouping // q (N P)} = ringSum 4 fun n ↦ if q n then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  simp only [N_eq_loops]
  rw [sum_grouping fun m ↦ if q (loops otherEnd m) then 1 else 0]
  exact sum_loops 4 otherEnd card_stringEnd fun n ↦ if q n then 1 else 0

/-- 分け方の総数は 7・5・3・1 = 105（端を 1 つ固定すると相手は 7 通りで，残りはひも 3 本）。 -/
theorem card_grouping : Nat.card Grouping = 105 := by
  have h := card_N fun _ ↦ True
  simp only [ite_true] at h
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial), h, ringSum_one, ringSum_one,
    ringSum_one, ringSum_one]
  rfl

/-- N = 4 となる分け方は 1 通り（端を順に固定したとき，相手がいつも同じひもの他端）。 -/
theorem card_N_eq_four : Nat.card {P : Grouping // N P = 4} = 1 := by
  rw [card_N (· = 4)]
  decide

/-- N = 1 となる分け方は 6・4・2 = 48 通り（端を順に固定したとき，相手がいつも別のひもの端）。 -/
theorem card_N_eq_one : Nat.card {P : Grouping // N P = 1} = 48 := by
  rw [card_N (· = 1)]
  decide

/-- N の総和は 176，すなわち期待値は 1 + 1/3 + 1/5 + 1/7 = 176/105（漸化式 `ringSum` で g(n) = n
として計算。ひも k + 1 本で端を 1 つ固定すると，確率 1/(2k + 1) で同じひもの他端と組んで輪が 1 つ
増え，残りはひも k 本になる）。 -/
theorem sum_N : ∑ P : Grouping, N P = 176 := by
  simp only [N_eq_loops]
  rw [sum_grouping (loops otherEnd)]
  exact (sum_loops 4 otherEnd card_stringEnd id).trans (by decide)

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
