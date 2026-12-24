module

public import Mathlib

/-!
# 東京理科大学 2025年度入試 理学部第一部 学部共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/SciCommon/Problem03/README.md)

15 枚のコインは，問題文に並んでいる順に `Fin 15` で番号付けする（`i : Fin 15` は i + 1 番目のコイン）。
n 枚のコインを同時に取り出し投げた結果は，取り出したコインの組 `I : Finset (Fin 15)`（n 枚）と，そのうち
表が出たコインの組 `H ⊆ I`（残りの `I` のコインは裏が出た）の組 `(I, H)` で表す。取り出し方はどれも
同様に確からしく，どの取り出し方でも n 枚の表裏の出方 2ⁿ 通りは同様に確からしいので，結果 `(I, H)` は
どれも同様に確からしい。(-1, -1) のように表と裏の数が等しいコインでも，表と裏は区別する。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.SciCommon.Problem03

open Finset

/-- 袋に入っている 15 枚のコインの (a, b)：表に書かれた数 a と裏に書かれた数 b の組。 -/
def coin : Fin 15 → ℤ × ℤ :=
  ![(-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2),
    (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

/-- 袋から n 枚のコインを同時に取り出し投げた結果 (I, H) の全体：I は取り出した n 枚のコインの組，
H は I のうち表が出たコインの組（どの結果も同様に確からしい）。 -/
def outcomes (n : ℕ) : Finset (Finset (Fin 15) × Finset (Fin 15)) :=
  {(I, H) | #I = n ∧ H ⊆ I}

/-- 結果 (I, H) で出た面に書かれた数の和 s：取り出したコインのうち，表が出たものは a，裏が出たものは b
を足す。 -/
def s (ω : Finset (Fin 15) × Finset (Fin 15)) : ℤ :=
  ∑ i ∈ ω.1, if i ∈ ω.2 then (coin i).1 else (coin i).2

/-- n 枚のコインを同時に取り出し投げるとき，s = k となる確率：同様に確からしい結果のうち，s = k である
ものの割合。 -/
def prob (n : ℕ) (k : ℤ) : ℚ := #{ω ∈ outcomes n | s ω = k} / #(outcomes n)

/-- コインの片方の面。(i, true) は i + 1 番目のコインの表，(i, false) は裏。面は全部で 30 面ある。 -/
abbrev Face := Fin 15 × Bool

/-- 面に書かれた数。 -/
def val (c : Face) : ℤ := if c.2 then (coin c.1).1 else (coin c.1).2

/-- 同じコインの反対側の面。 -/
def opp (c : Face) : Face := (c.1, !c.2)

/-- 面に書かれている数の全体 {-1, 0, 1, 2, 3}。 -/
def nums : Finset ℤ := {-1, 0, 1, 2, 3}

/-- 数 x が書かれた面の全体。 -/
def faces (x : ℤ) : Finset Face := {c | val c = x}

/-- 条件 (*)：同じコインの表と裏の面をともに選ぶことはない。 -/
def Valid (T : Finset Face) : Prop := ∀ c ∈ T, opp c ∉ T

/-- 条件 (*) は選んだ面を順に見れば判定できる。 -/
instance : DecidablePred Valid := fun T ↦ inferInstanceAs (Decidable (∀ c ∈ T, opp c ∉ T))

/-- 書かれた数の組が m になる面の選び方（条件 (*) は課さない）の全体。 -/
def selections (m : Multiset ℤ) : Finset (Finset Face) := {T | T.val.map val = m}

/-- 面の選び方 T が `selections m` に属することは，書かれた数の組が m であること。 -/
theorem mem_selections {m : Multiset ℤ} {T : Finset Face} :
    T ∈ selections m ↔ T.val.map val = m := by
  simp [selections]

/-- 反対側の反対側はもとの面。 -/
theorem opp_opp (c : Face) : opp (opp c) = c := by simp [opp]

/-- 反対側の面はもとの面と異なる。 -/
theorem opp_ne (c : Face) : opp c ≠ c := fun h ↦ by simpa [opp] using congrArg Prod.snd h

/-- 面に書かれた数は -1，0，1，2，3 のいずれか（30 面を見る）。 -/
theorem val_mem_nums (c : Face) : val c ∈ nums := by
  revert c
  decide

/-- 数 x が書かれた面の反対側の数は，x が 2 つと，x 以外の 4 つの数が 1 つずつ（コインの (a, b) は，
{-1, 0, 1, 2, 3} から 2 つ選ぶ組合せと同じ数 2 つの組を 1 回ずつ並べたもの。各 x について 30 面を
見る）。 -/
theorem map_val_opp {x : ℤ} (hx : x ∈ nums) :
    (faces x).val.map (fun c ↦ val (opp c)) = x ::ₘ nums.val := by
  simp only [nums, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- どの数も 6 面に書かれている。 -/
theorem card_faces {x : ℤ} (hx : x ∈ nums) : #(faces x) = 6 := by
  have h := congrArg Multiset.card (map_val_opp hx)
  rwa [Multiset.card_map, Multiset.card_cons, card_val, card_val] at h

/-- 一方の面が x，他方の面が y（x ≠ y）であるコインは 1 枚。 -/
theorem card_faces_opp {x y : ℤ} (hx : x ∈ nums) (hy : y ∈ nums) (hxy : x ≠ y) :
    #{c ∈ faces x | val (opp c) = y} = 1 := by
  have h := congrArg (Multiset.count y) (map_val_opp hx)
  rw [Multiset.count_map, Multiset.count_cons_of_ne hxy.symm,
    Multiset.count_eq_one_of_mem nums.nodup hy] at h
  simpa [Finset.card, eq_comm] using h

/-- 両面が x であるコインの面は 2 面（コインは 1 枚）。 -/
theorem card_faces_opp_self {x : ℤ} (hx : x ∈ nums) : #{c ∈ faces x | val (opp c) = x} = 2 := by
  have h := congrArg (Multiset.count x) (map_val_opp hx)
  rw [Multiset.count_map, Multiset.count_cons_self,
    Multiset.count_eq_one_of_mem nums.nodup hx] at h
  simpa [Finset.card, eq_comm] using h

/-- 結果は，まず n 枚のコインの組 I を選び，次に I のうち表が出るコインの組 H を選んで得られる。 -/
theorem outcomes_eq (n : ℕ) :
    outcomes n = ((powersetCard n univ).sigma fun I ↦ I.powerset).map
      (Equiv.sigmaEquivProd _ _).toEmbedding := by
  ext ω
  simp [outcomes]

/-- 結果の総数は ₁₅Cₙ・2ⁿ 通り（コインの選び方と，それぞれの表裏の出方）。 -/
theorem card_outcomes (n : ℕ) : #(outcomes n) = Nat.choose 15 n * 2 ^ n := by
  rw [outcomes_eq, card_map, card_sigma, sum_const_nat (m := 2 ^ n), card_powersetCard, card_univ,
    Fintype.card_fin]
  intro I hI
  rw [card_powerset, mem_powersetCard_univ.1 hI]

/-- n 枚のコインを取り出して投げ，出た面を見ることは，30 面から条件 (*) のもとで n 面を選ぶことと同じ：
s = k となる結果と，書かれた数の和が k である n 面の選び方は同数。 -/
theorem card_event (n : ℕ) (k : ℤ) :
    #{ω ∈ outcomes n | s ω = k} =
      #{T : Finset Face | Valid T ∧ #T = n ∧ ∑ c ∈ T, val c = k} := by
  have hinj (H : Finset (Fin 15)) : Function.Injective fun i ↦ ((i, decide (i ∈ H)) : Face) :=
    fun i j h ↦ congrArg Prod.fst h
  refine card_nbij' (fun ω ↦ ω.1.image fun i ↦ (i, decide (i ∈ ω.2)))
    (fun T ↦ (T.image Prod.fst, ({i | (i, true) ∈ T} : Finset (Fin 15)))) ?_ ?_ ?_ ?_
  · simp only [Set.MapsTo, outcomes, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq, Prod.forall]
    intro I H h
    refine ⟨?_, by rw [card_image_of_injective _ (hinj H), h.1.1], ?_⟩
    · intro c hc hc'
      simp only [mem_image, opp] at hc hc'
      obtain ⟨i, _, rfl⟩ := hc
      obtain ⟨j, _, hj⟩ := hc'
      obtain ⟨rfl, hj⟩ := Prod.mk.inj hj
      simp at hj
    · rw [sum_image fun i _ j _ hij ↦ hinj H hij, ← h.2, s]
      simp [val]
  · simp only [Set.MapsTo, outcomes, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq]
    rintro T ⟨hv, hn, hk⟩
    have hfst : Set.InjOn Prod.fst (T : Set Face) := by
      rintro ⟨i, b⟩ hb ⟨j, b'⟩ hb' (rfl : i = j)
      by_contra hne
      refine hv _ hb ?_
      have : b' = !b := by
        cases b <;> cases b' <;> simp_all
      simpa [opp, ← this] using hb'
    refine ⟨⟨by rw [card_image_of_injOn hfst, hn], fun i hi ↦ ?_⟩, ?_⟩
    · exact mem_image.2 ⟨(i, true), by simpa using hi, rfl⟩
    · rw [s, ← hk, sum_image hfst]
      refine sum_congr rfl fun c hc ↦ ?_
      have h : (c.1, true) ∈ T ↔ c.2 = true := by
        obtain ⟨i, b⟩ := c
        cases b
        · simpa [opp] using hv _ hc
        · simpa using hc
      simp [val, h]
  · simp only [Set.LeftInvOn, outcomes, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq, Prod.forall]
    intro I H h
    refine Prod.ext ?_ ?_
    · ext i
      simp
    · ext i
      simpa using fun hi ↦ h.1.2 hi
  · simp only [Set.RightInvOn, Set.LeftInvOn, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro T h
    ext ⟨i, b⟩
    have ht : (i, true) ∈ T → (i, false) ∉ T := fun h' ↦ by simpa [opp] using h.1 _ h'
    cases b
    · simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq, decide_eq_false_iff_not]
      constructor
      · rintro ⟨_, ⟨⟨_, b⟩, hc, rfl⟩, rfl, hb⟩
        cases b
        · exact hc
        · exact absurd hc hb
      · exact fun hf ↦ ⟨i, ⟨_, hf, rfl⟩, rfl, fun h' ↦ ht h' hf⟩
    · simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, rfl, hb⟩
        exact hb
      · exact fun h' ↦ ⟨i, ⟨_, h', rfl⟩, rfl, h'⟩

/-- 書かれた数の組（重複を許す）ごとに分けて数える：和が k になる n 個の数の組を Ms に重複なく挙げ尽くし，
各組になる，条件 (*) を満たす面の選び方の個数を順に Ns とすると，s = k となる結果の個数は Ns の和。 -/
theorem card_event_eq_sum {n : ℕ} {k : ℤ} {Ms : List (Multiset ℤ)} {Ns : List ℕ}
    (hMs : Ms.Nodup)
    (hM : ∀ m : Multiset ℤ, (∀ x ∈ m, x ∈ nums) → (m.card = n ∧ m.sum = k ↔ m ∈ Ms))
    (hN : List.Forall₂ (fun m N ↦ #{T ∈ selections m | Valid T} = N) Ms Ns) :
    #{ω ∈ outcomes n | s ω = k} = Ns.sum := by
  have hN' : Ns = Ms.map fun m ↦ #{T ∈ selections m | Valid T} := by
    clear hMs hM
    induction hN with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, h, ih]
  have h (T : Finset Face) : #T = n ∧ ∑ c ∈ T, val c = k ↔ T.val.map val ∈ Ms.toFinset := by
    rw [List.mem_toFinset, ← hM _ fun x hx ↦ ?_, Multiset.card_map]
    · rfl
    · obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hx
      exact val_mem_nums c
  simp only [card_event, h]
  rw [hN', ← List.sum_toFinset _ hMs,
    card_eq_sum_card_fiberwise (f := fun T : Finset Face ↦ T.val.map val) (t := Ms.toFinset)
      fun T hT ↦ by simp_all]
  refine sum_congr rfl fun m hm ↦ congrArg card ?_
  ext T
  simp only [mem_selections, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h ↦ ⟨h.2, h.1.1⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨h, hm⟩, rfl⟩

/-- 書かれた数がすべて x の j 面の選び方は，x が書かれた面から j 面を選ぶ組合せ。 -/
theorem selections_replicate (j : ℕ) (x : ℤ) :
    selections (Multiset.replicate j x) = powersetCard j (faces x) := by
  ext T
  simp only [mem_selections, mem_filter, mem_univ, true_and, mem_powersetCard,
    Multiset.eq_replicate, Multiset.card_map, Multiset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, subset_iff, faces]
  exact and_comm

/-- 選んだ面に書かれた数は組 m に属する。 -/
theorem val_mem_of_mem {m : Multiset ℤ} {T : Finset Face} (hT : T ∈ selections m) {c : Face}
    (hc : c ∈ T) : val c ∈ m :=
  mem_selections.1 hT ▸ Multiset.mem_map_of_mem val hc

/-- x が m にないとき，書かれた数の組が x と m になる面の選び方は，x が書かれた面 c と，組が m になる
選び方 P の組と対応する。 -/
theorem card_filter_selections_cons {x : ℤ} {m : Multiset ℤ} (hx : x ∉ m)
    (F : Finset Face → Prop) [DecidablePred F] :
    #{T ∈ selections (x ::ₘ m) | F T} =
      #{p ∈ faces x ×ˢ selections m | F (insert p.1 p.2)} := by
  symm
  have hnot {c : Face} {P : Finset Face} (hc : c ∈ faces x) (hP : P ∈ selections m) : c ∉ P :=
    fun h ↦ hx ((mem_filter.1 hc).2 ▸ val_mem_of_mem hP h)
  refine card_nbij (fun p ↦ insert p.1 p.2) ?_ ?_ ?_
  · rintro ⟨c, P⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h ⊢
    refine ⟨?_, h.2⟩
    have hP := mem_selections.1 h.1.2
    have hc := (mem_filter.1 h.1.1).2
    simp [mem_selections, insert_val_of_notMem (hnot h.1.1 h.1.2), hP, hc]
  · rintro ⟨c, P⟩ h ⟨c', P'⟩ h' he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h h' he
    have hcc : c = c' := by
      have : c ∈ insert c' P' := he ▸ mem_insert_self c P
      exact (mem_insert.1 this).resolve_right (hnot h.1.1 h'.1.2)
    subst hcc
    rw [← erase_insert (hnot h.1.1 h.1.2), he, erase_insert (hnot h.1.1 h'.1.2)]
  · intro T h
    simp only [mem_selections, coe_filter, Set.mem_ofPred_eq] at h
    obtain ⟨c, hc, hcx, hm⟩ := (Multiset.map_eq_cons val T.val m x).2 h.1
    refine ⟨(c, T.erase c), ?_, insert_erase hc⟩
    simp only [mem_selections, faces, coe_filter, mem_filter, mem_univ, true_and, mem_product,
      Set.mem_ofPred_eq, erase_val]
    exact ⟨⟨hcx, hm⟩, by rw [insert_erase hc]; exact h.2⟩

/-- a + k 個のもの S から，決まった a 個 A を含めて a + i 個を選ぶ仕方は，残りの k 個から i 個を選ぶ
ₖCᵢ 通り。 -/
theorem card_powersetCard_filter_subset {α : Type*} [DecidableEq α] {S A : Finset α} (hA : A ⊆ S)
    {k i n : ℕ} (hS : #S = #A + k) (hn : n = #A + i) :
    #{T ∈ powersetCard n S | A ⊆ T} = Nat.choose k i := by
  have hk : #(S \ A) = k := by
    have := card_sdiff_add_card_eq_card hA
    omega
  rw [← hk, ← card_powersetCard]
  refine (card_bij' (fun P _ ↦ P ∪ A) (fun T _ ↦ T \ A) ?_ ?_ ?_ ?_).symm
  · intro P hP
    obtain ⟨hP, hPi⟩ := mem_powersetCard.1 hP
    obtain ⟨hPS, hPA⟩ := subset_sdiff.1 hP
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset hPS hA, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hPA, hPi, hn, add_comm]
  · intro T hT
    obtain ⟨hT, hAT⟩ := mem_filter.1 hT
    obtain ⟨hTS, hTn⟩ := mem_powersetCard.1 hT
    refine mem_powersetCard.2 ⟨sdiff_subset_sdiff hTS subset_rfl, ?_⟩
    have := card_sdiff_add_card_eq_card hAT
    omega
  · intro P hP
    exact union_sdiff_cancel_right (subset_sdiff.1 (mem_powersetCard.1 hP).1).2
  · intro T hT
    exact sdiff_union_of_subset (mem_filter.1 hT).2

/-- 両面が x であるコインはただ 1 枚（その表と裏の面を c，c' とする）。 -/
theorem exists_faces_opp_self {x : ℤ} (hx : x ∈ nums) :
    ∃ c, {c ∈ faces x | val (opp c) = x} = {c, opp c} := by
  have h := card_faces_opp_self hx
  obtain ⟨c, hc⟩ := card_pos.1 (h ▸ two_pos)
  refine ⟨c, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simp only [faces, mem_filter, mem_univ, true_and] at hc
    simp [insert_subset_iff, faces, hc, opp_opp]
  · rw [h, card_pair (opp_ne c).symm]

/-- x が書かれた 6 面から 2 + i 面を選ぶとき，条件 (*) を満たさないのは両面が x であるコインの表と裏の
面を選ぶ場合で，残りの i 面は x が書かれたほかの 4 面から選ぶので ₄Cᵢ 通り。 -/
theorem card_not_valid_replicate {x : ℤ} (hx : x ∈ nums) (i : ℕ) :
    #{T ∈ selections (Multiset.replicate (2 + i) x) | ¬Valid T} = Nat.choose 4 i := by
  obtain ⟨c, hc⟩ := exists_faces_opp_self hx
  have hcard : #({c, opp c} : Finset Face) = 2 := card_pair (opp_ne c).symm
  rw [selections_replicate, ← card_powersetCard_filter_subset (hc ▸ filter_subset _ _)
    (by rw [hcard, card_faces hx]) (by rw [hcard])]
  refine congrArg card (filter_congr fun T hT ↦ ?_)
  have hTx := (mem_powersetCard.1 hT).1
  simp only [Valid, not_forall, not_not]
  constructor
  · rintro ⟨d, hd, hd'⟩
    -- 表と裏の面がともに選ばれているコイン d の両面には x が書かれているので，d は c か c'
    have hdc : d ∈ ({c, opp c} : Finset Face) := by
      rw [← hc, mem_filter]
      exact ⟨hTx hd, (mem_filter.1 (hTx hd')).2⟩
    rcases mem_insert.1 hdc with rfl | hdc
    · exact insert_subset hd (singleton_subset_iff.2 hd')
    · obtain rfl := mem_singleton.1 hdc
      rw [opp_opp] at hd'
      exact insert_subset hd' (singleton_subset_iff.2 hd)
  · intro h
    exact ⟨c, h (by simp), h (by simp)⟩

/-- x が書かれた 6 面から j 面を選ぶ仕方は ₆Cⱼ 通り。 -/
theorem card_selections_replicate {x : ℤ} (hx : x ∈ nums) (j : ℕ) :
    #(selections (Multiset.replicate j x)) = Nat.choose 6 j := by
  rw [selections_replicate, card_powersetCard, card_faces hx]

/-- 書かれた数の組が {x, x} で条件 (*) を満たす面の選び方は ₆C₂ - 1 = 14 通り。 -/
theorem card_valid_pair_self {x : ℤ} (hx : x ∈ nums) :
    #{T ∈ selections {x, x} | Valid T} = 14 := by
  have hm : ({x, x} : Multiset ℤ) = Multiset.replicate 2 x := rfl
  have h := card_filter_add_card_filter_not (s := selections (Multiset.replicate 2 x))
    fun T ↦ Valid T
  rw [card_not_valid_replicate hx 0, card_selections_replicate hx] at h
  rw [show Nat.choose 4 0 = 1 from rfl, show Nat.choose 6 2 = 15 from rfl] at h
  rw [hm]
  omega

/-- 書かれた数の組が {x, x, x} で条件 (*) を満たす面の選び方は ₆C₃ - 4 = 16 通り。 -/
theorem card_valid_triple_self {x : ℤ} (hx : x ∈ nums) :
    #{T ∈ selections {x, x, x} | Valid T} = 16 := by
  have hm : ({x, x, x} : Multiset ℤ) = Multiset.replicate 3 x := rfl
  have h := card_filter_add_card_filter_not (s := selections (Multiset.replicate 3 x))
    fun T ↦ Valid T
  rw [card_not_valid_replicate hx 1, card_selections_replicate hx] at h
  rw [show Nat.choose 4 1 = 4 from rfl, show Nat.choose 6 3 = 20 from rfl] at h
  rw [hm]
  omega

/-- x が書かれた面から 1 + i 面を選ぶとき，面 e を選ぶ仕方は，e に x が書かれていれば残りの 5 面から
i 面を選ぶ ₅Cᵢ 通りで，そうでなければない。 -/
theorem card_mem_replicate {x : ℤ} (hx : x ∈ nums) (i : ℕ) (e : Face) :
    #{T ∈ selections (Multiset.replicate (1 + i) x) | e ∈ T} =
      if val e = x then Nat.choose 5 i else 0 := by
  rw [selections_replicate]
  split_ifs with he
  · simp only [← singleton_subset_iff]
    exact card_powersetCard_filter_subset (by simpa [faces] using he) (card_faces hx) rfl
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun T hT heT ↦ he ?_)
    exact (mem_filter.1 ((mem_powersetCard.1 hT).1 heT)).2

/-- x が m にないとき，書かれた数の組が x と m になる面の選び方の総数は 6 × (m になる選び方の数)。 -/
theorem card_selections_cons {x : ℤ} (hx : x ∈ nums) {m : Multiset ℤ} (hxm : x ∉ m) :
    #(selections (x ::ₘ m)) = 6 * #(selections m) := by
  have h := card_filter_selections_cons hxm fun _ ↦ True
  rwa [filter_true, filter_true, card_product, card_faces hx] at h

/-- x が 2 個以下の数の組 m にないとき，書かれた数の組が x と m になる面の選び方のうち，条件 (*) を
満たさないのは，m の数の面どうしが同じコインの表と裏である場合か，x が書かれた面 c の反対側の面が
選ばれている場合で，この 2 つの場合は同時には起こらない。 -/
theorem card_valid_cons_add {x : ℤ} (hx : x ∈ nums) {m : Multiset ℤ} (hxm : x ∉ m)
    (hm : m.card ≤ 2) :
    #{T ∈ selections (x ::ₘ m) | Valid T} + (6 * #{P ∈ selections m | ¬Valid P} +
      ∑ c ∈ faces x, #{P ∈ selections m | opp c ∈ P}) = 6 * #(selections m) := by
  rw [← card_selections_cons hx hxm,
    ← card_filter_add_card_filter_not (s := selections (x ::ₘ m)) Valid]
  congr 1
  have h₁ : 6 * #{P ∈ selections m | ¬Valid P} =
      #{p ∈ faces x ×ˢ selections m | ¬Valid p.2} := by
    rw [filter_product_right fun P ↦ ¬Valid P, card_product, card_faces hx]
  have h₂ : ∑ c ∈ faces x, #{P ∈ selections m | opp c ∈ P} =
      #{p ∈ faces x ×ˢ selections m | opp p.1 ∈ p.2} := by
    simp only [card_filter, sum_product]
  rw [card_filter_selections_cons hxm, h₁, h₂, ← card_union_of_disjoint]
  · rw [← filter_or]
    refine congrArg card (filter_congr fun p hp ↦ ?_)
    simp only [Valid, not_forall, not_not, mem_insert]
    constructor
    · rintro (⟨d, hd, hd'⟩ | h)
      · exact ⟨d, .inr hd, .inr hd'⟩
      · exact ⟨p.1, .inl rfl, .inr h⟩
    · rintro ⟨d, rfl | hd, hd' | hd'⟩
      · exact absurd hd' (opp_ne _)
      · exact .inr hd'
      · exact .inr (by rwa [← hd', opp_opp])
      · exact .inl ⟨d, hd, hd'⟩
  · refine disjoint_filter.2 fun p hp hv hc ↦ hxm ?_
    -- m の 2 面が d，d' で，c の反対側の面が d か d' なら，c が d' か d になり，x が m に属する
    obtain ⟨hpx, hpm⟩ := mem_product.1 hp
    simp only [Valid, not_forall, not_not] at hv
    obtain ⟨d, hd, hd'⟩ := hv
    have hdd : {d, opp d} = p.2 := by
      refine eq_of_subset_of_card_le (insert_subset hd (singleton_subset_iff.2 hd')) ?_
      rw [card_pair (opp_ne d).symm]
      refine le_trans (le_of_eq ?_) hm
      rw [← mem_selections.1 hpm, Multiset.card_map, card_val]
    have hpc : p.1 ∈ p.2 := by
      have hc' := hc
      rw [← hdd, mem_insert, mem_singleton] at hc'
      rcases hc' with h | h
      · rwa [← h, opp_opp] at hd'
      · rwa [← opp_opp p.1, h, opp_opp]
    exact (mem_filter.1 hpx).2 ▸ val_mem_of_mem hpm hpc

/-- 面を 1 つだけ選ぶとき，条件 (*) は必ず成り立つ。 -/
theorem card_not_valid_singleton (y : ℤ) : #{P ∈ selections {y} | ¬Valid P} = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun P hP hv ↦ hv ?_)
  rw [← Multiset.replicate_one, selections_replicate, mem_powersetCard] at hP
  obtain ⟨c, rfl⟩ := card_eq_one.1 hP.2
  simp [Valid, opp_ne]

/-- y が書かれた面を 1 つ選ぶ仕方は 6 通り。 -/
theorem card_selections_singleton {y : ℤ} (hy : y ∈ nums) : #(selections {y}) = 6 :=
  card_selections_replicate hy 1

/-- y が書かれた面を 1 つ選ぶとき，面 e を選ぶ仕方は，e に y が書かれていれば 1 通り。 -/
theorem card_mem_singleton {y : ℤ} (hy : y ∈ nums) (e : Face) :
    #{T ∈ selections {y} | e ∈ T} = if val e = y then 1 else 0 :=
  card_mem_replicate hy 0 e

/-- x が書かれた面のうち反対側が y（≠ x）のものにだけ値 k を与えて足すと，そのような面は 1 つなので k。 -/
theorem sum_faces_ite {x y : ℤ} (hx : x ∈ nums) (hy : y ∈ nums) (hxy : x ≠ y) (k : ℕ) :
    ∑ c ∈ faces x, (if val (opp c) = y then k else 0) = k := by
  rw [← sum_filter, sum_const, card_faces_opp hx hy hxy, one_smul]

/-- 書かれた数の組が {x, y}（x ≠ y）で条件 (*) を満たす面の選び方は 6 × 6 - 1 = 35 通り。 -/
theorem card_valid_pair {x y : ℤ} (hx : x ∈ nums) (hy : y ∈ nums) (hxy : x ≠ y) :
    #{T ∈ selections {x, y} | Valid T} = 35 := by
  have h := card_valid_cons_add hx (m := {y}) (by simpa using hxy) (by simp)
  rw [card_not_valid_singleton, card_selections_singleton hy,
    sum_congr rfl fun c _ ↦ card_mem_singleton hy (opp c), sum_faces_ite hx hy hxy] at h
  rw [Multiset.insert_eq_cons]
  omega

/-- 書かれた数の組が {x, y, y}（x ≠ y）で条件 (*) を満たす面の選び方は，₆C₂ × 6 = 90 通りから，両面が y の
コインの表と裏の面を選ぶ 6 通りと，面が x と y のコインの表と裏の面を選ぶ 5 通りを除いた 79 通り。 -/
theorem card_valid_triple_pair {x y : ℤ} (hx : x ∈ nums) (hy : y ∈ nums) (hxy : x ≠ y) :
    #{T ∈ selections {x, y, y} | Valid T} = 79 := by
  have hm : ({x, y, y} : Multiset ℤ) = x ::ₘ Multiset.replicate 2 y := rfl
  have h := card_valid_cons_add hx (m := Multiset.replicate 2 y)
    (fun h ↦ hxy (Multiset.eq_of_mem_replicate h)) (by simp)
  rw [card_not_valid_replicate hy 0, sum_congr rfl fun c _ ↦ card_mem_replicate hy 1 (opp c),
    sum_faces_ite hx hy hxy, card_selections_replicate hy] at h
  rw [hm]
  rw [show Nat.choose 4 0 = 1 from rfl, show Nat.choose 5 1 = 5 from rfl,
    show Nat.choose 6 2 = 15 from rfl] at h
  omega

/-- y ≠ z のとき，書かれた数の組が {y, z} になる面の選び方のうち面 e を選ぶものは，e に y か z が
書かれていれば，残りの数の面の選び方の 6 通り。 -/
theorem card_mem_pair {y z : ℤ} (hy : y ∈ nums) (hz : z ∈ nums) (hyz : y ≠ z) (e : Face) :
    #{P ∈ selections {y, z} | e ∈ P} =
      (if val e = y then 6 else 0) + if val e = z then 6 else 0 := by
  rw [Multiset.insert_eq_cons, card_filter_selections_cons (by simpa using hyz)]
  simp only [mem_insert]
  rw [filter_or, card_union_of_disjoint]
  · congr 1
    · rw [filter_product_left fun c ↦ e = c, card_product, card_selections_singleton hz,
        filter_eq]
      simp only [faces, mem_filter, mem_univ, true_and]
      split_ifs <;> simp
    · rw [filter_product_right fun P ↦ e ∈ P, card_product, card_faces hy]
      rw [card_mem_singleton hz]
      split_ifs <;> rfl
  · refine disjoint_filter.2 fun p hp he h ↦ hyz ?_
    obtain ⟨hpy, hpz⟩ := mem_product.1 hp
    have h₁ : val e = y := he ▸ (mem_filter.1 hpy).2
    have h₂ : val e = z := by simpa using val_mem_of_mem hpz h
    exact h₁.symm.trans h₂

/-- 書かれた数の組が {x, y, z}（どの 2 つも異なる）で条件 (*) を満たす面の選び方は，6³ = 216 通りから，
面が y と z，x と y，x と z のコインの表と裏の面を選ぶ 6 通りずつを除いた 198 通り。 -/
theorem card_valid_triple {x y z : ℤ} (hx : x ∈ nums) (hy : y ∈ nums) (hz : z ∈ nums)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    #{T ∈ selections {x, y, z} | Valid T} = 198 := by
  have h₂ := card_filter_add_card_filter_not (s := selections {y, z}) Valid
  have h₂' : #(selections {y, z}) = 6 * 6 := by
    rw [Multiset.insert_eq_cons, card_selections_cons hy (by simpa using hyz),
      card_selections_singleton hz]
  rw [card_valid_pair hy hz hyz] at h₂
  have h := card_valid_cons_add hx (m := {y, z}) (by simp [hxy, hxz]) (by simp)
  rw [sum_congr rfl fun c _ ↦ card_mem_pair hy hz hyz (opp c), sum_add_distrib,
    sum_faces_ite hx hy hxy, sum_faces_ite hx hz hxz] at h
  rw [Multiset.insert_eq_cons]
  omega

/-- 和が 6 になる 2 つの数の組は {3, 3} だけ。 -/
theorem pair_sum_six (m : Multiset ℤ) (hm : ∀ x ∈ m, x ∈ nums) :
    m.card = 2 ∧ m.sum = 6 ↔ m ∈ ([{3, 3}] : List (Multiset ℤ)) := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
    have hx := hm x (by simp)
    have hy := hm y (by simp)
    simp only [nums, mem_insert, mem_singleton] at hx hy
    obtain rfl : y = 6 - x := by simp at hs; omega
    obtain rfl : x = 3 := by omega
    decide
  · intro h
    obtain rfl := List.mem_singleton.1 h
    decide

/-- 和が 0 になる 2 つの数の組は {-1, 1}，{0, 0}。 -/
theorem pair_sum_zero (m : Multiset ℤ) (hm : ∀ x ∈ m, x ∈ nums) :
    m.card = 2 ∧ m.sum = 0 ↔ m ∈ ([{-1, 1}, {0, 0}] : List (Multiset ℤ)) := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
    have hx := hm x (by simp)
    have hy := hm y (by simp)
    simp only [nums, mem_insert, mem_singleton] at hx hy
    obtain rfl : y = -x := by simp at hs; omega
    obtain rfl | rfl | rfl : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    all_goals decide
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide

/-- 3 つの数の組は，小さい順に {x, y, z}（x ≦ y ≦ z）と並べられる。 -/
theorem exists_sorted_triple {m : Multiset ℤ} (hm : m.card = 3) :
    ∃ x y z, x ≤ y ∧ y ≤ z ∧ m = {x, y, z} := by
  have h := Multiset.sort_eq m (· ≤ ·)
  have hl : (m.sort (· ≤ ·)).length = 3 := by rw [Multiset.length_sort, hm]
  obtain ⟨x, y, z, hl⟩ := List.length_eq_three.1 hl
  have hs := Multiset.pairwise_sort m (· ≤ ·)
  rw [hl] at h hs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hs
  exact ⟨x, y, z, hs.1.1, hs.2.1, h.symm⟩

/-- 和が -1 になる 3 つの数の組は {-1, -1, 1}，{-1, 0, 0}。 -/
theorem triple_sum_neg_one (m : Multiset ℤ) (hm : ∀ x ∈ m, x ∈ nums) :
    m.card = 3 ∧ m.sum = -1 ↔ m ∈ ([{1, -1, -1}, {-1, 0, 0}] : List (Multiset ℤ)) := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_sorted_triple h
    have hx := hm x (by simp)
    simp only [nums, mem_insert, mem_singleton] at hx
    simp at hs
    -- 最小の数は -1 で，残りの 2 つの和は 0
    obtain rfl : x = -1 := by omega
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : y = -1 ∧ z = 1 ∨ y = 0 ∧ z = 0 := by omega
    all_goals decide
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide

/-- 和が 3 になる 3 つの数の組は {-1, 1, 3}，{0, 1, 2}，{-1, 2, 2}，{0, 0, 3}，{1, 1, 1}。 -/
theorem triple_sum_three (m : Multiset ℤ) (hm : ∀ x ∈ m, x ∈ nums) :
    m.card = 3 ∧ m.sum = 3 ↔
      m ∈ ([{-1, 1, 3}, {0, 1, 2}, {-1, 2, 2}, {3, 0, 0}, {1, 1, 1}] : List (Multiset ℤ)) := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨x, y, z, hxy, hyz, rfl⟩ := exists_sorted_triple h
    have hx := hm x (by simp)
    have hz := hm z (by simp)
    simp only [nums, mem_insert, mem_singleton] at hx hz
    simp at hs
    -- 最小の数 x は 1 以下で，x ごとに残りの 2 つの数を決める
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
        x = -1 ∧ y = 1 ∧ z = 3 ∨ x = -1 ∧ y = 2 ∧ z = 2 ∨ x = 0 ∧ y = 0 ∧ z = 3 ∨
          x = 0 ∧ y = 1 ∧ z = 2 ∨ x = 1 ∧ y = 1 ∧ z = 1 := by omega
    all_goals decide
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- 2 枚のコインを投げた結果の総数は ₁₅C₂・2² = 420 通り。 -/
theorem card_outcomes_two : #(outcomes 2) = 420 := card_outcomes 2

/-- 3 枚のコインを投げた結果の総数は ₁₅C₃・2³ = 3640 通り。 -/
theorem card_outcomes_three : #(outcomes 3) = 3640 := card_outcomes 3

/-- (1) n = 2 のとき，s = 6 となる確率は 1/30。 -/
theorem part1 : prob 2 6 = 1 / 30 := by
  rw [prob, card_outcomes_two, card_event_eq_sum (by decide) pair_sum_six
    (.cons (card_valid_pair_self (by decide)) .nil)]
  norm_num

/-- (2) n = 2 のとき，s = 0 となる確率は 7/60。 -/
theorem part2 : prob 2 0 = 7 / 60 := by
  rw [prob, card_outcomes_two, card_event_eq_sum (by decide) pair_sum_zero
    (.cons (card_valid_pair (by decide) (by decide) (by decide)) <|
      .cons (card_valid_pair_self (by decide)) .nil)]
  norm_num

/-- (3) n = 3 のとき，s = -1 となる確率は 79/1820。 -/
theorem part3 : prob 3 (-1) = 79 / 1820 := by
  rw [prob, card_outcomes_three, card_event_eq_sum (by decide) triple_sum_neg_one
    (.cons (card_valid_triple_pair (by decide) (by decide) (by decide)) <|
      .cons (card_valid_triple_pair (by decide) (by decide) (by decide)) .nil)]
  norm_num

/-- (4) n = 3 のとき，s = 3 となる確率は 57/364。 -/
theorem part4 : prob 3 3 = 57 / 364 := by
  rw [prob, card_outcomes_three, card_event_eq_sum (by decide) triple_sum_three
    (.cons (card_valid_triple (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)) <|
      .cons (card_valid_triple (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)) <|
      .cons (card_valid_triple_pair (by decide) (by decide) (by decide)) <|
      .cons (card_valid_triple_pair (by decide) (by decide) (by decide)) <|
      .cons (card_valid_triple_self (by decide)) .nil)]
  norm_num

namespace Alt.GeneratingFunction

open LaurentPolynomial

/-- i + 1 番目のコインの母関数 xᵃ + xᵇ（x の整数乗の多項式。`T n` は xⁿ）。 -/
noncomputable def coinPoly (i : Fin 15) : ℤ[T;T⁻¹] := T (coin i).1 + T (coin i).2

/-- F = x⁻¹ + 1 + x + x² + x³。 -/
noncomputable def F : ℤ[T;T⁻¹] := T (-1) + T 0 + T 1 + T 2 + T 3

/-- G = x⁻² + 1 + x² + x⁴ + x⁶（F の x を x² にしたもの）。 -/
noncomputable def G : ℤ[T;T⁻¹] := T (-2) + T 0 + T 2 + T 4 + T 6

/-- K = x⁻³ + 1 + x³ + x⁶ + x⁹（F の x を x³ にしたもの）。 -/
noncomputable def K : ℤ[T;T⁻¹] := T (-3) + T 0 + T 3 + T 6 + T 9

/-- 指数法則：x の (f i の和) 乗は，x の f i 乗の積。 -/
theorem T_sum {ι : Type*} (I : Finset ι) (f : ι → ℤ) :
    (T (∑ i ∈ I, f i) : ℤ[T;T⁻¹]) = ∏ i ∈ I, T (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [sum_insert hi, prod_insert hi, T_add, ih]

/-- 取り出したコインの組 I ごとに，コインの母関数の積 ∏ (xᵃ + xᵇ) を展開した各項は，表裏の出方ごとの xˢ。 -/
theorem prod_coinPoly (I : Finset (Fin 15)) :
    ∏ i ∈ I, coinPoly i = ∑ H ∈ I.powerset, T (s (I, H)) := by
  simp only [coinPoly, prod_add]
  refine sum_congr rfl fun H hH ↦ ?_
  have hH := mem_powerset.1 hH
  simp only [s, T_sum, apply_ite, prod_ite]
  rw [filter_mem_eq_inter, inter_eq_right.2 hH, filter_notMem_eq_sdiff]

/-- s = k となる結果の個数は，15 枚から n 枚を選ぶすべての組についての母関数の積の和（コインの母関数の
n 次の基本対称式）の xᵏ の係数。 -/
theorem card_event_eq_coeff (n : ℕ) (k : ℤ) :
    (#{ω ∈ outcomes n | s ω = k} : ℤ) =
      (∑ I ∈ powersetCard n univ, ∏ i ∈ I, coinPoly i).coeff k := by
  simp only [prod_coinPoly]
  rw [outcomes_eq, card_filter, sum_map, sum_sigma, AddMonoidAlgebra.coeff_sum, sum_apply]
  push_cast
  refine sum_congr rfl fun I _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_sum, sum_apply]
  refine sum_congr rfl fun H _ ↦ ?_
  rw [T_apply]
  simp [eq_comm]

/-- 2 次の基本対称式と累乗の和：2 ∑_{i < j} gᵢ gⱼ = (∑ gᵢ)² - ∑ gᵢ²。 -/
theorem two_mul_esymm_two {R ι : Type*} [CommRing R] [Fintype ι] (g : ι → R) :
    2 * ∑ I ∈ powersetCard 2 univ, ∏ i ∈ I, g i = (∑ i, g i) ^ 2 - ∑ i, g i ^ 2 := by
  classical
  have h₁ := congrArg (MvPolynomial.aeval g) (MvPolynomial.mul_esymm_eq_sum ι ℤ 1)
  have h₂ := congrArg (MvPolynomial.aeval g) (MvPolynomial.mul_esymm_eq_sum ι ℤ 2)
  simp [MvPolynomial.esymm, MvPolynomial.psum, sum_filter, Nat.antidiagonal_succ] at h₁ h₂
  linear_combination h₂ + (∑ i, g i) * h₁

/-- 3 次の基本対称式と累乗の和：
6 ∑_{i < j < k} gᵢ gⱼ gₖ = (∑ gᵢ)³ - 3 (∑ gᵢ) (∑ gᵢ²) + 2 ∑ gᵢ³。 -/
theorem six_mul_esymm_three {R ι : Type*} [CommRing R] [Fintype ι] (g : ι → R) :
    6 * ∑ I ∈ powersetCard 3 univ, ∏ i ∈ I, g i =
      (∑ i, g i) ^ 3 - 3 * (∑ i, g i) * ∑ i, g i ^ 2 + 2 * ∑ i, g i ^ 3 := by
  classical
  have h₁ := congrArg (MvPolynomial.aeval g) (MvPolynomial.mul_esymm_eq_sum ι ℤ 1)
  have h₂ := two_mul_esymm_two g
  have h₃ := congrArg (MvPolynomial.aeval g) (MvPolynomial.mul_esymm_eq_sum ι ℤ 3)
  simp [MvPolynomial.esymm, MvPolynomial.psum, sum_filter, Nat.antidiagonal_succ] at h₁ h₃
  linear_combination 2 * h₃ + (∑ i, g i) * h₂ - 2 * (∑ i, g i ^ 2) * h₁

/-- コインの母関数の和は 6F（どの数も 6 面に書かれている）。 -/
theorem sum_coinPoly : ∑ i, coinPoly i = 6 * F := by
  simp [coinPoly, coin, F, Fin.sum_univ_succ]
  ring

/-- コインの母関数の 2 乗の和は 7G + F²。 -/
theorem sum_coinPoly_sq : ∑ i, coinPoly i ^ 2 = 7 * G + F ^ 2 := by
  have hG : G = T (-1) ^ 2 + T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2 + T 3 ^ 2 := by
    simp only [G, T_pow]; rfl
  rw [hG]
  simp [coinPoly, coin, F, Fin.sum_univ_succ, -T_pow]
  ring

/-- コインの母関数の 3 乗の和は 9K + 3FG。 -/
theorem sum_coinPoly_cube : ∑ i, coinPoly i ^ 3 = 9 * K + 3 * F * G := by
  have hG : G = T (-1) ^ 2 + T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2 + T 3 ^ 2 := by
    simp only [G, T_pow]; rfl
  have hK : K = T (-1) ^ 3 + T 0 ^ 3 + T 1 ^ 3 + T 2 ^ 3 + T 3 ^ 3 := by
    simp only [K, T_pow]; rfl
  rw [hG, hK]
  simp [coinPoly, coin, F, Fin.sum_univ_succ, -T_pow]
  ring

/-- F² の展開。 -/
theorem F_sq : F ^ 2 = T (-2) + (2 : ℤ) • T (-1) + (3 : ℤ) • T 0 + (4 : ℤ) • T 1 + (5 : ℤ) • T 2 +
    (4 : ℤ) • T 3 + (3 : ℤ) • T 4 + (2 : ℤ) • T 5 + T 6 := by
  rw [sq]
  simp only [F, mul_add, add_mul, ← T_add]
  norm_num only
  module

/-- F³ の展開。 -/
theorem F_cube : F ^ 3 = T (-3) + (3 : ℤ) • T (-2) + (6 : ℤ) • T (-1) + (10 : ℤ) • T 0 +
    (15 : ℤ) • T 1 + (18 : ℤ) • T 2 + (19 : ℤ) • T 3 + (18 : ℤ) • T 4 + (15 : ℤ) • T 5 +
    (10 : ℤ) • T 6 + (6 : ℤ) • T 7 + (3 : ℤ) • T 8 + T 9 := by
  rw [pow_succ, F_sq]
  simp only [F, mul_add, add_mul, smul_mul_assoc, ← T_add]
  norm_num only
  module

/-- FG の展開。 -/
theorem F_mul_G : F * G = T (-3) + T (-2) + (2 : ℤ) • T (-1) + (2 : ℤ) • T 0 + (3 : ℤ) • T 1 +
    (2 : ℤ) • T 2 + (3 : ℤ) • T 3 + (2 : ℤ) • T 4 + (3 : ℤ) • T 5 + (2 : ℤ) • T 6 +
    (2 : ℤ) • T 7 + T 8 + T 9 := by
  simp only [F, G, mul_add, add_mul, ← T_add]
  norm_num only
  module

/-- n = 2 のとき，s = k となる結果の個数の 2 倍は 35F² - 7G の xᵏ の係数。 -/
theorem two_mul_card_event (k : ℤ) :
    2 * (#{ω ∈ outcomes 2 | s ω = k} : ℤ) = ((35 : ℤ) • F ^ 2 - (7 : ℤ) • G).coeff k := by
  have h : (2 : ℤ) • ∑ I ∈ powersetCard 2 univ, ∏ i ∈ I, coinPoly i =
      (35 : ℤ) • F ^ 2 - (7 : ℤ) • G := by
    have := two_mul_esymm_two coinPoly
    rw [sum_coinPoly, sum_coinPoly_sq] at this
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination this
  rw [card_event_eq_coeff, ← h, AddMonoidAlgebra.coeff_smul]
  rfl

/-- n = 3 のとき，s = k となる結果の個数の 6 倍は 198F³ - 120FG + 18K の xᵏ の係数。 -/
theorem six_mul_card_event (k : ℤ) :
    6 * (#{ω ∈ outcomes 3 | s ω = k} : ℤ) =
      ((198 : ℤ) • F ^ 3 - (120 : ℤ) • (F * G) + (18 : ℤ) • K).coeff k := by
  have h : (6 : ℤ) • ∑ I ∈ powersetCard 3 univ, ∏ i ∈ I, coinPoly i =
      (198 : ℤ) • F ^ 3 - (120 : ℤ) • (F * G) + (18 : ℤ) • K := by
    have := six_mul_esymm_three coinPoly
    rw [sum_coinPoly, sum_coinPoly_sq, sum_coinPoly_cube] at this
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination this
  rw [card_event_eq_coeff, ← h, AddMonoidAlgebra.coeff_smul]
  rfl

/-- (1) 別解（母関数）：n = 2 のとき，s = 6 となる確率は 1/30。 -/
theorem part1 : prob 2 6 = 1 / 30 := by
  have h := two_mul_card_event 6
  have hc : ((35 : ℤ) • F ^ 2 - (7 : ℤ) • G).coeff 6 = 28 := by
    rw [F_sq, G]
    simp [T_apply, -T_zero, -zsmul_eq_mul]
  rw [hc] at h
  have h' : #{ω ∈ outcomes 2 | s ω = 6} = 14 := by omega
  rw [prob, h', card_outcomes_two]
  norm_num

/-- (2) 別解（母関数）：n = 2 のとき，s = 0 となる確率は 7/60。 -/
theorem part2 : prob 2 0 = 7 / 60 := by
  have h := two_mul_card_event 0
  have hc : ((35 : ℤ) • F ^ 2 - (7 : ℤ) • G).coeff 0 = 98 := by
    rw [F_sq, G]
    simp [T_apply, -T_zero, -zsmul_eq_mul]
  rw [hc] at h
  have h' : #{ω ∈ outcomes 2 | s ω = 0} = 49 := by omega
  rw [prob, h', card_outcomes_two]
  norm_num

/-- (3) 別解（母関数）：n = 3 のとき，s = -1 となる確率は 79/1820。 -/
theorem part3 : prob 3 (-1) = 79 / 1820 := by
  have h := six_mul_card_event (-1)
  have hc : ((198 : ℤ) • F ^ 3 - (120 : ℤ) • (F * G) + (18 : ℤ) • K).coeff (-1) = 948 := by
    rw [F_cube, F_mul_G, K]
    simp [T_apply, -T_zero, -zsmul_eq_mul]
  rw [hc] at h
  have h' : #{ω ∈ outcomes 3 | s ω = -1} = 158 := by omega
  rw [prob, h', card_outcomes_three]
  norm_num

/-- (4) 別解（母関数）：n = 3 のとき，s = 3 となる確率は 57/364。 -/
theorem part4 : prob 3 3 = 57 / 364 := by
  have h := six_mul_card_event 3
  have hc : ((198 : ℤ) • F ^ 3 - (120 : ℤ) • (F * G) + (18 : ℤ) • K).coeff 3 = 3420 := by
    rw [F_cube, F_mul_G, K]
    simp [T_apply, -T_zero, -zsmul_eq_mul]
  rw [hc] at h
  have h' : #{ω ∈ outcomes 3 | s ω = 3} = 570 := by omega
  rw [prob, h', card_outcomes_three]
  norm_num

end Alt.GeneratingFunction

end NyushiMath.TUS.Y2025.SciCommon.Problem03
