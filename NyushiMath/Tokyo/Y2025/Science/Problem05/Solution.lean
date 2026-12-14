module

public import Mathlib

/-!
# 東京大学 2025年度入試 理科 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Science/Problem05/README.md)

札の並びは左から順に数字を並べたリストで表す。
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Science.Problem05

/-- 操作 (T_i)：左から i 番目の札の数字が (i + 1) 番目より大きければ入れかえる。 -/
def T : ℕ → List ℕ → List ℕ
  | 1, x :: y :: l => if x > y then y :: x :: l else x :: y :: l
  | i + 2, x :: l => x :: T (i + 1) l
  | _, l => l

/-- (T_1), (T_2), …, (T_{n-1}) を順に行い，続けて (T_{n-1}), …, (T_2), (T_1) を順に行う。 -/
def operate (n : ℕ) (l : List ℕ) : List ℕ :=
  let forward := List.range' 1 (n - 1)
  forward.reverse.foldl (fun l i ↦ T i l) (forward.foldl (fun l i ↦ T i l) l)

/-- 最初の並び A は 1, …, n の並べかえであり，操作の後に 1, 2, …, n と小さい順に並ぶ。 -/
def Sorts (n : ℕ) (A : List ℕ) : Prop :=
  A.Perm (List.range' 1 n) ∧ operate n A = List.range' 1 n

/-- 最初の状態としてありうる並び方の総数 c_n。 -/
noncomputable def c (n : ℕ) : ℕ := {A | Sorts n A}.ncard

/-! ### 操作の再帰的な書き直し -/

/-- (T_1) は先頭2枚を小さい順に並べる。 -/
theorem T_one (x y : ℕ) (l : List ℕ) : T 1 (x :: y :: l) = min x y :: max x y :: l := by
  simp only [T]
  split_ifs with h
  · rw [min_eq_right h.le, max_eq_left h.le]
  · rw [min_eq_left (not_lt.1 h), max_eq_right (not_lt.1 h)]

/-- 札が1枚なら (T_1) は何もしない。 -/
theorem T_one_singleton (x : ℕ) : T 1 [x] = [x] := rfl

/-- (T_{i+1}) は先頭の札を動かさず，残りに (T_i) を行う。 -/
theorem T_succ_succ (i x : ℕ) (l : List ℕ) : T (i + 2) (x :: l) = x :: T (i + 1) l := rfl

/-- (T_1) は札の並べかえ。 -/
theorem T_one_perm (l : List ℕ) : (T 1 l).Perm l := by
  match l with
  | [] => exact List.Perm.refl _
  | [x] => exact List.Perm.refl _
  | x :: y :: l =>
    simp only [T]
    split_ifs
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _

/-- 前進パス (T_1), …, (T_{n-1})：最大値を右へ運ぶ。 -/
def fwd : List ℕ → List ℕ
  | x :: y :: l => min x y :: fwd (max x y :: l)
  | l => l

/-- 前進パスの漸化式：先頭2枚の小さい方を残し，大きい方を右へ運ぶ。 -/
theorem fwd_cons_cons (x y : ℕ) (l : List ℕ) :
    fwd (x :: y :: l) = min x y :: fwd (max x y :: l) := by
  rw [fwd]

/-- 空の並びに前進パスを行っても空のまま。 -/
theorem fwd_nil : fwd [] = [] := by simp [fwd]

/-- 1枚の並びに前進パスを行っても変わらない。 -/
theorem fwd_singleton (x : ℕ) : fwd [x] = [x] := by simp [fwd]

/-- 後退パス (T_{n-1}), …, (T_1)：最小値を左へ運ぶ。 -/
def bwd : List ℕ → List ℕ
  | [] => []
  | z :: m => T 1 (z :: bwd m)

/-- 添字を1ずらした操作列は先頭の札を動かさない。 -/
theorem foldl_shift (is : List ℕ) (his : ∀ i ∈ is, 1 ≤ i) (x : ℕ) (l : List ℕ) :
    (is.map (· + 1)).foldl (fun l i ↦ T i l) (x :: l) = x :: is.foldl (fun l i ↦ T i l) l := by
  induction is generalizing l with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by have := his i (by simp); omega⟩
    simp only [List.map_cons, List.foldl_cons]
    rw [T_succ_succ, ih (fun i hi ↦ his i (by simp [hi]))]

/-- (T_1), …, (T_k) を k + 1 枚に行うと前進パスになる。 -/
theorem foldl_fwd (k : ℕ) (l : List ℕ) (hl : l.length = k + 1) :
    (List.range' 1 k).foldl (fun l i ↦ T i l) l = fwd l := by
  induction k generalizing l with
  | zero =>
    match l, hl with
    | [x], _ => rw [fwd_singleton]; rfl
  | succ k ih =>
    match l, hl with
    | x :: y :: r, hl =>
      rw [List.range'_succ, List.foldl_cons, T_one,
        List.range'_succ_left (s := 1), foldl_shift _ (fun _ ↦ List.left_le_of_mem_range'),
        ih _ (by simp at hl ⊢; omega), fwd_cons_cons]

/-- (T_k), …, (T_1) を k + 1 枚に行うと後退パスになる。 -/
theorem foldl_bwd (k : ℕ) (l : List ℕ) (hl : l.length = k + 1) :
    (List.range' 1 k).reverse.foldl (fun l i ↦ T i l) l = bwd l := by
  induction k generalizing l with
  | zero =>
    match l, hl with
    | [x], _ => rfl
  | succ k ih =>
    match l, hl with
    | z :: m, hl =>
      rw [List.range'_succ, List.reverse_cons, List.foldl_append,
        List.range'_succ_left (s := 1), ← List.map_reverse,
        foldl_shift _ (fun _ hi ↦ List.left_le_of_mem_range' (List.mem_reverse.1 hi)),
        ih _ (by simp at hl ⊢; omega)]
      rfl

/-- 前進パスは札の並べかえ。 -/
theorem fwd_perm (l : List ℕ) : (fwd l).Perm l := by
  induction l using fwd.induct with
  | case1 x y l ih =>
    rw [fwd]
    refine (List.Perm.cons _ ih).trans ?_
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact List.Perm.swap _ _ _
  | case2 l h =>
    rw [fwd]
    · intro x y l' hl
      exact h x y l' hl

/-- 後退パスは札の並べかえ。 -/
theorem bwd_perm (l : List ℕ) : (bwd l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons z m ih => exact (T_one_perm _).trans (ih.cons z)

/-- 操作は前進パスと後退パスの合成。 -/
theorem operate_eq (A : List ℕ) : operate A.length A = bwd (fwd A) := by
  unfold operate
  match A with
  | [] => simp [fwd_nil, bwd]
  | x :: m =>
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [foldl_fwd _ _ rfl, foldl_bwd _ _ (by rw [(fwd_perm _).length_eq]; rfl)]

/-- 後退パスの結果の先頭は最小値。 -/
theorem bwd_head_le (l : List ℕ) (w : ℕ) (W : List ℕ) (h : bwd l = w :: W) : ∀ z ∈ W, w ≤ z := by
  induction l generalizing w W with
  | nil => simp [bwd] at h
  | cons z m ih =>
    rw [bwd] at h
    match hm : bwd m with
    | [] =>
      rw [hm, T_one_singleton] at h
      simp_all
    | w' :: W' =>
      rw [hm, T_one] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact min_le_max
      · exact (min_le_right _ _).trans (ih w' W' hm u hu)

/-! ### 整列される並びの特徴付け -/

/-- 並び A が前進パスと後退パスで小さい順に整列される。 -/
def Good (A : List ℕ) : Prop := (bwd (fwd A)).Pairwise (· < ·)

instance : DecidablePred Good := fun A ↦ by unfold Good; infer_instance

/-- l の中に m より小さい数は高々1個。 -/
def FewSmaller (m : ℕ) (l : List ℕ) : Prop := ∀ z₁ ∈ l, ∀ z₂ ∈ l, z₁ < m → z₂ < m → z₁ = z₂

/-- 空の並びは整列される。 -/
theorem good_nil : Good [] := by simp [Good, fwd_nil, bwd]

/-- 1枚の並びは整列される。 -/
theorem good_singleton (x : ℕ) : Good [x] := by simp [Good, fwd_singleton, bwd, T_one_singleton]

/-- 先頭の札 m と，最小値 w が先頭にある並び w :: W' に (T_1) を行った結果が整列されている条件。 -/
theorem pairwise_T_one_iff (m w : ℕ) (W' : List ℕ) (hwW : ∀ z ∈ W', w ≤ z) (hmw : m ≠ w) :
    (T 1 (m :: w :: W')).Pairwise (· < ·) ↔
      (w :: W').Pairwise (· < ·) ∧ (m < w ∨ ∀ z ∈ W', m < z) := by
  rw [T_one]
  simp only [List.pairwise_cons]
  rcases lt_or_gt_of_ne hmw with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor
    · rintro ⟨_, hw, hW'⟩
      exact ⟨⟨hw, hW'⟩, Or.inl h⟩
    · rintro ⟨⟨hw, hW'⟩, _⟩
      refine ⟨fun z hz ↦ ?_, hw, hW'⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h
      · exact h.trans_le (hwW z hz)
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor
    · rintro ⟨hwz, hmz, hW'⟩
      exact ⟨⟨fun z hz ↦ hwz z (List.mem_cons_of_mem _ hz), hW'⟩, Or.inr hmz⟩
    · rintro ⟨⟨hwz, hW'⟩, hor⟩
      refine ⟨fun z hz ↦ ?_, hor.resolve_left (not_lt.2 h.le), hW'⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h
      · exact hwz z hz

/-- w :: W' が M :: l の並べかえで w がその最小値，m < M のとき，
「m < w または W' の要素はすべて m より大きい」⟺「l の中に m より小さい数は高々1個」。 -/
theorem few_iff (m M w : ℕ) (l W' : List ℕ) (hperm : (w :: W').Perm (M :: l))
    (hnd : (w :: W').Nodup) (hwW : ∀ z ∈ W', w ≤ z) (hmM : m < M) (hmw : m ≠ w)
    (hmW' : m ∉ W') :
    (m < w ∨ ∀ z ∈ W', m < z) ↔ FewSmaller m l := by
  have hwW' : w ∉ W' := (List.nodup_cons.1 hnd).1
  -- l の要素は w :: W' の要素，m より小さい w :: W' の要素は l の要素。
  have hl : ∀ z ∈ l, z = w ∨ z ∈ W' := fun z hz ↦
    List.mem_cons.1 (hperm.mem_iff.2 (List.mem_cons_of_mem _ hz))
  have hmem : ∀ z ∈ w :: W', z < m → z ∈ l := by
    intro z hz hzm
    rcases List.mem_cons.1 (hperm.mem_iff.1 hz) with rfl | h
    · exact absurd hzm (not_lt.2 hmM.le)
    · exact h
  constructor
  · rintro (h | h) z₁ h₁ z₂ h₂ hz₁ hz₂
    · -- m < w なら l の中に m より小さい数はない。
      rcases hl z₁ h₁ with rfl | h'
      · exact absurd hz₁ (not_lt.2 h.le)
      · exact absurd hz₁ (not_lt.2 (h.le.trans (hwW _ h')))
    · -- W' の要素がすべて m より大きいなら，m より小さいのは w だけ。
      have key : ∀ z ∈ l, z < m → z = w := fun z hz hzm ↦
        (hl z hz).resolve_right fun h' ↦ absurd (h z h') (not_lt.2 hzm.le)
      rw [key z₁ h₁ hz₁, key z₂ h₂ hz₂]
  · intro hfew
    by_contra! h
    obtain ⟨hwm, z, hz, hzm⟩ := h
    have hwm' : w < m := lt_of_le_of_ne hwm (Ne.symm hmw)
    have hzm' : z < m := lt_of_le_of_ne hzm fun e ↦ hmW' (e ▸ hz)
    have := hfew z (hmem z (List.mem_cons_of_mem _ hz) hzm') w
      (hmem w List.mem_cons_self hwm') hzm' hwm'
    exact hwW' (this ▸ hz)

/-- 鍵となる補題：x :: y :: l が整列される ⟺ max(x, y) :: l が整列され，
かつ l の中に min(x, y) より小さい数は高々1個。 -/
theorem good_cons_cons (x y : ℕ) (l : List ℕ) (hnd : (x :: y :: l).Nodup) :
    Good (x :: y :: l) ↔ Good (max x y :: l) ∧ FewSmaller (min x y) l := by
  set m := min x y
  set M := max x y
  have hxy : x ≠ y := fun e ↦ (List.nodup_cons.1 hnd).1 (by rw [e]; exact List.mem_cons_self)
  have hmM : m < M := by
    rcases lt_or_gt_of_ne hxy with h | h
    · simp [m, M, h.le, h]
    · simp [m, M, h.le, h]
  have hperm : (x :: y :: l).Perm (m :: M :: l) := by
    rcases le_total x y with h | h
    · simp [m, M, h]
    · rw [show m = y by simp [m, h], show M = x by simp [M, h]]
      exact List.Perm.swap _ _ _
  have hnd' : (m :: M :: l).Nodup := hperm.nodup_iff.1 hnd
  have hm : m ∉ M :: l := (List.nodup_cons.1 hnd').1
  -- W = bwd (fwd (M :: l)) = w :: W'，w は M :: l の最小値。
  have hWperm : (bwd (fwd (M :: l))).Perm (M :: l) := (bwd_perm _).trans (fwd_perm _)
  obtain ⟨w, W', hW⟩ : ∃ w W', bwd (fwd (M :: l)) = w :: W' := by
    match h : bwd (fwd (M :: l)) with
    | [] => rw [h] at hWperm; exact absurd hWperm.length_eq (by simp)
    | w :: W' => exact ⟨w, W', rfl⟩
  rw [hW] at hWperm
  have hwW := bwd_head_le _ w W' hW
  have hmw : m ≠ w := fun h ↦ hm (hWperm.mem_iff.1 (h ▸ List.mem_cons_self))
  have hmW' : m ∉ W' := fun h ↦ hm (hWperm.mem_iff.1 (List.mem_cons_of_mem _ h))
  unfold Good
  rw [fwd_cons_cons, bwd, hW, pairwise_T_one_iff m w W' hwW hmw,
    few_iff m M w l W' hWperm (hWperm.nodup_iff.2 (List.nodup_cons.1 hnd').2) hwW hmM hmw hmW']

/-- l の中に min(x, y) より小さい数が高々1個なら，x :: y :: l と max(x, y) :: l の整列可能性は同じ。 -/
theorem good_iff_of_few (x y : ℕ) (l : List ℕ) (hnd : (x :: y :: l).Nodup)
    (hfew : FewSmaller (min x y) l) : Good (x :: y :: l) ↔ Good (max x y :: l) := by
  rw [good_cons_cons x y l hnd]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hfew⟩⟩

/-- 先頭に全体の最小値を付け加えても整列可能性は変わらない。 -/
theorem good_cons_min (a : ℕ) (B : List ℕ) (hnd : (a :: B).Nodup) (ha : ∀ z ∈ B, a < z) :
    Good (a :: B) ↔ Good B := by
  match B with
  | [] => exact ⟨fun _ ↦ good_nil, fun _ ↦ good_singleton a⟩
  | y :: l =>
    have hay : a < y := ha y List.mem_cons_self
    rw [good_iff_of_few a y l hnd, max_eq_right hay.le]
    rw [min_eq_left hay.le]
    intro z₁ h₁ _ _ hz₁ _
    exact absurd (ha z₁ (List.mem_cons_of_mem _ h₁)) (not_lt.2 hz₁.le)

/-- 2番目に全体の最小値を挿入しても整列可能性は変わらない。 -/
theorem good_ins_min (a x : ℕ) (l : List ℕ) (hnd : (x :: a :: l).Nodup)
    (ha : ∀ z ∈ x :: l, a < z) : Good (x :: a :: l) ↔ Good (x :: l) := by
  have hax : a < x := ha x List.mem_cons_self
  rw [good_iff_of_few x a l hnd, max_eq_left hax.le]
  rw [min_eq_right hax.le]
  intro z₁ h₁ _ _ hz₁ _
  exact absurd (ha z₁ (List.mem_cons_of_mem _ h₁)) (not_lt.2 hz₁.le)

/-! ### 一般の有限集合の並べかえの数え上げ -/

/-- A は有限集合 s の要素をちょうど1回ずつ並べたもの。 -/
def IsArrangement (s : Finset ℕ) (A : List ℕ) : Prop := A.Nodup ∧ ∀ a, a ∈ A ↔ a ∈ s

/-- a :: B が s の並べかえ ⟺ a ∈ s かつ B が s ∖ {a} の並べかえ。 -/
theorem isArrangement_cons (s : Finset ℕ) (a : ℕ) (B : List ℕ) :
    IsArrangement s (a :: B) ↔ a ∈ s ∧ IsArrangement (s.erase a) B := by
  constructor
  · rintro ⟨hnd, hmem⟩
    obtain ⟨haB, hB⟩ := List.nodup_cons.1 hnd
    refine ⟨(hmem a).1 List.mem_cons_self, hB, fun b ↦ ?_⟩
    rw [Finset.mem_erase, ← hmem b, List.mem_cons]
    constructor
    · intro hb
      exact ⟨fun e ↦ haB (e ▸ hb), Or.inr hb⟩
    · rintro ⟨hne, rfl | hb⟩
      · exact absurd rfl hne
      · exact hb
  · rintro ⟨ha, hB, hmem⟩
    refine ⟨List.nodup_cons.2 ⟨fun h ↦ ?_, hB⟩, fun b ↦ ?_⟩
    · exact (Finset.mem_erase.1 ((hmem a).1 h)).1 rfl
    · rw [List.mem_cons, hmem b, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hb⟩)
        · exact ha
        · exact hb
      · intro hb
        by_cases e : b = a
        · exact Or.inl e
        · exact Or.inr ⟨e, hb⟩

/-- 並べかえであることは，リストの並べかえで不変。 -/
theorem isArrangement_perm (s : Finset ℕ) {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    IsArrangement s l₁ ↔ IsArrangement s l₂ := by
  unfold IsArrangement
  rw [h.nodup_iff]
  simp only [h.mem_iff]

/-- x :: a :: l が s の並べかえ ⟺ a ∈ s かつ x :: l が s ∖ {a} の並べかえ。 -/
theorem isArrangement_ins (s : Finset ℕ) (a x : ℕ) (l : List ℕ) :
    IsArrangement s (x :: a :: l) ↔ a ∈ s ∧ IsArrangement (s.erase a) (x :: l) := by
  rw [isArrangement_perm s (List.Perm.swap a x l), isArrangement_cons]

/-- 空の並びが s の並べかえ ⟺ s は空。 -/
theorem isArrangement_nil (s : Finset ℕ) : IsArrangement s [] ↔ s = ∅ := by
  simp [IsArrangement, Finset.eq_empty_iff_forall_notMem]

/-- 空集合の並べかえは空の並びに限る。 -/
theorem eq_nil_of_isArrangement_empty (A : List ℕ) (h : IsArrangement ∅ A) : A = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun a ha ↦ by simpa using (h.2 a).1 ha

/-- 空でない集合の並べかえは空でない。 -/
theorem ne_nil_of_isArrangement (s : Finset ℕ) (hs : s.Nonempty) (A : List ℕ)
    (h : IsArrangement s A) : A ≠ [] := by
  rintro rfl
  rw [isArrangement_nil] at h
  exact hs.ne_empty h

/-- s の並べかえのうち整列されるもの全体。 -/
noncomputable def P (s : Finset ℕ) : Finset (List ℕ) := s.toList.permutations.toFinset.filter Good

/-- P(s) に属する ⟺ s の並べかえで整列されるもの。 -/
theorem mem_P (s : Finset ℕ) (A : List ℕ) : A ∈ P s ↔ IsArrangement s A ∧ Good A := by
  simp only [P, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨h, hg⟩
    exact ⟨⟨h.nodup_iff.2 s.nodup_toList, fun a ↦ by rw [h.mem_iff, Finset.mem_toList]⟩, hg⟩
  · rintro ⟨⟨hnd, hmem⟩, hg⟩
    refine ⟨(List.perm_ext_iff_of_nodup hnd s.nodup_toList).2 fun a ↦ ?_, hg⟩
    rw [hmem, Finset.mem_toList]

/-- 整列される並べかえの個数 g(s)。 -/
noncomputable def g (s : Finset ℕ) : ℕ := (P s).card

/-- 2番目に a を挿入する。 -/
def ins (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | x :: l => x :: a :: l

/-- 2番目への挿入は単射。 -/
theorem ins_injective (a : ℕ) : Function.Injective (ins a) := by
  intro l₁ l₂ h
  match l₁, l₂, h with
  | [], [], _ => rfl
  | x :: l, y :: l', h =>
    simp only [ins, List.cons.injEq, true_and] at h
    rw [h.1, h.2]

/-- 先頭が最小値 a のもの ⟷ s ∖ {a} の整列される並べかえ。 -/
theorem filter_head_min (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) (hmin : ∀ z ∈ s, z ≠ a → a < z) :
    (P s).filter (fun A ↦ A.head? = some a) =
      (P (s.erase a)).map ⟨(a :: ·), List.cons_injective⟩ := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_map, mem_P, Function.Embedding.coeFn_mk]
  have hlt : ∀ B, IsArrangement (s.erase a) B → ∀ z ∈ B, a < z := fun B hB z hz ↦ by
    obtain ⟨hne, hz⟩ := Finset.mem_erase.1 ((hB.2 z).1 hz)
    exact hmin z hz hne
  constructor
  · rintro ⟨⟨hA, hg⟩, hh⟩
    match A, hh with
    | _ :: B, rfl =>
      have hB := ((isArrangement_cons s _ B).1 hA).2
      exact ⟨B, ⟨hB, (good_cons_min _ B hA.1 (hlt B hB)).1 hg⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hg⟩, rfl⟩
    have hA := (isArrangement_cons s a B).2 ⟨ha, hB⟩
    exact ⟨⟨hA, (good_cons_min a B hA.1 (hlt B hB)).2 hg⟩, rfl⟩

/-- 2番目が最小値 a のもの ⟷ s ∖ {a} の整列される並べかえ。 -/
theorem filter_second_min (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) (hmin : ∀ z ∈ s, z ≠ a → a < z)
    (hs : (s.erase a).Nonempty) :
    (P s).filter (fun A ↦ A.tail.head? = some a) = (P (s.erase a)).image (ins a) := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_image, mem_P]
  have hlt : ∀ B, IsArrangement (s.erase a) B → ∀ z ∈ B, a < z := fun B hB z hz ↦ by
    obtain ⟨hne, hz⟩ := Finset.mem_erase.1 ((hB.2 z).1 hz)
    exact hmin z hz hne
  constructor
  · rintro ⟨⟨hA, hg⟩, hh⟩
    match A, hh with
    | x :: _ :: l, rfl =>
      have hB := ((isArrangement_ins s _ x l).1 hA).2
      exact ⟨x :: l, ⟨hB, (good_ins_min _ x l hA.1 (hlt _ hB)).1 hg⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hg⟩, rfl⟩
    match B, ne_nil_of_isArrangement _ hs B hB with
    | x :: l, _ =>
      have hA := (isArrangement_ins s a x l).2 ⟨ha, hB⟩
      exact ⟨⟨hA, (good_ins_min a x l hA.1 (hlt _ hB)).2 hg⟩, rfl⟩

/-- 整列される並べかえの先頭と2番目は異なる。 -/
theorem head_ne_second (s : Finset ℕ) :
    ∀ A ∈ P s, ∀ a, A.head? = some a → A.tail.head? = some a → False := by
  intro A hA a h h'
  rcases A with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp at h
  · simp at h'
  · simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at h h'
    have := List.nodup_cons.1 ((mem_P s _).1 hA).1.1
    apply this.1
    rw [h, ← h']
    exact List.mem_cons_self

section SecondSmallest

/-! s の最小値を m₁，2番目に小さい値を m₂ とする。 -/

variable (s : Finset ℕ) (m₁ m₂ : ℕ) (h₁ : m₁ ∈ s) (h₂ : m₂ ∈ s) (h₁₂ : m₁ ≠ m₂)
  (hmin₁ : ∀ z ∈ s, z ≠ m₁ → m₁ < z) (hmin₂ : ∀ z ∈ s, z ≠ m₁ → z ≠ m₂ → m₂ < z)

include h₁ h₂ h₁₂ hmin₁ hmin₂

omit h₁ h₂ h₁₂ hmin₁ in
/-- s の部分列 l の中で m₂ より小さい数は m₁ だけ。 -/
theorem few_m₂ (l : List ℕ) (hl : ∀ z ∈ l, z ∈ s) : FewSmaller m₂ l := by
  have key : ∀ z ∈ l, z < m₂ → z = m₁ := by
    intro z hz hzm
    by_contra hne
    by_cases e : z = m₂
    · exact absurd e hzm.ne
    · exact absurd (hmin₂ z (hl z hz) hne e) (not_lt.2 hzm.le)
  intro z₁ h₁' z₂ h₂' hz₁ hz₂
  rw [key z₁ h₁' hz₁, key z₂ h₂' hz₂]

omit hmin₁ in
/-- 先頭が m₂ で2番目が m₁ でないもの ⟷ s ∖ {m₂} の整列される並べかえで先頭が m₁ でないもの。 -/
theorem filter_head_second :
    (P s).filter (fun A ↦ A.head? = some m₂ ∧ A.tail.head? ≠ some m₁) =
      ((P (s.erase m₂)).filter (fun B ↦ B.head? ≠ some m₁)).map
        ⟨(m₂ :: ·), List.cons_injective⟩ := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_map, mem_P, Function.Embedding.coeFn_mk]
  have hne : (s.erase m₂).Nonempty := ⟨m₁, Finset.mem_erase.2 ⟨h₁₂, h₁⟩⟩
  -- y ≠ m₁ なら min(m₂, y) = m₂, max(m₂, y) = y。
  have hgood : ∀ y l, IsArrangement s (m₂ :: y :: l) → y ≠ m₁ →
      (Good (m₂ :: y :: l) ↔ Good (y :: l)) := by
    intro y l hA hy
    have hys : y ∈ s := (hA.2 y).1 (by simp)
    have hy2 : y ≠ m₂ := fun e ↦ by
      have := hA.1; rw [e] at this; simp at this
    have hlt : m₂ < y := hmin₂ y hys hy hy2
    rw [good_iff_of_few _ _ _ hA.1, max_eq_right hlt.le]
    rw [min_eq_left hlt.le]
    exact few_m₂ s m₁ m₂ hmin₂ l fun z hz ↦ (hA.2 z).1 (by simp [hz])
  constructor
  · rintro ⟨⟨hA, hg⟩, hh, hh'⟩
    match A, hh with
    | _ :: B, rfl =>
      have hB := ((isArrangement_cons s _ B).1 hA).2
      match B, ne_nil_of_isArrangement _ hne B hB with
      | y :: l, _ =>
        have hy : y ≠ m₁ := fun e ↦ hh' (by simp [e])
        exact ⟨y :: l, ⟨⟨hB, (hgood y l hA hy).1 hg⟩, by simpa using hy⟩, rfl⟩
  · rintro ⟨B, ⟨⟨hB, hg⟩, hh⟩, rfl⟩
    have hA := (isArrangement_cons s m₂ B).2 ⟨h₂, hB⟩
    match B, ne_nil_of_isArrangement _ hne B hB with
    | y :: l, _ =>
      have hy : y ≠ m₁ := fun e ↦ hh (by simp [e])
      exact ⟨⟨hA, (hgood y l hA hy).2 hg⟩, rfl, by simpa using hy⟩

omit hmin₁ in
/-- 2番目が m₂ で先頭が m₁ でないもの ⟷ s ∖ {m₂} の整列される並べかえで先頭が m₁ でないもの。 -/
theorem filter_second_second :
    (P s).filter (fun A ↦ A.tail.head? = some m₂ ∧ A.head? ≠ some m₁) =
      ((P (s.erase m₂)).filter (fun B ↦ B.head? ≠ some m₁)).image (ins m₂) := by
  ext A
  simp only [Finset.mem_filter, Finset.mem_image, mem_P]
  have hne : (s.erase m₂).Nonempty := ⟨m₁, Finset.mem_erase.2 ⟨h₁₂, h₁⟩⟩
  have hgood : ∀ x l, IsArrangement s (x :: m₂ :: l) → x ≠ m₁ →
      (Good (x :: m₂ :: l) ↔ Good (x :: l)) := by
    intro x l hA hx
    have hxs : x ∈ s := (hA.2 x).1 (by simp)
    have hx2 : x ≠ m₂ := fun e ↦ by
      have := hA.1; rw [e] at this; simp at this
    have hlt : m₂ < x := hmin₂ x hxs hx hx2
    rw [good_iff_of_few _ _ _ hA.1, max_eq_left hlt.le]
    rw [min_eq_right hlt.le]
    exact few_m₂ s m₁ m₂ hmin₂ l fun z hz ↦ (hA.2 z).1 (by simp [hz])
  constructor
  · rintro ⟨⟨hA, hg⟩, hh, hh'⟩
    match A, hh with
    | x :: _ :: l, rfl =>
      have hB := ((isArrangement_ins s _ x l).1 hA).2
      have hx : x ≠ m₁ := fun e ↦ hh' (by simp [e])
      exact ⟨x :: l, ⟨⟨hB, (hgood x l hA hx).1 hg⟩, by simpa using hx⟩, rfl⟩
  · rintro ⟨B, ⟨⟨hB, hg⟩, hh⟩, rfl⟩
    match B, ne_nil_of_isArrangement _ hne B hB with
    | x :: l, _ =>
      have hA := (isArrangement_ins s m₂ x l).2 ⟨h₂, hB⟩
      have hx : x ≠ m₁ := fun e ↦ hh (by simp [e])
      exact ⟨⟨hA, (hgood x l hA hx).2 hg⟩, rfl, by simp [ins, hx]⟩

/-- 整列される並びでは，先頭2枚の小さい方は m₁ か m₂（(1) の一般化）。 -/
theorem cover (x y : ℕ) (l : List ℕ) (hA : IsArrangement s (x :: y :: l))
    (hg : Good (x :: y :: l)) :
    x = m₁ ∨ y = m₁ ∨ (x = m₂ ∧ y ≠ m₁) ∨ (y = m₂ ∧ x ≠ m₁) := by
  by_contra! h
  obtain ⟨hx1, hy1, h3, h4⟩ := h
  have hx2 : x ≠ m₂ := fun e ↦ hy1 (h3 e)
  have hy2 : y ≠ m₂ := fun e ↦ hx1 (h4 e)
  have hfew := ((good_cons_cons x y l hA.1).1 hg).2
  have hmem : ∀ z ∈ s, z ≠ x → z ≠ y → z ∈ l := fun z hz h1 h2 ↦ by
    have := (hA.2 z).2 hz
    simp only [List.mem_cons] at this
    tauto
  have hx : m₂ < x := hmin₂ x ((hA.2 x).1 (by simp)) hx1 hx2
  have hy : m₂ < y := hmin₂ y ((hA.2 y).1 (by simp)) hy1 hy2
  have hm : m₂ < min x y := lt_min hx hy
  have h12 : m₁ < m₂ := hmin₁ m₂ h₂ h₁₂.symm
  exact h₁₂ (hfew m₁ (hmem m₁ h₁ (Ne.symm hx1) (Ne.symm hy1)) m₂
    (hmem m₂ h₂ (Ne.symm hx2) (Ne.symm hy2)) (h12.trans hm) hm)

omit h₂ hmin₂ in
/-- s ∖ {m₂} の整列される並べかえで先頭が m₁ でないものの個数は g(s ∖ {m₂}) - g(s ∖ {m₁, m₂})。 -/
theorem card_filter_head_ne :
    (((P (s.erase m₂)).filter (fun B ↦ B.head? ≠ some m₁)).card : ℤ) =
      g (s.erase m₂) - g ((s.erase m₂).erase m₁) := by
  have h₁' : m₁ ∈ s.erase m₂ := Finset.mem_erase.2 ⟨h₁₂, h₁⟩
  have hmin₁' : ∀ z ∈ s.erase m₂, z ≠ m₁ → m₁ < z :=
    fun z hz ↦ hmin₁ z (Finset.mem_of_mem_erase hz)
  have := Finset.card_filter_add_card_filter_not (s := P (s.erase m₂)) (fun B ↦ B.head? = some m₁)
  rw [filter_head_min _ m₁ h₁' hmin₁', Finset.card_map] at this
  unfold g
  push_cast [← this]
  ring

/-- 整列される並べかえは，先頭2枚に m₁, m₂ がどう現れるかで4通りに分かれる。 -/
theorem P_eq_union :
    P s = (P s).filter (fun A ↦ A.head? = some m₁) ∪ (P s).filter (fun A ↦ A.tail.head? = some m₁) ∪
      (P s).filter (fun A ↦ A.head? = some m₂ ∧ A.tail.head? ≠ some m₁) ∪
      (P s).filter (fun A ↦ A.tail.head? = some m₂ ∧ A.head? ≠ some m₁) := by
  ext A
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hA
    obtain ⟨hA', hg⟩ := (mem_P s A).1 hA
    match A, ne_nil_of_isArrangement s ⟨m₁, h₁⟩ A hA' with
    | [x], _ =>
      have := (hA'.2 m₂).2 h₂
      have := (hA'.2 m₁).2 h₁
      simp_all
    | x :: y :: l, _ =>
      rcases cover s m₁ m₂ h₁ h₂ h₁₂ hmin₁ hmin₂ x y l hA' hg with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        simp_all
  · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

/-- 4通りの部分は互いに交わらないので，個数は和になる。 -/
theorem card_P_eq :
    (P s).card = ((P s).filter (fun A ↦ A.head? = some m₁)).card +
      ((P s).filter (fun A ↦ A.tail.head? = some m₁)).card +
      ((P s).filter (fun A ↦ A.head? = some m₂ ∧ A.tail.head? ≠ some m₁)).card +
      ((P s).filter (fun A ↦ A.tail.head? = some m₂ ∧ A.head? ≠ some m₁)).card := by
  have hd := head_ne_second s
  conv_lhs => rw [P_eq_union s m₁ m₂ h₁ h₂ h₁₂ hmin₁ hmin₂]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact Finset.disjoint_left.2 fun A hA hA' ↦
      hd A (Finset.mem_filter.1 hA).1 m₁ (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hA').2
  · refine Finset.disjoint_left.2 fun A hA hA' ↦ ?_
    obtain ⟨_, h3, h3'⟩ := Finset.mem_filter.1 hA'
    rcases Finset.mem_union.1 hA with hA | hA
    · exact h₁₂ (Option.some.inj ((Finset.mem_filter.1 hA).2.symm.trans h3))
    · exact h3' (Finset.mem_filter.1 hA).2
  · refine Finset.disjoint_left.2 fun A hA hA' ↦ ?_
    obtain ⟨hP, h4, h4'⟩ := Finset.mem_filter.1 hA'
    rcases Finset.mem_union.1 hA with hA | hA
    · rcases Finset.mem_union.1 hA with hA | hA
      · exact h4' (Finset.mem_filter.1 hA).2
      · exact h₁₂ (Option.some.inj ((Finset.mem_filter.1 hA).2.symm.trans h4))
    · exact hd A hP m₂ (Finset.mem_filter.1 hA).2.1 h4

/-- 漸化式 g(s) = 2g(s ∖ {m₁}) + 2(g(s ∖ {m₂}) - g(s ∖ {m₁, m₂}))。 -/
theorem g_rec :
    (g s : ℤ) = 2 * g (s.erase m₁) + 2 * (g (s.erase m₂) - g ((s.erase m₂).erase m₁)) := by
  have hne₁ : (s.erase m₁).Nonempty := ⟨m₂, Finset.mem_erase.2 ⟨h₁₂.symm, h₂⟩⟩
  have hc₁ := congrArg Finset.card (filter_head_min s m₁ h₁ hmin₁)
  have hc₂ := congrArg Finset.card (filter_second_min s m₁ h₁ hmin₁ hne₁)
  have hc₃ := congrArg Finset.card (filter_head_second s m₁ m₂ h₁ h₂ h₁₂ hmin₂)
  have hc₄ := congrArg Finset.card (filter_second_second s m₁ m₂ h₁ h₂ h₁₂ hmin₂)
  rw [Finset.card_map] at hc₁ hc₃
  rw [Finset.card_image_of_injective _ (ins_injective _)] at hc₂ hc₄
  have := card_P_eq s m₁ m₂ h₁ h₂ h₁₂ hmin₁ hmin₂
  rw [hc₁, hc₂, hc₃, hc₄] at this
  have hQ := card_filter_head_ne s m₁ m₂ h₁ h₁₂ hmin₁
  unfold g at hQ ⊢
  rw [this]
  push_cast
  rw [hQ]
  ring

end SecondSmallest

/-- c_n の満たす漸化式に従う数列：h(0) = h(1) = 1, h(k + 2) = 4h(k + 1) - 2h(k)。 -/
def h : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | k + 2 => 4 * h (k + 1) - 2 * h k

/-- g(∅) = 1。 -/
theorem g_empty : g ∅ = 1 := by
  have : P ∅ = {[]} := by
    ext A
    rw [mem_P, Finset.mem_singleton]
    constructor
    · exact fun h ↦ eq_nil_of_isArrangement_empty A h.1
    · rintro rfl
      exact ⟨(isArrangement_nil _).2 rfl, good_nil⟩
  rw [g, this, Finset.card_singleton]

/-- 1点集合では g = 1。 -/
theorem g_singleton (a : ℕ) : g {a} = 1 := by
  have : P {a} = {[a]} := by
    ext A
    rw [mem_P, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, _⟩
      match A, ne_nil_of_isArrangement _ (Finset.singleton_nonempty a) A hA with
      | b :: B, _ =>
        obtain ⟨hb, hB⟩ := (isArrangement_cons _ b B).1 hA
        rw [Finset.mem_singleton] at hb
        subst hb
        rw [Finset.erase_singleton] at hB
        rw [eq_nil_of_isArrangement_empty B hB]
    · rintro rfl
      refine ⟨(isArrangement_cons _ a []).2 ⟨Finset.mem_singleton_self a, ?_⟩, good_singleton a⟩
      rw [Finset.erase_singleton, isArrangement_nil]
  rw [g, this, Finset.card_singleton]

/-- g(s) は s の要素数だけで決まり，h(#s) に等しい。 -/
theorem g_eq_h (k : ℕ) : ∀ s : Finset ℕ, s.card = k → (g s : ℤ) = h k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    match k, ih, hs with
    | 0, _, hs =>
      rw [Finset.card_eq_zero.1 hs, g_empty]; rfl
    | 1, _, hs =>
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
      rw [g_singleton]; rfl
    | k + 2, ih, hs =>
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      set m₁ := s.min' hne
      have h₁ : m₁ ∈ s := s.min'_mem hne
      have hne' : (s.erase m₁).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem h₁]; omega)
      set m₂ := (s.erase m₁).min' hne'
      have h₂' : m₂ ∈ s.erase m₁ := (s.erase m₁).min'_mem hne'
      have h₂ : m₂ ∈ s := Finset.mem_of_mem_erase h₂'
      have h₁₂ : m₁ ≠ m₂ := (Finset.ne_of_mem_erase h₂').symm
      have hmin₁ : ∀ z ∈ s, z ≠ m₁ → m₁ < z := fun z hz hz₁ ↦
        s.min'_lt_of_mem_erase_min' hne (Finset.mem_erase.2 ⟨hz₁, hz⟩)
      have hmin₂ : ∀ z ∈ s, z ≠ m₁ → z ≠ m₂ → m₂ < z := fun z hz hz₁ hz₂ ↦
        (s.erase m₁).min'_lt_of_mem_erase_min' hne'
          (Finset.mem_erase.2 ⟨hz₂, Finset.mem_erase.2 ⟨hz₁, hz⟩⟩)
      rw [g_rec s m₁ m₂ h₁ h₂ h₁₂ hmin₁ hmin₂,
        ih (k + 1) (by omega) _ (by rw [Finset.card_erase_of_mem h₁, hs]; rfl),
        ih (k + 1) (by omega) _ (by rw [Finset.card_erase_of_mem h₂, hs]; rfl),
        ih k (by omega) _ (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h₁₂, h₁⟩),
            Finset.card_erase_of_mem h₂, hs]; rfl)]
      simp only [h]
      ring

/-! ### もとの問題への適用 -/

/-- 1, …, n の並べかえであることは Icc 1 n の並べかえであること。 -/
theorem perm_range'_iff (n : ℕ) (A : List ℕ) :
    A.Perm (List.range' 1 n) ↔ IsArrangement (Finset.Icc 1 n) A := by
  have hr : (List.range' 1 n).Nodup := List.nodup_range' _
  constructor
  · intro h
    refine ⟨h.nodup_iff.2 hr, fun a ↦ ?_⟩
    rw [h.mem_iff, List.mem_range'_1, Finset.mem_Icc]
    omega
  · rintro ⟨hnd, hmem⟩
    refine (List.perm_ext_iff_of_nodup hnd hr).2 fun a ↦ ?_
    rw [hmem, List.mem_range'_1, Finset.mem_Icc]
    omega

/-- 条件 `Sorts n A` ⟺ A は {1, …, n} の並べかえで，前進・後退パスで整列される。 -/
theorem sorts_iff (n : ℕ) (A : List ℕ) :
    Sorts n A ↔ IsArrangement (Finset.Icc 1 n) A ∧ Good A := by
  rw [Sorts, ← perm_range'_iff]
  constructor
  · rintro ⟨hp, hop⟩
    refine ⟨hp, ?_⟩
    rw [Good, ← operate_eq, hp.length_eq, List.length_range', hop]
    exact List.pairwise_lt_range' _
  · rintro ⟨hp, hg⟩
    refine ⟨hp, ?_⟩
    have hlen : A.length = n := by rw [hp.length_eq, List.length_range']
    have hop := operate_eq A
    rw [hlen] at hop
    rw [hop]
    exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba ↦ absurd (hab.trans hba) (lt_irrefl a))
      hg (List.pairwise_lt_range' _) (((bwd_perm _).trans (fwd_perm _)).trans hp)

/-- c_n = g({1, …, n})。 -/
theorem c_eq_g (n : ℕ) : c n = g (Finset.Icc 1 n) := by
  have : {A | Sorts n A} = ↑(P (Finset.Icc 1 n)) := by
    ext A
    simp [sorts_iff, mem_P]
  rw [c, this, Set.ncard_coe_finset, g]

/-- c_n = h(n)。 -/
theorem c_eq_h (n : ℕ) : (c n : ℤ) = h n := by
  rw [c_eq_g, g_eq_h n]
  simp

/-- h(k) ≥ 1 かつ h(k) ≤ h(k + 1)（h(k + 2) = 4h(k + 1) - 2h(k) ≥ 2h(k + 1)）。 -/
theorem one_le_h_and_le_succ (k : ℕ) : 1 ≤ h k ∧ h k ≤ h (k + 1) := by
  induction k with
  | zero => simp [h]
  | succ k ih =>
    have : h (k + 2) = 4 * h (k + 1) - 2 * h k := rfl
    constructor <;> linarith

/-- 操作の後に小さい順に並ぶ最初の並びが存在する：c_n = h(n) ≥ 1。 -/
theorem exists_sorts (n : ℕ) : ∃ A, Sorts n A := by
  have h1 := (one_le_h_and_le_succ n).1
  have hc : c n ≠ 0 := by
    have := c_eq_h n
    omega
  exact Set.nonempty_of_ncard_ne_zero hc

/-- (1) A₁ と A₂ のうち少なくとも一方は2以下。 -/
theorem part1 (n : ℕ) (x y : ℕ) (l : List ℕ) (h : Sorts n (x :: y :: l)) : x ≤ 2 ∨ y ≤ 2 := by
  rw [sorts_iff] at h
  obtain ⟨hA, hg⟩ := h
  have hfew := ((good_cons_cons x y l hA.1).1 hg).2
  have hn : 2 ≤ n := by
    have := Finset.mem_Icc.1 ((hA.2 x).1 (by simp))
    have := Finset.mem_Icc.1 ((hA.2 y).1 (by simp))
    have hxy : x ≠ y := fun e ↦
      (List.nodup_cons.1 hA.1).1 (by rw [e]; exact List.mem_cons_self)
    omega
  by_contra! hxy
  -- 1 と 2 はともに l の中にあり，min(x, y) より小さい。
  have hmem : ∀ z, 1 ≤ z → z ≤ 2 → z ∈ l := by
    intro z hz₁ hz₂
    have := (hA.2 z).2 (Finset.mem_Icc.2 ⟨hz₁, by omega⟩)
    simp only [List.mem_cons] at this
    rcases this with rfl | rfl | h
    · omega
    · omega
    · exact h
  have := hfew 1 (hmem 1 le_rfl (by norm_num)) 2 (hmem 2 (by norm_num) le_rfl)
    (by simp only [lt_min_iff]; omega) (by simp only [lt_min_iff]; omega)
  omega

/-- (2) n ≥ 4 のとき c_n = 4c_{n-1} - 2c_{n-2}。 -/
theorem part2 (n : ℕ) (hn : 4 ≤ n) : (c n : ℤ) = 4 * c (n - 1) - 2 * c (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [c_eq_h, c_eq_h, c_eq_h, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  rfl

end NyushiMath.Tokyo.Y2025.Science.Problem05
