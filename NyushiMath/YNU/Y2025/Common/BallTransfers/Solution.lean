module

public import Mathlib

/-!
# 袋の間で移動する玉（横浜国立大学 2025年度入試 後期 理系 第2問・後期 文系 第3問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Common/BallTransfers/README.md)

2 つの袋を袋 0，袋 1 とし，どの玉がどの袋に入っているかを `s : Ball → Fin 2` で表す。
操作 (*) で取り出した玉の列を `l : List Ball`（先頭が 1 回目）で表し，その確率は各回の
取り出し方の確率（玉が 2 つ入っている袋の玉なら 1/2，そうでなければ 0）の積とする。
繰り返しがちょうど k 回目で終了する確率は，k 回の列 `ω : Fin k → Ball` についての和で表し，
繰り返しを終了したときに事象が起きている確率は，その k = 0, 1, 2, … についての和とする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Common.BallTransfers

open Finset

/-- 玉：黒い玉，白い玉，赤い玉が 1 つずつ。 -/
inductive Ball
  | black
  | white
  | red
  deriving DecidableEq, Fintype

/-- はじめの状態：袋 0 に黒い玉と白い玉，袋 1 に赤い玉が入っている。 -/
def init : Ball → Fin 2
  | .black => 0
  | .white => 0
  | .red => 1

/-- 状態 s で玉 c を取り出す確率：c が玉が 2 つ入っている袋にあれば（袋の中のどちらの玉も
取り出される確率は 1/2），1/2。玉が 1 つの袋からは取り出さないので，そうでなければ 0。 -/
noncomputable def drawProb (s : Ball → Fin 2) (c : Ball) : ℝ :=
  if #{d | s d = s c} = 2 then 1 / 2 else 0

/-- 状態 s で取り出した玉 c を，取り出した袋 s c とは別の袋 1 - s c（袋 0 なら袋 1，袋 1 なら
袋 0）に入れたあとの状態。 -/
def move (s : Ball → Fin 2) (c : Ball) : Ball → Fin 2 :=
  Function.update s c (1 - s c)

/-- 状態 s から操作 (*) を続けて行い，玉を列 l の順に取り出す確率：各回の取り出す確率の積。 -/
noncomputable def pathProb : (Ball → Fin 2) → List Ball → ℝ
  | _, [] => 1
  | s, c :: l => drawProb s c * pathProb (move s c) l

/-- 取り出した玉の列 l（先頭が 1 回目）の時点で終了の条件を満たす：最後の 2 回に同じ色の玉が
連続で取り出されたか，同じ色の玉が通算で m 回取り出された。 -/
def Stops (m : ℕ) (l : List Ball) : Prop :=
  (∃ c, [c, c] <:+ l) ∨ ∃ c, l.count c = m

/-- 列 l の最後の回で繰り返しを終了する：l の時点で初めて終了の条件を満たす。すなわち，l の時点で
条件を満たし，それより前の各時点（最初の j 回（j < l の長さ）の時点）では満たさない。 -/
def EndsAtLast (m : ℕ) (l : List Ball) : Prop :=
  Stops m l ∧ ∀ j < l.length, ¬Stops m (l.take j)

open Classical in
/-- 操作 (*) をちょうど k 回繰り返した時点で繰り返しが終了し，かつ，取り出した玉の列が事象 E を
満たす確率：そのような k 回の列の確率の和。 -/
noncomputable def probEnd (m : ℕ) (E : List Ball → Prop) (k : ℕ) : ℝ :=
  ∑ ω : Fin k → Ball with EndsAtLast m (List.ofFn ω) ∧ E (List.ofFn ω), pathProb init (List.ofFn ω)

/-- 最後に玉 c が取り出される：取り出した玉の列 l の最後が c。 -/
def LastIs (c : Ball) (l : List Ball) : Prop := l.getLast? = some c

/-- どの玉も 2 回連続で袋から取り出されない：取り出した玉の列 l に，同じ玉が 2 回続く部分がない。 -/
def NoRepeat (l : List Ball) : Prop := ∀ c, ¬[c, c] <:+: l

/-! ### 状態と確率の計算 -/

open Fin.NatCast

/-- 玉を列 l₁ ++ l₂ の順に取り出す確率は，l₁ の順に取り出す確率と，そのあとの状態から l₂ の順に
取り出す確率の積。 -/
theorem pathProb_append (s : Ball → Fin 2) (l₁ l₂ : List Ball) :
    pathProb s (l₁ ++ l₂) = pathProb s l₁ * pathProb (l₁.foldl move s) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [pathProb]
  | cons c l ih => simp [pathProb, ih, mul_assoc]

/-- 玉 x，y が同じ袋に入り，残りの玉 z が別の袋に入っているとき，x を取り出す確率は 1/2。 -/
theorem drawProb_eq_half {s : Ball → Fin 2} {x y z : Ball} (hxy : x ≠ y)
    (huniv : ∀ d, d = x ∨ d = y ∨ d = z) (h : s x = s y) (hz : s z ≠ s x) :
    drawProb s x = 1 / 2 := by
  have : ({d | s d = s x} : Finset Ball) = {x, y} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rcases huniv d with rfl | rfl | rfl
    · simp
    · simp [h]
    · refine ⟨fun e ↦ absurd e hz, ?_⟩
      rintro (e | e) <;> subst e
      · exact absurd rfl hz
      · exact absurd h.symm hz
  simp [drawProb, this, card_pair hxy]

/-- 玉 z だけが 1 つの袋に入っているとき，z を取り出す確率は 0。 -/
theorem drawProb_eq_zero {s : Ball → Fin 2} {z : Ball} (h : ∀ d, d ≠ z → s d ≠ s z) :
    drawProb s z = 0 := by
  have : ({d | s d = s z} : Finset Ball) = {z} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun e ↦ by_contra fun hd ↦ h d hd e, fun e ↦ e ▸ rfl⟩
  simp [drawProb, this]

/-- 袋 0，袋 1 の番号について，b ≠ a ならば b = 1 - a。 -/
theorem fin_two_eq_one_sub {a b : Fin 2} (h : b ≠ a) : b = 1 - a := by
  revert a b; decide

/-- はじめの状態で，赤でない玉は袋 0 に入っている。 -/
theorem init_of_ne_red {c : Ball} (hc : c ≠ .red) : init c = 0 := by
  cases c <;> simp_all [init]

/-- 黒と白のうち一方 v 0，赤 v 1，もう一方 v 2 の並び v（v は単射で v 1 = 赤）について，
どの玉も v x，v (x + 1)，v (x + 2) のいずれか。 -/
theorem cycle_cases {v : Fin 3 → Ball} (hv : Function.Injective v) (x : Fin 3) (d : Ball) :
    d = v x ∨ d = v (x + 1) ∨ d = v (x + 2) := by
  obtain ⟨j, rfl⟩ := ((Fintype.bijective_iff_injective_and_card v).2 ⟨hv, rfl⟩).surjective d
  have : j = x ∨ j = x + 1 ∨ j = x + 2 := by revert j x; decide
  rcases this with rfl | rfl | rfl <;> simp

/-- 黒と白のうち一方，赤，もう一方 の順 v 0, v 1, v 2, v 0, … に繰り返して n 回取り出したあと，
直前に取り出した玉 v (n + 2) と次に取り出す玉 v n が同じ袋に入り，v (n + 1) だけが別の袋に入っている。 -/
theorem foldl_move_cycle {v : Fin 3 → Ball} (hv : Function.Injective v) (hv1 : v 1 = .red)
    (n : ℕ) :
    ((List.range n).map (fun i : ℕ ↦ v i)).foldl move init (v (n + 2)) =
        ((List.range n).map (fun i : ℕ ↦ v i)).foldl move init (v n) ∧
      ((List.range n).map (fun i : ℕ ↦ v i)).foldl move init (v (n + 1)) ≠
        ((List.range n).map (fun i : ℕ ↦ v i)).foldl move init (v n) := by
  induction n with
  | zero =>
    have h0 : v 0 ≠ .red := hv1 ▸ hv.ne (by decide)
    have h2 : v 2 ≠ .red := hv1 ▸ hv.ne (by decide)
    simp only [List.range_zero, List.map_nil, List.foldl_nil, Nat.cast_zero, zero_add]
    rw [init_of_ne_red h0, init_of_ne_red h2, hv1]
    decide
  | succ n ih =>
    set s := ((List.range n).map (fun i : ℕ ↦ v i)).foldl move init
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.cast_add,
      Nat.cast_one]
    have e1 : (n : Fin 3) + 1 + 2 = n := by generalize (n : Fin 3) = x; revert x; decide
    have e2 : (n : Fin 3) + 1 + 1 = n + 2 := by generalize (n : Fin 3) = x; revert x; decide
    have n01 : v n ≠ v (n + 1) := hv.ne (by generalize (n : Fin 3) = x; revert x; decide)
    have n02 : v (n + 2) ≠ v n := hv.ne (by generalize (n : Fin 3) = x; revert x; decide)
    rw [e1, e2]
    simp only [move, Function.update_self, Function.update_of_ne n01.symm,
      Function.update_of_ne n02]
    exact ⟨(fin_two_eq_one_sub ih.2).symm, fun e ↦ ih.2 (e.symm.trans ih.1)⟩


/-- 並び v が単射なら，続く 3 つ v x，v (x + 1)，v (x + 2) はどの 2 つも異なる。 -/
theorem cycle_ne {v : Fin 3 → Ball} (hv : Function.Injective v) (x : Fin 3) :
    v x ≠ v (x + 1) ∧ v x ≠ v (x + 2) ∧ v (x + 1) ≠ v (x + 2) := by
  refine ⟨hv.ne ?_, hv.ne ?_, hv.ne ?_⟩ <;> revert x <;> decide

/-- 3 つ先は元に戻る：x + 1 + 2 = x（Fin 3 で）。 -/
theorem fin_three_add_one_add_two (x : Fin 3) : x + 1 + 2 = x := by
  revert x; decide

/-- 黒，赤，白 の並びと 白，赤，黒 の並びは単射で，1 番目（0 始まり）は赤。 -/
theorem injective_of_eq {v : Fin 3 → Ball}
    (hv : v = ![.black, .red, .white] ∨ v = ![.white, .red, .black]) :
    Function.Injective v ∧ v 1 = .red := by
  rcases hv with rfl | rfl <;> decide

/-- v の順に n 回取り出したあと，玉 c を取り出す確率は，c = v (n + 1)（1 つだけ別の袋にある玉）なら 0，
そうでなければ 1/2。 -/
theorem drawProb_cycle {v : Fin 3 → Ball} (hv : Function.Injective v) (hv1 : v 1 = .red)
    (n : ℕ) (c : Ball) :
    drawProb (((List.range n).map (fun i : ℕ ↦ v i)).foldl move init) c =
      if c = v (n + 1) then 0 else 1 / 2 := by
  obtain ⟨h1, h2⟩ := foldl_move_cycle hv hv1 n
  set s := ((List.range n).map (fun i : ℕ ↦ v i)).foldl move init
  have hu := cycle_cases hv (n : Fin 3)
  obtain ⟨n01, n02, n12⟩ := cycle_ne hv (n : Fin 3)
  split_ifs with hc
  · subst hc
    refine drawProb_eq_zero fun d hd ↦ ?_
    rcases hu d with rfl | rfl | rfl
    · exact h2.symm
    · exact absurd rfl hd
    · rw [h1]; exact h2.symm
  · rcases hu c with rfl | rfl | rfl
    · exact drawProb_eq_half (z := v (n + 1)) n02
        (fun d ↦ by rcases hu d with h | h | h <;> simp [h]) h1.symm h2
    · exact absurd rfl hc
    · exact drawProb_eq_half (z := v (n + 1)) n02.symm
        (fun d ↦ by rcases hu d with h | h | h <;> simp [h]) h1 (by rw [h1]; exact h2)

/-- v の順に n 回取り出す確率は (1/2)^n。 -/
theorem pathProb_cycle {v : Fin 3 → Ball} (hv : Function.Injective v) (hv1 : v 1 = .red)
    (n : ℕ) : pathProb init ((List.range n).map (fun i : ℕ ↦ v i)) = (1 / 2) ^ n := by
  induction n with
  | zero => simp [pathProb]
  | succ n ih =>
    rw [List.range_succ, List.map_append, pathProb_append, ih]
    simp only [List.map_cons, List.map_nil, pathProb, mul_one]
    simp [drawProb_cycle hv hv1, (cycle_ne hv n).1, pow_succ]

/-- v の順に n 回取り出したあと，続けて玉 c を取り出す確率は，c = v (n + 1) なら 0，
そうでなければ (1/2)^n × 1/2。 -/
theorem pathProb_cycle_append {v : Fin 3 → Ball} (hv : Function.Injective v)
    (hv1 : v 1 = .red) (n : ℕ) (c : Ball) :
    pathProb init ((List.range n).map (fun i : ℕ ↦ v i) ++ [c]) =
      (1 / 2) ^ n * if c = v (n + 1) then 0 else 1 / 2 := by
  rw [pathProb_append, pathProb_cycle hv hv1]
  simp only [pathProb, mul_one, drawProb_cycle hv hv1]

/-- 列 l ++ [d] の最後の 2 回が c，c であることは，d = c で，l の最後が c であること。 -/
theorem pair_suffix_concat_iff {c d : Ball} {l : List Ball} :
    [c, c] <:+ l ++ [d] ↔ c = d ∧ [c] <:+ l := by
  rw [List.suffix_concat_iff]
  constructor
  · rintro (h | ⟨t, ht, hs⟩)
    · simp at h
    · have ht' : [c] ++ [c] = t ++ [d] := ht
      obtain ⟨rfl, h⟩ := List.append_inj' ht' rfl
      exact ⟨by simpa using h, hs⟩
  · rintro ⟨rfl, h⟩
    exact Or.inr ⟨[c], rfl, h⟩

/-- v の順に n + 1 回取り出した列の最後は v n。 -/
theorem singleton_suffix_cycle_iff {v : Fin 3 → Ball} {n : ℕ} {c : Ball} :
    [c] <:+ (List.range (n + 1)).map (fun i : ℕ ↦ v i) ↔ c = v n := by
  rw [List.range_succ, List.map_append, List.map_singleton,
    List.singleton_suffix_append_singleton_iff]

/-- v の順に取り出した列では，同じ玉が 2 回続かない。 -/
theorem noRepeat_cycle {v : Fin 3 → Ball} (hv : Function.Injective v) (n : ℕ) :
    NoRepeat ((List.range n).map (fun i : ℕ ↦ v i)) := by
  induction n with
  | zero => intro c h; simp at h
  | succ n ih =>
    intro c h
    rw [List.range_succ, List.map_append, List.map_singleton, List.infix_concat_iff] at h
    rcases h with h | h
    · obtain ⟨rfl, h⟩ := pair_suffix_concat_iff.1 h
      cases n with
      | zero => simp at h
      | succ n =>
        rw [singleton_suffix_cycle_iff] at h
        push_cast at h
        exact (cycle_ne hv n).1 h.symm
    · exact ih c h

/-- 確率が 0 でなく，同じ玉が 2 回続かない列は，黒，赤，白 の繰り返しか，白，赤，黒 の繰り返し。 -/
theorem eq_cycle_of_noRepeat {l : List Ball} (hp : pathProb init l ≠ 0) (hl : NoRepeat l) :
    ∃ v : Fin 3 → Ball, (v = ![.black, .red, .white] ∨ v = ![.white, .red, .black]) ∧
      l = (List.range l.length).map (fun i : ℕ ↦ v i) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨_, Or.inl rfl, rfl⟩
  | append_singleton l c ih =>
    have hp' := hp
    rw [pathProb_append] at hp'
    have hl' : NoRepeat l := fun d h ↦ hl d (h.trans (List.prefix_append l [c]).isInfix)
    obtain ⟨v, hv, hlv⟩ := ih (left_ne_zero_of_mul hp') hl'
    obtain ⟨hvi, hv1⟩ := injective_of_eq hv
    generalize l.length = n at hlv
    subst hlv
    rw [pathProb_cycle_append hvi hv1] at hp
    have hc1 : c ≠ v (n + 1) := fun h ↦ hp (by simp [h])
    rcases cycle_cases hvi (n : Fin 3) c with hc | hc | hc
    · refine ⟨v, hv, ?_⟩
      rw [List.length_append, List.length_map, List.length_range, List.length_singleton,
        List.range_succ, List.map_append, List.map_singleton, hc]
    · exact absurd hc hc1
    · cases n with
      | zero =>
        rcases hv with rfl | rfl
        · exact ⟨_, Or.inr rfl, by simp [hc]⟩
        · exact ⟨_, Or.inl rfl, by simp [hc]⟩
      | succ n =>
        refine (hl c (List.IsSuffix.isInfix (pair_suffix_concat_iff.2 ⟨rfl, ?_⟩))).elim
        rw [singleton_suffix_cycle_iff, hc]
        push_cast
        rw [fin_three_add_one_add_two]

/-! ### 終了の条件 -/

/-- v の順に n 回取り出した列で，玉 v j が取り出された回数は (n + 2 - j)/3。 -/
theorem count_cycle {v : Fin 3 → Ball} (hv : Function.Injective v) (n : ℕ) (j : Fin 3) :
    ((List.range n).map (fun i : ℕ ↦ v i)).count (v j) = (n + 2 - j) / 3 := by
  have hj := j.isLt
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, ih]
    by_cases h : n % 3 = (j : ℕ)
    · have : v n = v j := congrArg v (Fin.ext (by simp [Fin.val_natCast, h]))
      simp [this]
      omega
    · have : v n ≠ v j := fun e ↦ h (by simpa [Fin.val_natCast] using congrArg Fin.val (hv e))
      simp [this]
      omega

/-- 長さが 1 以下の列の時点では，終了の条件を満たさない。 -/
theorem not_stops_of_length_le_one {m : ℕ} (hm : 3 ≤ m) {l : List Ball} (hl : l.length ≤ 1) :
    ¬Stops m l := by
  rintro (⟨c, hc⟩ | ⟨c, hc⟩)
  · have := hc.length_le
    simp at this
    omega
  · have := List.count_le_length (a := c) (l := l)
    omega

/-- 繰り返しが終了する列の長さは 2 以上。 -/
theorem two_le_length_of_endsAtLast {m : ℕ} (hm : 3 ≤ m) {l : List Ball}
    (h : EndsAtLast m l) : 2 ≤ l.length := by
  by_contra hl
  exact not_stops_of_length_le_one hm (by omega) h.1

/-- v の順に n 回取り出した列の最初の j 回（j ≦ n）は，v の順に j 回取り出した列。 -/
theorem take_cycle (v : Fin 3 → Ball) {j n : ℕ} (h : j ≤ n) :
    ((List.range n).map (fun i : ℕ ↦ v i)).take j = (List.range j).map (fun i : ℕ ↦ v i) := by
  rw [← List.map_take, List.take_range, min_eq_left h]

/-- n ≦ 3m - 3 のとき，v の順に n 回取り出した時点では，終了の条件を満たさない（どの玉も
m - 1 回以下）。 -/
theorem not_stops_cycle {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Ball} (hv : Function.Injective v)
    {n : ℕ} (hn : n ≤ 3 * m - 3) : ¬Stops m ((List.range n).map (fun i : ℕ ↦ v i)) := by
  rintro (⟨c, hc⟩ | ⟨c, hc⟩)
  · exact noRepeat_cycle hv n c hc.isInfix
  · obtain ⟨j, rfl⟩ := ((Fintype.bijective_iff_injective_and_card v).2 ⟨hv, rfl⟩).surjective c
    rw [count_cycle hv] at hc
    omega

/-- v の順に 3m - 2 回取り出すと，v 0 が通算 m 回取り出され，終了の条件を満たす。 -/
theorem stops_cycle {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Ball} (hv : Function.Injective v) :
    Stops m ((List.range (3 * m - 2)).map (fun i : ℕ ↦ v i)) := by
  refine Or.inr ⟨v 0, ?_⟩
  rw [count_cycle hv]
  simp
  omega

/-- v の順に n 回取り出した時点で繰り返しが終了するのは，n = 3m - 2 のとき。 -/
theorem endsAtLast_cycle_iff {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Ball}
    (hv : Function.Injective v) (n : ℕ) :
    EndsAtLast m ((List.range n).map (fun i : ℕ ↦ v i)) ↔ n = 3 * m - 2 := by
  constructor
  · rintro ⟨hs, hpre⟩
    simp only [List.length_map, List.length_range] at hpre
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact not_stops_cycle hm hv (by omega) hs
    · exact hpre _ h (by rw [take_cycle v h.le]; exact stops_cycle hm hv)
  · rintro rfl
    refine ⟨stops_cycle hm hv, fun j hj ↦ ?_⟩
    simp only [List.length_map, List.length_range] at hj
    rw [take_cycle v hj.le]
    exact not_stops_cycle hm hv (by omega)

/-- p ≧ 1 のとき，v の順に p 回取り出したあと，直前に取り出した玉 v (p + 2) をもう一度取り出すと，
最後の 2 回が同じ玉。 -/
theorem pair_suffix_repeat {v : Fin 3 → Ball} {p : ℕ} (hp : 1 ≤ p) :
    [v (p + 2), v (p + 2)] <:+ (List.range p).map (fun i : ℕ ↦ v i) ++ [v (p + 2)] := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  refine pair_suffix_concat_iff.2 ⟨rfl, singleton_suffix_cycle_iff.2 ?_⟩
  push_cast
  rw [fin_three_add_one_add_two]

/-- v の順に p 回取り出したあと直前の玉 v (p + 2) を取り出した時点で繰り返しが終了するのは，
1 ≦ p ≦ 3m - 3 のとき。 -/
theorem endsAtLast_repeat_iff {m : ℕ} (hm : 3 ≤ m) {v : Fin 3 → Ball}
    (hv : Function.Injective v) (p : ℕ) :
    EndsAtLast m ((List.range p).map (fun i : ℕ ↦ v i) ++ [v (p + 2)]) ↔
      1 ≤ p ∧ p ≤ 3 * m - 3 := by
  constructor
  · intro h
    have h2 := two_le_length_of_endsAtLast hm h
    simp only [List.length_append, List.length_map, List.length_range,
      List.length_singleton] at h2
    refine ⟨by omega, ?_⟩
    by_contra hp
    apply h.2 (3 * m - 2) (by simp; omega)
    rw [List.take_append_of_le_length (by simp; omega), take_cycle v (by omega)]
    exact stops_cycle hm hv
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inl ⟨_, pair_suffix_repeat h1⟩, fun j hj ↦ ?_⟩
    simp only [List.length_append, List.length_map, List.length_range,
      List.length_singleton] at hj
    rw [List.take_append_of_le_length (by simp; omega), take_cycle v (by omega)]
    exact not_stops_cycle hm hv (by omega)

/-- 確率が 0 でなく繰り返しが終了する列は，黒，赤，白 の繰り返しか白，赤，黒 の繰り返し v の順に
n 回取り出したあと，直前の玉 v (n + 2) を取り出したもの（同じ玉が 2 回続いて終了）か，
次の玉 v n を取り出したもの。 -/
theorem eq_of_endsAtLast {m : ℕ} (hm : 3 ≤ m) {l : List Ball} (h : EndsAtLast m l)
    (hp : pathProb init l ≠ 0) :
    ∃ v : Fin 3 → Ball, (v = ![.black, .red, .white] ∨ v = ![.white, .red, .black]) ∧ ∃ n,
      l = (List.range n).map (fun i : ℕ ↦ v i) ++ [v (n + 2)] ∨
        l = (List.range (n + 1)).map (fun i : ℕ ↦ v i) := by
  obtain rfl | ⟨l, c, rfl⟩ := List.eq_nil_or_concat l
  · exact absurd h.1 (not_stops_of_length_le_one hm (by simp))
  rw [List.concat_eq_append] at h hp ⊢
  have hl : NoRepeat l := by
    rintro d ⟨s, t, rfl⟩
    apply h.2 (s.length + 2) (by simp)
    refine Or.inl ⟨d, ?_⟩
    rw [List.append_assoc (s ++ [d, d]), List.take_left' (by simp)]
    exact List.suffix_append s [d, d]
  have hp' := hp
  rw [pathProb_append] at hp'
  obtain ⟨v, hv, hlv⟩ := eq_cycle_of_noRepeat (left_ne_zero_of_mul hp') hl
  obtain ⟨hvi, hv1⟩ := injective_of_eq hv
  generalize l.length = n at hlv
  subst hlv
  rw [pathProb_cycle_append hvi hv1] at hp
  have hc1 : c ≠ v (n + 1) := fun h ↦ hp (by simp [h])
  refine ⟨v, hv, n, ?_⟩
  rcases cycle_cases hvi (n : Fin 3) c with hc | hc | hc
  · right
    rw [List.range_succ, List.map_append, List.map_singleton, hc]
  · exact absurd hc hc1
  · left
    rw [hc]

/-! ### 繰り返しがちょうど k 回で終了する確率 -/

/-- v の順に p 回取り出したあと直前の玉 v (p + 2) を取り出す確率は (1/2)^(p+1)。 -/
theorem pathProb_repeat {v : Fin 3 → Ball} (hv : Function.Injective v) (hv1 : v 1 = .red)
    (p : ℕ) :
    pathProb init ((List.range p).map (fun i : ℕ ↦ v i) ++ [v (p + 2)]) = (1 / 2) ^ (p + 1) := by
  rw [pathProb_cycle_append hv hv1]
  simp [(cycle_ne hv p).2.2.symm, pow_succ]

/-- v の順に p 回取り出したあと v (p + 2) を取り出した列の最後は v (p + 2)。 -/
theorem getLast?_repeat (v : Fin 3 → Ball) (p : ℕ) :
    ((List.range p).map (fun i : ℕ ↦ v i) ++ [v (p + 2)]).getLast? = some (v (p + 2)) := by
  simp

/-- v の順に p + 1 回取り出した列の最後は v p。 -/
theorem getLast?_cycle (v : Fin 3 → Ball) (p : ℕ) :
    ((List.range (p + 1)).map (fun i : ℕ ↦ v i)).getLast? = some (v p) := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  simp

/-- v の順に取り出した列（1 回以上）の最初は v 0。 -/
theorem head?_cycle_append (v : Fin 3 → Ball) (p : ℕ) (l : List Ball) :
    ((List.range (p + 1)).map (fun i : ℕ ↦ v i) ++ l).head? = some (v 0) := by
  simp [List.range_succ_eq_map]

/-- 長さ k の列は，ある ω : Fin k → Ball について List.ofFn ω と書ける。 -/
theorem exists_ofFn_eq {k : ℕ} {l : List Ball} (hl : l.length = k) :
    ∃ ω : Fin k → Ball, List.ofFn ω = l := by
  subst hl
  exact ⟨l.get, List.ofFn_get l⟩

/-- 繰り返しが 0 回・1 回で終了する確率は 0。 -/
theorem probEnd_of_lt_two {m : ℕ} (hm : 3 ≤ m) (E : List Ball → Prop) {k : ℕ} (hk : k < 2) :
    probEnd m E k = 0 := by
  refine Finset.sum_eq_zero fun ω hω ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hω
  have := two_le_length_of_endsAtLast hm hω.1
  simp at this
  omega

open Classical in
/-- 繰り返しがちょうど p + 1 回（p ≧ 1）で終了し，事象 E が起きる確率：黒，赤，白 の繰り返しと
白，赤，黒 の繰り返し v のそれぞれについて，v の順に p 回取り出したあと直前の玉を取り出す列
（1 ≦ p ≦ 3m - 3 のとき終了する）と，v の順に p + 1 回取り出す列（p + 1 = 3m - 2 のとき終了する）
のうち，E を満たすものの確率（どれも (1/2)^(p+1)）の和。 -/
theorem probEnd_succ {m : ℕ} (hm : 3 ≤ m) (E : List Ball → Prop) {p : ℕ} (hp : 1 ≤ p) :
    probEnd m E (p + 1) =
      ∑ v ∈ ({![.black, .red, .white], ![.white, .red, .black]} : Finset (Fin 3 → Ball)),
        ((if p ≤ 3 * m - 3 ∧ E ((List.range p).map (fun i : ℕ ↦ v i) ++ [v (p + 2)]) then
            (1 / 2 : ℝ) ^ (p + 1) else 0) +
          if p + 1 = 3 * m - 2 ∧ E ((List.range (p + 1)).map (fun i : ℕ ↦ v i)) then
            (1 / 2) ^ (p + 1) else 0) := by
  obtain ⟨hBi, hB1⟩ := injective_of_eq (v := ![.black, .red, .white]) (Or.inl rfl)
  obtain ⟨hWi, hW1⟩ := injective_of_eq (v := ![.white, .red, .black]) (Or.inr rfl)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  -- 長さ q + 2 の候補の列
  let rep : (Fin 3 → Ball) → List Ball :=
    fun v ↦ (List.range (q + 1)).map (fun i : ℕ ↦ v i) ++ [v ((q + 1 : ℕ) + 2)]
  let cyc : (Fin 3 → Ball) → List Ball :=
    fun v ↦ (List.range (q + 1 + 1)).map (fun i : ℕ ↦ v i)
  have hrc : ∀ v : Fin 3 → Ball, Function.Injective v → rep v ≠ cyc v := fun v hv h ↦ by
    have := congrArg List.getLast? h
    simp only [rep, cyc, getLast?_repeat, getLast?_cycle, Option.some.injEq] at this
    exact (cycle_ne hv ((q + 1 : ℕ) : Fin 3)).2.1 this.symm
  have hd : ∀ l₁ l₂ : List Ball, l₁.head? ≠ l₂.head? → l₁ ≠ l₂ := fun _ _ h e ↦ h (e ▸ rfl)
  unfold probEnd
  rw [← Finset.sum_image (g := List.ofFn) (f := pathProb init)
    (fun _ _ _ _ h ↦ List.ofFn_injective h)]
  rw [← Finset.sum_subset (s₁ := ({rep ![.black, .red, .white], rep ![.white, .red, .black],
      cyc ![.black, .red, .white], cyc ![.white, .red, .black]} : Finset (List Ball)).filter
      (fun l ↦ EndsAtLast m l ∧ E l))]
  · rw [Finset.sum_filter, sum_insert, sum_insert, sum_insert, sum_singleton, sum_pair (by decide)]
    · simp only [rep, cyc, endsAtLast_repeat_iff hm hBi, endsAtLast_repeat_iff hm hWi,
        endsAtLast_cycle_iff hm hBi, endsAtLast_cycle_iff hm hWi, pathProb_repeat hBi hB1,
        pathProb_repeat hWi hW1, pathProb_cycle hBi hB1, pathProb_cycle hWi hW1, hp, true_and]
      push_cast
      ring
    · simp only [mem_singleton]
      exact hd _ _ (by simp [cyc, List.range_succ_eq_map])
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hd _ _ (by simp [rep, cyc, List.range_succ_eq_map]), hrc _ hWi⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hd _ _ (by simp [rep, List.range_succ_eq_map]), hrc _ hBi,
        hd _ _ (by simp [rep, cyc, List.range_succ_eq_map])⟩
  · intro l hl
    obtain ⟨hlC, hE⟩ := mem_filter.1 hl
    have hlen : l.length = q + 1 + 1 := by
      simp only [mem_insert, mem_singleton] at hlC
      rcases hlC with rfl | rfl | rfl | rfl <;> simp [rep, cyc]
    obtain ⟨ω, rfl⟩ := exists_ofFn_eq hlen
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hE⟩)
  · intro l hl hl'
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hl
    simp only [mem_filter, mem_univ, true_and] at hω
    by_contra hne
    refine hl' (mem_filter.2 ⟨?_, hω⟩)
    obtain ⟨v, hv, n, h | h⟩ := eq_of_endsAtLast hm hω.1 hne
    · have hn := congrArg List.length h
      simp only [List.length_ofFn, List.length_append, List.length_map, List.length_range,
        List.length_singleton] at hn
      obtain rfl : n = q + 1 := by omega
      rw [h]
      rcases hv with rfl | rfl <;> simp [rep]
    · have hn := congrArg List.length h
      simp only [List.length_ofFn, List.length_map, List.length_range] at hn
      obtain rfl : n = q + 1 := by omega
      rw [h]
      rcases hv with rfl | rfl <;> simp [cyc]

/-- 自然数 p の Fin 3 への像は，p を 3 で割った余り。 -/
theorem natCast_fin_three_cases (p : ℕ) :
    (p : Fin 3) = 0 ∧ p % 3 = 0 ∨ (p : Fin 3) = 1 ∧ p % 3 = 1 ∨ (p : Fin 3) = 2 ∧ p % 3 = 2 := by
  have h : ((p : Fin 3) : ℕ) = p % 3 := Fin.val_natCast p 3
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h' | h' | h'
  · exact Or.inl ⟨Fin.ext (by simp [h, h']), h'⟩
  · exact Or.inr (Or.inl ⟨Fin.ext (by simp [h, h']), h'⟩)
  · exact Or.inr (Or.inr ⟨Fin.ext (by simp [h, h']), h'⟩)

/-- 繰り返しがちょうど p + 1 回（p ≧ 1）で終了し，最後に赤い玉が取り出される確率：
BRW⋯BRR または WRB⋯WRR（赤い玉を 2 回続けて取り出して終了）で，p ≦ 3m - 3 かつ p を 3 で割った
余りが 2 のとき 2 × (1/2)^(p+1)，そうでなければ 0。 -/
theorem probEnd_lastIs_red {m : ℕ} (hm : 3 ≤ m) {p : ℕ} (hp : 1 ≤ p) :
    probEnd m (LastIs .red) (p + 1) =
      if p ≤ 3 * m - 3 ∧ p % 3 = 2 then 2 * (1 / 2) ^ (p + 1) else 0 := by
  rw [probEnd_succ hm _ hp, sum_pair (by decide)]
  simp only [LastIs, getLast?_repeat, getLast?_cycle, Option.some.injEq]
  rcases natCast_fin_three_cases p with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, h']
  · simp [h, h']
    omega
  · simp [h, h']
    split_ifs <;> ring

/-- p ≧ 1 のとき，v の順に p 回取り出したあと直前の玉を取り出した列には，同じ玉が 2 回続く部分がある。 -/
theorem not_noRepeat_repeat {v : Fin 3 → Ball} {p : ℕ} (hp : 1 ≤ p) :
    ¬NoRepeat ((List.range p).map (fun i : ℕ ↦ v i) ++ [v (p + 2)]) :=
  fun h ↦ h _ (pair_suffix_repeat hp).isInfix

/-- 繰り返しがちょうど k 回で終了し，どの玉も 2 回連続で取り出されず，最後に黒い玉が取り出される
確率：BRW を m - 1 回続けたあと B を取り出す（黒い玉が通算 m 回）ときで，k = 3m - 2 なら
(1/2)^(3m-2)，そうでなければ 0。 -/
theorem probEnd_noRepeat_lastIs_black {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    probEnd m (fun l ↦ NoRepeat l ∧ LastIs .black l) k =
      if k = 3 * m - 2 then (1 / 2) ^ (3 * m - 2) else 0 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [probEnd_of_lt_two hm _ hk]
    simp only [right_eq_ite_iff]
    omega
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  rw [probEnd_succ hm _ (by omega), sum_pair (by decide)]
  simp only [not_noRepeat_repeat (by omega : 1 ≤ p),
    noRepeat_cycle (injective_of_eq (Or.inl rfl)).1,
    noRepeat_cycle (injective_of_eq (Or.inr rfl)).1,
    LastIs, getLast?_cycle, Option.some.injEq, false_and, and_false, true_and, ite_false, zero_add]
  by_cases h : p + 1 = 3 * m - 2
  · have hp0 : (p : Fin 3) = 0 := by
      rcases natCast_fin_three_cases p with ⟨h0, -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
      · exact h0
      all_goals omega
    simp [h, hp0]
  · simp [h]

/-- 繰り返しがちょうど k 回で終了し，どの玉も 2 回連続で取り出されない確率：BRW または WRB を m - 1 回
続けたあと B または W を取り出すときで，k = 3m - 2 なら 2 × (1/2)^(3m-2)，そうでなければ 0。 -/
theorem probEnd_noRepeat {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    probEnd m NoRepeat k = if k = 3 * m - 2 then 2 * (1 / 2) ^ (3 * m - 2) else 0 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [probEnd_of_lt_two hm _ hk]
    simp only [right_eq_ite_iff]
    omega
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  rw [probEnd_succ hm _ (by omega), sum_pair (by decide)]
  simp only [not_noRepeat_repeat (by omega : 1 ≤ p),
    noRepeat_cycle (injective_of_eq (Or.inl rfl)).1,
    noRepeat_cycle (injective_of_eq (Or.inr rfl)).1,
    and_false, and_true, ite_false, zero_add]
  by_cases h : p + 1 = 3 * m - 2
  · simp only [h, ite_true]
    ring
  · simp [h]

/-- 最後に黒い玉が取り出されて繰り返しがちょうど k 回で終了する確率と，最後に白い玉が取り出されて
終了する確率は等しい（BRW⋯ の列と WRB⋯ の列で，黒と白の役目が入れ替わる）。 -/
theorem probEnd_black_eq_white {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    probEnd m (LastIs .black) k = probEnd m (LastIs .white) k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [probEnd_of_lt_two hm _ hk, probEnd_of_lt_two hm _ hk]
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  rw [probEnd_succ hm _ (by omega), probEnd_succ hm _ (by omega), sum_pair (by decide),
    sum_pair (by decide)]
  simp only [LastIs, getLast?_repeat, getLast?_cycle, Option.some.injEq]
  rcases natCast_fin_three_cases p with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · simp [h]
    ring
  · simp [h]
  · simp [h]

/-- 最後に取り出される玉は黒，白，赤のどれか 1 つなので，繰り返しがちょうど k 回で終了して最後に
黒，白，赤の玉が取り出される確率の和は，繰り返しがちょうど k 回で終了する確率。 -/
theorem probEnd_add_add {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    probEnd m (LastIs .black) k + probEnd m (LastIs .white) k + probEnd m (LastIs .red) k =
      probEnd m (fun _ ↦ True) k := by
  simp only [probEnd, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : EndsAtLast m (List.ofFn ω)
  · have hne : List.ofFn ω ≠ [] := fun e ↦ by
      have := two_le_length_of_endsAtLast hm h
      rw [e] at this
      simp at this
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 hne)
    cases c <;> simp [h, LastIs, hc]
  · simp [h]

/-- 和の計算：Σ_{k=2}^{n+1} 2 (1/2)^k = 1 - (1/2)^n。 -/
theorem sum_Icc_two_mul_half_pow (n : ℕ) :
    ∑ k ∈ Icc 2 (n + 1), 2 * (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ n := by
  rw [← Ico_add_one_right_eq_Icc, ← mul_sum, geom_sum_Ico (by norm_num) (by omega)]
  ring

/-- 繰り返しは確率 1 で終了する：繰り返しがちょうど k 回で終了する確率の，k = 0, 1, 2, … についての
和は 1。 -/
theorem hasSum_probEnd_true {m : ℕ} (hm : 3 ≤ m) : HasSum (probEnd m fun _ ↦ True) 1 := by
  -- k 回で終了する確率：2 ≦ k ≦ 3m - 2 で同じ玉が 2 回続く 2 通り，k = 3m - 2 で続かない 2 通り
  have hk : ∀ k, probEnd m (fun _ ↦ True) k =
      (if k ∈ Icc 2 (3 * m - 2) then 2 * (1 / 2) ^ k else 0) +
        if k = 3 * m - 2 then 2 * (1 / 2) ^ (3 * m - 2) else 0 := by
    intro k
    rcases Nat.lt_or_ge k 2 with h | h
    · rw [probEnd_of_lt_two hm _ h, ite_eq_right (by simp; omega), ite_eq_right (by omega),
        add_zero]
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    rw [probEnd_succ hm _ (by omega), sum_pair (by decide)]
    simp only [and_true, mem_Icc]
    by_cases h2 : p + 1 = 3 * m - 2
    · rw [ite_eq_left (by omega), ite_eq_left h2, ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_left h2, h2]
      ring
    · by_cases h1 : p ≤ 3 * m - 3
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right h2]
        ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h2]
        ring
  have hg : HasSum (fun k ↦ if k ∈ Icc 2 (3 * m - 2) then 2 * (1 / 2 : ℝ) ^ k else 0)
      (∑ k ∈ Icc 2 (3 * m - 2), if k ∈ Icc 2 (3 * m - 2) then 2 * (1 / 2 : ℝ) ^ k else 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right hk
  rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk, show 3 * m - 2 = 3 * m - 3 + 1 by omega,
    sum_Icc_two_mul_half_pow] at hg
  have := hg.add (hasSum_ite_eq (3 * m - 3 + 1) (2 * (1 / 2 : ℝ) ^ (3 * m - 3 + 1)))
  rw [show 1 - (1 / 2 : ℝ) ^ (3 * m - 3) + 2 * (1 / 2) ^ (3 * m - 3 + 1) = 1 by ring] at this
  rw [funext hk, show 3 * m - 2 = 3 * m - 3 + 1 by omega]
  exact this

/-- (1) 操作 (*) を 3 回繰り返した時点で繰り返しが終了し，かつ，最後に赤い玉が取り出される確率は
1/4。 -/
theorem part1 (m : ℕ) (hm : 3 ≤ m) : probEnd m (LastIs .red) 3 = 1 / 4 := by
  -- BRR または WRR
  change probEnd m (LastIs .red) (2 + 1) = _
  rw [probEnd_lastIs_red hm (by norm_num), ite_eq_left ⟨by omega, rfl⟩]
  norm_num

/-- (2) 操作 (*) を 6 回繰り返した時点で繰り返しが終了し，かつ，最後に赤い玉が取り出される確率は
1/32。 -/
theorem part2 (m : ℕ) (hm : 3 ≤ m) : probEnd m (LastIs .red) 6 = 1 / 32 := by
  -- BRWBRR または WRBWRR
  change probEnd m (LastIs .red) (5 + 1) = _
  rw [probEnd_lastIs_red hm (by norm_num), ite_eq_left ⟨by omega, rfl⟩]
  norm_num

/-- (3) 「どの玉も 2 回連続で袋から取り出されない」という条件のもとで，最後に黒い玉が取り出されて
繰り返しが終了する条件付き確率は 1/2：繰り返しを終了したときに，その条件が成り立ち最後に黒い玉が
取り出されている確率 p と，その条件が成り立つ確率 q（≠ 0）について p/q = 1/2。 -/
theorem part3 (m : ℕ) (hm : 3 ≤ m) :
    ∃ p q, HasSum (probEnd m fun l ↦ NoRepeat l ∧ LastIs .black l) p ∧
      HasSum (probEnd m NoRepeat) q ∧ q ≠ 0 ∧ p / q = 1 / 2 := by
  -- 条件を満たすのは BRW を m - 1 回続けて最後に B か，WRB を m - 1 回続けて最後に W のとき
  refine ⟨(1 / 2) ^ (3 * m - 2), 2 * (1 / 2) ^ (3 * m - 2), ?_, ?_, by positivity, ?_⟩
  · rw [show probEnd m (fun l ↦ NoRepeat l ∧ LastIs .black l) = _ from
      funext (probEnd_noRepeat_lastIs_black hm)]
    exact hasSum_ite_eq _ _
  · rw [show probEnd m NoRepeat = _ from funext (probEnd_noRepeat hm)]
    exact hasSum_ite_eq _ _
  · have : (1 / 2 : ℝ) ^ (3 * m - 2) ≠ 0 := by positivity
    field_simp

/-- (4) 最後に赤い玉が取り出されて繰り返しが終了する確率は (2/7)(1 - (1/8)^(m-1))。 -/
theorem part4 (m : ℕ) (hm : 3 ≤ m) :
    HasSum (probEnd m (LastIs .red)) (2 / 7 * (1 - (1 / 8) ^ (m - 1))) := by
  -- BRW が 0 回から m - 2 回続いて最後に BRR か，WRB が 0 回から m - 2 回続いて最後に WRR のとき
  have hzero : ∀ k ∉ (range (m - 1)).image (fun j ↦ 3 * j + 3),
      probEnd m (LastIs .red) k = 0 := by
    intro k hk
    rcases Nat.lt_or_ge k 2 with h | h
    · exact probEnd_of_lt_two hm _ h
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    rw [probEnd_lastIs_red hm (by omega)]
    refine ite_eq_right fun hp ↦ hk (mem_image.2 ⟨(p - 2) / 3, mem_range.2 (by omega), by omega⟩)
  have hj : ∀ j ∈ range (m - 1), probEnd m (LastIs .red) (3 * j + 3) = 1 / 4 * (1 / 8) ^ j := by
    intro j hj
    rw [mem_range] at hj
    rw [show 3 * j + 3 = 3 * j + 2 + 1 from rfl, probEnd_lastIs_red hm (by omega),
      ite_eq_left ⟨by omega, by omega⟩, show 3 * j + 2 + 1 = 3 + 3 * j by ring, pow_add, pow_mul]
    norm_num
    ring
  have h : HasSum (probEnd m (LastIs .red))
      (∑ k ∈ (range (m - 1)).image (fun j ↦ 3 * j + 3), probEnd m (LastIs .red) k) :=
    hasSum_sum_of_ne_finset_zero hzero
  convert h using 1
  rw [sum_image fun _ _ _ _ h ↦ by omega, sum_congr rfl hj, ← mul_sum,
    geom_sum_eq (by norm_num)]
  ring

/-- (5) 最後に黒い玉が取り出されて繰り返しが終了する確率と，最後に白い玉が取り出されて繰り返しが
終了する確率は，どちらも 5/14 + (1/7)(1/8)^(m-1)。 -/
theorem part5 (m : ℕ) (hm : 3 ≤ m) :
    HasSum (probEnd m (LastIs .black)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) ∧
      HasSum (probEnd m (LastIs .white)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) := by
  -- 最後に B となる確率と最後に W となる確率は等しく，3 つの確率の和は 1
  have hBW : probEnd m (LastIs .black) = probEnd m (LastIs .white) :=
    funext (probEnd_black_eq_white hm)
  have htot : HasSum (fun k ↦ probEnd m (LastIs .black) k + probEnd m (LastIs .white) k +
      probEnd m (LastIs .red) k) 1 := by
    simpa only [probEnd_add_add hm] using hasSum_probEnd_true hm
  have h2 : HasSum (fun k ↦ 2 * probEnd m (LastIs .black) k)
      (1 - 2 / 7 * (1 - (1 / 8) ^ (m - 1))) := by
    convert htot.sub (part4 m hm) using 1
    funext k
    rw [hBW]
    ring
  have hB : HasSum (probEnd m (LastIs .black)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) := by
    convert h2.div_const 2 using 1
    · funext k
      ring
    · ring
  exact ⟨hB, hBW ▸ hB⟩

namespace Alt.Direct

/-- 繰り返しがちょうど p + 1 回（p ≧ 1）で終了し，最後に黒い玉が取り出される確率：BRW⋯BRWBB
（p を 3 で割った余りが 1），WRB⋯WRBB（余りが 0）で p ≦ 3m - 3 のとき，BRW⋯BRWB（黒い玉が通算
m 回）で p + 1 = 3m - 2 のときに，それぞれ (1/2)^(p+1)。 -/
theorem probEnd_lastIs_black {m : ℕ} (hm : 3 ≤ m) {p : ℕ} (hp : 1 ≤ p) :
    probEnd m (LastIs .black) (p + 1) =
      (if p ≤ 3 * m - 3 ∧ p % 3 = 1 then (1 / 2) ^ (p + 1) else 0) +
        (if p ≤ 3 * m - 3 ∧ p % 3 = 0 then (1 / 2) ^ (p + 1) else 0) +
          if p + 1 = 3 * m - 2 then (1 / 2) ^ (p + 1) else 0 := by
  rw [probEnd_succ hm _ hp, sum_pair (by decide)]
  simp only [LastIs, getLast?_repeat, getLast?_cycle, Option.some.injEq]
  rcases natCast_fin_three_cases p with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, h']
    ring
  · simp [h, h']
    omega
  · simp [h, h']

/-- (5) 別解（直接計算）：最後に黒い玉が取り出されて繰り返しが終了するのは，BRW が 0 回から m - 2 回
続いて最後に BB，WRB が 1 回から m - 1 回続いて最後に B，BRW が m - 1 回続いて最後に B のときで，
その確率の和は 5/14 + (1/7)(1/8)^(m-1)。白い玉は黒い玉と入れ替えて同じ。 -/
theorem part5 (m : ℕ) (hm : 3 ≤ m) :
    HasSum (probEnd m (LastIs .black)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) ∧
      HasSum (probEnd m (LastIs .white)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) := by
  set SA := (range (m - 1)).image (fun j ↦ 3 * j + 2)
  set SB := (range (m - 1)).image (fun j ↦ 3 * j + 4)
  have hA : ∀ k, k ∈ SA ↔ 2 ≤ k ∧ k ≤ 3 * m - 2 ∧ k % 3 = 2 := fun k ↦ by
    simp only [SA, mem_image, mem_range]
    exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun h ↦ ⟨(k - 2) / 3, by omega, by omega⟩⟩
  have hB : ∀ k, k ∈ SB ↔ 4 ≤ k ∧ k ≤ 3 * m - 2 ∧ k % 3 = 1 := fun k ↦ by
    simp only [SB, mem_image, mem_range]
    exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun h ↦ ⟨(k - 4) / 3, by omega, by omega⟩⟩
  -- 3 つの場合に分ける
  have hk : ∀ k, probEnd m (LastIs .black) k =
      (if k ∈ SA then (1 / 2) ^ k else 0) + (if k ∈ SB then (1 / 2) ^ k else 0) +
        if k = 3 * m - 2 then (1 / 2) ^ (3 * m - 2) else 0 := by
    intro k
    rcases Nat.lt_or_ge k 2 with h | h
    · rw [probEnd_of_lt_two hm _ h, ite_eq_right (by rw [hA]; omega),
        ite_eq_right (by rw [hB]; omega), ite_eq_right (by omega)]
      ring
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    rw [probEnd_lastIs_black hm (by omega)]
    have e1 : (p ≤ 3 * m - 3 ∧ p % 3 = 1) ↔ p + 1 ∈ SA := by rw [hA]; omega
    have e2 : (p ≤ 3 * m - 3 ∧ p % 3 = 0) ↔ p + 1 ∈ SB := by rw [hB]; omega
    simp only [e1, e2]
    by_cases h3 : p + 1 = 3 * m - 2
    · rw [ite_eq_left h3, ite_eq_left h3, h3]
    · rw [ite_eq_right h3, ite_eq_right h3]
  have hgA : HasSum (fun k ↦ if k ∈ SA then (1 / 2 : ℝ) ^ k else 0)
      (∑ k ∈ SA, if k ∈ SA then (1 / 2 : ℝ) ^ k else 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right hk
  have hgB : HasSum (fun k ↦ if k ∈ SB then (1 / 2 : ℝ) ^ k else 0)
      (∑ k ∈ SB, if k ∈ SB then (1 / 2 : ℝ) ^ k else 0) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right hk
  -- BRW⋯BRWBB：Σ_{j=0}^{m-2} (1/2)^(3j+2)
  have hsA : ∑ k ∈ SA, (if k ∈ SA then (1 / 2 : ℝ) ^ k else 0) =
      1 / 4 * (((1 / 8) ^ (m - 1) - 1) / (1 / 8 - 1)) := by
    rw [sum_congr rfl fun k hk ↦ ite_eq_left hk, sum_image fun _ _ _ _ h ↦ by omega,
      ← geom_sum_eq (by norm_num), mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_mul]
    norm_num
    ring
  -- WRB⋯WRBB：Σ_{j=0}^{m-2} (1/2)^(3j+4)
  have hsB : ∑ k ∈ SB, (if k ∈ SB then (1 / 2 : ℝ) ^ k else 0) =
      1 / 16 * (((1 / 8) ^ (m - 1) - 1) / (1 / 8 - 1)) := by
    rw [sum_congr rfl fun k hk ↦ ite_eq_left hk, sum_image fun _ _ _ _ h ↦ by omega,
      ← geom_sum_eq (by norm_num), mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hB' : HasSum (probEnd m (LastIs .black)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) := by
    rw [funext hk]
    convert (hgA.add hgB).add (hasSum_ite_eq (3 * m - 2) ((1 / 2 : ℝ) ^ (3 * m - 2))) using 1
    rw [hsA, hsB, show 3 * m - 2 = 3 * (m - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
    ring
  exact ⟨hB', funext (probEnd_black_eq_white hm) ▸ hB'⟩

end Alt.Direct

end NyushiMath.YNU.Y2025.Common.BallTransfers
