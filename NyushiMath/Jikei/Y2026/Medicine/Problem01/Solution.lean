module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem01/README.md)

袋 A，B から 1 回の操作で取り出した玉の組を `d : Ball × Ball`（第 1 成分が A の玉，第 2 成分が B の
玉），その列を `l : List (Ball × Ball)`（先頭が 1 回目）で表し，列の確率は各回の取り出し方の確率
（どの取り出し方も同様に確からしい）の積とする。操作を n 回行うときの確率は，n 回の列
`ω : Fin n → Ball × Ball` についての和で表す。
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem01

open Finset

/-- 1 つの袋に入っている 3 個の玉。 -/
abbrev Ball := Fin 3

/-- 玉に書かれた数：3 個の玉に 1，2，3 がひとつずつ書かれている。 -/
def number (x : Ball) : ℤ := x.val + 1

/-- 袋 A，B の中の玉の全体の組。 -/
abbrev Bags := Finset Ball × Finset Ball

/-- 袋 A，B から玉を 1 個ずつ取り出すとき，それが組 d である確率：d の玉がそれぞれの袋の中にあれば
1/（取り出し方の総数），なければ 0。 -/
def drawProb (s : Bags) (d : Ball × Ball) : ℚ :=
  if d ∈ s.1 ×ˢ s.2 then 1 / #(s.1 ×ˢ s.2) else 0

/-- 袋の状態 s から組 d を取り出したときの操作の後の状態：書かれた数の差の絶対値が 1 であるときは
それらの玉を取り除き，そうでないときはもとの袋に戻すので s のまま。 -/
def after (s : Bags) (d : Ball × Ball) : Bags :=
  if |number d.1 - number d.2| = 1 then (s.1.erase d.1, s.2.erase d.2) else s

/-- 袋の状態 s から始めて操作を繰り返し，玉の組を列 l の順に取り出す確率：各回の取り出す確率の
積。 -/
def pathProb : Bags → List (Ball × Ball) → ℚ
  | _, [] => 1
  | s, d :: l => drawProb s d * pathProb (after s d) l

/-- 袋 A，B に 3 個の玉がすべて入った状態から始めて，玉の組を列 l の順に取り出し終えたときの袋の
状態。 -/
def bags (l : List (Ball × Ball)) : Bags := l.foldl after (univ, univ)

/-- n 回目の操作を終えたとき，袋の中に玉がちょうど k 個ずつ残っている確率：そうなる n 回の列の確率の
和。 -/
def probRemain (n k : ℕ) : ℚ :=
  ∑ ω : Fin n → Ball × Ball with
    #(bags (List.ofFn ω)).1 = k ∧ #(bags (List.ofFn ω)).2 = k, pathProb (univ, univ) (List.ofFn ω)

/-- 袋の状態 s から n 回の操作を行ったとき，袋の中に玉がちょうど k 個ずつ残っている確率。 -/
def probRemainFrom (s : Bags) (n k : ℕ) : ℚ :=
  ∑ ω : Fin n → Ball × Ball with
    #((List.ofFn ω).foldl after s).1 = k ∧ #((List.ofFn ω).foldl after s).2 = k,
      pathProb s (List.ofFn ω)

/-- 操作を行わないとき，玉がちょうど k 個ずつ残っている確率は，はじめから k 個ずつなら 1，そうで
なければ 0。 -/
theorem probRemainFrom_zero (s : Bags) (k : ℕ) :
    probRemainFrom s 0 k = if #s.1 = k ∧ #s.2 = k then 1 else 0 := by
  rw [probRemainFrom, Finset.sum_filter, Fintype.sum_unique]
  rfl

/-- 1 回目に取り出す組 d で場合分けする。 -/
theorem probRemainFrom_succ (s : Bags) (n k : ℕ) :
    probRemainFrom s (n + 1) k = ∑ d, drawProb s d * probRemainFrom (after s d) n k := by
  simp only [probRemainFrom, Finset.sum_filter, Finset.mul_sum]
  rw [NyushiMath.sum_univ_cons]
  simp only [List.ofFn_cons, List.foldl_cons, pathProb, mul_ite, mul_zero]

/-- 袋の状態 s で操作を 1 回行うとき，玉を取り除くことになる取り出し方。 -/
def removing (s : Bags) : Finset (Ball × Ball) :=
  {d ∈ s.1 ×ˢ s.2 | |number d.1 - number d.2| = 1}

/-- 袋の状態 s で玉を取り除く確率が r で，玉を取り除いた後の n 回で k 個ずつ残る確率が，取り除いた
玉によらず q のとき，1 回目に玉を取り除くか戻すかで場合分けすると，
（n + 1 回で k 個ずつ残る確率）= r q + (1 - r)（s から n 回で k 個ずつ残る確率）。 -/
theorem probRemainFrom_succ_eq {s : Bags} {n k : ℕ} {r q : ℚ} (hs : (s.1 ×ˢ s.2).Nonempty)
    (hr : (#(removing s) : ℚ) / #(s.1 ×ˢ s.2) = r)
    (hq : ∀ d ∈ removing s, probRemainFrom (after s d) n k = q) :
    probRemainFrom s (n + 1) k = r * q + (1 - r) * probRemainFrom s n k := by
  have hN : (#(s.1 ×ˢ s.2) : ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hcard : (#(removing s) : ℚ) +
      #({d ∈ s.1 ×ˢ s.2 | ¬|number d.1 - number d.2| = 1}) = #(s.1 ×ˢ s.2) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hback : ∀ d ∈ ({d ∈ s.1 ×ˢ s.2 | ¬|number d.1 - number d.2| = 1} : Finset _),
      probRemainFrom (after s d) n k = probRemainFrom s n k := fun d hd ↦ by
    rw [after, ite_eq_right (Finset.mem_filter.1 hd).2]
  simp only [probRemainFrom_succ, drawProb, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun d ↦ |number d.1 - number d.2| = 1),
    ← removing, Finset.sum_congr rfl hq, Finset.sum_congr rfl hback, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hr, eq_sub_of_add_eq' hcard]
  field_simp

/-- 玉が 3 個ずつあるとき，玉を取り除くのは 9 通りのうち (1, 2)，(2, 1)，(2, 3)，(3, 2) の 4 通りで，
その確率は 4/9。 -/
theorem removing_three :
    (#(removing (univ, univ)) : ℚ) / #((univ : Finset Ball) ×ˢ (univ : Finset Ball)) = 4 / 9 := by
  have h : #(removing (univ, univ)) = 4 := by decide
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- 3 個ずつの状態から玉を取り除くと，どの玉を取り除いても 2 個ずつ残る。 -/
theorem card_after_three : ∀ d ∈ removing (univ, univ),
    #(after (univ, univ) d).1 = 2 ∧ #(after (univ, univ) d).2 = 2 := by
  decide

/-- 3 個ずつの状態から玉を取り除いた後は，どの玉を取り除いたときも，玉を取り除くのは 4 通りのうち
2 通り。 -/
theorem card_removing_two :
    ∀ d ∈ removing (univ, univ), #(removing (after (univ, univ) d)) = 2 := by
  decide

/-- 玉が 2 個ずつの状態で玉を取り除くと，1 個ずつ残る。 -/
theorem card_after_two {s : Bags} (h₁ : #s.1 = 2) (h₂ : #s.2 = 2) {d : Ball × Ball}
    (hd : d ∈ removing s) : #(after s d).1 = 1 ∧ #(after s d).2 = 1 := by
  obtain ⟨hmem, hdiff⟩ := Finset.mem_filter.1 hd
  obtain ⟨hA, hB⟩ := Finset.mem_product.1 hmem
  rw [after, ite_eq_left hdiff, Finset.card_erase_of_mem hA, Finset.card_erase_of_mem hB, h₁, h₂]
  exact ⟨rfl, rfl⟩

/-- 操作で玉が増えることはないので，袋 A の玉が k 個より少なければ，その後 k 個ずつ残る確率は 0。 -/
theorem probRemainFrom_eq_zero {s : Bags} {k : ℕ} (hs : #s.1 < k) (n : ℕ) :
    probRemainFrom s n k = 0 := by
  induction n generalizing s with
  | zero => rw [probRemainFrom_zero, ite_eq_right fun h ↦ hs.ne h.1]
  | succ n ih =>
    rw [probRemainFrom_succ]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hle : #(after s d).1 ≤ #s.1 := by
      unfold after
      split_ifs
      · exact Finset.card_le_card (Finset.erase_subset _ _)
      · exact le_rfl
    rw [ih (hle.trans_lt hs), mul_zero]

/-- 3 個ずつの状態からの漸化式：1 回目に確率 4/9 で玉を取り除き，確率 5/9 で戻す。 -/
theorem probRemainFrom_three_succ {n k : ℕ} {q : ℚ}
    (hq : ∀ d ∈ removing (univ, univ), probRemainFrom (after (univ, univ) d) n k = q) :
    probRemainFrom (univ, univ) (n + 1) k =
      4 / 9 * q + (1 - 4 / 9) * probRemainFrom (univ, univ) n k :=
  probRemainFrom_succ_eq (Finset.univ_nonempty.product Finset.univ_nonempty) removing_three hq

/-- 玉を 1 個ずつ取り除いた 2 個ずつの状態からの漸化式：1 回目に確率 1/2 で玉を取り除き，確率 1/2 で
戻す。 -/
theorem probRemainFrom_two_succ {n k : ℕ} {q : ℚ}
    (hq : ∀ t : Bags, #t.1 = 1 → #t.2 = 1 → probRemainFrom t n k = q)
    {d : Ball × Ball} (hd : d ∈ removing (univ, univ)) :
    probRemainFrom (after (univ, univ) d) (n + 1) k =
      1 / 2 * q + (1 - 1 / 2) * probRemainFrom (after (univ, univ) d) n k := by
  obtain ⟨h₁, h₂⟩ := card_after_three d hd
  have hN : #((after (univ, univ) d).1 ×ˢ (after (univ, univ) d).2) = 4 := by
    rw [Finset.card_product, h₁, h₂]
  refine probRemainFrom_succ_eq (Finset.card_pos.1 (by rw [hN]; norm_num)) ?_ fun e he ↦ ?_
  · rw [card_removing_two d hd, hN]
    norm_num
  · obtain ⟨h₁', h₂'⟩ := card_after_two h₁ h₂ he
    exact hq _ h₁' h₂'

/-- 2 個ずつの状態から n 回の操作で玉を 1 回も取り除かない確率は (1/2)ⁿ。 -/
theorem probRemainFrom_two_two {d : Ball × Ball} (hd : d ∈ removing (univ, univ)) (n : ℕ) :
    probRemainFrom (after (univ, univ) d) n 2 = (1 / 2) ^ n := by
  induction n with
  | zero => rw [probRemainFrom_zero, ite_eq_left (card_after_three d hd), pow_zero]
  | succ n ih =>
    rw [probRemainFrom_two_succ (q := 0)
      (fun t ht _ ↦ probRemainFrom_eq_zero (by rw [ht]; norm_num) n) hd, ih]
    ring

/-- (ア) 2 回の操作で 1 個ずつ残るのは，1 回目も 2 回目も玉を取り除くときで，その確率は
4/9 · 1/2 = 2/9。 -/
theorem probRemain_two_one : probRemain 2 1 = 2 / 9 := by
  have htwo₀ : ∀ d ∈ removing (univ, univ),
      probRemainFrom (after (univ, univ) d) 0 1 = 0 := fun d hd ↦ by
    rw [probRemainFrom_zero, (card_after_three d hd).1, ite_eq_right (by norm_num)]
  have htwo₁ : ∀ d ∈ removing (univ, univ),
      probRemainFrom (after (univ, univ) d) 1 1 = 1 / 2 := fun d hd ↦ by
    rw [probRemainFrom_two_succ (q := 1)
      (fun t h₁ h₂ ↦ by rw [probRemainFrom_zero, ite_eq_left ⟨h₁, h₂⟩]) hd, htwo₀ d hd]
    norm_num
  have hthree₀ : probRemainFrom (univ, univ) 0 1 = 0 := by
    rw [probRemainFrom_zero, Finset.card_univ, Fintype.card_fin, ite_eq_right (by norm_num)]
  change probRemainFrom (univ, univ) 2 1 = 2 / 9
  rw [probRemainFrom_three_succ htwo₁, probRemainFrom_three_succ htwo₀, hthree₀]
  norm_num

/-- (イ) 3 回の操作で 2 個ずつ残るのは，ちょうど 1 回だけ玉を取り除くときで，その確率は，それが
1 回目，2 回目，3 回目のときの確率の和 4/9 · (1/2)² + 5/9 · 4/9 · 1/2 + (5/9)² · 4/9 = 271/729。 -/
theorem probRemain_three_two : probRemain 3 2 = 271 / 729 := by
  have hthree₀ : probRemainFrom (univ, univ) 0 2 = 0 := by
    rw [probRemainFrom_zero, Finset.card_univ, Fintype.card_fin, ite_eq_right (by norm_num)]
  change probRemainFrom (univ, univ) 3 2 = 271 / 729
  rw [probRemainFrom_three_succ fun d hd ↦ probRemainFrom_two_two hd 2,
    probRemainFrom_three_succ fun d hd ↦ probRemainFrom_two_two hd 1,
    probRemainFrom_three_succ fun d hd ↦ probRemainFrom_two_two hd 0, hthree₀]
  norm_num

/-- (ア) 2 回目の操作を終えたとき，玉がちょうど 1 個ずつ残っている確率は 2/9，(イ) 3 回目の操作を
終えたとき，玉がちょうど 2 個ずつ残っている確率は 271/729。 -/
theorem main : probRemain 2 1 = 2 / 9 ∧ probRemain 3 2 = 271 / 729 :=
  ⟨probRemain_two_one, probRemain_three_two⟩

end NyushiMath.Jikei.Y2026.Medicine.Problem01
