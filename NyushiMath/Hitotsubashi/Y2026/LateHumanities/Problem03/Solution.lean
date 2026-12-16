module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Sum

/-!
# 一橋大学 2026年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem03/README.md)

硬貨を n 回投げた結果を `s : Fin n → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem03

open Finset

/-- i + 1 回目から i + m 回目まで m 回続けて表が出る（i + 1 回目以降の m 回がすべて表）。 -/
def HeadsRun {n : ℕ} (s : Fin n → Bool) (i m : ℕ) : Prop :=
  ((List.ofFn s).drop i).take m = List.replicate m true

/-- 条件：m 回続けて表が出ることがちょうど 2 度あり，m + 1 回以上続けて表が出ることはない。
また，それ以外の回ではすべて裏が出る。 -/
def Cond {n : ℕ} (s : Fin n → Bool) (m : ℕ) : Prop :=
  {i | HeadsRun s i m}.ncard = 2 ∧
    (∀ k, m + 1 ≤ k → ∀ i, ¬HeadsRun s i k) ∧
    ∀ j : Fin n, (¬∃ i, HeadsRun s i m ∧ i ≤ j ∧ (j : ℕ) < i + m) → s j = false

/-- 条件を満たす 1 以上の整数 m が存在する確率：2ⁿ 通りの硬貨の出方のうち，
そのような m が存在するものの割合。 -/
noncomputable def p (n : ℕ) : ℚ :=
  ({s : Fin n → Bool | ∃ m, 1 ≤ m ∧ Cond s m}.ncard : ℚ) / 2 ^ n

/-- m ≥ 1 のとき，i + 1 回目から m 回続けて表が出るとは，i + m ≤ n で，i + 1 回目から i + m 回目が
すべて表であること。 -/
theorem headsRun_iff {n : ℕ} (s : Fin n → Bool) (i : ℕ) {m : ℕ} (hm : 0 < m) :
    HeadsRun s i m ↔ i + m ≤ n ∧ ∀ j : Fin n, i ≤ j → (j : ℕ) < i + m → s j = true := by
  unfold HeadsRun
  rw [List.eq_replicate_iff]
  simp only [List.length_take, List.length_drop, List.length_ofFn]
  constructor
  · rintro ⟨hlen, hall⟩
    have hle : i + m ≤ n := by omega
    refine ⟨hle, fun j hij hjm ↦ ?_⟩
    apply hall
    rw [List.mem_iff_getElem]
    refine ⟨j - i, by simp; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    ext
    simp; omega
  · rintro ⟨hle, hall⟩
    refine ⟨by omega, fun x hx ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hk
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    exact hall _ (by simp) (by simp; omega)

/-- 表の出る回が a + 1 回目から a + m 回目と b + 1 回目から b + m 回目（a + m < b）だけのとき，
長さ m 以上の表の連続は a + 1 回目または b + 1 回目から始まる長さ m のものに限る。 -/
theorem eq_of_headsRun {n : ℕ} {s : Fin n → Bool} {m a b : ℕ} (hm : 1 ≤ m) (hab : a + m < b)
    (hbn : b + m ≤ n)
    (hs : ∀ j : Fin n, s j = true ↔ a ≤ j ∧ (j : ℕ) < a + m ∨ b ≤ j ∧ (j : ℕ) < b + m)
    {i k : ℕ} (hk : m ≤ k) (h : HeadsRun s i k) : (i = a ∨ i = b) ∧ k = m := by
  obtain ⟨hle, hall⟩ := (headsRun_iff s i (by omega)).1 h
  have hi := (hs ⟨i, by omega⟩).1 (hall ⟨i, by omega⟩ le_rfl (by simp; omega))
  simp only at hi
  rcases hi with hi | hi
  · by_contra hne
    have := (hs ⟨a + m, by omega⟩).1 (hall ⟨a + m, by omega⟩ (by simp; omega) (by simp; omega))
    simp only at this
    omega
  · by_contra hne
    have := (hs ⟨b + m, by omega⟩).1 (hall ⟨b + m, by omega⟩ (by simp; omega) (by simp; omega))
    simp only at this
    omega

/-- 表の出る回が a + 1 回目から a + m 回目と b + 1 回目から b + m 回目（a + m < b）だけなら，
a + 1 回目から m 回続けて表が出て，b + 1 回目から m 回続けて表が出る。 -/
theorem headsRun_of {n : ℕ} {s : Fin n → Bool} {m a b : ℕ} (hm : 1 ≤ m) (hab : a + m < b)
    (hbn : b + m ≤ n)
    (hs : ∀ j : Fin n, s j = true ↔ a ≤ j ∧ (j : ℕ) < a + m ∨ b ≤ j ∧ (j : ℕ) < b + m) :
    HeadsRun s a m ∧ HeadsRun s b m :=
  ⟨(headsRun_iff s a (by omega)).2 ⟨by omega, fun j h₁ h₂ ↦ (hs j).2 (Or.inl ⟨h₁, h₂⟩)⟩,
    (headsRun_iff s b (by omega)).2 ⟨by omega, fun j h₁ h₂ ↦ (hs j).2 (Or.inr ⟨h₁, h₂⟩)⟩⟩

/-- 表の出る回が a + 1 回目から a + m 回目と b + 1 回目から b + m 回目（a + m < b）だけなら，
条件を満たす。 -/
theorem cond_of {n : ℕ} {s : Fin n → Bool} {m a b : ℕ} (hm : 1 ≤ m) (hab : a + m < b)
    (hbn : b + m ≤ n)
    (hs : ∀ j : Fin n, s j = true ↔ a ≤ j ∧ (j : ℕ) < a + m ∨ b ≤ j ∧ (j : ℕ) < b + m) :
    Cond s m := by
  obtain ⟨hA, hB⟩ := headsRun_of hm hab hbn hs
  refine ⟨?_, fun k hk i h ↦ ?_, fun j hj ↦ ?_⟩
  · have : {i | HeadsRun s i m} = {a, b} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h ↦ (eq_of_headsRun hm hab hbn hs le_rfl h).1
      · rintro (rfl | rfl) <;> assumption
    rw [this, Set.ncard_pair (by omega)]
  · have := (eq_of_headsRun hm hab hbn hs (by omega) h).2
    omega
  · by_contra hne
    rcases (hs j).1 (Bool.not_eq_false _ ▸ hne) with h | h
    · exact hj ⟨a, hA, h⟩
    · exact hj ⟨b, hB, h⟩

/-- 条件を満たすとき，表の出る回は a + 1 回目から a + m 回目と b + 1 回目から b + m 回目
（a + m < b）だけである。 -/
theorem exists_of_cond {n : ℕ} {s : Fin n → Bool} {m : ℕ} (hm : 1 ≤ m) (h : Cond s m) :
    ∃ a b, a + m < b ∧ b + m ≤ n ∧
      ∀ j : Fin n, s j = true ↔ a ≤ j ∧ (j : ℕ) < a + m ∨ b ≤ j ∧ (j : ℕ) < b + m := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨x, y, hxy, hW⟩ := Set.ncard_eq_two.1 h₁
  -- 2 つの開始位置を a < b と並べる
  obtain ⟨a, b, hab, hW⟩ : ∃ a b, a < b ∧ {i | HeadsRun s i m} = {a, b} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, hW⟩
    · exact ⟨y, x, h, hW.trans (Set.pair_comm x y)⟩
  have hmem : ∀ i, HeadsRun s i m ↔ i = a ∨ i = b := fun i ↦ by
    simpa using Set.ext_iff.1 hW i
  obtain ⟨hAn, hA⟩ := (headsRun_iff s a (by omega)).1 ((hmem a).2 (Or.inl rfl))
  obtain ⟨hBn, hB⟩ := (headsRun_iff s b (by omega)).1 ((hmem b).2 (Or.inr rfl))
  have hgap : a + m < b := by
    by_contra hle
    refine h₂ (m + 1) le_rfl a ((headsRun_iff s a (by omega)).2 ⟨by omega, fun j h₁ h₂ ↦ ?_⟩)
    rcases Nat.lt_or_ge j (a + m) with h | h
    · exact hA j h₁ h
    · exact hB j (by omega) (by omega)
  refine ⟨a, b, hgap, hBn, fun j ↦ ⟨fun hj ↦ ?_, ?_⟩⟩
  · by_contra hne
    have := h₃ j (by
      rintro ⟨i, hi, h₁, h₂⟩
      rcases (hmem i).1 hi with rfl | rfl <;> omega)
    simp [hj] at this
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hA j h₁ h₂
    · exact hB j h₁ h₂

/-- 条件を満たす m が存在する硬貨の出方は，1 ≤ m，a + m < b，b + m ≤ n を満たす (m, a, b) と
1 対 1 に対応する（表が a + 1 回目から a + m 回目と b + 1 回目から b + m 回目に出る）。 -/
theorem ncard_eq (n : ℕ) :
    {s : Fin n → Bool | ∃ m, 1 ≤ m ∧ Cond s m}.ncard =
      #(((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
        (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n)) := by
  have hset : {s : Fin n → Bool | ∃ m, 1 ≤ m ∧ Cond s m} =
      ↑((((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
        (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n)).image
        (fun t (j : Fin n) ↦ decide (t.2.1 ≤ (j : ℕ) ∧ (j : ℕ) < t.2.1 + t.1 ∨
          t.2.2 ≤ (j : ℕ) ∧ (j : ℕ) < t.2.2 + t.1))) := by
    ext s
    simp only [Set.mem_ofPred_eq, coe_image, coe_filter, Set.mem_image]
    constructor
    · rintro ⟨m, hm, h⟩
      obtain ⟨a, b, hab, hbn, hs⟩ := exists_of_cond hm h
      refine ⟨(m, a, b), ?_, ?_⟩
      · simp; omega
      · funext j
        rw [Bool.eq_iff_iff, decide_eq_true_iff, hs]
    · rintro ⟨⟨m, a, b⟩, ht, rfl⟩
      simp only [mem_product, mem_range] at ht
      exact ⟨m, ht.2.1, cond_of ht.2.1 ht.2.2.1 ht.2.2.2 (fun j ↦ by simp)⟩
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn]
  -- 単射性：同じ出方からは，m 回の表の連続の長さ m と開始位置 a, b が決まる
  rintro ⟨m, a, b⟩ ht ⟨m', a', b'⟩ ht' heq
  simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at ht ht'
  set s := fun j : Fin n ↦ decide (a ≤ (j : ℕ) ∧ (j : ℕ) < a + m ∨ b ≤ (j : ℕ) ∧ (j : ℕ) < b + m)
  have hs : ∀ j : Fin n, s j = true ↔ a ≤ j ∧ (j : ℕ) < a + m ∨ b ≤ j ∧ (j : ℕ) < b + m :=
    fun j ↦ by simp [s]
  have hs' : ∀ j : Fin n, s j = true ↔ a' ≤ j ∧ (j : ℕ) < a' + m' ∨ b' ≤ j ∧ (j : ℕ) < b' + m' :=
    fun j ↦ by rw [show s = _ from heq]; simp
  obtain ⟨hA, hB⟩ := headsRun_of ht.2.1 ht.2.2.1 ht.2.2.2 hs
  obtain ⟨hA', hB'⟩ := headsRun_of ht'.2.1 ht'.2.2.1 ht'.2.2.2 hs'
  have hmm : m = m' := by
    rcases le_total m m' with h | h
    · exact (eq_of_headsRun ht.2.1 ht.2.2.1 ht.2.2.2 hs h hA').2.symm
    · exact (eq_of_headsRun ht'.2.1 ht'.2.2.1 ht'.2.2.2 hs' h hA).2
  subst hmm
  have h₁ := (eq_of_headsRun ht.2.1 ht.2.2.1 ht.2.2.2 hs le_rfl hA').1
  have h₂ := (eq_of_headsRun ht.2.1 ht.2.2.1 ht.2.2.2 hs le_rfl hB').1
  simp only [Prod.mk.injEq, true_and]
  omega

/-- m を固定する（1 ≤ m，2m + 1 ≤ n）。表を H，裏を T とすると，条件を満たす出方は
TᵃHᵐTᵇHᵐTᶜ（a, c ≥ 0，b ≥ 1，a + b + c = n - 2m）と一意に表せる。b' = b - 1 とおくと
(a, b', c) は a + b' + c = n - 2m - 1 の 0 以上の整数解と 1 対 1 に対応するから，その個数は
(n-2m+1)C2 である。ここで出方は，2 つの表の連が a + 1 回目と a + m + b + 1 回目から始まることを
組 (m, a, a + m + b) で表している。 -/
theorem card_fiber {n m : ℕ} (hm : 1 ≤ m) (h : 2 * m + 1 ≤ n) :
    #{t ∈ ((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
      (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n) | t.1 = m} =
      (n - 2 * m + 1).choose 2 := by
  have hsol := NyushiMath.ncard_sum_eq 3 (n - 2 * m - 1)
  rw [show n - 2 * m - 1 + 3 - 1 = n - 2 * m + 1 by omega,
    Nat.choose_symm_of_eq_add (show n - 2 * m + 1 = (n - 2 * m - 1) + 2 by omega)] at hsol
  rw [← hsol, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun t _ ↦ ![t.2.1, t.2.2 - t.2.1 - m - 1, n - t.2.2 - m])
  · intro t ht
    simp only [coe_filter, mem_filter, mem_product, mem_range, Set.mem_ofPred_eq] at ht
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    omega
  · rintro ⟨m₁, a, b⟩ ⟨m₂, a', b'⟩ ht ht' heq
    simp only [coe_filter, mem_filter, mem_product, mem_range, Set.mem_ofPred_eq] at ht ht'
    have h₀ := congrFun heq 0
    have h₁ := congrFun heq 1
    simp at h₀ h₁
    simp only [Prod.mk.injEq]
    omega
  · intro x hx
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_three] at hx
    refine ⟨(m, x 0, x 0 + m + x 1 + 1), ?_, ?_⟩
    · simp only [coe_filter, mem_filter, mem_product, mem_range, Set.mem_ofPred_eq, and_true]
      omega
    · funext i
      fin_cases i <;> simp
      all_goals omega

/-- 条件を満たす出方の個数は，m ごとの個数 (n-2m+1)C2 を 1 ≤ m ≤ (n - 1)/2 の範囲で
足したものである（2 つの表の連の間に裏が 1 回以上入るので 2m + 1 ≤ n）。 -/
theorem card_triples_eq_sum (n : ℕ) :
    #(((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
      (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n)) =
      ∑ m ∈ (range (n + 1)).filter (fun m ↦ 1 ≤ m ∧ 2 * m + 1 ≤ n), (n - 2 * m + 1).choose 2 := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := (range (n + 1)).filter (fun m ↦ 1 ≤ m ∧ 2 * m + 1 ≤ n))]
  · refine sum_congr rfl fun m hm ↦ ?_
    simp only [mem_filter, mem_range] at hm
    exact card_fiber hm.2.1 hm.2.2
  · intro t ht
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at ht
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    omega

/-- n = 2r のとき，j = r - m とおくと Σ_{m=1}^{r-1} (2r-2m+1)C2 = Σ_{j=1}^{r-1} (2j+1)C2
= Σ_{j=1}^{r-1} (2j² + j) = r(r - 1)(4r + 1)/6。 -/
theorem sum_even (r : ℕ) :
    ∑ m ∈ Ico 1 r, (((2 * r - 2 * m + 1).choose 2 : ℕ) : ℝ) = r * (r - 1) * (4 * r + 1) / 6 := by
  -- j = r - m とおく
  have hj : ∑ m ∈ Ico 1 r, (((2 * r - 2 * m + 1).choose 2 : ℕ) : ℝ) =
      ∑ j ∈ Ico 1 r, (((2 * j + 1).choose 2 : ℕ) : ℝ) := by
    apply sum_nbij' (fun m ↦ r - m) (fun j ↦ r - j)
    · intro m hm; simp at hm ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro m hm; simp at hm; omega
    · intro j hj; simp at hj; omega
    · intro m hm
      simp only [mem_Ico] at hm
      congr 3
      omega
  rw [hj]
  rcases r with _ | r
  · simp
  rw [Finset.Ico_add_one_right_eq_Icc]
  -- (2j+1)C2 = 2j² + j
  have hc : ∀ j : ℕ, (((2 * j + 1).choose 2 : ℕ) : ℝ) = 2 * (j : ℝ) ^ 2 + j := fun j ↦ by
    rw [Nat.cast_choose_two]; push_cast; ring
  simp only [hc, sum_add_distrib, ← mul_sum, NyushiMath.sum_Icc_sq, NyushiMath.sum_Icc_id]
  push_cast
  ring

/-- n = 2r + 1 のとき，j = r - m + 1 とおくと Σ_{m=1}^{r} (2r-2m+2)C2 = Σ_{j=1}^{r} (2j)C2
= Σ_{j=1}^{r} (2j² - j) = r(r + 1)(4r - 1)/6。 -/
theorem sum_odd (r : ℕ) :
    ∑ m ∈ Icc 1 r, (((2 * r + 1 - 2 * m + 1).choose 2 : ℕ) : ℝ) =
      r * (r + 1) * (4 * r - 1) / 6 := by
  -- j = r - m + 1 とおく
  have hj : ∑ m ∈ Icc 1 r, (((2 * r + 1 - 2 * m + 1).choose 2 : ℕ) : ℝ) =
      ∑ j ∈ Icc 1 r, (((2 * j).choose 2 : ℕ) : ℝ) := by
    apply sum_nbij' (fun m ↦ r + 1 - m) (fun j ↦ r + 1 - j)
    · intro m hm; simp at hm ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro m hm; simp at hm; omega
    · intro j hj; simp at hj; omega
    · intro m hm
      simp only [mem_Icc] at hm
      congr 3
      omega
  rw [hj]
  -- (2j)C2 = 2j² - j
  have hc : ∀ j : ℕ, (((2 * j).choose 2 : ℕ) : ℝ) = 2 * (j : ℝ) ^ 2 - j := fun j ↦ by
    rw [Nat.cast_choose_two]; push_cast; ring
  simp only [hc, sum_sub_distrib, ← mul_sum, NyushiMath.sum_Icc_sq, NyushiMath.sum_Icc_id]
  ring

/-- 求める確率は，n が偶数なら n(n - 2)(2n + 1)/(3·2^(n+3))，
奇数なら (n - 1)(n + 1)(2n - 3)/(3·2^(n+3)) である。 -/
theorem main (n : ℕ) :
    (Even n → p n = n * (n - 2) * (2 * n + 1) / (3 * 2 ^ (n + 3))) ∧
      (Odd n → p n = (n - 1) * (n + 1) * (2 * n - 3) / (3 * 2 ^ (n + 3))) := by
  unfold p
  rw [ncard_eq, card_triples_eq_sum]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · -- n = 2r のとき，m の範囲は 1 ≤ m ≤ r - 1
    subst hr
    have hm : (range (r + r + 1)).filter (fun m ↦ 1 ≤ m ∧ 2 * m + 1 ≤ r + r) = Ico 1 r := by
      ext m; simp; omega
    have hs := sum_even r
    rw [show 2 * r = r + r by ring] at hs
    rw [hm]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [hs]
    field_simp
    ring
  · -- n = 2r + 1 のとき，m の範囲は 1 ≤ m ≤ r
    subst hr
    have hm : (range (2 * r + 1 + 1)).filter (fun m ↦ 1 ≤ m ∧ 2 * m + 1 ≤ 2 * r + 1) =
        Icc 1 r := by
      ext m; simp; omega
    rw [hm]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [sum_odd r]
    field_simp
    ring

namespace Alt.Recursion

/-- a + 1 < b を満たす 0 ≤ a, b ≤ n + 1 の組 (a, b) の個数の 2 倍は n(n + 1)
（個数は (n + 1)C2）。 -/
theorem card_pairs (n : ℕ) :
    2 * #(((range (n + 2)) ×ˢ (range (n + 2))).filter (fun q : ℕ × ℕ ↦ q.1 + 1 < q.2)) =
      n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [← card_filter_add_card_filter_not (fun q : ℕ × ℕ ↦ q.2 = n + 2), filter_filter,
      filter_filter]
    have h₁ : #(((range (n + 3)) ×ˢ (range (n + 3))).filter
        (fun q : ℕ × ℕ ↦ q.1 + 1 < q.2 ∧ q.2 = n + 2)) = n + 1 := by
      rw [← card_range (n + 1)]
      apply card_nbij' (fun q ↦ q.1) (fun a ↦ (a, n + 2))
      · intro q hq; simp at hq ⊢; omega
      · intro a ha; simp at ha ⊢; omega
      · intro q hq
        simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hq ⊢
        ext <;> simp; omega
      · intro a ha; simp
    have h₂ : ((range (n + 3)) ×ˢ (range (n + 3))).filter
        (fun q : ℕ × ℕ ↦ q.1 + 1 < q.2 ∧ ¬q.2 = n + 2) =
        ((range (n + 2)) ×ˢ (range (n + 2))).filter (fun q : ℕ × ℕ ↦ q.1 + 1 < q.2) := by
      ext q; simp; omega
    rw [h₁, h₂, mul_add, ih]
    ring

/-- 1 ≤ m，a + m < b，b + m ≤ n + 2 を満たす (m, a, b) は，m ≥ 2 のもの（(m - 1, a, b - 1) により
n 回の場合と 1 対 1 に対応）と m = 1 のもの（a + 1 < b ≤ n + 1 を満たす (a, b) と対応）に分かれる。 -/
theorem card_succ_succ (n : ℕ) :
    #(((range (n + 3)) ×ˢ (range (n + 3)) ×ˢ (range (n + 3))).filter
      (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n + 2)) =
    #(((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
      (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n)) +
    #(((range (n + 2)) ×ˢ (range (n + 2))).filter (fun q : ℕ × ℕ ↦ q.1 + 1 < q.2)) := by
  rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ ↦ t.1 = 1), filter_filter,
    filter_filter, add_comm]
  congr 1
  · apply card_nbij' (fun t ↦ (t.1 - 1, t.2.1, t.2.2 - 1)) (fun t ↦ (t.1 + 1, t.2.1, t.2.2 + 1))
    · intro t ht; simp at ht ⊢; omega
    · intro t ht; simp at ht ⊢; omega
    · intro t ht
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at ht ⊢
      ext <;> simp <;> omega
    · intro t ht; simp
  · apply card_nbij' (fun t ↦ (t.2.1, t.2.2)) (fun q ↦ (1, q.1, q.2))
    · intro t ht; simp at ht ⊢; omega
    · intro q hq; simp at hq ⊢; omega
    · intro t ht
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, Prod.mk.eta] at ht ⊢
      ext <;> simp; omega
    · intro q hq; simp

/-- 1 ≤ m，a + m < b，b + m ≤ n を満たす (m, a, b) の個数は，n が偶数なら n(n - 2)(2n + 1)/24，
奇数なら (n - 1)(n + 1)(2n - 3)/24。 -/
theorem card_triples (n : ℕ) :
    (Even n → (#(((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
      (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n)) : ℚ) =
        n * (n - 2) * (2 * n + 1) / 24) ∧
    (Odd n → (#(((range (n + 1)) ×ˢ (range (n + 1)) ×ˢ (range (n + 1))).filter
      (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ n)) : ℚ) =
        (n - 1) * (n + 1) * (2 * n - 3) / 24) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨fun _ ↦ by simp, fun h ↦ absurd h (by decide)⟩
  | one =>
    refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
    rw [show #(((range 2) ×ˢ (range 2) ×ˢ (range 2)).filter
      (fun t : ℕ × ℕ × ℕ ↦ 1 ≤ t.1 ∧ t.2.1 + t.1 < t.2.2 ∧ t.2.2 + t.1 ≤ 1)) = 0 by decide]
    norm_num
  | more n ih _ =>
    have hp : (#(((range (n + 2)) ×ˢ (range (n + 2))).filter
        (fun q : ℕ × ℕ ↦ q.1 + 1 < q.2)) : ℚ) = n * (n + 1) / 2 := by
      have := card_pairs n
      rw [eq_div_iff (by norm_num)]
      exact_mod_cast (by linarith : _)
    rw [card_succ_succ, Nat.cast_add, hp]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [ih.1 (by simpa [Nat.even_add] using h)]
      push_cast; ring
    · rw [ih.2 (by simpa [Nat.odd_add] using h)]
      push_cast; ring

/-- 別解（漸化式）：求める確率は，n が偶数なら n(n - 2)(2n + 1)/(3·2^(n+3))，
奇数なら (n - 1)(n + 1)(2n - 3)/(3·2^(n+3)) である。 -/
theorem main (n : ℕ) :
    (Even n → p n = n * (n - 2) * (2 * n + 1) / (3 * 2 ^ (n + 3))) ∧
      (Odd n → p n = (n - 1) * (n + 1) * (2 * n - 3) / (3 * 2 ^ (n + 3))) := by
  obtain ⟨h₁, h₂⟩ := card_triples n
  unfold p
  rw [ncard_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h₁ h]; field_simp; ring
  · rw [h₂ h]; field_simp; ring

end Alt.Recursion

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem03
