module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem03/README.md)

コインを L 回投げた結果を `s : Fin L → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem03

open Finset Filter Topology

/-- コインを L 回投げて結果が s となる確率：各回の確率（表は p，裏は 1 - p）の積。 -/
def prob (p : ℝ) {L : ℕ} (s : Fin L → Bool) : ℝ := ∏ i, if s i then p else 1 - p

/-- 投げた結果の列 l（先頭が1回目）の最後の回でゲームが終了する：最後の2回が続けて裏で，
最後の1回を除いた部分には2回続けて裏が出たところがない。 -/
def EndsAtLast (l : List Bool) : Prop :=
  [false, false] <:+ l ∧ ¬[false, false] <:+: l.dropLast

open Classical in
/-- ゲームが L 回目で終わり，そのとき n 点（表が n 回出た）となる確率：そのような結果の確率の和。 -/
noncomputable def probEnd (p : ℝ) (n L : ℕ) : ℝ :=
  ∑ s : Fin L → Bool with EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = n, prob p s

/-- Q の条件：Q_n はゲームが終わったときに n 点となっている確率，すなわちゲームが L 回目で終わり
n 点となる確率の，L = 0, 1, 2, … についての和。 -/
def IsQ (p : ℝ) (Q : ℕ → ℝ) : Prop := ∀ n, HasSum (probEnd p n) (Q n)

/-- 1回目が b，2回目以降が t となる確率は，1回目の確率と2回目以降の確率の積。 -/
theorem prob_cons (p : ℝ) {L : ℕ} (b : Bool) (t : Fin L → Bool) :
    prob p (Fin.cons b t : Fin (L + 1) → Bool) = (if b then p else 1 - p) * prob p t := by
  simp [prob, Fin.prod_univ_succ]

/-- 1回目の結果で場合分けする：1回目が表（確率 p）か裏（確率 1 - p）かで和を分ける。 -/
theorem sum_prob_succ (p : ℝ) (L : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ∑ s : Fin (L + 1) → Bool with P (List.ofFn s), prob p s =
      p * ∑ t : Fin L → Bool with P (true :: List.ofFn t), prob p t +
        (1 - p) * ∑ t : Fin L → Bool with P (false :: List.ofFn t), prob p t := by
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [prob_cons, List.ofFn_succ, mul_ite]

/-- 投げた回数が 0 回ではゲームは終わらない。 -/
theorem not_endsAtLast_nil : ¬EndsAtLast [] := by unfold EndsAtLast; decide

/-- 投げた回数が 1 回ではゲームは終わらない。 -/
theorem not_endsAtLast_singleton (b : Bool) : ¬EndsAtLast [b] := by
  unfold EndsAtLast
  cases b <;> decide

/-- 1回目が表のとき，ゲームが終わる条件は2回目以降の列について終わる条件と同じ。 -/
theorem endsAtLast_true_cons (l : List Bool) : EndsAtLast (true :: l) ↔ EndsAtLast l := by
  cases l with
  | nil => unfold EndsAtLast; decide
  | cons a l =>
    simp [EndsAtLast, List.suffix_cons_iff, List.infix_cons_iff, List.dropLast_cons_cons]

/-- 1回目が裏，2回目が表のとき，ゲームが終わる条件は3回目以降の列について終わる条件と同じ。 -/
theorem endsAtLast_false_true_cons (l : List Bool) :
    EndsAtLast (false :: true :: l) ↔ EndsAtLast l := by
  rw [← endsAtLast_true_cons l]
  cases l with
  | nil => unfold EndsAtLast; decide
  | cons a l =>
    simp [EndsAtLast, List.suffix_cons_iff, List.infix_cons_iff, List.dropLast_cons_cons]

/-- 1回目と2回目が続けて裏のとき，ゲームは2回目で終わる。 -/
theorem endsAtLast_false_false_cons (l : List Bool) :
    EndsAtLast (false :: false :: l) ↔ l = [] := by
  cases l with
  | nil => unfold EndsAtLast; decide
  | cons a l =>
    simp [EndsAtLast, List.infix_cons_iff, List.dropLast_cons_cons]

open Classical in
/-- 投げた回数が 2 回未満ではゲームは終わらない。 -/
theorem sum_eq_zero_of_lt_two (p : ℝ) (n : ℕ) {L : ℕ} (hL : L < 2) :
    ∑ s : Fin L → Bool with EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = n,
      prob p s = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ absurd (Finset.mem_filter.1 hs).2.1 ?_
  interval_cases L
  · simpa using not_endsAtLast_nil
  · simpa [List.ofFn_succ] using not_endsAtLast_singleton (s 0)

open Classical in
/-- 0 点で終わるのは，1回目から裏が2回続いて2回目で終わるときに限る。 -/
theorem sum_add_two_zero (p : ℝ) (L : ℕ) :
    ∑ s : Fin (L + 2) → Bool with EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = 0,
      prob p s = if L = 0 then (1 - p) ^ 2 else 0 := by
  rw [sum_prob_succ p (L + 1) (fun l ↦ EndsAtLast l ∧ l.count true = 0),
    sum_prob_succ p L (fun l ↦ EndsAtLast (false :: l) ∧ (false :: l).count true = 0)]
  simp only [List.ofFn_succ, endsAtLast_true_cons, List.count_cons_self, List.count_cons,
    List.count_ofFn, beq_true, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff, mem_univ,
    Bool.not_eq_true, forall_const, ite_eq_right_iff, one_ne_zero, imp_false, and_false,
    filter_false, sum_empty, mul_zero, endsAtLast_false_true_cons, Bool.false_eq_true,
    not_false_eq_true, endsAtLast_false_false_cons, List.ofFn_eq_nil_iff, zero_add]
  rcases L with _ | L
  · simp [prob]
    ring
  · simp

open Classical in
/-- 1回目で場合分けすると，n + 1 点で終わる確率は，1回目が表で残りで n 点を取るか，
1回目が裏で2回目が表で残りで n 点を取るかの確率の和。 -/
theorem sum_add_two_succ (p : ℝ) (n L : ℕ) :
    ∑ s : Fin (L + 2) → Bool with EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = n + 1,
      prob p s =
      p * ∑ s : Fin (L + 1) → Bool with EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = n,
        prob p s +
      (1 - p) * p * ∑ s : Fin L → Bool with EndsAtLast (List.ofFn s) ∧
        (List.ofFn s).count true = n, prob p s := by
  rw [sum_prob_succ p (L + 1) (fun l ↦ EndsAtLast l ∧ l.count true = n + 1),
    sum_prob_succ p L (fun l ↦ EndsAtLast (false :: l) ∧ (false :: l).count true = n + 1)]
  simp only [List.ofFn_succ, endsAtLast_true_cons, List.count_cons_self, List.count_cons,
    List.count_ofFn, beq_true, Nat.add_right_cancel_iff, endsAtLast_false_true_cons,
    Bool.false_eq_true, endsAtLast_false_false_cons, List.ofFn_eq_nil_iff, add_right_inj]
  rcases L with _ | L <;> simp [@eq_comm ℕ 0] <;> ring

open Classical in
/-- n 点で終わるとき投げた回数は 2n + 2 回以下：2n + 3 回以上投げて n 点で終わる確率は 0。 -/
theorem sum_eq_zero_of_le (p : ℝ) (n : ℕ) :
    ∀ L, 2 * n + 3 ≤ L →
      ∑ s : Fin L → Bool with EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = n,
        prob p s = 0 := by
  induction n with
  | zero =>
    intro L hL
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    rw [sum_add_two_zero, ite_eq_right_iff]
    omega
  | succ n ih =>
    intro L hL
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    rw [sum_add_two_succ, ih (L + 1) (by omega), ih L (by omega)]
    ring

/-- Q_n を定める級数は（有限個の項を除いて 0 なので）収束する。したがって条件を満たす Q が存在する。 -/
theorem exists_isQ (p : ℝ) : ∃ Q, IsQ p Q :=
  ⟨fun n ↦ ∑' L, probEnd p n L, fun n ↦
    (summable_of_ne_finset_zero (s := range (2 * n + 3)) fun L hL ↦
      sum_eq_zero_of_le p n L (by simpa using hL)).hasSum⟩

/-- Q₀ = (1 - p)²：0 点で終わるのは1回目から裏が2回続くときに限る。 -/
theorem Q_zero {p : ℝ} {Q : ℕ → ℝ} (hQ : IsQ p Q) : Q 0 = (1 - p) ^ 2 := by
  refine (hQ 0).unique ?_
  convert hasSum_single (f := probEnd p 0) 2 fun L hL ↦ ?_ using 1
  · rw [probEnd, sum_add_two_zero, ite_eq_left rfl]
  · rcases L with _ | _ | L
    · exact sum_eq_zero_of_lt_two p 0 (by omega)
    · exact sum_eq_zero_of_lt_two p 0 (by omega)
    · rw [probEnd, sum_add_two_zero, ite_eq_right_iff]
      omega

/-- Q_{n+1} = p Q_n + p(1 - p) Q_n：1回目が表のときと，1回目が裏で2回目が表のときに分ける。 -/
theorem Q_succ {p : ℝ} {Q : ℕ → ℝ} (hQ : IsQ p Q) (n : ℕ) :
    Q (n + 1) = p * Q n + p * (1 - p) * Q n := by
  -- 3回以上投げて終わる場合：1回目で場合分けした式の各項の和
  have h₁ : HasSum (fun L ↦ probEnd p n (L + 1)) (Q n) := by
    have := (hasSum_nat_add_iff' 1).2 (hQ n)
    rwa [Finset.sum_range_one, probEnd, sum_eq_zero_of_lt_two p n (L := 0) (by norm_num),
      sub_zero] at this
  have h₂ : HasSum (fun L ↦ probEnd p (n + 1) (L + 2)) (p * Q n + (1 - p) * p * Q n) := by
    simp only [probEnd, sum_add_two_succ]
    exact (h₁.mul_left p).add ((hQ n).mul_left _)
  -- 2回以下で n + 1 点で終わることはない
  have h₃ : HasSum (probEnd p (n + 1)) (p * Q n + (1 - p) * p * Q n) := by
    refine (hasSum_nat_add_iff' 2).1 ?_
    rwa [Finset.sum_range_succ, Finset.sum_range_one, probEnd, probEnd,
      sum_eq_zero_of_lt_two p (n + 1) (L := 0) (by norm_num),
      sum_eq_zero_of_lt_two p (n + 1) (L := 1) (by norm_num), add_zero, sub_zero]
  rw [(hQ (n + 1)).unique h₃]
  ring

/-- (1) Q₁ = p(1 - p)²(2 - p)，Q₂ = p²(1 - p)²(2 - p)²。 -/
theorem part1 (p : ℝ) (_hp₀ : 0 < p) (_hp₁ : p < 1) (Q : ℕ → ℝ) (hQ : IsQ p Q) :
    Q 1 = p * (1 - p) ^ 2 * (2 - p) ∧ Q 2 = p ^ 2 * (1 - p) ^ 2 * (2 - p) ^ 2 := by
  have h₁ : Q 1 = p * Q 0 + p * (1 - p) * Q 0 := Q_succ hQ 0
  have h₂ : Q 2 = p * Q 1 + p * (1 - p) * Q 1 := Q_succ hQ 1
  rw [h₂, h₁, Q_zero hQ]
  constructor <;> ring

/-- (2) Qₙ = (1 - p)² pⁿ (2 - p)ⁿ。 -/
theorem part2 (p : ℝ) (_hp₀ : 0 < p) (_hp₁ : p < 1) (Q : ℕ → ℝ) (hQ : IsQ p Q) (n : ℕ) :
    Q n = (1 - p) ^ 2 * p ^ n * (2 - p) ^ n := by
  induction n with
  | zero => rw [Q_zero hQ]; ring
  | succ n ih => rw [Q_succ hQ, ih]; ring

/-- S_N = Σ_{n=0}^{N} (n + 1)xⁿ とおくと，S_N - xS_N = Σ_{n=0}^{N} xⁿ - (N + 1)x^{N+1}。 -/
theorem sum_sub_mul_sum (x : ℝ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (n + 1) * x ^ n - x * ∑ n ∈ range (N + 1), (n + 1) * x ^ n =
      ∑ n ∈ range (N + 1), x ^ n - (N + 1) * x ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun n ↦ x ^ n)]
    push_cast
    linear_combination ih

/-- 等比数列の和の公式を使って (1 - x) で割ると，
S_N = (1 - x^{N+1})/(1 - x)² - (N + 1)x^{N+1}/(1 - x)。 -/
theorem sum_succ_mul_pow_eq {x : ℝ} (hx : x ≠ 1) (N : ℕ) :
    ∑ n ∈ range (N + 1), (n + 1) * x ^ n =
      (1 - x ^ (N + 1)) / (1 - x) ^ 2 - (N + 1) * x ^ (N + 1) / (1 - x) := by
  have h := sum_sub_mul_sum x N
  rw [geom_sum_eq hx] at h
  field_simp
  field_simp at h
  linear_combination -h

/-- lim n xⁿ = 0（問題文が証明なしで使ってよいとする事実）より，(N + 1)x^{N+1} → 0。 -/
theorem tendsto_succ_mul_pow {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun N : ℕ ↦ (N + 1) * x ^ (N + 1)) atTop (𝓝 0) := by
  simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_self_mul_const_pow_of_lt_one hx₀.le hx₁)

/-- (3) 0 < x < 1 のとき，Σ_{n=0}^∞ (n + 1)xⁿ は 1/(1 - x)² に収束する。 -/
theorem part3 (x : ℝ) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun N ↦ ∑ n ∈ range (N + 1), (n + 1) * x ^ n) atTop (𝓝 (1 / (1 - x) ^ 2)) := by
  have hp : Tendsto (fun N : ℕ ↦ x ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hx₀.le hx₁)
  simp_rw [sum_succ_mul_pow_eq hx₁.ne]
  convert ((tendsto_const_nhds.sub hp).div_const ((1 - x) ^ 2)).sub
    ((tendsto_succ_mul_pow hx₀ hx₁).div_const (1 - x)) using 2
  simp

/-- (4) Σ_{n=0}^∞ n Qₙ は p(2 - p)/(1 - p)² に収束する。 -/
theorem part4 (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (Q : ℕ → ℝ) (hQ : IsQ p Q) :
    Tendsto (fun N ↦ ∑ n ∈ range (N + 1), n * Q n) atTop
      (𝓝 (p * (2 - p) / (1 - p) ^ 2)) := by
  have hr₀ : 0 < p * (2 - p) := mul_pos hp₀ (by linarith)
  have hr₁ : p * (2 - p) < 1 := by nlinarith
  have key (N : ℕ) : ∑ n ∈ range (N + 1 + 1), (n : ℝ) * Q n =
      (1 - p) ^ 2 * (p * (2 - p)) * ∑ n ∈ range (N + 1), (n + 1) * (p * (2 - p)) ^ n := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [part2 p hp₀ hp₁ Q hQ, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow]
    ring
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  convert (part3 _ hr₀ hr₁).const_mul ((1 - p) ^ 2 * (p * (2 - p))) using 1
  · exact funext key
  · have : (1 - p) ≠ 0 := by linarith
    rw [show 1 - p * (2 - p) = (1 - p) ^ 2 by ring]
    field_simp

namespace Alt.ChooseGeometric

/-- (3) 別解（負の二項級数）：0 < x < 1 のとき，Σ_{n=0}^∞ (n + 1)xⁿ は 1/(1 - x)² に収束する。 -/
theorem part3 (x : ℝ) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun N ↦ ∑ n ∈ range (N + 1), (n + 1) * x ^ n) atTop (𝓝 (1 / (1 - x) ^ 2)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := x)
    (by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith)
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at h
  exact (tendsto_add_atTop_iff_nat 1).2 h.tendsto_sum_nat

end Alt.ChooseGeometric

namespace Alt.Binomial

/-- 表のたびに，その直前に裏が1回入るか（`true`）入らないか（`false`）を並べた u から作る結果の列：
各表を「裏表」または「表」とし，最後に裏を2回続ける。 -/
def resultOf (u : List Bool) : List Bool :=
  u.flatMap (fun b ↦ if b then [false, true] else [true]) ++ [false, false]

/-- ゲームが終わる結果の列は，裏を2回続けて終わり，それまでの各表の直前に裏が1回入るか入らないかの
どちらかであるもの。 -/
theorem endsAtLast_iff (l : List Bool) : EndsAtLast l ↔ ∃ u, resultOf u = l := by
  constructor
  · intro h
    induction l using List.twoStepInduction with
    | nil => exact absurd h not_endsAtLast_nil
    | singleton b => exact absurd h (not_endsAtLast_singleton b)
    | cons_cons a b l ih₁ ih₂ =>
      cases a with
      | true =>
        obtain ⟨u, hu⟩ := ih₂ b ((endsAtLast_true_cons _).1 h)
        exact ⟨false :: u, by simpa [resultOf] using hu⟩
      | false =>
        cases b with
        | true =>
          obtain ⟨u, hu⟩ := ih₁ ((endsAtLast_false_true_cons l).1 h)
          exact ⟨true :: u, by simpa [resultOf] using hu⟩
        | false => exact ⟨[], by simp [resultOf, (endsAtLast_false_false_cons l).1 h]⟩
  · rintro ⟨u, rfl⟩
    induction u with
    | nil => exact (endsAtLast_false_false_cons []).2 rfl
    | cons b u ih =>
      cases b
      · exact (endsAtLast_true_cons _).2 ih
      · exact (endsAtLast_false_true_cons _).2 ih

/-- 裏を入れる場所が違えば，結果の列も違う。 -/
theorem resultOf_injective : Function.Injective resultOf := by
  intro u
  induction u with
  | nil => rintro (_ | ⟨_ | _, v⟩) h <;> simp [resultOf] at h ⊢
  | cons a u ih =>
    rintro (_ | ⟨b, v⟩) h
    · cases a <;> simp [resultOf] at h
    · cases a <;> cases b
      · exact congrArg _ (ih (by simpa [resultOf] using h))
      · simp [resultOf] at h
      · simp [resultOf] at h
      · exact congrArg _ (ih (by simpa [resultOf] using h))

/-- 表の回数は，裏を入れるか入れないかを決めた場所の数。 -/
theorem count_resultOf (u : List Bool) : (resultOf u).count true = u.length := by
  induction u with
  | nil => simp [resultOf]
  | cons b u ih => cases b <;> simpa [resultOf] using ih

/-- 投げた回数は，表の回数と，途中に入れた裏の回数と，最後の裏2回の和。 -/
theorem length_resultOf (u : List Bool) :
    (resultOf u).length = u.length + 2 + u.count true := by
  induction u with
  | nil => simp [resultOf]
  | cons b u ih => cases b <;> simp [resultOf] at ih ⊢ <;> omega

open Classical in
/-- n 点で終わる列のうち，途中に裏が k 回入る（n + 2 + k 回目で終わる）ものは，
n 回の表から直前に裏を入れる k 回を選ぶので ₙCₖ 通り。 -/
theorem card_endsAtLast (n k : ℕ) :
    #{s : Fin (n + 2 + k) → Bool | EndsAtLast (List.ofFn s) ∧ (List.ofFn s).count true = n} =
      n.choose k := by
  rw [← card_fin n, ← card_powersetCard, card_fin,
    ← card_image_of_injective _ (List.ofFn_injective (n := n + 2 + k)),
    ← card_image_of_injective (powersetCard k univ)
      (f := fun t : Finset (Fin n) ↦ resultOf (List.ofFn fun i ↦ decide (i ∈ t)))
      fun t₁ t₂ h ↦ by
        simpa [funext_iff, Finset.ext_iff] using List.ofFn_injective (resultOf_injective h)]
  congr 1
  ext l
  simp only [mem_image, mem_filter_univ, mem_powersetCard_univ]
  constructor
  · rintro ⟨s, ⟨hs, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := (endsAtLast_iff _).1 hs
    have hk := length_resultOf u
    rw [← hu, count_resultOf] at hn
    subst hn
    rw [hu, List.length_ofFn, Nat.add_left_cancel_iff] at hk
    refine ⟨univ.filter fun i ↦ u.get i = true, ?_, ?_⟩
    · rw [hk, ← List.count_ofFn, List.ofFn_get]
    · rw [← hu]
      simp
  · rintro ⟨t, ht, rfl⟩
    have hl := length_resultOf (List.ofFn fun i ↦ decide (i ∈ t))
    have hc : (List.ofFn fun i ↦ decide (i ∈ t)).count true = k := by
      simpa [List.count_ofFn] using ht
    rw [List.length_ofFn, hc] at hl
    have hs : List.ofFn (fun i ↦ (resultOf (List.ofFn fun i ↦ decide (i ∈ t))).get
        (i.cast hl.symm)) = resultOf (List.ofFn fun i ↦ decide (i ∈ t)) :=
      List.ext_get (by simp [hl]) (by simp)
    refine ⟨_, ⟨?_, ?_⟩, hs⟩ <;> rw [hs]
    · exact (endsAtLast_iff _).2 ⟨_, rfl⟩
    · rw [count_resultOf, List.length_ofFn]

/-- 表が n 回，裏が k + 2 回出る列の確率は，どの列でも pⁿ(1 - p)ᵏ(1 - p)²。 -/
theorem prob_eq (p : ℝ) {n k : ℕ} (s : Fin (n + 2 + k) → Bool)
    (hs : (List.ofFn s).count true = n) : prob p s = p ^ n * (1 - p) ^ k * (1 - p) ^ 2 := by
  rw [List.count_ofFn] at hs
  have hs' : #{i | ¬s i = true} = k + 2 := by
    have := card_filter_add_card_filter_not (s := univ) fun i ↦ s i = true
    rw [card_fin] at this
    omega
  rw [prob, prod_ite, prod_const, prod_const, hs, hs', pow_add, mul_assoc]

open Classical in
/-- 途中に裏が k 回入って n 点で終わる確率は ₙCₖ pⁿ(1 - p)ᵏ(1 - p)²。 -/
theorem probEnd_eq (p : ℝ) (n k : ℕ) :
    probEnd p n (n + 2 + k) = n.choose k * (p ^ n * (1 - p) ^ k * (1 - p) ^ 2) := by
  rw [probEnd, sum_congr rfl fun s hs ↦ prob_eq p s (mem_filter.1 hs).2.2, sum_const,
    card_endsAtLast, nsmul_eq_mul]

open Classical in
/-- n 点で終わるには，表 n 回と最後の裏2回の n + 2 回以上投げる。 -/
theorem probEnd_eq_zero (p : ℝ) {n L : ℕ} (hL : L < n + 2) : probEnd p n L = 0 := by
  refine sum_eq_zero fun s hs ↦ ?_
  obtain ⟨h, hn⟩ := (mem_filter.1 hs).2
  obtain ⟨u, hu⟩ := (endsAtLast_iff _).1 h
  have hl := length_resultOf u
  rw [← hu, count_resultOf] at hn
  rw [hu, List.length_ofFn] at hl
  omega

/-- 途中に入る裏の回数 k で分けると，Qₙ = Σ_{k=0}^{n} ₙCₖ pⁿ(1 - p)ᵏ(1 - p)²。 -/
theorem Q_eq_sum {p : ℝ} {Q : ℕ → ℝ} (hQ : IsQ p Q) (n : ℕ) :
    Q n = ∑ k ∈ range (n + 1), n.choose k * (p ^ n * (1 - p) ^ k * (1 - p) ^ 2) := by
  have h := (hasSum_nat_add_iff' (n + 2)).2 (hQ n)
  rw [sum_eq_zero fun L hL ↦ probEnd_eq_zero p (mem_range.1 hL), sub_zero] at h
  simp_rw [add_comm _ (n + 2), probEnd_eq] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
  rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, zero_mul]

/-- (2) 別解（二項定理）：Qₙ = (1 - p)² pⁿ (2 - p)ⁿ。 -/
theorem part2 (p : ℝ) (_hp₀ : 0 < p) (_hp₁ : p < 1) (Q : ℕ → ℝ) (hQ : IsQ p Q) (n : ℕ) :
    Q n = (1 - p) ^ 2 * p ^ n * (2 - p) ^ n := by
  rw [Q_eq_sum hQ, show 2 - p = (1 - p) + 1 by ring, add_pow, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [one_pow]
  ring

end Alt.Binomial

namespace Alt.Derivative

/-- 等比数列の和 Σ_{n=0}^{N} x^{n+1} = (x - x^{N+2})/(1 - x) の両辺を微分すると，
Σ_{n=0}^{N} (n + 1)xⁿ = {1 - (N + 2)x^{N+1} + (N + 1)x^{N+2}}/(1 - x)²。 -/
theorem sum_succ_mul_pow_eq {x : ℝ} (hx : x ≠ 1) (N : ℕ) :
    ∑ n ∈ range (N + 1), (n + 1) * x ^ n =
      (1 - (N + 2) * x ^ (N + 1) + (N + 1) * x ^ (N + 2)) / (1 - x) ^ 2 := by
  -- 左辺：項ごとに微分する
  have h₁ : HasDerivAt (fun y : ℝ ↦ ∑ n ∈ range (N + 1), y ^ (n + 1))
      (∑ n ∈ range (N + 1), (n + 1) * x ^ n) x :=
    HasDerivAt.fun_sum fun n _ ↦ by simpa using hasDerivAt_pow (n + 1) x
  -- 右辺：商の微分
  have h₂ : HasDerivAt (fun y : ℝ ↦ (y - y ^ (N + 2)) / (1 - y))
      (((1 - (N + 2) * x ^ (N + 1)) * (1 - x) - (x - x ^ (N + 2)) * (-1)) / (1 - x) ^ 2) x := by
    refine HasDerivAt.fun_div ?_ ((hasDerivAt_id x).const_sub 1) (sub_ne_zero.2 hx.symm)
    simpa using (hasDerivAt_id' x).fun_sub (hasDerivAt_pow (N + 2) x)
  -- x の近く（y ≠ 1）で2つの関数は等しい
  have h₃ : (fun y : ℝ ↦ ∑ n ∈ range (N + 1), y ^ (n + 1)) =ᶠ[𝓝 x]
      fun y ↦ (y - y ^ (N + 2)) / (1 - y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [eq_div_iff (sub_ne_zero.2 (Ne.symm hy))]
    simp_rw [pow_succ', ← mul_sum]
    linear_combination y * geom_sum_mul_neg y (N + 1)
  rw [h₁.unique (h₂.congr_of_eventuallyEq h₃)]
  ring

/-- (3) 別解（等比数列の和の微分）：0 < x < 1 のとき，Σ_{n=0}^∞ (n + 1)xⁿ は 1/(1 - x)² に収束する。 -/
theorem part3 (x : ℝ) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun N ↦ ∑ n ∈ range (N + 1), (n + 1) * x ^ n) atTop (𝓝 (1 / (1 - x) ^ 2)) := by
  have hp : Tendsto (fun N : ℕ ↦ x ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hx₀.le hx₁)
  have hq := tendsto_succ_mul_pow hx₀ hx₁
  simp_rw [sum_succ_mul_pow_eq hx₁.ne]
  -- (N + 2)x^{N+1} = (N + 1)x^{N+1} + x^{N+1}，(N + 1)x^{N+2} = (N + 1)x^{N+1}・x
  convert (((hq.add hp).const_sub 1).add (hq.mul_const x)).div_const ((1 - x) ^ 2) using 2
  · ring
  · simp

end Alt.Derivative

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem03
