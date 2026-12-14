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

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem03
