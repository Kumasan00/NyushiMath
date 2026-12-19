module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem04

open Real

/-- f(x) = eˣ - (x + 1) の導関数は f'(x) = eˣ - 1。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt (fun x ↦ exp x - (x + 1)) (exp x - 1) x := by
  exact (hasDerivAt_exp x).fun_sub ((hasDerivAt_id' x).add_const 1)

/-- f は x ≧ 0 で増加する（f'(x) = eˣ - 1 ≧ 0）。 -/
theorem monotoneOn_f : MonotoneOn (fun x ↦ exp x - (x + 1)) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_f x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_f x).deriv, sub_nonneg]
  exact one_le_exp hx.out.le

/-- f は x ≦ 0 で減少する（f'(x) = eˣ - 1 ≦ 0）。 -/
theorem antitoneOn_f : AntitoneOn (fun x ↦ exp x - (x + 1)) (Set.Iic 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (fun x _ ↦ (hasDerivAt_f x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_f x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_f x).deriv, sub_nonpos]
  exact exp_le_one_iff.2 hx.out.le

/-- (1) 実数 x に対して，eˣ ≧ x + 1。 -/
theorem part1 (x : ℝ) : x + 1 ≤ exp x := by
  -- f(x) = eˣ - (x + 1) は x = 0 で最小値 0 をとる
  have h0 : exp 0 - (0 + 1) = 0 := by simp
  rcases le_total 0 x with hx | hx
  · have := monotoneOn_f (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
    simp only at this
    linarith
  · have := antitoneOn_f (Set.mem_Iic.2 hx) (Set.mem_Iic.2 le_rfl) hx
    simp only at this
    linarith

/-- 数列 {aₙ} の定義：a₁ = 1，aₙ = n/(n - 1) · (1 - 1/(3n))³ · a_{n-1} (n = 2, 3, 4, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ ∀ n ≥ 2, a n = (n : ℝ) / (n - 1) * (1 - 1 / (3 * n)) ^ 3 * a (n - 1)

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  refine ⟨fun n ↦ Nat.rec (1 : ℝ) (fun k ak ↦ if k = 0 then 1 else
    ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) - 1) * (1 - 1 / (3 * ((k + 1 : ℕ) : ℝ))) ^ 3 * ak) n,
    by simp, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : k ≠ 0 := by omega
  simp only [hk, ite_false, Nat.add_sub_cancel]

/-- n ≧ 1 に対して aₙ > 0（数学的帰納法）。 -/
theorem pos {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  induction n, hn using Nat.le_induction with
  | base => rw [ha.1]; exact one_pos
  | succ k hk ih =>
    rw [ha.2 (k + 1) (by omega), Nat.add_sub_cancel]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    have h1 : 0 < ((k : ℝ) + 1) / (k + 1 - 1) := by
      apply div_pos <;> linarith
    have h2 : 0 < 1 - 1 / (3 * ((k : ℝ) + 1)) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    exact mul_pos (mul_pos h1 (pow_pos h2 3)) ih

/-- n ≧ 2 のとき，n/(n - 1) · (1 - 1/(3n))³ - 1 = (9n - 1)/(27n²(n - 1)) > 0。 -/
theorem one_lt_coeff {n : ℕ} (hn : 2 ≤ n) : 1 < (n : ℝ) / (n - 1) * (1 - 1 / (3 * n)) ^ 3 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := h1.ne'
  have h : (n : ℝ) / (n - 1) * (1 - 1 / (3 * n)) ^ 3 - 1 =
      (9 * n - 1) / (27 * n ^ 2 * (n - 1)) := by
    field_simp
    ring
  have : 0 < (9 * (n : ℝ) - 1) / (27 * n ^ 2 * (n - 1)) := by
    apply div_pos <;> nlinarith
  linarith

/-- n ≧ 2 のとき，(1/(3n(n - 1)) + 1) - n/(n - 1) · (1 - 1/(3n))³ = 1/(27n²(n - 1)) > 0。 -/
theorem coeff_lt {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / (n - 1) * (1 - 1 / (3 * n)) ^ 3 < 1 / (3 * n * (n - 1)) + 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := h1.ne'
  have h : (1 / (3 * n * (n - 1)) + 1) - (n : ℝ) / (n - 1) * (1 - 1 / (3 * n)) ^ 3 =
      1 / (27 * n ^ 2 * (n - 1)) := by
    field_simp
    ring
  have : 0 < 1 / (27 * (n : ℝ) ^ 2 * (n - 1)) := by
    apply div_pos one_pos; positivity
  linarith

/-- (2) (i) n = 2, 3, 4, … に対して，1 < aₙ/a_{n-1} < e^{1/(3n(n-1))}。 -/
theorem part2_1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 2 ≤ n) :
    1 < a n / a (n - 1) ∧ a n / a (n - 1) < exp (1 / (3 * n * (n - 1))) := by
  have hpos := pos ha (n := n - 1) (by omega)
  have hq : a n / a (n - 1) = (n : ℝ) / (n - 1) * (1 - 1 / (3 * n)) ^ 3 := by
    rw [ha.2 n hn, mul_div_assoc, div_self hpos.ne', mul_one]
  rw [hq]
  exact ⟨one_lt_coeff hn, (coeff_lt hn).trans_le (by linarith [part1 (1 / (3 * n * (n - 1)))])⟩

/-- n ≧ 2 に対して，1 < aₙ < e^{(1/3)(1 - 1/n)}（(2) (i) の不等式を辺々かけ合わせる）。 -/
theorem one_lt_and_lt_exp {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 2 ≤ n) :
    1 < a n ∧ a n < exp (1 / 3 * (1 - 1 / n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := part2_1 ha le_rfl
    rw [show 2 - 1 = 1 from rfl, ha.1, div_one] at h
    refine ⟨h.1, h.2.trans_eq ?_⟩
    norm_num
  | succ k hk ih =>
    have h := part2_1 ha (n := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    have hpos : 0 < a k := by linarith [ih.1]
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
    have heq : a (k + 1) = a (k + 1) / a k * a k := by
      rw [div_mul_cancel₀ _ hpos.ne']
    rw [heq]
    constructor
    · nlinarith [h.1, ih.1]
    · calc a (k + 1) / a k * a k
          < exp (1 / (3 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1))) *
              exp (1 / 3 * (1 - 1 / k)) :=
            mul_lt_mul'' h.2 ih.2 (by linarith [h.1]) hpos.le
        _ = exp (1 / 3 * (1 - 1 / ((k + 1 : ℕ) : ℝ))) := by
            rw [← exp_add]
            congr 1
            push_cast
            rw [add_sub_cancel_right]
            field_simp
            ring

/-- (2) (ii) n = 1, 2, 3, … に対して，1 ≦ aₙ < e^{1/3}。 -/
theorem part2_2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ a n ∧ a n < exp (1 / 3) := by
  rcases hn.eq_or_lt with rfl | hn
  · -- n = 1 のとき a₁ = 1 = e⁰ < e^{1/3}
    rw [ha.1]
    exact ⟨le_rfl, one_lt_exp_iff.2 (by norm_num)⟩
  · -- n ≧ 2 のとき e^{(1/3)(1 - 1/n)} < e^{1/3}
    have h := one_lt_and_lt_exp ha hn
    refine ⟨h.1.le, h.2.trans (exp_lt_exp.2 ?_)⟩
    have : (0 : ℝ) < 1 / n := by
      apply div_pos one_pos; exact_mod_cast (by omega : 0 < n)
    linarith

end NyushiMath.YNU.Y2025.Science.Problem04
