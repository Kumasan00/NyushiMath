module

public import Mathlib

/-!
# 京都府立医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem03

open Filter Topology

/-- 関数 fₙ(x)（x > 0）の定義：f₁(x) = log(1 + x)，f_{n+1}(x) = f₁(fₙ(x)) (n = 1, 2, 3, …)。 -/
def IsF (f : ℕ → ℝ → ℝ) : Prop :=
  (∀ x > 0, f 1 x = Real.log (1 + x)) ∧ ∀ n ≥ 1, ∀ x > 0, f (n + 1) x = f 1 (f n x)

/-- x > 0 のとき x - x²/2 < log(1 + x)。g(x) = log(1 + x) - (x - x²/2) は g'(x) = x²/(1 + x) > 0 で
単調に増加し，g(0) = 0 である。 -/
theorem lt_log_one_add {x : ℝ} (hx : 0 < x) : x - x ^ 2 / 2 < Real.log (1 + x) := by
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2))
      (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1 : 1 + t ≠ 0 := by positivity
    convert! (((hasDerivAt_id t).const_add 1).log h1).sub
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)) using 1
    simp only [id]
    field_simp
    ring
  have hmono : StrictMonoOn (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hd t ht.le).deriv]
    positivity
  have := hmono Set.self_mem_Ici hx.le hx
  norm_num at this
  linarith

/-- x > 0 のとき log(1 + x) < x - x²/2 + x³/3。h(x) = (x - x²/2 + x³/3) - log(1 + x) は
h'(x) = x³/(1 + x) > 0 で単調に増加し，h(0) = 0 である。 -/
theorem log_one_add_lt {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) < x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t))
      (t ^ 3 / (1 + t)) t := fun t ht ↦ by
    have h1 : 1 + t ≠ 0 := by positivity
    convert! (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((hasDerivAt_id t).pow 3).div_const 3)).sub
      (((hasDerivAt_id t).const_add 1).log h1) using 1
    simp only [id]
    field_simp
    ring
  have hmono : StrictMonoOn (fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t))
      (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hd t ht.le).deriv]
    positivity
  have := hmono Set.self_mem_Ici hx.le hx
  norm_num at this
  linarith

/-- (1) x > 0 のとき，x - x²/2 < f₁(x) < x - x²/2 + x³/3。 -/
theorem part1 {f : ℕ → ℝ → ℝ} (hf : IsF f) {x : ℝ} (hx : 0 < x) :
    x - x ^ 2 / 2 < f 1 x ∧ f 1 x < x - x ^ 2 / 2 + x ^ 3 / 3 := by
  rw [hf.1 x hx]
  exact ⟨lt_log_one_add hx, log_one_add_lt hx⟩

/-- x > 0 のとき fₙ(x) > 0（n についての帰納法。y > 0 ならば log(1 + y) > 0）。 -/
theorem f_pos {f : ℕ → ℝ → ℝ} (hf : IsF f) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < f n x := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hf.1 x hx]
    exact Real.log_pos (by linarith)
  | succ n hn ih =>
    rw [hf.2 n hn x hx, hf.1 _ ih]
    exact Real.log_pos (by linarith)

/-- x → ∞ のとき x² g(x) - x が有限の値に収束するならば，x g(x) → 1
（x g(x) - 1 = (x² g(x) - x)/x → 0）。 -/
theorem tendsto_mul_of_tendsto {g : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun x ↦ x ^ 2 * g x - x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ x * g x) atTop (𝓝 1) := by
  have h0 := (h.div_atTop tendsto_id).add_const 1
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [id]
  field_simp
  ring

/-- (2) の n = 1 の場合：(1) で x を 1/x に置き換えると
-1/2 < x² f₁(1/x) - x < -1/2 + 1/(3x) となり，はさみうちの原理から極限は -1/2。 -/
theorem tendsto_one {f : ℕ → ℝ → ℝ} (hf : IsF f) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * f 1 (1 / x) - x) atTop (𝓝 (-(1 / 2))) := by
  have hr : Tendsto (fun x : ℝ ↦ -(1 / 2) + 1 / 3 / x) atTop (𝓝 (-(1 / 2))) := by
    simpa only [add_zero, id] using
      (tendsto_const_nhds (x := (1 / 3 : ℝ))).div_atTop tendsto_id |>.const_add (-(1 / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := mul_lt_mul_of_pos_left (part1 hf (one_div_pos.2 hx)).1 (pow_pos hx 2)
    have e : x ^ 2 * (1 / x - (1 / x) ^ 2 / 2) = x - 1 / 2 := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have h := mul_lt_mul_of_pos_left (part1 hf (one_div_pos.2 hx)).2 (pow_pos hx 2)
    have e : x ^ 2 * (1 / x - (1 / x) ^ 2 / 2 + (1 / x) ^ 3 / 3) = x - 1 / 2 + 1 / 3 / x := by
      field_simp
    linarith

/-- (2) の帰納法の1段：x² fₙ(1/x) - x → c ならば x² f_{n+1}(1/x) - x → c - 1/2。
(1) で x を fₙ(1/x) に置き換えて x² を掛け，x fₙ(1/x) → 1 とはさみうちの原理を使う。 -/
theorem tendsto_succ {f : ℕ → ℝ → ℝ} (hf : IsF f) {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (h : Tendsto (fun x : ℝ ↦ x ^ 2 * f n (1 / x) - x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * f (n + 1) (1 / x) - x) atTop (𝓝 (c - 1 / 2)) := by
  have h1 := tendsto_mul_of_tendsto h
  -- 左辺：x² fₙ(1/x) - x - (x fₙ(1/x))²/2 → c - 1/2
  have hl : Tendsto (fun x : ℝ ↦ x ^ 2 * f n (1 / x) - x - (x * f n (1 / x)) ^ 2 / 2) atTop
      (𝓝 (c - 1 / 2)) := by
    simpa only [one_pow] using h.sub ((h1.pow 2).div_const 2)
  -- 右辺：左辺に (x fₙ(1/x))³/3 / x → 0 を加えたもの
  have hr : Tendsto (fun x : ℝ ↦ x ^ 2 * f n (1 / x) - x - (x * f n (1 / x)) ^ 2 / 2 +
      (x * f n (1 / x)) ^ 3 / 3 / x) atTop (𝓝 (c - 1 / 2)) := by
    simpa only [add_zero, id] using hl.add (((h1.pow 3).div_const 3).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' := one_div_pos.2 hx
    rw [hf.2 n hn _ hx']
    have h := mul_lt_mul_of_pos_left (part1 hf (f_pos hf hn hx')).1 (pow_pos hx 2)
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' := one_div_pos.2 hx
    rw [hf.2 n hn _ hx']
    have h := mul_lt_mul_of_pos_left (part1 hf (f_pos hf hn hx')).2 (pow_pos hx 2)
    have e : (x * f n (1 / x)) ^ 3 / 3 / x = x ^ 2 * (f n (1 / x) ^ 3 / 3) := by
      field_simp
    linarith

/-- (2) 自然数 n (n ≥ 1) に対して，x → ∞ のとき x² fₙ(1/x) - x → -n/2。 -/
theorem part2 {f : ℕ → ℝ → ℝ} (hf : IsF f) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * f n (1 / x) - x) atTop (𝓝 (-(n / 2 : ℝ))) := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_one] using tendsto_one hf
  | succ n hn ih =>
    have e : -(((n + 1 : ℕ) : ℝ) / 2) = -((n : ℝ) / 2) - 1 / 2 := by
      push_cast
      ring
    rw [e]
    exact tendsto_succ hf hn ih

end NyushiMath.KyotoPrefMed.Y2025.Medicine.Problem03
