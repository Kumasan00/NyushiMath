module

public import Mathlib

/-!
# 無限級数の和

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 無限等比級数の和：|r| < 1 のとき Σ_{n=1}^∞ a rⁿ⁻¹ = a/(1 - r)。

級数は部分和 Σ_{n=1}^N の `Tendsto` で書く（CLAUDE.md「主張の書き方」）。Mathlib の
`hasSum_geometric_of_norm_lt_one` は `HasSum` の形で，和を 0 から始める。
値は ℝ と ℂ を覆う体 K（`NormedField`）でとり，|r| < 1 は ‖r‖ < 1 と書く（ℝ では
`Real.norm_eq_abs` で書き換える）。
-/

@[expose] public section

namespace NyushiMath

open Filter Topology Finset

variable {K : Type*} [NormedField K]

/-- 無限等比級数の和：‖r‖ < 1 のとき，初項 a，公比 r の無限等比級数の和は
Σ_{n=1}^∞ a rⁿ⁻¹ = a/(1 - r)。 -/
theorem tendsto_sum_Icc_geometric {a r : K} (hr : ‖r‖ < 1) :
    Tendsto (fun N ↦ ∑ n ∈ Icc 1 N, a * r ^ (n - 1)) atTop (𝓝 (a / (1 - r))) := by
  have hs := ((hasSum_geometric_of_norm_lt_one hr).mul_left a).tendsto_sum_nat
  rw [← div_eq_mul_inv] at hs
  refine hs.congr fun N ↦ ?_
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm]

/-- 無限等比級数の和（初項 cr）：‖r‖ < 1 のとき Σ_{n=1}^∞ c rⁿ = c · r/(1 - r)。
`tendsto_sum_Icc_geometric` で初項 a = cr の場合。 -/
theorem tendsto_sum_Icc_mul_pow (c : K) {r : K} (hr : ‖r‖ < 1) :
    Tendsto (fun N ↦ ∑ n ∈ Icc 1 N, c * r ^ n) atTop (𝓝 (c * (r / (1 - r)))) := by
  have h := tendsto_sum_Icc_geometric (a := c * r) hr
  rw [mul_div_assoc] at h
  refine h.congr fun N ↦ sum_congr rfl fun n hn ↦ ?_
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (mem_Icc.1 hn).1]

end NyushiMath
