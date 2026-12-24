module

public import Mathlib

/-!
# log の差の評価

受験数学で（和 ∑ 1/k と log の比較や，隣どうしが消える和で）公式として使われるが Mathlib に
（その形では）ないもの。

- log の差の評価：a, b > 0 のとき (b - a)/b ≤ log b - log a ≤ (b - a)/a（a，b の大小は問わない）。
  右側は，曲線 y = log x が x = a での接線の下にあること。
- b = a + 1 の場合：k > 0 のとき 1/(k + 1) ≤ log(k + 1) - log k ≤ 1/k。

Mathlib には log x ≤ x - 1 の形（`Real.log_le_sub_one_of_pos`）がある。
-/

@[expose] public section

namespace NyushiMath

open Real

/-- log の差の上からの評価：a, b > 0 のとき log b - log a ≤ (b - a)/a
（曲線 y = log x は x = a での接線の下にある）。 -/
theorem log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log b - log a ≤ (b - a) / a := by
  rw [← log_div hb.ne' ha.ne', ← div_sub_one ha.ne']
  exact log_le_sub_one_of_pos (div_pos hb ha)

/-- log の差の下からの評価：a, b > 0 のとき (b - a)/b ≤ log b - log a
（`log_sub_log_le` で a と b を入れ替えた形）。 -/
theorem le_log_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (b - a) / b ≤ log b - log a := by
  have h := log_sub_log_le hb ha
  rw [← neg_sub b a, neg_div] at h
  linarith

/-- k > 0 のとき log(k + 1) - log k ≤ 1/k（`log_sub_log_le` で a = k，b = k + 1 の場合）。 -/
theorem log_add_one_sub_log_le {k : ℝ} (hk : 0 < k) : log (k + 1) - log k ≤ 1 / k := by
  simpa using log_sub_log_le hk (by linarith : 0 < k + 1)

/-- k > 0 のとき 1/(k + 1) ≤ log(k + 1) - log k（`le_log_sub_log` で a = k，b = k + 1 の場合）。 -/
theorem one_div_add_one_le_log_sub_log {k : ℝ} (hk : 0 < k) :
    1 / (k + 1) ≤ log (k + 1) - log k := by
  simpa using le_log_sub_log hk (by linarith : 0 < k + 1)

end NyushiMath
