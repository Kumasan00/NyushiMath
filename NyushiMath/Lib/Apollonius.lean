module

public import Mathlib

/-!
# アポロニウスの円

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- アポロニウスの円：k > 0，k ≠ 1 のとき，2点 A，B からの距離の比が PA : PB = k : 1 である点 P
  全体は，中心 (A - k²B)/(1 - k²)（AB を k² : 1 に外分する点），半径 k·AB/|1 - k²| の円（球面）。
  複素数平面では，|z - α| = k|z - β| を満たす点 z 全体。

Mathlib で apollonius の名がつくのは中線定理（パップスの定理）で，この円ではない。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

/-- アポロニウスの円：内積空間で，k > 0，k ≠ 1 のとき，2点 A，B からの距離の比が
PA : PB = k : 1 である点 P 全体は，中心 (A - k²B)/(1 - k²)，半径 k·AB/|1 - k²| の円（球面）。
(1 - k²)(PA² - k²PB²) = |(1 - k²)P - (A - k²B)|² - k²AB² による。 -/
theorem setOf_dist_eq_mul_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (A B : E) :
    {P | dist P A = k * dist P B} =
      Metric.sphere ((1 - k ^ 2)⁻¹ • (A - k ^ 2 • B)) (k * dist A B / |1 - k ^ 2|) := by
  have hm : 1 - k ^ 2 ≠ 0 := by
    intro h
    exact hk1 (by nlinarith)
  have hm' : 0 < |1 - k ^ 2| := abs_pos.2 hm
  ext P
  set c := (1 - k ^ 2)⁻¹ • (A - k ^ 2 • B)
  -- (1 - k²)(PA² - k²PB²) = |(1 - k²)P - (A - k²B)|² - k²AB²。
  have key : (1 - k ^ 2) * (dist P A ^ 2 - k ^ 2 * dist P B ^ 2) =
      ‖(1 - k ^ 2) • P - (A - k ^ 2 • B)‖ ^ 2 - k ^ 2 * dist A B ^ 2 := by
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm A P, real_inner_comm B P,
      real_inner_comm B A]
    ring
  -- |(1 - k²)P - (A - k²B)| = |1 - k²|·|P - c|。
  have hc : ‖(1 - k ^ 2) • P - (A - k ^ 2 • B)‖ = |1 - k ^ 2| * dist P c := by
    rw [show (1 - k ^ 2) • P - (A - k ^ 2 • B) = (1 - k ^ 2) • (P - c) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hm, one_smul], norm_smul, Real.norm_eq_abs,
      dist_eq_norm]
  rw [hc, mul_pow] at key
  rw [Set.mem_ofPred_eq, Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg (by positivity),
    ← sq_eq_sq₀ dist_nonneg (by positivity), div_pow, mul_pow, mul_pow, eq_div_iff (by positivity)]
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at key
    linarith
  · intro h
    have h' : (1 - k ^ 2) * (dist P A ^ 2 - k ^ 2 * dist P B ^ 2) = 0 := by rw [key]; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hm)

/-- アポロニウスの円（複素数平面）：k > 0，k ≠ 1 のとき，|z - α| = k|z - β| を満たす点 z 全体は，
中心 (α - k²β)/(1 - k²)，半径 k|α - β|/|1 - k²| の円。`setOf_dist_eq_mul_dist` で複素数平面の場合。 -/
theorem setOf_norm_sub_eq_mul_norm_sub {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (α β : ℂ) :
    {z : ℂ | ‖z - α‖ = k * ‖z - β‖} =
      {z | ‖z - (α - k ^ 2 * β) / (1 - k ^ 2)‖ = k * ‖α - β‖ / |1 - k ^ 2|} := by
  have h := setOf_dist_eq_mul_dist hk hk1 α β
  simp only [dist_eq_norm, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_pow] at h
  rw [h]
  ext z
  rw [Metric.mem_sphere, dist_eq_norm, Set.mem_ofPred_eq, inv_mul_eq_div]

end NyushiMath
