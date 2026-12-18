module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem01

open Complex

/-- z = x + iy とすると，|z|² = x² + y²。 -/
theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  ring

/-- z = x + iy とすると，(2 + i)i = -1 + 2i より |z + (2 + i)i|² = (x - 1)² + (y + 2)²。 -/
theorem norm_sq_add_w_mul_I (z : ℂ) :
    ‖z + (2 + I) * I‖ ^ 2 = (z.re - 1) ^ 2 + (z.im + 2) ^ 2 := by
  have h : z + (2 + I) * I = ⟨z.re - 1, z.im + 2⟩ := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [h, norm_sq_eq]

/-- |2 + i|² = 5。 -/
theorem norm_sq_w : ‖(2 : ℂ) + I‖ ^ 2 = 5 := by
  have h : (2 : ℂ) + I = ⟨2, 1⟩ := by
    apply Complex.ext <;> simp
  rw [h, norm_sq_eq]
  norm_num

/-- (1) w = 2 + i のとき，|z + wi|² = |z|² + |w|² を満たす点 z 全体は，z = x + iy として
直線 y = x/2 である。 -/
theorem part1 :
    {z : ℂ | ‖z + (2 + I) * I‖ ^ 2 = ‖z‖ ^ 2 + ‖2 + I‖ ^ 2} = {z | z.im = z.re / 2} := by
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_sq_add_w_mul_I, norm_sq_w, norm_sq_eq]
  -- (x - 1)² + (y + 2)² = x² + y² + 5 を整理すると -2x + 4y = 0
  constructor <;> intro h <;> linarith

/-- z = x + iy とすると，|z + 3i|² = x² + (y + 3)²。 -/
theorem norm_sq_add_three_mul_I (z : ℂ) : ‖z + 3 * I‖ ^ 2 = z.re ^ 2 + (z.im + 3) ^ 2 := by
  have h : z + 3 * I = ⟨z.re, z.im + 3⟩ := by
    apply Complex.ext <;> simp
  rw [h, norm_sq_eq]

/-- z = x + iy とすると，|z - i|² = x² + (y - 1)²。 -/
theorem norm_sq_sub_I (z : ℂ) : ‖z - I‖ ^ 2 = z.re ^ 2 + (z.im - 1) ^ 2 := by
  have h : z - I = ⟨z.re, z.im - 1⟩ := by
    apply Complex.ext <;> simp
  rw [h, norm_sq_eq]

/-- (2) w = 3 のとき，|z + wi| = 2|z| を満たす点 z 全体は，中心 i，半径 2 の円周である。 -/
theorem part2 : {z : ℂ | ‖z + 3 * I‖ = 2 * ‖z‖} = {z | ‖z - I‖ = 2} := by
  ext z
  -- 両辺は 0 以上だから，2乗して比べてよい
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), mul_pow, norm_sq_add_three_mul_I,
    norm_sq_sub_I, norm_sq_eq]
  -- x² + (y + 3)² = 4(x² + y²) を整理すると x² + (y - 1)² = 4
  constructor <;> intro h <;> linarith

/-- z + wi = 0 ならば，z = -wi より |z| = |w||i| = |w|。 -/
theorem norm_eq_of_add_mul_I_eq_zero {z w : ℂ} (h : z + w * I = 0) : ‖z‖ = ‖w‖ := by
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_I, mul_one]

/-- (3) |z| ≠ |w| ならば z + wi ≠ 0。 -/
theorem part3 (z w : ℂ) (h : ‖z‖ ≠ ‖w‖) : z + w * I ≠ 0 := by
  -- 対偶を示す
  exact fun h0 ↦ h (norm_eq_of_add_mul_I_eq_zero h0)

namespace Alt.Conj

open ComplexConjugate

/-- |z|² = z z̄。 -/
theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.sq_norm, mul_conj]

/-- |z + wi|² = (z + wi)(z̄ - w̄i) = |z|² + |w|² + (w z̄ - w̄ z)i。 -/
theorem ofReal_norm_sq_add_mul_I (z w : ℂ) :
    ((‖z + w * I‖ ^ 2 : ℝ) : ℂ) =
      ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) + (w * conj z - conj w * z) * I := by
  rw [ofReal_add, ofReal_norm_sq, ofReal_norm_sq, ofReal_norm_sq, map_add, map_mul, conj_I]
  linear_combination (-(w * conj w)) * I_sq

/-- |z + wi|² = |z|² + |w|² は w z̄ = w̄ z と同値。 -/
theorem norm_sq_add_mul_I_eq_iff (z w : ℂ) :
    ‖z + w * I‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 ↔ w * conj z = conj w * z := by
  rw [← ofReal_inj, ofReal_norm_sq_add_mul_I, add_eq_left, mul_eq_zero, sub_eq_zero,
    or_iff_left I_ne_zero]

/-- z = x + iy とすると，(2 + i) z̄ = (2 - i) z は，z + z̄ = 2x，z - z̄ = 2yi より y = x/2 と同値。 -/
theorem w_mul_conj_eq_iff (z : ℂ) : (2 + I) * conj z = conj (2 + I) * z ↔ z.im = z.re / 2 := by
  have hconj : conj ((2 : ℂ) + I) = 2 - I := by
    rw [map_add, conj_I, map_ofNat, sub_eq_add_neg]
  -- (2 + i) z̄ - (2 - i) z = i(z + z̄) - 2(z - z̄) = 2(x - 2y)i
  have key : (2 + I) * conj z - (2 - I) * z = ((2 * (z.re - 2 * z.im) : ℝ) : ℂ) * I := by
    have h₁ := add_conj z
    have h₂ := sub_conj z
    push_cast at h₁ h₂ ⊢
    linear_combination I * h₁ - 2 * h₂
  rw [hconj, ← sub_eq_zero, key, mul_eq_zero, ofReal_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h I_ne_zero
  · intro h
    exact Or.inl (by linarith)

/-- (1) 別解（共役複素数）：w = 2 + i のとき，|z + wi|² = |z|² + |w|² を満たす点 z 全体は，
z = x + iy として直線 y = x/2 である。 -/
theorem part1 :
    {z : ℂ | ‖z + (2 + I) * I‖ ^ 2 = ‖z‖ ^ 2 + ‖2 + I‖ ^ 2} = {z | z.im = z.re / 2} := by
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_sq_add_mul_I_eq_iff, w_mul_conj_eq_iff]

/-- |z + 3i| = 2|z| は (z + 3i)(z̄ - 3i) = 4 z z̄ と同値。 -/
theorem norm_add_eq_two_mul_iff (z : ℂ) :
    ‖z + 3 * I‖ = 2 * ‖z‖ ↔ (z + 3 * I) * (conj z - 3 * I) = 4 * (z * conj z) := by
  have hconj : conj (z + 3 * I) = conj z - 3 * I := by
    rw [map_add, map_mul, conj_I, map_ofNat]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← ofReal_inj, ofReal_mul,
    ofReal_norm_sq, ofReal_norm_sq, hconj]
  norm_num

/-- |z - i| = 2 は (z - i)(z̄ + i) = 4 と同値。 -/
theorem norm_sub_I_eq_two_iff (z : ℂ) : ‖z - I‖ = 2 ↔ (z - I) * (conj z + I) = 4 := by
  have hconj : conj (z - I) = conj z + I := by
    rw [map_sub, conj_I, sub_neg_eq_add]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ← ofReal_inj, ofReal_norm_sq, hconj]
  norm_num

/-- (2) 別解（共役複素数）：w = 3 のとき，|z + wi| = 2|z| を満たす点 z 全体は，中心 i，半径 2 の
円周である。 -/
theorem part2 : {z : ℂ | ‖z + 3 * I‖ = 2 * ‖z‖} = {z | ‖z - I‖ = 2} := by
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_add_eq_two_mul_iff, norm_sub_I_eq_two_iff]
  -- 展開して整理すると，どちらも z z̄ + iz - i z̄ - 3 = 0
  constructor <;> intro h
  · linear_combination (-1 / 3 : ℂ) * h - 4 * I_sq
  · linear_combination (-3 : ℂ) * h - 12 * I_sq

end Alt.Conj

namespace Alt.InnerProduct

/-- 三平方の定理の逆：|z + wi|² = |z|² + |wi|² は，z と wi（をベクトルとみたもの）の内積が 0 で
あることと同値。 -/
theorem norm_sq_add_mul_I_eq_iff (z w : ℂ) :
    ‖z + w * I‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 ↔ inner ℝ z (w * I) = 0 := by
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero, norm_mul w I, norm_I, mul_one,
    sq, sq, sq]

/-- z = x + iy と (2 + i)i = -1 + 2i の内積は -x + 2y。 -/
theorem inner_w_mul_I (z : ℂ) : inner ℝ z ((2 + I) * I) = -z.re + 2 * z.im := by
  rw [Complex.inner]
  simp

/-- (1) 別解（三平方の定理の逆とベクトルの内積）：w = 2 + i のとき，|z + wi|² = |z|² + |w|² を
満たす点 z 全体は，z = x + iy として直線 y = x/2 である。 -/
theorem part1 :
    {z : ℂ | ‖z + (2 + I) * I‖ ^ 2 = ‖z‖ ^ 2 + ‖2 + I‖ ^ 2} = {z | z.im = z.re / 2} := by
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_sq_add_mul_I_eq_iff, inner_w_mul_I]
  constructor <;> intro h <;> linarith

end Alt.InnerProduct

namespace Alt.TriangleInequality

/-- 三角不等式より ||z| - |w|| ≤ |z + wi|。 -/
theorem abs_norm_sub_norm_le_norm_add_mul_I (z w : ℂ) : |‖z‖ - ‖w‖| ≤ ‖z + w * I‖ := by
  have h := abs_norm_sub_norm_le z (-(w * I))
  rwa [norm_neg, norm_mul, norm_I, mul_one, sub_neg_eq_add] at h

/-- (3) 別解（三角不等式）：|z| ≠ |w| ならば z + wi ≠ 0。 -/
theorem part3 (z w : ℂ) (h : ‖z‖ ≠ ‖w‖) : z + w * I ≠ 0 := by
  -- |z + wi| ≥ ||z| - |w|| > 0
  have hpos : 0 < |‖z‖ - ‖w‖| := abs_pos.2 (sub_ne_zero.2 h)
  exact norm_pos_iff.1 (hpos.trans_le (abs_norm_sub_norm_le_norm_add_mul_I z w))

end Alt.TriangleInequality

end NyushiMath.Chiba.Y2026.LateScience.Problem01
