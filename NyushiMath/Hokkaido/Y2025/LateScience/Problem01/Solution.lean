module

public import Mathlib

/-!
# 北海道大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem01

/-- 関数 f(x) = (5/2)x(1 - x)。 -/
noncomputable def f (x : ℝ) : ℝ := 5 / 2 * x * (1 - x)

/-- 数列 {aₙ} の定義：a₁ = α，a_{n+1} = f(aₙ) (n = 1, 2, 3, …)。 -/
def Seq (α : ℝ) (a : ℕ → ℝ) : Prop :=
  a 1 = α ∧ ∀ n : ℕ, 1 ≤ n → a (n + 1) = f (a n)

/-- 条件を満たす数列が存在する：aₙ = f^{n-1}(α) は条件を満たす。 -/
theorem exists_seq (α : ℝ) : ∃ a, Seq α a := by
  refine ⟨fun n ↦ f^[n - 1] α, rfl, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Function.iterate_succ_apply']

/-- f(x) - 3/5 = -(5/2)(x - 2/5)(x - 3/5)。 -/
theorem f_sub (x : ℝ) : f x - 3 / 5 = -(5 / 2) * (x - 2 / 5) * (x - 3 / 5) := by
  unfold f
  ring

/-- (1) 方程式 f(x) = 3/5 の解は x = 2/5，3/5。 -/
theorem part1 : {x : ℝ | f x = 3 / 5} = {2 / 5, 3 / 5} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← sub_eq_zero, f_sub]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- |f(x) - 3/5| = (5/2)|x - 2/5||x - 3/5|。 -/
theorem abs_f_sub (x : ℝ) : |f x - 3 / 5| = 5 / 2 * |x - 2 / 5| * |x - 3 / 5| := by
  rw [f_sub, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]

/-- 三角不等式より |x - 2/5| = |(x - 3/5) + 1/5| ≤ |x - 3/5| + 1/5。 -/
theorem abs_sub_two_fifths_le (x : ℝ) : |x - 2 / 5| ≤ |x - 3 / 5| + 1 / 5 := by
  calc |x - 2 / 5| = |(x - 3 / 5) + 1 / 5| := by ring_nf
    _ ≤ |x - 3 / 5| + |(1 / 5 : ℝ)| := abs_add_le _ _
    _ = |x - 3 / 5| + 1 / 5 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]

/-- (2) すべての実数 x について |f(x) - 3/5| ≤ (5/2)(|x - 3/5| + 1/5)|x - 3/5|。 -/
theorem part2 (x : ℝ) :
    |f x - 3 / 5| ≤ 5 / 2 * (|x - 3 / 5| + 1 / 5) * |x - 3 / 5| := by
  rw [abs_f_sub]
  gcongr
  exact abs_sub_two_fifths_le x

/-- |x - 3/5| ≤ 1/10 のとき，(2) より |f(x) - 3/5| ≤ (5/2)(1/10 + 1/5)|x - 3/5| = (3/4)|x - 3/5|。 -/
theorem abs_f_sub_le_of_le {x : ℝ} (hx : |x - 3 / 5| ≤ 1 / 10) :
    |f x - 3 / 5| ≤ 3 / 4 * |x - 3 / 5| := by
  calc |f x - 3 / 5| ≤ 5 / 2 * (|x - 3 / 5| + 1 / 5) * |x - 3 / 5| := part2 x
    _ ≤ 5 / 2 * (1 / 10 + 1 / 5) * |x - 3 / 5| := by gcongr
    _ = 3 / 4 * |x - 3 / 5| := by ring

/-- (3) |α - 3/5| ≤ 1/16 のとき，すべての自然数 n について |aₙ - 3/5| ≤ (1/12)(3/4)ⁿ。 -/
theorem part3 {α : ℝ} (hα : |α - 3 / 5| ≤ 1 / 16) {a : ℕ → ℝ} (ha : Seq α a) {n : ℕ}
    (hn : 1 ≤ n) : |a n - 3 / 5| ≤ 1 / 12 * (3 / 4) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [ha.1]; linarith
  | succ k hk ih =>
    have hpow : (3 / 4 : ℝ) ^ k ≤ 3 / 4 := pow_le_of_le_one (by norm_num) (by norm_num)
      (by omega)
    have hk' : |a k - 3 / 5| ≤ 1 / 10 := by linarith
    rw [ha.2 k hk, pow_succ]
    calc |f (a k) - 3 / 5| ≤ 3 / 4 * |a k - 3 / 5| := abs_f_sub_le_of_le hk'
      _ ≤ 3 / 4 * (1 / 12 * (3 / 4) ^ k) := by gcongr
      _ = 1 / 12 * ((3 / 4) ^ k * (3 / 4)) := by ring

namespace Alt.CompleteSquare

/-- f(x) = 3/5 は平方完成して (x - 1/2)² = 1/100 と同値。 -/
theorem f_eq_iff (x : ℝ) : f x = 3 / 5 ↔ (x - 1 / 2) ^ 2 = (1 / 10) ^ 2 := by
  unfold f
  constructor <;> intro h <;> linarith

/-- (1) 別解（平方完成）：方程式 f(x) = 3/5 の解は x = 2/5，3/5。 -/
theorem part1 : {x : ℝ | f x = 3 / 5} = {2 / 5, 3 / 5} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f_eq_iff,
    sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl) <;> norm_num

end Alt.CompleteSquare

end NyushiMath.Hokkaido.Y2025.LateScience.Problem01
