module

public import Mathlib

/-!
# 神戸大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem03

/-- 性質 P：実部と虚部が共に整数である複素数 z で，m = |z²| となるものが存在する。 -/
def P (m : ℤ) : Prop :=
  ∃ z : ℂ, (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b) ∧ (m : ℝ) = ‖z ^ 2‖

/-- z の実部を a，虚部を b とすると |z²| = |z|² = a² + b²。 -/
theorem norm_sq_eq (z : ℂ) : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- 性質 P をみたすことは，整数 a，b を用いて m = a² + b² と表せることと同値。 -/
theorem P_iff {m : ℤ} : P m ↔ ∃ a b : ℤ, m = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨z, ⟨a, ha⟩, ⟨b, hb⟩, hm⟩
    refine ⟨a, b, ?_⟩
    rw [norm_sq_eq, ha, hb] at hm
    exact_mod_cast hm
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨a, b⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, ?_⟩
    rw [norm_sq_eq]
    push_cast
    rfl

/-- 整数 a，b について a² + b² < 40 ならば |a| ≤ 6。 -/
theorem natAbs_le_six {a b : ℤ} (h : a ^ 2 + b ^ 2 < 40) : a.natAbs ≤ 6 := by
  by_contra h'
  have h₁ : (7 : ℤ) ≤ (a.natAbs : ℤ) := by exact_mod_cast not_le.1 h'
  have h₂ : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
  nlinarith [sq_nonneg b]

/-- 整数 a，b について 30 < a² + b² < 40 ならば a² + b² は 32，34，36，37 のいずれか
（|a|，|b| ≤ 6 の範囲で書き出す）。 -/
theorem sq_add_sq_of_lt {a b : ℤ} (h₁ : 30 < a ^ 2 + b ^ 2) (h₂ : a ^ 2 + b ^ 2 < 40) :
    a ^ 2 + b ^ 2 = 32 ∨ a ^ 2 + b ^ 2 = 34 ∨ a ^ 2 + b ^ 2 = 36 ∨ a ^ 2 + b ^ 2 = 37 := by
  have ha := natAbs_le_six h₂
  have hb := natAbs_le_six (a := b) (b := a) (by linarith)
  rw [← Int.natAbs_sq a, ← Int.natAbs_sq b] at h₁ h₂ ⊢
  generalize a.natAbs = x at *
  generalize b.natAbs = y at *
  interval_cases x <;> interval_cases y <;> norm_num at *

/-- (1) 性質 P をみたす整数 m で 30 < m < 40 をみたすものは 32，34，36，37 である。 -/
theorem part1 : {m : ℤ | P m ∧ 30 < m ∧ m < 40} = {32, 34, 36, 37} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, P_iff]
  constructor
  · rintro ⟨⟨a, b, rfl⟩, h₁, h₂⟩
    exact sq_add_sq_of_lt h₁ h₂
  · -- 32 = 4² + 4²，34 = 3² + 5²，36 = 0² + 6²，37 = 1² + 6²
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨4, 4, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨3, 5, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨0, 6, by norm_num⟩, by norm_num, by norm_num⟩
    · exact ⟨⟨1, 6, by norm_num⟩, by norm_num, by norm_num⟩

/-- (a₁² + b₁²)(a₂² + b₂²) = (a₁a₂ + b₁b₂)² + (a₁b₂ - a₂b₁)²。 -/
theorem sq_add_sq_mul (a₁ b₁ a₂ b₂ : ℤ) :
    (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) = (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 := by
  ring

/-- (2) 性質 P をみたす整数 2 つの積は，性質 P をみたす。 -/
theorem part2 {m n : ℤ} (hm : P m) (hn : P n) : P (m * n) := by
  obtain ⟨a₁, b₁, rfl⟩ := P_iff.1 hm
  obtain ⟨a₂, b₂, rfl⟩ := P_iff.1 hn
  exact P_iff.2 ⟨_, _, sq_add_sq_mul a₁ b₁ a₂ b₂⟩

/-- 整数の平方を 4 で割った余りは 0 または 1。 -/
theorem sq_emod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  -- a = 2n なら a² = 4n²，a = 2n + 1 なら a² = 4(n² + n) + 1
  obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' a
  · left
    rw [show (2 * n) ^ 2 = 4 * n ^ 2 by ring]
    simp
  · right
    rw [show (2 * n + 1) ^ 2 = 1 + 4 * (n ^ 2 + n) by ring, Int.add_mul_emod_self_left]
    rfl

/-- (3) 4 で割った余りが 3 であるような整数は，性質 P をみたさない。 -/
theorem part3 {m : ℤ} (hm : m % 4 = 3) : ¬ P m := by
  rintro hP
  obtain ⟨a, b, rfl⟩ := P_iff.1 hP
  -- a² + b² を 4 で割った余りは 0，1，2 のいずれか
  rcases sq_emod_four a with ha | ha <;> rcases sq_emod_four b with hb | hb <;> omega

namespace Alt.Complex

/-- 実部と虚部が共に整数である複素数 z，w の積 zw も，実部と虚部が共に整数である。 -/
theorem mul_re_im_int {z w : ℂ} {a b c d : ℤ} (ha : z.re = a) (hb : z.im = b) (hc : w.re = c)
    (hd : w.im = d) : (∃ e : ℤ, (z * w).re = e) ∧ ∃ f : ℤ, (z * w).im = f :=
  ⟨⟨a * c - b * d, by rw [Complex.mul_re, ha, hb, hc, hd]; push_cast; ring⟩,
    ⟨a * d + b * c, by rw [Complex.mul_im, ha, hb, hc, hd]; push_cast; ring⟩⟩

/-- (2) 別解（複素数の積）：m = |z²|，n = |w²| ならば mn = |(zw)²| で，zw も実部と虚部が共に整数
だから，性質 P をみたす整数 2 つの積は，性質 P をみたす。 -/
theorem part2 {m n : ℤ} (hm : P m) (hn : P n) : P (m * n) := by
  obtain ⟨z, ⟨a, ha⟩, ⟨b, hb⟩, hz⟩ := hm
  obtain ⟨w, ⟨c, hc⟩, ⟨d, hd⟩, hw⟩ := hn
  obtain ⟨he, hf⟩ := mul_re_im_int ha hb hc hd
  refine ⟨z * w, he, hf, ?_⟩
  rw [mul_pow, norm_mul, ← hz, ← hw]
  push_cast
  rfl

end Alt.Complex

end NyushiMath.Kobe.Y2026.Science.Problem03
