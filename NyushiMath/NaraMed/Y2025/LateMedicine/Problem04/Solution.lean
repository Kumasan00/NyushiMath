module

public import Mathlib

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem04/README.md)

有理数の有理数乗 aᵇ は，`ℝ` での累乗 `(a : ℝ) ^ (b : ℝ)` で表す。
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem04

/-- a，b の条件：a，b は正の有理数で，a < b かつ aᵇ = bᵃ。 -/
def Admissible (a b : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ a < b ∧ (a : ℝ) ^ (b : ℝ) = (b : ℝ) ^ (a : ℝ)

/-- θ の定め方：θ は正の有理数で，b = a(1 + θ)。 -/
def IsTheta (a b θ : ℚ) : Prop := 0 < θ ∧ b = a * (1 + θ)

/-- 正の有理数 x の既約分数表示：x = m/n（m，n は互いに素な正整数）。 -/
def IsReduced (x : ℚ) (m n : ℕ) : Prop := 0 < m ∧ 0 < n ∧ m.Coprime n ∧ x = m / n

/-- 条件を満たす a，b は存在する（a = 2，b = 4）。 -/
theorem admissible_two_four : Admissible 2 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have h₁ : ((2 : ℚ) : ℝ) ^ ((4 : ℚ) : ℝ) = 2 ^ 4 := by
    rw [← Real.rpow_natCast]; norm_num
  have h₂ : ((4 : ℚ) : ℝ) ^ ((2 : ℚ) : ℝ) = 4 ^ 2 := by
    rw [← Real.rpow_natCast]; norm_num
  rw [h₁, h₂]
  norm_num

/-- 条件を満たす a，b に対し，b = a(1 + θ) となる正の有理数 θ が存在する。 -/
theorem exists_isTheta {a b : ℚ} (h : Admissible a b) : ∃ θ, IsTheta a b θ := by
  obtain ⟨ha, _, hab, _⟩ := h
  refine ⟨(b - a) / a, div_pos (sub_pos.2 hab) ha, ?_⟩
  field_simp
  ring

/-- 正の有理数は既約分数で表せる。 -/
theorem exists_isReduced {x : ℚ} (hx : 0 < x) : ∃ m n, IsReduced x m n := by
  have hnum : 0 < x.num := Rat.num_pos.2 hx
  refine ⟨x.num.natAbs, x.den, Int.natAbs_pos.2 hnum.ne', x.den_pos, x.reduced, ?_⟩
  have h : ((x.num.natAbs : ℕ) : ℚ) = x.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  rw [h, Rat.num_div_den]

/-- (1) b = a(1 + θ) のとき，a^θ = 1 + θ。 -/
theorem part1 {a b θ : ℚ} (h : Admissible a b) (hθ : IsTheta a b θ) :
    (a : ℝ) ^ (θ : ℝ) = 1 + θ := by
  sorry

/-- (2) a = p/q，θ = r/s（既約分数）のとき，pʳ = (r + s)ˢ，qʳ = sˢ。 -/
theorem part2 {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    p ^ r = (r + s) ^ s ∧ q ^ r = s ^ s := by
  sorry

/-- (3) 正整数 u，v を用いて p = uˢ，r + s = uʳ，かつ q = vˢ，s = vʳ と表せる。 -/
theorem part3 {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (p = u ^ s ∧ r + s = u ^ r) ∧ q = v ^ s ∧ s = v ^ r := by
  sorry

/-- (4) r = 1 であり，a = (1 + 1/s)ˢ，b = (1 + 1/s)ˢ⁺¹ と表せる。 -/
theorem part4 {a b θ : ℚ} {p q r s : ℕ} (h : Admissible a b) (hθ : IsTheta a b θ)
    (hpq : IsReduced a p q) (hrs : IsReduced θ r s) :
    r = 1 ∧ a = (1 + 1 / s) ^ s ∧ b = (1 + 1 / s) ^ (s + 1) := by
  sorry

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem04
