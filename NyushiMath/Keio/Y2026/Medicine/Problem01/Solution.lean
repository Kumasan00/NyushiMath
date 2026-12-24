module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem01

open MeasureTheory Real

/-- (1) とる値の範囲が α ≦ X ≦ β で，確率密度関数が f である連続型確率変数 X の期待値
m = E(X) = ∫_α^β x f(x) dx。 -/
noncomputable def expectation (α β : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in α..β, x * f x

/-- (1) とる値の範囲が α ≦ X ≦ β で，確率密度関数が f である連続型確率変数 X の分散
V(X) = ∫_α^β (x - m)² f(x) dx（m = E(X)）。 -/
noncomputable def variance (α β : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in α..β, (x - expectation α β f) ^ 2 * f x

/-- (1) 確率密度関数が f である連続型確率変数 X が s ≦ X ≦ t となる確率 ∫_s^t f(x) dx
（s，t は X のとる値の範囲にあるとする）。 -/
noncomputable def prob (f : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ x in s..t, f x

/-- (1) の Y の確率密度関数 g(y) = sin 2y（Y のとる値の範囲 0 ≦ y ≦ π/2 でだけ使う）。 -/
noncomputable def g (y : ℝ) : ℝ := sin (2 * y)

/-- (1) の g は 0 ≦ y ≦ π/2 で確かに確率密度関数である（g(y) ≧ 0 で，全確率は 1）。 -/
theorem g_density : (∀ y ∈ Set.Icc 0 (π / 2), 0 ≤ g y) ∧ prob g 0 (π / 2) = 1 := by
  sorry

/-- (1) (あ) π/4 ≦ Y ≦ 3π/8 となる確率は √2/4，(い) E(Y) = π/4，(う) V(Y) = π²/16 - 1/2。 -/
theorem part1 :
    prob g (π / 4) (3 * π / 8) = √2 / 4 ∧ expectation 0 (π / 2) g = π / 4 ∧
      variance 0 (π / 2) g = π ^ 2 / 16 - 1 / 2 := by
  sorry

/-- (2) の区間 A = [3(a + 1), 3(a + 2)]。 -/
def A (a : ℝ) : Set ℝ := Set.Icc (3 * (a + 1)) (3 * (a + 2))

/-- (2) の区間 B = [a³ - 4a, a³ - 4a + 2(a - 1)² + 1]。 -/
def B (a : ℝ) : Set ℝ := Set.Icc (a ^ 3 - 4 * a) (a ^ 3 - 4 * a + 2 * (a - 1) ^ 2 + 1)

/-- (2) A，B のどちらにも属する要素があるための必要十分条件は，
(え)(お) -1 - 2√3 ≦ a ≦ -2，または (か)(き) -1 ≦ a ≦ 0，または (く)(け) -1 + 2√3 ≦ a ≦ 3。 -/
theorem part2 (a : ℝ) :
    (∃ x, x ∈ A a ∧ x ∈ B a) ↔
      (-1 - 2 * √3 ≤ a ∧ a ≤ -2) ∨ (-1 ≤ a ∧ a ≤ 0) ∨ (-1 + 2 * √3 ≤ a ∧ a ≤ 3) := by
  sorry

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四角形 KLMN（頂点はこの順）は平行四辺形である：3点 K，L，N は同一直線上になく，KL→ = NM→。 -/
def IsParallelogram (K L M N : Space) : Prop :=
  ¬ Collinear ℝ {K, L, N} ∧ L - K = M - N

/-- (3) の点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- (3) の点 P(0, 1, -1)。 -/
def P : Space := !₂[0, 1, -1]

/-- (3) の点 Q(1, c, d)。 -/
def Q (c d : ℝ) : Space := !₂[1, c, d]

/-- (3) の点 R(1, b, 1/b)。 -/
noncomputable def R (b : ℝ) : Space := !₂[1, b, 1 / b]

/-- (3) の条件：b は 0 でない実数で，四角形 OPQR は平行四辺形である。 -/
def Setting (b c d : ℝ) : Prop := b ≠ 0 ∧ IsParallelogram O P (Q c d) (R b)

/-- (3) 0 でないどの実数 b に対しても，OPQR が平行四辺形になる c，d がある。 -/
theorem exists_setting {b : ℝ} (hb : b ≠ 0) : ∃ c d, Setting b c d := by
  refine ⟨b + 1, 1 / b - 1, hb, fun h ↦ ?_, ?_⟩
  · -- O，P，R が同一直線上にあれば，方向ベクトル v の x 成分は P から 0，R から 0 でない。
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := O) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv P (by simp)
    obtain ⟨s, hs⟩ := hv (R b) (by simp)
    have h0 : 0 = r * v 0 := by simpa [O, P] using congrArg (· 0) hr
    have h1 : 1 = r * v 1 := by simpa [O, P] using congrArg (· 1) hr
    have h2 : 1 = s * v 0 := by simpa [O, R] using congrArg (· 0) hs
    rcases mul_eq_zero.1 h0.symm with h | h
    · rw [h, zero_mul] at h1
      exact one_ne_zero h1
    · rw [h, mul_zero] at h2
      exact one_ne_zero h2
  · ext i
    fin_cases i <;> simp [O, P, Q, R]

/-- (3) の平行四辺形 OPQR の面積 S(b)：4頂点の凸包の面積（2次元のユークリッド Hausdorff 測度
`μHE[2]`）。c，d は `Setting b c d` を満たすものをとる。 -/
noncomputable def area (b c d : ℝ) : ℝ := (μHE[2] (convexHull ℝ {O, P, Q c d, R b})).toReal

/-- (3) (こ) c = b + 1，(さ) d = 1/b - 1，(し) S(b) = √(b² + 1/b² + 4)，
(す) b が 0 でないすべての実数を動くとき，S(b) の最小値は √6。 -/
theorem part3 :
    (∀ b c d, Setting b c d →
      c = b + 1 ∧ d = 1 / b - 1 ∧ area b c d = √(b ^ 2 + 1 / b ^ 2 + 4)) ∧
      IsLeast {S | ∃ b c d, Setting b c d ∧ area b c d = S} (√6) := by
  sorry

end NyushiMath.Keio.Y2026.Medicine.Problem01
