module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem05

/-- 曲線 C の式の右辺：∛(x² + 2)（x² + 2 > 0 なので，1/3 乗は実数の 3 乗根）。 -/
noncomputable def g (x : ℝ) : ℝ := (x ^ 2 + 2) ^ (1 / 3 : ℝ)

/-- 曲線 C: y = ∛(x² + 2)。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- P(a, b) は C 上の (0, ∛2) 以外の点。 -/
def IsP (a b : ℝ) : Prop := (a, b) ∈ C ∧ (a, b) ≠ (0, (2 : ℝ) ^ (1 / 3 : ℝ))

/-- 直線 y = kx + c は，点 P(a, b) における C の接線 ℓ。 -/
def IsTangent (a b k c : ℝ) : Prop := ∀ x, k * x + c = deriv g a * (x - a) + b

/-- C の方程式 y³ = x² + 2 と ℓ の方程式 y = kx + c から x を消去して得られる y の多項式 f(y)：
y³ = x² + 2 の両辺に k² を掛け，kx = y - c を代入した k²y³ = (y - c)² + 2k² の両辺の差。 -/
noncomputable def f (k c : ℝ) : Polynomial ℝ :=
  Polynomial.C (k ^ 2) * Polynomial.X ^ 3 -
    ((Polynomial.X - Polynomial.C c) ^ 2 + Polynomial.C (2 * k ^ 2))

/-- 問題の設定：P(a, b) は C 上の (0, ∛2) 以外の点，ℓ: y = kx + c は P における接線で，
f(y) = 0 は b を重解としてもち，もう1つの解が b'（重複度をこめた解の全体が b，b，b'。
b が 3 重解のときは b' = b）。 -/
def Setting (a b k c b' : ℝ) : Prop :=
  IsP a b ∧ IsTangent a b k c ∧ (f k c).roots = {b, b, b'}

/-- P'(a', b') は C と ℓ: y = kx + c の共有点。 -/
def IsP' (k c a' b' : ℝ) : Prop := (a', b') ∈ C ∧ b' = k * a' + c

/-- f(y) = 0 は x の消去になっている：k ≠ 0 のとき，f(y) = 0 の解は C と ℓ の共有点の y 座標。 -/
theorem isRoot_f_iff {k c y : ℝ} (hk : k ≠ 0) : (f k c).IsRoot y ↔ ∃ x, IsP' k c x y := by
  sorry

/-- C 上の (0, ∛2) 以外のどの点 P(a, b) についても，接線 ℓ: y = kx + c と，
f(y) = 0 の重解 b 以外のもう1つの解 b' が存在する。 -/
theorem exists_setting {a b : ℝ} (hP : IsP a b) : ∃ k c b', Setting a b k c b' := by
  sorry

/-- (1) 2b + b' = 1/k²。 -/
theorem part1 {a b k c b' : ℝ} (h : Setting a b k c b') : 2 * b + b' = 1 / k ^ 2 := by
  sorry

/-- (2) b' = (b⁴ + 16b)/(4(b³ - 2))。 -/
theorem part2 {a b k c b' : ℝ} (h : Setting a b k c b') :
    b' = (b ^ 4 + 16 * b) / (4 * (b ^ 3 - 2)) := by
  sorry

/-- C と ℓ の共有点で，y 座標が b' であるもの P'(a', b') が存在する。 -/
theorem exists_isP' {a b k c b' : ℝ} (h : Setting a b k c b') : ∃ a', IsP' k c a' b' := by
  sorry

/-- (3) a と b が有理数ならば，P'(a', b') の a' と b' も有理数である。 -/
theorem part3 {a b k c a' b' : ℝ} (h : Setting a b k c b') (hP' : IsP' k c a' b')
    (ha : a ∈ Set.range ((↑) : ℚ → ℝ)) (hb : b ∈ Set.range ((↑) : ℚ → ℝ)) :
    a' ∈ Set.range ((↑) : ℚ → ℝ) ∧ b' ∈ Set.range ((↑) : ℚ → ℝ) := by
  sorry

/-- b = p/(2ʳq)（p，q は奇数，r は負でない整数）のとき，b' は奇数 p'，q' と整数 s を用いて
b' = p'/(2ˢq') と表せる。 -/
theorem exists_eq_div_two_zpow {a b k c b' : ℝ} (h : Setting a b k c b')
    {p q : ℤ} {r : ℕ} (hp : Odd p) (hq : Odd q) (hb : b = p / (2 ^ r * q)) :
    ∃ (p' q' s : ℤ), Odd p' ∧ Odd q' ∧ b' = p' / (2 ^ s * q') := by
  sorry

/-- (4) b = p/(2ʳq)，b' = p'/(2ˢq')（p，q，p'，q' は奇数，r は負でない整数，s は整数）のとき，
s = r + 2。 -/
theorem part4 {a b k c b' : ℝ} (h : Setting a b k c b')
    {p q p' q' s : ℤ} {r : ℕ} (hp : Odd p) (hq : Odd q) (hb : b = p / (2 ^ r * q))
    (hp' : Odd p') (hq' : Odd q') (hb' : b' = p' / (2 ^ s * q')) : s = r + 2 := by
  sorry

/-- P(5, 3) は C 上の点である。 -/
theorem five_three_mem_C : ((5, 3) : ℝ × ℝ) ∈ C := by
  sorry

/-- (5) C 上に，x 座標と y 座標がともに有理数であるような点が無数に存在する。 -/
theorem part5 : {p ∈ C | p.1 ∈ Set.range ((↑) : ℚ → ℝ) ∧
    p.2 ∈ Set.range ((↑) : ℚ → ℝ)}.Infinite := by
  sorry

end NyushiMath.Waseda.Y2025.SciEng.Problem05
