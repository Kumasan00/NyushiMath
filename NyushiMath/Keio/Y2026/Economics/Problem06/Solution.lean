module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 経済学部 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem06

open MeasureTheory

/-- 関数 f(x) = x³ + ax + b。 -/
def f (a b x : ℝ) : ℝ := x ^ 3 + a * x + b

/-- a，b，s，t，u の条件：方程式 f(x) = 0 が 3 つの実数解 s，t，u をもち（解全体が {s, t, u}），
s < t < u，u - t = 2(t - s) を満たす。 -/
def Setting (a b s t u : ℝ) : Prop :=
  {x | f a b x = 0} = {s, t, u} ∧ s < t ∧ t < u ∧ u - t = 2 * (t - s)

/-- 曲線 C: y = f(x)。 -/
def C (a b : ℝ) : Set (ℝ × ℝ) := {p | p.2 = f a b p.1}

/-- 点 A(s, 0)。 -/
def A (s : ℝ) : ℝ × ℝ := (s, 0)

/-- 点 A における C の接線 ℓ：A を通り，傾きが微分係数 f'(s) の直線。 -/
noncomputable def ℓ (a b s : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv (f a b) s * (p.1 - (A s).1) + (A s).2}

/-- B は，C と ℓ の共有点で，点 A と異なる点。 -/
def IsB (a b s : ℝ) (B : ℝ × ℝ) : Prop := B ∈ C a b ∩ ℓ a b s ∧ B ≠ A s

/-- C と ℓ で囲まれた図形：C 上にも ℓ 上にもない点のうち，C と ℓ を横切らずに行ける範囲
（C と ℓ の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた図形は境界を含む）。 -/
noncomputable def region (a b s : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C a b ∪ ℓ a b s ∧
    Bornology.IsBounded (connectedComponentIn (C a b ∪ ℓ a b s)ᶜ p)}

/-- 図形の面積 S。 -/
noncomputable def S (a b s : ℝ) : ℝ := (volume (region a b s)).toReal

/-- 条件を満たす a，b，s，t，u が存在する：f(x) = x³ - 21x - 20 = (x + 4)(x + 1)(x - 5)。 -/
theorem exists_setting : ∃ a b s t u, Setting a b s t u := by
  refine ⟨-21, -20, -4, -1, 5, ?_, by norm_num, by norm_num, by norm_num⟩
  ext x
  have h : f (-21) (-20) x = (x + 4) * ((x + 1) * (x - 5)) := by rw [f]; ring
  simp only [Set.mem_ofPred_eq, h, mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
    add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- 点 B が存在する。 -/
theorem exists_isB {a b s t u : ℝ} (h : Setting a b s t u) : ∃ B, IsB a b s B := by
  sorry

/-- (1) a = -21t²，b = 20t³，s = 4t，u = -5t。 -/
theorem part1 {a b s t u : ℝ} (h : Setting a b s t u) :
    a = -21 * t ^ 2 ∧ b = 20 * t ^ 3 ∧ s = 4 * t ∧ u = -5 * t := by
  sorry

/-- (2) B の x 座標は -8t，面積は S = 1728t⁴。 -/
theorem part2 {a b s t u : ℝ} (h : Setting a b s t u) {B : ℝ × ℝ} (hB : IsB a b s B) :
    B.1 = -8 * t ∧ S a b s = 1728 * t ^ 4 := by
  sorry

/-- (3) 7S = -4a + 42b が成り立つとき，t の値は t = -1/18。 -/
theorem part3 (t : ℝ) :
    (∃ a b s u, Setting a b s t u ∧ 7 * S a b s = -4 * a + 42 * b) ↔ t = -1 / 18 := by
  sorry

end NyushiMath.Keio.Y2026.Economics.Problem06
