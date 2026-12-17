module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem03

open MeasureTheory

/-- 放物線 C の条件：点 (a, 0) を頂点とし y 軸と平行な軸をもつ放物線（y = k(x - a)²，k ≠ 0 の形）
で，点 (1, 1) を通る。 -/
def IsC (a : ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  (∃ k ≠ 0, C = {p | p.2 = k * (p.1 - a) ^ 2}) ∧ (1, 1) ∈ C

/-- 直線 y = x。 -/
def line : Set (ℝ × ℝ) := {p | p.2 = p.1}

/-- 放物線 C と直線 y = x で囲まれた図形：C 上にも直線上にもない点のうち，C と直線を横切らずに
行ける範囲（C と直線の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def region (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ line ∧ Bornology.IsBounded (connectedComponentIn (C ∪ line)ᶜ p)}

/-- 放物線 C と直線 y = x で囲まれた図形の面積 S。 -/
noncomputable def area (C : Set (ℝ × ℝ)) : ℝ := (volume (region C)).toReal

/-- (4) の対象：0 ≤ a < 1 の範囲で，面積 S = (1 - a)(1 + a)³/6 が最大となる a 全体（(3) の答えを
代入）。 -/
def maximizers : Set ℝ :=
  {a | a ∈ Set.Ico 0 1 ∧
    ∀ b ∈ Set.Ico (0 : ℝ) 1, (1 - b) * (1 + b) ^ 3 / 6 ≤ (1 - a) * (1 + a) ^ 3 / 6}

/-- (1) 放物線 C の方程式は y = (x - a)²/(1 - a)²。 -/
theorem part1 {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (C : Set (ℝ × ℝ)) :
    IsC a C ↔ C = {p | p.2 = (p.1 - a) ^ 2 / (1 - a) ^ 2} := by
  sorry

/-- (2) 放物線 C と直線 y = x の交点は (a², a²)，(1, 1)。 -/
theorem part2 {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {C : Set (ℝ × ℝ)} (hC : IsC a C) :
    C ∩ line = {(a ^ 2, a ^ 2), (1, 1)} := by
  sorry

/-- (3) 放物線 C と直線 y = x で囲まれた図形の面積は S = (1 - a)(1 + a)³/6。 -/
theorem part3 {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {C : Set (ℝ × ℝ)} (hC : IsC a C) :
    area C = (1 - a) * (1 + a) ^ 3 / 6 := by
  sorry

/-- (4) S が最大となる a はただ1つで，a = 1/2。 -/
theorem part4 : maximizers = {1 / 2} := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem03
