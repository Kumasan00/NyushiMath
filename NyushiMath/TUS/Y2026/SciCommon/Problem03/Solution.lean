module

public import Mathlib

/-!
# 東京理科大学 2026年度入試 理学部第一部 学部共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/SciCommon/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.SciCommon.Problem03

open MeasureTheory
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C の式 y = -x² の右辺の関数。 -/
def f (x : ℝ) : ℝ := -x ^ 2

/-- 放物線 C: y = -x²。 -/
def C : Set Plane := {X | X 1 = f (X 0)}

/-- C 上の x 座標が u の点における C の接線：点 (u, f(u)) を通り，傾きが微分係数 f'(u) の直線。 -/
noncomputable def tangent (u : ℝ) : Set Plane :=
  {X | X 1 = deriv f u * (X 0 - u) + f u}

/-- C 上の x 座標が u の点における C の法線：点 (u, f(u)) を通り，そこでの接線（方向ベクトル
(1, f'(u))）に垂直な直線。 -/
noncomputable def normal (u : ℝ) : Set Plane :=
  {X | ⟪X - !₂[u, f u], !₂[1, deriv f u]⟫_ℝ = 0}

/-- α，β の条件：C の接線で点 (s, t) を通るものは2つで，その接点の x 座標は α と β であり，
小さい方（l₁ の接点の x 座標）が α，もう一方（l₂ の接点の x 座標）が β である。 -/
def IsContacts (s t α β : ℝ) : Prop :=
  {u | !₂[s, t] ∈ tangent u} = {α, β} ∧ α < β

/-- R の条件：点 (s, t) を通る2本の接線の接点における C の法線の交点である。 -/
def IsR (s t : ℝ) (R : Plane) : Prop :=
  ∃ α β, IsContacts s t α β ∧ normal α ∩ normal β = {R}

/-- (3) の対象：点 (s, t) が直線 y = k 上を動くときの点 R の軌跡 C_k。 -/
def locus (k : ℝ) : Set Plane := {R | ∃ s, IsR s k R}

/-- (4) の対象：C と C_k が2つの交点をもつような k（k > 0）の値の範囲。 -/
def kRange : Set ℝ := {k | 0 < k ∧ (C ∩ locus k).encard = 2}

/-- C と C_k で囲まれた部分：C 上にも C_k 上にもない点のうち，C と C_k を横切らずに行ける範囲
（C と C_k の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (k : ℝ) : Set Plane :=
  closure {p | p ∉ C ∪ locus k ∧ Bornology.IsBounded (connectedComponentIn (C ∪ locus k)ᶜ p)}

/-- C と C_k で囲まれた部分の面積 S_k。 -/
noncomputable def S (k : ℝ) : ℝ := (volume (region k)).toReal

/-- t > 0 のとき，C の接線で点 (s, t) を通るものはちょうど2つあり，接点の x 座標 α，β（α < β）が
存在する。 -/
theorem exists_isContacts (s : ℝ) {t : ℝ} (ht : 0 < t) : ∃ α β, IsContacts s t α β := by
  sorry

/-- (1) α = s - √(s² + t)，β = s + √(s² + t)。 -/
theorem part1 {s t α β : ℝ} (ht : 0 < t) (h : IsContacts s t α β) :
    α = s - √(s ^ 2 + t) ∧ β = s + √(s ^ 2 + t) := by
  sorry

/-- t > 0 のとき，2つの接点における C の法線の交点 R がただ1つ存在する。 -/
theorem existsUnique_isR (s : ℝ) {t : ℝ} (ht : 0 < t) : ∃! R, IsR s t R := by
  sorry

/-- (2) R の座標は (4st, -4s² - t - 1/2)。 -/
theorem part2 {s t : ℝ} {R : Plane} (ht : 0 < t) (hR : IsR s t R) :
    R = !₂[4 * s * t, -4 * s ^ 2 - t - 1 / 2] := by
  sorry

/-- (3) 点 R の軌跡 C_k の方程式は y = -x²/(4k²) - k - 1/2。 -/
theorem part3 {k : ℝ} (hk : 0 < k) :
    locus k = {X | X 1 = -(X 0) ^ 2 / (4 * k ^ 2) - k - 1 / 2} := by
  sorry

/-- (4) C と C_k が2つの交点をもつような k の値の範囲は k > 1/2。 -/
theorem part4 : kRange = Set.Ioi (1 / 2) := by
  sorry

/-- (5) k が (4) の範囲にあるとき，S_k = 2√2 k(2k + 1)/(3√(2k - 1))。 -/
theorem part5 {k : ℝ} (hk : k ∈ kRange) :
    S k = 2 * √2 * k * (2 * k + 1) / (3 * √(2 * k - 1)) := by
  sorry

/-- (6) k が (4) の範囲を動くとき，S_k/k のとり得る値の範囲は S_k/k ≥ 8/3。 -/
theorem part6 : (fun k ↦ S k / k) '' kRange = Set.Ici (8 / 3) := by
  sorry

end NyushiMath.TUS.Y2026.SciCommon.Problem03
