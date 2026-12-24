module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem04/README.md)

f の定義域は 0 ≦ x < a なので，f' は区間 `Ico 0 a` の中での微分係数 `derivWithin f (Ico 0 a)`
（x = 0 では右側微分係数）で表す。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem04

open Filter MeasureTheory Real Set Topology

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 関数 f の条件：区間 0 ≦ x < a で微分可能で，(i) 0 ≦ t < a のとき曲線 y = f(x) の区間
0 ≦ x ≦ t における長さが a log((a + t)/(a - t)) - t に等しく，(ii) 0 ≦ x < a で f'(x) ≦ 0，
(iii) f(a/2) = 0。 -/
def IsF (a : ℝ) (f : ℝ → ℝ) : Prop :=
  DifferentiableOn ℝ f (Ico 0 a) ∧
    (∀ t ∈ Ico 0 a, arcLength (fun x ↦ (!₂[x, f x] : Plane)) 0 t =
      ENNReal.ofReal (a * log ((a + t) / (a - t)) - t)) ∧
    (∀ x ∈ Ico 0 a, derivWithin f (Ico 0 a) x ≤ 0) ∧
    f (a / 2) = 0

/-- 曲線 C：y = f(x)（0 ≦ x < a）。 -/
def C (a : ℝ) (f : ℝ → ℝ) : Set Plane := {p | p 0 ∈ Ico 0 a ∧ p 1 = f (p 0)}

/-- x 軸。 -/
def xAxis : Set Plane := {p | p 1 = 0}

/-- y 軸。 -/
def yAxis : Set Plane := {p | p 0 = 0}

/-- 曲線 C と x 軸および y 軸によって囲まれた部分：C，x 軸，y 軸のどの上にもない点のうち，
これらを横切らずに行ける範囲（C，x 軸，y 軸の和集合の補集合の連結成分）が有界であるもの全体の
閉包（囲まれた部分は境界を含む）。 -/
def region (a : ℝ) (f : ℝ → ℝ) : Set Plane :=
  closure {p | p ∉ C a f ∪ xAxis ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (C a f ∪ xAxis ∪ yAxis)ᶜ p)}

/-- 囲まれた部分の面積 S₁(a)。 -/
noncomputable def S₁ (a : ℝ) (f : ℝ → ℝ) : ℝ := (volume (region a f)).toReal

/-- 点 P(a/2, 0)。 -/
noncomputable def P (a : ℝ) : Plane := !₂[a / 2, 0]

/-- C 上の点 P における接線 L：点 P を通り，傾きが微分係数 f'(a/2) の直線。 -/
noncomputable def L (a : ℝ) (f : ℝ → ℝ) : Set Plane :=
  {p | p 1 - P a 1 = derivWithin f (Ico 0 a) (a / 2) * (p 0 - P a 0)}

/-- 点 Q は接線 L と y 軸との交点。 -/
def IsQ (a : ℝ) (f : ℝ → ℝ) (Q : Plane) : Prop := L a f ∩ yAxis = {Q}

/-- 線分 PQ を (2 - a) : (1 + a) に内分する点 R。 -/
noncomputable def R (a : ℝ) (Q : Plane) : Plane :=
  AffineMap.lineMap (P a) Q ((2 - a) / ((2 - a) + (1 + a)))

/-- 三角形 OPR の面積 S₂(a)。 -/
noncomputable def S₂ (a : ℝ) (Q : Plane) : ℝ := (volume (convexHull ℝ {0, P a, R a Q})).toReal

/-- a > 0 のとき，条件を満たす関数 f が存在する。 -/
theorem exists_isF {a : ℝ} (ha : 0 < a) : ∃ f, IsF a f := by
  sorry

/-- 点 P は C 上にある。 -/
theorem P_mem_C {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) : P a ∈ C a f :=
  ⟨⟨by simp only [P, Matrix.cons_val_zero]; linarith,
    by simp only [P, Matrix.cons_val_zero]; linarith⟩, by simp [P, hf.2.2.2]⟩

/-- 接線 L と y 軸との交点 Q が存在する。 -/
theorem exists_isQ (a : ℝ) (f : ℝ → ℝ) : ∃ Q, IsQ a f Q := by
  sorry

/-- 問1 f(x) = a log(4(a² - x²)/(3a²))（0 ≦ x < a）。グラフは x = 0 で y = a log(4/3) から水平な
接線で始まり，減少し，上に凸で，x 軸と点 (a/2, 0) だけで交わり，x → a - 0 で -∞ に発散する。 -/
theorem part1 {a : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : IsF a f) :
    (∀ x ∈ Ico 0 a, f x = a * log (4 * (a ^ 2 - x ^ 2) / (3 * a ^ 2))) ∧
      f 0 = a * log (4 / 3) ∧ derivWithin f (Ico 0 a) 0 = 0 ∧
      StrictAntiOn f (Ico 0 a) ∧ StrictConcaveOn ℝ (Ico 0 a) f ∧
      {x ∈ Ico 0 a | f x = 0} = {a / 2} ∧
      Tendsto f (𝓝[<] a) atBot := by
  sorry

/-- 問2 0 < a < 1 のとき，S₁(a) と S₂(a) の大小は a = 20 - 18 log 3（0 と 1 の間の数）を境に
入れかわる：S₁(a) < S₂(a) となるのは a < 20 - 18 log 3，S₁(a) = S₂(a) となるのは
a = 20 - 18 log 3，S₁(a) > S₂(a) となるのは a > 20 - 18 log 3 のとき。 -/
theorem part2 {a : ℝ} {f : ℝ → ℝ} {Q : Plane} (ha : a ∈ Ioo 0 1) (hf : IsF a f)
    (hQ : IsQ a f Q) :
    20 - 18 * log 3 ∈ Ioo 0 1 ∧
      (S₁ a f < S₂ a Q ↔ a < 20 - 18 * log 3) ∧
      (S₁ a f = S₂ a Q ↔ a = 20 - 18 * log 3) ∧
      (S₂ a Q < S₁ a f ↔ 20 - 18 * log 3 < a) := by
  sorry

end NyushiMath.NMS.Y2026.Medicine.Problem04
