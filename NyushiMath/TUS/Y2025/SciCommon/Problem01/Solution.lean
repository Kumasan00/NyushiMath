module

public import Mathlib

/-!
# 東京理科大学 2025年度入試 理学部第一部 学部共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/SciCommon/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.SciCommon.Problem01

open Real Polynomial

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- (2) の双曲線 C: x² - y² = 1。 -/
def C : Set Plane := {X | X 0 ^ 2 - X 1 ^ 2 = 1}

/-- (2) の直線 ℓ: y = 2x + k。 -/
def ℓ (k : ℝ) : Set Plane := {X | X 1 = 2 * X 0 + k}

/-- C の x < 0 の部分を x = g(y) と表す関数 g(y) = -√(y² + 1)。 -/
noncomputable def g (y : ℝ) : ℝ := -√(y ^ 2 + 1)

/-- C の x < 0 の部分 x = g(y) の y = t における接線：点 (g(t), t) を通り，y に対する x の変化率が
微分係数 g'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set Plane := {X | X 0 = deriv g t * (X 1 - t) + g t}

/-- (2) (a) の条件：x < 0 において C と ℓ が点 T で接する（T は C の x < 0 の部分の点で，ℓ は T に
おける C の接線）。 -/
def IsTangentAt (k : ℝ) (T : Plane) : Prop := T ∈ C ∧ T 0 < 0 ∧ ℓ k = tangent (T 1)

/-- (2) (b)(c) の条件：x < 0 において，C と ℓ は2つの交点 Q₁，Q₂ をもつ（x < 0 の範囲の交点の全体が
異なる2点 Q₁，Q₂）。 -/
def IsInter (k : ℝ) (Q₁ Q₂ : Plane) : Prop := Q₁ ≠ Q₂ ∧ {X ∈ C ∩ ℓ k | X 0 < 0} = {Q₁, Q₂}

/-- (2) (b) の対象：√3 < k（(ウ) の値を代入）の範囲で k を動かすときの，C と ℓ の x < 0 における
2つの交点の中点 P の軌跡。 -/
def locus : Set Plane := {P | ∃ k, √3 < k ∧ ∃ Q₁ Q₂, IsInter k Q₁ Q₂ ∧ P = midpoint ℝ Q₁ Q₂}

/-- (3) の方程式の左辺 x³ + px + q（x の実数係数の多項式）。 -/
noncomputable def f (p q : ℝ) : ℝ[X] := X ^ 3 + Polynomial.C p * X + Polynomial.C q

/-- (3) の条件：x³ + px + q = 0 の3つの解が x₁，x₂，x₃ である（複素数の範囲で，2重解は2個，3重解は
3個と数えて並べた解の全体が x₁，x₂，x₃）。 -/
def IsRoots (p q : ℝ) (x₁ x₂ x₃ : ℂ) : Prop := (f p q).aroots ℂ = {x₁, x₂, x₃}

/-- (3) の D = (x₁ - x₂)²(x₁ - x₃)²(x₂ - x₃)²。 -/
def D (x₁ x₂ x₃ : ℂ) : ℂ := (x₁ - x₂) ^ 2 * (x₁ - x₃) ^ 2 * (x₂ - x₃) ^ 2

/-- x³ + px + q = 0 が重解をもつ：2重解は2個，3重解は3個と数えるとき，2個以上と数えられる解がある。 -/
def HasMultipleRoot (p q : ℝ) : Prop := ∃ x, 2 ≤ ((f p q).aroots ℂ).count x

/-- (3) (c) の条件：x₁ = 1 のとき，p に対する D の値が実数 d である。 -/
def IsDValue (p d : ℝ) : Prop := ∃ q x₂ x₃, IsRoots p q 1 x₂ x₃ ∧ D 1 x₂ x₃ = d

/-- C の x < 0 の部分は，曲線 x = g(y) である。 -/
theorem mem_C_and_neg_iff (X : Plane) : X ∈ C ∧ X 0 < 0 ↔ X 0 = g (X 1) := by
  have hpos : 0 < X 1 ^ 2 + 1 := by positivity
  change X 0 ^ 2 - X 1 ^ 2 = 1 ∧ X 0 < 0 ↔ X 0 = -√(X 1 ^ 2 + 1)
  constructor
  · rintro ⟨h, h0⟩
    rw [show X 1 ^ 2 + 1 = X 0 ^ 2 by linarith, sqrt_sq_eq_abs, abs_of_neg h0, neg_neg]
  · intro h
    rw [h, neg_sq, sq_sqrt hpos.le]
    exact ⟨by ring, neg_lt_zero.2 (sqrt_pos.2 hpos)⟩

/-- √3 < k のとき，C と ℓ は x < 0 において2つの交点をもつ。 -/
theorem exists_isInter {k : ℝ} (hk : √3 < k) : ∃ Q₁ Q₂, IsInter k Q₁ Q₂ := by
  sorry

/-- どの実数 p についても，x₁ = 1 が解となる実数 q と，残りの2つの解 x₂，x₃ がとれる。 -/
theorem exists_isRoots_one (p : ℝ) : ∃ q x₂ x₃, IsRoots p q 1 x₂ x₃ := by
  have hd : (f p (-1 - p)).natDegree = 3 := by unfold f; compute_degree!
  have h0 : f p (-1 - p) ≠ 0 := by
    intro h
    simp [h] at hd
  have h1 : (1 : ℂ) ∈ (f p (-1 - p)).aroots ℂ := by
    rw [mem_aroots]
    exact ⟨h0, by simp [f]⟩
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem h1
  have hc : ((f p (-1 - p)).aroots ℂ).card = 3 := by
    rw [IsAlgClosed.card_aroots_eq_natDegree, hd]
  rw [ht, Multiset.card_cons] at hc
  obtain ⟨x₂, x₃, h⟩ := Multiset.card_eq_two.1 (Nat.succ_injective hc)
  exact ⟨-1 - p, x₂, x₃, by rw [IsRoots, ht, h]; rfl⟩

/-- (1) (ア)(イ) ∫₀^π √(sin³x - sin⁵x) dx = 4/5。 -/
theorem part1 : ∫ x in 0..π, √(sin x ^ 3 - sin x ^ 5) = 4 / 5 := by
  sorry

/-- (2) (a) (ウ) x < 0 において C と ℓ が交点をもつための条件は √3 ≦ k。(エ)～(ク) x < 0 において
C と ℓ が接するときの接点は (-(2/3)√3, -√3/3)。 -/
theorem part2_1 :
    (∀ k, (∃ X ∈ C ∩ ℓ k, X 0 < 0) ↔ √3 ≤ k) ∧
      {T | ∃ k, IsTangentAt k T} = {!₂[-(2 / 3) * √3, -(√3 / 3)]} := by
  sorry

/-- (2) (b) (ケ)～(ス) 点 P の軌跡は y = (1/2)x の x < -(2/3)√3 の部分。 -/
theorem part2_2 : locus = {P | P 1 = 1 / 2 * P 0 ∧ P 0 < -(2 / 3) * √3} := by
  sorry

/-- (2) (c) (セ)～(ツ) 線分 Q₁Q₂ の長さは (2/3)√(5k² - 15)。(テ)～(ニ) 線分 Q₁Q₂ の長さが 2 となるのは
k = 2√30/5 のとき。 -/
theorem part2_3 :
    (∀ k Q₁ Q₂, IsInter k Q₁ Q₂ → dist Q₁ Q₂ = 2 / 3 * √(5 * k ^ 2 - 15)) ∧
      {k | ∃ Q₁ Q₂, IsInter k Q₁ Q₂ ∧ dist Q₁ Q₂ = 2} = {2 * √30 / 5} := by
  sorry

/-- (3) (a) (ヌ)～(ヒ) x₁ = 1 - √2i のとき，他の2つの解は 1 + √2i と -2 であり，p = -1，q = 6。 -/
theorem part3_1 (p q : ℝ) (x₂ x₃ : ℂ) :
    IsRoots p q (1 - √2 * Complex.I) x₂ x₃ ↔
      ({x₂, x₃} : Multiset ℂ) = {1 + √2 * Complex.I, -2} ∧ p = -1 ∧ q = 6 := by
  sorry

/-- (3) (b) x₁ = 1 のとき，(フ)～(メ) D = -4p³ - 27p² - 54p - 27。(モ)(ヤ)(ユ) x³ + px + q = 0 が重解を
もつような p の値は -3 と -3/4。 -/
theorem part3_2 :
    (∀ p q x₂ x₃, IsRoots p q 1 x₂ x₃ →
      D 1 x₂ x₃ = -4 * (p : ℂ) ^ 3 - 27 * (p : ℂ) ^ 2 - 54 * (p : ℂ) - 27) ∧
      {p | ∃ q x₂ x₃, IsRoots p q 1 x₂ x₃ ∧ HasMultipleRoot p q} = {-3, -(3 / 4)} := by
  sorry

/-- (3) (c) x₁ = 1，-3 ≦ p ≦ 3 とする。(ヨ)(ラ)(リ) D（(b) より実数）の最大値は 27/4 であり，
(ル)(レ) そのときの p の値は -3/2。 -/
theorem part3_3 :
    IsGreatest {d | ∃ p ∈ Set.Icc (-3) 3, IsDValue p d} (27 / 4) ∧
      {p ∈ Set.Icc (-3) 3 | IsDValue p (27 / 4)} = {-(3 / 2)} := by
  sorry

end NyushiMath.TUS.Y2025.SciCommon.Problem01
