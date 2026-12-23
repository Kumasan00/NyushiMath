module

public import Mathlib

/-!
# 浜松医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2025/Medicine/Problem01/README.md)

係数がすべて実数の多項式 f(x) を `f : ℝ[X]`，その導関数 f'(x) を `derivative f` で表す。重複度は
複素数の解に対して定義されているので，f(x) を複素数係数の多項式とみたもの
`f.map (algebraMap ℝ ℂ)` について述べる。
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2025.Medicine.Problem01

open Polynomial

/-- （注意）の定義：x₀ は方程式 g(x) = 0 の重複度 k の解である。すなわち，自然数 k と
多項式 h(x) を用いて g(x) = (x - x₀)ᵏ h(x)，h(x₀) ≠ 0 とかける。 -/
def IsSolutionOfMultiplicity (g : ℂ[X]) (x₀ : ℂ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ h : ℂ[X], g = (X - C x₀) ^ k * h ∧ h.eval x₀ ≠ 0

/-- α₁，…，αₘ は f(x) = 0 の異なる実数解の全体で，それぞれの重複度は d₁，…，dₘ である。 -/
def IsRealSolutions (f : ℝ[X]) {m : ℕ} (α : Fin m → ℝ) (d : Fin m → ℕ) : Prop :=
  Function.Injective α ∧ Set.range α = {x | f.eval x = 0} ∧
    ∀ i, IsSolutionOfMultiplicity (f.map (algebraMap ℝ ℂ)) (α i) (d i)

/-- 0 でない多項式 f(x) に対して，f(x) = 0 の異なる実数解の全体 α₁，…，αₘ とそれぞれの重複度
d₁，…，dₘ が存在し，重複度の和は，重複度を込めて数えた実数解の個数（`f.roots` の要素の個数）に
等しい。 -/
theorem exists_isRealSolutions {f : ℝ[X]} (hf : f ≠ 0) :
    ∃ (m : ℕ) (α : Fin m → ℝ) (d : Fin m → ℕ),
      IsRealSolutions f α d ∧ ∑ i, d i = f.roots.card := by
  sorry

/-- (a) 係数がすべて実数の n 次多項式 f(x) に対して，異なる実数 α，β（α < β）が方程式 f(x) = 0 の
解ならば，f'(x) = 0 の実数解 γ（α < γ < β）が存在する。 -/
theorem part1 {n : ℕ} (hn : 1 ≤ n) {f : ℝ[X]} (hf : f.natDegree = n) {α β : ℝ} (hαβ : α < β)
    (hα : f.eval α = 0) (hβ : f.eval β = 0) :
    ∃ γ, α < γ ∧ γ < β ∧ (derivative f).eval γ = 0 := by
  sorry

/-- (b) 実数 α が f(x) = 0 の重複度 d の解で，d ≧ 2 ならば，α は f'(x) = 0 の重複度 d - 1 の解で
ある。 -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) {f : ℝ[X]} (hf : f.natDegree = n) {α : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hα : IsSolutionOfMultiplicity (f.map (algebraMap ℝ ℂ)) α d) :
    IsSolutionOfMultiplicity ((derivative f).map (algebraMap ℝ ℂ)) α (d - 1) := by
  sorry

/-- (C) n 次多項式 f(x) に対する方程式 f(x) = 0 の実数解の個数が（重複度を込めて）n 個のとき，
異なる m 個の実数解の重複度を dᵢ とすれば，(m - 1) + ∑ (dᵢ - 1) = n - 1 である。 -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) {f : ℝ[X]} (hf : f.natDegree = n) {m : ℕ} {α : Fin m → ℝ}
    {d : Fin m → ℕ} (hα : IsRealSolutions f α d) (hcount : ∑ i, d i = n) :
    ((m : ℤ) - 1) + ∑ i, ((d i : ℤ) - 1) = n - 1 := by
  sorry

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem01
