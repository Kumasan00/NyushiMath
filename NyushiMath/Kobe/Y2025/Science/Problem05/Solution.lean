module

public import Mathlib
import NyushiMath.Lib.ArcLength

/-!
# 神戸大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem05

open Set

/-- f の条件：x ≥ 0 で連続，x ≥ 0 で f(x) ≥ 0，x > 0 で微分可能，導関数 f'(x) は（x > 0 で）連続。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ f x) ∧ DifferentiableOn ℝ f (Ioi 0) ∧
    ContinuousOn (deriv f) (Ioi 0)

/-- g(t)：原点 O と点 P(t, f(t)) の距離。 -/
noncomputable def g (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[t, f t]

/-- h(t)：曲線 y = f(x)（1 ≤ x ≤ t）の長さ。曲線 x ↦ (x, f(x)) の全変動（内接する折れ線の
長さの上限）で，t = 1 では 0。 -/
noncomputable def h (f : ℝ → ℝ) (t : ℝ) : ENNReal :=
  eVariationOn (fun x ↦ (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) (Icc 1 t)

/-- (1) t > 1 とし，開区間 (1, t) で常に f(x) - x f'(x) = 0 ならば，閉区間 [1, t] で
f(x)/x は定数である。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) {t : ℝ} (ht : 1 < t)
    (h0 : ∀ x ∈ Ioo 1 t, f x - x * deriv f x = 0) :
    ∃ c, ∀ x ∈ Icc 1 t, f x / x = c := by
  sorry

/-- (2) の仮定を満たす f が存在する（例：f(x) = √3 x）。 -/
theorem exists_isF : ∃ f, IsF f ∧ ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2 := by
  sorry

/-- t ≥ 1 のとき，曲線 y = f(x)（1 ≤ x ≤ t）の長さは h(t) = ∫_1^t √(1 + f'(x)²) dx。 -/
theorem h_eq {f : ℝ → ℝ} (hf : IsF f) {t : ℝ} (ht : 1 ≤ t) :
    h f t = ENNReal.ofReal (∫ x in 1..t, √(1 + deriv f x ^ 2)) := by
  have hsub : Icc 1 t ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le one_pos hx.1
  exact NyushiMath.eVariationOn_graph_eq_integral_sqrt ht
    (fun x hx ↦ (hf.2.2.1.differentiableAt (Ioi_mem_nhds (hsub hx))).hasDerivAt)
    (hf.2.2.2.mono hsub)

/-- (2) t ≥ 1 を満たす任意の t で g(t) = h(t) + 2 ならば，f(1) = √3 で，t ≥ 1 のとき
f(t) = √3 t。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) :
    f 1 = √3 ∧ ∀ t ≥ 1, f t = √3 * t := by
  sorry

end NyushiMath.Kobe.Y2025.Science.Problem05
