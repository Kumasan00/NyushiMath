module

public import Mathlib

/-!
# 区分的に定義された関数のつなぎ目での微分可能性

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 点 x₀ の左側で式 u，右側で式 v に一致する関数 f（u，v は x₀ で微分可能）が x₀ で微分可能である
  ための条件は，つなぎ目で値が一致し（u(x₀) = v(x₀) = f(x₀)），微分係数が一致する（u'(x₀) = v'(x₀)）
  こと。このとき f'(x₀) = u'(x₀)。
- 必要性の向きは片側だけで言える：x₀ で微分可能な f が x₀ の片側で u に一致すれば，u(x₀) = f(x₀)，
  u'(x₀) = f'(x₀)。

「x₀ の左側（右側）で u に一致する」は `f =ᶠ[𝓝[<] x₀] u`（`𝓝[>] x₀`）で表す。x₀ での f の値は
問わない（f(x₀) がどちらの式で定められていてもよい）。Mathlib には部品
（`HasDerivWithinAt.union`・`HasDerivWithinAt.congr_of_eventuallyEq`・`UniqueDiffWithinAt.eq_deriv`）
だけがある。
-/

@[expose] public section

namespace NyushiMath

open Filter Topology Set

/-- つなぎ目で微分可能なら値と微分係数が一致する（片側）：x₀ で微分可能な関数 f が，x₀ の片側 s
（(x₀, ∞) または (-∞, x₀)）で x₀ において微分可能な関数 u に一致するならば，u(x₀) = f(x₀)
（つなぎ目で連続）かつ u'(x₀) = f'(x₀)。 -/
theorem eq_and_deriv_eq_of_eventuallyEq {f u : ℝ → ℝ} {u' x₀ : ℝ} {s : Set ℝ}
    [(𝓝[s] x₀).NeBot] (hs : UniqueDiffWithinAt ℝ s x₀) (hf : DifferentiableAt ℝ f x₀)
    (hu : HasDerivAt u u' x₀) (h : f =ᶠ[𝓝[s] x₀] u) : u x₀ = f x₀ ∧ u' = deriv f x₀ := by
  have hval : u x₀ = f x₀ :=
    tendsto_nhds_unique (hu.continuousAt.continuousWithinAt.tendsto.congr' h.symm)
      hf.continuousAt.continuousWithinAt.tendsto
  exact ⟨hval, hs.eq_deriv _ (hu.hasDerivWithinAt.congr_of_eventuallyEq h hval.symm)
    hf.hasDerivAt.hasDerivWithinAt⟩

/-- 値と微分係数が一致すればつなぎ目で微分可能：関数 f が x₀ の左側で u，右側で v に一致し，
u(x₀) = v(x₀) = f(x₀)，u'(x₀) = v'(x₀) = f' ならば，f は x₀ で微分可能で f'(x₀) = f'。 -/
theorem hasDerivAt_of_eventuallyEq {f u v : ℝ → ℝ} {f' x₀ : ℝ} (hu : HasDerivAt u f' x₀)
    (hv : HasDerivAt v f' x₀) (hl : f =ᶠ[𝓝[<] x₀] u) (hr : f =ᶠ[𝓝[>] x₀] v)
    (hux : u x₀ = f x₀) (hvx : v x₀ = f x₀) : HasDerivAt f f' x₀ := by
  have h := (hu.hasDerivWithinAt.congr_of_eventuallyEq hl hux.symm).union
    (hv.hasDerivWithinAt.congr_of_eventuallyEq hr hvx.symm)
  rwa [Iio_union_Ioi, compl_eq_univ_sdiff, hasDerivWithinAt_sdiff_singleton,
    hasDerivWithinAt_univ] at h

/-- 区分的に定義された関数のつなぎ目での微分可能性：関数 f が x₀ の左側で u，右側で v に一致する
（u，v は x₀ で微分可能）とき，f が x₀ で微分可能であるための条件は，つなぎ目で値が一致し
（u(x₀) = f(x₀)，v(x₀) = f(x₀)），微分係数が一致する（u'(x₀) = v'(x₀)）こと。
`eq_and_deriv_eq_of_eventuallyEq` と `hasDerivAt_of_eventuallyEq` から。 -/
theorem differentiableAt_iff_of_eventuallyEq {f u v : ℝ → ℝ} {u' v' x₀ : ℝ}
    (hu : HasDerivAt u u' x₀) (hv : HasDerivAt v v' x₀) (hl : f =ᶠ[𝓝[<] x₀] u)
    (hr : f =ᶠ[𝓝[>] x₀] v) :
    DifferentiableAt ℝ f x₀ ↔ u x₀ = f x₀ ∧ v x₀ = f x₀ ∧ u' = v' := by
  constructor
  · intro hf
    obtain ⟨hux, hu'⟩ := eq_and_deriv_eq_of_eventuallyEq (uniqueDiffWithinAt_Iio x₀) hf hu hl
    obtain ⟨hvx, hv'⟩ := eq_and_deriv_eq_of_eventuallyEq (uniqueDiffWithinAt_Ioi x₀) hf hv hr
    exact ⟨hux, hvx, hu'.trans hv'.symm⟩
  · rintro ⟨hux, hvx, rfl⟩
    exact (hasDerivAt_of_eventuallyEq hu hv hl hr hux hvx).differentiableAt

end NyushiMath
