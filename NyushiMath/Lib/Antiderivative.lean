module

public import Mathlib

/-!
# 不定積分

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 不定積分は積分定数の差を除いて一意：区間（連結な開集合）s で G'(x) = f(x) のとき，
  s で F'(x) = f(x) ⟺ ある定数 C について s で F(x) = G(x) + C。
  「∫ f(x) dx = G(x) + C」を，原始関数 F 全体がこの形であることとして書いたもの。

Mathlib には，導関数が等しい2関数の差が定数であること（`IsOpen.exists_eq_add_of_deriv_eq`，
`deriv`・`DifferentiableOn` の形で片方向）だけがある。
-/

@[expose] public section

namespace NyushiMath

/-- 不定積分は積分定数の差を除いて一意：連結な開集合（開区間など）s で G'(x) = f(x) のとき，
s で F'(x) = f(x) ⟺ ある定数 C について s で F(x) = G(x) + C（F - G の導関数は 0 なので定数）。 -/
theorem hasDerivAt_iff_exists_eq_add {F G f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hG : ∀ x ∈ s, HasDerivAt G (f x) x) :
    (∀ x ∈ s, HasDerivAt F (f x) x) ↔ ∃ C, ∀ x ∈ s, F x = G x + C := by
  constructor
  · intro hF
    obtain ⟨C, hC⟩ := hs.exists_eq_add_of_deriv_eq hs'
      (fun x hx ↦ (hF x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hG x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hF x hx).deriv.trans (hG x hx).deriv.symm)
    exact ⟨C, fun x hx ↦ hC hx⟩
  · rintro ⟨C, hC⟩ x hx
    refine ((hG x hx).add_const C).congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hC y hy

/-- 不定積分は積分定数の差を除いて一意（実数全体）：すべての x で G'(x) = f(x) のとき，
すべての x で F'(x) = f(x) ⟺ ある定数 C についてすべての x で F(x) = G(x) + C。
`hasDerivAt_iff_exists_eq_add` で s が実数全体の場合。 -/
theorem hasDerivAt_iff_exists_eq_add_univ {F G f : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (f x) x) :
    (∀ x, HasDerivAt F (f x) x) ↔ ∃ C, ∀ x, F x = G x + C := by
  simpa using hasDerivAt_iff_exists_eq_add isOpen_univ isPreconnected_univ fun x _ ↦ hG x

end NyushiMath
