module

public import Mathlib

/-!
# 不定積分

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 不定積分は積分定数の差を除いて一意：区間（連結な開集合）s で G'(x) = f(x) のとき，
  s で F'(x) = f(x) ⟺ ある定数 C について s で F(x) = G(x) + C。
  「∫ f(x) dx = G(x) + C」を，原始関数 F 全体がこの形であることとして書いたもの。
- e^{αx} sin βx・e^{αx} cos βx の原始関数（α² + β² ≠ 0）：
  ∫ e^{αx} sin βx dx = e^{αx}(α sin βx - β cos βx)/(α² + β²) + C，
  ∫ e^{αx} cos βx dx = e^{αx}(α cos βx + β sin βx)/(α² + β²) + C。
  ふつうは部分積分を2回して導く。

Mathlib には，導関数が等しい2関数の差が定数であること（`IsOpen.exists_eq_add_of_deriv_eq`，
`deriv`・`DifferentiableOn` の形で片方向）だけがある。e^{αx} sin βx・e^{αx} cos βx の原始関数は
Mathlib にない（複素数の指数関数の広義積分 `integral_exp_mul_complex_Ioi` だけがある）。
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

open Real in
/-- e^{αx} sin βx の原始関数：α² + β² ≠ 0 のとき，
{e^{αx}(α sin βx - β cos βx)/(α² + β²)}' = e^{αx} sin βx。 -/
theorem hasDerivAt_antideriv_exp_mul_sin {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) (x : ℝ) :
    HasDerivAt (fun x ↦ exp (α * x) * (α * sin (β * x) - β * cos (β * x)) / (α ^ 2 + β ^ 2))
      (exp (α * x) * sin (β * x)) x := by
  have hl : HasDerivAt (fun x ↦ α * x) α x := by simpa using (hasDerivAt_id x).const_mul α
  have hb : HasDerivAt (fun x ↦ β * x) β x := by simpa using (hasDerivAt_id x).const_mul β
  convert (hl.exp.fun_mul ((hb.sin.const_mul α).fun_sub (hb.cos.const_mul β))).div_const
    (α ^ 2 + β ^ 2) using 1
  field_simp
  ring

open Real in
/-- e^{αx} cos βx の原始関数：α² + β² ≠ 0 のとき，
{e^{αx}(α cos βx + β sin βx)/(α² + β²)}' = e^{αx} cos βx。 -/
theorem hasDerivAt_antideriv_exp_mul_cos {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) (x : ℝ) :
    HasDerivAt (fun x ↦ exp (α * x) * (α * cos (β * x) + β * sin (β * x)) / (α ^ 2 + β ^ 2))
      (exp (α * x) * cos (β * x)) x := by
  have hl : HasDerivAt (fun x ↦ α * x) α x := by simpa using (hasDerivAt_id x).const_mul α
  have hb : HasDerivAt (fun x ↦ β * x) β x := by simpa using (hasDerivAt_id x).const_mul β
  convert (hl.exp.fun_mul ((hb.cos.const_mul α).fun_add (hb.sin.const_mul β))).div_const
    (α ^ 2 + β ^ 2) using 1
  field_simp
  ring

end NyushiMath
