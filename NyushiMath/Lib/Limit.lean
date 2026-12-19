module

public import Mathlib

/-!
# 分母が 0 に近づく商の極限

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 分子 f(x) → c（c ≠ 0），分母 g(x) → 0 のとき，商 f(x)/g(x) は c と g(x) の符号が同じなら +∞，
  異なるなら -∞ に発散する（分母 → +0 なら g(x) > 0，-0 なら g(x) < 0 で 0 に近づく）。

x → a - 0，x → a + 0，x → ∞ などの極限をまとめてフィルター `l` で表す（片側極限は `𝓝[<] a`・
`𝓝[>] a`）。分母が 0 に近づくことは `Tendsto g l (𝓝 0)`，その符号は `∀ᶠ x in l, g x < 0` で書く。

Mathlib には逆数の極限 `Filter.Tendsto.inv_tendsto_nhdsLT_zero`（g → -0 なら 1/g → -∞）と
積の極限 `Filter.Tendsto.pos_mul_atBot` などがあるが，分母の符号から `𝓝[<] 0` への収束を導き，
商の形にした定理はない。
-/

@[expose] public section

namespace NyushiMath

open Filter Topology

variable {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}

/-- 分子 → 正の定数 c，分母 → -0 のとき，商 → -∞。 -/
theorem tendsto_div_atBot_of_pos_of_neg (hc : 0 < c) (hf : Tendsto f l (𝓝 c))
    (hg : Tendsto g l (𝓝 0)) (hg' : ∀ᶠ x in l, g x < 0) :
    Tendsto (fun x ↦ f x / g x) l atBot := by
  simp only [div_eq_mul_inv]
  exact hf.pos_mul_atBot hc (tendsto_nhdsWithin_iff.2 ⟨hg, hg'⟩).inv_tendsto_nhdsLT_zero

/-- 分子 → 正の定数 c，分母 → +0 のとき，商 → +∞。 -/
theorem tendsto_div_atTop_of_pos_of_pos (hc : 0 < c) (hf : Tendsto f l (𝓝 c))
    (hg : Tendsto g l (𝓝 0)) (hg' : ∀ᶠ x in l, 0 < g x) :
    Tendsto (fun x ↦ f x / g x) l atTop := by
  simp only [div_eq_mul_inv]
  exact hf.pos_mul_atTop hc (tendsto_nhdsWithin_iff.2 ⟨hg, hg'⟩).inv_tendsto_nhdsGT_zero

/-- 分子 → 負の定数 c，分母 → -0 のとき，商 → +∞。 -/
theorem tendsto_div_atTop_of_neg_of_neg (hc : c < 0) (hf : Tendsto f l (𝓝 c))
    (hg : Tendsto g l (𝓝 0)) (hg' : ∀ᶠ x in l, g x < 0) :
    Tendsto (fun x ↦ f x / g x) l atTop := by
  simp only [div_eq_mul_inv]
  exact hf.neg_mul_atBot hc (tendsto_nhdsWithin_iff.2 ⟨hg, hg'⟩).inv_tendsto_nhdsLT_zero

/-- 分子 → 負の定数 c，分母 → +0 のとき，商 → -∞。 -/
theorem tendsto_div_atBot_of_neg_of_pos (hc : c < 0) (hf : Tendsto f l (𝓝 c))
    (hg : Tendsto g l (𝓝 0)) (hg' : ∀ᶠ x in l, 0 < g x) :
    Tendsto (fun x ↦ f x / g x) l atBot := by
  simp only [div_eq_mul_inv]
  exact hf.neg_mul_atTop hc (tendsto_nhdsWithin_iff.2 ⟨hg, hg'⟩).inv_tendsto_nhdsGT_zero

end NyushiMath
