module

public import Mathlib

/-!
# 分母が 0 に近づく商の極限・三角関数の極限

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 分子 f(x) → c（c ≠ 0），分母 g(x) → 0 のとき，商 f(x)/g(x) は c と g(x) の符号が同じなら +∞，
  異なるなら -∞ に発散する（分母 → +0 なら g(x) > 0，-0 なら g(x) < 0 で 0 に近づく）。
- 三角関数の極限 (1 - cos x)/x² → 1/2（x → 0）。Mathlib には sin x/x → 1 の
  `Real.tendsto_sin_div_nhdsNE_zero` と (1 - cos x)/x → 0 の
  `Real.tendsto_one_sub_cos_div_nhdsNE_zero` だけがある。x → +0 の形は
  `Filter.Tendsto.mono_left` と `nhdsWithin_mono` で得られる。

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

/-- 三角関数の極限：x → 0 のとき (1 - cos x)/x² → 1/2（半角の公式 1 - cos x = 2 sin²(x/2) と
sin(x/2)/(x/2) → 1 から）。 -/
theorem tendsto_one_sub_cos_div_sq :
    Tendsto (fun x ↦ (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_ne_zero hx two_ne_zero
  have h := (Real.tendsto_sin_div_nhdsNE_zero.comp hhalf).pow 2 |>.const_mul (1 / 2)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : x ≠ 0 := hx
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at h2
    linarith
  simp only [Function.comp_apply]
  rw [hc]
  field_simp
  ring

end NyushiMath
