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

/-- 0 でない多項式 g(x) について g(x₀) = 0 ならば，x₀ は方程式 g(x) = 0 の重複度
`g.rootMultiplicity x₀`（(x - x₀)ᵏ が g(x) を割り切る最大の k）の解である。 -/
theorem isSolutionOfMultiplicity_rootMultiplicity {g : ℂ[X]} (hg : g ≠ 0) {x₀ : ℂ}
    (hx₀ : g.eval x₀ = 0) : IsSolutionOfMultiplicity g x₀ (g.rootMultiplicity x₀) := by
  obtain ⟨h, hgh, hdvd⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg x₀
  exact ⟨(rootMultiplicity_pos hg).2 hx₀, h, hgh, fun h0 ↦ hdvd (dvd_iff_isRoot.2 h0)⟩

/-- 0 でない多項式 f(x) に対して，f(x) = 0 の異なる実数解の全体 α₁，…，αₘ とそれぞれの重複度
d₁，…，dₘ が存在し，重複度の和は，重複度を込めて数えた実数解の個数（`f.roots` の要素の個数）に
等しい。 -/
theorem exists_isRealSolutions {f : ℝ[X]} (hf : f ≠ 0) :
    ∃ (m : ℕ) (α : Fin m → ℝ) (d : Fin m → ℕ),
      IsRealSolutions f α d ∧ ∑ i, d i = f.roots.card := by
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  -- 異なる実数解の全体 `f.roots.toFinset` に番号を付ける。
  let e := f.roots.toFinset.equivFin.symm
  refine ⟨_, fun i ↦ e i, fun i ↦ f.rootMultiplicity (e i : ℝ),
    ⟨Subtype.val_injective.comp e.injective, ?_, fun i ↦ ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact isRoot_of_mem_roots (Multiset.mem_toFinset.1 (e i).property)
    · intro hx
      exact ⟨e.symm ⟨x, Multiset.mem_toFinset.2 ((mem_roots hf).2 hx)⟩, by simp⟩
  · have hroot : f.eval (e i : ℝ) = 0 :=
      isRoot_of_mem_roots (Multiset.mem_toFinset.1 (e i).property)
    dsimp only
    rw [eq_rootMultiplicity_map hinj]
    refine isSolutionOfMultiplicity_rootMultiplicity ((Polynomial.map_ne_zero_iff hinj).2 hf) ?_
    exact (eval_map_apply (algebraMap ℝ ℂ) _).trans (by rw [hroot, map_zero])
  · -- 重複度の和は，解ごとに `f.roots` に現れる回数を足したもの。
    rw [e.sum_comp fun x ↦ f.rootMultiplicity (x : ℝ),
      Finset.sum_coe_sort f.roots.toFinset fun x ↦ f.rootMultiplicity x,
      ← Multiset.toFinset_sum_count_eq f.roots]
    simp only [count_roots]

/-- (a) 係数がすべて実数の n 次多項式 f(x) に対して，異なる実数 α，β（α < β）が方程式 f(x) = 0 の
解ならば，f'(x) = 0 の実数解 γ（α < γ < β）が存在する。 -/
theorem part1 {n : ℕ} (_hn : 1 ≤ n) {f : ℝ[X]} (_hf : f.natDegree = n) {α β : ℝ} (hαβ : α < β)
    (hα : f.eval α = 0) (hβ : f.eval β = 0) :
    ∃ γ, α < γ ∧ γ < β ∧ (derivative f).eval γ = 0 := by
  -- f(x) は連続かつ微分可能で f(α) = f(β) だから，ロルの定理が使える。
  obtain ⟨γ, hγ, h⟩ := exists_hasDerivAt_eq_zero hαβ f.continuousOn (hα.trans hβ.symm)
    fun x _ ↦ f.hasDerivAt x
  exact ⟨γ, hγ.1, hγ.2, h⟩

/-- g(x) = (x - x₀)ᵈ h(x)（d ≧ 1）ならば g'(x) = (x - x₀)ᵈ⁻¹ {d h(x) + (x - x₀) h'(x)}。 -/
theorem derivative_pow_mul {d : ℕ} (hd : 1 ≤ d) (x₀ : ℂ) (h : ℂ[X]) :
    derivative ((X - C x₀) ^ d * h) =
      (X - C x₀) ^ (d - 1) * (C (d : ℂ) * h + (X - C x₀) * derivative h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel]
  ring

/-- (b) 実数 α が f(x) = 0 の重複度 d の解で，d ≧ 2 ならば，α は f'(x) = 0 の重複度 d - 1 の解で
ある。 -/
theorem part2 {n : ℕ} (_hn : 1 ≤ n) {f : ℝ[X]} (_hf : f.natDegree = n) {α : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hα : IsSolutionOfMultiplicity (f.map (algebraMap ℝ ℂ)) α d) :
    IsSolutionOfMultiplicity ((derivative f).map (algebraMap ℝ ℂ)) α (d - 1) := by
  obtain ⟨_, h, hfh, hne⟩ := hα
  refine ⟨by lia, _, by rw [← derivative_map, hfh, derivative_pow_mul (by lia)], ?_⟩
  -- d h(x) + (x - α) h'(x) の x = α での値は d h(α) ≠ 0。
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by lia : d ≠ 0)
  simpa using ⟨by lia, hne⟩

/-- (C) n 次多項式 f(x) に対する方程式 f(x) = 0 の実数解の個数が（重複度を込めて）n 個のとき，
異なる m 個の実数解の重複度を dᵢ とすれば，(m - 1) + ∑ (dᵢ - 1) = n - 1 である。 -/
theorem part3 {n : ℕ} (_hn : 1 ≤ n) {f : ℝ[X]} (_hf : f.natDegree = n) {m : ℕ} {α : Fin m → ℝ}
    {d : Fin m → ℕ} (_hα : IsRealSolutions f α d) (hcount : ∑ i, d i = n) :
    ((m : ℤ) - 1) + ∑ i, ((d i : ℤ) - 1) = n - 1 := by
  have hsum : ∑ i, (d i : ℤ) = n := by exact_mod_cast hcount
  -- ∑ (dᵢ - 1) = n - m。
  rw [Finset.sum_sub_distrib, hsum]
  simp

namespace Alt.Monotone

/-- (a) 別解（単調性）：係数がすべて実数の n 次多項式 f(x) に対して，異なる実数 α，β（α < β）が
方程式 f(x) = 0 の解ならば，f'(x) = 0 の実数解 γ（α < γ < β）が存在する。 -/
theorem part1 {n : ℕ} (_hn : 1 ≤ n) {f : ℝ[X]} (_hf : f.natDegree = n) {α β : ℝ} (hαβ : α < β)
    (hα : f.eval α = 0) (hβ : f.eval β = 0) :
    ∃ γ, α < γ ∧ γ < β ∧ (derivative f).eval γ = 0 := by
  by_contra! hne
  have hαmem : α ∈ Set.Icc α β := Set.left_mem_Icc.2 hαβ.le
  have hβmem : β ∈ Set.Icc α β := Set.right_mem_Icc.2 hαβ.le
  -- 解がなければ，中間値の定理より α < x < β で f'(x) の符号は一定。
  have hsign : (∀ x ∈ Set.Ioo α β, 0 < (derivative f).eval x) ∨
      ∀ x ∈ Set.Ioo α β, (derivative f).eval x < 0 := by
    by_contra! h
    obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := h
    obtain ⟨γ, hγ, h0⟩ := isPreconnected_Ioo.intermediate_value hx hy
      (derivative f).continuousOn ⟨hx0, hy0⟩
    exact hne γ hγ.1 hγ.2 h0
  -- よって f(x) は α ≦ x ≦ β で単調に増加または減少し，f(α) = f(β) = 0 に反する。
  rcases hsign with h | h
  · have hmono : StrictMonoOn (fun x ↦ f.eval x) (Set.Icc α β) :=
      strictMonoOn_of_deriv_pos (convex_Icc α β) f.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        simpa using h x hx
    exact (hmono hαmem hβmem hαβ).ne (hα.trans hβ.symm)
  · have hanti : StrictAntiOn (fun x ↦ f.eval x) (Set.Icc α β) :=
      strictAntiOn_of_deriv_neg (convex_Icc α β) f.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        simpa using h x hx
    exact (hanti hαmem hβmem hαβ).ne (hβ.trans hα.symm)

end Alt.Monotone

namespace Alt.RootMultiplicity

/-- x₀ が方程式 g(x) = 0 の重複度 k の解ならば，`g.rootMultiplicity x₀`（(x - x₀)ᵏ が g(x) を
割り切る最大の k）は k に等しい。 -/
theorem rootMultiplicity_eq {g : ℂ[X]} {x₀ : ℂ} {k : ℕ}
    (hg : IsSolutionOfMultiplicity g x₀ k) : g.rootMultiplicity x₀ = k := by
  obtain ⟨_, h, rfl, hne⟩ := hg
  have h0 : h ≠ 0 := by
    rintro rfl
    exact hne eval_zero
  rw [mul_comm, rootMultiplicity_mul_X_sub_C_pow h0, rootMultiplicity_eq_zero hne, zero_add]

/-- (b) 別解（`rootMultiplicity` の微分公式）：実数 α が f(x) = 0 の重複度 d の解で，d ≧ 2 ならば，
α は f'(x) = 0 の重複度 d - 1 の解である。 -/
theorem part2 {n : ℕ} (_hn : 1 ≤ n) {f : ℝ[X]} (_hf : f.natDegree = n) {α : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hα : IsSolutionOfMultiplicity (f.map (algebraMap ℝ ℂ)) α d) :
    IsSolutionOfMultiplicity ((derivative f).map (algebraMap ℝ ℂ)) α (d - 1) := by
  have hmul := rootMultiplicity_eq hα
  -- 重複度が正だから，α は f(x) = 0 の解。
  have hroot : (f.map (algebraMap ℝ ℂ)).IsRoot α :=
    (rootMultiplicity_pos'.1 (by lia :
      0 < (f.map (algebraMap ℝ ℂ)).rootMultiplicity (α : ℂ))).2
  have hmul' := derivative_rootMultiplicity_of_root hroot
  rw [hmul, derivative_map] at hmul'
  -- f'(x) の α での重複度は d - 1 ≧ 1 だから，f'(x) は 0 でなく，α を解にもつ。
  obtain ⟨hne, hroot'⟩ := rootMultiplicity_pos'.1 (by lia :
    0 < ((derivative f).map (algebraMap ℝ ℂ)).rootMultiplicity (α : ℂ))
  rw [← hmul']
  exact isSolutionOfMultiplicity_rootMultiplicity hne hroot'

end Alt.RootMultiplicity

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem01
