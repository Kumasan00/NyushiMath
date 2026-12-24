module

public import Mathlib
import NyushiMath.Lib.Cubic

/-!
# 慶應義塾大学 2026年度入試 薬学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Pharmacy/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Pharmacy.Problem02

open Polynomial

/-- 方程式 (*) の左辺 x³ + (p² - 4)x² - (8p + 1)x + 16（x の実数係数の多項式）。 -/
noncomputable def f (p : ℝ) : ℝ[X] := X ^ 3 + C (p ^ 2 - 4) * X ^ 2 - C (8 * p + 1) * X + 16

/-- (2) の条件：(*) の3つの解が α，β，γ である（複素数の範囲で，重解は重複度の数だけ並べた解の全体が
α，β，γ）。 -/
def IsRoots (p : ℝ) (α β γ : ℂ) : Prop := (f p).aroots ℂ = {α, β, γ}

/-- 複素数平面上の3点 A(α)，B(β)，C(γ) を頂点とする三角形 ABC の重心を表す複素数。 -/
noncomputable def centroid (α β γ : ℂ) : ℂ := (α + β + γ) / 3

/-- (2) の対象：(*) の3つの解 α，β，γ の表す3点 A，B，C を頂点とする三角形 ABC が存在し（3点が
異なり，同一直線上にない），その重心が原点と一致するような実数 p の全体。 -/
def values : Set ℝ :=
  {p | ∃ α β γ, IsRoots p α β γ ∧ AffineIndependent ℝ ![α, β, γ] ∧ centroid α β γ = 0}

/-- どの実数 p についても，(*) の3つの解 α，β，γ がとれる。 -/
theorem exists_isRoots (p : ℝ) : ∃ α β γ, IsRoots p α β γ := by
  have hd : (f p).natDegree = 3 := by unfold f; compute_degree!
  refine Multiset.card_eq_three.1 ?_
  rw [IsAlgClosed.card_aroots_eq_natDegree, hd]

/-- 実数 x での (*) の左辺の値。 -/
theorem eval_f (p x : ℝ) :
    (f p).eval x = x ^ 3 + (p ^ 2 - 4) * x ^ 2 - (8 * p + 1) * x + 16 := by
  simp [f]

/-- 複素数 z での (*) の左辺の値。 -/
theorem aeval_f (p : ℝ) (z : ℂ) :
    aeval z (f p) = z ^ 3 + (p ^ 2 - 4) * z ^ 2 - (8 * p + 1) * z + 16 := by
  simp [f, map_ofNat (aeval z)]

/-- (1) p = 1 のとき，(*) は相異なる3つの実数解を持つ。 -/
theorem part1 : {x : ℝ | (f 1).eval x = 0}.encard = 3 := by
  -- f(x) = x³ - 3x² - 9x + 16，f'(x) = 3(x + 1)(x - 3) で，極大値 f(-1) = 21 > 0，極小値 f(3) = -11 < 0。
  have h := (NyushiMath.encard_cubic_eq_zero_eq_three_iff (a := 1) (b := -3) (c := -9) (d := 16)
    (α := -1) (β := 3) one_ne_zero (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  rw [← h]
  congr 1
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, eval_f]
  ring_nf

/-- 解と係数の関係：(*) の3つの解が α，β，γ ならば α + β + γ = 4 - p²。 -/
theorem sum_of_isRoots {p : ℝ} {α β γ : ℂ} (h : IsRoots p α β γ) : α + β + γ = 4 - p ^ 2 := by
  let P : Cubic ℝ := ⟨1, p ^ 2 - 4, -(8 * p + 1), 16⟩
  have hP : P.toPoly = f p := by
    simp only [P, Cubic.toPoly, f, C_neg, map_one, one_mul, neg_mul, ← sub_eq_add_neg]
    rfl
  have h3 : (Cubic.map (algebraMap ℝ ℂ) P).roots = {α, β, γ} := by
    rw [Cubic.map_roots, hP]
    exact h
  have hb := Cubic.b_eq_three_roots (φ := algebraMap ℝ ℂ) (P := P) one_ne_zero h3
  simp only [P, Complex.coe_algebraMap] at hb
  push_cast at hb
  linear_combination hb

/-- (*) の3つの解が α，β，γ ならば，(*) の複素数の範囲での解は α，β，γ のいずれか。 -/
theorem mem_iff_of_isRoots {p : ℝ} {α β γ : ℂ} (h : IsRoots p α β γ) (z : ℂ) :
    aeval z (f p) = 0 ↔ z = α ∨ z = β ∨ z = γ := by
  have h0 : f p ≠ 0 := fun h0 ↦ by simpa [h0] using eval_f p 0
  rw [← and_iff_right (a := f p ≠ 0) (b := aeval z (f p) = 0) h0, ← mem_aroots,
    show (f p).aroots ℂ = _ from h]
  simp

/-- (*) が相異なる3つの解 α，β，γ をもてば，(*) の3つの解は α，β，γ（3次方程式の解は3個以下）。 -/
theorem isRoots_of_ne {p : ℝ} {α β γ : ℂ} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα : aeval α (f p) = 0) (hβ : aeval β (f p) = 0) (hγ : aeval γ (f p) = 0) :
    IsRoots p α β γ := by
  obtain ⟨a, b, c, h⟩ := exists_isRoots p
  have hn : ({α, β, γ} : Multiset ℂ).Nodup := by simp [hαβ, hαγ, hβγ]
  have hle : ({α, β, γ} : Multiset ℂ) ≤ {a, b, c} := by
    rw [Multiset.le_iff_subset hn]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz ⊢
    rw [← mem_iff_of_isRoots h]
    rcases hz with rfl | rfl | rfl <;> assumption
  exact Eq.trans h (Multiset.eq_of_le_of_card_le hle (by simp)).symm

/-- 重心の条件：(*) の3つの解の表す3点の重心が原点と一致すれば p = 2 または p = -2。 -/
theorem eq_two_or_eq_neg_two {p : ℝ} {α β γ : ℂ} (h : IsRoots p α β γ)
    (hG : centroid α β γ = 0) : p = 2 ∨ p = -2 := by
  rw [centroid, sum_of_isRoots h, div_eq_zero_iff, or_iff_left three_ne_zero] at hG
  have hG' : (4 : ℝ) - p ^ 2 = 0 := by exact_mod_cast hG
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)

/-- α，β，γ がすべて実数ならば，3点 A，B，C は実軸上に並び，三角形 ABC は存在しない。 -/
theorem not_affineIndependent_of_im_eq_zero {α β γ : ℂ} (hα : α.im = 0) (hβ : β.im = 0)
    (hγ : γ.im = 0) : ¬AffineIndependent ℝ ![α, β, γ] := by
  rw [affineIndependent_iff_not_collinear_set, not_not, collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, 1, fun z hz ↦ ⟨z.re, ?_⟩⟩
  have hz' : z.im = 0 := by
    rcases hz with rfl | rfl | rfl <;> assumption
  apply Complex.ext <;> simp [hz']

/-- 実数 r と虚数 z で r ≠ Re z ならば，3点 r，z，z̄ は同一直線上になく，三角形をなす
（z と z̄ を結ぶ直線は，実部が Re z の点全体）。 -/
theorem affineIndependent_conj {r : ℝ} {z : ℂ} (hz : z.im ≠ 0) (hr : r ≠ z.re) :
    AffineIndependent ℝ ![(r : ℂ), z, starRingEnd ℂ z] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := (r : ℂ)) (by simp)]
  rintro ⟨v, hv⟩
  -- z - r = sv，z̄ - r = tv とすると，実部から s = t，虚部から Im z = 0 となって矛盾する。
  obtain ⟨s, hs⟩ := hv z (by simp)
  obtain ⟨t, ht⟩ := hv (starRingEnd ℂ z) (by simp)
  have hs₁ := congrArg Complex.re hs
  have hs₂ := congrArg Complex.im hs
  have ht₁ := congrArg Complex.re ht
  have ht₂ := congrArg Complex.im ht
  simp only [vadd_eq_add, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    zero_mul, sub_zero, add_zero] at hs₁ hs₂ ht₁ ht₂
  have hst : (s - t) * v.re = 0 := by linarith
  rcases mul_eq_zero.1 hst with h | h
  · rw [sub_eq_zero.1 h] at hs₂
    exact hz (by linarith)
  · rw [h, mul_zero, zero_add] at hs₁
    exact hr hs₁.symm

/-- p = 2 のとき，(*) は (x - 1)(x² + x - 16) = 0 となり，解 1，(-1 ± √65)/2 はすべて実数。 -/
theorem im_eq_zero_of_root_two {z : ℂ} (hz : aeval z (f 2) = 0) : z.im = 0 := by
  have h65 : ((√65 : ℝ) : ℂ) ^ 2 = 65 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [aeval_f] at hz
  push_cast at hz
  have h : (z - (1 : ℝ)) * ((z - ((-1 + √65) / 2 : ℝ)) * (z - ((-1 - √65) / 2 : ℝ))) = 0 := by
    push_cast
    linear_combination hz - (z - 1) / 4 * h65
  rcases mul_eq_zero.1 h with h | h
  · rw [sub_eq_zero.1 h, Complex.ofReal_im]
  · rcases mul_eq_zero.1 h with h | h <;> rw [sub_eq_zero.1 h, Complex.ofReal_im]

/-- p = -2 のときの虚数解 (1 + 3√7 i)/2。 -/
noncomputable def ω : ℂ := ⟨1 / 2, 3 * √7 / 2⟩

/-- p = -2 のとき，(*) は (x + 1)(x² - x + 16) = 0 となり，3つの解は -1，(1 ± 3√7 i)/2。 -/
theorem isRoots_neg_two : IsRoots (-2) (-1 : ℝ) ω (starRingEnd ℂ ω) := by
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √7 := by positivity
  have hq : ω ^ 2 - ω + 16 = 0 := by
    apply Complex.ext
    · simp [ω, sq]
      linear_combination -9 / 4 * h7
    · simp [ω, sq]
      ring
  have hω : aeval ω (f (-2)) = 0 := by
    rw [aeval_f]
    push_cast
    linear_combination (ω + 1) * hq
  refine isRoots_of_ne ?_ ?_ ?_ ?_ hω ?_
  · intro h
    have := congrArg Complex.re h
    norm_num [ω] at this
  · intro h
    have := congrArg Complex.re h
    norm_num [ω] at this
  · intro h
    have := congrArg Complex.im h
    simp only [ω, Complex.conj_im] at this
    linarith
  · rw [aeval_f]
    norm_num
  · rw [aeval_conj, hω, map_zero]

/-- (2) 三角形 ABC が存在し，その重心が原点と一致するような p の値は p = -2。 -/
theorem part2 : values = {-2} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, β, γ, h, hT, hG⟩
    rcases eq_two_or_eq_neg_two h hG with rfl | hp
    -- p = 2 のとき，3点は実軸上に並ぶ。
    · have him (z : ℂ) (hz : z = α ∨ z = β ∨ z = γ) : z.im = 0 :=
        im_eq_zero_of_root_two ((mem_iff_of_isRoots h z).2 hz)
      exact absurd hT (not_affineIndependent_of_im_eq_zero (him α (by simp)) (him β (by simp))
        (him γ (by simp)))
    · exact hp
  -- p = -2 のとき，3点は -1，(1 ± 3√7 i)/2 で三角形をなし，和は 0。
  · rintro rfl
    refine ⟨_, _, _, isRoots_neg_two, affineIndependent_conj ?_ ?_, ?_⟩
    · have : 0 < √7 := by positivity
      simp only [ω]
      positivity
    · norm_num [ω]
    · rw [centroid, sum_of_isRoots isRoots_neg_two]
      norm_num

namespace Alt.IntermediateValue

/-- 中間値の定理：a < b < c < d で f(a) < 0 < f(b)，f(c) < 0 < f(d) ならば，(*) は区間 (a, b)，
(b, c)，(c, d) に1つずつ実数解 x₁，x₂，x₃ を持つ。 -/
theorem exists_three_roots {p a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : (f p).eval a < 0) (hb : 0 < (f p).eval b) (hc : (f p).eval c < 0)
    (hd : 0 < (f p).eval d) :
    ∃ x₁ x₂ x₃, x₁ < x₂ ∧ x₂ < x₃ ∧
      (f p).eval x₁ = 0 ∧ (f p).eval x₂ = 0 ∧ (f p).eval x₃ = 0 := by
  have hf (s : Set ℝ) : ContinuousOn (fun x ↦ (f p).eval x) s := (f p).continuous.continuousOn
  obtain ⟨x₁, hx₁, h₁⟩ := intermediate_value_Ioo hab.le (hf _) ⟨ha, hb⟩
  obtain ⟨x₂, hx₂, h₂⟩ := intermediate_value_Ioo' hbc.le (hf _) ⟨hc, hb⟩
  obtain ⟨x₃, hx₃, h₃⟩ := intermediate_value_Ioo hcd.le (hf _) ⟨hc, hd⟩
  exact ⟨x₁, x₂, x₃, hx₁.2.trans hx₂.1, hx₂.2.trans hx₃.1, h₁, h₂, h₃⟩

/-- 3次方程式 (*) の相異なる実数解は3個以下。 -/
theorem encard_le_three (p : ℝ) : {x : ℝ | (f p).eval x = 0}.encard ≤ 3 := by
  have hd : (f p).natDegree = 3 := by unfold f; compute_degree!
  have h0 : f p ≠ 0 := fun h0 ↦ by simp [h0] at hd
  have hS : {x : ℝ | (f p).eval x = 0} = ((f p).roots.toFinset : Set ℝ) := by
    ext x
    simp [h0]
  rw [hS, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd.le)

/-- (1) 別解（中間値の定理）：p = 1 のとき，(*) は相異なる3つの実数解を持つ。 -/
theorem part1 : {x : ℝ | (f 1).eval x = 0}.encard = 3 := by
  -- f(-3) = -11，f(0) = 16，f(2) = -6，f(5) = 21 と符号が変わる。
  obtain ⟨x₁, x₂, x₃, h₁₂, h₂₃, h₁, h₂, h₃⟩ := exists_three_roots (p := 1) (a := -3) (b := 0)
    (c := 2) (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eval_f])
    (by norm_num [eval_f]) (by norm_num [eval_f]) (by norm_num [eval_f])
  refine le_antisymm (encard_le_three 1) ?_
  rw [← Set.encard_eq_three.2 ⟨x₁, x₂, x₃, h₁₂.ne, (h₁₂.trans h₂₃).ne, h₂₃.ne, rfl⟩]
  apply Set.encard_le_encard
  rintro x (rfl | rfl | rfl) <;> assumption

end Alt.IntermediateValue

namespace Alt.RealRootCount

/-- 実数 x が (*) の実数解ならば，複素数の範囲でも (*) の解。 -/
theorem aeval_ofReal {p x : ℝ} (h : (f p).eval x = 0) : aeval (x : ℂ) (f p) = 0 := by
  rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, h, map_zero]

/-- p = 2 のとき，f(-5) < 0，f(0) > 0，f(2) < 0，f(5) > 0 から (*) は相異なる3つの実数解をもつので，
(*) の3つの解はすべて実数。 -/
theorem isRoots_two : ∃ x₁ x₂ x₃ : ℝ, IsRoots 2 x₁ x₂ x₃ := by
  obtain ⟨x₁, x₂, x₃, h₁₂, h₂₃, h₁, h₂, h₃⟩ := Alt.IntermediateValue.exists_three_roots (p := 2)
    (a := -5) (b := 0) (c := 2) (d := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [eval_f]) (by norm_num [eval_f]) (by norm_num [eval_f]) (by norm_num [eval_f])
  exact ⟨x₁, x₂, x₃, isRoots_of_ne (Complex.ofReal_injective.ne h₁₂.ne)
    (Complex.ofReal_injective.ne (h₁₂.trans h₂₃).ne) (Complex.ofReal_injective.ne h₂₃.ne)
    (aeval_ofReal h₁) (aeval_ofReal h₂) (aeval_ofReal h₃)⟩

/-- p = -2 のとき，(*) の左辺 x³ + 15x + 16 は実数の範囲で狭義単調増加。 -/
theorem strictMono_eval : StrictMono fun x : ℝ ↦ (f (-2)).eval x := by
  intro x y hxy
  have h : x ^ 3 < y ^ 3 := (Odd.strictMono_pow (by decide)) hxy
  simp only [eval_f]
  linarith

/-- p = -2 のとき，(*) の3つの解は，1つの実数 r と共役な虚数 z，z̄。 -/
theorem exists_isRoots_neg_two :
    ∃ (r : ℝ) (z : ℂ), z.im ≠ 0 ∧ IsRoots (-2) r z (starRingEnd ℂ z) := by
  obtain ⟨r, hr⟩ := NyushiMath.exists_cubic_eq_zero (a := 1) (b := 0) (c := 15) (d := 16)
    one_ne_zero
  have hr' : (f (-2)).eval r = 0 := by
    rw [eval_f]
    linear_combination hr
  obtain ⟨α, β, γ, h⟩ := exists_isRoots (-2)
  -- 虚数解がある：すべて実数なら，単調性から α = β = γ = r，和が 0 なので r = 0 となり f(0) = 16 に反する。
  have hz : ∃ z : ℂ, z.im ≠ 0 ∧ aeval z (f (-2)) = 0 := by
    by_contra! hne
    have heq (z : ℂ) (hz : z = α ∨ z = β ∨ z = γ) : z = r := by
      have hz₀ := (mem_iff_of_isRoots h z).2 hz
      have him : z.im = 0 := by
        by_contra him
        exact hne z him hz₀
      have hzr : z = (z.re : ℂ) := Complex.ext rfl him
      rw [hzr, ← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
        Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz₀
      rw [hzr, strictMono_eval.injective (hz₀.trans hr'.symm)]
    have hsum := sum_of_isRoots h
    rw [heq α (by simp), heq β (by simp), heq γ (by simp)] at hsum
    have hsum' : r + r + r = 4 - (-2) ^ 2 := by exact_mod_cast hsum
    have hr₀ : r = 0 := by linarith
    norm_num [hr₀] at hr
  obtain ⟨z, him, hz⟩ := hz
  refine ⟨r, z, him, isRoots_of_ne ?_ ?_ ?_ (aeval_ofReal hr') hz ?_⟩
  · rintro rfl
    exact him (Complex.ofReal_im r)
  · intro h
    have := congrArg Complex.im h
    rw [Complex.ofReal_im, Complex.conj_im] at this
    exact him (by linarith)
  · intro h
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    exact him (by linarith)
  · rw [aeval_conj, hz, map_zero]

/-- (2) 別解（実数解の個数）：三角形 ABC が存在し，その重心が原点と一致するような p の値は p = -2。 -/
theorem part2 : values = {-2} := by
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, β, γ, h, hT, hG⟩
    rcases eq_two_or_eq_neg_two h hG with rfl | hp
    -- p = 2 のとき，3つの解はすべて実数で，3点は実軸上に並ぶ。
    · obtain ⟨x₁, x₂, x₃, hx⟩ := isRoots_two
      have him (z : ℂ) (hz : z = α ∨ z = β ∨ z = γ) : z.im = 0 := by
        rw [← mem_iff_of_isRoots h, mem_iff_of_isRoots hx] at hz
        rcases hz with rfl | rfl | rfl <;> exact Complex.ofReal_im _
      exact absurd hT (not_affineIndependent_of_im_eq_zero (him α (by simp)) (him β (by simp))
        (him γ (by simp)))
    · exact hp
  -- p = -2 のとき，3つの解は r，z，z̄ で和は 0。r = Re z なら r = 0 となり，f(0) = 16 に反する。
  · rintro rfl
    obtain ⟨r, z, him, h⟩ := exists_isRoots_neg_two
    have hsum := sum_of_isRoots h
    refine ⟨_, _, _, h, affineIndependent_conj him fun hr ↦ ?_, ?_⟩
    · have hre := congrArg Complex.re hsum
      norm_num at hre
      have hr₀ : r = 0 := by linarith
      have h₀ := (mem_iff_of_isRoots h r).2 (Or.inl rfl)
      norm_num [aeval_f, hr₀] at h₀
    · rw [centroid, hsum]
      norm_num

end Alt.RealRootCount

end NyushiMath.Keio.Y2026.Pharmacy.Problem02
