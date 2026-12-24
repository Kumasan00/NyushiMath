module

public import Mathlib

/-!
# 回数に上限のない独立な試行

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 「2 が出るまで投げ続ける」のような，回数に上限のない独立な試行の確率を，1 回目の結果で場合分けする：
  P(S) = Σ_c P(1 回目が c)・P(1 回目が c のときに，2 回目以降を新たに 1 回目とみなして S が起こる)。
  確率 p について p = 1/6 + p/4 のような方程式を立てるときに使う。

試行の結果は無限列 `ω : ℕ → α`（`ω i` は i + 1 回目の結果），確率は各回の確率 μ の無限個の直積
`Measure.infinitePi fun _ ↦ μ` で表す。1 回目の結果が c で，2 回目以降の結果が ω である列は
`fun i ↦ Nat.casesOn i c ω`。

有限回の試行の形は `NyushiMath/Lib/Combinatorics.lean` の `sum_filter_prod_cons`・`card_filter_cons` に
ある。Mathlib には，有限個の直積から1つの成分を分ける `measurePreserving_piFinSuccAbove` はあるが，
無限個の直積 `Measure.infinitePi` から最初の成分を分ける形はない。
-/

@[expose] public section

namespace NyushiMath

open Finset MeasureTheory ProbabilityTheory

/-- 回数に上限のない独立な試行の確率を 1 回目の結果で場合分けする：各回の結果の確率が μ のとき，
P(S) = Σ_c P(1 回目が c)・P(1 回目が c のときに，2 回目以降を新たに 1 回目とみなして S が起こる)。 -/
theorem infinitePi_first {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (S : Set (ℕ → α)) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) S =
      ∑ c, μ {c} * Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | (fun i ↦ Nat.casesOn i c ω) ∈ S} := by
  classical
  -- 結果の列と，(1 回目の結果, 2 回目以降の結果の列) の対応。
  let e : (α × (ℕ → α)) ≃ᵐ (ℕ → α) :=
    { toFun := fun p i ↦ Nat.casesOn i p.1 p.2
      invFun := fun ω ↦ (ω 0, fun i ↦ ω (i + 1))
      left_inv := fun _ ↦ rfl
      right_inv := fun ω ↦ by ext i; cases i <;> rfl
      measurable_toFun := by
        refine measurable_pi_iff.2 fun i ↦ ?_
        cases i with
        | zero => exact measurable_fst
        | succ i => exact (measurable_pi_apply i).comp measurable_snd
      measurable_invFun := by
        change Measurable fun ω : ℕ → α ↦ (ω 0, fun i ↦ ω (i + 1))
        fun_prop }
  -- 1 回目の結果と 2 回目以降の結果の列は独立で，2 回目以降の結果の列の確率はもとの確率と同じ。
  have he : (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map e =
      Measure.infinitePi fun _ : ℕ ↦ μ := by
    refine Measure.eq_infinitePi _ fun s t _ ↦ ?_
    have hset : e ⁻¹' (Set.pi s t) = (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (s.preimage Nat.succ Nat.succ_injective.injOn : Finset ℕ) (fun i ↦ t (i + 1)) := by
      ext ⟨c, ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, mem_preimage]
      constructor
      · intro h
        refine ⟨?_, fun i hi ↦ h (i + 1) hi⟩
        split_ifs with h0
        · exact h 0 h0
        · trivial
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => rwa [ite_eq_left hi] at h0
        | succ i => exact h i hi
    rw [e.map_apply, hset, Measure.prod_prod,
      Measure.infinitePi_pi _ fun i _ ↦ (Set.toFinite _).measurableSet,
      prod_preimage' Nat.succ s Nat.succ_injective.injOn (fun i ↦ μ (t i))]
    by_cases h0 : 0 ∈ s
    · rw [ite_eq_left h0, ← mul_prod_erase s _ h0]
      congr 2
      ext i
      cases i <;> simp
    · rw [ite_eq_right h0, measure_univ, one_mul]
      congr 1
      ext i
      cases i <;> simp [h0]
  -- 1 回目の結果 c ごとに分けて足す。
  have hD (c : α) : Prod.fst ⁻¹' {c} ∩ e ⁻¹' S =
      {c} ×ˢ {ω | (fun i ↦ Nat.casesOn i c ω) ∈ S} := by
    ext ⟨d, ω⟩
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  have hsum := sum_measure_preimage_singleton
    (μ := (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).restrict (e ⁻¹' S)) (f := Prod.fst) univ
    fun c _ ↦ measurable_fst (measurableSet_singleton c)
  simp only [coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at hsum
  conv_lhs => rw [← he, e.map_apply, ← hsum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Measure.restrict_apply (measurable_fst (measurableSet_singleton c)), hD, Measure.prod_prod]

/-- 回数に上限のない独立な試行の確率を 1 回目の結果で場合分けする（実数の形）：
P(S) = Σ_c P(1 回目が c)・P(1 回目が c のときに，2 回目以降を新たに 1 回目とみなして S が起こる)。
`infinitePi_first` を実数の確率 `Measure.real` で書いたもの。 -/
theorem infinitePi_real_first {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (S : Set (ℕ → α)) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real S =
      ∑ c, μ.real {c} *
        (Measure.infinitePi fun _ : ℕ ↦ μ).real {ω | (fun i ↦ Nat.casesOn i c ω) ∈ S} := by
  rw [measureReal_def, infinitePi_first, ENNReal.toReal_sum fun c _ ↦ by finiteness]
  simp only [ENNReal.toReal_mul, measureReal_def]

/-- 回数に上限のない独立な試行の確率を 1 回目の結果で場合分けする（各回の結果が同様に確からしい場合）：
P(S) = Σ_c (1/|α|)・P(1 回目が c のときに，2 回目以降を新たに 1 回目とみなして S が起こる)。
`infinitePi_first` で μ が一様な確率（さいころなら μ {c} = 1/6）の場合。 -/
theorem infinitePi_uniformOn_first {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Set (ℕ → α)) :
    Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set α)) S =
      ∑ c, 1 / (Fintype.card α : ENNReal) *
        Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set α))
          {ω | (fun i ↦ Nat.casesOn i c ω) ∈ S} := by
  rw [infinitePi_first]
  simp only [uniformOn_univ, Measure.count_singleton]

/-- 回数に上限のない独立な試行の確率を 1 回目の結果で場合分けする（各回の結果が同様に確からしい場合の，
実数の形）：
P(S) = Σ_c (1/|α|)・P(1 回目が c のときに，2 回目以降を新たに 1 回目とみなして S が起こる)。
`infinitePi_real_first` で μ が一様な確率（さいころなら μ {c} = 1/6）の場合。 -/
theorem infinitePi_uniformOn_real_first {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Set (ℕ → α)) :
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α)).real S =
      ∑ c, 1 / (Fintype.card α : ℝ) *
        (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α)).real
          {ω | (fun i ↦ Nat.casesOn i c ω) ∈ S} := by
  rw [infinitePi_real_first]
  simp [measureReal_def, uniformOn_univ]

end NyushiMath
