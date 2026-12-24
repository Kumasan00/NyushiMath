module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 薬学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Pharmacy/Problem04/README.md)

当たりくじが出るまでの回数に上限がないので，くじを引き続けた結果を無限列 `ω : ℕ → Fin 9` で表す。
`ω i` は i + 1 回目に引いたくじ。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Pharmacy.Problem04

open MeasureTheory Filter
open scoped Topology

/-- くじを引き続けた結果 ω の確率：各回は独立で，9 本のくじがすべて同じ確率で引かれる。 -/
noncomputable def P : Measure (ℕ → Fin 9) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- くじ c は当たりくじ（9 本のうち 0，1，2 の 3 本）。 -/
def IsWin (c : Fin 9) : Prop := c < 3

/-- n 回目の試行で当たりくじが出る：n 回目が当たりくじで，それより前の回はどれも当たりくじでない
（当たりくじが出たら試行を終えるので，初めて当たりくじが出る回）。 -/
def WinsAt (ω : ℕ → Fin 9) (n : ℕ) : Prop :=
  ∃ i, n = i + 1 ∧ IsWin (ω i) ∧ ∀ j < i, ¬IsWin (ω j)

/-- n 回目に得られる得点の期待値 E_n：n 回目の試行で当たりくじが出た場合の得点 50n と，その確率の積
（それ以外の場合，n 回目に得られる得点は 0）。 -/
noncomputable def E (n : ℕ) : ℝ := 50 * n * P.real {ω | WinsAt ω n}

/-- 1 本引いたくじが当たりくじである確率は 3/9 = 1/3。 -/
theorem prob_isWin :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 9))).real {c | IsWin c} = 1 / 3 := by
  rw [measureReal_def, ProbabilityTheory.uniformOn_univ,
    show {c | IsWin c} = (({0, 1, 2} : Finset (Fin 9)) : Set (Fin 9)) by
      ext c; revert c; simp [Fin.forall_fin_succ, IsWin],
    Measure.count_apply_finset]
  norm_num

/-- 1 本引いたくじが当たりくじでない確率は 1 - 1/3 = 2/3。 -/
theorem prob_not_isWin :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 9))).real {c | ¬IsWin c} = 2 / 3 := by
  have h := probReal_compl_eq_one_sub (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 9)))
    (Set.toFinite {c | IsWin c}).measurableSet
  rw [prob_isWin] at h
  exact h.trans (by norm_num)

/-- 各回は独立なので，1 回目から n 回目までの結果がそれぞれ t i に入る確率は，各回の確率の積。 -/
theorem prob_forall_lt (n : ℕ) (t : ℕ → Set (Fin 9)) :
    P.real {ω | ∀ i < n, ω i ∈ t i} =
      ∏ i ∈ Finset.range n, (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 9))).real (t i) := by
  have hset : {ω : ℕ → Fin 9 | ∀ i < n, ω i ∈ t i} = Set.pi (Finset.range n) t := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, measureReal_def, P,
    Measure.infinitePi_pi _ fun i _ ↦ (Set.toFinite _).measurableSet, ENNReal.toReal_prod]
  rfl

/-- n 回目まで当たりくじが出ない確率は (2/3)ⁿ。 -/
theorem prob_no_win (n : ℕ) : P.real {ω | ∀ i < n, ¬IsWin (ω i)} = (2 / 3) ^ n := by
  have h := prob_forall_lt n fun _ ↦ {c | ¬IsWin c}
  rwa [Finset.prod_const, Finset.card_range, prob_not_isWin] at h

/-- n 回目までに当たりくじが出ることは，n 回目まで当たりくじが出ないことの余事象。 -/
theorem setOf_exists_winsAt (n : ℕ) :
    {ω | ∃ m ≤ n, WinsAt ω m} = {ω | ∀ i < n, ¬IsWin (ω i)}ᶜ := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_not]
  constructor
  · rintro ⟨_, hm, i, rfl, hi, _⟩
    exact ⟨i, hm, hi⟩
  · rintro ⟨i, hi, hw⟩
    -- 当たりくじが出る回のうち最初のものをとる。
    have h : ∃ i, IsWin (ω i) := ⟨i, hw⟩
    exact ⟨Nat.find h + 1, (Nat.find_min' h hw).trans_lt hi, Nat.find h, rfl, Nat.find_spec h,
      fun j hj ↦ Nat.find_min h hj⟩

/-- n 回目まで当たりくじが出ないという事象は可測。 -/
theorem measurableSet_no_win (n : ℕ) :
    MeasurableSet {ω : ℕ → Fin 9 | ∀ i < n, ¬IsWin (ω i)} := by
  have hset : {ω : ℕ → Fin 9 | ∀ i < n, ¬IsWin (ω i)} =
      ⋂ i, ⋂ _ : i < n, (fun ω ↦ ω i) ⁻¹' {c | ¬IsWin c} := by
    ext ω
    simp
  rw [hset]
  exact .iInter fun i ↦ .iInter fun _ ↦ measurable_pi_apply i (Set.toFinite _).measurableSet

/-- P は確率（全体の確率は 1）。 -/
instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

/-- n 回目までに当たりくじが出る確率は，余事象を考えて 1 - (2/3)ⁿ。 -/
theorem prob_exists_winsAt (n : ℕ) :
    P.real {ω | ∃ m ≤ n, WinsAt ω m} = 1 - (2 / 3) ^ n := by
  rw [setOf_exists_winsAt, probReal_compl_eq_one_sub (measurableSet_no_win n), prob_no_win]

/-- (1) (ノ) 5 回目までに当たりくじが出る確率は 211/243。 -/
theorem part1 : P.real {ω | ∃ n ≤ 5, WinsAt ω n} = 211 / 243 := by
  rw [prob_exists_winsAt]
  norm_num

/-- n + 1 回目に当たりくじが出る確率は，n 回続けて当たりくじが出ず，その次に出る確率 (2/3)ⁿ・1/3。 -/
theorem prob_winsAt_succ (n : ℕ) : P.real {ω | WinsAt ω (n + 1)} = (2 / 3) ^ n * (1 / 3) := by
  have hset : {ω | WinsAt ω (n + 1)} =
      {ω | ∀ i < n + 1, ω i ∈ if i < n then {c | ¬IsWin c} else {c | IsWin c}} := by
    ext ω
    simp only [WinsAt, Set.mem_ofPred_eq, Nat.forall_lt_succ_right, lt_irrefl, ite_false]
    constructor
    · rintro ⟨i, hi, hw, h⟩
      obtain rfl : n = i := by omega
      exact ⟨fun j hj ↦ by rw [ite_eq_left hj]; exact h j hj, hw⟩
    · rintro ⟨h, hw⟩
      exact ⟨n, rfl, hw, fun j hj ↦ by have := h j hj; rwa [ite_eq_left hj] at this⟩
  rw [hset, prob_forall_lt, Finset.prod_range_succ, ite_eq_right (lt_irrefl n), prob_isWin,
    Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_range.1 hi), prob_not_isWin],
    Finset.prod_const, Finset.card_range]

/-- E_{n+1} = (50/3)(n + 1)(2/3)ⁿ。 -/
theorem E_succ (n : ℕ) : E (n + 1) = 50 / 3 * ((n + 1) * (2 / 3) ^ n) := by
  rw [E, prob_winsAt_succ]
  push_cast
  ring

/-- n ≧ 1 のとき E_n / E_{n+1} = 3n / (2(n + 1))。 -/
theorem E_div_E_succ {n : ℕ} (hn : 1 ≤ n) : E n / E (n + 1) = 3 * n / (2 * (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : (0 : ℝ) < (2 / 3) ^ m := by positivity
  have h1 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  rw [E_succ, E_succ, pow_succ]
  push_cast
  field_simp

/-- 3n / (2(n + 1)) = 10/7 となるのは n = 20 のとき（分母を払って 21n = 20(n + 1)）。 -/
theorem ratio_eq_iff (n : ℕ) : 3 * (n : ℝ) / (2 * (n + 1)) = 10 / 7 ↔ n = 20 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  constructor
  · intro h
    have : (n : ℝ) = 20 := by linarith
    exact_mod_cast this
  · rintro rfl
    norm_num

/-- (2) (ハ) E_n / E_{n+1} = 10/7 となるのは n = 20 のとき。 -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) : E n / E (n + 1) = 10 / 7 ↔ n = 20 := by
  rw [E_div_E_succ hn, ratio_eq_iff]

/-- (3) (ヒ) n → ∞ のとき E_n / E_{n+1} → 3/2。 -/
theorem part3 : Tendsto (fun n ↦ E n / E (n + 1)) atTop (𝓝 (3 / 2)) := by
  -- 3n / (2(n + 1)) = (3/2)・n/(n + 1)。
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (3 / 2)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [E_div_E_succ hn, div_mul_div_comm]

/-- S = Σ_{k=0}^{n-1} (k + 1)rᵏ から rS を項をずらして引くと，S - rS = Σ_{k=0}^{n-1} rᵏ - nrⁿ。 -/
theorem sum_sub_mul_sum (r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k - r * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k =
      ∑ k ∈ Finset.range n, r ^ k - n * r ^ n := by
  -- rS の各項の番号を 1 つずらす。
  have h : r * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k =
      ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k + n * r ^ n := by
    rw [← Finset.sum_range_succ (fun k : ℕ ↦ (k : ℝ) * r ^ k), Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h, ← sub_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Σ_{k=0}^{n-1} (k + 1)(2/3)ᵏ = 9 - 3(n + 3)(2/3)ⁿ。 -/
theorem sum_succ_mul_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (2 / 3) ^ k = 9 - 3 * (n + 3) * (2 / 3) ^ n := by
  have h := sum_sub_mul_sum (2 / 3) n
  rw [geom_sum_eq (by norm_num)] at h
  linear_combination 3 * h

/-- E_1 + E_2 + … + E_n = (50/3)Σ_{k=0}^{n-1} (k + 1)(2/3)ᵏ。 -/
theorem sum_E_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, E k = 50 / 3 * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (2 / 3) ^ k := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm, E_succ]

/-- 部分和が 150 - 50(n + 3)(2/3)ⁿ なら，n(2/3)ⁿ → 0，(2/3)ⁿ → 0 より無限級数の和は 150。 -/
theorem hasSum_E_of_sum (h : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n) :
    HasSum (fun k ↦ E (k + 1)) 150 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by rw [E_succ]; positivity]
  have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h3 := ((h1.const_mul 50).add (h2.const_mul 150)).const_sub 150
  rw [mul_zero, mul_zero, add_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h4 := h n hn
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at h4
  simp only [add_comm 1] at h4
  rw [h4]
  ring

/-- (4) (フ) E_1 + E_2 + … + E_n = 150 - 50(n + 3)(2/3)ⁿ，(ヘ) E_1 + E_2 + … = 150。 -/
theorem part4 :
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n) ∧
      HasSum (fun k ↦ E (k + 1)) 150 := by
  have h (n : ℕ) (_hn : 1 ≤ n) :
      ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n := by
    rw [sum_E_eq, sum_succ_mul_pow]
    ring
  exact ⟨h, hasSum_E_of_sum h⟩

/-! ### 別解：確率を足し引きして求める -/

namespace Alt.Disjoint

/-- 当たりくじが出る回はただ 1 つ。 -/
theorem winsAt_unique {ω : ℕ → Fin 9} {m n : ℕ} (hm : WinsAt ω m) (hn : WinsAt ω n) : m = n := by
  obtain ⟨i, rfl, hi, hi'⟩ := hm
  obtain ⟨j, rfl, hj, hj'⟩ := hn
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hi (hj' i h)
  · rw [h]
  · exact absurd hj (hi' j h)

/-- n 回目に当たりくじが出るという事象は可測。 -/
theorem measurableSet_winsAt (n : ℕ) : MeasurableSet {ω | WinsAt ω n} := by
  have hset : {ω | WinsAt ω n} = ⋃ i, ⋃ _ : n = i + 1,
      (fun ω ↦ ω i) ⁻¹' {c | IsWin c} ∩ {ω | ∀ j < i, ¬IsWin (ω j)} := by
    ext ω
    simp [WinsAt, and_left_comm]
  rw [hset]
  exact .iUnion fun i ↦ .iUnion fun _ ↦
    (measurable_pi_apply i (Set.toFinite _).measurableSet).inter (measurableSet_no_win i)

/-- (1) 別解（排反な事象の和）：(ノ) 5 回目までに当たりくじが出る確率は 211/243。 -/
theorem part1 : P.real {ω | ∃ n ≤ 5, WinsAt ω n} = 211 / 243 := by
  -- 1 回目，2 回目，…，5 回目に当たりくじが出る事象は互いに排反。
  have hset : {ω | ∃ n ≤ 5, WinsAt ω n} = ⋃ i ∈ Finset.range 5, {ω | WinsAt ω (i + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨_, hn, i, rfl, h⟩
      exact ⟨i, hn, i, rfl, h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i + 1, hi, h⟩
  rw [hset, measureReal_biUnion_finset
    (fun i _ j _ hij ↦ Set.disjoint_left.2 fun ω hi hj ↦
      hij (Nat.succ_injective (winsAt_unique hi hj)))
    fun i _ ↦ measurableSet_winsAt (i + 1)]
  simp only [prob_winsAt_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end Alt.Disjoint

namespace Alt.Complement

/-- n + 1 回目に当たりくじが出る確率は，n + 1 回目までに出る確率から n 回目までに出る確率を引いて
(1 - (2/3)ⁿ⁺¹) - (1 - (2/3)ⁿ) = (1/2)(2/3)ⁿ⁺¹。 -/
theorem prob_winsAt_succ (n : ℕ) :
    P.real {ω | WinsAt ω (n + 1)} = 1 / 2 * (2 / 3) ^ (n + 1) := by
  have hset : {ω | WinsAt ω (n + 1)} =
      {ω | ∃ m ≤ n + 1, WinsAt ω m} \ {ω | ∃ m ≤ n, WinsAt ω m} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · refine fun h ↦ ⟨⟨n + 1, le_rfl, h⟩, ?_⟩
      rintro ⟨m, hm, h'⟩
      have := Alt.Disjoint.winsAt_unique h h'
      omega
    · rintro ⟨⟨m, hm, h⟩, h'⟩
      obtain hm | rfl := Nat.le_succ_iff.1 hm
      · exact absurd ⟨m, hm, h⟩ h'
      · exact h
  have hsub : {ω | ∃ m ≤ n, WinsAt ω m} ⊆ {ω | ∃ m ≤ n + 1, WinsAt ω m} :=
    fun ω ⟨m, hm, h⟩ ↦ ⟨m, hm.trans n.le_succ, h⟩
  have hmeas : MeasurableSet {ω | ∃ m ≤ n, WinsAt ω m} := by
    rw [setOf_exists_winsAt]
    exact (measurableSet_no_win n).compl
  rw [hset, measureReal_sdiff hsub hmeas, prob_exists_winsAt, prob_exists_winsAt, pow_succ]
  ring

/-- n ≧ 1 のとき E_n = 25n(2/3)ⁿ。 -/
theorem E_eq {n : ℕ} (hn : 1 ≤ n) : E n = 25 * n * (2 / 3) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [E, prob_winsAt_succ]
  ring

/-- (2) 別解（n 回目までに当たる確率の差）：(ハ) E_n / E_{n+1} = 10/7 となるのは n = 20 のとき。 -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) : E n / E (n + 1) = 10 / 7 ↔ n = 20 := by
  have h : (0 : ℝ) < (2 / 3) ^ n := by positivity
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← ratio_eq_iff, E_eq hn, E_eq (by omega), pow_succ]
  have : 25 * (n : ℝ) * (2 / 3) ^ n / (25 * ((n + 1 : ℕ) : ℝ) * ((2 / 3) ^ n * (2 / 3))) =
      3 * n / (2 * (n + 1)) := by
    push_cast
    field_simp
  rw [this]

end Alt.Complement

/-! ### 別解：和の求め方 -/

namespace Alt.Telescoping

/-- a_k = 50(k + 3)(2/3)ᵏ とおくと，E_{k+1} = a_k - a_{k+1}。 -/
theorem E_succ_eq_sub (k : ℕ) :
    E (k + 1) = 50 * ((k : ℝ) + 3) * (2 / 3) ^ k -
      50 * (((k + 1 : ℕ) : ℝ) + 3) * (2 / 3) ^ (k + 1) := by
  rw [E_succ]
  push_cast
  ring

/-- (4) 別解（階差の形に直す）：(フ) E_1 + E_2 + … + E_n = 150 - 50(n + 3)(2/3)ⁿ，
(ヘ) E_1 + E_2 + … = 150。 -/
theorem part4 :
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n) ∧
      HasSum (fun k ↦ E (k + 1)) 150 := by
  have h (n : ℕ) (_hn : 1 ≤ n) :
      ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1, E_succ_eq_sub]
    rw [Finset.sum_range_sub' fun k : ℕ ↦ 50 * ((k : ℝ) + 3) * (2 / 3) ^ k]
    norm_num
  exact ⟨h, hasSum_E_of_sum h⟩

end Alt.Telescoping

namespace Alt.Derivative

/-- 等比数列の和の公式 Σ_{k=0}^{n} xᵏ = (xⁿ⁺¹ - 1)/(x - 1) の両辺を x で微分すると，x ≠ 1 で
Σ_{k=0}^{n-1} (k + 1)xᵏ = ((n + 1)xⁿ(x - 1) - (xⁿ⁺¹ - 1))/(x - 1)²。 -/
theorem sum_succ_mul_pow_eq {x : ℝ} (hx : x ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * x ^ k =
      ((n + 1) * x ^ n * (x - 1) - (x ^ (n + 1) - 1)) / (x - 1) ^ 2 := by
  have hl : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1), y ^ k)
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * x ^ (k - 1)) x :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_pow k x
  have hr : HasDerivAt (fun y : ℝ ↦ (y ^ (n + 1) - 1) / (y - 1))
      (((n + 1) * x ^ n * (x - 1) - (x ^ (n + 1) - 1)) / (x - 1) ^ 2) x := by
    have h := ((hasDerivAt_pow (n + 1) x).sub_const 1).div ((hasDerivAt_id' x).sub_const 1)
      (sub_ne_zero.2 hx)
    exact h.congr_deriv (by simp)
  have he : (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1), y ^ k) =ᶠ[𝓝 x]
      fun y ↦ (y ^ (n + 1) - 1) / (y - 1) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact geom_sum_eq hy (n + 1)
  rw [(hr.congr_of_eventuallyEq he).unique hl, Finset.sum_range_succ']
  simp

/-- (4) 別解（等比数列の和の公式の微分）：(フ) E_1 + E_2 + … + E_n = 150 - 50(n + 3)(2/3)ⁿ，
(ヘ) E_1 + E_2 + … = 150。 -/
theorem part4 :
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n) ∧
      HasSum (fun k ↦ E (k + 1)) 150 := by
  have h (n : ℕ) (_hn : 1 ≤ n) :
      ∑ k ∈ Finset.Icc 1 n, E k = 150 - 50 * (n + 3) * (2 / 3) ^ n := by
    rw [sum_E_eq, sum_succ_mul_pow_eq (by norm_num), pow_succ]
    ring
  exact ⟨h, hasSum_E_of_sum h⟩

end Alt.Derivative

end NyushiMath.Keio.Y2025.Pharmacy.Problem04
