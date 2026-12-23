module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 浜松医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2025/Medicine/Problem02/README.md)

振る回数に上限がないので，さいころを振り続けた結果を無限列 `ω : ℕ → Fin 6` で表す。`ω i` は
i + 1 回目の結果で，出た目は `ω i + 1`。
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2025.Medicine.Problem02

open MeasureTheory
open scoped ENNReal

/-! ### 問題の設定 -/

/-- さいころを振り続けた結果 ω の確率：各回は独立で，1 から 6 までの目がすべて同じ確率で出る。 -/
noncomputable def P : Measure (ℕ → Fin 6) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.uniformOn Set.univ

/-- s 回振ったあとの，続く n 回の目を順に並べた列。 -/
def rolls (ω : ℕ → Fin 6) (s n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n ↦ (ω (s + i) : ℕ) + 1

/-- さいころを使って数を得る方法：これまでに出た目の列を見て，数 k を得て終える（`some k`）か，
もう1回振る（`none`）かを決める規則。振る回数に上限はない。 -/
abbrev Method : Type := List ℕ → Option ℕ

/-- s 回振ったあとから方法 M を始めると，ちょうど n 回振ったところで終わり，数 k が得られる。 -/
def Yields (M : Method) (ω : ℕ → Fin 6) (s n k : ℕ) : Prop :=
  M (rolls ω s n) = some k ∧ ∀ j < n, M (rolls ω s j) = none

/-- (1)(2) の条件：方法 M で，1 から n までの n 通りの数をどれも同じ確率 1/n で得ることができる。 -/
def IsFair (M : Method) (n : ℕ) : Prop :=
  ∀ k ∈ Set.Icc 1 n, P {ω | ∃ j, Yields M ω 0 j k} = 1 / (n : ℝ≥0∞)

/-- 方法 M をくり返して L 個の数を求めると，順に a_1, …, a_L が得られる（i + 1 個目の数は，
s i 回振ったあとから始めて得る）。 -/
def YieldsSeq (M : Method) (ω : ℕ → Fin 6) {L : ℕ} (a : Fin L → ℕ) : Prop :=
  ∃ s : ℕ → ℕ, s 0 = 0 ∧ ∀ i : Fin L, ∃ j, Yields M ω (s i) j (a i) ∧ s (i + 1) = s i + j

/-- x_i² + y_i² ≦ n² を満たす i の個数（n = N = 100 なら (3) の個数）。 -/
def count (n : ℕ) {N : ℕ} (x y : Fin N → ℕ) : ℕ :=
  Finset.card {i | x i ^ 2 + y i ^ 2 ≤ n ^ 2}

/-- 1 から n までの数を得る方法 M で 2N 個の数を求め，順に x_1, …, x_N，y_1, …, y_N とするとき，
f(x, y) の期待値：（値）×（その確率）の和。 -/
noncomputable def expectation (M : Method) (n N : ℕ) (f : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 n,
    ∑ y ∈ Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 1 n,
      f x y * P.real {ω | YieldsSeq M ω (Fin.append x y)}

/-- 個数を N で割って 4 倍した値を π の近似値とみるときの，誤差の 2 乗の期待値（小さいほど精度が
よい）。 -/
noncomputable def meanSqError (M : Method) (n N : ℕ) : ℝ :=
  expectation M n N fun x y ↦ (4 * (count n x y / N) - Real.pi) ^ 2

/-! ### 答えの方法 -/

/-- 目の列の先頭から (1) の方法を行い，得た数と，まだ使っていない目の列を返す：2 回の目を順に
a，b とし，6(a - 1) + b が 10 以下ならその数を採用し，それ以外なら 2 回とも振り直す。目が足りなければ
`none`。 -/
def draw : List ℕ → Option (ℕ × List ℕ)
  | a :: b :: l => if 6 * (a - 1) + b ≤ 10 then some (6 * (a - 1) + b, l) else draw l
  | _ => none

/-- (1) の答えの方法。 -/
def method10 : Method := fun l ↦ do
  let (k, _) ← draw l
  return k

/-- (2) の答えの方法：(1) の方法で続けて得た 2 個の数を順に a，b とし，10(a - 1) + b を採用する。 -/
def method100 : Method := fun l ↦ do
  let (a, l) ← draw l
  let (b, _) ← draw l
  return 10 * (a - 1) + b

/-- (4) の答えで使う方法：(1) の方法で続けて得た 3 個の数を順に a，b，c とし，
100(a - 1) + 10(b - 1) + c を採用する。 -/
def method1000 : Method := fun l ↦ do
  let (a, l) ← draw l
  let (b, l) ← draw l
  let (c, _) ← draw l
  return 100 * (a - 1) + 10 * (b - 1) + c

/-! ### 1 回目の目による場合分け -/

/-- 1 回目の結果が c で，2 回目以降の結果が ω である目の列。 -/
def cons (c : Fin 6) (ω : ℕ → Fin 6) : ℕ → Fin 6
  | 0 => c
  | i + 1 => ω i

/-- P は確率（全体の確率が 1）である。 -/
instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- さいころを 1 回振って，決まった目が出る確率は 1/6。 -/
theorem uniformOn_singleton_die (c : Fin 6) :
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6)) {c} = 1 / 6 := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  simp

/-- 1 回目の目と 2 回目以降の目の列を並べる対応は可測。 -/
theorem measurable_cons : Measurable fun p : Fin 6 × (ℕ → Fin 6) ↦ cons p.1 p.2 := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

/-- 1 回目の目と 2 回目以降の目の列は独立で，2 回目以降の目の列の確率は P と同じ。 -/
theorem map_cons :
    ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6))).prod P).map
      (fun p : Fin 6 × (ℕ → Fin 6) ↦ cons p.1 p.2) = P := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_cons (.pi s.countable_toSet ht)]
  -- 1 回目の条件と 2 回目以降の条件に分ける。
  have hset : (fun p : Fin 6 × (ℕ → Fin 6) ↦ cons p.1 p.2) ⁻¹' (Set.pi s t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (s.preimage Nat.succ Nat.succ_injective.injOn : Finset ℕ) (fun i ↦ t (i + 1)) := by
    ext ⟨c, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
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
  rw [hset, Measure.prod_prod, P, Measure.infinitePi_pi _ fun i _ ↦ (Set.toFinite _).measurableSet]
  classical
  rw [Finset.prod_preimage' Nat.succ s Nat.succ_injective.injOn
    (fun i ↦ ProbabilityTheory.uniformOn Set.univ (t i))]
  by_cases h0 : 0 ∈ s
  · rw [ite_eq_left h0, ← Finset.mul_prod_erase s _ h0]
    congr 2
    ext i
    cases i <;> simp
  · rw [ite_eq_right h0, measure_univ, one_mul]
    congr 1
    ext i
    cases i <;> simp [h0]

/-- 1 回目の結果 c で場合分けすると，P(S) = Σ_c (1/6)P(1 回目が c のときに S が起こる)。 -/
theorem prob_first (S : Set (ℕ → Fin 6)) : P S = ∑ c : Fin 6, 1 / 6 * P {ω | cons c ω ∈ S} := by
  let e : (Fin 6 × (ℕ → Fin 6)) ≃ᵐ (ℕ → Fin 6) :=
    { toFun := fun p ↦ cons p.1 p.2
      invFun := fun ω ↦ (ω 0, fun i ↦ ω (i + 1))
      left_inv := fun _ ↦ rfl
      right_inv := fun ω ↦ by ext i; cases i <;> rfl
      measurable_toFun := measurable_cons
      measurable_invFun := by
        change Measurable fun ω : ℕ → Fin 6 ↦ (ω 0, fun i ↦ ω (i + 1))
        fun_prop }
  have he : (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 6))).prod P (e ⁻¹' S) = P S := by
    rw [← e.map_apply]
    exact congrArg (· S) map_cons
  have hD (c : Fin 6) : (e ⁻¹' S) ∩ Prod.fst ⁻¹' {c} = {c} ×ˢ {ω | cons c ω ∈ S} := by
    ext ⟨d, ω⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  rw [← he]
  have := sum_measure_preimage_singleton (μ := ((ProbabilityTheory.uniformOn
    (Set.univ : Set (Fin 6))).prod P).restrict (e ⁻¹' S)) (f := Prod.fst) Finset.univ
    fun c _ ↦ measurable_fst (measurableSet_singleton c)
  simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at this
  rw [← this]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.restrict_apply (measurable_fst (measurableSet_singleton c)), Set.inter_comm, hD,
    Measure.prod_prod, uniformOn_singleton_die]

/-! ### 目の列 -/

/-- 続く n + 1 回の目は，最初の 1 回の目と，そのあとの n 回の目を並べたもの。 -/
theorem rolls_succ (ω : ℕ → Fin 6) (s n : ℕ) :
    rolls ω s (n + 1) = ((ω s : ℕ) + 1) :: rolls ω (s + 1) n := by
  simp [rolls, List.ofFn_succ, add_assoc, add_comm 1]

/-- s 回振ったあとの j + n 回の目は，j 回の目と，そのあとの n 回の目を並べたもの。 -/
theorem rolls_add (ω : ℕ → Fin 6) (s j n : ℕ) :
    rolls ω s (j + n) = rolls ω s j ++ rolls ω (s + j) n := by
  induction j generalizing s with
  | zero => simp [rolls]
  | succ j ih =>
    rw [show j + 1 + n = (j + n) + 1 by ring, rolls_succ, rolls_succ, ih, List.cons_append,
      show s + (j + 1) = s + 1 + j by ring]

/-- n 回の目の列の長さは n。 -/
theorem length_rolls (ω : ℕ → Fin 6) (s n : ℕ) : (rolls ω s n).length = n := by
  simp [rolls]

/-- 出た目は 1 以上。 -/
theorem one_le_of_mem_rolls {ω : ℕ → Fin 6} {s n x : ℕ} (h : x ∈ rolls ω s n) : 1 ≤ x := by
  simp only [rolls, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h
  omega

/-- 1 回目が c のとき，2 回目以降の目は ω の目。 -/
theorem rolls_cons (c : Fin 6) (ω : ℕ → Fin 6) (s n : ℕ) :
    rolls (cons c ω) (s + 1) n = rolls ω s n := by
  simp only [rolls]
  congr 1
  ext i
  rw [show s + 1 + (i : ℕ) = s + i + 1 by ring]
  rfl

/-- はじめの j 回を除いた目の列で，s 回振ったあとの目は，もとの列で j + s 回振ったあとの目。 -/
theorem rolls_shift (ω : ℕ → Fin 6) (j s n : ℕ) :
    rolls (fun i ↦ ω (j + i)) s n = rolls ω (j + s) n := by
  simp [rolls, add_assoc]

/-! ### 独立性 -/

/-- 続く n 回の目だけで決まる事象は可測。 -/
theorem measurableSet_rolls (A : List ℕ → Prop) (s n : ℕ) :
    MeasurableSet {ω | A (rolls ω s n)} := by
  have hm : Measurable fun (ω : ℕ → Fin 6) (i : Fin n) ↦ ω (s + i) := by fun_prop
  exact hm (Set.toFinite {v : Fin n → Fin 6 | A (List.ofFn fun i ↦ (v i : ℕ) + 1)}).measurableSet

/-- はじめの j 回の目で決まる事象と，そのあとの目で決まる事象は独立。 -/
theorem prob_rolls_and (A : List ℕ → Prop) (j : ℕ) (B : Set (ℕ → Fin 6)) :
    P {ω | A (rolls ω 0 j) ∧ (fun i ↦ ω (j + i)) ∈ B} = P {ω | A (rolls ω 0 j)} * P B := by
  induction j generalizing A with
  | zero =>
    by_cases h : A []
    · simp only [rolls, List.ofFn_zero, h, true_and, zero_add, Set.ofPred_true, measure_univ,
        one_mul]
      rfl
    · simp [rolls, h]
  | succ j ih =>
    rw [prob_first, prob_first {ω | A (rolls ω 0 (j + 1))}, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h1 (ω : ℕ → Fin 6) : rolls (cons c ω) 0 (j + 1) = ((c : ℕ) + 1) :: rolls ω 0 j := by
      rw [rolls_succ, rolls_cons]; rfl
    have h2 (ω : ℕ → Fin 6) : (fun i ↦ cons c ω (j + 1 + i)) = fun i ↦ ω (j + i) := by
      ext i
      rw [show j + 1 + i = j + i + 1 by ring]
      rfl
    simp only [Set.mem_ofPred_eq, h1, h2]
    rw [ih fun l ↦ A (((c : ℕ) + 1) :: l), mul_assoc]

/-- 方法 M が終わる回数はただ 1 通り。 -/
theorem Yields.unique {M : Method} {ω : ℕ → Fin 6} {s j j' k k' : ℕ} (h : Yields M ω s j k)
    (h' : Yields M ω s j' k') : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hlt
  · have := h'.2 j hlt
    rw [h.1] at this
    cases this
  · exact heq
  · have := h.2 j' hlt
    rw [h'.1] at this
    cases this

/-- 方法 M がちょうど j 回で終わって k が得られることは，はじめの j 回の目で決まる。 -/
theorem exists_yields_iff_rolls (M : Method) (j k : ℕ) :
    ∃ A : List ℕ → Prop, ∀ ω, Yields M ω 0 j k ↔ A (rolls ω 0 j) := by
  refine ⟨fun l ↦ M l = some k ∧ ∀ i < j, M (l.take i) = none, fun ω ↦ ?_⟩
  refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [add_assoc, rolls_add, List.take_left' (length_rolls ω 0 i)]

/-- 方法 M がちょうど j 回で終わって k が得られる事象は可測。 -/
theorem measurableSet_yields (M : Method) (j k : ℕ) : MeasurableSet {ω | Yields M ω 0 j k} := by
  obtain ⟨A, hA⟩ := exists_yields_iff_rolls M j k
  simpa only [hA] using measurableSet_rolls A 0 j

/-- 方法 M で数 k が得られ，そのあとの目で B が起こるという事象は可測。 -/
theorem measurableSet_yields_and (M : Method) (k : ℕ) {B : Set (ℕ → Fin 6)}
    (hB : MeasurableSet B) :
    MeasurableSet {ω | ∃ j, Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B} := by
  rw [show {ω | ∃ j, Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B} =
      ⋃ j, {ω | Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B} by ext; simp]
  exact .iUnion fun j ↦ (measurableSet_yields M j k).inter
    ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply (j + i)) hB)

/-- 方法 M で数 k が得られることと，そのあとの目で決まる事象 B は独立。 -/
theorem prob_yields_and (M : Method) (k : ℕ) {B : Set (ℕ → Fin 6)} (hB : MeasurableSet B) :
    P {ω | ∃ j, Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B} =
      P {ω | ∃ j, Yields M ω 0 j k} * P B := by
  have hm (j : ℕ) : MeasurableSet {ω | Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B} :=
    (measurableSet_yields M j k).inter
      ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply (j + i)) hB)
  -- 終わる回数 j で場合分けする。
  have h1 : P {ω | ∃ j, Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B} =
      ∑' j, P {ω | Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B} := by
    have hd : Pairwise (Function.onFun Disjoint fun j ↦
        {ω | Yields M ω 0 j k ∧ (fun i ↦ ω (j + i)) ∈ B}) :=
      fun j j' hne ↦ Set.disjoint_left.2 fun ω h h' ↦ hne (Yields.unique h.1 h'.1)
    rw [← measure_iUnion hd hm]
    congr 1
    ext
    simp
  have h2 : P {ω | ∃ j, Yields M ω 0 j k} = ∑' j, P {ω | Yields M ω 0 j k} := by
    rw [← measure_iUnion (fun j j' hne ↦ Set.disjoint_left.2 fun ω h h' ↦
      hne (Yields.unique h h')) fun j ↦ measurableSet_yields M j k]
    congr 1
    ext
    simp
  rw [h1, h2, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j ↦ ?_
  obtain ⟨A, hA⟩ := exists_yields_iff_rolls M j k
  simp only [hA]
  exact prob_rolls_and A j B

/-! ### (1) の方法 -/

/-- 目の列 l の途中で数が決まれば，そのあとにどんな目が続いても同じ数が決まる。 -/
theorem draw_append {l r : List ℕ} {k : ℕ} (h : draw l = some (k, r)) (r' : List ℕ) :
    draw (l ++ r') = some (k, r ++ r') := by
  induction l using draw.induct with
  | case1 a b l hab =>
    simp only [draw, ite_eq_left hab, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [draw, hab]
  | case2 a b l hab ih =>
    simp only [draw, ite_eq_right hab] at h
    simpa [draw, hab] using ih h
  | case3 l hl => simp [draw] at h

/-- 数が決まったとき，使わなかった目を除いた列だけで同じ数が決まる。 -/
theorem exists_draw_prefix {l r : List ℕ} {k : ℕ} (h : draw l = some (k, r)) :
    ∃ l₀, l = l₀ ++ r ∧ draw l₀ = some (k, []) := by
  induction l using draw.induct with
  | case1 a b l hab =>
    simp only [draw, ite_eq_left hab, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[a, b], rfl, by simp [draw, hab]⟩
  | case2 a b l hab ih =>
    simp only [draw, ite_eq_right hab] at h
    obtain ⟨l₀, rfl, h₀⟩ := ih h
    exact ⟨a :: b :: l₀, rfl, by simp [draw, hab, h₀]⟩
  | case3 l hl => simp [draw] at h

/-- (1) の方法で得られる数は 1 から 10 まで。 -/
theorem draw_mem_Icc {l r : List ℕ} {k : ℕ} (hl : ∀ x ∈ l, 1 ≤ x) (h : draw l = some (k, r)) :
    k ∈ Set.Icc 1 10 := by
  induction l using draw.induct with
  | case1 a b l hab =>
    simp only [draw, ite_eq_left hab, Option.some.injEq, Prod.mk.injEq] at h
    have := hl b (by simp)
    exact ⟨by omega, by omega⟩
  | case2 a b l hab ih =>
    simp only [draw, ite_eq_right hab] at h
    exact ih (fun x hx ↦ hl x (by simp [hx])) h
  | case3 l hl => simp [draw] at h

/-- はじめの j 回で (1) の方法の数が決まるなら，それより前には決まっていない。 -/
theorem draw_eq_none_of_lt {ω : ℕ → Fin 6} {s i j k : ℕ} (h : draw (rolls ω s j) = some (k, []))
    (hij : i < j) : draw (rolls ω s i) = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [Option.eq_none_iff_forall_ne_some]
  rintro ⟨k', r⟩ h'
  rw [add_assoc, rolls_add, draw_append h', rolls_succ] at h
  simp at h

/-- (1) の方法がちょうど n 回で終わって数 a が得られるのは，n 回の目を使い切って a が決まるとき。 -/
theorem yields_method10_iff {ω : ℕ → Fin 6} {s n a : ℕ} :
    Yields method10 ω s n a ↔ draw (rolls ω s n) = some (a, []) := by
  have hm (l : List ℕ) : method10 l = (draw l).map Prod.fst := by
    unfold method10
    cases draw l <;> rfl
  simp only [Yields, hm, Option.map_eq_none_iff]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨⟨a', r⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨l₀, hl, h₀⟩ := exists_draw_prefix hr
    -- 使わなかった目 r があれば，もっと前に終わっている。
    have hlen : n = l₀.length + r.length := by
      rw [← List.length_append, ← hl, length_rolls]
    have hl₀ : rolls ω s l₀.length = l₀ := by
      rw [hlen, rolls_add] at hl
      exact (List.append_inj hl (length_rolls _ _ _)).1
    rcases r.eq_nil_or_concat with rfl | ⟨r', x, rfl⟩
    · exact hr
    · have := hn l₀.length (by simp at hlen; omega)
      rw [hl₀, h₀] at this
      cases this
  · exact fun h ↦ ⟨by rw [h]; rfl, fun j hj ↦ draw_eq_none_of_lt h hj⟩

/-- (1) の方法で得られる数は 1 から 10 まで。 -/
theorem Yields.mem_Icc_method10 {ω : ℕ → Fin 6} {s n a : ℕ} (h : Yields method10 ω s n a) :
    a ∈ Set.Icc 1 10 :=
  draw_mem_Icc (fun _ hx ↦ one_le_of_mem_rolls hx) (yields_method10_iff.1 h)

/-- はじめの 2 回の結果が c，d のとき，6c + d + 1 が 10 以下ならその数が得られ，それ以外なら
3 回目からやり直すのと同じ。 -/
theorem exists_yields_method10_cons (c d : Fin 6) (ω : ℕ → Fin 6) (k : ℕ) :
    (∃ j, Yields method10 (cons c (cons d ω)) 0 j k) ↔
      if 6 * (c : ℕ) + d + 1 ≤ 10 then 6 * (c : ℕ) + d + 1 = k
      else ∃ j, Yields method10 ω 0 j k := by
  have hr (j : ℕ) : rolls (cons c (cons d ω)) 0 (j + 2) =
      ((c : ℕ) + 1) :: ((d : ℕ) + 1) :: rolls ω 0 j := by
    rw [rolls_succ, rolls_cons, rolls_succ, rolls_cons]; rfl
  have h2 : (∃ j, Yields method10 (cons c (cons d ω)) 0 j k) ↔
      ∃ j, draw (((c : ℕ) + 1) :: ((d : ℕ) + 1) :: rolls ω 0 j) = some (k, []) := by
    simp only [yields_method10_iff]
    constructor
    · rintro ⟨j, h⟩
      match j with
      | 0 => simp [rolls, draw] at h
      | 1 => simp [rolls, draw] at h
      | j + 2 => exact ⟨j, by rwa [hr] at h⟩
    · rintro ⟨j, h⟩
      exact ⟨j + 2, by rwa [hr]⟩
  rw [h2]
  simp only [draw, Nat.add_sub_cancel, ← add_assoc]
  split_ifs with h
  · simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨0, h, by simp [rolls]⟩⟩
  · simp only [yields_method10_iff]

/-- `prob_first` を実数の確率で書いたもの。 -/
theorem probReal_first (S : Set (ℕ → Fin 6)) :
    P.real S = ∑ c : Fin 6, 1 / 6 * P.real {ω | cons c ω ∈ S} := by
  rw [measureReal_def, prob_first, ENNReal.toReal_sum fun c _ ↦
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)]
  simp [measureReal_def]

/-- (1) の方法で 1 から 10 までの数 k が得られる確率 q は，q = 1/36 + (26/36)q を満たすので 1/10。 -/
theorem probReal_method10 {k : ℕ} (hk : k ∈ Set.Icc 1 10) :
    P.real {ω | ∃ j, Yields method10 ω 0 j k} = 1 / 10 := by
  set q := P.real {ω | ∃ j, Yields method10 ω 0 j k} with hq
  have hcd (c d : Fin 6) : P.real {ω | ∃ j, Yields method10 (cons c (cons d ω)) 0 j k} =
      if 6 * (c : ℕ) + d + 1 ≤ 10 then (if 6 * (c : ℕ) + d + 1 = k then 1 else 0) else q := by
    simp only [exists_yields_method10_cons]
    split_ifs with h1 h2
    · simp [h2]
    · simp [h2]
    · rfl
  have h : q = ∑ c : Fin 6, 1 / 6 * ∑ d : Fin 6, 1 / 6 *
      if 6 * (c : ℕ) + d + 1 ≤ 10 then (if 6 * (c : ℕ) + d + 1 = k then 1 else 0) else q := by
    refine (probReal_first _).trans ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [probReal_first]
    simp only [Set.mem_ofPred_eq, hcd]
  -- 36 通りの目のうち，6c + d + 1 = k となるのが 1 通り，10 より大きくなるのが 26 通り。
  have h' : q = 1 / 36 + 26 / 36 * q := by
    refine h.trans ?_
    obtain ⟨hk1, hk2⟩ := hk
    interval_cases k <;> simp [Fin.sum_univ_six] <;> ring
  linarith

/-! ### 独立な数を続けて得る方法 -/

/-- 方法 M で数 k が得られる事象は可測。 -/
theorem measurableSet_exists_yields (M : Method) (k : ℕ) :
    MeasurableSet {ω | ∃ j, Yields M ω 0 j k} := by
  simpa using measurableSet_yields_and M k .univ

/-- j 回振ったあとの列に方法 M を行うのは，もとの列で j 回振ったあとから行うのと同じ。 -/
theorem yields_shift {M : Method} {ω : ℕ → Fin 6} {j s n k : ℕ} :
    Yields M (fun i ↦ ω (j + i)) s n k ↔ Yields M ω (j + s) n k := by
  simp only [Yields, rolls_shift]

/-- (1) の方法で数 a を得て，続けて方法 f a を行う方法は，(1) の方法が終わったところから f a を
始めるのと同じ。 -/
theorem yields_bind_iff (f : ℕ → Method) {ω : ℕ → Fin 6} {s n k : ℕ} :
    Yields (fun l ↦ (draw l).bind fun p ↦ f p.1 p.2) ω s n k ↔
      ∃ a j m, n = j + m ∧ Yields method10 ω s j a ∧ Yields (f a) ω (s + j) m k := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨⟨a, r⟩, ha, hf⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l₀, hl, h₀⟩ := exists_draw_prefix ha
    have hlen : n = l₀.length + r.length := by
      rw [← List.length_append, ← hl, length_rolls]
    rw [hlen, rolls_add] at hl
    obtain ⟨hl₀, hr⟩ := List.append_inj hl (length_rolls _ _ _)
    refine ⟨a, l₀.length, r.length, hlen, yields_method10_iff.2 (by rw [hl₀, h₀]), ?_, ?_⟩
    · rw [hr]; exact hf
    · intro i hi
      have := hn (l₀.length + i) (by omega)
      simpa only [rolls_add, draw_append (hl₀ ▸ h₀ : draw (rolls ω s l₀.length) = _),
        List.nil_append, Option.bind_some] using this
  · rintro ⟨a, j, m, rfl, ha, hf, hn⟩
    rw [yields_method10_iff] at ha
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa only [rolls_add, draw_append ha, List.nil_append, Option.bind_some] using hf
    · rcases lt_or_ge i j with hij | hij
      · simp only [draw_eq_none_of_lt ha hij, Option.bind_none]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hij
        simpa only [rolls_add, draw_append ha, List.nil_append, Option.bind_some] using
          hn i (by omega)

/-- (1) の方法で得た数 a で場合分けすると，続けて方法 f a を行って k が得られる確率は
Σ_a (1/10)P(f a で k が得られる)。 -/
theorem probReal_bind (f : ℕ → Method) (k : ℕ) :
    P.real {ω | ∃ n, Yields (fun l ↦ (draw l).bind fun p ↦ f p.1 p.2) ω 0 n k} =
      ∑ a ∈ Finset.Icc 1 10, 1 / 10 * P.real {ω | ∃ m, Yields (f a) ω 0 m k} := by
  have hset : {ω | ∃ n, Yields (fun l ↦ (draw l).bind fun p ↦ f p.1 p.2) ω 0 n k} =
      ⋃ a ∈ Finset.Icc 1 10, {ω | ∃ j, Yields method10 ω 0 j a ∧
        (fun i ↦ ω (j + i)) ∈ {ω | ∃ m, Yields (f a) ω 0 m k}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, yields_bind_iff, yields_shift, add_zero, zero_add,
      Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨n, a, j, m, _, ha, hf⟩
      exact ⟨a, ha.mem_Icc_method10, j, ha, m, hf⟩
    · rintro ⟨a, _, j, ha, m, hf⟩
      exact ⟨_, a, j, m, rfl, ha, hf⟩
  rw [hset, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [measureReal_def, prob_yields_and _ _ (measurableSet_exists_yields _ _), ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, probReal_method10 (Finset.mem_Icc.1 ha)]
  · rintro a - b - hab
    refine Set.disjoint_left.2 fun ω ⟨j, h, _⟩ ⟨j', h', _⟩ ↦ hab ?_
    obtain rfl := h.unique h'
    exact Option.some_injective _ (h.1.symm.trans h'.1)
  · exact fun a _ ↦ measurableSet_yields_and _ _ (measurableSet_exists_yields _ _)

/-- `IsFair` を実数の確率で書いたもの。 -/
theorem isFair_iff {M : Method} {n : ℕ} (hn : n ≠ 0) :
    IsFair M n ↔ ∀ k ∈ Set.Icc 1 n, P.real {ω | ∃ j, Yields M ω 0 j k} = 1 / n := by
  refine forall₂_congr fun k _ ↦ ?_
  rw [measureReal_def, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (by simpa using hn)]
  simp

/-- (1) の方法で得た a と，方法 M で得た 1 から m までの等確率の数 c から m(a - 1) + c を作ると，
1 から 10m までの数がどれも同じ確率で得られる。m(a - 1) + c = k となる (a, c) は 1 組だけだから。 -/
theorem isFair_bind {M : Method} {m : ℕ} (hm : 0 < m) (hM : IsFair M m)
    (hr : ∀ ω j c, Yields M ω 0 j c → c ∈ Set.Icc 1 m) :
    IsFair (fun l ↦ (draw l).bind fun p ↦ (M p.2).map (m * (p.1 - 1) + ·)) (10 * m) := by
  rw [isFair_iff (by omega)]
  rw [isFair_iff hm.ne'] at hM
  rintro k ⟨hk1, hk2⟩
  rw [probReal_bind fun a l ↦ (M l).map (m * (a - 1) + ·)]
  have hy (a : ℕ) (ω : ℕ → Fin 6) (j : ℕ) :
      Yields (fun l ↦ (M l).map (m * (a - 1) + ·)) ω 0 j k ↔
        ∃ c, Yields M ω 0 j c ∧ m * (a - 1) + c = k := by
    simp only [Yields, Option.map_eq_some_iff, Option.map_eq_none_iff]
    tauto
  simp only [hy]
  have hdm := Nat.div_add_mod (k - 1) m
  have hlt := Nat.mod_lt (k - 1) hm
  have hdiv : (k - 1) / m < 10 := Nat.div_lt_of_lt_mul (by omega)
  rw [Finset.sum_eq_single_of_mem ((k - 1) / m + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, hdiv⟩)]
  · have : {ω | ∃ j c, Yields M ω 0 j c ∧ m * ((k - 1) / m + 1 - 1) + c = k} =
        {ω | ∃ j, Yields M ω 0 j ((k - 1) % m + 1)} := by
      ext ω
      refine exists_congr fun j ↦ ⟨?_, fun h ↦ ⟨_, h, ?_⟩⟩
      · rintro ⟨c, h, hc⟩
        rw [Nat.add_sub_cancel] at hc
        rwa [show (k - 1) % m + 1 = c by omega]
      · rw [Nat.add_sub_cancel]; omega
    rw [this, hM _ ⟨by omega, by omega⟩]
    push_cast
    rw [one_div_mul_one_div]
  · intro a ha hne
    have : {ω | ∃ j c, Yields M ω 0 j c ∧ m * (a - 1) + c = k} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨j, c, h, hc⟩ ↦ hne ?_
      obtain ⟨hc1, hc2⟩ := hr ω j c h
      have : (k - 1) / m = a - 1 := by
        rw [Nat.div_eq_iff hm]
        rw [mul_comm] at hc
        omega
      have := (Finset.mem_Icc.1 ha).1
      omega
    rw [this]
    simp

/-- (2) の方法は，(1) の方法で得た a と，続けて (1) の方法で得た b から 10(a - 1) + b を作る方法。 -/
theorem method100_eq :
    method100 = fun l ↦ (draw l).bind fun p ↦ (method10 p.2).map (10 * (p.1 - 1) + ·) := by
  funext l
  unfold method100 method10
  rcases draw l with _ | ⟨a, r⟩
  · rfl
  · change (draw r).bind _ = ((draw r).bind _).map _
    cases draw r <;> rfl

/-- (4) の方法は，(1) の方法で得た a と，続けて (2) の方法で得た数 c から 100(a - 1) + c を作る方法。 -/
theorem method1000_eq :
    method1000 = fun l ↦ (draw l).bind fun p ↦ (method100 p.2).map (100 * (p.1 - 1) + ·) := by
  funext l
  unfold method1000 method100
  rcases draw l with _ | ⟨a, r⟩
  · rfl
  · change (draw r).bind _ = ((draw r).bind _).map _
    rcases draw r with _ | ⟨b, r'⟩
    · rfl
    · change (draw r').bind _ = ((draw r').bind _).map _
      rcases draw r' with _ | ⟨c, r''⟩
      · rfl
      · exact congrArg some (add_assoc _ _ _)

/-- (2) の方法で得られる数は 1 から 100 まで。 -/
theorem Yields.mem_Icc_method100 {ω : ℕ → Fin 6} {n k : ℕ} (h : Yields method100 ω 0 n k) :
    k ∈ Set.Icc 1 100 := by
  rw [method100_eq, yields_bind_iff fun a l ↦ (method10 l).map (10 * (a - 1) + ·)] at h
  obtain ⟨a, j, m, _, ha, hc, _⟩ := h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨ha1, ha2⟩ := ha.mem_Icc_method10
  obtain ⟨⟨b', r⟩, hb', rfl⟩ : ∃ p, draw (rolls ω (0 + j) m) = some p ∧ p.1 = b := by
    unfold method10 at hb
    obtain ⟨p, hp, hpb⟩ := Option.bind_eq_some_iff.1 hb
    exact ⟨p, hp, Option.some_injective _ hpb⟩
  obtain ⟨hb1, hb2⟩ := draw_mem_Icc (fun _ hx ↦ one_le_of_mem_rolls hx) hb'
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-! ### くり返して得た数の列 -/

/-- 方法 M で a_1, …, a_{L+1} が得られるのは，まず a_1 が得られ，そのあとの目から a_2, …, a_{L+1} が
得られるとき。 -/
theorem yieldsSeq_succ_iff {M : Method} {ω : ℕ → Fin 6} {L : ℕ} (a : Fin (L + 1) → ℕ) :
    YieldsSeq M ω a ↔
      ∃ j, Yields M ω 0 j (a 0) ∧ YieldsSeq M (fun i ↦ ω (j + i)) fun i ↦ a i.succ := by
  constructor
  · rintro ⟨s, hs0, hs⟩
    obtain ⟨j, hj, hj1⟩ := hs 0
    simp only [Fin.val_zero, zero_add, hs0] at hj hj1
    -- 2 個目からの数を求め始めるのは，j 回振ったあと。
    have hle (i : ℕ) (hi : i ≤ L) : j ≤ s (i + 1) := by
      induction i with
      | zero => simp [hj1]
      | succ i ih =>
        obtain ⟨j', _, h⟩ := hs ⟨i + 1, by omega⟩
        have := ih (by omega)
        simp only at h
        omega
    refine ⟨j, hj, fun i ↦ s (i + 1) - j, by simp [hj1], fun i ↦ ?_⟩
    obtain ⟨j', h, h'⟩ := hs i.succ
    simp only [Fin.val_succ] at h h'
    have := hle i i.is_lt.le
    refine ⟨j', ?_, by dsimp only; omega⟩
    rwa [yields_shift, Nat.add_sub_cancel' this]
  · rintro ⟨j, hj, s, hs0, hs⟩
    refine ⟨fun i ↦ Nat.casesOn i 0 fun i ↦ j + s i, rfl, fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero => exact ⟨j, hj, by simp [hs0]⟩
    | succ i =>
      obtain ⟨j', h, h'⟩ := hs i
      exact ⟨j', yields_shift.1 h, by simp only [Fin.val_succ, h']; ring⟩

/-- 方法 M で続けて得た数が順に a_1, …, a_L となる事象は可測。 -/
theorem measurableSet_yieldsSeq (M : Method) {L : ℕ} (a : Fin L → ℕ) :
    MeasurableSet {ω | YieldsSeq M ω a} := by
  induction L with
  | zero =>
    have h (ω : ℕ → Fin 6) : YieldsSeq M ω a := ⟨fun _ ↦ 0, rfl, fun i ↦ i.elim0⟩
    simp [h]
  | succ L ih =>
    simp only [yieldsSeq_succ_iff]
    exact measurableSet_yields_and M (a 0) (ih fun i ↦ a i.succ)

/-- 1 から n までの数を等確率で得る方法をくり返すと，どの数の列 a_1, …, a_L も確率 (1/n)^L で
得られる（各回は独立）。 -/
theorem probReal_yieldsSeq {M : Method} {n : ℕ} (hn : n ≠ 0) (hM : IsFair M n) {L : ℕ}
    (a : Fin L → ℕ) (ha : ∀ i, a i ∈ Set.Icc 1 n) :
    P.real {ω | YieldsSeq M ω a} = (1 / n) ^ L := by
  induction L with
  | zero =>
    have h (ω : ℕ → Fin 6) : YieldsSeq M ω a := ⟨fun _ ↦ 0, rfl, fun i ↦ i.elim0⟩
    simp [h]
  | succ L ih =>
    simp only [yieldsSeq_succ_iff]
    have h := prob_yields_and M (a 0) (measurableSet_yieldsSeq M fun i ↦ a i.succ)
    simp only [Set.mem_ofPred_eq] at h
    rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ih _ fun i ↦ ha i.succ, (isFair_iff hn).1 hM _ (ha 0), pow_succ']

/-! ### 誤差の 2 乗の期待値 -/

/-- 点 z = (x, y) が x² + y² ≦ n² を満たすとき 1，そうでないとき 0。 -/
noncomputable def ind (n : ℕ) (z : ℕ × ℕ) : ℝ := if z.1 ^ 2 + z.2 ^ 2 ≤ n ^ 2 then 1 else 0

/-- 1 ≦ x ≦ n，1 ≦ y ≦ n の格子点 (x, y) のうち，x² + y² ≦ n² を満たすものの割合 p。 -/
noncomputable def ratio (n : ℕ) : ℝ :=
  (∑ z ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, ind n z) / n ^ 2

/-- 有限集合 A の元を独立に等確率で N 個選ぶとき，A 上の平均が 0 で 2 乗の平均が v の h について，
(c + h(z_1) + … + h(z_N))² の平均は c² + Nv。 -/
theorem sum_sq_add_sum {α : Type*} (A : Finset α) (h : α → ℝ) (v : ℝ)
    (h0 : ∑ z ∈ A, h z = 0) (h2 : ∑ z ∈ A, h z ^ 2 = A.card * v) (N : ℕ) (c : ℝ) :
    ∑ z ∈ Fintype.piFinset fun _ : Fin N ↦ A, (c + ∑ i, h (z i)) ^ 2 =
      (A.card : ℝ) ^ N * (c ^ 2 + N * v) := by
  classical
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    have hcons : ∑ z ∈ Fintype.piFinset fun _ : Fin (N + 1) ↦ A, (c + ∑ i, h (z i)) ^ 2 =
        ∑ a ∈ A, ∑ z ∈ Fintype.piFinset fun _ : Fin N ↦ A, ((c + h a) + ∑ i, h (z i)) ^ 2 := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun z ↦ (z 0, fun i ↦ z i.succ))
        (fun p ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Fintype.mem_piFinset, Finset.mem_product] at hz ⊢
        exact ⟨hz 0, fun i ↦ hz i.succ⟩
      · intro p hp
        simp only [Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
        exact Fin.cases hp.1 hp.2
      · exact fun z _ ↦ Fin.cons_self_tail z
      · exact fun p _ ↦ rfl
      · intro z _
        rw [Fin.sum_univ_succ, add_assoc]
    rw [hcons]
    simp only [ih]
    rw [← Finset.mul_sum]
    have : ∑ a ∈ A, ((c + h a) ^ 2 + N * v) =
        A.card * c ^ 2 + 2 * c * ∑ a ∈ A, h a + ∑ a ∈ A, h a ^ 2 + A.card * (N * v) := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [this, h0, h2]
    push_cast
    ring

/-- x_1, …, x_N と y_1, …, y_N を選ぶことは，点 (x_1, y_1), …, (x_N, y_N) を選ぶこと。 -/
theorem sum_piFinset_prod {α : Type*} (A : Finset α) (N : ℕ) (F : (Fin N → α × α) → ℝ) :
    ∑ x ∈ Fintype.piFinset fun _ : Fin N ↦ A, ∑ y ∈ Fintype.piFinset fun _ : Fin N ↦ A,
      F (fun i ↦ (x i, y i)) = ∑ z ∈ Fintype.piFinset fun _ : Fin N ↦ A ×ˢ A, F z := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p i ↦ (p.1 i, p.2 i))
    (fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
    exact fun i ↦ ⟨hp.1 i, hp.2 i⟩
  · intro z hz
    simp only [Fintype.mem_piFinset, Finset.mem_product] at hz ⊢
    exact ⟨fun i ↦ (hz i).1, fun i ↦ (hz i).2⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

/-- 1 から n までの数を等確率で得る方法で N 個の点をとるとき，各点が条件を満たす確率は p で，
誤差の 2 乗の期待値は 16p(1 - p)/N + (4p - π)²。 -/
theorem meanSqError_eq {M : Method} {n N : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (hM : IsFair M n) :
    meanSqError M n N = 16 * ratio n * (1 - ratio n) / N + (4 * ratio n - Real.pi) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  set p := ratio n with hp
  set A := Finset.Icc 1 n ×ˢ Finset.Icc 1 n with hA
  have hcard : (A.card : ℝ) = n ^ 2 := by
    rw [hA, Finset.card_product]
    simp [sq]
  have hS : ∑ z ∈ A, ind n z = n ^ 2 * p := by
    rw [hp, ratio]
    field_simp
    rfl
  let h : ℕ × ℕ → ℝ := fun z ↦ 4 / N * (ind n z - p)
  have h0 : ∑ z ∈ A, h z = 0 := by
    simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, hS, Finset.sum_const, nsmul_eq_mul,
      hcard, sub_self, mul_zero]
  have h2 : ∑ z ∈ A, h z ^ 2 = A.card * (16 * p * (1 - p) / N ^ 2) := by
    have (z : ℕ × ℕ) : h z ^ 2 = 16 / N ^ 2 * ((1 - 2 * p) * ind n z + p ^ 2) := by
      have : ind n z ^ 2 = ind n z := by unfold ind; split_ifs <;> simp
      simp only [h]
      linear_combination 16 / (N : ℝ) ^ 2 * this
    simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, hS, Finset.sum_const, nsmul_eq_mul,
      hcard]
    ring
  -- 各 (x, y) の確率は (1/n)^(2N)。
  have h1 : meanSqError M n N = (1 / n) ^ (N + N) *
      ∑ z ∈ Fintype.piFinset fun _ : Fin N ↦ A, ((4 * p - Real.pi) + ∑ i, h (z i)) ^ 2 := by
    rw [← sum_piFinset_prod, Finset.mul_sum, meanSqError, expectation]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Fintype.mem_piFinset] at hx hy
    rw [probReal_yieldsSeq hn hM, mul_comm]
    · congr 2
      have : (count n x y : ℝ) = ∑ i, ind n (x i, y i) := by
        simp [count, ind, Finset.sum_boole]
      simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, this, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · intro i
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact Finset.mem_Icc.1 (hx i)
      | right i => rw [Fin.append_right]; exact Finset.mem_Icc.1 (hy i)
  rw [h1, sum_sq_add_sum A h _ h0 h2, hcard, ← pow_mul, two_mul, ← mul_assoc, ← mul_pow,
    one_div_mul_cancel hn', one_pow, one_mul]
  field_simp
  ring

/-! ### 格子点の個数の評価 -/

/-- 四分円の面積：∫_0^n √(n² - x²) dx = πn²/4。 -/
theorem integral_quarter (n : ℕ) :
    ∫ x in (0 : ℝ)..n, √((n : ℝ) ^ 2 - x ^ 2) = Real.pi * n ^ 2 / 4 := by
  have h := NyushiMath.integral_of_even (f := fun x ↦ √((n : ℝ) ^ 2 - x ^ 2)) (by simp)
    (a := n) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [NyushiMath.integral_sqrt_sq_sub_sq_neg_self n.cast_nonneg] at h
  linarith

/-- 直線 x = a（a ≦ n）上の，条件を満たす格子点の個数は √(n² - a²) の整数部分なので，
√(n² - a²) - 1 以上 √(n² - a²) 以下。 -/
theorem sum_ind_column {n a : ℕ} (ha : a ≤ n) :
    √((n : ℝ) ^ 2 - (a : ℝ) ^ 2) - 1 ≤ ∑ b ∈ Finset.Icc 1 n, ind n (a, b) ∧
      ∑ b ∈ Finset.Icc 1 n, ind n (a, b) ≤ √((n : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
  have ha' : (a : ℝ) ≤ n := Nat.cast_le.2 ha
  have h0 : 0 ≤ (n : ℝ) ^ 2 - (a : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  set r := √((n : ℝ) ^ 2 - (a : ℝ) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hiff (b : ℕ) : a ^ 2 + b ^ 2 ≤ n ^ 2 ↔ b ≤ ⌊r⌋₊ := by
    rw [Nat.le_floor_iff hr0, hr, Real.le_sqrt b.cast_nonneg h0, le_sub_iff_add_le,
      add_comm ((b : ℝ) ^ 2)]
    exact_mod_cast Iff.rfl
  have hcount : ∑ b ∈ Finset.Icc 1 n, ind n (a, b) = ⌊r⌋₊ := by
    have hset : (Finset.Icc 1 n).filter (fun b ↦ a ^ 2 + b ^ 2 ≤ n ^ 2) = Finset.Icc 1 ⌊r⌋₊ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc, hiff]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
      have := (hiff b).2 h.2
      exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (by omega)
    simp only [ind, Finset.sum_boole, hset, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcount]
  exact ⟨(Nat.sub_one_lt_floor r).le, Nat.floor_le hr0⟩

/-- √(n² - x²) は 0 ≦ x ≦ n で減少する。 -/
theorem antitoneOn_sqrt (n : ℕ) :
    AntitoneOn (fun x : ℝ ↦ √((n : ℝ) ^ 2 - x ^ 2)) (Set.Icc (0 : ℝ) (0 + n)) := by
  intro x hx y _ hxy
  exact Real.sqrt_le_sqrt (by nlinarith [hx.1])

/-- 条件を満たす格子点の個数は πn²/4 - 2n 以上 πn²/4 以下。よって割合 p は π/4 - 2/n 以上 π/4 以下で，
π/4 の近似値になる。 -/
theorem ratio_mem_Icc {n : ℕ} (hn : n ≠ 0) :
    ratio n ∈ Set.Icc (Real.pi / 4 - 2 / n) (Real.pi / 4) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  let f : ℝ → ℝ := fun x ↦ √((n : ℝ) ^ 2 - x ^ 2)
  -- 縦の直線 x = i + 1 ごとに格子点を数える。
  have hS : ∑ z ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, ind n z =
      ∑ i ∈ Finset.range n, ∑ b ∈ Finset.Icc 1 n, ind n (i + 1, b) := by
    rw [Finset.sum_product, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun a ↦
      ∑ b ∈ Finset.Icc 1 n, ind n (a, b)) 0 n 1, zero_add]
    rfl
  have hc (i : ℕ) (hi : i ∈ Finset.range n) := sum_ind_column (Finset.mem_range.1 hi)
  have hup := (antitoneOn_sqrt n).sum_le_integral
  have hlow := (antitoneOn_sqrt n).integral_le_sum
  simp only [zero_add, integral_quarter] at hup hlow
  have hU : ∑ i ∈ Finset.range n, ∑ b ∈ Finset.Icc 1 n, ind n (i + 1, b) ≤
      ∑ i ∈ Finset.range n, f ((i + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun i hi ↦ (hc i hi).2
  have hL : ∑ i ∈ Finset.range n, (f ((i + 1 : ℕ) : ℝ) - 1) ≤
      ∑ i ∈ Finset.range n, ∑ b ∈ Finset.Icc 1 n, ind n (i + 1, b) :=
    Finset.sum_le_sum fun i hi ↦ (hc i hi).1
  -- 左端の和と右端の和の差は f(0) - f(n) = n。
  have hshift := Finset.sum_range_succ' (fun i : ℕ ↦ f i) n
  rw [Finset.sum_range_succ] at hshift
  have hf0 : f ((0 : ℕ) : ℝ) = n := by simp [f]
  have hfn : f (n : ℝ) = 0 := by simp [f]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hL
  rw [ratio, hS, Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have e : (Real.pi / 4 - 2 / n) * (n : ℝ) ^ 2 = Real.pi * n ^ 2 / 4 - 2 * n := by
    field_simp
  rw [e]
  simp only [f] at *
  constructor <;> linarith

/-! ### 主定理 -/

/-- (1) 2 回振って順に目を a，b とし，6(a - 1) + b が 10 以下ならその数を採用し，それ以外なら
2 回とも振り直す方法で，1 から 10 までの数をどれも同じ確率で得ることができる。 -/
theorem part1 : IsFair method10 10 := by
  rw [isFair_iff (by norm_num)]
  exact fun k hk ↦ by simpa using probReal_method10 hk

/-- (2) (1) の方法で得た 2 個の数を順に a，b とし，10(a - 1) + b を採用する方法で，1 から 100 までの数を
どれも同じ確率で得ることができる。 -/
theorem part2 : IsFair method100 100 := by
  rw [method100_eq]
  exact isFair_bind (by norm_num) part1 fun _ _ _ h ↦ h.mem_Icc_method10

/-- (3) 個数を 100 で割って 4 倍した値は，円周率 π の近似値である（誤差の 2 乗の期待値が 0.2² より
小さい）。 -/
theorem part3 : meanSqError method100 100 100 < 0.2 ^ 2 := by
  rw [meanSqError_eq (by norm_num) (by norm_num) part2]
  obtain ⟨h1, h2⟩ := ratio_mem_Icc (n := 100) (by norm_num)
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  push_cast at h1 ⊢
  set p := ratio 100
  -- 0.765 ≦ p なので p(1 - p) ≦ 0.765・0.235，また -0.08 ≦ 4p - π ≦ 0。
  have h5 : p * (1 - p) ≤ 0.765 * 0.235 := by nlinarith
  have h6 : (4 * p - Real.pi) ^ 2 ≤ 0.08 ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith
  linarith

/-- (4) (1) の方法で得た 3 個の数 a，b，c から 100(a - 1) + 10(b - 1) + c を作ると，1 から 1000 までの数を
どれも同じ確率で得ることができ，この方法で 1000 組の点 (x_i, y_i) を作って x_i² + y_i² ≦ 1000² を満たす
点の割合を 4 倍すると，(3) より精度のよい π の近似値になる（誤差の 2 乗の期待値が小さい）。 -/
theorem part4 : IsFair method1000 1000 ∧
    meanSqError method1000 1000 1000 < meanSqError method100 100 100 := by
  have hfair : IsFair method1000 1000 := by
    rw [method1000_eq]
    exact isFair_bind (by norm_num) part2 fun _ _ _ h ↦ h.mem_Icc_method100
  refine ⟨hfair, ?_⟩
  rw [meanSqError_eq (by norm_num) (by norm_num) hfair,
    meanSqError_eq (by norm_num) (by norm_num) part2]
  obtain ⟨h1, h2⟩ := ratio_mem_Icc (n := 100) (by norm_num)
  obtain ⟨h1', h2'⟩ := ratio_mem_Icc (n := 1000) (by norm_num)
  have h3 := Real.pi_gt_d2
  have h4 := Real.pi_lt_d2
  push_cast at h1 h1' ⊢
  set p := ratio 100
  set q := ratio 1000
  -- (4) の誤差は 0.016・(1/4) + 0.008² 以下，(3) の誤差は 0.16・0.765・0.2125 以上。
  have h5 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have h6 : (4 * q - Real.pi) ^ 2 ≤ 0.008 ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith
  have h7 : 0.765 * 0.2125 ≤ p * (1 - p) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have h8 := sq_nonneg (4 * p - Real.pi)
  linarith

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem02
