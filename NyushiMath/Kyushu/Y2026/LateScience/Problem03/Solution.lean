module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem03/README.md)

同じ色の玉も区別し，10 個の玉を `Ball = Fin 5 ⊕ Fin 3 ⊕ Fin 2`（赤玉 5 個，白玉 3 個，青玉 2 個）
で表す。玉を 1 個ずつすべて取り出して取り出した順に並べた並びは，左から i 番目（i = 0, 1, …, 9）
の玉への対応 `σ : Fin 10 ≃ Ball` で表し，10! 通りの並びはどれも同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem03

open Finset

/-- 玉の色：赤，白，青。 -/
inductive Color
  | red | white | blue
  deriving DecidableEq

/-- 袋の中の 10 個の玉：赤玉 5 個（`Fin 5`），白玉 3 個（`Fin 3`），青玉 2 個（`Fin 2`）。
同じ色の玉も区別する。 -/
abbrev Ball := Fin 5 ⊕ Fin 3 ⊕ Fin 2

/-- 玉の色：`Fin 5` の玉は赤，`Fin 3` の玉は白，`Fin 2` の玉は青。 -/
def color : Ball → Color
  | .inl _ => .red
  | .inr (.inl _) => .white
  | .inr (.inr _) => .blue

/-- 玉の並び：玉を 1 個ずつすべて取り出し，取り出した順に左から一列に並べたもの。左から i 番目
（i = 0, 1, …, 9）の玉が `σ i`（10 個の玉をすべて 1 回ずつ並べる）。 -/
abbrev Arrangement := Fin 10 ≃ Ball

/-- 事象 E の確率：10! 通りの並び σ（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (E : Arrangement → Prop) [DecidablePred E] : ℚ :=
  #{σ | E σ} / Fintype.card Arrangement

/-- 赤玉が連続して 5 個並ぶ：左から i 番目から i + 4 番目までの 5 個がすべて赤玉となる i がある。 -/
def RedRun (σ : Arrangement) : Prop :=
  ∃ i : Fin 10, i.val + 5 ≤ 10 ∧
    ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → color (σ j) = .red

/-- 赤玉が両端にある：左端（0 番目）と右端（9 番目）の玉がともに赤玉。 -/
def RedEnds (σ : Arrangement) : Prop :=
  color (σ 0) = .red ∧ color (σ 9) = .red

/-- 青玉が隣り合わない：隣り合う 2 つの位置（i 番目と i + 1 番目）の玉がともに青玉となることは
ない。 -/
def BlueApart (σ : Arrangement) : Prop :=
  ∀ i j : Fin 10, j.val = i.val + 1 → ¬(color (σ i) = .blue ∧ color (σ j) = .blue)

instance : DecidablePred RedRun := fun _ ↦ by unfold RedRun; infer_instance

instance : DecidablePred RedEnds := fun _ ↦ by unfold RedEnds; infer_instance

instance : DecidablePred BlueApart := fun _ ↦ by unfold BlueApart; infer_instance

/-- (3) の対象：青玉が隣り合わないという条件のもとで，赤玉が連続して 5 個並ぶ条件付き確率。 -/
def condProb : ℚ :=
  prob (fun σ ↦ BlueApart σ ∧ RedRun σ) / prob BlueApart

/-! ### 色の位置の組は同様に確からしい

並び σ を，赤玉のある位置の集合 R（5 か所）と青玉のある位置の集合 B（2 か所）の組で見る
（残りの 3 か所が白玉）。位置の組 (R, B) は ₁₀C₂ ・ ₈C₅ = 2520 通りあり，どの組にも並び σ が
5! 3! 2! 通りずつ対応するので，位置の組 2520 通りは同様に確からしい。 -/

/-- 並べ方の総数は 10!。 -/
theorem card_arrangement : Fintype.card Arrangement = Nat.factorial 10 := by
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)), Fintype.card_fin]

/-- 赤玉のある位置は 5 か所：σ は位置と玉の 1 対 1 の対応で，赤玉は 5 個。 -/
theorem card_red (σ : Arrangement) : #{i | color (σ i) = .red} = 5 := by
  rw [card_equiv σ (t := {b | color b = .red}) (by simp)]
  rfl

/-- 青玉のある位置は 2 か所：σ は位置と玉の 1 対 1 の対応で，青玉は 2 個。 -/
theorem card_blue (σ : Arrangement) : #{i | color (σ i) = .blue} = 2 := by
  rw [card_equiv σ (t := {b | color b = .blue}) (by simp)]
  rfl

/-- 赤玉の位置と青玉の位置がそれぞれ一致する 2 つの並びは，各位置の玉の色が一致する
（残りは白玉の位置）。 -/
theorem positions_eq_iff (σ σ₀ : Arrangement) :
    ((({i | color (σ i) = .red} : Finset (Fin 10)), ({i | color (σ i) = .blue} : Finset (Fin 10)))
      = (({i | color (σ₀ i) = .red} : Finset (Fin 10)),
        ({i | color (σ₀ i) = .blue} : Finset (Fin 10)))) ↔
      ∀ i, color (σ i) = color (σ₀ i) := by
  constructor
  · intro h i
    simp only [Prod.ext_iff, Finset.ext_iff, mem_filter, mem_univ, true_and] at h
    have h1 := h.1 i
    have h2 := h.2 i
    cases hσ : color (σ i) <;> cases hσ₀ : color (σ₀ i) <;> simp_all
  · intro h
    simp [h]

/-- 各位置の玉の色が σ₀ と同じ並び σ は 5! 3! 2! 通り：同じ色の玉どうしの並べ替えの数。 -/
theorem card_sameColor (σ₀ : Arrangement) :
    #{σ : Arrangement | ∀ i, color (σ i) = color (σ₀ i)} =
      Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 2 := by
  have e : {σ : Arrangement // ∀ i, color (σ i) = color (σ₀ i)} ≃
      {g : Equiv.Perm Ball // color ∘ g = color} :=
    { toFun := fun σ ↦ ⟨σ₀.symm.trans σ.val, by funext b; simp [σ.property]⟩
      invFun := fun g ↦ ⟨σ₀.trans g.val, fun i ↦ by simpa using congrFun g.property (σ₀ i)⟩
      left_inv := fun σ ↦ by ext i; simp
      right_inv := fun g ↦ by ext b; simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, DomMulAct.stabilizer_card' color]
  rfl

/-- 赤玉の位置 R（5 か所）と青玉の位置 B（2 か所）が重ならなければ，赤玉の位置が R，
青玉の位置が B となる並びがある。 -/
theorem exists_arrangement {R B : Finset (Fin 10)} (hR : #R = 5) (hB : #B = 2)
    (hRB : Disjoint R B) :
    ∃ σ : Arrangement, ({i | color (σ i) = .red} : Finset (Fin 10)) = R ∧
      ({i | color (σ i) = .blue} : Finset (Fin 10)) = B := by
  let c : Fin 10 → Color := fun i ↦ if i ∈ R then .red else if i ∈ B then .blue else .white
  have hred : ({i | c i = .red} : Finset (Fin 10)) = R := by
    ext i; by_cases hi : i ∈ R <;> by_cases hi' : i ∈ B <;> simp [c, hi, hi']
  have hblue : ({i | c i = .blue} : Finset (Fin 10)) = B := by
    ext i; by_cases hi : i ∈ R <;> by_cases hi' : i ∈ B <;>
      first | exact absurd hi' (disjoint_left.1 hRB hi) | simp [c, hi, hi']
  have hwhite : ({i | c i = .white} : Finset (Fin 10)) = (R ∪ B)ᶜ := by
    ext i; by_cases hi : i ∈ R <;> by_cases hi' : i ∈ B <;> simp [c, hi, hi']
  have hc : ∀ k, Fintype.card {i // c i = k} = Fintype.card {b // color b = k} := by
    intro k
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases k
    · rw [hred, hR]; rfl
    · rw [hwhite, card_compl, card_union_of_disjoint hRB, hR, hB]; rfl
    · rw [hblue, hB]; rfl
  let σ : Arrangement := Equiv.ofFiberEquiv fun k ↦ Fintype.equivOfCardEq (hc k)
  have hσ : ∀ i, color (σ i) = c i := Equiv.ofFiberEquiv_map _
  refine ⟨σ, ?_, ?_⟩
  · simp_rw [hσ]; exact hred
  · simp_rw [hσ]; exact hblue

-- 具体的な有限集合への所属を仮定にとると，このリンターがその集合を計算しようとして止まる。
set_option linter.constructorNameAsVariable false in
/-- 赤玉の位置と青玉の位置で決まる事象の場合の数：赤玉の位置 R（5 か所）と青玉の位置 B
（2 か所，R と重ならない）の組のうち事象を満たすものの数の 5! 3! 2! 倍。 -/
theorem card_filter_eq (P : Finset (Fin 10) → Finset (Fin 10) → Prop)
    [∀ R B, Decidable (P R B)] :
    #{σ : Arrangement | P {i | color (σ i) = .red} {i | color (σ i) = .blue}} =
      Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 2 *
        #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧ P p.1 p.2} := by
  rw [card_eq_sum_card_fiberwise (f := fun σ : Arrangement ↦
      ((({i | color (σ i) = .red} : Finset (Fin 10)),
        ({i | color (σ i) = .blue} : Finset (Fin 10)))))
      (t := {p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧ P p.1 p.2})]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨R, B⟩ := p
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at hp
    obtain ⟨σ₀, h1, h2⟩ := exists_arrangement hp.1.1 hp.1.2 hp.2.1
    rw [← card_sameColor σ₀]
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    rw [← h1, ← h2, positions_eq_iff]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      have h' := (positions_eq_iff σ σ₀).2 h
      simp only [Prod.ext_iff] at h'
      rw [h'.1, h'.2, h1, h2]
      exact hp.2.2
  · intro σ hσ
    rw [mem_coe, mem_filter] at hσ
    rw [mem_coe, mem_filter, mem_product, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨⟨subset_univ _, card_red σ⟩, subset_univ _, card_blue σ⟩, ?_, hσ.2⟩
    rw [disjoint_filter]
    intro i _ h h'
    rw [h] at h'
    exact Color.noConfusion h'

/-- 赤玉の位置と青玉の位置で決まる事象の確率：位置の組 2520 通り（同様に確からしい）のうち
事象を満たすものの割合。 -/
theorem prob_eq (E : Arrangement → Prop) [DecidablePred E]
    (P : Finset (Fin 10) → Finset (Fin 10) → Prop) [∀ R B, Decidable (P R B)]
    (hE : ∀ σ, E σ ↔ P {i | color (σ i) = .red} {i | color (σ i) = .blue}) :
    prob E = #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ |
        Disjoint p.1 p.2 ∧ P p.1 p.2} / 2520 := by
  unfold prob
  rw [filter_congr fun σ _ ↦ hE σ, card_filter_eq, card_arrangement]
  rw [show Nat.factorial 10 = Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 2 * 2520 by
    rfl]
  have hc : ((Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 2 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_mul (Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 2) 2520,
    Nat.cast_mul (Nat.factorial 5 * Nat.factorial 3 * Nat.factorial 2), mul_div_mul_left _ _ hc,
    Nat.cast_ofNat]

/-! ### 位置の組の数え上げ -/

/-- 赤玉の位置 R ごとに数える。 -/
theorem card_pairs_eq_sum_red (Q : Finset (Fin 10) × Finset (Fin 10) → Prop)
    [DecidablePred Q] :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Q p} =
      ∑ R ∈ powersetCard 5 univ, #{B ∈ powersetCard 2 univ | Q (R, B)} := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun R _ ↦ (card_filter _ _).symm

/-- 青玉の位置 B ごとに数える。 -/
theorem card_pairs_eq_sum_blue (Q : Finset (Fin 10) × Finset (Fin 10) → Prop)
    [DecidablePred Q] :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Q p} =
      ∑ B ∈ powersetCard 2 univ, #{R ∈ powersetCard 5 univ | Q (R, B)} := by
  rw [card_filter, sum_product_right]
  exact sum_congr rfl fun B _ ↦ (card_filter _ _).symm

/-- 赤玉の位置 R（5 か所）を決めると，青玉の位置は残りの 5 か所から 2 か所を選ぶ。 -/
theorem filter_blue_of_red (R : Finset (Fin 10)) (Q : Finset (Fin 10) → Prop) [DecidablePred Q] :
    ({B ∈ powersetCard 2 univ | Disjoint R B ∧ Q B} : Finset (Finset (Fin 10))) =
      {B ∈ powersetCard 2 Rᶜ | Q B} := by
  ext B
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_left]
  tauto

/-- 赤玉の位置 R（5 か所）を決めると，青玉の位置は残りの 5 か所から 2 か所を選ぶ ₅C₂ = 10 通り。 -/
theorem card_blue_of_red {R : Finset (Fin 10)} (hR : #R = 5) :
    #{B ∈ powersetCard 2 univ | Disjoint R B ∧ True} = 10 := by
  rw [filter_blue_of_red, filter_true, card_powersetCard, card_compl, hR]
  rfl

/-- 青玉の位置 B（2 か所）を決めると，赤玉の位置は残りの 8 か所から 5 か所を選ぶ ₈C₅ = 56 通り。 -/
theorem card_red_of_blue {B : Finset (Fin 10)} (hB : #B = 2) :
    #{R ∈ powersetCard 5 univ | Disjoint R B} = 56 := by
  have : ({R ∈ powersetCard 5 univ | Disjoint R B} : Finset (Finset (Fin 10))) =
      powersetCard 5 Bᶜ := by
    ext R
    simp [mem_powersetCard, subset_compl_iff_disjoint_right, and_comm]
  rw [this, card_powersetCard, card_compl, hB]
  rfl

/-- 青玉の位置 B（2 か所，両端でない）を決めると，両端が赤玉となる赤玉の位置は，両端と，
残りの 6 か所から 3 か所を選ぶ ₆C₃ = 20 通り。 -/
theorem card_red_ends_of_blue {B : Finset (Fin 10)} (hB : #B = 2) (h0 : 0 ∉ B) (h9 : 9 ∉ B) :
    #{R ∈ powersetCard 5 univ | Disjoint R B ∧ (0 ∈ R ∧ 9 ∈ R)} = 20 := by
  have hT : Disjoint B {0, 9} := by
    rw [disjoint_insert_right, disjoint_singleton_right]; exact ⟨h0, h9⟩
  have hcard : #(B ∪ {0, 9})ᶜ = 6 := by
    rw [card_compl, card_union_of_disjoint hT, hB]; rfl
  rw [← show #(powersetCard 3 (B ∪ {0, 9})ᶜ) = 20 by rw [card_powersetCard, hcard]; rfl]
  apply card_nbij' (fun R ↦ R \ {0, 9}) (fun R ↦ R ∪ {0, 9})
  · intro R hR
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq,
      mem_coe] at hR ⊢
    obtain ⟨hR5, hRB, h0R, h9R⟩ := hR
    have hsub : ({0, 9} : Finset (Fin 10)) ⊆ R := by
      rw [insert_subset_iff, singleton_subset_iff]; exact ⟨h0R, h9R⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [mem_sdiff] at hx
      rw [mem_compl, mem_union, not_or]
      exact ⟨disjoint_left.1 hRB hx.1, hx.2⟩
    · have := card_sdiff_add_card_eq_card hsub
      rw [hR5] at this
      have h2 : #({0, 9} : Finset (Fin 10)) = 2 := rfl
      omega
  · intro R hR
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq,
      mem_coe] at hR ⊢
    obtain ⟨hRsub, hR3⟩ := hR
    rw [subset_compl_iff_disjoint_right, disjoint_union_right] at hRsub
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint hRsub.2, hR3]; rfl
    · rw [disjoint_union_left]; exact ⟨hRsub.1, hT.symm⟩
    · simp
    · simp
  · intro R hR
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hR
    apply sdiff_union_of_subset
    rw [insert_subset_iff, singleton_subset_iff]; exact hR.2.2
  · intro R hR
    simp only [mem_powersetCard, mem_coe] at hR
    rw [subset_compl_iff_disjoint_right, disjoint_union_right] at hR
    exact union_sdiff_cancel_right hR.1.2

/-- 左から i 番目から i + 4 番目までの 5 か所（i = 0, 1, …, 5）。 -/
theorem card_block (i : Fin 6) :
    #({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10)) = 5 := by
  fin_cases i <;> rfl

/-- 赤玉が連続して 5 個並ぶ位置の組：赤玉の位置 R（5 か所）が i 番目から i + 4 番目まで
（i = 0, 1, …, 5）の 6 通り。 -/
theorem red_run_iff (R : Finset (Fin 10)) :
    (R ∈ powersetCard 5 univ ∧ ∃ i : Fin 10, i.val + 5 ≤ 10 ∧
      ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ R) ↔
      ∃ i : Fin 6, ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10)) = R := by
  constructor
  · rintro ⟨hR, i, hi, h⟩
    rw [mem_powersetCard] at hR
    refine ⟨⟨i.val, by omega⟩, eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact h j hj.1 hj.2
    · rw [hR.2, card_block]
  · rintro ⟨i, rfl⟩
    have := i.isLt
    refine ⟨mem_powersetCard.2 ⟨subset_univ _, card_block i⟩, ⟨i.val, by omega⟩,
      by simp only; omega, fun j h1 h2 ↦ ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨h1, h2⟩

/-- 赤玉が連続して 5 個並ぶ位置の組の数：赤玉の 5 か所が i 番目から i + 4 番目まで
（i = 0, 1, …, 5）のときに分けて，青玉の位置の条件 Q を満たすものを数える。 -/
theorem card_pairs_red_run (Q : Finset (Fin 10) → Prop) [DecidablePred Q] :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((∃ i : Fin 10, i.val + 5 ≤ 10 ∧
        ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ p.1) ∧ Q p.2)} =
      ∑ i : Fin 6, #{B ∈ powersetCard 2 univ |
        Disjoint ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10)) B ∧ Q B} := by
  rw [card_pairs_eq_sum_red]
  have hinj : Function.Injective fun i : Fin 6 ↦
      ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10)) := by
    decide
  have himage : ({R ∈ powersetCard 5 univ | ∃ i : Fin 10, i.val + 5 ≤ 10 ∧
      ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ R} : Finset (Finset (Fin 10))) =
      univ.image fun i : Fin 6 ↦ ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10)) := by
    ext R
    rw [mem_filter, red_run_iff]
    simp
  refine Eq.trans ?_ (sum_image (s := univ) (g := fun i : Fin 6 ↦
    ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10)))
    (f := fun R ↦ #{B ∈ powersetCard 2 univ | Disjoint R B ∧ Q B}) (fun i _ j _ h ↦ hinj h))
  rw [← himage, sum_filter]
  refine sum_congr rfl fun R _ ↦ ?_
  split_ifs with h
  · refine congrArg card (filter_congr fun B _ ↦ ?_)
    exact ⟨fun h' ↦ ⟨h'.1, h'.2.2⟩, fun h' ↦ ⟨h'.1, h, h'.2⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun B _ hB ↦ h hB.2.1
/-- 青玉の位置の条件 Q で決まる位置の組の数：青玉の位置 B のそれぞれに，赤玉の位置が 56 通り。 -/
theorem card_pairs_blue (Q : Finset (Fin 10) → Prop) [DecidablePred Q] :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧ (True ∧ Q p.2)} =
      #{B ∈ powersetCard 2 univ | Q B} * 56 := by
  rw [card_pairs_eq_sum_blue, card_eq_sum_ones, sum_mul, one_mul, sum_filter]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [mem_powersetCard] at hB
  split_ifs with h
  · rw [← card_red_of_blue hB.2]
    refine congrArg card (filter_congr fun R _ ↦ ?_)
    exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', trivial, h⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun R _ hR ↦ h hR.2.2

/-- 両端が赤玉となる位置の組のうち，青玉の位置の条件 Q を満たすものの数：両端でない青玉の位置 B
のそれぞれに，赤玉の位置が 20 通り。 -/
theorem card_pairs_ends (Q : Finset (Fin 10) → Prop) [DecidablePred Q] :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ |
      Disjoint p.1 p.2 ∧ ((0 ∈ p.1 ∧ 9 ∈ p.1) ∧ Q p.2)} =
      #{B ∈ powersetCard 2 univ | (0 ∉ B ∧ 9 ∉ B) ∧ Q B} * 20 := by
  rw [card_pairs_eq_sum_blue, card_eq_sum_ones, sum_mul, one_mul, sum_filter]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [mem_powersetCard] at hB
  split_ifs with h
  · rw [← card_red_ends_of_blue hB.2 h.1.1 h.1.2]
    refine congrArg card (filter_congr fun R _ ↦ ?_)
    exact ⟨fun h' ↦ ⟨h'.1, h'.2.1⟩, fun h' ↦ ⟨h'.1, h'.2, h.2⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro R _ ⟨hd, ⟨h0, h9⟩, hQ⟩
    exact h ⟨⟨fun h0' ↦ disjoint_left.1 hd h0 h0', fun h9' ↦ disjoint_left.1 hd h9 h9'⟩, hQ⟩

/-- 赤玉が連続して 5 個並ぶ位置の組は 6 ・ 10 = 60 通り：赤玉の 5 か所の選び方 6 通りのそれぞれに，
青玉の位置が ₅C₂ = 10 通り（5 個の赤玉をひとまとめにした 1 個と白玉 3 個，青玉 2 個の並べ方
6!/(3! 2!) = 60 通りに当たる）。 -/
theorem card_pairs_red_run_true :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((∃ i : Fin 10, i.val + 5 ≤ 10 ∧
        ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ p.1) ∧ True)} = 60 := by
  rw [card_pairs_red_run (fun _ ↦ True),
    sum_congr rfl fun i _ ↦ card_blue_of_red (card_block i)]
  rfl

/-- 隣り合う青玉の位置は 9 通り：i 番目と i + 1 番目（i = 0, 1, …, 8）。 -/
theorem card_blue_adjacent :
    #{B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 
      ¬∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 9 := by
  decide

/-- 隣り合わない青玉の位置は，₁₀C₂ = 45 通りから隣り合う 9 通りを除いた 36 通り。 -/
theorem card_blue_apart :
    #{B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 36 := by
  have h := card_filter_add_card_filter_not (s := powersetCard 2 (univ : Finset (Fin 10)))
    fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)
  rw [card_blue_adjacent, card_powersetCard, card_univ, Fintype.card_fin] at h
  exact Nat.add_right_cancel (h.trans (show _ = 36 + 9 from rfl))

/-- 青玉が隣り合わない位置の組は (45 - 9) ・ 56 = 2520 - 504 = 2016 通り：全体 45 ・ 56 = 2520 通り
から，青玉が隣り合う 9 ・ 56 = 504 通り（青玉 2 個をひとまとめにした 1 個と赤玉 5 個，白玉 3 個の
並べ方 9!/(5! 3!) 通りに当たる）を除く。 -/
theorem card_pairs_blue_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      (True ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} = 2016 := by
  rw [card_pairs_blue fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B), card_blue_apart]

/-- 両端でない青玉の位置は 28 通り：両端を除く 8 か所から 2 か所を選ぶ ₈C₂ 通り。 -/
theorem card_blue_inner :
    #{B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 0 ∉ B ∧ 9 ∉ B} = 28 := by
  decide

/-- 両端でなく，隣り合う青玉の位置は 7 通り：i 番目と i + 1 番目（i = 1, 2, …, 7）。 -/
theorem card_blue_inner_adjacent :
    #{B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 
      (0 ∉ B ∧ 9 ∉ B) ∧ ¬∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 7 := by
  decide

/-- 両端でなく，隣り合わない青玉の位置は，28 通りから隣り合う 7 通りを除いた 21 通り。 -/
theorem card_blue_inner_apart :
    #{B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 
      (0 ∉ B ∧ 9 ∉ B) ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 21 := by
  have h := card_filter_add_card_filter_not
    (s := ({B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 0 ∉ B ∧ 9 ∉ B} : Finset _))
    fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)
  rw [filter_filter, filter_filter, card_blue_inner_adjacent, card_blue_inner] at h
  exact Nat.add_right_cancel (h.trans (show _ = 21 + 7 from rfl))

/-- 赤玉が両端にあり，青玉が隣り合わない位置の組は (28 - 7) ・ 20 = 560 - 140 = 420 通り：
赤玉が両端にある 28 ・ 20 = 560 通り（両端の赤玉を除く赤玉 3 個，白玉 3 個，青玉 2 個の並べ方
8!/(3! 3! 2!) 通りに当たる）から，青玉が隣り合う 7 ・ 20 = 140 通り（さらに青玉 2 個をひとまとめ
にした並べ方 7!/(3! 3!) 通りに当たる）を除く。 -/
theorem card_pairs_ends_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((0 ∈ p.1 ∧ 9 ∈ p.1) ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} =
      420 := by
  rw [card_pairs_ends fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B),
    card_blue_inner_apart]

/-- 赤玉が i 番目から i + 4 番目まで（i = 0, 1, …, 5）にあるとき，残りの 5 か所のうち隣り合う
2 か所は順に 4，3，3，3，3，4 通りで，合わせて 20 通り（5 個の赤玉，2 個の青玉をそれぞれ
ひとまとめにした 2 個と白玉 3 個の並べ方 5!/3! = 20 通りに当たる）。 -/
theorem card_blue_adjacent_of_block :
    ∑ i : Fin 6, #{B ∈ powersetCard 2
      ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10))ᶜ | 
        ¬∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 20 := by
  decide

/-- 赤玉が i 番目から i + 4 番目まで（i = 0, 1, …, 5）にあるとき，残りの 5 か所から隣り合わない
2 か所を選ぶ方法は，合わせて 6 ・ ₅C₂ - 20 = 60 - 20 = 40 通り。 -/
theorem card_blue_apart_of_block :
    ∑ i : Fin 6, #{B ∈ powersetCard 2
      ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10))ᶜ | 
        ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 40 := by
  have h : ∑ i : Fin 6, (#{B ∈ powersetCard 2
      ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10))ᶜ | 
        ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} +
      #{B ∈ powersetCard 2
      ({j | i.val ≤ j.val ∧ j.val < i.val + 5} : Finset (Fin 10))ᶜ | 
        ¬∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)}) = 60 := by
    rw [sum_congr rfl fun i _ ↦ card_filter_add_card_filter_not
      (fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))]
    rw [sum_congr rfl fun i _ ↦ by rw [card_powersetCard, card_compl, card_block]]
    rfl
  rw [sum_add_distrib, card_blue_adjacent_of_block] at h
  exact Nat.add_right_cancel (h.trans (show _ = 40 + 20 from rfl))

/-- 赤玉が連続して 5 個並び，青玉が隣り合わない位置の組は 60 - 20 = 40 通り。 -/
theorem card_pairs_red_run_blue_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((∃ i : Fin 10, i.val + 5 ≤ 10 ∧
        ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ p.1) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} = 40 := by
  rw [card_pairs_red_run fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)]
  simp only [filter_blue_of_red]
  exact card_blue_apart_of_block

/-- (1) 赤玉が連続して 5 個並ぶ確率は 1/42。 -/
theorem part1 : prob RedRun = 1 / 42 := by
  rw [prob_eq RedRun (fun R _ ↦ (∃ i : Fin 10, i.val + 5 ≤ 10 ∧
      ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ R) ∧ True)
    fun σ ↦ by simp [RedRun]]
  beta_reduce
  rw [card_pairs_red_run_true]
  norm_num

/-- (2) 赤玉が両端にあり，かつ青玉が隣り合わない確率は 1/6。 -/
theorem part2 : prob (fun σ ↦ RedEnds σ ∧ BlueApart σ) = 1 / 6 := by
  rw [prob_eq _ (fun R B ↦ (0 ∈ R ∧ 9 ∈ R) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [RedEnds, BlueApart]]
  beta_reduce
  rw [card_pairs_ends_apart]
  norm_num

/-- (3) 青玉が隣り合わないという条件のもとで，赤玉が連続して 5 個並ぶ条件付き確率は 5/252。 -/
theorem part3 : condProb = 5 / 252 := by
  unfold condProb
  rw [prob_eq _ (fun R B ↦ (∃ i : Fin 10, i.val + 5 ≤ 10 ∧
      ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ R) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [RedRun, BlueApart, and_comm],
    prob_eq BlueApart (fun _ B ↦ True ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [BlueApart]]
  beta_reduce
  rw [card_pairs_red_run_blue_apart, card_pairs_blue_apart]
  norm_num

namespace Alt.Direct

/-! ### 別解：青玉が隣り合わない場合を直接数える

青玉の位置のうち隣り合わないものを直接数え（余事象を使わない），そのそれぞれに赤玉の位置を数える。
(3) の分母は，赤玉・白玉の 8 個を並べて，その間と両端の 9 か所から 2 か所を選んで青玉を入れる
₈C₅ ・ ₉C₂ = 56 ・ 36 = 2016 通りと同じ数え方になる。 -/

/-- 隣り合わない青玉の位置を直接数えると 36 通り。 -/
theorem card_blue_apart :
    #{B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 36 := by
  decide

/-- 両端でなく，隣り合わない青玉の位置を直接数えると 21 通り。 -/
theorem card_blue_inner_apart :
    #{B ∈ powersetCard 2 (univ : Finset (Fin 10)) | 
      (0 ∉ B ∧ 9 ∉ B) ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)} = 21 := by
  decide

/-- 青玉が隣り合わない位置の組は 36 ・ 56 = 2016 通り。 -/
theorem card_pairs_blue_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      (True ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} = 2016 := by
  rw [card_pairs_blue fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B), card_blue_apart]

/-- 赤玉が両端にあり，青玉が隣り合わない位置の組は 21 ・ 20 = 420 通り。 -/
theorem card_pairs_ends_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((0 ∈ p.1 ∧ 9 ∈ p.1) ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} =
      420 := by
  rw [card_pairs_ends fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B),
    card_blue_inner_apart]

/-- 赤玉が連続して 5 個並び，青玉が隣り合わない位置の組は 40 通り：赤玉の 5 か所が i 番目から
i + 4 番目まで（i = 0, 1, …, 5）のとき，残りの 5 か所から隣り合わない 2 か所を選ぶ方法を直接
数えると，順に 6，7，7，7，7，6 通り。 -/
theorem card_pairs_red_run_blue_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((∃ i : Fin 10, i.val + 5 ≤ 10 ∧
        ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ p.1) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} = 40 := by
  rw [card_pairs_red_run fun B ↦ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)]
  simp only [filter_blue_of_red]
  decide

/-- (2) 別解（直接数える）：赤玉が両端にあり，かつ青玉が隣り合わない確率は 1/6。 -/
theorem part2 : prob (fun σ ↦ RedEnds σ ∧ BlueApart σ) = 1 / 6 := by
  rw [prob_eq _ (fun R B ↦ (0 ∈ R ∧ 9 ∈ R) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [RedEnds, BlueApart]]
  beta_reduce
  rw [card_pairs_ends_apart]
  norm_num

/-- (3) 別解（直接数える）：青玉が隣り合わないという条件のもとで，赤玉が連続して 5 個並ぶ条件付き
確率は 5/252。 -/
theorem part3 : condProb = 5 / 252 := by
  unfold condProb
  rw [prob_eq _ (fun R B ↦ (∃ i : Fin 10, i.val + 5 ≤ 10 ∧
      ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ R) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [RedRun, BlueApart, and_comm],
    prob_eq BlueApart (fun _ B ↦ True ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [BlueApart]]
  beta_reduce
  rw [card_pairs_red_run_blue_apart, card_pairs_blue_apart]
  norm_num

end Alt.Direct

namespace Alt.Gaps

/-! ### 別解：青玉をすき間に入れる

赤玉 5 個と白玉 3 個の 8 個を先に並べ（赤玉の位置の集合 S ⊆ {0, …, 7}），その間と両端の 9 か所の
すき間（左から 0, 1, …, 8 番目。g 番目は左に g 個の玉があるすき間）から異なる 2 か所 g₁ < g₂ を選んで
青玉を 1 個ずつ入れる。 -/

/-- すき間 g₁ < g₂ に青玉を入れたとき，8 個の並びで左から j 番目の玉が 10 個の並びで来る位置：
左にある青玉の個数だけ右にずれる。 -/
def place (g : Fin 9 × Fin 9) (j : Fin 8) : Fin 10 :=
  ⟨j.val + (if g.1.val ≤ j.val then 1 else 0) + (if g.2.val ≤ j.val then 1 else 0), by
    split_ifs <;> omega⟩

/-- 8 個の玉の順序は，青玉を入れても変わらない。 -/
theorem place_strictMono (g : Fin 9 × Fin 9) : StrictMono (place g) := by
  intro i j h
  rw [Fin.lt_def] at h ⊢
  simp only [place]
  split_ifs <;> omega

/-- 入れた青玉の位置：g₁ 番目と g₂ + 1 番目（右の青玉は左の青玉の分だけ右にずれる）。 -/
def blue (g : Fin 9 × Fin 9) : Finset (Fin 10) := {g.1.castSucc, g.2.succ}

/-- g₁ < g₂ のとき，青玉のない位置は，8 個の玉が来る位置である。 -/
theorem notMem_blue_iff {g : Fin 9 × Fin 9} (hg : g.1 < g.2) (x : Fin 10) :
    x ∉ blue g ↔ ∃ j, place g j = x := by
  rw [Fin.lt_def] at hg
  simp only [blue, mem_insert, mem_singleton, not_or, Fin.ext_iff, place, Fin.val_castSucc,
    Fin.val_succ]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases lt_or_gt_of_ne h₁ with h | h
    · exact ⟨⟨x.val, by omega⟩, by simp only; split_ifs <;> omega⟩
    rcases lt_or_gt_of_ne h₂ with h' | h'
    · exact ⟨⟨x.val - 1, by omega⟩, by simp only; split_ifs <;> omega⟩
    · exact ⟨⟨x.val - 2, by omega⟩, by simp only; split_ifs <;> omega⟩
  · rintro ⟨j, hj⟩
    split_ifs at hj <;> omega

/-- 隣り合わない青玉の位置 2 か所は，すき間 g₁ < g₂ をただ 1 通りに選んで青玉を入れた位置である。 -/
theorem exists_gaps {B : Finset (Fin 10)} (hB : #B = 2)
    (h : ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B)) :
    ∃ g : Fin 9 × Fin 9, g.1 < g.2 ∧ blue g = B := by
  obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ B = {a, b} := by
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.1 hB
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, rfl⟩
    · exact ⟨b, a, h, pair_comm a b⟩
  have hne : b.val ≠ a.val + 1 := fun e ↦ h a b e (by simp)
  rw [Fin.lt_def] at hab
  refine ⟨(⟨a.val, by omega⟩, ⟨b.val - 1, by omega⟩), by rw [Fin.lt_def]; simp only; omega, ?_⟩
  have h₂ : (⟨b.val - 1, by omega⟩ : Fin 9).succ = b := by
    ext
    simp only [Fin.val_succ]
    omega
  rw [blue, h₂]
  rfl

-- 具体的な有限集合への所属を仮定にとると，このリンターがその集合を計算しようとして止まる。
set_option linter.constructorNameAsVariable false in
/-- 青玉が隣り合わない並べ方と，赤玉・白玉 8 個の並べ方 S とすき間 g₁ < g₂ の選び方の組とが 1 対 1 に
対応する。赤玉の位置の条件 Q が付くときも，対応する組の数を数えればよい。 -/
theorem card_pairs_eq_gaps (Q : Finset (Fin 10) → Prop) [DecidablePred Q] :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      (Q p.1 ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} =
      #{q ∈ powersetCard 5 (univ : Finset (Fin 8)) ×ˢ (univ : Finset (Fin 9 × Fin 9)) |
        q.2.1 < q.2.2 ∧ Q (q.1.image (place q.2))} := by
  symm
  refine card_bij (fun q _ ↦ (q.1.image (place q.2), blue q.2)) ?_ ?_ ?_
  · rintro ⟨S, g⟩ hq
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_univ,
      and_true] at hq ⊢
    obtain ⟨hS, hg, hQ⟩ := hq
    refine ⟨⟨?_, ?_⟩, ?_, hQ, ?_⟩
    · rw [card_image_of_injective _ (place_strictMono g).injective, hS]
    · rw [blue, card_pair]
      rw [Fin.lt_def] at hg
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    · rw [disjoint_left]
      intro x hx
      obtain ⟨j, -, hj⟩ := mem_image.1 hx
      exact (notMem_blue_iff hg x).2 ⟨j, hj⟩
    · rw [Fin.lt_def] at hg
      rintro i j hij
      simp only [blue, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
  · rintro ⟨S, g⟩ hq ⟨S', g'⟩ hq' h
    simp only [mem_filter] at hq hq'
    have hg := hq.2.1
    have hg' := hq'.2.1
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have he : g = g' := by
      have m₁ : g.1.castSucc ∈ blue g' := h₂ ▸ by simp [blue]
      have m₂ : g.2.succ ∈ blue g' := h₂ ▸ by simp [blue]
      rw [Fin.lt_def] at hg hg'
      simp only [blue, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ] at m₁ m₂
      ext <;> omega
    subst he
    rw [image_injective (place_strictMono g).injective h₁]
  · rintro ⟨R, B⟩ hp
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at hp
    obtain ⟨⟨hR, hB⟩, hRB, hQ, hadj⟩ := hp
    obtain ⟨g, hg, rfl⟩ := exists_gaps hB hadj
    have himage : ({j | place g j ∈ R} : Finset (Fin 8)).image (place g) = R := by
      ext x
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hx
        obtain ⟨j, rfl⟩ := (notMem_blue_iff hg x).1 (disjoint_left.1 hRB hx)
        exact ⟨j, hx, rfl⟩
    refine ⟨(({j | place g j ∈ R} : Finset (Fin 8)), g), ?_, by rw [himage]⟩
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_univ, and_true]
    refine ⟨?_, hg, himage.symm ▸ hQ⟩
    rw [← hR, ← himage, card_image_of_injective _ (place_strictMono g).injective, himage]

/-- 使えるすき間が T のとき，異なる 2 か所 g₁ < g₂ の選び方は |T|C₂ 通り。 -/
theorem card_gaps (T : Finset (Fin 9)) :
    #{g : Fin 9 × Fin 9 | g.1 < g.2 ∧ (g.1 ∈ T ∧ g.2 ∈ T)} = (#T).choose 2 := by
  rw [← card_powersetCard]
  refine card_bij (fun g _ ↦ {g.1, g.2}) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hg
    simp only [mem_filter, mem_univ, true_and] at hg
    rw [mem_powersetCard, insert_subset_iff, singleton_subset_iff]
    exact ⟨hg.2, card_pair hg.1.ne⟩
  · rintro ⟨a, b⟩ hg ⟨a', b'⟩ hg' h
    simp only [mem_filter, mem_univ, true_and] at hg hg'
    have ha : a ∈ ({a', b'} : Finset (Fin 9)) := h ▸ by simp
    have hb : b ∈ ({a', b'} : Finset (Fin 9)) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at ha hb
    have h₁ := hg.1
    have h₂ := hg'.1
    rw [Prod.mk.injEq]
    omega
  · intro B hB
    rw [mem_powersetCard] at hB
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.1 hB.2
    rw [insert_subset_iff, singleton_subset_iff] at hB
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(a, b), by simp [h, hB.1], rfl⟩
    · exact ⟨(b, a), by simp [h, hB.1], pair_comm b a⟩

/-- 両端が赤玉となる赤玉・白玉 8 個の並べ方は，白玉 3 個の位置を両端を除く 6 か所から選ぶ
₆C₃ = 20 通り。 -/
theorem card_red_ends :
    #{S ∈ powersetCard 5 (univ : Finset (Fin 8)) | 0 ∈ S ∧ 7 ∈ S} = 20 := by
  have h : #(powersetCard 3 ({0, 7}ᶜ : Finset (Fin 8))) = 20 := by
    rw [card_powersetCard, card_compl]
    rfl
  rw [← h]
  refine card_nbij' compl compl ?_ ?_ (fun _ _ ↦ compl_compl _) (fun _ _ ↦ compl_compl _)
  · intro S hS
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq,
      mem_coe] at hS ⊢
    rw [compl_subset_compl, insert_subset_iff, singleton_subset_iff, card_compl, hS.1]
    exact ⟨hS.2, rfl⟩
  · intro W hW
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq,
      mem_coe] at hW ⊢
    rw [subset_compl_comm, insert_subset_iff, singleton_subset_iff] at hW
    rw [card_compl, hW.2]
    exact ⟨rfl, hW.1⟩

/-- g₁ < g₂ のとき，青玉を入れた後の両端が赤玉 ⟺ 8 個の並びの両端が赤玉で，青玉を両端のすき間に
入れない。 -/
theorem ends_iff {S : Finset (Fin 8)} {g : Fin 9 × Fin 9} (hg : g.1 < g.2) :
    (0 ∈ S.image (place g) ∧ 9 ∈ S.image (place g)) ↔
      (0 ∈ S ∧ 7 ∈ S) ∧ (g.1 ∈ ({0, 8}ᶜ : Finset (Fin 9)) ∧ g.2 ∈ ({0, 8}ᶜ : Finset (Fin 9))) := by
  rw [Fin.lt_def] at hg
  simp only [mem_image, mem_compl, mem_insert, mem_singleton, not_or, Fin.ext_iff, place]
  constructor
  · rintro ⟨⟨i, hi, hi'⟩, j, hj, hj'⟩
    have h₀ : i = 0 := by ext; simp at hi' ⊢; omega
    have h₇ : j = 7 := by ext; simp at hj' ⊢; split_ifs at hj' <;> omega
    subst h₀ h₇
    refine ⟨⟨hi, hj⟩, ?_⟩
    simp at hi' hj' ⊢
    split_ifs at hj' <;> omega
  · rintro ⟨⟨h₀, h₇⟩, h⟩
    simp at h
    refine ⟨⟨0, h₀, ?_⟩, 7, h₇, ?_⟩
    · simp
      omega
    · simp
      split_ifs <;> omega

/-- 赤玉が両端にあり，青玉が隣り合わない並べ方は ₆C₃ ・ ₇C₂ = 20 ・ 21 = 420 通り。 -/
theorem card_pairs_ends_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((0 ∈ p.1 ∧ 9 ∈ p.1) ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} =
      420 := by
  rw [card_pairs_eq_gaps fun R ↦ 0 ∈ R ∧ 9 ∈ R]
  have h : ({q ∈ powersetCard 5 (univ : Finset (Fin 8)) ×ˢ (univ : Finset (Fin 9 × Fin 9)) |
      q.2.1 < q.2.2 ∧ (0 ∈ q.1.image (place q.2) ∧ 9 ∈ q.1.image (place q.2))} : Finset _) =
      {S ∈ powersetCard 5 (univ : Finset (Fin 8)) | 0 ∈ S ∧ 7 ∈ S} ×ˢ
        ({g | g.1 < g.2 ∧ (g.1 ∈ ({0, 8}ᶜ : Finset (Fin 9)) ∧ g.2 ∈ ({0, 8}ᶜ : Finset (Fin 9)))} :
          Finset (Fin 9 × Fin 9)) := by
    ext ⟨S, g⟩
    simp only [mem_filter, mem_product, mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hS, hg, h⟩
      have := (ends_iff hg).1 h
      exact ⟨⟨hS, this.1⟩, hg, this.2⟩
    · rintro ⟨⟨hS, h⟩, hg, h'⟩
      exact ⟨hS, hg, (ends_iff hg).2 ⟨h, h'⟩⟩
  rw [h, card_product, card_red_ends, card_gaps]
  rfl

/-- 青玉が隣り合わない並べ方は ₈C₅ ・ ₉C₂ = 56 ・ 36 = 2016 通り。 -/
theorem card_pairs_blue_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      (True ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} = 2016 := by
  rw [card_pairs_eq_gaps fun _ ↦ True]
  have h : ({q ∈ powersetCard 5 (univ : Finset (Fin 8)) ×ˢ (univ : Finset (Fin 9 × Fin 9)) |
      q.2.1 < q.2.2 ∧ True} : Finset _) =
      powersetCard 5 (univ : Finset (Fin 8)) ×ˢ
        ({g | g.1 < g.2 ∧ (g.1 ∈ (univ : Finset (Fin 9)) ∧ g.2 ∈ (univ : Finset (Fin 9)))} :
          Finset (Fin 9 × Fin 9)) := by
    ext ⟨S, g⟩
    simp only [mem_filter, mem_product, mem_univ, and_true, true_and]
  rw [h, card_product, card_powersetCard, card_gaps]
  rfl

/-- 赤玉 5 個のかたまりの左に白玉が k 個（k = 0, 1, 2, 3）あるときの，赤玉・白玉 8 個の並びでの赤玉の
位置 k, …, k + 4。 -/
def block (k : Fin 4) : Finset (Fin 8) := {j | k.val ≤ j.val ∧ j.val < k.val + 5}

/-- 赤玉のかたまりを切らないすき間：かたまりの中の 4 か所 k + 1, …, k + 4 番目を除いたもの。 -/
def outer (k : Fin 4) : Finset (Fin 9) := {g | ¬(k.val < g.val ∧ g.val < k.val + 5)}

/-- 青玉を入れた後に赤玉が連続して 5 個並ぶ ⟺ 8 個の並びで赤玉が 1 かたまりになっていて，その中の
すき間に青玉を入れない。 -/
theorem red_run_iff {S : Finset (Fin 8)} (hS : #S = 5) (g : Fin 9 × Fin 9) :
    (∃ i : Fin 10, i.val + 5 ≤ 10 ∧ ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 →
      j ∈ S.image (place g)) ↔
      ∃ k : Fin 4, S = block k ∧ (g.1 ∈ outer k ∧ g.2 ∈ outer k) := by
  constructor
  · rintro ⟨i, hi, h⟩
    -- 10 個の並びの i + n 番目（n = 0, …, 4）に来る赤玉は，8 個の並びでも連続している
    have h' (n : ℕ) (hn : n < 5) : ∃ j ∈ S, (place g j).val = i.val + n := by
      obtain ⟨j, hj, he⟩ := mem_image.1 (h ⟨i.val + n, by omega⟩ (by simp) (by simpa using hn))
      exact ⟨j, hj, by rw [he]⟩
    obtain ⟨j₀, m₀, h₀⟩ := h' 0 (by norm_num)
    obtain ⟨j₁, m₁, h₁⟩ := h' 1 (by norm_num)
    obtain ⟨j₂, m₂, h₂⟩ := h' 2 (by norm_num)
    obtain ⟨j₃, m₃, h₃⟩ := h' 3 (by norm_num)
    obtain ⟨j₄, m₄, h₄⟩ := h' 4 (by norm_num)
    have l₁ : j₀ < j₁ := (place_strictMono g).lt_iff_lt.1 (by rw [Fin.lt_def]; omega)
    have l₂ : j₁ < j₂ := (place_strictMono g).lt_iff_lt.1 (by rw [Fin.lt_def]; omega)
    have l₃ : j₂ < j₃ := (place_strictMono g).lt_iff_lt.1 (by rw [Fin.lt_def]; omega)
    have l₄ : j₃ < j₄ := (place_strictMono g).lt_iff_lt.1 (by rw [Fin.lt_def]; omega)
    rw [Fin.lt_def] at l₁ l₂ l₃ l₄
    simp only [place] at h₀ h₄
    have hj₄ : j₄.val = j₀.val + 4 ∧ (g.1.val ≤ j₀.val ∨ j₄.val < g.1.val) ∧
        (g.2.val ≤ j₀.val ∨ j₄.val < g.2.val) := by
      split_ifs at h₀ h₄ <;> omega
    refine ⟨⟨j₀.val, by omega⟩, (eq_of_subset_of_card_le ?_ ?_).symm, ?_⟩
    · intro j hj
      simp only [block, mem_filter, mem_univ, true_and] at hj
      obtain rfl | rfl | rfl | rfl | rfl : j = j₀ ∨ j = j₁ ∨ j = j₂ ∨ j = j₃ ∨ j = j₄ := by
        simp only [Fin.ext_iff]
        omega
      all_goals assumption
    · rw [hS]
      have hcard : ∀ k, #(block k) = 5 := by decide
      rw [hcard]
    · simp only [outer, mem_filter, mem_univ, true_and]
      omega
  · rintro ⟨k, rfl, h₁, h₂⟩
    simp only [outer, mem_filter, mem_univ, true_and] at h₁ h₂
    refine ⟨place g ⟨k.val, by omega⟩, ?_, fun j hj hj' ↦ ?_⟩
    · simp only [place]
      split_ifs <;> omega
    · refine mem_image.2 ⟨⟨k.val + (j.val - (place g ⟨k.val, by omega⟩).val), by omega⟩, ?_, ?_⟩
      · simp only [block, mem_filter, mem_univ, true_and]
        omega
      · ext
        simp only [place] at hj hj' ⊢
        split_ifs at hj hj' ⊢ <;> omega

-- 具体的な有限集合への所属を仮定にとると，このリンターがその集合を計算しようとして止まる。
set_option linter.constructorNameAsVariable false in
/-- 赤玉が連続して 5 個並び，青玉が隣り合わない並べ方は 4 ・ ₅C₂ = 40 通り：赤玉 5 個のかたまりと白玉
3 個の並べ方が 4 通りで，そのそれぞれにすき間 5 か所から 2 か所を選ぶ。 -/
theorem card_pairs_red_run_blue_apart :
    #{p ∈ powersetCard 5 univ ×ˢ powersetCard 2 univ | Disjoint p.1 p.2 ∧
      ((∃ i : Fin 10, i.val + 5 ≤ 10 ∧
        ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ p.1) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ p.2 ∧ j ∈ p.2))} = 40 := by
  rw [card_pairs_eq_gaps fun R ↦ ∃ i : Fin 10, i.val + 5 ≤ 10 ∧
    ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ R]
  have hblock : ∀ k, #(block k) = 5 := by decide
  have hinj : Function.Injective block := by decide
  have houter : ∀ k, #(outer k) = 5 := by decide
  have h : #{q ∈ powersetCard 5 (univ : Finset (Fin 8)) ×ˢ (univ : Finset (Fin 9 × Fin 9)) |
      q.2.1 < q.2.2 ∧ ∃ i : Fin 10, i.val + 5 ≤ 10 ∧
        ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ q.1.image (place q.2)} =
      #((univ : Finset (Fin 4)).sigma fun k ↦ ({g | g.1 < g.2 ∧ (g.1 ∈ outer k ∧ g.2 ∈ outer k)} :
        Finset (Fin 9 × Fin 9))) := by
    symm
    refine card_bij (fun q _ ↦ (block q.1, q.2)) ?_ ?_ ?_
    · rintro ⟨k, g⟩ hq
      simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq
      simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_univ,
        and_true]
      exact ⟨hblock k, hq.1, (red_run_iff (hblock k) g).2 ⟨k, rfl, hq.2⟩⟩
    · rintro ⟨k, g⟩ - ⟨k', g'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, rfl⟩ := h
      obtain rfl := hinj h₁
      rfl
    · rintro ⟨S, g⟩ hq
      simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, mem_univ,
        and_true] at hq
      obtain ⟨hS, hg, hrun⟩ := hq
      obtain ⟨k, rfl, hk⟩ := (red_run_iff hS g).1 hrun
      exact ⟨⟨k, g⟩, by simp only [mem_sigma, mem_filter, mem_univ, true_and]; exact ⟨hg, hk⟩, rfl⟩
  rw [h, card_sigma,
    sum_congr rfl fun k _ ↦ (card_gaps (outer k)).trans (by rw [houter k]), sum_const]
  rfl

/-- (2) 別解（青玉をすき間に入れる）：赤玉が両端にあり，かつ青玉が隣り合わない確率は 1/6。 -/
theorem part2 : prob (fun σ ↦ RedEnds σ ∧ BlueApart σ) = 1 / 6 := by
  rw [prob_eq _ (fun R B ↦ (0 ∈ R ∧ 9 ∈ R) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [RedEnds, BlueApart]]
  beta_reduce
  rw [card_pairs_ends_apart]
  norm_num

/-- (3) 別解（青玉をすき間に入れる）：青玉が隣り合わないという条件のもとで，赤玉が連続して 5 個並ぶ
条件付き確率は 5/252。 -/
theorem part3 : condProb = 5 / 252 := by
  unfold condProb
  rw [prob_eq _ (fun R B ↦ (∃ i : Fin 10, i.val + 5 ≤ 10 ∧
      ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → j ∈ R) ∧
      ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [RedRun, BlueApart, and_comm],
    prob_eq BlueApart (fun _ B ↦ True ∧ ∀ i j : Fin 10, j.val = i.val + 1 → ¬(i ∈ B ∧ j ∈ B))
    fun σ ↦ by simp [BlueApart]]
  beta_reduce
  rw [card_pairs_red_run_blue_apart, card_pairs_blue_apart]
  norm_num

end Alt.Gaps

end NyushiMath.Kyushu.Y2026.LateScience.Problem03
