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

end NyushiMath.Kyushu.Y2026.LateScience.Problem03
