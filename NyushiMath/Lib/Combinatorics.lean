module

public import Mathlib

/-!
# 重複組合せ・同じものを含む順列・試行の列の数え上げ・独立な試行

受験数学で公式として使われる，または答案で暗黙に使われるが Mathlib に（その形では）ないもの。

- x₁ + x₂ + ⋯ + xₖ = n を満たす0以上の整数の組 (x₁, …, xₖ) の個数は ₙ₊ₖ₋₁Cₙ（= ₖHₙ）。
- x₁ + x₂ + ⋯ + xₖ = n を満たす正の整数の組の個数は ₙ₋₁Cₖ₋₁。
- x₁ + x₂ + ⋯ + xₖ ≤ n を満たす0以上の整数の組の個数は ₙ₊ₖCₙ。
- 有限個のものを，ある量の値ごとに分けて数えて足す（格子点を平面 z = k ごとに数えるなど）。
- 同じものを含む順列：各 a を k a 個ずつ（合計 n 個）1 列に並べる仕方は n! / ∏ (k a)! 通り。
  2 種類なら ₙCᵣ 通り。出現回数の組だけで決まる条件を満たす列の個数は，条件を満たす出現回数の組
  それぞれの並べ方の数の和。
- 試行の列の積の法則：n 回の独立な試行で各回の結果がそれぞれの条件を満たす確率（各回の確率の積の和）
  は，各回の条件を満たす確率の積（個数なら，各回の条件を満たす結果の数の積）。
- 等確率な結果を同数ずつの類にまとめた試行への言い換え：各回の結果を k 個ずつの類に分けると，類の列
  だけで決まる事象が起こる結果の列の個数は，その事象を満たす類の列の個数の kⁿ 倍。
- 反復試行：n 回の独立な試行で事象 A がちょうど k 回起こる確率は ₙCₖ pᵏ (1 - p)ⁿ⁻ᵏ（p は 1 回で
  A が起こる確率）。重み付きの和の形と，個数の形 ₙCₖ aᵏ bⁿ⁻ᵏ（a，b は A が起こる結果，起こらない
  結果の数）も置く。
- n + 1 回の試行の結果についての和は，最後（または最初）の 1 回の結果と，残りの n 回の結果に分けて足した
  もの（確率の漸化式を立てるときに使う）。一般の量の和の形のほか，条件を満たすものの確率（各回の確率の
  積の和）・個数の形を置く。結果の列をリストで書いたとき，最後の 1 回の結果をつないだ列は末尾に 1 つ
  付けたリストになること（1 回ずつの操作のくり返しで決まる量の漸化式を立てるときに使う）も置く。
- 重複組合せを整数の組 `ℤ × ℤ`・`ℤ × ℤ × ℤ` の点集合で数えた形：x + y + z = n の正の整数解は
  ₙ₋₁C₂ 個，0以上の整数解は ₙ₊₂C₂ 個（2変数なら n - 1 個，n + 1 個）。x + y + z ≤ n の0以上の
  整数解は ₙ₊₃C₃ 個（2変数なら ₙ₊₂C₂ 個）。
- 独立な試行の積の法則：標本空間 Ω₁ × Ω₂ で，Ω₁ だけで決まる事象と Ω₂ だけで決まる事象がともに
  起こる確率はそれぞれの確率の積。また，試行の列の i 回目の結果は，i 回目の結果によらない事象と
  独立（その事象が起こり i 回目の結果が条件 P を満たす列の個数の |α| 倍は，その事象が起こる列の個数と
  P を満たす結果の個数の積）。
- 余事象の確率：P(E でない) = 1 - P(E)。
- 和事象の確率（加法定理）：P(E または F) + P(E かつ F) = P(E) + P(F)。E と F が排反なら
  P(E または F) = P(E) + P(F)。

重複組合せについて，Mathlib には有限台関数の形 `Finset.card_finsuppAntidiag_nat_eq_choose`
だけがある。同じものを含む順列について，Mathlib には多項係数 `Nat.multinomial` と多項定理
`MvPolynomial.coeff_sum_X_pow_of_fintype` はあるが，並べ方の個数としての形はない。
試行の列の数え上げについて，Mathlib には列と (最後の結果, 最初の n 回の結果) の対応
`Fin.snocEquiv`・`Fin.consEquiv` と，条件が最初の n 回（残りの n 回）だけによる場合の
`Finset.card_snocEquiv_filter_piFinset` などはあるが，一般の条件での和（重み付きの和を含む）の形はない。
列をリストで書いた形は，最初の 1 回をつなぐ `List.ofFn_cons` はあるが，最後の 1 回をつなぐ `Fin.snoc`
の形はない。
反復試行について，Mathlib には二項分布 `ProbabilityTheory.binomial`（回数の分布として定義した測度）と，
和の積の展開 `Finset.prod_univ_sum` はあるが，結果の列の確率・個数の形はない。
独立な試行について，Mathlib には直積の個数 `Finset.card_product`・`Finset.filter_product` はあるが，
確率（個数の比）の形と，列の1回の結果についての形はない。余事象について，Mathlib には個数の形
`Finset.card_filter_add_card_filter_not` だけがあり，確率（個数の比）の形はない。和事象についても，
個数の形 `Finset.card_union_add_card_inter` だけがある。ファイバーごとに
数える `Finset.card_eq_sum_card_fiberwise` はあるが，各ファイバーの個数（類の列ごとの kⁿ，出現回数の
組ごとの多項係数）を与えた形と，点集合の個数 `Set.ncard` の形はない。
-/

@[expose] public section

namespace NyushiMath

open Finset

/-- 重複組合せ：x₁ + ⋯ + xₖ = n を満たす0以上の整数の組 (x₁, …, xₖ) の個数は ₙ₊ₖ₋₁Cₙ。 -/
theorem ncard_sum_eq (k n : ℕ) :
    {x : Fin k → ℕ | ∑ i, x i = n}.ncard = (n + k - 1).choose n := by
  have h : {x : Fin k → ℕ | ∑ i, x i = n} =
      Finsupp.equivFunOnFinite '' ↑((univ : Finset (Fin k)).finsuppAntidiag n) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_finsuppAntidiag, subset_univ,
      and_true]
    constructor
    · intro hx
      exact ⟨Finsupp.equivFunOnFinite.symm x, by simpa using hx, by simp⟩
    · rintro ⟨f, hf, rfl⟩
      simpa using hf
  rw [h, Set.ncard_image_of_injective _ Finsupp.equivFunOnFinite.injective, Set.ncard_coe_finset,
    card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin, add_comm]

/-- 重複組合せ（不等式の形）：x₁ + ⋯ + xₖ ≤ n を満たす0以上の整数の組 (x₁, …, xₖ) の個数は ₙ₊ₖCₙ。
余り xₖ₊₁ = n - (x₁ + ⋯ + xₖ) を加えると，x₁ + ⋯ + xₖ₊₁ = n の0以上の整数解と1対1に対応する。 -/
theorem ncard_sum_le (k n : ℕ) :
    {x : Fin k → ℕ | ∑ i, x i ≤ n}.ncard = (n + k).choose n := by
  have h : {x : Fin k → ℕ | ∑ i, x i ≤ n} = Fin.init '' {y : Fin (k + 1) → ℕ | ∑ i, y i = n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨Fin.snoc x (n - ∑ i, x i), ?_, Fin.init_snoc _ _⟩
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      omega
    · rintro ⟨y, hy, rfl⟩
      rw [Fin.sum_univ_castSucc] at hy
      simp only [Fin.init]
      omega
  rw [h, Set.InjOn.ncard_image fun y hy z hz hyz ↦ ?_, ncard_sum_eq]
  · rfl
  · simp only [Set.mem_ofPred_eq, Fin.sum_univ_castSucc] at hy hz
    have hi (i : Fin k) : y i.castSucc = z i.castSucc := congrFun hyz i
    simp only [hi] at hy
    exact funext (Fin.lastCases (by omega) hi)

/-- 重複組合せ（正の整数解）：k ≥ 1，n ≥ 1 のとき，x₁ + ⋯ + xₖ = n を満たす正の整数の組
(x₁, …, xₖ) の個数は ₙ₋₁Cₖ₋₁。 -/
theorem ncard_sum_eq_of_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    {x : Fin k → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n}.ncard = (n - 1).choose (k - 1) := by
  rcases lt_or_ge n k with hnk | hkn
  · -- n < k なら各 xᵢ ≥ 1 から和は k 以上で，解はない。
    have he : {x : Fin k → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hs
      have : ∑ _i : Fin k, 1 ≤ ∑ i, x i := sum_le_sum fun i _ ↦ hx i
      simp at this
      omega
    rw [he, Set.ncard_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · -- yᵢ = xᵢ - 1 とおくと y₁ + ⋯ + yₖ = n - k を満たす0以上の整数の組に対応する。
    have h : {x : Fin k → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i = n} =
        (fun y i ↦ y i + 1) '' {y : Fin k → ℕ | ∑ i, y i = n - k} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hx, hs⟩
        refine ⟨fun i ↦ x i - 1, ?_, funext fun i ↦ Nat.sub_add_cancel (hx i)⟩
        have : ∑ i, (x i - 1 + 1) = ∑ i, x i := sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hx i)
        rw [sum_add_distrib] at this
        simp at this
        change ∑ i, (x i - 1) = n - k
        omega
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun i ↦ Nat.le_add_left 1 (y i), ?_⟩
        rw [sum_add_distrib, hy]
        simp
        omega
    have hinj : Function.Injective (fun (y : Fin k → ℕ) i ↦ y i + 1) := fun y z h ↦
      funext fun i ↦ by simpa using congrFun h i
    rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq,
      show n - k + k - 1 = n - 1 by omega,
      Nat.choose_symm_of_eq_add (show n - 1 = (n - k) + (k - 1) by omega)]

/-- 同じものを含む順列：k a 個ずつの a（a ∈ α，k a の和が n）を 1 列に並べる仕方，すなわち
各 a の現れる回数が k a である s : Fin n → α は n! / ∏ (k a)! 通り（多項係数）。
（X a の和の n 乗を展開した各項 ∏ X (s i) の，単項式 ∏ X a ^ k a の係数を比べる。） -/
theorem card_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (k : α → ℕ)
    (hk : ∑ a, k a = n) :
    #{s : Fin n → α | ∀ a, #{i | s i = a} = k a} = Nat.multinomial univ k := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) (Finsupp.equivFunOnFinite.symm k) n
  have hd : ((Finsupp.equivFunOnFinite.symm k).sum fun _ m ↦ m) = n := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact hk
  rw [ite_eq_left hd, Finsupp.multinomial_eq_of_support_subset (subset_univ _),
    Finsupp.coe_equivFunOnFinite_symm] at h
  have hexp : (∑ a, MvPolynomial.X a : MvPolynomial α ℕ) ^ n =
      ∑ s : Fin n → α, MvPolynomial.monomial (∑ i, Finsupp.single (s i) 1) 1 := by
    rw [← Fin.prod_const, Fintype.prod_sum]
    congr 1
    ext1 s
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [hexp, MvPolynomial.coeff_sum] at h
  simp only [MvPolynomial.coeff_monomial, sum_boole, Nat.cast_id] at h
  rw [← h]
  congr 1
  ext s
  simp [Finsupp.ext_iff, Finsupp.single_apply, eq_comm]

/-- 同じものを含む順列（2 種類）：0 を r 個，1 を m 個（r + m = n）1 列に並べる仕方は ₙCᵣ 通り。
`card_eq_multinomial` で α = `Fin 2` の場合。 -/
theorem card_eq_choose (n r m : ℕ) (h : r + m = n) :
    #{s : Fin n → Fin 2 | #{i | s i = 0} = r ∧ #{i | s i = 1} = m} = n.choose r := by
  have hk : ∑ a, ![r, m] a = n := by simp [h]
  have hc := card_eq_multinomial n ![r, m] hk
  rw [show (univ : Finset (Fin 2)) = {0, 1} from rfl,
    Nat.binomial_eq_choose (f := ![r, m]) (by decide)] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h] at hc
  rw [← hc]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- 出現回数の組で場合分けして同じものを含む順列の数を足す：列 ω : Fin n → α の各値 a の出現回数の組
c（c a = #{i | ω i = a}）だけで決まる条件 F について，和が n の組 c のうち F を満たすものを C に
挙げ尽くせば，F を満たす列の個数は C の各組の並べ方 n! / ∏ (c a)! の和（`card_eq_multinomial`）。 -/
theorem card_eq_sum_multinomial {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (F : (α → ℕ) → Prop) [DecidablePred F] (C : Finset (α → ℕ))
    (hC : ∀ c : α → ℕ, ∑ a, c a = n → (F c ↔ c ∈ C)) (hC' : ∀ c ∈ C, ∑ a, c a = n) :
    #{ω : Fin n → α | F fun a ↦ #{i | ω i = a}} = ∑ c ∈ C, Nat.multinomial univ c := by
  -- 各値の出現回数の和は n。
  have hsum : ∀ ω : Fin n → α, ∑ a, #{i | ω i = a} = n := fun ω ↦ by
    rw [← card_eq_sum_card_fiberwise fun i _ ↦ mem_coe.2 (mem_univ (ω i)), card_univ,
      Fintype.card_fin]
  rw [card_eq_sum_card_fiberwise (f := fun ω a ↦ #{i | ω i = a}) (t := C)
    fun ω hω ↦ (hC _ (hsum ω)).1 (by simpa using hω)]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [filter_filter, ← card_eq_multinomial n c (hC' c hc)]
  refine congrArg card (filter_congr fun ω _ ↦ ?_)
  rw [← funext_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨h ▸ (hC c (hC' c hc)).2 hc, h⟩

/-- 試行の列の積の法則（重み付き）：n 回の試行の結果の列 ω : Fin n → α のうち，各回 i の結果が
条件 P i を満たすものについての，各回の結果の重み w（確率など）の積の和は，各回 i の条件を満たす結果の
重みの和の積。 -/
theorem sum_prod_forall {α K : Type*} [Fintype α] [CommSemiring K] {n : ℕ}
    (P : Fin n → α → Prop) [∀ i, DecidablePred (P i)] (w : α → K) :
    ∑ ω : Fin n → α with ∀ i, P i (ω i), ∏ i, w (ω i) = ∏ i, ∑ a with P i a, w a := by
  rw [prod_univ_sum]
  congr 1
  ext ω
  simp [Fintype.mem_piFinset]

/-- 試行の列の積の法則（個数）：n 回の試行の結果の列 ω : Fin n → α のうち，各回 i の
結果が条件 P i を満たすものの個数は，各回 i の条件を満たす結果の個数の積。
`sum_prod_forall` で w = 1 の場合。 -/
theorem card_forall {α : Type*} [Fintype α] {n : ℕ} (P : Fin n → α → Prop)
    [∀ i, DecidablePred (P i)] :
    #{ω : Fin n → α | ∀ i, P i (ω i)} = ∏ i, #{a | P i a} := by
  simpa using sum_prod_forall P fun _ ↦ (1 : ℕ)

/-- 等確率な結果を同数ずつの類にまとめた試行（類の列の個数）：各回の結果 a を類 g a に分け，どの類にも
k 個ずつの結果が属するとき，n 回の試行の結果の列 ω のうち，類の列 (g (ω 0), …, g (ω (n - 1))) が s と
なるものは kⁿ 個（`card_forall` で各回の条件が g a = s i の場合）。 -/
theorem card_comp_eq_pow {α β : Type*} [Fintype α] [DecidableEq β] {n k : ℕ} (g : α → β)
    (hg : ∀ b, #{a | g a = b} = k) (s : Fin n → β) :
    #{ω : Fin n → α | (fun i ↦ g (ω i)) = s} = k ^ n := by
  simp only [funext_iff]
  rw [card_forall fun i a ↦ g a = s i]
  simp [hg]

/-- 等確率な結果を同数ずつの類にまとめた試行への言い換え：各回の結果 a を類 g a に分け，どの類にも k 個
ずつの結果が属するとき（さいころの目を A，B，C の類に 2 個ずつ分けるなど），類の列だけで決まる事象 E
が起こる結果の列 ω の個数は，E を満たす類の列の個数の kⁿ 倍（各回に各類が等確率で起こる試行と
みなせる）。 -/
theorem card_comp_eq_mul_pow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {n k : ℕ}
    (g : α → β) (hg : ∀ b, #{a | g a = b} = k) (E : (Fin n → β) → Prop) [DecidablePred E] :
    #{ω : Fin n → α | E fun i ↦ g (ω i)} = #{s | E s} * k ^ n := by
  rw [card_eq_sum_card_fiberwise (f := fun ω i ↦ g (ω i)) (t := {s | E s})
    fun ω hω ↦ by simpa using hω]
  rw [sum_congr rfl fun s hs ↦ ?_, sum_const, smul_eq_mul]
  rw [filter_filter, ← card_comp_eq_pow g hg s]
  refine congrArg card (filter_congr fun ω _ ↦ ?_)
  simp only [mem_filter, mem_univ, true_and] at hs
  constructor
  · exact fun h ↦ h.2
  · rintro rfl
    exact ⟨hs, rfl⟩

/-- 反復試行で事象の起こる回を決めた列（重み付き，結果を R に制限）：n 回の試行の結果の列
ω : Fin n → α のうち，どの回の結果も R を満たし，事象 P が起こる回の集合がちょうど S であるものに
ついての，各回の結果の重み w の積の和は，(R かつ P である結果の重みの和)^|S| ×
(R かつ P でない結果の重みの和)^(n - |S|)。 -/
theorem sum_prod_forall_and_filter_eq {α K : Type*} [Fintype α] [CommSemiring K] {n : ℕ}
    (R P : α → Prop) [DecidablePred R] [DecidablePred P] (w : α → K) (S : Finset (Fin n)) :
    ∑ ω : Fin n → α with (∀ i, R (ω i)) ∧ ({i | P (ω i)} : Finset (Fin n)) = S, ∏ i, w (ω i) =
      (∑ a with R a ∧ P a, w a) ^ #S * (∑ a with R a ∧ ¬P a, w a) ^ (n - #S) := by
  -- S の回は R かつ P である結果，それ以外の回は R かつ P でない結果をとる列
  have h : ({ω | (∀ i, R (ω i)) ∧ ({i | P (ω i)} : Finset (Fin n)) = S} : Finset (Fin n → α)) =
      ({ω | ∀ i, R (ω i) ∧ (P (ω i) ↔ i ∈ S)} : Finset (Fin n → α)) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Finset.ext_iff, forall_and]
  rw [h, sum_prod_forall (fun i a ↦ R a ∧ (P a ↔ i ∈ S))]
  have h' (i : Fin n) : ∑ a with R a ∧ (P a ↔ i ∈ S), w a =
      if i ∈ S then ∑ a with R a ∧ P a, w a else ∑ a with R a ∧ ¬P a, w a := by
    by_cases hi : i ∈ S <;> simp [hi]
  rw [prod_congr rfl fun i _ ↦ h' i, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
    univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
    card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]

/-- 反復試行（重み付き，結果を R に制限）：n 回の試行の結果の列 ω : Fin n → α のうち，どの回の結果も
R を満たし，事象 P がちょうど k 回起こるものについての，各回の結果の重み w の積の和は
ₙCₖ (R かつ P である結果の重みの和)ᵏ (R かつ P でない結果の重みの和)ⁿ⁻ᵏ（P が起こる k 回の
選び方が ₙCₖ 通り）。 -/
theorem sum_prod_forall_and_card_eq {α K : Type*} [Fintype α] [CommSemiring K] {n : ℕ}
    (R P : α → Prop) [DecidablePred R] [DecidablePred P] (w : α → K) (k : ℕ) :
    ∑ ω : Fin n → α with (∀ i, R (ω i)) ∧ #{i | P (ω i)} = k, ∏ i, w (ω i) =
      n.choose k * (∑ a with R a ∧ P a, w a) ^ k * (∑ a with R a ∧ ¬P a, w a) ^ (n - k) := by
  -- P が起こる回の集合 S（k 個）で分ける
  rw [← sum_fiberwise_of_maps_to (g := fun ω : Fin n → α ↦ ({i | P (ω i)} : Finset (Fin n)))
    (t := powersetCard k univ)
    (fun ω hω ↦ mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hω).2.2⟩)]
  have h (S : Finset (Fin n)) (hS : S ∈ powersetCard k univ) :
      ∑ ω ∈ ({ω : Fin n → α | (∀ i, R (ω i)) ∧ #{i | P (ω i)} = k} : Finset _) with
        ({i | P (ω i)} : Finset (Fin n)) = S, ∏ i, w (ω i) =
        (∑ a with R a ∧ P a, w a) ^ k * (∑ a with R a ∧ ¬P a, w a) ^ (n - k) := by
    have hk := (mem_powersetCard.1 hS).2
    rw [filter_filter, ← hk, ← sum_prod_forall_and_filter_eq R P w S]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · rintro ⟨h, rfl⟩
      exact ⟨⟨h, rfl⟩, rfl⟩
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

/-- 反復試行（重み付き）：n 回の試行の結果の列 ω : Fin n → α のうち，事象 P がちょうど k 回起こる
ものについての，各回の結果の重み w の積の和は ₙCₖ (P である結果の重みの和)ᵏ
(P でない結果の重みの和)ⁿ⁻ᵏ。`sum_prod_forall_and_card_eq` で R が常に成り立つ場合。 -/
theorem sum_prod_card_filter_eq {α K : Type*} [Fintype α] [CommSemiring K] {n : ℕ}
    (P : α → Prop) [DecidablePred P] (w : α → K) (k : ℕ) :
    ∑ ω : Fin n → α with #{i | P (ω i)} = k, ∏ i, w (ω i) =
      n.choose k * (∑ a with P a, w a) ^ k * (∑ a with ¬P a, w a) ^ (n - k) := by
  simpa using sum_prod_forall_and_card_eq (fun _ ↦ True) P w k

/-- 反復試行の数え上げ：n 回の試行の結果の列 ω : Fin n → α のうち，事象 P がちょうど k 回起こる
ものの個数は ₙCₖ (P である結果の数)ᵏ (P でない結果の数)ⁿ⁻ᵏ。
`sum_prod_card_filter_eq` で w = 1 の場合。 -/
theorem card_card_filter_eq {α : Type*} [Fintype α] {n : ℕ} (P : α → Prop) [DecidablePred P]
    (k : ℕ) :
    #{ω : Fin n → α | #{i | P (ω i)} = k} =
      n.choose k * #{a | P a} ^ k * #{a | ¬P a} ^ (n - k) := by
  simpa using sum_prod_card_filter_eq P (fun _ ↦ (1 : ℕ)) k

/-- 反復試行の数え上げ（結果を R に制限）：n 回の試行の結果の列 ω : Fin n → α のうち，どの回の結果も
R を満たし，事象 P がちょうど k 回起こるものの個数は
ₙCₖ (R かつ P である結果の数)ᵏ (R かつ P でない結果の数)ⁿ⁻ᵏ。
`sum_prod_forall_and_card_eq` で w = 1 の場合。 -/
theorem card_forall_and_card_filter_eq {α : Type*} [Fintype α] {n : ℕ} (R P : α → Prop)
    [DecidablePred R] [DecidablePred P] (k : ℕ) :
    #{ω : Fin n → α | (∀ i, R (ω i)) ∧ #{i | P (ω i)} = k} =
      n.choose k * #{a | R a ∧ P a} ^ k * #{a | R a ∧ ¬P a} ^ (n - k) := by
  simpa using sum_prod_forall_and_card_eq R P (fun _ ↦ (1 : ℕ)) k

/-- 反復試行の確率：1 回ごとに確率 p で起こる事象が，n 回の独立な試行でちょうど k 回起こる確率は
ₙCₖ pᵏ (1 - p)ⁿ⁻ᵏ。各回に事象が起こるかどうかを ω i（起これば true）で表し，結果の列 ω の確率を
各回の確率の積で表す。`sum_prod_card_filter_eq` で α = `Bool`，P が「true である」の場合。 -/
theorem sum_prod_ite_card_eq {K : Type*} [CommRing K] {n : ℕ} (p : K) (k : ℕ) :
    ∑ ω : Fin n → Bool with #{i | ω i} = k, ∏ i, (if ω i then p else 1 - p) =
      n.choose k * p ^ k * (1 - p) ^ (n - k) := by
  have h := sum_prod_card_filter_eq (n := n) (fun b : Bool ↦ b = true)
    (fun b ↦ if b then p else 1 - p) k
  simpa [sum_filter, Fintype.sum_bool] using h

/-- 最後の 1 回の結果で分ける（一般の形）：n + 1 回の試行の結果 ω : Fin (n + 1) → α についての f の和は，
最初の n 回の結果 τ ごとの，τ のあとに最後の 1 回の結果 d を続けた列についての f の和を足したもの。袋の中身や
今の位置によって次の回の確率が変わる試行など，列の確率が各回の重みの積にならないときにも使える。 -/
theorem sum_univ_snoc {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → α) → M) :
    ∑ ω, f ω = ∑ τ : Fin n → α, ∑ d, f (Fin.snoc τ d) := by
  rw [← (Fin.snocEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- 最初の 1 回の結果で分ける（一般の形）：n + 1 回の試行の結果 ω : Fin (n + 1) → α についての f の和は，
最初の 1 回の結果 d ごとの，d のあとに残りの n 回の結果 τ を続けた列についての f の和を足したもの。 -/
theorem sum_univ_cons {α M : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → α) → M) :
    ∑ ω, f ω = ∑ d, ∑ τ : Fin n → α, f (Fin.cons d τ) := by
  rw [← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- 最後の 1 回の結果をつないだ列：n 回の結果の列 τ のあとに 1 回の結果 d を続けた n + 1 回の結果の列を
リストで書くと，τ のリストの末尾に d を付けたもの。 -/
theorem ofFn_snoc {α : Type*} {n : ℕ} (τ : Fin n → α) (d : α) :
    List.ofFn (Fin.snoc τ d : Fin (n + 1) → α) = List.ofFn τ ++ [d] := by
  simp only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

/-- 最後の 1 回の結果で分ける（結果をリストで受ける形）：n + 1 回の試行の結果のリスト l についての f の和は，
最初の n 回の結果のリストごとの，そのあとに最後の 1 回の結果 d を続けたリストについての f の和を足したもの。
`sum_univ_snoc` で f が結果のリストだけで決まる場合。 -/
theorem sum_ofFn_append {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ) (f : List α → M) :
    ∑ ω : Fin (n + 1) → α, f (List.ofFn ω) =
      ∑ τ : Fin n → α, ∑ d, f (List.ofFn τ ++ [d]) := by
  simp only [sum_univ_snoc, ofFn_snoc]

/-- 最後の 1 回の結果で場合分けする（重み付き）：n + 1 回の試行の結果 ω : Fin (n + 1) → α のうち
Q を満たすものについての，各回の結果の重み w（確率など）の積の和は，最後の 1 回の結果 d ごとの，
w d と，最初の n 回の結果 τ で τ のあとに d を続けた列が Q を満たすものについての重みの積の和との
積の和。`sum_univ_snoc` で f が重みの積（Q を満たさない列では 0）の場合。 -/
theorem sum_filter_prod_snoc {α K : Type*} [Fintype α] [CommSemiring K] {n : ℕ} (w : α → K)
    (Q : (Fin (n + 1) → α) → Prop) [DecidablePred Q] :
    ∑ ω with Q ω, ∏ i, w (ω i) =
      ∑ d, w d * ∑ τ : Fin n → α with Q (Fin.snoc τ d), ∏ i, w (τ i) := by
  simp only [sum_filter, mul_sum]
  rw [sum_univ_snoc, sum_comm]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun τ _ ↦ ?_
  simp [Fin.prod_univ_castSucc, mul_ite, mul_comm]

/-- 最初の 1 回の結果で場合分けする（重み付き）：n + 1 回の試行の結果 ω : Fin (n + 1) → α のうち
Q を満たすものについての，各回の結果の重み w（確率など）の積の和は，最初の 1 回の結果 d ごとの，
w d と，残りの n 回の結果 τ で d のあとに τ を続けた列が Q を満たすものについての重みの積の和との
積の和。`sum_univ_cons` で f が重みの積（Q を満たさない列では 0）の場合。 -/
theorem sum_filter_prod_cons {α K : Type*} [Fintype α] [CommSemiring K] {n : ℕ} (w : α → K)
    (Q : (Fin (n + 1) → α) → Prop) [DecidablePred Q] :
    ∑ ω with Q ω, ∏ i, w (ω i) =
      ∑ d, w d * ∑ τ : Fin n → α with Q (Fin.cons d τ), ∏ i, w (τ i) := by
  simp only [sum_filter, mul_sum]
  rw [sum_univ_cons]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun τ _ ↦ ?_
  simp [Fin.prod_univ_succ, mul_ite]

/-- 最後の 1 回の結果で場合分けして数える：n + 1 回の試行の結果 ω : Fin (n + 1) → α のうち
Q を満たすものの個数は，最後の 1 回の結果 d ごとの，最初の n 回の結果 τ で τ のあとに d を続けた列が
Q を満たすものの個数の和。`sum_filter_prod_snoc` で w = 1 の場合。 -/
theorem card_filter_snoc {α : Type*} [Fintype α] {n : ℕ} (Q : (Fin (n + 1) → α) → Prop)
    [DecidablePred Q] :
    #{ω : Fin (n + 1) → α | Q ω} = ∑ d : α, #{τ : Fin n → α | Q (Fin.snoc τ d)} := by
  simpa using sum_filter_prod_snoc (fun _ ↦ (1 : ℕ)) Q

/-- 最初の 1 回の結果で場合分けして数える：n + 1 回の試行の結果 ω : Fin (n + 1) → α のうち
Q を満たすものの個数は，最初の 1 回の結果 d ごとの，残りの n 回の結果 τ で d のあとに τ を続けた列が
Q を満たすものの個数の和。`sum_filter_prod_cons` で w = 1 の場合。 -/
theorem card_filter_cons {α : Type*} [Fintype α] {n : ℕ} (Q : (Fin (n + 1) → α) → Prop)
    [DecidablePred Q] :
    #{ω : Fin (n + 1) → α | Q ω} = ∑ d : α, #{τ : Fin n → α | Q (Fin.cons d τ)} := by
  simpa using sum_filter_prod_cons (fun _ ↦ (1 : ℕ)) Q

/-- 重複組合せ（3変数の正の整数解）：n ≥ 1 のとき，x + y + z = n を満たす正の整数の組 (x, y, z) の
個数は ₙ₋₁C₂。`ncard_sum_eq_of_pos` で k = 3 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_pos_triple_sum_eq {n : ℕ} (hn : 1 ≤ n) :
    {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n}.ncard =
      (n - 1).choose 2 := by
  have h : {(x, y, z) : ℤ × ℤ × ℤ | 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n} =
      (fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ))) ''
        {v | (∀ i, 1 ≤ v i) ∧ ∑ i, v i = n} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.forall_fin_succ,
      Fin.sum_univ_three]
    constructor
    · rintro ⟨hx, hy, hz, h⟩
      lift x to ℕ using hx.le
      lift y to ℕ using hy.le
      lift z to ℕ using hz.le
      refine ⟨![x, y, z], ?_⟩
      simp
      omega
    · rintro ⟨v, ⟨hv, h⟩, rfl, rfl, rfl⟩
      simp at hv
      omega
  have hinj : Function.Injective fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq_of_pos (by norm_num) hn]

/-- 重複組合せ（2変数の正の整数解）：n ≥ 1 のとき，x + y = n を満たす正の整数の組 (x, y) の個数は
n - 1。`ncard_sum_eq_of_pos` で k = 2 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_pos_pair_sum_eq {n : ℕ} (hn : 1 ≤ n) :
    {(x, y) : ℤ × ℤ | 0 < x ∧ 0 < y ∧ x + y = n}.ncard = n - 1 := by
  have h : {(x, y) : ℤ × ℤ | 0 < x ∧ 0 < y ∧ x + y = n} =
      (fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ))) ''
        {v | (∀ i, 1 ≤ v i) ∧ ∑ i, v i = n} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.forall_fin_succ,
      Fin.sum_univ_two]
    constructor
    · rintro ⟨hx, hy, h⟩
      lift x to ℕ using hx.le
      lift y to ℕ using hy.le
      refine ⟨![x, y], ?_⟩
      simp
      omega
    · rintro ⟨v, ⟨hv, h⟩, rfl, rfl⟩
      simp at hv
      omega
  have hinj : Function.Injective fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq_of_pos (by norm_num) hn,
    Nat.choose_one_right]

/-- 重複組合せ（3変数の0以上の整数解）：x + y + z = n を満たす0以上の整数の組 (x, y, z) の個数は
ₙ₊₂C₂。`ncard_sum_eq` で k = 3 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_nonneg_triple_sum_eq (n : ℕ) :
    {(x, y, z) : ℤ × ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = n}.ncard =
      (n + 2).choose 2 := by
  have h : {(x, y, z) : ℤ × ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = n} =
      (fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ))) '' {v | ∑ i, v i = n} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.sum_univ_three]
    constructor
    · rintro ⟨hx, hy, hz, h⟩
      lift x to ℕ using hx
      lift y to ℕ using hy
      lift z to ℕ using hz
      refine ⟨![x, y, z], ?_⟩
      simp
      omega
    · rintro ⟨v, h, rfl, rfl, rfl⟩
      omega
  have hinj : Function.Injective fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq,
    show n + 3 - 1 = n + 2 by omega, Nat.choose_symm_of_eq_add rfl]

/-- 重複組合せ（2変数の0以上の整数解）：x + y = n を満たす0以上の整数の組 (x, y) の個数は n + 1。
`ncard_sum_eq` で k = 2 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_nonneg_pair_sum_eq (n : ℕ) :
    {(x, y) : ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ x + y = n}.ncard = n + 1 := by
  have h : {(x, y) : ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ x + y = n} =
      (fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ))) '' {v | ∑ i, v i = n} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.sum_univ_two]
    constructor
    · rintro ⟨hx, hy, h⟩
      lift x to ℕ using hx
      lift y to ℕ using hy
      refine ⟨![x, y], ?_⟩
      simp
      omega
    · rintro ⟨v, h, rfl, rfl⟩
      omega
  have hinj : Function.Injective fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_eq,
    show n + 2 - 1 = n + 1 by omega, Nat.choose_symm_of_eq_add rfl, Nat.choose_one_right]

/-- 重複組合せ（3変数の不等式の0以上の整数解）：x + y + z ≤ n を満たす0以上の整数の組 (x, y, z) の
個数は ₙ₊₃C₃。`ncard_sum_le` で k = 3 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_nonneg_triple_sum_le (n : ℕ) :
    {(x, y, z) : ℤ × ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z ≤ n}.ncard =
      (n + 3).choose 3 := by
  have h : {(x, y, z) : ℤ × ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z ≤ n} =
      (fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ))) '' {v | ∑ i, v i ≤ n} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.sum_univ_three]
    constructor
    · rintro ⟨hx, hy, hz, h⟩
      lift x to ℕ using hx
      lift y to ℕ using hy
      lift z to ℕ using hz
      refine ⟨![x, y, z], ?_⟩
      simp
      omega
    · rintro ⟨v, h, rfl, rfl, rfl⟩
      omega
  have hinj : Function.Injective fun v : Fin 3 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ), (v 2 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_le, Nat.choose_symm_add]

/-- 重複組合せ（2変数の不等式の0以上の整数解）：x + y ≤ n を満たす0以上の整数の組 (x, y) の個数は
ₙ₊₂C₂。`ncard_sum_le` で k = 2 の場合を整数の組の点集合に移したもの。 -/
theorem ncard_nonneg_pair_sum_le (n : ℕ) :
    {(x, y) : ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ n}.ncard = (n + 2).choose 2 := by
  have h : {(x, y) : ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ n} =
      (fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ))) '' {v | ∑ i, v i ≤ n} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, Fin.sum_univ_two]
    constructor
    · rintro ⟨hx, hy, h⟩
      lift x to ℕ using hx
      lift y to ℕ using hy
      refine ⟨![x, y], ?_⟩
      simp
      omega
    · rintro ⟨v, h, rfl, rfl⟩
      omega
  have hinj : Function.Injective fun v : Fin 2 → ℕ ↦ ((v 0 : ℤ), (v 1 : ℤ)) := by
    intro v w h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    ext i
    fin_cases i
    exacts [h.1, h.2]
  rw [h, Set.ncard_image_of_injective _ hinj, ncard_sum_le, Nat.choose_symm_add]

/-- 値ごとに分けて数える：有限集合 A の要素 a を f a の値 k（k ∈ t）で分けて，それぞれの個数を足す。 -/
theorem ncard_eq_sum_ncard_fiber {α κ : Type*} {A : Set α} (hA : A.Finite) (f : α → κ)
    (t : Finset κ) (h : ∀ a ∈ A, f a ∈ t) :
    A.ncard = ∑ k ∈ t, {a ∈ A | f a = k}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, card_eq_sum_card_fiberwise (f := f) (t := t)
    fun a ha ↦ h a (by simpa using ha)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp

/-- 切り口ごとに数える：有限集合 A の要素 a を，整数の値をとる量 f a の値 k（k は自然数の有限集合 t の
要素）で分けて，それぞれの個数を足す。格子点を平面 z = k（k = 0, 1, …, n）ごとに数えるときなどに
使う。`ncard_eq_sum_ncard_fiber` で f の値が整数，値の範囲が自然数の場合。 -/
theorem ncard_eq_sum_ncard_slice {α : Type*} {A : Set α} (hA : A.Finite) (f : α → ℤ)
    (t : Finset ℕ) (h : ∀ a ∈ A, ∃ k ∈ t, f a = k) :
    A.ncard = ∑ k ∈ t, {a ∈ A | f a = k}.ncard := by
  rw [ncard_eq_sum_ncard_fiber hA f (t.map Nat.castEmbedding) fun a ha ↦ ?_, sum_map]
  · rfl
  · obtain ⟨k, hk, hf⟩ := h a ha
    exact mem_map.2 ⟨k, hk, hf.symm⟩

/-- 独立な試行の積の法則：標本空間が Ω₁ × Ω₂（どの結果も同様に確からしい）のとき，Ω₁ の結果だけで
決まる事象 E₁ と Ω₂ の結果だけで決まる事象 E₂ がともに起こる確率は，それぞれの確率の積。
確率は（事象が起こる結果の個数）/（全体の個数）で表す。 -/
theorem prob_prod_eq_mul {K Ω₁ Ω₂ : Type*} [Field K] [CharZero K] [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂] (E₁ : Ω₁ → Prop) (E₂ : Ω₂ → Prop) [DecidablePred E₁]
    [DecidablePred E₂] :
    (#{ω : Ω₁ × Ω₂ | E₁ ω.1 ∧ E₂ ω.2} : K) / Fintype.card (Ω₁ × Ω₂) =
      (#{ω | E₁ ω} / Fintype.card Ω₁) * (#{ω | E₂ ω} / Fintype.card Ω₂) := by
  have h₁ : (Fintype.card Ω₁ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h₂ : (Fintype.card Ω₂ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : #{ω : Ω₁ × Ω₂ | E₁ ω.1 ∧ E₂ ω.2} = #{ω | E₁ ω} * #{ω | E₂ ω} := by
    rw [← card_product, ← filter_product, univ_product_univ]
  rw [hc, Fintype.card_prod]
  push_cast
  field_simp

/-- 独立な試行：標本空間が Ω₁ × Ω₂ のとき，Ω₁ の結果だけで決まる事象 E₁ の確率は，Ω₁ だけを
標本空間としたときの確率に等しい。`prob_prod_eq_mul` で E₂ が常に起こる場合。 -/
theorem prob_prod_fst {K Ω₁ Ω₂ : Type*} [Field K] [CharZero K] [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂] (E₁ : Ω₁ → Prop) [DecidablePred E₁] :
    (#{ω : Ω₁ × Ω₂ | E₁ ω.1} : K) / Fintype.card (Ω₁ × Ω₂) = #{ω | E₁ ω} / Fintype.card Ω₁ := by
  have h₂ : (Fintype.card Ω₂ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := prob_prod_eq_mul (K := K) E₁ (fun _ : Ω₂ ↦ True)
  simp only [and_true, filter_true, card_univ] at h
  rw [h, div_self h₂, mul_one]

/-- 独立な試行：標本空間が Ω₁ × Ω₂ のとき，Ω₂ の結果だけで決まる事象 E₂ の確率は，Ω₂ だけを
標本空間としたときの確率に等しい。`prob_prod_eq_mul` で E₁ が常に起こる場合。 -/
theorem prob_prod_snd {K Ω₁ Ω₂ : Type*} [Field K] [CharZero K] [Fintype Ω₁] [Fintype Ω₂]
    [Nonempty Ω₁] [Nonempty Ω₂] (E₂ : Ω₂ → Prop) [DecidablePred E₂] :
    (#{ω : Ω₁ × Ω₂ | E₂ ω.2} : K) / Fintype.card (Ω₁ × Ω₂) = #{ω | E₂ ω} / Fintype.card Ω₂ := by
  have h₁ : (Fintype.card Ω₁ : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := prob_prod_eq_mul (K := K) (fun _ : Ω₁ ↦ True) E₂
  simp only [true_and, filter_true, card_univ] at h
  rw [h, div_self h₁, one_mul]

/-- 余事象の確率：どの結果も同様に確からしい有限の標本空間 Ω で，事象 E が起こらない確率は
1 - (E が起こる確率)。確率は（事象が起こる結果の個数）/（全体の個数）で表す。 -/
theorem prob_compl {Ω K : Type*} [Fintype Ω] [Nonempty Ω] [Field K] [CharZero K] (E : Ω → Prop)
    [DecidablePred E] :
    (#{ω | ¬E ω} : K) / Fintype.card Ω = 1 - (#{ω | E ω} : K) / Fintype.card Ω := by
  have h : (Fintype.card Ω : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h, ← Nat.cast_add, add_comm,
    card_filter_add_card_filter_not, card_univ]

/-- 和事象の確率（加法定理）：P(E または F) + P(E かつ F) = P(E) + P(F)。確率は（事象が起こる結果の
個数）/（全体の個数 N）で表す（N は `Fintype.card Ω` のほか，6ⁿ などと計算した形でもよい）。 -/
theorem prob_or_add_prob_and {Ω K : Type*} [Fintype Ω] [DivisionRing K] (E F : Ω → Prop)
    [DecidablePred E] [DecidablePred F] (N : K) :
    (#{ω | E ω ∨ F ω} : K) / N + #{ω | E ω ∧ F ω} / N = #{ω | E ω} / N + #{ω | F ω} / N := by
  classical
  rw [← add_div, ← add_div, filter_or, filter_and, ← Nat.cast_add, card_union_add_card_inter,
    Nat.cast_add]

/-- 排反な事象の和事象の確率：E と F が同時には起こらないとき P(E または F) = P(E) + P(F)。
`prob_or_add_prob_and` で P(E かつ F) = 0 の場合。 -/
theorem prob_or_of_disjoint {Ω K : Type*} [Fintype Ω] [DivisionRing K] {E F : Ω → Prop}
    [DecidablePred E] [DecidablePred F] (h : ∀ ω, E ω → ¬F ω) (N : K) :
    (#{ω | E ω ∨ F ω} : K) / N = #{ω | E ω} / N + #{ω | F ω} / N := by
  have h₀ : #{ω | E ω ∧ F ω} = 0 :=
    card_eq_zero.2 (filter_false_of_mem fun ω _ hω ↦ h ω hω.1 hω.2)
  rw [← prob_or_add_prob_and, h₀, Nat.cast_zero, zero_div, add_zero]

/-- 試行の列の1回の結果の独立性：結果の列 ω : ι → α（どの列も同様に確からしい）のうち，i 回目の結果を
変えても成り立つかどうかが変わらない事象 R について，R が起こり i 回目の結果が条件 P を満たす列の個数の
|α| 倍は，R が起こる列の個数と P を満たす結果の個数の積（i 回目の結果は R と独立で，P を満たす確率は
#{x | P x}/|α|）。（i 回目の結果を x と y で入れ替えると，R が起こり i 回目が x である列と y である列が
1対1に対応する。） -/
theorem card_filter_and_apply_mem {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (R : (ι → α) → Prop) [DecidablePred R] (i : ι)
    (hR : ∀ ω y, R (Function.update ω i y) ↔ R ω) (P : α → Prop) [DecidablePred P] :
    #{ω | R ω ∧ P (ω i)} * Fintype.card α = #{ω | R ω} * #{x | P x} := by
  classical
  -- i 回目の結果を x と y で入れ替えると，R が起こり i 回目が x である列と y である列が1対1に対応する。
  have h : ∀ x y, #{ω ∈ ({ω | R ω} : Finset _) | ω i = y} =
      #{ω ∈ ({ω | R ω} : Finset _) | ω i = x} := by
    intro x y
    apply card_nbij' (fun ω ↦ Function.update ω i x) (fun ω ↦ Function.update ω i y)
    · intro ω hω
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨(hR ω x).2 hω.1, by simp⟩
    · intro ω hω
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨(hR ω y).2 hω.1, by simp⟩
    · intro ω hω
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp [← hω.2]
    · intro ω hω
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp [← hω.2]
  -- i 回目の結果ごとに分けて数える。
  have hP : #{ω | R ω ∧ P (ω i)} = ∑ x with P x, #{ω ∈ ({ω | R ω} : Finset _) | ω i = x} := by
    rw [card_eq_sum_card_fiberwise (f := fun ω ↦ ω i) (t := {x | P x})
      fun ω hω ↦ by simpa using (mem_filter.1 hω).2.2]
    refine sum_congr rfl fun x hx ↦ ?_
    simp only [filter_filter]
    refine congrArg card (filter_congr fun ω _ ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hx⟩, h.2⟩⟩
  rw [hP, card_eq_sum_card_fiberwise (s := ({ω | R ω} : Finset _)) (f := fun ω ↦ ω i)
    (t := univ) (by simp)]
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · simp
  · simp only [sum_congr rfl fun x _ ↦ h x₀ x, sum_const, smul_eq_mul, card_univ]
    ring

/-- 試行の列の1回の結果の独立性：結果の列 ω : ι → α（どの列も同様に確からしい）のうち，i 回目の結果を
変えても成り立つかどうかが変わらない事象 R について，R が起こり i 回目の結果が x である列の個数の
|α| 倍は，R が起こる列の個数（i 回目の結果は R と独立で，どの結果も確率 1/|α|）。
`card_filter_and_apply_mem` で P が「x に等しい」の場合。 -/
theorem card_filter_and_apply_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (R : (ι → α) → Prop) [DecidablePred R] (i : ι)
    (hR : ∀ ω y, R (Function.update ω i y) ↔ R ω) (x : α) :
    #{ω | R ω ∧ ω i = x} * Fintype.card α = #{ω | R ω} := by
  simpa [filter_eq'] using card_filter_and_apply_mem R i hR (· = x)

end NyushiMath
