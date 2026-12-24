module

public import Mathlib

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem02/README.md)

二進数表示の指数 a₁ > a₂ > … > aᵣ を `a : Fin r → ℕ` で表す（aⱼ₊₁ が `a j`）。
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem02

open Polynomial Finset

/-- 関係式 F(x) ≡ G(x) (mod 2)：F(x) - G(x) = 2H(x) を満たす整数係数の整式 H(x) が存在する。 -/
def ModTwo (F G : ℤ[X]) : Prop := ∃ H : ℤ[X], F - G = 2 * H

/-- n の二進数表示：n = 2^a₁ + 2^a₂ + ⋯ + 2^aᵣ，0 ≤ aᵣ < ⋯ < a₂ < a₁。 -/
def IsBinary (n : ℕ) {r : ℕ} (a : Fin r → ℕ) : Prop := StrictAnti a ∧ n = ∑ j, 2 ^ a j

/-- 1 より大きい正整数 n は二進数表示できる。 -/
theorem exists_isBinary {n : ℕ} (_hn : 1 < n) : ∃ (r : ℕ) (a : Fin r → ℕ), IsBinary n a := by
  refine ⟨n.bitIndices.reverse.length, n.bitIndices.reverse.get, ?_, ?_⟩
  · exact Nat.bitIndices_sorted.reverse.strictAnti_get
  · have h : (n.bitIndices.reverse.map fun i ↦ 2 ^ i).sum = n := by
      rw [List.map_reverse, List.sum_reverse, Nat.sum_map_two_pow_bitIndices]
    conv_lhs => rw [← h]
    rw [← Fin.sum_univ_fun_getElem]
    rfl

/-- 合同式 F₁ ≡ G₁，F₂ ≡ G₂ (mod 2) の辺々を掛けてよい：F₁F₂ ≡ G₁G₂ (mod 2)。 -/
theorem ModTwo.mul {F₁ G₁ F₂ G₂ : ℤ[X]} (h₁ : ModTwo F₁ G₁) (h₂ : ModTwo F₂ G₂) :
    ModTwo (F₁ * F₂) (G₁ * G₂) := by
  obtain ⟨H₁, h₁⟩ := h₁
  obtain ⟨H₂, h₂⟩ := h₂
  exact ⟨H₁ * F₂ + G₁ * H₂, by linear_combination F₂ * h₁ + G₁ * h₂⟩

/-- (1) 任意の正整数 m について (1 + x)^(2^m) ≡ 1 + x^(2^m) (mod 2)。 -/
theorem part1 {m : ℕ} (hm : 0 < m) : ModTwo ((1 + X) ^ 2 ^ m) (1 + X ^ 2 ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨X, by ring⟩
  | succ m _ ih =>
    obtain ⟨H, hH⟩ := ih.mul ih
    exact ⟨H + X ^ 2 ^ m, by linear_combination hH⟩

/-- (1) の式は m = 0 でも成り立つ（両辺とも 1 + x）。 -/
theorem modTwo_one_add_X_pow_two_pow (m : ℕ) : ModTwo ((1 + X) ^ 2 ^ m) (1 + X ^ 2 ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by ring⟩
  · exact part1 hm

/-- 有限個の合同式の辺々を掛けてよい。 -/
theorem ModTwo.prod {ι : Type*} (s : Finset ι) {F G : ι → ℤ[X]}
    (h : ∀ j ∈ s, ModTwo (F j) (G j)) : ModTwo (∏ j ∈ s, F j) (∏ j ∈ s, G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj]
    exact (h j (mem_insert_self j s)).mul (ih fun k hk ↦ h k (mem_insert_of_mem hk))

/-- (2) n > 1 の二進数表示が n = 2^a₁ + ⋯ + 2^aᵣ のとき，
(1 + x)ⁿ ≡ (1 + x^(2^a₁))(1 + x^(2^a₂))⋯(1 + x^(2^aᵣ)) (mod 2)。 -/
theorem part2 {n r : ℕ} {a : Fin r → ℕ} (_hn : 1 < n) (ha : IsBinary n a) :
    ModTwo ((1 + X) ^ n) (∏ j, (1 + X ^ 2 ^ a j)) := by
  rw [ha.2, ← prod_pow_eq_pow_sum]
  exact ModTwo.prod _ fun j _ ↦ modTwo_one_add_X_pow_two_pow (a j)

/-- F ≡ G (mod 2) ならば，各次の係数の偶奇は一致する。 -/
theorem ModTwo.odd_coeff_iff {F G : ℤ[X]} (h : ModTwo F G) (i : ℕ) :
    Odd (F.coeff i) ↔ Odd (G.coeff i) := by
  obtain ⟨H, hH⟩ := h
  have h := congrArg (fun P : ℤ[X] ↦ P.coeff i) hH
  simp only [coeff_sub, coeff_ofNat_mul] at h
  exact Int.even_sub'.1 ⟨H.coeff i, by linarith⟩

/-- 二進数表示の一意性：a₁，…，aᵣ から選んだ指数についての 2^aⱼ の和は，選び方ごとに異なる。 -/
theorem subset_sum_injective {r : ℕ} {a : Fin r → ℕ} (ha : StrictAnti a) :
    Function.Injective fun s : Finset (Fin r) ↦ ∑ j ∈ s, 2 ^ a j := by
  intro s t h
  refine map_injective ⟨a, ha.injective⟩ (geomSum_injective le_rfl ?_)
  simpa using h

/-- (2) の右辺を展開すると，相異なる 2ʳ 個の単項式の和になる。したがって xⁱ の係数は，
i が 2^a₁，…，2^aᵣ のいくつかの和（0 個の和 0 を含む）なら 1，そうでなければ 0。 -/
theorem coeff_prod {r : ℕ} {a : Fin r → ℕ} (ha : StrictAnti a) (i : ℕ) :
    (∏ j, (1 + X ^ 2 ^ a j) : ℤ[X]).coeff i =
      if i ∈ univ.image (fun s : Finset (Fin r) ↦ ∑ j ∈ s, 2 ^ a j) then 1 else 0 := by
  have h : (∏ j, (1 + X ^ 2 ^ a j) : ℤ[X]) =
      ∑ k ∈ univ.image (fun s : Finset (Fin r) ↦ ∑ j ∈ s, 2 ^ a j), X ^ k := by
    rw [sum_image (subset_sum_injective ha).injOn, prod_one_add, powerset_univ]
    simp only [prod_pow_eq_pow_sum]
  simp [h, coeff_X_pow]

/-- ₙCᵢ が奇数であるのは，i が 2^a₁，…，2^aᵣ のいくつかの和であるとき。 -/
theorem odd_choose_iff {n r : ℕ} {a : Fin r → ℕ} (hn : 1 < n) (ha : IsBinary n a) (i : ℕ) :
    Odd (n.choose i) ↔ i ∈ univ.image fun s : Finset (Fin r) ↦ ∑ j ∈ s, 2 ^ a j := by
  have h := (part2 hn ha).odd_coeff_iff i
  rw [coeff_one_add_X_pow, coeff_prod ha.1, Int.odd_natCast] at h
  rw [h]
  split_ifs with hi <;> simp [hi]

/-- (3) n > 1 の二進数表示が n = 2^a₁ + ⋯ + 2^aᵣ のとき，
ₙCᵢ（i = 0, 1, …, n）のうち奇数であるものの個数は 2ʳ。 -/
theorem part3 {n r : ℕ} {a : Fin r → ℕ} (hn : 1 < n) (ha : IsBinary n a) :
    #{i ∈ range (n + 1) | Odd (n.choose i)} = 2 ^ r := by
  have h : {i ∈ range (n + 1) | Odd (n.choose i)} =
      univ.image fun s : Finset (Fin r) ↦ ∑ j ∈ s, 2 ^ a j := by
    ext i
    rw [mem_filter, odd_choose_iff hn ha, and_iff_right_iff_imp, mem_range, Nat.lt_succ_iff]
    intro hi
    obtain ⟨s, -, rfl⟩ := mem_image.1 hi
    rw [ha.2]
    exact sum_le_sum_of_subset (subset_univ s)
  rw [h, card_image_of_injective _ (subset_sum_injective ha.1), card_univ, Fintype.card_finset,
    Fintype.card_fin]

namespace Alt.Binomial

/-- n = 2ᵐ，0 < k < n のとき ₙCₖ は偶数：k・ₙCₖ = n・ₙ₋₁Cₖ₋₁ は 2ᵐ の倍数だから，ₙCₖ が奇数なら
k が 2ᵐ の倍数になり，0 < k < 2ᵐ に反する。 -/
theorem even_choose_two_pow {m k : ℕ} (hk : 0 < k) (hkm : k < 2 ^ m) :
    Even ((2 ^ m).choose k) := by
  by_contra hodd
  have hcop : Nat.Coprime (2 ^ m) ((2 ^ m).choose k) :=
    (Nat.coprime_two_left.2 (Nat.not_even_iff_odd.1 hodd)).pow_left m
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by lia⟩
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; lia⟩
  have hdvd : 2 ^ m ∣ (2 ^ m).choose (l + 1) * (l + 1) :=
    ⟨N.choose l, by rw [hN]; exact (Nat.add_one_mul_choose_eq N l).symm⟩
  exact absurd (Nat.le_of_dvd hk (hcop.dvd_of_dvd_mul_left hdvd)) (by lia)

/-- (1) 別解（二項係数の偶奇）：任意の正整数 m について (1 + x)^(2^m) ≡ 1 + x^(2^m) (mod 2)。 -/
theorem part1 {m : ℕ} (_hm : 0 < m) : ModTwo ((1 + X) ^ 2 ^ m) (1 + X ^ 2 ^ m) := by
  have hcoeff (i : ℕ) :
      (2 : ℤ) ∣ ((1 + X) ^ 2 ^ m - (1 + X ^ 2 ^ m) : ℤ[X]).coeff i := by
    have hpos := Nat.two_pow_pos m
    rw [coeff_sub, coeff_one_add_X_pow, coeff_add, coeff_one, coeff_X_pow]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hpos.ne]
    rcases lt_trichotomy i (2 ^ m) with h | rfl | h
    · simpa [hi.ne', h.ne] using
        (Int.natCast_dvd_natCast.2 (even_choose_two_pow hi h).two_dvd)
    · simp
    · simp [hi.ne', h.ne', Nat.choose_eq_zero_of_lt h]
  obtain ⟨H, hH⟩ := (C_dvd_iff_dvd_coeff 2 _).2 hcoeff
  exact ⟨H, by simpa using hH⟩

end Alt.Binomial

namespace Alt.Frobenius

/-- F ≡ G (mod 2) は，係数を ℤ/2ℤ に落とした多項式が等しいこと。 -/
theorem modTwo_iff_map_eq {F G : ℤ[X]} :
    ModTwo F G ↔ F.map (Int.castRingHom (ZMod 2)) = G.map (Int.castRingHom (ZMod 2)) := by
  have h : ModTwo F G ↔ C 2 ∣ F - G := by simp [ModTwo, Dvd.dvd]
  rw [h, C_dvd_iff_dvd_coeff, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [coeff_map, coeff_map, eq_intCast, eq_intCast, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, coeff_sub, Nat.cast_ofNat]

/-- (1) 別解（標数 2 のフロベニウス写像）：任意の正整数 m について
(1 + x)^(2^m) ≡ 1 + x^(2^m) (mod 2)。 -/
theorem part1 {m : ℕ} (_hm : 0 < m) : ModTwo ((1 + X) ^ 2 ^ m) (1 + X ^ 2 ^ m) := by
  rw [modTwo_iff_map_eq]
  simpa using add_pow_char_pow (1 : (ZMod 2)[X]) X 2 m

/-- (2) 別解（標数 2 のフロベニウス写像）：n > 1 の二進数表示が n = 2^a₁ + ⋯ + 2^aᵣ のとき，
(1 + x)ⁿ ≡ (1 + x^(2^a₁))(1 + x^(2^a₂))⋯(1 + x^(2^aᵣ)) (mod 2)。 -/
theorem part2 {n r : ℕ} {a : Fin r → ℕ} (_hn : 1 < n) (ha : IsBinary n a) :
    ModTwo ((1 + X) ^ n) (∏ j, (1 + X ^ 2 ^ a j)) := by
  rw [modTwo_iff_map_eq, ha.2, ← prod_pow_eq_pow_sum]
  simp [Polynomial.map_prod, add_pow_char_pow (1 : (ZMod 2)[X]) X 2]

end Alt.Frobenius

namespace Alt.Doubling

/-- m < 2ᵏ，n = 2ᵏ + m のとき，(1 + x)ⁿ ≡ (1 + x^(2ᵏ))(1 + x)ᵐ (mod 2) の係数を比べると，
i < 2ᵏ では ₙCᵢ と ₘCᵢ の偶奇が一致し，i = 2ᵏ + l では ₙCᵢ と ₘCₗ の偶奇が一致する。 -/
theorem odd_choose_two_pow_add_iff {k m : ℕ} (hm : m < 2 ^ k) :
    (∀ i < 2 ^ k, (Odd ((2 ^ k + m).choose i) ↔ Odd (m.choose i))) ∧
      ∀ l, (Odd ((2 ^ k + m).choose (2 ^ k + l)) ↔ Odd (m.choose l)) := by
  have h : ModTwo ((1 + X) ^ (2 ^ k + m)) ((1 + X) ^ m + (1 + X) ^ m * X ^ 2 ^ k) := by
    obtain ⟨H, hH⟩ := (modTwo_one_add_X_pow_two_pow k).mul
      (F₂ := (1 + X) ^ m) (G₂ := (1 + X) ^ m) ⟨0, by ring⟩
    exact ⟨H, by rw [pow_add]; linear_combination hH⟩
  constructor
  · intro i hi
    have := h.odd_coeff_iff i
    rwa [coeff_add, coeff_mul_X_pow', ite_eq_right hi.not_ge, add_zero, coeff_one_add_X_pow,
      coeff_one_add_X_pow, Int.odd_natCast, Int.odd_natCast] at this
  · intro l
    have := h.odd_coeff_iff (2 ^ k + l)
    rwa [coeff_add, add_comm (2 ^ k) l, coeff_mul_X_pow, coeff_one_add_X_pow, coeff_one_add_X_pow,
      coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (by lia : m < l + 2 ^ k), Nat.cast_zero,
      zero_add, Int.odd_natCast, Int.odd_natCast, add_comm l] at this

/-- m < 2ᵏ のとき，n = 2ᵏ + m での奇数の個数は m での個数の 2 倍
（パスカルの三角形の第 n 段に，第 m 段の奇偶の並びが 2 つ離れて現れる）。 -/
theorem card_odd_choose_two_pow_add {k m : ℕ} (hm : m < 2 ^ k) :
    #{i ∈ range (2 ^ k + m + 1) | Odd ((2 ^ k + m).choose i)} =
      2 * #{i ∈ range (m + 1) | Odd (m.choose i)} := by
  obtain ⟨hlow, hhigh⟩ := odd_choose_two_pow_add_iff hm
  have hl : #{i ∈ range (2 ^ k) | Odd ((2 ^ k + m).choose i)} =
      #{i ∈ range (m + 1) | Odd (m.choose i)} := by
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, h⟩
      have h := (hlow i hi).1 h
      refine ⟨?_, h⟩
      by_contra hmi
      rw [Nat.choose_eq_zero_of_lt (by lia)] at h
      exact absurd h (by decide)
    · rintro ⟨hi, h⟩
      exact ⟨by lia, (hlow i (by lia)).2 h⟩
  simp only [card_filter] at hl ⊢
  rw [add_assoc, sum_range_add, hl, two_mul]
  simp only [hhigh]

/-- 二進数表示の桁の個数 r についての帰納法：最高位の 2^a₁ を除くたびに奇数の個数は半分になり，
r = 0（n = 0）では 1 個。 -/
theorem card_odd_choose {r : ℕ} : ∀ {n : ℕ} {a : Fin r → ℕ}, IsBinary n a →
    #{i ∈ range (n + 1) | Odd (n.choose i)} = 2 ^ r := by
  induction r with
  | zero =>
    rintro n a ⟨-, rfl⟩
    simp [filter_singleton]
  | succ r ih =>
    rintro n a ⟨ha, rfl⟩
    have hm : ∑ j : Fin r, 2 ^ a j.succ < 2 ^ a 0 := by
      have := Nat.geomSum_lt (m := 2) (n := a 0) (s := univ.image fun j : Fin r ↦ a j.succ) le_rfl
        (by simpa using fun j ↦ ha (Fin.succ_pos j))
      rwa [sum_image fun i _ j _ hij ↦ Fin.succ_injective r (ha.injective hij)] at this
    rw [Fin.sum_univ_succ, card_odd_choose_two_pow_add hm,
      ih ⟨fun i j hij ↦ ha (Fin.succ_lt_succ_iff.2 hij), rfl⟩, pow_succ']

/-- (3) 別解（最高位を除く帰納法）：n > 1 の二進数表示が n = 2^a₁ + ⋯ + 2^aᵣ のとき，
ₙCᵢ（i = 0, 1, …, n）のうち奇数であるものの個数は 2ʳ。 -/
theorem part3 {n r : ℕ} {a : Fin r → ℕ} (_hn : 1 < n) (ha : IsBinary n a) :
    #{i ∈ range (n + 1) | Odd (n.choose i)} = 2 ^ r :=
  card_odd_choose ha

end Alt.Doubling

namespace Alt.Lucas

/-- リュカの定理（p = 2）：ₙCᵢ が奇数であるのは，i の二進数表示で 1 の立つ桁では
n の二進数表示でも 1 が立つとき。 -/
theorem odd_choose_iff_testBit (n i : ℕ) :
    Odd (n.choose i) ↔ ∀ k, i.testBit k → n.testBit k := by
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · have := Nat.exists_testBit_of_ne_zero hi.ne'
        simpa [Nat.choose_eq_zero_of_lt hi] using this
    have h : n.choose i ≡ (n % 2).choose (i % 2) * (n / 2).choose (i / 2) [MOD 2] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have h0 : Odd ((n % 2).choose (i % 2)) ↔ (i.testBit 0 → n.testBit 0) := by
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp [Nat.testBit_zero, hn, hi]
    rw [Nat.odd_iff, h, ← Nat.odd_iff, Nat.odd_mul, h0, ih (n / 2) (by lia)]
    simp only [Nat.testBit_div_two]
    exact ⟨fun ⟨h₀, h₁⟩ k ↦ by cases k with
      | zero => exact h₀
      | succ k => exact h₁ k, fun h ↦ ⟨h 0, fun k ↦ h (k + 1)⟩⟩

/-- (3) 別解（リュカの定理）：n > 1 の二進数表示が n = 2^a₁ + ⋯ + 2^aᵣ のとき，
ₙCᵢ（i = 0, 1, …, n）のうち奇数であるものの個数は 2ʳ。 -/
theorem part3 {n r : ℕ} {a : Fin r → ℕ} (_hn : 1 < n) (ha : IsBinary n a) :
    #{i ∈ range (n + 1) | Odd (n.choose i)} = 2 ^ r := by
  have hbits : n.bitIndices.toFinset = univ.image a := by
    rw [← toFinset_bitIndices_sum_two_pow (univ.image a), sum_image ha.1.injective.injOn, ← ha.2]
  have h : #{i ∈ range (n + 1) | Odd (n.choose i)} = #(univ.image a).powerset := by
    refine card_nbij' (fun i ↦ i.bitIndices.toFinset) (fun s ↦ ∑ k ∈ s, 2 ^ k) ?_ ?_ ?_ ?_
    · intro i hi
      have hi := (odd_choose_iff_testBit n i).1 (mem_filter.1 hi).2
      rw [mem_coe, mem_powerset, ← hbits]
      intro k hk
      simpa using hi k (by simpa using hk)
    · intro s hs
      rw [mem_coe, mem_powerset, ← hbits] at hs
      have hodd : Odd (n.choose (∑ k ∈ s, 2 ^ k)) := by
        rw [odd_choose_iff_testBit]
        intro k hk
        have hk : k ∈ s := by
          rwa [← toFinset_bitIndices_sum_two_pow s, List.mem_toFinset, Nat.mem_bitIndices]
        simpa using hs hk
      refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_iff.2 ?_), hodd⟩
      by_contra hlt
      rw [Nat.choose_eq_zero_of_lt (by lia)] at hodd
      exact absurd hodd (by decide)
    · intro i _
      exact sum_toFinset_bitIndices_two_pow i
    · intro s _
      exact toFinset_bitIndices_sum_two_pow s
  rw [h, card_powerset, card_image_of_injective _ ha.1.injective, card_univ, Fintype.card_fin]

end Alt.Lucas

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem02
