module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem03/README.md)

最初に左から i 番目にあるカードを `i : Fin n` で表し，並べ替えを，カード i の移動先の位置を `σ i` とする
置換 `σ : Equiv.Perm (Fin n)` で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem03

/-- aₙ：どのカードも現在とは異なる位置に移動するような並べ替えの総数。 -/
def a (n : ℕ) : ℕ := Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i, σ i ≠ i}

/-- pₙ：並べ方の総数 n! に占める aₙ の割合。 -/
noncomputable def p (n : ℕ) : ℝ := a n / n.factorial

/-- (1) a₄ = 9。 -/
theorem part1 : a 4 = 9 := by
  decide

/-- カード 0 を位置 m + 1 に移す並べ替えは，カード 0 の移動先と位置 0 に来るカードの移動先を交換すると，
カード 0 を除く残りの並べ替え e に対応する。どのカードも異なる位置に移動することは，
e が m 以外を動かすことと同値である。 -/
theorem forall_decomposeFin_symm_ne_iff {n : ℕ} (m : Fin n) (e : Equiv.Perm (Fin n)) :
    (∀ i, Equiv.Perm.decomposeFin.symm (m.succ, e) i ≠ i) ↔ ∀ x, x ≠ m → e x ≠ x := by
  rw [Fin.forall_fin_succ]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  refine ⟨fun h x hx hex ↦ ?_, fun h ↦ ⟨Fin.succ_ne_zero m, fun x ↦ ?_⟩⟩
  · apply h.2 x
    rw [hex, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x) (by simpa using hx)]
  · by_cases hem : e x = m
    · rw [hem, Equiv.swap_apply_right]
      exact (Fin.succ_ne_zero x).symm
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using hem)]
      intro hex
      have hex : e x = x := Fin.succ_injective _ hex
      exact h x (fun hx ↦ hem (hex.trans hx)) hex

/-- m だけを動かさない並べ替えは，m 以外の n 枚をどれも異なる位置に移す並べ替えだから，aₙ 通り。 -/
theorem card_fix {n : ℕ} (m : Fin (n + 1)) :
    Fintype.card {e : Equiv.Perm (Fin (n + 1)) // (∀ x, x ≠ m → e x ≠ x) ∧ e m = m} = a n := by
  have h : Fintype.card {x : Fin (n + 1) // x ≠ m} = Fintype.card (Fin n) := by simp
  refine Eq.trans ?_ ((card_derangements_invariant h).trans (Fintype.card_congr (.refl _)))
  refine Fintype.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun e ↦ ?_)
    (derangements.subtypeEquiv (· ≠ m)).symm)
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, not_not]
  constructor
  · rintro ⟨h, hm⟩ x
    exact ⟨fun hx ↦ hx ▸ hm, fun hx ↦ by_contra fun hxm ↦ h x hxm hx⟩
  · exact fun h ↦ ⟨fun x hx hex ↦ hx ((h x).2 hex), (h m).1 rfl⟩

/-- カード 0 を位置 m + 1 に移し，どのカードも異なる位置に移す並べ替えは，位置 m + 1 のカードが
位置 0 に移るもの（aₙ 通り）と移らないもの（aₙ₊₁ 通り）を合わせて aₙ + aₙ₊₁ 通り。 -/
theorem card_move_zero {n : ℕ} (m : Fin (n + 1)) :
    Fintype.card {e : Equiv.Perm (Fin (n + 1)) //
      ∀ i, Equiv.Perm.decomposeFin.symm (m.succ, e) i ≠ i} = a n + a (n + 1) := by
  rw [← card_fix m, a, ← Fintype.card_subtype_or_disjoint]
  · refine Fintype.card_congr (Equiv.subtypeEquivRight fun e ↦ ?_)
    rw [forall_decomposeFin_symm_ne_iff]
    constructor
    · intro h
      by_cases hm : e m = m
      · exact .inl ⟨h, hm⟩
      · exact .inr fun x hex ↦ h x (fun hx ↦ hm (hx ▸ hex)) hex
    · rintro (h | h)
      · exact h.1
      · exact fun x _ ↦ h x
  · rw [Pi.disjoint_iff]
    intro e
    rw [Prop.disjoint_iff]
    exact fun h ↦ h.2 m h.1.2

/-- カード 0 の移動先は位置 0 以外の n + 1 通りで，どの場合も aₙ + aₙ₊₁ 通りだから，
aₙ₊₂ = (n + 1)(aₙ + aₙ₊₁)。 -/
theorem a_add_two (n : ℕ) : a (n + 2) = (n + 1) * (a n + a (n + 1)) := by
  have h : a (n + 2) = Fintype.card (Σ k : Fin (n + 2), {e : Equiv.Perm (Fin (n + 1)) //
      ∀ i, Equiv.Perm.decomposeFin.symm (k, e) i ≠ i}) := by
    refine Fintype.card_congr (Equiv.trans ?_ (Equiv.subtypeProdEquivSigmaSubtype
      fun k e ↦ ∀ i, Equiv.Perm.decomposeFin.symm (k, e) i ≠ i))
    exact Equiv.Perm.decomposeFin.subtypeEquiv fun σ ↦ by simp
  have h₀ : Fintype.card {e : Equiv.Perm (Fin (n + 1)) //
      ∀ i, Equiv.Perm.decomposeFin.symm (0, e) i ≠ i} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun e ↦ e.property 0 (by simp)⟩
  rw [h, Fintype.card_sigma, Fin.sum_univ_succ, h₀, zero_add]
  simp only [card_move_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- (2) n ≧ 3 のとき，aₙ = (n - 1)(aₙ₋₁ + aₙ₋₂)。 -/
theorem part2 {n : ℕ} (hn : 3 ≤ n) :
    (a n : ℤ) = (n - 1) * (a (n - 1) + a (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by lia⟩
  rw [show k + 2 - 1 = k + 1 by lia, show k + 2 - 2 = k by lia, a_add_two]
  push_cast
  ring

/-- n ≧ 3 のとき，(2) の両辺を (n - 1)! で割って整理すると，n(pₙ - pₙ₋₁) = -(pₙ₋₁ - pₙ₋₂)。 -/
theorem mul_p_sub_p {n : ℕ} (hn : 3 ≤ n) :
    n * (p n - p (n - 1)) = -(p (n - 1) - p (n - 2)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (part2 hn)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by lia⟩
  rw [show k + 2 - 1 = k + 1 by lia, show k + 2 - 2 = k by lia] at h ⊢
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk₂ : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [p, Nat.factorial_succ]
  push_cast at h ⊢
  rw [h]
  field_simp
  ring

/-- (3) n ≧ 2 のとき，pₙ - pₙ₋₁ = (-1)ⁿ/n!。 -/
theorem part3 {n : ℕ} (hn : 2 ≤ n) :
    p n - p (n - 1) = (-1) ^ n / n.factorial := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h₁ : a 1 = 0 := by decide
    have h₂ : a 2 = 1 := by decide
    norm_num [p, h₁, h₂]
  | succ n hn ih =>
    have h := mul_p_sub_p (n := n + 1) (by lia)
    rw [show n + 1 - 1 = n by lia, show n + 1 - 2 = n - 1 by lia, ih] at h
    rw [show n + 1 - 1 = n by lia]
    have hn₁ : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, eq_div_iff (mul_ne_zero hn₁ hf), ← mul_assoc,
      mul_comm (p (n + 1) - p n), h, pow_succ]
    field_simp

namespace Alt.InclusionExclusion

/-- t に属するカードをどれも動かさない並べ替えは (n - |t|)! 通り。 -/
theorem card_fix_all {n : ℕ} (t : Finset (Fin n)) :
    Fintype.card {σ : Equiv.Perm (Fin n) // ∀ i ∈ t, σ i = i} = (n - t.card).factorial := by
  have h : Fintype.card {i : Fin n // i ∉ t} = n - t.card := by
    simp [Fintype.card_subtype_compl]
  rw [← h, ← Fintype.card_perm]
  refine Fintype.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun σ ↦ ?_)
    (Equiv.Perm.subtypeEquivSubtypePerm (· ∉ t)).symm)
  simp only [not_not]

/-- 包除原理により，aₙ = Σₖ (-1)ᵏ ₙCₖ (n - k)!（k は動かさないカードとして指定する枚数）。 -/
theorem a_eq_sum (n : ℕ) :
    (a n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((n.choose k * (n - k).factorial : ℕ) : ℤ) := by
  have h := Finset.inclusion_exclusion_card_inf_compl Finset.univ
    fun i : Fin n ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i
  have hl : (Finset.univ.inf fun i : Fin n ↦
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i)ᶜ).card = a n := by
    rw [a, Fintype.card_subtype]
    congr 1
    ext σ
    simp [Finset.mem_inf]
  have hr (t : Finset (Fin n)) : (t.inf fun i : Fin n ↦
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i).card = (n - t.card).factorial := by
    rw [← card_fix_all t, Fintype.card_subtype]
    congr 1
    ext σ
    simp [Finset.mem_inf]
  rw [hl] at h
  simp only [hr] at h
  rw [h, Finset.sum_powerset_apply_card fun k ↦ (-1 : ℤ) ^ k * (n - k).factorial]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

/-- ₙCₖ (n - k)! = n!/k! だから，pₙ = Σₖ (-1)ᵏ/k!。 -/
theorem p_eq_sum (n : ℕ) :
    p n = ∑ k ∈ Finset.range (n + 1), (-1) ^ k / (k.factorial : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (a_eq_sum n)
  push_cast at h
  rw [p, h, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hc := Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.1 hk)
  have hk₀ : (k.factorial : ℝ) ≠ 0 := by positivity
  have hn₀ : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hn₀ hk₀, ← hc]
  push_cast
  ring

/-- (1) 別解（包除原理）：a₄ = 24 - 24 + 12 - 4 + 1 = 9。 -/
theorem part1 : a 4 = 9 := by
  have h := a_eq_sum 4
  norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial] at h
  exact_mod_cast h

/-- (3) 別解（包除原理）：pₙ = Σₖ (-1)ᵏ/k! の k = n の項が pₙ - pₙ₋₁ になる。 -/
theorem part3 {n : ℕ} (hn : 2 ≤ n) :
    p n - p (n - 1) = (-1) ^ n / n.factorial := by
  rw [p_eq_sum, p_eq_sum, Nat.sub_add_cancel (by lia : 1 ≤ n), Finset.sum_range_succ,
    add_sub_cancel_left]

end Alt.InclusionExclusion

end NyushiMath.Waseda.Y2025.SciEng.Problem03
