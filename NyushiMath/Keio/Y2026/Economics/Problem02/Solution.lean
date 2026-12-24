module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 経済学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem02

/-- 数列 {aₙ}，{bₙ} の定義：a₁ = 4，b₁ = 3，
n = 2m - 1 (m = 1, 2, 3, …) のとき a_{n+1} = -(6/5)aₙ - (9/10)bₙ，b_{n+1} = (9/10)aₙ - (6/5)bₙ，
n = 2m (m = 1, 2, 3, …) のとき a_{n+1} = -(3/2)aₙ，b_{n+1} = (3/2)bₙ。 -/
def IsSeq (a b : ℕ → ℝ) : Prop :=
  a 1 = 4 ∧ b 1 = 3 ∧
    (∀ m n : ℕ, 1 ≤ m → n = 2 * m - 1 →
      a (n + 1) = -(6 / 5) * a n - 9 / 10 * b n ∧ b (n + 1) = 9 / 10 * a n - 6 / 5 * b n) ∧
    ∀ m n : ℕ, 1 ≤ m → n = 2 * m →
      a (n + 1) = -(3 / 2) * a n ∧ b (n + 1) = 3 / 2 * b n

/-- 条件を満たす数列が存在する：(aₙ, bₙ) を n の偶奇で場合分けした漸化式で順に定める。 -/
theorem exists_isSeq : ∃ a b, IsSeq a b := by
  -- `p k` は (a_{k+1}, b_{k+1})
  let p : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (4, 3) (fun k q ↦
    if Even k then (-(6 / 5) * q.1 - 9 / 10 * q.2, 9 / 10 * q.1 - 6 / 5 * q.2)
    else (-(3 / 2) * q.1, 3 / 2 * q.2)) k
  have hp (k : ℕ) : p (k + 1) =
      if Even k then (-(6 / 5) * (p k).1 - 9 / 10 * (p k).2, 9 / 10 * (p k).1 - 6 / 5 * (p k).2)
      else (-(3 / 2) * (p k).1, 3 / 2 * (p k).2) := rfl
  refine ⟨fun n ↦ (p (n - 1)).1, fun n ↦ (p (n - 1)).2, rfl, rfl, ?_, ?_⟩
  · rintro m n hm rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h := hp (2 * k)
    rw [ite_eq_left (by simp)] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro m n hm rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h := hp (2 * k + 1)
    rw [ite_eq_right (by simp)] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- cₙ = (4/3)ⁿ⁻¹ aₙ bₙ (n = 1, 2, 3, …)。 -/
noncomputable def c (a b : ℕ → ℝ) (n : ℕ) : ℝ := (4 / 3) ^ (n - 1) * a n * b n

/-- Sₙ = Σ_{i=1}^{n} cᵢ (n = 1, 2, 3, …)。 -/
noncomputable def S (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, c a b i

/-- T_k = Σ_{i=4k-3}^{4k} cᵢ (k = 1, 2, 3, …)。 -/
noncomputable def T (a b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.Icc (4 * k - 3) (4 * k), c a b i

/-- (1) (18)(19)/(20) a₂ = -15/2，(21) b₃ = 0。 -/
theorem part1 {a b : ℕ → ℝ} (h : IsSeq a b) : a 2 = -(15 / 2) ∧ b 3 = 0 := by
  sorry

/-- (2) r = a₅/a₁ とすると，(22)(23)/(24)(25) r = 81/16，(26) b₅/b₁ = 1・r。 -/
theorem part2 {a b : ℕ → ℝ} (h : IsSeq a b) :
    a 5 / a 1 = 81 / 16 ∧ b 5 / b 1 = a 5 / a 1 := by
  sorry

/-- (3) (27)(28) c_{n+4} = 81cₙ (n = 1, 2, 3, …)。 -/
theorem part3 {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) :
    c a b (n + 4) = 81 * c a b n := by
  sorry

/-- (4) (29)(30)(31) T₁ = -312，(32)(33) T_{k+1} = 81T_k (k = 1, 2, 3, …)。 -/
theorem part4 {a b : ℕ → ℝ} (h : IsSeq a b) :
    T a b 1 = -312 ∧ ∀ k : ℕ, 1 ≤ k → T a b (k + 1) = 81 * T a b k := by
  sorry

/-- (5) の問題文が注意する事実：m ≧ 1 に対して S_{4m} = Σ_{k=1}^{m} T_k。 -/
theorem S_four_mul (a b : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    S a b (4 * m) = ∑ k ∈ Finset.Icc 1 m, T a b k := by
  induction m, hm using Nat.le_induction with
  | base => simp [S, T]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, S, S, T,
      show 4 * (m + 1) - 3 = 4 * m + 1 by omega, show 4 * (m + 1) = 4 * m + 3 + 1 by ring]
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 3 + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 2 + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 1 + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 1 by omega),
      Finset.sum_Icc_succ_top (show 4 * m + 1 ≤ 4 * m + 3 + 1 by omega),
      Finset.sum_Icc_succ_top (show 4 * m + 1 ≤ 4 * m + 2 + 1 by omega),
      Finset.sum_Icc_succ_top (show 4 * m + 1 ≤ 4 * m + 1 + 1 by omega),
      Finset.Icc_self, Finset.sum_singleton]
    ring

/-- (5) (34)(35)/(36)(37) u = 39/10，(38)(39) v = 81 として，m ≧ 1 に対して S_{4m} = u(1 - vᵐ)，
(40)/(41)(42) n = 4m - 3, 4m - 2, 4m - 1 のとき Sₙ = u + (1/10)vᵐ。 -/
theorem part5 {a b : ℕ → ℝ} (h : IsSeq a b) {m : ℕ} (hm : 1 ≤ m) :
    S a b (4 * m) = 39 / 10 * (1 - 81 ^ m) ∧
      ∀ n ∈ ({4 * m - 3, 4 * m - 2, 4 * m - 1} : Set ℕ),
        S a b n = 39 / 10 + 1 / 10 * 81 ^ m := by
  sorry

end NyushiMath.Keio.Y2026.Economics.Problem02
