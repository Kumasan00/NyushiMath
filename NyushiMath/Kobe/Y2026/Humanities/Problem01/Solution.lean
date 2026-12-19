module

public import Mathlib
import NyushiMath.Lib.Vieta

/-!
# 神戸大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Humanities.Problem01

/-- 関数 f(x) = x³。 -/
def f (x : ℝ) : ℝ := x ^ 3

/-- C：y = x³ のグラフ。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 点 P(-1, -1)。 -/
def P : ℝ × ℝ := (-1, -1)

/-- 直線 ℓ：y = ax + t。 -/
def line (a t : ℝ) : Set (ℝ × ℝ) := {p | p.2 = a * p.1 + t}

/-- 条件：直線 ℓ: y = ax + t は P を通り，C と相異なる 3 つの共有点 P, A, B をもつ。 -/
def Cond (a t : ℝ) (A B : ℝ × ℝ) : Prop :=
  P ∈ line a t ∧ C ∩ line a t = {P, A, B} ∧ P ≠ A ∧ P ≠ B ∧ A ≠ B

/-- C の x = s における接線：点 (s, f(s)) を通り，傾きが微分係数 f'(s) の直線。 -/
noncomputable def tangent (s : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f s * (X.1 - s) + f s}

/-- (3) の対象：ℓ が条件を満たして動くときの，A における接線 ℓ_A と B における接線 ℓ_B の
交点 Q 全体。 -/
noncomputable def locus : Set (ℝ × ℝ) :=
  {Q | ∃ a t A B, Cond a t A B ∧ tangent A.1 ∩ tangent B.1 = {Q}}

/-- ℓ が P(-1, -1) を通るので，-1 = -a + t，すなわち a = t + 1。 -/
theorem a_eq_of_mem_line {a t : ℝ} (h : P ∈ line a t) : a = t + 1 := by
  simp only [P, line, Set.mem_ofPred_eq] at h
  linarith

/-- C と ℓ の共有点の x 座標は 3次方程式 x³ - ax - t = 0 の解。 -/
theorem cubic_of_mem_inter {a t : ℝ} {p : ℝ × ℝ} (h : p ∈ C ∩ line a t) :
    1 * p.1 ^ 3 + 0 * p.1 ^ 2 + (-a) * p.1 + (-t) = 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [C, line, f, Set.mem_ofPred_eq] at h1 h2
  linear_combination h2 - h1

/-- 条件を満たすとき，P, A, B の x 座標 -1, α, β は相異なる。 -/
theorem ne_of_cond {a t : ℝ} {A B : ℝ × ℝ} (h : Cond a t A B) :
    (-1 : ℝ) ≠ A.1 ∧ A.1 ≠ B.1 ∧ B.1 ≠ -1 := by
  obtain ⟨_, hS, hPA, hPB, hAB⟩ := h
  have hA : A ∈ C := (show A ∈ C ∩ line a t by rw [hS]; simp).1
  have hB : B ∈ C := (show B ∈ C ∩ line a t by rw [hS]; simp).1
  simp only [C, f, Set.mem_ofPred_eq] at hA hB
  refine ⟨fun e ↦ hPA (Prod.ext (by simp [P, e]) ?_), fun e ↦ hAB (Prod.ext e ?_),
    fun e ↦ hPB (Prod.ext (by simp [P, e]) ?_)⟩
  · rw [hA, ← e]; norm_num [P]
  · rw [hA, hB, e]
  · rw [hB, e]; norm_num [P]

/-- 解と係数の関係：x³ - ax - t = 0 の3解が -1, α, β だから，α + β = 1，αβ = -t。 -/
theorem vieta_of_cond {a t : ℝ} {A B : ℝ × ℝ} (h : Cond a t A B) :
    A.1 + B.1 = 1 ∧ A.1 * B.1 = -t := by
  obtain ⟨h1, h2, h3⟩ := ne_of_cond h
  have mem : ∀ p ∈ ({P, A, B} : Set (ℝ × ℝ)), p ∈ C ∩ line a t := fun p hp ↦ by
    rw [h.2.1]; exact hp
  have hP := cubic_of_mem_inter (mem P (by simp))
  have hA := cubic_of_mem_inter (mem A (by simp))
  have hB := cubic_of_mem_inter (mem B (by simp))
  simp only [P] at hP
  obtain ⟨hs, -, hp⟩ := NyushiMath.vieta_cubic one_ne_zero h1 h2 h3 hP hA hB
  constructor
  · linear_combination hs
  · linear_combination -hp

/-- 条件を満たすとき，-1/4 < t < 2 または 2 < t。 -/
theorem mem_of_cond {a t : ℝ} {A B : ℝ × ℝ} (h : Cond a t A B) :
    t ∈ Set.Ioo (-1 / 4) 2 ∪ Set.Ioi 2 := by
  obtain ⟨h1, h2, h3⟩ := ne_of_cond h
  obtain ⟨hs, hp⟩ := vieta_of_cond h
  -- α ≠ β より (α - β)² = 1 + 4t > 0
  have hd : 0 < 1 + 4 * t := by
    have : (A.1 - B.1) ^ 2 = 1 + 4 * t := by
      linear_combination (A.1 + B.1 + 1) * hs - 4 * hp
    rw [← this]
    have := sub_ne_zero.2 h2
    positivity
  -- α, β ≠ -1 より (1 + α)(1 + β) = 2 - t ≠ 0
  have ht : t ≠ 2 := by
    have : (1 + A.1) * (1 + B.1) = 2 - t := by linear_combination hs + hp
    have hne : (1 + A.1) * (1 + B.1) ≠ 0 :=
      mul_ne_zero (fun e ↦ h1 (by linarith)) (fun e ↦ h3 (by linarith))
    intro e
    rw [this, e, sub_self] at hne
    exact hne rfl
  rcases lt_or_gt_of_ne ht with h | h
  · exact Or.inl ⟨by linarith, h⟩
  · exact Or.inr h

/-- a = t + 1 のとき，C と ℓ の共有点は y = x³ かつ (x + 1)(x² - x - t) = 0 を満たす点
（x³ - (t + 1)x - t の因数分解）。 -/
theorem mem_inter_iff {t : ℝ} {p : ℝ × ℝ} :
    p ∈ C ∩ line (t + 1) t ↔ p.2 = p.1 ^ 3 ∧ (p.1 + 1) * (p.1 ^ 2 - p.1 - t) = 0 := by
  simp only [C, line, f, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linear_combination h2 - h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linear_combination h1 + h2⟩

/-- -1/4 < t < 2 または 2 < t のとき，x² - x - t = 0 の2解 α = (1 + √(1 + 4t))/2，
β = (1 - √(1 + 4t))/2 をとると，A(α, α³)，B(β, β³) で条件が満たされる。 -/
theorem exists_cond_of_mem {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 4) 2 ∪ Set.Ioi 2) :
    ∃ a A B, Cond a t A B := by
  have hd : 0 < 1 + 4 * t := by
    rcases ht with h | h <;> simp only [Set.mem_Ioo, Set.mem_Ioi] at h
    · linarith [h.1]
    · linarith
  have ht2 : t ≠ 2 := by
    rcases ht with h | h <;> simp only [Set.mem_Ioo, Set.mem_Ioi] at h
    · exact h.2.ne
    · exact h.ne'
  set s := √(1 + 4 * t)
  have hs : s ^ 2 = 1 + 4 * t := Real.sq_sqrt hd.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (1 + s) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ'⟩ : ∃ β : ℝ, β = (1 - s) / 2 := ⟨_, rfl⟩
  have key : ∀ x : ℝ, x ^ 2 - x - t = (x - α) * (x - β) := fun x ↦ by
    rw [hα, hβ']
    linear_combination hs / 4
  have hβ : β ≠ -1 := by
    intro e
    have : s = 3 := by linarith
    rw [this] at hs
    exact ht2 (by linarith)
  refine ⟨t + 1, (α, α ^ 3), (β, β ^ 3), by simp [P, line], ?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [mem_inter_iff, key, Set.mem_insert_iff, Set.mem_singleton_iff, P,
      Prod.mk.injEq, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨rfl, h | rfl | rfl⟩
      · left
        have hx : x = -1 := by linarith
        subst hx
        norm_num
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by norm_num, Or.inl (by norm_num)⟩
      · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  · intro e
    have := congrArg Prod.fst e
    simp only [P] at this
    linarith
  · intro e
    exact hβ (congrArg Prod.fst e).symm
  · intro e
    have := congrArg Prod.fst e
    simp only at this
    linarith

/-- (1) t のとりうる値の範囲は -1/4 < t < 2 または 2 < t。 -/
theorem part1 (t : ℝ) :
    (∃ a A B, Cond a t A B) ↔ t ∈ Set.Ioo (-1 / 4) 2 ∪ Set.Ioi 2 := by
  constructor
  · rintro ⟨a, A, B, h⟩
    exact mem_of_cond h
  · exact exists_cond_of_mem

/-- 条件を満たす ℓ, A, B が存在する（例：t = 0 のとき ℓ: y = x，A(0, 0)，B(1, 1)）。 -/
theorem exists_cond : ∃ a t A B, Cond a t A B := by
  obtain ⟨a, A, B, h⟩ := (part1 0).2 (Or.inl ⟨by norm_num, by norm_num⟩)
  exact ⟨a, 0, A, B, h⟩

/-- (2) A, B の x 座標を α, β とすると，αβ = -t，α² + β² = 2t + 1。 -/
theorem part2 (a t : ℝ) (A B : ℝ × ℝ) (h : Cond a t A B) :
    A.1 * B.1 = -t ∧ A.1 ^ 2 + B.1 ^ 2 = 2 * t + 1 := by
  obtain ⟨hs, hp⟩ := vieta_of_cond h
  -- α² + β² = (α + β)² - 2αβ
  exact ⟨hp, by linear_combination (A.1 + B.1 + 1) * hs - 2 * hp⟩

/-- f'(x) = 3x²。 -/
theorem deriv_f (s : ℝ) : deriv f s = 3 * s ^ 2 := by
  unfold f
  simp

/-- C の x = s における接線は y = 3s²x - 2s³。 -/
theorem mem_tangent_iff {s : ℝ} {X : ℝ × ℝ} :
    X ∈ tangent s ↔ X.2 = 3 * s ^ 2 * X.1 - 2 * s ^ 3 := by
  simp only [tangent, deriv_f, f, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

/-- α + β = 1，αβ = -t，α ≠ β のとき，2接線 y = 3α²x - 2α³，y = 3β²x - 2β³ の交点は
(2(1 + t)/3, 2t²) ただ1つ。 -/
theorem tangent_inter_eq {t α β : ℝ} (hs : α + β = 1) (hp : α * β = -t) (hne : α ≠ β) :
    tangent α ∩ tangent β = {(2 * (1 + t) / 3, 2 * t ^ 2)} := by
  have hβ : β = 1 - α := by linarith
  have ht : t = α ^ 2 - α := by rw [hβ] at hp; linarith
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_tangent_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hA, hB⟩
    -- 辺々引いて α - β で割ると 3(α + β)x = 2(α² + αβ + β²) = 2(t + 1)
    have hx : x = 2 * (1 + t) / 3 := by
      have : (α - β) * (3 * (α + β) * x - 2 * (α ^ 2 + α * β + β ^ 2)) = 0 := by
        linear_combination hB - hA
      have h' := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
      rw [hβ] at h'
      rw [ht]
      linarith
    refine ⟨hx, ?_⟩
    rw [hA, hx, ht]
    ring
  · rintro ⟨rfl, rfl⟩
    rw [hβ, ht]
    constructor <;> ring

/-- (3) Q の軌跡は放物線 y = (9/2)(x - 2/3)² のうち 1/2 < x < 2 または 2 < x の部分。 -/
theorem part3 :
    locus = {Q | Q.2 = 9 / 2 * (Q.1 - 2 / 3) ^ 2 ∧ Q.1 ∈ Set.Ioo (1 / 2) 2 ∪ Set.Ioi 2} := by
  ext Q
  simp only [locus, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, t, A, B, h, hQ⟩
    obtain ⟨hs, hp⟩ := vieta_of_cond h
    rw [tangent_inter_eq hs hp (ne_of_cond h).2.1, eq_comm, Set.singleton_eq_singleton_iff] at hQ
    subst hQ
    -- x = 2(1 + t)/3，y = 2t² から t を消去し，(1) の範囲を x の範囲に直す
    refine ⟨by ring, ?_⟩
    rcases mem_of_cond h with ht | ht <;> simp only [Set.mem_Ioo, Set.mem_Ioi] at ht
    · exact Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact Or.inr (by simp only [Set.mem_Ioi]; linarith)
  · rintro ⟨hy, hx⟩
    -- t = 3x/2 - 1 とおく
    have ht : 3 * Q.1 / 2 - 1 ∈ Set.Ioo (-1 / 4) 2 ∪ Set.Ioi 2 := by
      rcases hx with hx | hx <;> simp only [Set.mem_Ioo, Set.mem_Ioi] at hx
      · exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · exact Or.inr (by simp only [Set.mem_Ioi]; linarith)
    obtain ⟨a, A, B, h⟩ := exists_cond_of_mem ht
    obtain ⟨hs, hp⟩ := vieta_of_cond h
    refine ⟨a, _, A, B, h, ?_⟩
    rw [tangent_inter_eq hs hp (ne_of_cond h).2.1]
    congr 1
    ext
    · simp only
      ring
    · simp only
      rw [hy]
      ring

end NyushiMath.Kobe.Y2026.Humanities.Problem01
