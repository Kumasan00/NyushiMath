module

public import Mathlib

/-!
# 大阪大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem05/README.md)

さいころ 1 個を 3 回投げた結果は，出た目の組 (a, b, c) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem05

/-- さいころ 1 個を 3 回投げたときの目の組 (a, b, c) の全体：a, b, c はそれぞれ 1 以上 6 以下の
整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b, c) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- m：a, b, c のなかで最大の数。 -/
def m (a b c : ℕ) : ℕ := max a (max b c)

/-- x = (a + b + c)² / (3abc)（有理数として計算する）。 -/
def x (a b c : ℕ) : ℚ := ((a + b + c) ^ 2 : ℚ) / (3 * a * b * c)

/-- 確率は，事象を満たす目の組の個数を 6³ で割ったもの（`Finset` の個数で書く）。 -/
theorem prob_eq_card (E : ℕ × ℕ × ℕ → Prop) [DecidablePred E] :
    prob E = (outcomes.filter E).card / 6 ^ 3 := by
  unfold prob
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

/-- 目の組全体の上で同値な事象の確率は等しい。 -/
theorem prob_congr {E E' : ℕ × ℕ × ℕ → Prop} (h : ∀ t ∈ outcomes, E t ↔ E' t) :
    prob E = prob E' := by
  unfold prob
  rw [show {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t} = {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E' t}
    from Set.ext fun t ↦ and_congr_right (h t)]

/-- a, b, c ≥ 1 のとき，x が整数であることと，3abc が (a + b + c)² を割り切ることは同値。 -/
theorem x_isInt_iff {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (∃ n : ℤ, x a b c = n) ↔ 3 * a * b * c ∣ (a + b + c) ^ 2 := by
  have hpos : (3 * a * b * c : ℚ) ≠ 0 := by
    have : (0 : ℚ) < 3 * a * b * c := by
      have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
      have hb' : (1 : ℚ) ≤ b := by exact_mod_cast hb
      have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
      positivity
    exact this.ne'
  unfold x
  constructor
  · rintro ⟨n, hn⟩
    rw [div_eq_iff hpos] at hn
    have hz : ((a + b + c) ^ 2 : ℤ) = n * (3 * a * b * c) := by exact_mod_cast hn
    have : ((3 * a * b * c : ℕ) : ℤ) ∣ (((a + b + c) ^ 2 : ℕ) : ℤ) := by
      push_cast
      exact ⟨n, by rw [hz]; ring⟩
    exact Int.natCast_dvd_natCast.mp this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [div_eq_iff hpos]
    have : ((a + b + c) ^ 2 : ℚ) = ((3 * a * b * c * k : ℕ) : ℚ) := by
      rw [← hk]; push_cast; ring
    rw [this]
    push_cast
    ring

/-- 目の組 (a, b, c) について，x が整数であることと 3abc ∣ (a + b + c)² は同値。 -/
theorem x_isInt_iff_of_mem {a b c : ℕ} (ht : (a, b, c) ∈ outcomes) :
    (∃ n : ℤ, x a b c = n) ↔ 3 * a * b * c ∣ (a + b + c) ^ 2 := by
  simp only [outcomes, Finset.mem_product, Finset.mem_Icc] at ht
  exact x_isInt_iff ht.1.1 ht.2.1.1 ht.2.2.1

/-- a = b = c のとき 3abc ∣ (a + b + c)²（x = 3/a が整数）となる目の組は (1, 1, 1), (3, 3, 3)。 -/
theorem filter_part1 :
    outcomes.filter (fun (a, b, c) ↦ a = b ∧ b = c ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(1, 1, 1), (3, 3, 3)} := by
  decide

/-- m = 6 で 3abc ∣ (a + b + c)² となる目の組は {2, 4, 6} の並べ替え 6 通り。 -/
theorem filter_part2 :
    outcomes.filter (fun (a, b, c) ↦ m a b c = 6 ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(2, 4, 6), (2, 6, 4), (4, 2, 6), (4, 6, 2), (6, 2, 4), (6, 4, 2)} := by
  decide

/-- m が偶数で 3abc ∣ (a + b + c)² となる目の組は，{1, 1, 4} の並べ替え 3 通りと
{2, 4, 6} の並べ替え 6 通り。 -/
theorem filter_part3 :
    outcomes.filter (fun (a, b, c) ↦ Even (m a b c) ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(1, 1, 4), (1, 4, 1), (4, 1, 1),
        (2, 4, 6), (2, 6, 4), (4, 2, 6), (4, 6, 2), (6, 2, 4), (6, 4, 2)} := by
  decide

/-- m が偶数となる目の組は (2³ - 1³) + (4³ - 3³) + (6³ - 5³) = 135 通り。 -/
theorem card_even_m : (outcomes.filter (fun (a, b, c) ↦ Even (m a b c))).card = 135 := by
  decide +kernel

/-- (1) a = b = c であって，x が整数である確率は 1/108。 -/
theorem part1 : prob (fun (a, b, c) ↦ a = b ∧ b = c ∧ ∃ n : ℤ, x a b c = n) = 1 / 108 := by
  rw [prob_congr (E' := fun (a, b, c) ↦ a = b ∧ b = c ∧ 3 * a * b * c ∣ (a + b + c) ^ 2)
    (by rintro ⟨a, b, c⟩ ht; simp only [x_isInt_iff_of_mem ht]), prob_eq_card, filter_part1]
  norm_num

/-- (2) m = 6 であって，x が整数である確率は 1/36。 -/
theorem part2 : prob (fun (a, b, c) ↦ m a b c = 6 ∧ ∃ n : ℤ, x a b c = n) = 1 / 36 := by
  rw [prob_congr (E' := fun (a, b, c) ↦ m a b c = 6 ∧ 3 * a * b * c ∣ (a + b + c) ^ 2)
    (by rintro ⟨a, b, c⟩ ht; simp only [x_isInt_iff_of_mem ht]), prob_eq_card, filter_part2]
  norm_num

/-- (3) m が偶数であったとき，x が整数である条件つき確率は 1/15。 -/
theorem part3 :
    prob (fun (a, b, c) ↦ Even (m a b c) ∧ ∃ n : ℤ, x a b c = n) /
      prob (fun (a, b, c) ↦ Even (m a b c)) = 1 / 15 := by
  rw [prob_congr (E' := fun (a, b, c) ↦ Even (m a b c) ∧ 3 * a * b * c ∣ (a + b + c) ^ 2)
    (by rintro ⟨a, b, c⟩ ht; simp only [x_isInt_iff_of_mem ht]), prob_eq_card, filter_part3,
    prob_eq_card, card_even_m]
  norm_num

end NyushiMath.Osaka.Y2026.Science.Problem05
