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

/-- a ≥ 1 のとき，a = b = c なら 3abc ∣ (a + b + c)² は 3a²·a ∣ 3a²·3，すなわち a ∣ 3 と同値。 -/
theorem dvd_iff_of_eq {a : ℕ} (ha : 1 ≤ a) : 3 * a * a * a ∣ (a + a + a) ^ 2 ↔ a ∣ 3 := by
  rw [show 3 * a * a * a = 3 * a ^ 2 * a by ring, show (a + a + a) ^ 2 = 3 * a ^ 2 * 3 by ring]
  exact Nat.mul_dvd_mul_iff_left (Nat.mul_pos (by norm_num) (pow_pos ha 2))

/-- a = b = c のとき 3abc ∣ (a + b + c)²（x = 3/a が整数）となる目の組は (1, 1, 1), (3, 3, 3)。 -/
theorem filter_part1 :
    outcomes.filter (fun (a, b, c) ↦ a = b ∧ b = c ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(1, 1, 1), (3, 3, 3)} := by
  ext ⟨a, b, c⟩
  simp only [outcomes, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha, -⟩, -, -⟩, rfl, rfl, h⟩
    rcases (Nat.dvd_prime Nat.prime_three).1 ((dvd_iff_of_eq ha).1 h) with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- 条件 3abc ∣ (a + b + c)² は a, b, c を巡回させても変わらない。 -/
theorem dvd_rotate {a b c : ℕ} :
    3 * a * b * c ∣ (a + b + c) ^ 2 ↔ 3 * b * c * a ∣ (b + c + a) ^ 2 := by
  rw [show 3 * b * c * a = 3 * a * b * c by ring, show b + c + a = a + b + c by ring]

/-- 3abc ∣ (a + b + c)² ならば 3 ∣ (a + b + c)² で，3 は素数なので 3 ∣ a + b + c。 -/
theorem three_dvd_sum {a b c : ℕ} (h : 3 * a * b * c ∣ (a + b + c) ^ 2) : 3 ∣ a + b + c :=
  Nat.prime_three.dvd_of_dvd_pow ((Dvd.intro (a * b * c) (by ring)).trans h)

/-- c が偶数で 3abc ∣ (a + b + c)² ならば 2 ∣ (a + b + c)² で，2 は素数なので 2 ∣ a + b + c。 -/
theorem two_dvd_sum {a b c : ℕ} (hc : 2 ∣ c) (h : 3 * a * b * c ∣ (a + b + c) ^ 2) :
    2 ∣ a + b + c :=
  Nat.prime_two.dvd_of_dvd_pow ((hc.trans (dvd_mul_left c (3 * a * b))).trans h)

/-- c が偶数で 3abc ∣ (a + b + c)² ならば，a + b + c は 2 の倍数かつ 3 の倍数なので 6 の倍数。 -/
theorem six_dvd_sum {a b c : ℕ} (hc : 2 ∣ c) (h : 3 * a * b * c ∣ (a + b + c) ^ 2) :
    6 ∣ a + b + c := by
  have h2 := two_dvd_sum hc h
  have h3 := three_dvd_sum h
  omega

/-- c = 6，1 ≤ a, b ≤ 6 で 3ab·6 ∣ (a + b + 6)² となるのは (a, b) = (2, 4), (4, 2)：
8 ≤ a + b + 6 ≤ 18 は 6 の倍数なので a + b = 6 または a = b = 6。a + b = 6 の 5 通りのうち
18ab ∣ 144（ab ∣ 8）となるのは (2, 4), (4, 2) で，(6, 6, 6) は 648 ∤ 324。 -/
theorem eq_of_max_six {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 6) (hb : 1 ≤ b) (hb' : b ≤ 6)
    (h : 3 * a * b * 6 ∣ (a + b + 6) ^ 2) : a = 2 ∧ b = 4 ∨ a = 4 ∧ b = 2 := by
  have h6 := six_dvd_sum (by norm_num) h
  rcases (by omega : b = 6 - a ∧ a ≤ 5 ∨ a = 6 ∧ b = 6) with ⟨rfl, ha'⟩ | ⟨rfl, rfl⟩
  · interval_cases a <;> revert h <;> decide
  · revert h; decide

/-- c = 4，1 ≤ a, b ≤ 4 で 3ab·4 ∣ (a + b + 4)² となるのは (a, b) = (1, 1)：
6 ≤ a + b + 4 ≤ 12 は 6 の倍数なので (a, b) = (1, 1) または (4, 4) で，(4, 4, 4) は 192 ∤ 144。 -/
theorem eq_of_max_four {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) (hb : 1 ≤ b) (hb' : b ≤ 4)
    (h : 3 * a * b * 4 ∣ (a + b + 4) ^ 2) : a = 1 ∧ b = 1 := by
  have h6 := six_dvd_sum (by norm_num) h
  rcases (by omega : a = 1 ∧ b = 1 ∨ a = 4 ∧ b = 4) with hab | ⟨rfl, rfl⟩
  · exact hab
  · revert h; decide

/-- c = 2，1 ≤ a, b ≤ 2 で 3ab·2 ∣ (a + b + 2)² となることはない：4 ≤ a + b + 2 ≤ 6 は 6 の倍数
なので a = b = 2 で，(2, 2, 2) は 24 ∤ 36。 -/
theorem not_max_two {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 2) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (h : 3 * a * b * 2 ∣ (a + b + 2) ^ 2) : False := by
  have h6 := six_dvd_sum (by norm_num) h
  obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 2 := by omega
  revert h; decide

/-- 最大の目 c が偶数（c = 2, 4, 6，1 ≤ a, b ≤ c）で 3abc ∣ (a + b + c)² となるのは
(a, b, c) = (1, 1, 4), (2, 4, 6), (4, 2, 6)。 -/
theorem eq_of_max_even {a b c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hb : 1 ≤ b) (hbc : b ≤ c)
    (hc : c = 2 ∨ c = 4 ∨ c = 6) (h : 3 * a * b * c ∣ (a + b + c) ^ 2) :
    a = 1 ∧ b = 1 ∧ c = 4 ∨ a = 2 ∧ b = 4 ∧ c = 6 ∨ a = 4 ∧ b = 2 ∧ c = 6 := by
  rcases hc with rfl | rfl | rfl
  · exact (not_max_two ha hac hb hbc h).elim
  · obtain ⟨rfl, rfl⟩ := eq_of_max_four ha hac hb hbc h
    simp
  · rcases eq_of_max_six ha hac hb hbc h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- m = 6 で 3abc ∣ (a + b + c)² となる目の組は {2, 4, 6} の並べ替え 6 通り。 -/
theorem filter_part2 :
    outcomes.filter (fun (a, b, c) ↦ m a b c = 6 ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(2, 4, 6), (2, 6, 4), (4, 2, 6), (4, 6, 2), (6, 2, 4), (6, 4, 2)} := by
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter]
  simp only [outcomes, m, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hc'⟩, hm, h⟩
    rcases (by omega : a = 6 ∨ b = 6 ∨ c = 6) with rfl | rfl | rfl
    · rcases eq_of_max_six hb hb' hc hc' (dvd_rotate.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases eq_of_max_six hc hc' ha ha' (dvd_rotate.1 (dvd_rotate.1 h)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases eq_of_max_six ha ha' hb hb' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- m が偶数で 3abc ∣ (a + b + c)² となる目の組は，{1, 1, 4} の並べ替え 3 通りと
{2, 4, 6} の並べ替え 6 通り。 -/
theorem filter_part3 :
    outcomes.filter (fun (a, b, c) ↦ Even (m a b c) ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(1, 1, 4), (1, 4, 1), (4, 1, 1),
        (2, 4, 6), (2, 6, 4), (4, 2, 6), (4, 6, 2), (6, 2, 4), (6, 4, 2)} := by
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter]
  simp only [outcomes, m, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Nat.even_iff]
  constructor
  · rintro ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hc'⟩, hm, h⟩
    rcases (by omega : (b ≤ a ∧ c ≤ a ∧ (a = 2 ∨ a = 4 ∨ a = 6)) ∨
        (c ≤ b ∧ a ≤ b ∧ (b = 2 ∨ b = 4 ∨ b = 6)) ∨
        (a ≤ c ∧ b ≤ c ∧ (c = 2 ∨ c = 4 ∨ c = 6))) with
      ⟨hba, hca, hmax⟩ | ⟨hcb, hab, hmax⟩ | ⟨hac, hbc, hmax⟩
    · rcases eq_of_max_even hb hba hc hca hmax (dvd_rotate.1 h) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rcases eq_of_max_even hc hcb ha hab hmax (dvd_rotate.1 (dvd_rotate.1 h)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rcases eq_of_max_even ha hac hb hbc hmax h with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩) <;> decide

/-- 最大値が k 以下（k ≤ 6）の目の組は，a, b, c がそれぞれ 1 以上 k 以下の k³ 通り。 -/
theorem card_m_le {k : ℕ} (hk : k ≤ 6) :
    (outcomes.filter (fun (a, b, c) ↦ m a b c ≤ k)).card = k ^ 3 := by
  rw [show outcomes.filter (fun (a, b, c) ↦ m a b c ≤ k) =
      Finset.Icc 1 k ×ˢ Finset.Icc 1 k ×ˢ Finset.Icc 1 k by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter]
    simp only [outcomes, m, Finset.mem_product, Finset.mem_Icc]
    omega]
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  ring

/-- m = k（k ≤ 6）となる目の組は，最大値が k 以下の組から k - 1 以下の組を除いた
k³ - (k - 1)³ 通り。 -/
theorem card_m_eq {k : ℕ} (hk : k ≤ 6) :
    (outcomes.filter (fun (a, b, c) ↦ m a b c = k)).card = k ^ 3 - (k - 1) ^ 3 := by
  have hsub : outcomes.filter (fun (a, b, c) ↦ m a b c ≤ k - 1) ⊆
      outcomes.filter (fun (a, b, c) ↦ m a b c ≤ k) := by
    rintro ⟨a, b, c⟩
    simp only [Finset.mem_filter]
    exact And.imp_right fun h ↦ by omega
  rw [show outcomes.filter (fun (a, b, c) ↦ m a b c = k) =
      outcomes.filter (fun (a, b, c) ↦ m a b c ≤ k) \
        outcomes.filter (fun (a, b, c) ↦ m a b c ≤ k - 1) by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    simp only [outcomes, m, Finset.mem_product, Finset.mem_Icc]
    omega,
    Finset.card_sdiff_of_subset hsub, card_m_le hk, card_m_le (by omega)]

/-- m が偶数となる目の組は，m = 2, 4, 6 となる組を合わせたもの。 -/
theorem filter_even_m :
    outcomes.filter (fun (a, b, c) ↦ Even (m a b c)) =
      outcomes.filter (fun (a, b, c) ↦ m a b c = 2) ∪
        outcomes.filter (fun (a, b, c) ↦ m a b c = 4) ∪
          outcomes.filter (fun (a, b, c) ↦ m a b c = 6) := by
  ext ⟨a, b, c⟩
  simp only [Finset.mem_union, Finset.mem_filter]
  simp only [outcomes, m, Finset.mem_product, Finset.mem_Icc, Nat.even_iff]
  omega

/-- m が偶数となる目の組は (2³ - 1³) + (4³ - 3³) + (6³ - 5³) = 135 通り。 -/
theorem card_even_m : (outcomes.filter (fun (a, b, c) ↦ Even (m a b c))).card = 135 := by
  have hdisj {i j : ℕ} (hij : i ≠ j) :
      Disjoint (outcomes.filter (fun (a, b, c) ↦ m a b c = i))
        (outcomes.filter (fun (a, b, c) ↦ m a b c = j)) := by
    rw [Finset.disjoint_filter]
    rintro ⟨a, b, c⟩ - hi hj
    exact hij (hi.symm.trans hj)
  rw [filter_even_m, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨hdisj (by norm_num), hdisj (by norm_num)⟩),
    Finset.card_union_of_disjoint (hdisj (by norm_num)), card_m_eq (by norm_num),
    card_m_eq (by norm_num), card_m_eq (by norm_num)]
  norm_num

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

namespace Alt.ModThree

/-! ### 別解（3 で割った余り）

x が整数となるための必要条件として，3 ∣ a + b + c だけを使う（2 で割った余りは使わない）。
最大の目を c とすると，a + b を 3 で割った余りが決まるので，候補を書き出して直接確かめる。
c = 2 のときは目の組が少ないので，すべて直接確かめる。 -/

/-- c = 6，1 ≤ a, b ≤ 6 で 3ab·6 ∣ (a + b + 6)² となるのは (a, b) = (2, 4), (4, 2)：
3 ∣ a + b + 6 より a + b = 3, 6, 9, 12 で，その 12 通りの (a, b) のうち 18ab ∣ (a + b + 6)² と
なるのは (2, 4), (4, 2)。 -/
theorem eq_of_max_six {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 6) (hb : 1 ≤ b) (hb' : b ≤ 6)
    (h : 3 * a * b * 6 ∣ (a + b + 6) ^ 2) : a = 2 ∧ b = 4 ∨ a = 4 ∧ b = 2 := by
  have h3 := three_dvd_sum h
  rcases (by omega : b = 3 - a ∧ a ≤ 2 ∨ b = 6 - a ∧ a ≤ 5 ∨ b = 9 - a ∧ 3 ≤ a ∨
      a = 6 ∧ b = 6) with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · interval_cases a <;> revert h <;> decide
  · interval_cases a <;> revert h <;> decide
  · interval_cases a <;> revert h <;> decide
  · revert h; decide

/-- c = 4，1 ≤ a, b ≤ 4 で 3ab·4 ∣ (a + b + 4)² となるのは (a, b) = (1, 1)：
3 ∣ a + b + 4 より a + b = 2, 5, 8 で，その 6 通りの (a, b) のうち 12ab ∣ (a + b + 4)² と
なるのは (1, 1)。 -/
theorem eq_of_max_four {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) (hb : 1 ≤ b) (hb' : b ≤ 4)
    (h : 3 * a * b * 4 ∣ (a + b + 4) ^ 2) : a = 1 ∧ b = 1 := by
  have h3 := three_dvd_sum h
  rcases (by omega : a = 1 ∧ b = 1 ∨ b = 5 - a ∧ a ≤ 4 ∨ a = 4 ∧ b = 4) with
    ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · simp
  · interval_cases a <;> revert h <;> decide
  · revert h; decide

/-- c = 2，1 ≤ a, b ≤ 2 で 3ab·2 ∣ (a + b + 2)² となることはない：(a, b) の 4 通りを直接
確かめると，6ab ∣ (a + b + 2)² となるものはない。 -/
theorem not_max_two {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 2) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (h : 3 * a * b * 2 ∣ (a + b + 2) ^ 2) : False := by
  rcases (by omega : a = 1 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 ∨ a = 2 ∧ b = 2) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert h <;> decide

/-- 最大の目 c が偶数（c = 2, 4, 6，1 ≤ a, b ≤ c）で 3abc ∣ (a + b + c)² となるのは
(a, b, c) = (1, 1, 4), (2, 4, 6), (4, 2, 6)。 -/
theorem eq_of_max_even {a b c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hb : 1 ≤ b) (hbc : b ≤ c)
    (hc : c = 2 ∨ c = 4 ∨ c = 6) (h : 3 * a * b * c ∣ (a + b + c) ^ 2) :
    a = 1 ∧ b = 1 ∧ c = 4 ∨ a = 2 ∧ b = 4 ∧ c = 6 ∨ a = 4 ∧ b = 2 ∧ c = 6 := by
  rcases hc with rfl | rfl | rfl
  · exact (not_max_two ha hac hb hbc h).elim
  · obtain ⟨rfl, rfl⟩ := eq_of_max_four ha hac hb hbc h
    simp
  · rcases eq_of_max_six ha hac hb hbc h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- m = 6 で 3abc ∣ (a + b + c)² となる目の組は {2, 4, 6} の並べ替え 6 通り。 -/
theorem filter_part2 :
    outcomes.filter (fun (a, b, c) ↦ m a b c = 6 ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(2, 4, 6), (2, 6, 4), (4, 2, 6), (4, 6, 2), (6, 2, 4), (6, 4, 2)} := by
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter]
  simp only [outcomes, m, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hc'⟩, hm, h⟩
    rcases (by omega : a = 6 ∨ b = 6 ∨ c = 6) with rfl | rfl | rfl
    · rcases eq_of_max_six hb hb' hc hc' (dvd_rotate.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases eq_of_max_six hc hc' ha ha' (dvd_rotate.1 (dvd_rotate.1 h)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases eq_of_max_six ha ha' hb hb' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- m が偶数で 3abc ∣ (a + b + c)² となる目の組は，{1, 1, 4} の並べ替え 3 通りと
{2, 4, 6} の並べ替え 6 通り。 -/
theorem filter_part3 :
    outcomes.filter (fun (a, b, c) ↦ Even (m a b c) ∧ 3 * a * b * c ∣ (a + b + c) ^ 2) =
      {(1, 1, 4), (1, 4, 1), (4, 1, 1),
        (2, 4, 6), (2, 6, 4), (4, 2, 6), (4, 6, 2), (6, 2, 4), (6, 4, 2)} := by
  ext ⟨a, b, c⟩
  simp only [Finset.mem_filter]
  simp only [outcomes, m, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Nat.even_iff]
  constructor
  · rintro ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hc'⟩, hm, h⟩
    rcases (by omega : (b ≤ a ∧ c ≤ a ∧ (a = 2 ∨ a = 4 ∨ a = 6)) ∨
        (c ≤ b ∧ a ≤ b ∧ (b = 2 ∨ b = 4 ∨ b = 6)) ∨
        (a ≤ c ∧ b ≤ c ∧ (c = 2 ∨ c = 4 ∨ c = 6))) with
      ⟨hba, hca, hmax⟩ | ⟨hcb, hab, hmax⟩ | ⟨hac, hbc, hmax⟩
    · rcases eq_of_max_even hb hba hc hca hmax (dvd_rotate.1 h) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rcases eq_of_max_even hc hcb ha hab hmax (dvd_rotate.1 (dvd_rotate.1 h)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rcases eq_of_max_even ha hac hb hbc hmax h with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩) <;> decide

/-- (2) 別解（3 で割った余り）：m = 6 であって，x が整数である確率は 1/36。 -/
theorem part2 : prob (fun (a, b, c) ↦ m a b c = 6 ∧ ∃ n : ℤ, x a b c = n) = 1 / 36 := by
  rw [prob_congr (E' := fun (a, b, c) ↦ m a b c = 6 ∧ 3 * a * b * c ∣ (a + b + c) ^ 2)
    (by rintro ⟨a, b, c⟩ ht; simp only [x_isInt_iff_of_mem ht]), prob_eq_card,
    filter_part2]
  norm_num

/-- (3) 別解（3 で割った余り）：m が偶数であったとき，x が整数である条件つき確率は 1/15。 -/
theorem part3 :
    prob (fun (a, b, c) ↦ Even (m a b c) ∧ ∃ n : ℤ, x a b c = n) /
      prob (fun (a, b, c) ↦ Even (m a b c)) = 1 / 15 := by
  rw [prob_congr (E' := fun (a, b, c) ↦ Even (m a b c) ∧ 3 * a * b * c ∣ (a + b + c) ^ 2)
    (by rintro ⟨a, b, c⟩ ht; simp only [x_isInt_iff_of_mem ht]), prob_eq_card,
    filter_part3, prob_eq_card, card_even_m]
  norm_num

end Alt.ModThree

end NyushiMath.Osaka.Y2026.Science.Problem05
