module

public import Mathlib
import NyushiMath.Lib.Sum

/-!
# 慶應義塾大学 2026年度入試 商学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Commerce/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Commerce.Problem01

open Real

/-! ### (i) -/

/-- 1 日目から 4 日目までの練習回数 100，110，90，100 からなるデータ。 -/
def data : Fin 4 → ℝ := ![100, 110, 90, 100]

/-- n 個の値からなるデータの平均値。 -/
noncomputable def mean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- n 個の値からなるデータの分散：偏差（平均値との差）の 2 乗の平均値。 -/
noncomputable def variance {n : ℕ} (x : Fin n → ℝ) : ℝ := mean fun i ↦ (x i - mean x) ^ 2

/-- 1 日目から 3 日目までの 3 日間の練習回数の平均値は 100。 -/
theorem mean_three : mean (fun i : Fin 3 ↦ data i.castSucc) = 100 := by
  simp only [mean, data, Fin.sum_univ_three]
  norm_num

/-- 1 日目から 4 日目までの 4 日間の練習回数の平均値は 100。 -/
theorem mean_four : mean data = 100 := by
  simp only [mean, data, Fin.sum_univ_four]
  norm_num

/-- (i) (1)(2)(3)(4) 1 日目から 3 日目までの 3 日間の練習回数の分散は 200/3，(5)(6) 1 日目から 4 日目までの
4 日間の練習回数の分散は 50。 -/
theorem part1 : variance (fun i : Fin 3 ↦ data i.castSucc) = 200 / 3 ∧ variance data = 50 := by
  constructor
  · rw [variance, mean_three]
    simp only [mean, data, Fin.sum_univ_three]
    norm_num
  · rw [variance, mean_four]
    simp only [mean, data, Fin.sum_univ_four]
    norm_num

/-! ### (ii) -/

/-- 連立不等式 log_x y + 3 log_y x ≦ 4，2 ≦ x ≦ 4，y > 1 の表す領域。 -/
def region : Set (ℝ × ℝ) :=
  {(x, y) | logb x y + 3 * logb y x ≤ 4 ∧ 2 ≤ x ∧ x ≤ 4 ∧ 1 < y}

/-- x > 1，y > 1 のとき，log_x y + 3 log_y x ≦ 4 ⇔ 1 ≦ log_x y ≦ 3
（log_y x = 1/log_x y とし，log_x y > 0 を掛けて因数分解する）。 -/
theorem logb_add_le_iff {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    logb x y + 3 * logb y x ≤ 4 ↔ 1 ≤ logb x y ∧ logb x y ≤ 3 := by
  have hu : 0 < logb x y := logb_pos hx hy
  rw [← inv_logb x y]
  generalize logb x y = u at hu ⊢
  have h : u + 3 * u⁻¹ - 4 = (u - 1) * (u - 3) / u := by
    field_simp
    ring
  rw [← sub_nonpos, h, div_le_iff₀ hu, zero_mul]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) (sub_nonpos.2 h₂)

/-- 領域は 2 ≦ x ≦ 4，x ≦ y ≦ x³ で表される。 -/
theorem mem_region_iff {x y : ℝ} :
    (x, y) ∈ region ↔ 2 ≤ x ∧ x ≤ 4 ∧ x ≤ y ∧ y ≤ x ^ 3 := by
  have key (hx : 2 ≤ x) (hy : 1 < y) :
      logb x y + 3 * logb y x ≤ 4 ↔ x ≤ y ∧ y ≤ x ^ 3 := by
    have hx1 : 1 < x := by linarith
    have hy0 : 0 < y := by linarith
    rw [logb_add_le_iff hx1 hy, le_logb_iff_rpow_le hx1 hy0, logb_le_iff_le_rpow hx1 hy0,
      rpow_one]
    norm_cast
  constructor
  · rintro ⟨h, hx₁, hx₂, hy⟩
    exact ⟨hx₁, hx₂, (key hx₁ hy).1 h⟩
  · rintro ⟨hx₁, hx₂, h⟩
    have hy : 1 < y := by linarith [h.1]
    exact ⟨(key hx₁ hy).2 h, hx₁, hx₂, hy⟩

/-- (ii) (7)(8) 点 (x, y) が領域を動くとき，x + y の最大値は 68。 -/
theorem part2 : IsGreatest ((fun (x, y) ↦ x + y) '' region) 68 := by
  constructor
  · exact ⟨(4, 64), mem_region_iff.2 (by norm_num), by norm_num⟩
  · rintro _ ⟨⟨x, y⟩, h, rfl⟩
    obtain ⟨hx₁, hx₂, -, hy⟩ := mem_region_iff.1 h
    have : x ^ 3 ≤ 4 ^ 3 := by gcongr
    change x + y ≤ 68
    linarith

/-! ### (iii) -/

/-- 数列 {aₙ}（n ≧ 1）の条件：(3 - n)/(n + 3) aₙ = -aₙ + n/2。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (3 - n : ℝ) / (n + 3) * a n = -a n + n / 2

/-- 条件を満たす数列が存在する：aₙ = (1/12)n² + (1/4)n は条件を満たす。 -/
theorem exists_seq : ∃ a, Seq a := by
  refine ⟨fun n ↦ 1 / 12 * n ^ 2 + 1 / 4 * n, fun n _ ↦ ?_⟩
  have : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- n ≧ 1 のとき，(3 - n)/(n + 3) + 1 = 6/(n + 3) より aₙ = n(n + 3)/12。 -/
theorem a_eq {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) : a n = n * (n + 3) / 12 := by
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hc : (3 - n : ℝ) / (n + 3) + 1 = 6 / (n + 3) := by
    field_simp
    ring
  have h : 6 / ((n : ℝ) + 3) * a n = n / 2 := by
    rw [← hc]
    linear_combination ha n hn
  field_simp at h
  linear_combination h / 12

/-- (iii) n ≧ 1 のとき，(9)(10)(11)(12)(13) aₙ = (1/12)n² + (1/4)n，
(14)(15)(16)(17)(18)(19)(20)(21) ∑ₖ₌₁ⁿ aₖ = (1/36)n³ + (1/6)n² + (5/36)n。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / 12 * n ^ 2 + 1 / 4 * n ∧
      ∑ k ∈ Finset.Icc 1 n, a k = 1 / 36 * n ^ 3 + 1 / 6 * n ^ 2 + 5 / 36 * n := by
  refine ⟨by rw [a_eq ha hn]; ring, ?_⟩
  calc ∑ k ∈ Finset.Icc 1 n, a k
      = ∑ k ∈ Finset.Icc 1 n, (1 / 12 * (k : ℝ) ^ 2 + 1 / 4 * k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [a_eq ha (Finset.mem_Icc.1 hk).1]; ring
    _ = 1 / 12 * (n * (n + 1) * (2 * n + 1) / 6) + 1 / 4 * (n * (n + 1) / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          NyushiMath.sum_Icc_sq, NyushiMath.sum_Icc_id]
    _ = 1 / 36 * n ^ 3 + 1 / 6 * n ^ 2 + 5 / 36 * n := by ring

/-! ### (iv) -/

/-- 条件 p：|x| ≦ 1。 -/
def p (x : ℝ) : Prop := |x| ≤ 1

/-- 条件 q：x² + x - 2 ≦ 0。 -/
def q (x : ℝ) : Prop := x ^ 2 + x - 2 ≤ 0

/-- 条件 r：x < -1。 -/
def r (x : ℝ) : Prop := x < -1

/-- 条件 s は条件 t であるための必要条件である：t を満たす実数 x はすべて s を満たす。 -/
def IsNecessary (s t : ℝ → Prop) : Prop := ∀ x, t x → s x

/-- 条件 s は条件 t であるための十分条件である：s を満たす実数 x はすべて t を満たす。 -/
def IsSufficient (s t : ℝ → Prop) : Prop := ∀ x, s x → t x

/-- p は -1 ≦ x ≦ 1。 -/
theorem p_iff {x : ℝ} : p x ↔ -1 ≤ x ∧ x ≤ 1 := abs_le

/-- q は (x + 2)(x - 1) ≦ 0，つまり -2 ≦ x ≦ 1。 -/
theorem q_iff {x : ℝ} : q x ↔ -2 ≤ x ∧ x ≤ 1 := by
  rw [q, show x ^ 2 + x - 2 = (x + 2) * (x - 1) by ring]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- 「q かつ r の否定」は -1 ≦ x ≦ 1，つまり p と同値。 -/
theorem q_and_not_r_iff {x : ℝ} : q x ∧ ¬r x ↔ p x := by
  rw [q_iff, p_iff, r, not_lt]
  constructor
  · rintro ⟨⟨-, h₁⟩, h₂⟩
    exact ⟨h₂, h₁⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨by linarith, h₂⟩, h₁⟩

/-- 「q または r」の否定は x > 1。 -/
theorem not_q_or_r_iff {x : ℝ} : ¬(q x ∨ r x) ↔ 1 < x := by
  rw [q_iff, r, not_or, not_and, not_le, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact h₁ (by linarith)
  · intro h
    exact ⟨fun _ ↦ h, by linarith⟩

/-- (iv) (22) r は q であるための必要条件でも十分条件でもない。(23) p は「q かつ r の否定」であるための
必要十分条件である。(24) p の否定は「q または r」の否定であるための必要条件であるが十分条件でない。 -/
theorem part4 :
    (¬IsNecessary r q ∧ ¬IsSufficient r q) ∧
    (IsNecessary p (fun x ↦ q x ∧ ¬r x) ∧ IsSufficient p (fun x ↦ q x ∧ ¬r x)) ∧
    (IsNecessary (fun x ↦ ¬p x) (fun x ↦ ¬(q x ∨ r x)) ∧
      ¬IsSufficient (fun x ↦ ¬p x) (fun x ↦ ¬(q x ∨ r x))) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun x ↦ q_and_not_r_iff.1, fun x ↦ q_and_not_r_iff.2⟩,
    fun x hx ↦ ?_, fun h ↦ ?_⟩
  -- 「q ⇒ r」の反例は x = 0。
  · have : (0 : ℝ) < -1 := h 0 (q_iff.2 (by norm_num))
    norm_num at this
  -- 「r ⇒ q」の反例は x = -3。
  · have := q_iff.1 (h (-3) (by norm_num [r]))
    norm_num at this
  -- x > 1 ならば p でない。
  · have := not_q_or_r_iff.1 hx
    exact fun hp ↦ by linarith [(p_iff.1 hp).2]
  -- 「p の否定 ⇒ (q または r) の否定」の反例は x = -2。
  · have := not_q_or_r_iff.1 (h (-2) fun hp ↦ by linarith [(p_iff.1 hp).1])
    norm_num at this

/-! ### (v) -/

/-- (v) の対象：0 ≦ θ < 2π のとき，cos 3θ - 6cos² θ + 5 = 0 を満たす cos θ の値全体。 -/
def cosValues : Set ℝ :=
  {c | ∃ θ ∈ Set.Ico 0 (2 * π), cos (3 * θ) - 6 * cos θ ^ 2 + 5 = 0 ∧ cos θ = c}

/-- 3 倍角の公式により，方程式は t = cos θ について (t - 1)(4t² - 2t - 5) = 0 となる。 -/
theorem equation_iff (θ : ℝ) : cos (3 * θ) - 6 * cos θ ^ 2 + 5 = 0 ↔
    (cos θ - 1) * (4 * cos θ ^ 2 - 2 * cos θ - 5) = 0 := by
  rw [cos_three_mul]
  constructor <;> intro h <;> linear_combination h

/-- 4t² - 2t - 5 = 0 の解は t = (1 ± √21)/4。 -/
theorem quadratic_iff (t : ℝ) :
    4 * t ^ 2 - 2 * t - 5 = 0 ↔ t = (1 + √21) / 4 ∨ t = (1 - √21) / 4 := by
  have hs : √21 ^ 2 = 21 := sq_sqrt (by norm_num)
  have h : 4 * t ^ 2 - 2 * t - 5 = 4 * ((t - (1 + √21) / 4) * (t - (1 - √21) / 4)) := by
    linear_combination hs / 4
  rw [h, mul_eq_zero_iff_left (by norm_num), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- 4 < √21 < 5。 -/
theorem sqrt_bounds : 4 < √21 ∧ √21 < 5 :=
  ⟨lt_sqrt_of_sq_lt (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- -1 ≦ t ≦ 1 である t は，0 ≦ θ < 2π を満たすある θ の cos θ に等しい。 -/
theorem exists_cos_eq {t : ℝ} (h₁ : -1 ≤ t) (h₂ : t ≤ 1) : ∃ θ ∈ Set.Ico 0 (2 * π), cos θ = t :=
  ⟨arccos t, ⟨arccos_nonneg t, by linarith [arccos_le_pi t, pi_pos]⟩, cos_arccos h₁ h₂⟩

/-- (v) 方程式を満たす cos θ の値は 1 と (1 - √21)/4。 -/
theorem part5 : cosValues = {1, (1 - √21) / 4} := by
  obtain ⟨hs₁, hs₂⟩ := sqrt_bounds
  ext c
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨θ, -, h, rfl⟩
    rcases mul_eq_zero.1 ((equation_iff θ).1 h) with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · refine Or.inr (((quadratic_iff _).1 h).resolve_left fun h ↦ ?_)
      -- (1 + √21)/4 > 1 は不適。
      linarith [cos_le_one θ]
  · intro h
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Set.Ico 0 (2 * π), cos θ = c := by
      rcases h with rfl | rfl <;> exact exists_cos_eq (by linarith) (by linarith)
    refine ⟨θ, hθ, (equation_iff θ).2 (mul_eq_zero.2 ?_), rfl⟩
    exact h.imp sub_eq_zero.2 fun h ↦ (quadratic_iff _).2 (Or.inr h)

/-! ### 別解 -/

namespace Alt.MeanSq

/-- 分散は「2 乗の平均値」-「平均値の 2 乗」に等しい。 -/
theorem variance_eq {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) :
    variance x = mean (fun i ↦ x i ^ 2) - mean x ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hsum : ∑ i, x i = n * mean x := by
    rw [mean]
    field_simp
  rw [variance]
  generalize mean x = m at hsum ⊢
  have h : ∑ i, (x i - m) ^ 2 = ∑ i, x i ^ 2 - n * m ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [mean, mean, h]
  field_simp

/-- (i) 別解（2 乗の平均値と平均値の 2 乗の差）：(1)(2)(3)(4) 3 日間の練習回数の分散は 200/3，
(5)(6) 4 日間の練習回数の分散は 50。 -/
theorem part1 : variance (fun i : Fin 3 ↦ data i.castSucc) = 200 / 3 ∧ variance data = 50 := by
  constructor
  · rw [variance_eq (by norm_num), mean_three]
    simp only [mean, data, Fin.sum_univ_three]
    norm_num
  · rw [variance_eq (by norm_num), mean_four]
    simp only [mean, data, Fin.sum_univ_four]
    norm_num

end Alt.MeanSq

namespace Alt.Telescoping

/-- k(k + 3)/12 を隣り合う 2 項の差に分ける：k(k + 3) = k(k + 1) + 2k で，
k(k + 1) = {k(k + 1)(k + 2) - (k - 1)k(k + 1)}/3，2k = k(k + 1) - (k - 1)k。 -/
theorem term_eq (k : ℝ) :
    k * (k + 3) / 12 = (k * (k + 1) * (k + 2) / 36 + k * (k + 1) / 12) -
      ((k - 1) * k * (k + 1) / 36 + (k - 1) * k / 12) := by
  ring

/-- (iii) 別解（差に分けて和をとる）：n ≧ 1 のとき，(9)(10)(11)(12)(13) aₙ = (1/12)n² + (1/4)n，
(14)(15)(16)(17)(18)(19)(20)(21) ∑ₖ₌₁ⁿ aₖ = (1/36)n³ + (1/6)n² + (5/36)n。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / 12 * n ^ 2 + 1 / 4 * n ∧
      ∑ k ∈ Finset.Icc 1 n, a k = 1 / 36 * n ^ 3 + 1 / 6 * n ^ 2 + 5 / 36 * n := by
  refine ⟨by rw [a_eq ha hn]; ring, ?_⟩
  -- F(k) = k(k + 1)(k + 2)/36 + k(k + 1)/12 とおくと aₖ = F(k) - F(k - 1)。
  let F : ℕ → ℝ := fun k ↦ k * (k + 1) * (k + 2) / 36 + k * (k + 1) / 12
  have hF (k : ℕ) : a (k + 1) = F (k + 1) - F k := by
    rw [a_eq ha k.succ_pos, term_eq]
    simp only [F]
    push_cast
    ring
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right, Nat.add_comm 1, hF]
  rw [Finset.sum_range_sub]
  simp only [F]
  push_cast
  ring

end Alt.Telescoping

end NyushiMath.Keio.Y2026.Commerce.Problem01
