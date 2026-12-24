module

public import Mathlib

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

/-- (i) (1)(2)(3)(4) 1 日目から 3 日目までの 3 日間の練習回数の分散は 200/3，(5)(6) 1 日目から 4 日目までの
4 日間の練習回数の分散は 50。 -/
theorem part1 : variance (fun i : Fin 3 ↦ data i.castSucc) = 200 / 3 ∧ variance data = 50 := by
  sorry

/-! ### (ii) -/

/-- 連立不等式 log_x y + 3 log_y x ≦ 4，2 ≦ x ≦ 4，y > 1 の表す領域。 -/
def region : Set (ℝ × ℝ) :=
  {(x, y) | logb x y + 3 * logb y x ≤ 4 ∧ 2 ≤ x ∧ x ≤ 4 ∧ 1 < y}

/-- (ii) (7)(8) 点 (x, y) が領域を動くとき，x + y の最大値は 68。 -/
theorem part2 : IsGreatest ((fun (x, y) ↦ x + y) '' region) 68 := by
  sorry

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

/-- (iii) n ≧ 1 のとき，(9)(10)(11)(12)(13) aₙ = (1/12)n² + (1/4)n，
(14)(15)(16)(17)(18)(19)(20)(21) ∑ₖ₌₁ⁿ aₖ = (1/36)n³ + (1/6)n² + (5/36)n。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / 12 * n ^ 2 + 1 / 4 * n ∧
      ∑ k ∈ Finset.Icc 1 n, a k = 1 / 36 * n ^ 3 + 1 / 6 * n ^ 2 + 5 / 36 * n := by
  sorry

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

/-- (iv) (22) r は q であるための必要条件でも十分条件でもない。(23) p は「q かつ r の否定」であるための
必要十分条件である。(24) p の否定は「q または r」の否定であるための必要条件であるが十分条件でない。 -/
theorem part4 :
    (¬IsNecessary r q ∧ ¬IsSufficient r q) ∧
    (IsNecessary p (fun x ↦ q x ∧ ¬r x) ∧ IsSufficient p (fun x ↦ q x ∧ ¬r x)) ∧
    (IsNecessary (fun x ↦ ¬p x) (fun x ↦ ¬(q x ∨ r x)) ∧
      ¬IsSufficient (fun x ↦ ¬p x) (fun x ↦ ¬(q x ∨ r x))) := by
  sorry

/-! ### (v) -/

/-- (v) の対象：0 ≦ θ < 2π のとき，cos 3θ - 6cos² θ + 5 = 0 を満たす cos θ の値全体。 -/
def cosValues : Set ℝ :=
  {c | ∃ θ ∈ Set.Ico 0 (2 * π), cos (3 * θ) - 6 * cos θ ^ 2 + 5 = 0 ∧ cos θ = c}

/-- (v) 方程式を満たす cos θ の値は 1 と (1 - √21)/4。 -/
theorem part5 : cosValues = {1, (1 - √21) / 4} := by
  sorry

end NyushiMath.Keio.Y2026.Commerce.Problem01
