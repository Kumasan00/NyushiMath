module

public import Mathlib

/-!
# 硬貨で並べる白玉と黒玉（九州大学 2026年度入試 理系 第3問・文系 第4問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Common/CoinAndBalls/README.md)

硬貨を m 回投げた結果を `ω : Fin m → Bool` で表す。`ω i` は i + 1 回目の結果で，表を `true`，
裏を `false` とする。玉の並びは左から順に並べたリスト `List Ball`（先頭が左端の玉）で表す。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Common.CoinAndBalls

open Finset

/-- 玉の色：白玉（`white`）か黒玉（`black`）。 -/
inductive Ball
  | white
  | black
  deriving DecidableEq

/-- 硬貨を1回投げて置く玉：表（`true`）なら白玉を2つ，裏（`false`）なら黒玉を1つ。 -/
def place : Bool → List Ball
  | true => [.white, .white]
  | false => [.black]

/-- 硬貨の結果の列 l（先頭が1回目）の順に，置く玉を左から右に並べた玉の列（先頭が左端）。 -/
def balls (l : List Bool) : List Ball := l.flatMap place

/-- 玉の列 bs の左から k 番目（k ≥ 1）の玉が黒である（k 番目の玉がないときは成り立たない）。 -/
def Black (bs : List Ball) (k : ℕ) : Prop := bs[k - 1]? = some .black

instance (bs : List Ball) (k : ℕ) : Decidable (Black bs k) :=
  inferInstanceAs (Decidable (_ = _))

/-- 硬貨を m 回投げて結果が ω となる確率：各回の確率（表は r，裏は 1 - r）の積。 -/
def weight (r : ℝ) {m : ℕ} (ω : Fin m → Bool) : ℝ := ∏ i, if ω i then r else 1 - r

/-- 硬貨を m 回投げたとき，並んだ玉の列が条件 E を満たす確率：そうなる結果の列 ω それぞれの
確率の和。 -/
def prob (r : ℝ) (m : ℕ) (E : List Ball → Prop) [DecidablePred E] : ℝ :=
  ∑ ω : Fin m → Bool with E (balls (List.ofFn ω)), weight r ω

/-- p_n：n + 2 回硬貨を投げたとき，左から n，n + 1，n + 2 番目の玉がすべて黒である確率。 -/
def p (r : ℝ) (n : ℕ) : ℝ :=
  prob r (n + 2) fun bs ↦ Black bs n ∧ Black bs (n + 1) ∧ Black bs (n + 2)

/-- 問題文の例：結果が順に「裏，表，表」であれば，左から順に「黒，白，白，白，白」と並ぶ。 -/
theorem balls_example :
    balls [false, true, true] = [.black, .white, .white, .white, .white] := rfl

/-- 1回投げるごとに玉は1つ以上置かれるので，m 回投げると玉は m 個以上並ぶ。 -/
theorem length_le_length_balls (l : List Bool) : l.length ≤ (balls l).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have : 1 ≤ (place b).length := by cases b <;> simp [place]
    simp only [balls, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- 1回目の硬貨で場合分けする：m + 1 回投げて玉の列が E を満たす確率は，1回目が裏（確率 1 - r）で
黒玉1つの後に残り m 回の玉が続く場合と，1回目が表（確率 r）で白玉2つの後に残り m 回の玉が続く
場合の和。 -/
theorem prob_succ (r : ℝ) (m : ℕ) (E : List Ball → Prop) [DecidablePred E] :
    prob r (m + 1) E = (1 - r) * prob r m (fun bs ↦ E (.black :: bs)) +
      r * prob r m (fun bs ↦ E (.white :: .white :: bs)) := by
  simp only [prob, Finset.sum_filter, Finset.mul_sum]
  rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun ω _ ↦ ?_ <;>
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      balls, List.flatMap_cons, place, weight, Fin.prod_univ_succ, List.cons_append,
      List.nil_append] <;> split_ifs <;> simp_all

/-- 最後の1回が影響しない事象の確率：m 回投げた後に何が出ても E の成否が変わらなければ，
m + 1 回投げて E を満たす確率は m 回投げて E を満たす確率に等しい。 -/
theorem prob_succ_eq (r : ℝ) (m : ℕ) (E : List Ball → Prop) [DecidablePred E]
    (hE : ∀ l : List Bool, l.length = m → ∀ b, (E (balls (l ++ [b])) ↔ E (balls l))) :
    prob r (m + 1) E = prob r m E := by
  simp only [prob, Finset.sum_filter]
  rw [← (Fin.snocEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
    weight, Fin.prod_univ_castSucc, List.concat_eq_append, hE _ List.length_ofFn]
  split_ifs <;> first | ring1 | simp_all

/-- 同じ事象の確率は等しい。 -/
theorem prob_congr (r : ℝ) (m : ℕ) (E F : List Ball → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ bs, E bs ↔ F bs) : prob r m E = prob r m F :=
  Finset.sum_congr (Finset.filter_congr fun _ _ ↦ h _) fun _ _ ↦ rfl

/-- 起こらない事象の確率は 0。 -/
theorem prob_eq_zero (r : ℝ) (m : ℕ) (E : List Ball → Prop) [DecidablePred E]
    (h : ∀ bs, ¬E bs) : prob r m E = 0 := by
  simp [prob, h]

/-- 硬貨を投げないとき，玉の列は空で，空の列について成り立つ事象の確率は 1。 -/
theorem prob_zero (r : ℝ) (E : List Ball → Prop) [DecidablePred E] (h : E []) :
    prob r 0 E = 1 := by
  simp [prob, weight, balls, h]

/-- 1回目が表のとき E が成り立たなければ，m + 1 回投げて E を満たす確率は，1回目が裏で
残り m 回の玉が続く場合だけになる。 -/
theorem prob_succ_of_white (r : ℝ) (m : ℕ) (E : List Ball → Prop) [DecidablePred E]
    (h : ∀ bs, ¬E (.white :: .white :: bs)) :
    prob r (m + 1) E = (1 - r) * prob r m (fun bs ↦ E (.black :: bs)) := by
  rw [prob_succ, prob_eq_zero _ _ _ h, mul_zero, add_zero]

/-- 左端が黒玉なら，左から1番目の玉は黒。 -/
theorem black_black_one (bs : List Ball) : Black (.black :: bs) 1 := by
  simp [Black]

/-- 左端に白玉が2つあれば，左から1番目の玉は黒でない。 -/
theorem not_black_white_one (bs : List Ball) : ¬Black (.white :: .white :: bs) 1 := by
  simp [Black]

/-- 左端に白玉が2つあれば，左から2番目の玉は黒でない。 -/
theorem not_black_white_two (bs : List Ball) : ¬Black (.white :: .white :: bs) 2 := by
  simp [Black]

/-- k 番目の玉が列 bs の中にあれば（1 ≤ k ≤ bs の長さ），右に玉を足しても k 番目の玉は
変わらない。 -/
theorem black_append (bs cs : List Ball) (k : ℕ) (hk : 1 ≤ k) (h : k ≤ bs.length) :
    Black (bs ++ cs) k ↔ Black bs k := by
  unfold Black
  rw [List.getElem?_append_left (by omega)]

/-- 1回だけ投げて左から1番目の玉が黒である確率は 1 - r（1回目が裏）。 -/
theorem prob_black_one (r : ℝ) : prob r 1 (fun bs ↦ Black bs 1) = 1 - r := by
  rw [prob_succ_of_white _ _ _ not_black_white_one, prob_zero _ _ (black_black_one []), mul_one]

/-- 2回投げて左から1，2番目の玉がともに黒である確率は (1 - r)²（2回とも裏）。 -/
theorem prob_black_one_two (r : ℝ) :
    prob r 2 (fun bs ↦ Black bs 1 ∧ Black bs 2) = (1 - r) ^ 2 := by
  rw [prob_succ_of_white _ _ _ fun bs h ↦ not_black_white_one bs h.1,
    prob_congr _ _ _ (fun bs ↦ Black bs 1) fun bs ↦ by simp [Black], prob_black_one]
  ring

/-- p₁ = (1 - r)³（3回とも裏）。 -/
theorem p_one (r : ℝ) : p r 1 = (1 - r) ^ 3 := by
  rw [p, prob_succ_of_white _ _ _ fun bs h ↦ not_black_white_one bs h.1,
    prob_congr _ _ _ (fun bs ↦ Black bs 1 ∧ Black bs 2) fun bs ↦ by simp [Black],
    prob_black_one_two]
  ring

/-- p₂ = (1 - r) p₁：1回目が表だと2番目の玉が白になるので1回目は裏で，残り3回で左から
1，2，3番目の玉がすべて黒になる。 -/
theorem p_two (r : ℝ) : p r 2 = (1 - r) * p r 1 := by
  rw [p, prob_succ_of_white _ _ _ fun bs h ↦ not_black_white_two bs h.1, p]
  exact congrArg _ (prob_congr _ _ _ _ fun bs ↦ by simp [Black])

/-- (1) p₁ = (1 - r)³，p₂ = (1 - r)⁴。 -/
theorem part1 (r : ℝ) (_hr₀ : 0 < r) (_hr₁ : r < 1) :
    p r 1 = (1 - r) ^ 3 ∧ p r 2 = (1 - r) ^ 4 := by
  refine ⟨p_one r, ?_⟩
  rw [p_two, p_one]
  ring

/-- (2) n ≥ 2 のとき，n + 2 回硬貨を投げて左から 1，n，n + 1，n + 2 番目の玉がすべて黒である
確率は (1 - r) p_{n-1}。 -/
theorem part2 (r : ℝ) (_hr₀ : 0 < r) (_hr₁ : r < 1) (n : ℕ) (hn : 2 ≤ n) :
    prob r (n + 2) (fun bs ↦ Black bs 1 ∧ Black bs n ∧ Black bs (n + 1) ∧ Black bs (n + 2)) =
      (1 - r) * p r (n - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [prob_succ_of_white _ _ _ fun bs h ↦ not_black_white_one bs h.1,
    show j + 2 - 1 = j + 1 by omega, p]
  exact congrArg _ (prob_congr _ _ _ _ fun bs ↦ by simp [Black])

/-- 1回目が表の場合：白玉2つの後に続く残り n + 1 回（n = j + 3）の玉の列で，もとの
n，n + 1，n + 2 番目は j + 1，j + 2，j + 3 番目にあたり，j + 3 番目までの玉は最初の j + 3 回で
決まるので，その確率は p_{n-2}。 -/
theorem prob_white_tail (r : ℝ) (j : ℕ) :
    prob r (j + 4) (fun bs ↦ Black (.white :: .white :: bs) (j + 3) ∧
      Black (.white :: .white :: bs) (j + 4) ∧ Black (.white :: .white :: bs) (j + 5)) =
      p r (j + 1) := by
  rw [prob_congr _ _ _ (fun bs ↦ Black bs (j + 1) ∧ Black bs (j + 2) ∧ Black bs (j + 3))
    fun bs ↦ by simp [Black], p, prob_succ_eq]
  intro l hl b
  have := length_le_length_balls l
  simp only [balls, List.flatMap_append] at this ⊢
  rw [black_append _ _ _ (by omega) (by omega), black_append _ _ _ (by omega) (by omega),
    black_append _ _ _ (by omega) (by omega)]

/-- (3) n ≥ 3 のとき，p_n = (1 - r) p_{n-1} + r p_{n-2}。 -/
theorem part3 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 3 ≤ n) :
    p r n = (1 - r) * p r (n - 1) + r * p r (n - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  -- 1回目が裏の場合は (2) の事象と同じ
  have h := part2 r hr₀ hr₁ (j + 3) (by omega)
  rw [prob_succ_of_white _ _ _ fun bs h ↦ not_black_white_one bs h.1,
    prob_congr _ _ _ (fun bs ↦ Black (.black :: bs) (j + 3) ∧ Black (.black :: bs) (j + 4) ∧
      Black (.black :: bs) (j + 5)) fun bs ↦ by simp [Black]] at h
  rw [p, prob_succ, h, show j + 3 - 2 = j + 1 by omega, ← prob_white_tail]

/-- (3) の漸化式を n + 2 について書いたもの（n ≥ 1）。 -/
theorem p_add_two (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r (n + 2) = (1 - r) * p r (n + 1) + r * p r n := by
  simpa using part3 r hr₀ hr₁ (n + 2) (by omega)

/-- 漸化式の変形：p_{n+2} - p_{n+1} = -r(p_{n+1} - p_n)。 -/
theorem p_sub_rec (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r (n + 2) - p r (n + 1) = -r * (p r (n + 1) - p r n) := by
  rw [p_add_two r hr₀ hr₁ n hn]
  ring

/-- 漸化式の変形：p_{n+2} + r p_{n+1} = p_{n+1} + r p_n。 -/
theorem p_add_rec (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r (n + 2) + r * p r (n + 1) = p r (n + 1) + r * p r n := by
  rw [p_add_two r hr₀ hr₁ n hn]
  ring

/-- p_{n+1} - p_n = (p₂ - p₁)(-r)ⁿ⁻¹ = (1 - r)³(-r)ⁿ（n ≥ 1）。 -/
theorem p_sub (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r (n + 1) - p r n = (1 - r) ^ 3 * (-r) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h₁, h₂⟩ := part1 r hr₀ hr₁
    rw [h₂, h₁]
    ring
  | succ n hn ih =>
    rw [p_sub_rec r hr₀ hr₁ n hn, ih]
    ring

/-- p_{n+1} + r p_n = p₂ + r p₁ = (1 - r)³（n ≥ 1）。 -/
theorem p_add (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r (n + 1) + r * p r n = (1 - r) ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h₁, h₂⟩ := part1 r hr₀ hr₁
    rw [h₂, h₁]
    ring
  | succ n hn ih =>
    rw [p_add_rec r hr₀ hr₁ n hn, ih]

/-- (4) p_n = (1 - r)³{1 - (-r)ⁿ}/(1 + r)。 -/
theorem part4 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r n = (1 - r) ^ 3 * (1 - (-r) ^ n) / (1 + r) := by
  -- 2つの変形の結果を辺々引く
  have h : (1 + r) * p r n = (1 - r) ^ 3 * (1 - (-r) ^ n) := by
    linear_combination p_add r hr₀ hr₁ n hn - p_sub r hr₀ hr₁ n hn
  rw [← h, mul_div_cancel_left₀ _ (by positivity)]

namespace Alt.FixedPoint

/-- 隣接2項間の漸化式 p_{n+1} = -r p_n + (1 - r)³（n ≥ 1）。 -/
theorem p_succ (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r (n + 1) = -r * p r n + (1 - r) ^ 3 := by
  linear_combination p_add r hr₀ hr₁ n hn

/-- c = (1 - r)³/(1 + r)（c = -rc + (1 - r)³ の解）を引くと，
p_{n+1} - c = -r(p_n - c)（n ≥ 1）。 -/
theorem p_sub_fixed (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r (n + 1) - (1 - r) ^ 3 / (1 + r) = -r * (p r n - (1 - r) ^ 3 / (1 + r)) := by
  have : 1 + r ≠ 0 := by positivity
  rw [p_succ r hr₀ hr₁ n hn]
  field_simp
  ring

/-- 数列 {p_n - c} は公比 -r の等比数列：p_{k+1} - c = (-r)ᵏ(p₁ - c)。 -/
theorem p_sub_fixed_eq (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (k : ℕ) :
    p r (k + 1) - (1 - r) ^ 3 / (1 + r) = (-r) ^ k * (p r 1 - (1 - r) ^ 3 / (1 + r)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [p_sub_fixed r hr₀ hr₁ (k + 1) (by omega), ih]
    ring

/-- (4) 別解（隣接2項間漸化式）：p_n = (1 - r)³{1 - (-r)ⁿ}/(1 + r)。 -/
theorem part4 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r n = (1 - r) ^ 3 * (1 - (-r) ^ n) / (1 + r) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : 1 + r ≠ 0 := by positivity
  have h := p_sub_fixed_eq r hr₀ hr₁ k
  rw [(part1 r hr₀ hr₁).1] at h
  rw [eq_sub_iff_add_eq.mp h.symm |>.symm]
  field_simp
  ring

end Alt.FixedPoint

namespace Alt.Difference

/-- 階差 p_{i+2} - p_{i+1} = (1 - r)³(-r)^{i+1} を足し合わせて，
p_{k+1} = (1 - r)³ Σ_{i=0}^{k} (-r)ⁱ。 -/
theorem p_eq_sum (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (k : ℕ) :
    p r (k + 1) = (1 - r) ^ 3 * ∑ i ∈ range (k + 1), (-r) ^ i := by
  have h := Finset.sum_range_sub (fun i ↦ p r (i + 1)) k
  rw [Finset.sum_congr rfl fun i _ ↦ p_sub r hr₀ hr₁ (i + 1) (by omega),
    (part1 r hr₀ hr₁).1] at h
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, h]
  ring

/-- (4) 別解（階差数列）：p_n = (1 - r)³{1 - (-r)ⁿ}/(1 + r)。 -/
theorem part4 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) (n : ℕ) (hn : 1 ≤ n) :
    p r n = (1 - r) ^ 3 * (1 - (-r) ^ n) / (1 + r) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h₁ : -r - 1 ≠ 0 := by linarith
  have h₂ : 1 + r ≠ 0 := by linarith
  rw [p_eq_sum r hr₀ hr₁ k, geom_sum_eq (by linarith : -r ≠ 1)]
  field_simp
  ring

end Alt.Difference

end NyushiMath.Kyushu.Y2026.Common.CoinAndBalls
