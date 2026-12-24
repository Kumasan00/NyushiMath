module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence

/-!
# 日本医科大学 2026年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem01/README.md)

さいころを n 回投げた結果を `ω : Fin n → Fin 4` で表す（`ω i` は i + 1 回目の結果で，
出た目は `face (ω i)`）。4ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem01

open Finset

/-- 円周上の相異なる 3 定点 A，B，C。 -/
inductive Pt
  | A | B | C
  deriving DecidableEq, Fintype

/-- 時計回りに隣の定点：A，B，C はこの順序で時計回りに並んでいる。 -/
def cw : Pt → Pt
  | .A => .B
  | .B => .C
  | .C => .A

/-- 反時計回りに隣の定点。 -/
def ccw : Pt → Pt
  | .A => .C
  | .B => .A
  | .C => .B

/-- 正四面体のさいころの目：`d : Fin 4` に対応する目は d + 1（1 から 4）。 -/
def face (d : Fin 4) : ℕ := (d : ℕ) + 1

/-- 定点 p にある P の，さいころを 1 回投げた後の位置。［規則 1］1 の目なら時計回りに隣の定点，
［規則 2］2，3 の目なら反時計回りに隣の定点に移動し，［規則 3］4 の目なら移動しない。 -/
def move (p : Pt) (d : Fin 4) : Pt :=
  if face d = 1 then cw p
  else if face d = 2 ∨ face d = 3 then ccw p
  else p

/-- 初めに A にある P の，さいころを n 回投げた結果が ω のときの位置。 -/
def position {n : ℕ} (ω : Fin n → Fin 4) : Pt := (List.ofFn ω).foldl move .A

/-- さいころを n 回投げた後に P が定点 p にある確率：4ⁿ 通りの結果 ω のうち，P が p にあるものの
割合（n = 0 なら初めに p にある確率）。 -/
def prob (n : ℕ) (p : Pt) : ℚ := #{ω : Fin n → Fin 4 | position ω = p} / 4 ^ n

/-- aₙ：さいころを n 回投げた後に P が A にある確率。 -/
def a (n : ℕ) : ℚ := prob n .A

/-- bₙ：さいころを n 回投げた後に P が B にある確率。 -/
def b (n : ℕ) : ℚ := prob n .B

/-- cₙ：さいころを n 回投げた後に P が C にある確率。 -/
def c (n : ℕ) : ℚ := prob n .C

/-- 最後の 1 回の移動で場合分けする：n + 1 回投げた後の位置は，n 回投げた後の位置から，n + 1 回目の
目 d で移動した点。 -/
theorem position_snoc {n : ℕ} (τ : Fin n → Fin 4) (d : Fin 4) :
    position (Fin.snoc τ d : Fin (n + 1) → Fin 4) = move (position τ) d := by
  simp only [position, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- 定点 p に移動するのは，「反時計回りの隣から時計回りに動く」（1 の目）「時計回りの隣から反時計回りに
動く」（2，3 の目）「p で留まる」（4 の目）のいずれかである。 -/
theorem prob_succ (n : ℕ) (p : Pt) :
    prob (n + 1) p = 1 / 4 * prob n p + 1 / 2 * prob n (cw p) + 1 / 4 * prob n (ccw p) := by
  have h0 : ∀ q, move q 0 = p ↔ q = ccw p := by cases p <;> decide
  have h1 : ∀ q, move q 1 = p ↔ q = cw p := by cases p <;> decide
  have h2 : ∀ q, move q 2 = p ↔ q = cw p := by cases p <;> decide
  have h3 : ∀ q, move q 3 = p ↔ q = p := by cases p <;> decide
  simp only [prob, NyushiMath.card_filter_snoc, position_snoc, Fin.sum_univ_four, h0, h1, h2, h3]
  push_cast
  ring

/-- 問1 (ア)〜(カ) aₙ₊₁ = (1/4)aₙ + (1/2)bₙ + (1/4)cₙ，
(キ)〜(シ) bₙ₊₁ = (1/4)aₙ + (1/4)bₙ + (1/2)cₙ，
(ス)〜(ツ) cₙ₊₁ = (1/2)aₙ + (1/4)bₙ + (1/4)cₙ。 -/
theorem part1 (n : ℕ) :
    a (n + 1) = 1 / 4 * a n + 1 / 2 * b n + 1 / 4 * c n ∧
    b (n + 1) = 1 / 4 * a n + 1 / 4 * b n + 1 / 2 * c n ∧
    c (n + 1) = 1 / 2 * a n + 1 / 4 * b n + 1 / 4 * c n := by
  have hb : b (n + 1) = 1 / 4 * b n + 1 / 2 * c n + 1 / 4 * a n := prob_succ n .B
  have hc : c (n + 1) = 1 / 4 * c n + 1 / 2 * a n + 1 / 4 * b n := prob_succ n .C
  exact ⟨prob_succ n .A, by linear_combination hb, by linear_combination hc⟩

/-- 初めは A にある：a₀ = 1，b₀ = 0，c₀ = 0。 -/
theorem prob_zero : a 0 = 1 ∧ b 0 = 0 ∧ c 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [a, b, c, prob, position]

/-- aₙ + bₙ + cₙ = 1。 -/
theorem add_add_eq_one (n : ℕ) : a n + b n + c n = 1 := by
  induction n with
  | zero => simp [prob_zero]
  | succ n ih =>
    obtain ⟨ha, hb, hc⟩ := part1 n
    linear_combination ha + hb + hc + ih

/-- aₙ + bₙ + cₙ = 1 を使うと，問1 の漸化式は aₙ₊₁ = (1/4)bₙ + 1/4，bₙ₊₁ = (1/4)cₙ + 1/4，
cₙ₊₁ = (1/4)aₙ + 1/4 となる。 -/
theorem succ_eq (n : ℕ) :
    a (n + 1) = 1 / 4 * b n + 1 / 4 ∧ b (n + 1) = 1 / 4 * c n + 1 / 4 ∧
      c (n + 1) = 1 / 4 * a n + 1 / 4 := by
  obtain ⟨ha, hb, hc⟩ := part1 n
  have h := add_add_eq_one n
  exact ⟨by linear_combination ha + h / 4, by linear_combination hb + h / 4,
    by linear_combination hc + h / 4⟩

/-- 問2 aₙ₊₃ = (1/64)aₙ + 21/64。 -/
theorem part2 (n : ℕ) : a (n + 3) = 1 / 64 * a n + 21 / 64 := by
  linear_combination (succ_eq (n + 2)).1 + (succ_eq (n + 1)).2.1 / 4 + (succ_eq n).2.2 / 16

/-- 問3 a₃ₙ = 1/3 + (2/3)(1/64)ⁿ。 -/
theorem part3 (n : ℕ) : a (3 * n) = 1 / 3 + 2 / 3 * (1 / 64) ^ n := by
  -- pₙ = a₃ₙ は pₙ₊₁ = (1/64)pₙ + 21/64，p₀ = 1 を満たす。
  have h := NyushiMath.eq_of_succ_eq_mul_add (a := fun n ↦ a (3 * n)) (p := 1 / 64) (q := 21 / 64)
    (by norm_num) (fun n ↦ part2 (3 * n)) n
  simp only [mul_zero, prob_zero.1] at h
  linear_combination h

/-- cₙ も aₙ と同じ形の漸化式 cₙ₊₃ = (1/64)cₙ + 21/64 を満たし，c₀ = 0 なので，
c₃ₙ = 1/3 - (1/3)(1/64)ⁿ。 -/
theorem c_three_mul (n : ℕ) : c (3 * n) = 1 / 3 - 1 / 3 * (1 / 64) ^ n := by
  have hc (n : ℕ) : c (n + 3) = 1 / 64 * c n + 21 / 64 := by
    linear_combination (succ_eq (n + 2)).2.2 + (succ_eq (n + 1)).1 / 4 + (succ_eq n).2.1 / 16
  have h := NyushiMath.eq_of_succ_eq_mul_add (a := fun n ↦ c (3 * n)) (p := 1 / 64) (q := 21 / 64)
    (by norm_num) (fun n ↦ hc (3 * n)) n
  simp only [mul_zero, prob_zero.2.2] at h
  linear_combination h

/-- |a₃ₙ - b₃ₙ₊₁| = (3/4)(1/64)ⁿ（b₃ₙ₊₁ = (1/4)c₃ₙ + 1/4 = 1/3 - (1/12)(1/64)ⁿ）。 -/
theorem abs_sub_eq (n : ℕ) : |a (3 * n) - b (3 * n + 1)| = 3 / 4 * (1 / 64) ^ n := by
  rw [(succ_eq (3 * n)).2.1, c_three_mul, part3, ← abs_of_pos (by positivity : (0 : ℚ) <
    3 / 4 * (1 / 64) ^ n)]
  congr 1
  ring

/-- 不等式 |a₃ₙ - b₃ₙ₊₁| < (1/3)⁹⁹ は 3¹⁰⁰ < 2⁶ⁿ⁺² と同値。 -/
theorem abs_sub_lt_iff (n : ℕ) :
    |a (3 * n) - b (3 * n + 1)| < (1 / 3) ^ 99 ↔ 3 ^ 100 < 2 ^ (6 * n + 2) := by
  have h2 : (2 : ℚ) ^ (6 * n + 2) = 4 * 64 ^ n := by rw [pow_add, pow_mul]; norm_num; ring
  rw [abs_sub_eq, ← Nat.cast_lt (α := ℚ)]
  push_cast
  rw [h2, one_div_pow, one_div_pow, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith [pow_succ (3 : ℚ) 99]

/-- log₁₀2 の値：0.3010 < log₁₀2 < 0.3011（10⁵⁹ < 2¹⁹⁶，2⁹³ < 10²⁸ による）。 -/
theorem logb_two_bounds : 0.3010 < Real.logb 10 2 ∧ Real.logb 10 2 < 0.3011 := by
  have h1 := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
    (by norm_num : (10 : ℝ) ^ 59 < 2 ^ 196)
  have h2 := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
    (by norm_num : (2 : ℝ) ^ 93 < 10 ^ 28)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

/-- log₁₀3 の値：0.4771 < log₁₀3 < 0.4772（10¹⁹⁸ < 3⁴¹⁵，3¹⁵³ < 10⁷³ による）。 -/
theorem logb_three_bounds : 0.4771 < Real.logb 10 3 ∧ Real.logb 10 3 < 0.4772 := by
  have h1 := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
    (by rw [pow_mul 3 83 5]; norm_num : (10 : ℝ) ^ 198 < 3 ^ (83 * 5))
  have h2 := Real.logb_lt_logb (b := 10) (by norm_num) (by norm_num)
    (by norm_num : (3 : ℝ) ^ 153 < 10 ^ 73)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

/-- 3¹⁰⁰ < 2⁶ⁿ⁺² の両辺の常用対数をとると 100 log₁₀3 < (6n + 2)log₁₀2。 -/
theorem pow_lt_pow_iff_logb (n : ℕ) :
    3 ^ 100 < 2 ^ (6 * n + 2) ↔ 100 * Real.logb 10 3 < (6 * n + 2) * Real.logb 10 2 := by
  rw [← Nat.cast_lt (α := ℝ), ← Real.logb_lt_logb_iff (b := 10) (by norm_num) (by positivity)
    (by positivity)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Nat.cast_add, Nat.cast_mul]

/-- 問4 |a₃ₙ - b₃ₙ₊₁| < (1/3)⁹⁹ を満たす最小の n は 27。（問題文の log₁₀2 = 0.3010，
log₁₀3 = 0.4771 は近似値で，等式としては偽なので仮定にしない。） -/
theorem part4 : IsLeast {n : ℕ | |a (3 * n) - b (3 * n + 1)| < (1 / 3) ^ 99} 27 := by
  obtain ⟨h2, h2'⟩ := logb_two_bounds
  obtain ⟨h3, h3'⟩ := logb_three_bounds
  simp only [abs_sub_lt_iff, pow_lt_pow_iff_logb]
  constructor
  · -- 100 log₁₀3 < 47.72 < 164 × 0.3010 < 164 log₁₀2。
    simp only [Set.mem_ofPred_eq]
    push_cast
    linarith
  · -- n ≤ 26 なら (6n + 2)log₁₀2 ≤ 158 log₁₀2 < 158 × 0.3011 < 47.71 < 100 log₁₀3。
    intro n hn
    by_contra! hlt
    have hn' : (n : ℝ) ≤ 26 := by exact_mod_cast Nat.le_of_lt_succ hlt
    simp only [Set.mem_ofPred_eq] at hn
    have : (6 * (n : ℝ) + 2) * Real.logb 10 2 ≤ 158 * Real.logb 10 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

namespace Alt.Uniform

/-- 1，2，4 の目が出たときは，1 回前の位置がどこでも，次に A，B，C にある場合が 1 通りずつある。
したがって n + 1 回目に p にある確率は，これらの目が出る場合の 1/4 と，3 の目が出て時計回りの隣から
p に動く場合の (1/4)·(1 回前に時計回りの隣にある確率) の和である。 -/
theorem prob_succ_eq (n : ℕ) (p : Pt) : prob (n + 1) p = 1 / 4 + 1 / 4 * prob n (cw p) := by
  -- n 回の結果 τ を固定すると，1，2，4 の目のうち p に動くものはちょうど 1 つ。
  have h (q : Pt) : ((if move q 0 = p then 1 else 0) + (if move q 1 = p then 1 else 0) +
      (if move q 3 = p then 1 else 0) : ℚ) = 1 := by
    cases p <;> cases q <;> simp [move, face, cw, ccw]
  have h2 : ∀ q, move q 2 = p ↔ q = cw p := by cases p <;> decide
  have hsum := sum_congr (rfl : (univ : Finset (Fin n → Fin 4)) = univ)
    fun τ _ ↦ h (position τ)
  simp only [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hsum
  simp only [prob, NyushiMath.card_filter_snoc, position_snoc, Fin.sum_univ_four, h2]
  push_cast
  rw [pow_succ]
  field_simp
  linear_combination hsum

/-- 3 の目だけが n 回続く確率 (1/4)ⁿ の場合は，P は A から反時計回りに n 回動いた点にあり，それ以外の
場合は A，B，C に等確率 1/3 でいる：
P が p にある確率は (1/3)(1 - (1/4)ⁿ) に，p が A から反時計回りに n 回動いた点なら (1/4)ⁿ を加えたもの。 -/
theorem prob_eq (n : ℕ) (p : Pt) :
    prob n p = 1 / 3 * (1 - (1 / 4) ^ n) + if ccw^[n] .A = p then (1 / 4) ^ n else 0 := by
  induction n generalizing p with
  | zero => cases p <;> simp [prob, position]
  | succ n ih =>
    have h : ccw (ccw^[n] .A) = p ↔ ccw^[n] .A = cw p := by
      generalize ccw^[n] .A = q
      cases p <;> cases q <;> decide
    rw [prob_succ_eq, ih, Function.iterate_succ_apply']
    simp only [h]
    split_ifs <;> ring

/-- 問3 別解（一様な移動と 3 の目に分ける）：a₃ₙ = 1/3 + (2/3)(1/64)ⁿ。3 の目だけが 3n 回続けば P は A に
戻り（確率 (1/64)ⁿ），それ以外の場合に A にある確率は 1/3。 -/
theorem part3 (n : ℕ) : a (3 * n) = 1 / 3 + 2 / 3 * (1 / 64) ^ n := by
  have h : ccw^[3 * n] .A = .A := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed rfl n
  rw [a, prob_eq, ite_eq_left h, pow_mul]
  norm_num
  ring

end Alt.Uniform

namespace Alt.RootsOfUnity

/-- 1 の原始 3 乗根 ζ に対し，A，B，C に 1，ζ，ζ² を対応させた期待値 zₙ = aₙ + bₙζ + cₙζ² は，
1 + ζ + ζ² = 0 より zₙ₊₁ = {(1 + ζ + 2ζ²)/4}zₙ = (ζ²/4)zₙ を満たすので，zₙ = (ζ²/4)ⁿ。 -/
theorem expectation_eq {ζ : ℂ} (hζ : 1 + ζ + ζ ^ 2 = 0) (n : ℕ) :
    (a n : ℂ) + b n * ζ + c n * ζ ^ 2 = (ζ ^ 2 / 4) ^ n := by
  induction n with
  | zero => simp [prob_zero]
  | succ n ih =>
    obtain ⟨ha, hb, hc⟩ := part1 n
    rw [ha, hb, hc, pow_succ (ζ ^ 2 / 4), ← ih]
    push_cast
    linear_combination ((a n : ℂ) / 4 + b n * (2 - ζ) / 4 + c n * (1 + ζ - ζ ^ 2) / 4) * hζ

/-- 問3 別解（1 の 3 乗根）：a₃ₙ = 1/3 + (2/3)(1/64)ⁿ。1 の虚数の 3 乗根 ζ に対し
a₃ₙ + b₃ₙζ + c₃ₙζ² = (ζ²/4)³ⁿ = (1/64)ⁿ で，ζ，ζ² について和をとり a₃ₙ + b₃ₙ + c₃ₙ = 1 を加える。 -/
theorem part3 (n : ℕ) : a (3 * n) = 1 / 3 + 2 / 3 * (1 / 64) ^ n := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, 1 + ζ + ζ ^ 2 = 0 := by
    have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    exact ⟨_, by simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] using
      h.geom_sum_eq_zero (by norm_num)⟩
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ' : 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 = 0 := by linear_combination hζ + ζ * h3
  have h1 := expectation_eq hζ (3 * n)
  have h2 := expectation_eq hζ' (3 * n)
  rw [pow_mul, show (ζ ^ 2 / 4) ^ 3 = 1 / 64 by linear_combination (ζ ^ 3 + 1) / 64 * h3] at h1
  rw [pow_mul, show ((ζ ^ 2) ^ 2 / 4) ^ 3 = 1 / 64 by
    linear_combination (ζ ^ 9 + ζ ^ 6 + ζ ^ 3 + 1) / 64 * h3] at h2
  have h : (a (3 * n) : ℂ) + b (3 * n) + c (3 * n) = 1 := by exact_mod_cast add_add_eq_one (3 * n)
  apply Rat.cast_injective (α := ℂ)
  push_cast
  linear_combination (h + h1 + h2) / 3 - (b (3 * n) + c (3 * n) : ℂ) / 3 * hζ
    - (c (3 * n) : ℂ) / 3 * ζ * h3

end Alt.RootsOfUnity

namespace Alt.PowerComparison

/-- 3⁵ = 243 < 256 = 2⁸ より 3¹⁰⁰ < 2¹⁶⁰。 -/
theorem three_pow_lt : 3 ^ 100 < 2 ^ 160 := by
  calc 3 ^ 100 = (3 ^ 5) ^ 20 := by rw [← pow_mul]
    _ < (2 ^ 8) ^ 20 := Nat.pow_lt_pow_left (by norm_num) (by norm_num)
    _ = 2 ^ 160 := by rw [← pow_mul]

/-- 2¹⁹ = 524288 < 531441 = 3¹² と 2⁶ = 64 < 81 = 3⁴ より 2¹⁵⁸ < 3¹⁰⁰。 -/
theorem two_pow_lt : 2 ^ 158 < 3 ^ 100 := by
  calc 2 ^ 158 = (2 ^ 19) ^ 8 * 2 ^ 6 := by rw [← pow_mul, ← pow_add]
    _ < (3 ^ 12) ^ 8 * 3 ^ 4 := Nat.mul_lt_mul_of_lt_of_lt
        (Nat.pow_lt_pow_left (by norm_num) (by norm_num)) (by norm_num)
    _ = 3 ^ 100 := by rw [← pow_mul, ← pow_add]

/-- 問4 別解（累乗の大小比較）：|a₃ₙ - b₃ₙ₊₁| < (1/3)⁹⁹ を満たす最小の n は 27。対数を使わず，
2¹⁵⁸ < 3¹⁰⁰ < 2¹⁶⁰ から 6n + 2 > 158 を得る。 -/
theorem part4 : IsLeast {n : ℕ | |a (3 * n) - b (3 * n + 1)| < (1 / 3) ^ 99} 27 := by
  simp only [abs_sub_lt_iff]
  constructor
  · exact three_pow_lt.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  · intro n hn
    have h := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (two_pow_lt.trans hn)
    omega

end Alt.PowerComparison

end NyushiMath.NMS.Y2026.LateMedicine.Problem01
