module

public import Mathlib

/-!
# さいころの持ち点が 4 の倍数となる確率（北海道大学 2026年度入試 理系 第5問 (1)・文系 第4問 (1)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Common/DiceScore/README.md)

さいころ 1 回の結果は `d : Fin 6` で表す（出た目は d + 1）。n 回試行した結果は
`ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果）。6ⁿ 通りの列はどれも同様に確からしい。

理系 (1) が文系 (1)（試行回数 n = 3 の場合）と共通。理系 (2) は
`NyushiMath.Hokkaido.Y2026.Science.Problem05`，文系 (2) は
`NyushiMath.Hokkaido.Y2026.Humanities.Problem04` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Common.DiceScore

open Finset

/-- さいころの出た目（1 から 6 までの整数）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 目 d が出たときに持ち点に掛ける数：3 の目なら 3，5 の目なら 5，3 と 5 以外の目なら 2。 -/
def mult (d : Fin 6) : ℕ := if face d = 3 then 3 else if face d = 5 then 5 else 2

/-- 出た目の列 l（先頭が 1 回目）のとおりに試行したあとの持ち点：最初の持ち点 1 に，各回の目に
応じた数を順に掛けたもの。 -/
def score (l : List (Fin 6)) : ℕ := l.foldl (fun s d ↦ s * mult d) 1

/-- 事象 E の確率：n 回試行した結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- 問題文の例：3 回試行して出た目が順番に 6，3，5 のとき，最後の持ち点は 30。 -/
theorem score_example : score [5, 2, 4] = 30 := by decide

/-- 持ち点の計算：最初の持ち点が a のとき，出た目の列 l のとおりに掛けたあとの持ち点は，
a に l の各回の掛ける数の積を掛けたもの。 -/
theorem foldl_mult_eq (l : List (Fin 6)) (a : ℕ) :
    l.foldl (fun s d ↦ s * mult d) a = a * (l.map mult).prod := by
  induction l generalizing a with
  | nil => simp
  | cons d l ih => simp [ih, mul_assoc]

/-- 持ち点は各回の掛ける数の積。 -/
theorem score_eq_prod (l : List (Fin 6)) : score l = (l.map mult).prod := by
  rw [score, foldl_mult_eq, one_mul]

/-- 空の列（試行前）の持ち点は 1。 -/
theorem score_nil : score [] = 1 := rfl

/-- 1 回目に目 d が出たあと列 l のとおりに試行したときの持ち点は，l のときの mult d 倍。 -/
theorem score_cons (d : Fin 6) (l : List (Fin 6)) : score (d :: l) = mult d * score l := by
  simp [score_eq_prod]

/-- 列 l のあとにもう 1 回試行して目 d が出ると，持ち点は mult d 倍になる。 -/
theorem score_append_singleton (l : List (Fin 6)) (d : Fin 6) :
    score (l ++ [d]) = score l * mult d := by
  simp [score_eq_prod]

/-- n 回試行した結果 ω のあとの持ち点は，各回の掛ける数の積 ∏ mult (ω i)。 -/
theorem score_ofFn {n : ℕ} (ω : Fin n → Fin 6) : score (List.ofFn ω) = ∏ i, mult (ω i) := by
  rw [score_eq_prod, List.map_ofFn, List.prod_ofFn]
  rfl

/-- 掛ける数は 2，3，5 のどれか。 -/
theorem mult_eq (d : Fin 6) : mult d = 2 ∨ mult d = 3 ∨ mult d = 5 := by
  fin_cases d <;> decide

/-- 2 を掛ける目は 1，2，4，6 の 4 通り。 -/
theorem card_mult_eq_two : #{d : Fin 6 | mult d = 2} = 4 := by decide

/-- 3 を掛ける目は 3 の 1 通り。 -/
theorem card_mult_eq_three : #{d : Fin 6 | mult d = 3} = 1 := by decide

/-- 5 を掛ける目は 5 の 1 通り。 -/
theorem card_mult_eq_five : #{d : Fin 6 | mult d = 5} = 1 := by decide

/-- 2 を掛けない目（3 を掛ける目と 5 を掛ける目）は 3，5 の 2 通り。 -/
theorem card_mult_ne_two : #{d : Fin 6 | mult d ≠ 2} = 2 := by decide

/-- 掛ける数は，2，3，5 のうちそれ自身に当たるものだけを残し，ほかを 1 とした積の形に書ける。 -/
theorem mult_eq_ite (d : Fin 6) :
    mult d = (if mult d = 2 then 2 else 1) * (if mult d = 3 then 3 else 1) *
      (if mult d = 5 then 5 else 1) := by
  rcases mult_eq d with h | h | h <;> simp [h]

/-- 出た目の列 l のあとの持ち点は 2ᵃ 3ᵇ 5ᶜ（a，b，c はそれぞれ 2，3，5 を掛けた回数）。 -/
theorem score_eq_pow (l : List (Fin 6)) :
    score l = 2 ^ l.countP (fun d ↦ mult d = 2) * 3 ^ l.countP (fun d ↦ mult d = 3) *
      5 ^ l.countP (fun d ↦ mult d = 5) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [score_cons, ih]
    rcases mult_eq d with h | h | h <;> simp [h, pow_succ] <;> ring

/-- n 回試行した結果 ω のあとの持ち点は 2ᵃ 3ᵇ 5ᶜ（a，b，c はそれぞれ 2，3，5 を掛けた回数）。 -/
theorem score_ofFn_eq_pow {n : ℕ} (ω : Fin n → Fin 6) :
    score (List.ofFn ω) = 2 ^ #{i | mult (ω i) = 2} * 3 ^ #{i | mult (ω i) = 3} *
      5 ^ #{i | mult (ω i) = 5} := by
  rw [score_ofFn, Finset.prod_congr rfl (fun i _ ↦ mult_eq_ite (ω i)), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite, Finset.prod_ite]
  simp

/-- 持ち点が 4 の倍数であることは，2 を掛けた回数が 2 回以上であることと同値（3，5 は奇数なので，
持ち点は 2ᵃ ×（奇数）の形）。 -/
theorem four_dvd_score_iff {n : ℕ} (ω : Fin n → Fin 6) :
    4 ∣ score (List.ofFn ω) ↔ 2 ≤ #{i | mult (ω i) = 2} := by
  rw [score_ofFn_eq_pow, mul_assoc]
  set a := #{i | mult (ω i) = 2}
  have hodd : Odd (3 ^ #{i | mult (ω i) = 3} * 5 ^ #{i | mult (ω i) = 5}) :=
    (Odd.pow (by decide)).mul (Odd.pow (by decide))
  set b := 3 ^ #{i | mult (ω i) = 3} * 5 ^ #{i | mult (ω i) = 5}
  constructor
  · intro h
    by_contra ha
    obtain ⟨k, hk⟩ := hodd
    interval_cases a <;> omega
  · intro h
    exact (pow_dvd_pow 2 h).mul_right b

/-- 掛ける数の並び方を決めた列の数：各回 i に掛ける数が τ i である n 回の目の列の数は，
各回で掛ける数が τ i となる目の数の積。 -/
theorem card_forall_mult_eq {n : ℕ} (τ : Fin n → ℕ) :
    #{ω : Fin n → Fin 6 | ∀ i, mult (ω i) = τ i} = ∏ i, #{d : Fin 6 | mult d = τ i} := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext ω
  simp [Fintype.mem_piFinset]

/-- 2 を掛けた回の集合が S である n 回の目の列の数は 4^|S| 2^(n - |S|)（S の回は 2 を掛ける目
4 通り，それ以外の回は 3 または 5 を掛ける目 2 通り）。 -/
theorem card_mult_two_eq (n : ℕ) (S : Finset (Fin n)) :
    #{ω : Fin n → Fin 6 | ({i | mult (ω i) = 2} : Finset (Fin n)) = S} = 4 ^ #S * 2 ^ #Sᶜ := by
  have : ({ω : Fin n → Fin 6 | ({i | mult (ω i) = 2} : Finset (Fin n)) = S} : Finset _) =
      Fintype.piFinset (fun i ↦ if i ∈ S then ({d | mult d = 2} : Finset (Fin 6))
        else ({d | mult d ≠ 2} : Finset (Fin 6))) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.ext_iff]
    refine forall_congr' fun i ↦ ?_
    split_ifs with hi <;> simp [hi]
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_mult_eq_two, card_mult_ne_two]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  simp [Finset.filter_not, ← Finset.compl_eq_univ_sdiff]

/-- 2 を一度も掛けない n 回の目の列（各回 3 または 5）は 2ⁿ 通り。 -/
theorem card_count_two_eq_zero (n : ℕ) :
    #{ω : Fin n → Fin 6 | #{i | mult (ω i) = 2} = 0} = 2 ^ n := by
  have h := card_mult_two_eq n ∅
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.compl_empty, Finset.card_univ,
    Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext ω
  simp [Finset.card_eq_zero]

/-- 2 をちょうど 1 回掛ける n 回の目の列は n × 4 × 2ⁿ⁻¹ = n 2ⁿ⁺¹ 通り（2 を掛ける回の選び方
n 通り，その回の目 4 通り，残りの回の目 2 通りずつ）。 -/
theorem card_count_two_eq_one (n : ℕ) :
    #{ω : Fin n → Fin 6 | #{i | mult (ω i) = 2} = 1} = n * 2 ^ (n + 1) := by
  -- 2 を掛ける回 j で分ける
  have hset : ({ω : Fin n → Fin 6 | #{i | mult (ω i) = 2} = 1} : Finset _) =
      Finset.univ.biUnion
        (fun j ↦ {ω : Fin n → Fin 6 | ({i | mult (ω i) = 2} : Finset (Fin n)) = {j}}) := by
    ext ω
    simp [Finset.card_eq_one]
  -- 2 を掛ける回が j だけである列は 4 × 2ⁿ⁻¹ = 2ⁿ⁺¹ 通り
  have hfib (j : Fin n) :
      #{ω : Fin n → Fin 6 | ({i | mult (ω i) = 2} : Finset (Fin n)) = {j}} = 2 ^ (n + 1) := by
    have h := Finset.card_add_card_compl ({j} : Finset (Fin n))
    rw [Finset.card_singleton, Fintype.card_fin] at h
    rw [card_mult_two_eq, Finset.card_singleton, show n + 1 = #({j}ᶜ : Finset (Fin n)) + 2 by omega]
    ring
  rw [hset, Finset.card_biUnion]
  · simp [hfib]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro ω h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hij (Finset.singleton_inj.1 (h₁.symm.trans h₂))

/-- 1 回目の目 d とそれ以降の n 回の目の列 τ に分けて数える：n + 1 回の目の列のうち Q を満たすもの
の数は，1 回目の目 d ごとの，Q (d, τ) を満たす τ の数の和。 -/
theorem card_filter_cons {n : ℕ} (Q : (Fin (n + 1) → Fin 6) → Prop) [DecidablePred Q] :
    #{ω | Q ω} = ∑ d : Fin 6, #{τ : Fin n → Fin 6 | Q (Fin.cons d τ)} := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv (fun _ ↦ Fin 6)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- 1 回目に目 d が出て，残り n 回が τ のときの持ち点は，τ のときの持ち点の mult d 倍。 -/
theorem score_ofFn_cons {n : ℕ} (d : Fin 6) (τ : Fin n → Fin 6) :
    score (List.ofFn (Fin.cons d τ : Fin (n + 1) → Fin 6)) = mult d * score (List.ofFn τ) := by
  rw [List.ofFn_succ, score_cons]
  simp

/-- 理系 (1)・文系 (1)：n ≥ 2 のとき，n 回試行して最後の持ち点が 4 の倍数となる確率は
1 - (2n + 1)/3ⁿ。 -/
theorem part1 (n : ℕ) (_hn : 2 ≤ n) :
    prob n (fun ω ↦ 4 ∣ score (List.ofFn ω)) = 1 - (2 * n + 1) / 3 ^ n := by
  -- 余事象：4 の倍数でないのは 2 を掛けた回数が 0 回または 1 回のとき
  have hnot : #{ω : Fin n → Fin 6 | ¬ 4 ∣ score (List.ofFn ω)} = 2 ^ n + n * 2 ^ (n + 1) := by
    rw [← card_count_two_eq_zero, ← card_count_two_eq_one, ← Finset.card_union_of_disjoint]
    · congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        four_dvd_score_iff]
      omega
    · rw [Finset.disjoint_filter]
      intro ω _ h₀ h₁
      omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Fin 6))) (fun ω ↦ 4 ∣ score (List.ofFn ω))
  rw [hnot] at hsplit
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  have hcast : (#{ω : Fin n → Fin 6 | 4 ∣ score (List.ofFn ω)} : ℚ) =
      6 ^ n - (2 ^ n + n * 2 ^ (n + 1)) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hsplit
  have h6 : (6 : ℚ) ^ n = 2 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
  rw [prob, hcast, h6]
  field_simp
  ring

namespace Alt.Recurrence

/-- 奇数 s に掛ける数 mult d を掛けたものが奇数であるのは，mult d が 2 でない（3 または 5 の）とき。 -/
theorem odd_mult_mul_iff (d : Fin 6) (s : ℕ) :
    ¬ 2 ∣ mult d * s ↔ mult d ≠ 2 ∧ ¬ 2 ∣ s := by
  rcases mult_eq d with h | h | h <;> rw [h] <;> omega

/-- 持ち点 mult d × s を 4 で割った余りが 2 になるのは，s が奇数で 2 を掛けたときか，
s を 4 で割った余りが 2 で 3 または 5 を掛けたとき。 -/
theorem two_mod_four_mult_mul_iff (d : Fin 6) (s : ℕ) :
    (2 ∣ mult d * s ∧ ¬ 4 ∣ mult d * s) ↔
      (mult d = 2 ∧ ¬ 2 ∣ s) ∨ (mult d ≠ 2 ∧ 2 ∣ s ∧ ¬ 4 ∣ s) := by
  rcases mult_eq d with h | h | h <;> rw [h] <;> omega

/-- 持ち点が奇数となる n 回の目の列は 2ⁿ 通り：n + 1 回では，n 回で奇数のあとに 3 または 5 を
掛ける（2 通りの目）ときだけ奇数なので，場合の数は 1 回ごとに 2 倍になる。 -/
theorem card_odd (n : ℕ) : #{ω : Fin n → Fin 6 | ¬ 2 ∣ score (List.ofFn ω)} = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [card_filter_cons]
    have h (d : Fin 6) : #{τ : Fin n → Fin 6 | ¬ 2 ∣ score (List.ofFn (Fin.cons d τ :
        Fin (n + 1) → Fin 6))} = if mult d = 2 then 0 else 2 ^ n := by
      simp only [score_ofFn_cons, odd_mult_mul_iff]
      by_cases hd : mult d = 2 <;> simp [hd, ih, -Nat.two_dvd_ne_zero]
    simp only [h]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    simp only [← ne_eq, card_mult_ne_two]
    ring

/-- 持ち点を 4 で割った余りが 2 となる n 回の目の列は n 2ⁿ⁺¹ 通り：n + 1 回では，n 回で奇数のあとに
2 を掛ける（4 通りの目）か，n 回で余り 2 のあとに 3 または 5 を掛ける（2 通りの目）ときなので，
場合の数 bₙ は bₙ₊₁ = 4 × 2ⁿ + 2 bₙ を満たす。 -/
theorem card_two_mod_four (n : ℕ) :
    #{ω : Fin n → Fin 6 | 2 ∣ score (List.ofFn ω) ∧ ¬ 4 ∣ score (List.ofFn ω)} =
      n * 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [card_filter_cons]
    have h (d : Fin 6) : #{τ : Fin n → Fin 6 |
        2 ∣ score (List.ofFn (Fin.cons d τ : Fin (n + 1) → Fin 6)) ∧
          ¬ 4 ∣ score (List.ofFn (Fin.cons d τ : Fin (n + 1) → Fin 6))} =
        if mult d = 2 then 2 ^ n else n * 2 ^ (n + 1) := by
      simp only [score_ofFn_cons, two_mod_four_mult_mul_iff]
      by_cases hd : mult d = 2 <;> simp [hd, ih, card_odd, -Nat.two_dvd_ne_zero]
    simp only [h]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    simp only [← ne_eq, card_mult_eq_two, card_mult_ne_two]
    ring

/-- (1) 別解（漸化式）：n ≥ 2 のとき，n 回試行して最後の持ち点が 4 の倍数となる確率は
1 - (2n + 1)/3ⁿ。 -/
theorem part1 (n : ℕ) (_hn : 2 ≤ n) :
    prob n (fun ω ↦ 4 ∣ score (List.ofFn ω)) = 1 - (2 * n + 1) / 3 ^ n := by
  -- 4 の倍数でないのは，奇数か，4 で割った余りが 2 のとき
  have hnot : #{ω : Fin n → Fin 6 | ¬ 4 ∣ score (List.ofFn ω)} = 2 ^ n + n * 2 ^ (n + 1) := by
    rw [← card_odd, ← card_two_mod_four, ← Finset.card_union_of_disjoint]
    · congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    · rw [Finset.disjoint_filter]
      intro ω _ h₀ h₁
      omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Fin 6))) (fun ω ↦ 4 ∣ score (List.ofFn ω))
  rw [hnot] at hsplit
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  have hcast : (#{ω : Fin n → Fin 6 | 4 ∣ score (List.ofFn ω)} : ℚ) =
      6 ^ n - (2 ^ n + n * 2 ^ (n + 1)) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hsplit
  have h6 : (6 : ℚ) ^ n = 2 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
  rw [prob, hcast, h6]
  field_simp
  ring

end Alt.Recurrence

end NyushiMath.Hokkaido.Y2026.Common.DiceScore
