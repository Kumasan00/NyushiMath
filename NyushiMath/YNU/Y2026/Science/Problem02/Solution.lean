module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem02/README.md)

ルーレットを 1 回まわした結果は `x : Fin 10` で表し，出た数字は `num x = x + 1` とする。
A を 5 回まわした結果は `ωA : Fin 5 → Fin 10`（`ωA i` は i + 1 回目の結果），B も同様に
`ωB : Fin 5 → Fin 10` で表し，A と B の結果の組 (ωA, ωB)（10¹⁰ 通り）はどれも同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem02

open Finset

/-- ルーレットの結果 `x : Fin 10` で出た数字（1 から 10 まで）：x + 1。 -/
def num (x : Fin 10) : ℕ := x + 1

/-- 条件 (ii)：a_{n-1} = a で，A で n 回目に出た数字が A_n = num x のときの a_n。 -/
def stepA (a : ℕ) (x : Fin 10) : ℕ :=
  if ¬5 ∣ num x ∧ a ≤ 3 then a + 2
  else if 5 ∣ num x ∧ a ≤ 4 then a + 1
  else a

/-- 条件 (iii)：b_{n-1} = b で，B で n 回目に出た数字が B_n = num x のときの b_n。 -/
def stepB (b : ℕ) (x : Fin 10) : ℕ :=
  if Odd (num x) ∧ b ≤ 3 then b + 2
  else if Even (num x) ∧ b ≤ 4 then b + 1
  else b

/-- 条件 (i)(ii)：A の結果が ωA のときの a_n（0 ≤ n ≤ 5）。a₀ = 0 から，1 回目から n 回目までの
結果の順に (ii) を適用する。 -/
def a (ωA : Fin 5 → Fin 10) (n : ℕ) : ℕ := ((List.ofFn ωA).take n).foldl stepA 0

/-- 条件 (i)(iii)：B の結果が ωB のときの b_n（0 ≤ n ≤ 5）。b₀ = 0 から，1 回目から n 回目までの
結果の順に (iii) を適用する。 -/
def b (ωB : Fin 5 → Fin 10) (n : ℕ) : ℕ := ((List.ofFn ωB).take n).foldl stepB 0

/-- 1 回目から n + 1 回目までの結果に g を順に適用した値は，1 回目から n 回目までの結果に g を
順に適用した値に，n + 1 回目の結果で g を適用したもの（a_n・b_n の漸化式の共通形）。 -/
theorem foldl_take_succ (g : ℕ → Fin 10 → ℕ) (ω : Fin 5 → Fin 10) {n : ℕ} (hn : n < 5) :
    ((List.ofFn ω).take (n + 1)).foldl g 0 = g (((List.ofFn ω).take n).foldl g 0) (ω ⟨n, hn⟩) := by
  rw [List.take_add_one, List.foldl_append, List.getElem?_ofFn]
  simp [hn]

/-- 1 回目から n 回目までの結果に g を順に適用した値は，i + 1 回目（i ≥ n）の結果によらない。 -/
theorem foldl_take_update (g : ℕ → Fin 10 → ℕ) (ω : Fin 5 → Fin 10) {n : ℕ} {i : Fin 5}
    (hi : n ≤ i) (x : Fin 10) :
    ((List.ofFn (Function.update ω i x)).take n).foldl g 0 = ((List.ofFn ω).take n).foldl g 0 := by
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 _
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [Function.update_of_ne]
  intro h
  simp at h1
  have := congrArg Fin.val h
  simp at this
  omega

/-- g が 5 以下の値を 5 以下に移すなら，5 以下の値から始めて g を順に適用した値は 5 以下。 -/
theorem foldl_le (g : ℕ → Fin 10 → ℕ) (hg : ∀ s ≤ 5, ∀ x, g s x ≤ 5) :
    ∀ (l : List (Fin 10)) (s : ℕ), s ≤ 5 → l.foldl g s ≤ 5 := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih => intro s hs; exact ih _ (hg s hs x)

/-- i + 1 回目の結果を変えても成り立つかどうかが変わらない事象 R について，R が起こり i + 1 回目に
x が出る結果の個数の 10 倍は，R が起こる結果の個数（i + 1 回目の結果は R と独立で，どの数字も
確率 1/10）。 -/
theorem card_and_apply_eq (R : (Fin 5 → Fin 10) → Prop) [DecidablePred R] (i : Fin 5)
    (hR : ∀ ω y, R (Function.update ω i y) ↔ R ω) (x : Fin 10) :
    #{ω | R ω ∧ ω i = x} * 10 = #{ω | R ω} := by
  have h : ∀ y, #{ω ∈ ({ω | R ω} : Finset _) | ω i = y} = #{ω | R ω ∧ ω i = x} := by
    intro y
    rw [filter_filter]
    apply card_nbij' (fun ω ↦ Function.update ω i x) (fun ω ↦ Function.update ω i y)
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨(hR ω x).2 hω.1, by simp⟩
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨(hR ω y).2 hω.1, by simp⟩
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp [← hω.2]
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      simp [← hω.2]
  rw [card_eq_sum_card_fiberwise (s := ({ω | R ω} : Finset _)) (f := fun ω ↦ ω i) (t := univ)
    (by simp)]
  simp [h, mul_comm]

/-- n 回目までの値 s_n から n + 1 回目までの値 s_{n+1} への推移（全確率の公式）：s_n = j で場合分けし，
n + 1 回目の結果は s_n と独立なので，(s_n, s_{n+1}) が Q を満たす結果の個数の 10 倍は，
s_n = j となる結果の個数と，1 回まわして Q j (g j x) を満たす x の個数の積の和。 -/
theorem card_step (g : ℕ → Fin 10 → ℕ) (hg : ∀ s ≤ 5, ∀ x, g s x ≤ 5) (Q : ℕ → ℕ → Prop)
    [∀ j k, Decidable (Q j k)] {n : ℕ} (hn : n < 5) :
    #{ω : Fin 5 → Fin 10 | Q (((List.ofFn ω).take n).foldl g 0)
        (((List.ofFn ω).take (n + 1)).foldl g 0)} * 10 =
      ∑ j ∈ range 6, #{ω : Fin 5 → Fin 10 | ((List.ofFn ω).take n).foldl g 0 = j} *
        #{x | Q j (g j x)} := by
  set F : (Fin 5 → Fin 10) → ℕ := fun ω ↦ ((List.ofFn ω).take n).foldl g 0 with hF
  set i : Fin 5 := ⟨n, hn⟩
  have h1 : #{ω : Fin 5 → Fin 10 | Q (F ω) (((List.ofFn ω).take (n + 1)).foldl g 0)} =
      #{ω | Q (F ω) (g (F ω) (ω i))} := by
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    rw [foldl_take_succ g ω hn]
  rw [h1, card_eq_sum_card_fiberwise (f := F) (t := range 6)
    (fun ω _ ↦ by simpa [Nat.lt_succ_iff] using foldl_le g hg _ 0 (by norm_num)), sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [filter_filter, card_eq_sum_card_fiberwise (f := fun ω ↦ ω i) (t := univ) (by simp),
    sum_mul, card_filter (fun x : Fin 10 ↦ Q j (g j x)), mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [filter_filter]
  split_ifs with hq
  · rw [mul_one, ← card_and_apply_eq (fun ω ↦ F ω = j) i
      (fun ω y ↦ by simp only [hF]; rw [foldl_take_update g ω (n := n) (i := i) le_rfl]) x]
    congr 2
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by rw [h, h']; exact hq, h⟩, h'⟩
  · rw [mul_zero, mul_eq_zero]
    left
    rw [card_eq_zero, filter_eq_empty_iff]
    intro ω _ hω
    obtain ⟨⟨h, h1⟩, h2⟩ := hω
    rw [h1, h2] at h
    exact hq h

/-- 条件 (i)：a₀ = 0。 -/
theorem a_zero (ωA : Fin 5 → Fin 10) : a ωA 0 = 0 := rfl

/-- 条件 (ii)：n = 1, 2, 3, 4, 5 に対して，a_n は a_{n-1} と n 回目の結果から (ii) で定まる。 -/
theorem a_succ (ωA : Fin 5 → Fin 10) {n : ℕ} (hn : n < 5) :
    a ωA (n + 1) = stepA (a ωA n) (ωA ⟨n, hn⟩) :=
  foldl_take_succ stepA ωA hn

/-- 条件 (i)：b₀ = 0。 -/
theorem b_zero (ωB : Fin 5 → Fin 10) : b ωB 0 = 0 := rfl

/-- 条件 (iii)：n = 1, 2, 3, 4, 5 に対して，b_n は b_{n-1} と n 回目の結果から (iii) で定まる。 -/
theorem b_succ (ωB : Fin 5 → Fin 10) {n : ℕ} (hn : n < 5) :
    b ωB (n + 1) = stepB (b ωB n) (ωB ⟨n, hn⟩) :=
  foldl_take_succ stepB ωB hn

/-- 問題文の例の数字 5，3，10，1，5 が出るような A の結果がある。 -/
theorem exists_example : ∃ ωA : Fin 5 → Fin 10, ∀ i, num (ωA i) = ![5, 3, 10, 1, 5] i :=
  ⟨![4, 2, 9, 0, 4], by decide⟩

/-- 問題文の例：A で出た数字が順に 5，3，10，1，5 のとき，a₀ = 0，a₁ = 1，a₂ = 3，a₃ = 4，
a₄ = 4，a₅ = 5。 -/
theorem a_example (ωA : Fin 5 → Fin 10) (hA : ∀ i, num (ωA i) = ![5, 3, 10, 1, 5] i) :
    (a ωA 0, a ωA 1, a ωA 2, a ωA 3, a ωA 4, a ωA 5) = (0, 1, 3, 4, 4, 5) := by
  have hω : ωA = ![4, 2, 9, 0, 4] := by
    funext i
    apply Fin.ext
    have := hA i
    fin_cases i <;> simp [num] at this ⊢ <;> omega
  subst hω
  decide

/-- A と B を 5 回ずつまわした結果の組 (ωA, ωB)（10¹⁰ 通り，同様に確からしい）のうち，
事象 E を満たすものの割合。 -/
def prob (E : (Fin 5 → Fin 10) → (Fin 5 → Fin 10) → Prop) [∀ ωA ωB, Decidable (E ωA ωB)] : ℚ :=
  #{ω : (Fin 5 → Fin 10) × (Fin 5 → Fin 10) | E ω.1 ω.2} / 10 ^ 10

/-- p_n（n = 3, 4, 5）：a_{n-1} < 5 かつ b_{n-1} < 5 かつ a_n = 5 である確率。 -/
def p (n : ℕ) : ℚ :=
  prob fun ωA ωB ↦ a ωA (n - 1) < 5 ∧ b ωB (n - 1) < 5 ∧ a ωA n = 5

/-- q_n（n = 3, 4, 5）：a_n < 5 かつ b_{n-1} < 5 かつ b_n = 5 である確率。 -/
def q (n : ℕ) : ℚ :=
  prob fun ωA ωB ↦ a ωA n < 5 ∧ b ωB (n - 1) < 5 ∧ b ωB n = 5

/-- (1) の数字 5，2，4，10，1 が出るような A の結果と，7，2，4，1，5 が出るような B の結果が
ある。 -/
theorem exists_part1 : ∃ ωA ωB : Fin 5 → Fin 10,
    (∀ i, num (ωA i) = ![5, 2, 4, 10, 1] i) ∧ ∀ i, num (ωB i) = ![7, 2, 4, 1, 5] i :=
  ⟨![4, 1, 3, 9, 0], ![6, 1, 3, 0, 4], by decide, by decide⟩

/-- (1) A で出た数字が順に 5，2，4，10，1，B で出た数字が順に 7，2，4，1，5 のとき，
(a₁, a₂, a₃, a₄, a₅) = (1, 3, 5, 5, 5)，(b₁, b₂, b₃, b₄, b₅) = (2, 3, 4, 4, 4)。 -/
theorem part1 (ωA ωB : Fin 5 → Fin 10) (hA : ∀ i, num (ωA i) = ![5, 2, 4, 10, 1] i)
    (hB : ∀ i, num (ωB i) = ![7, 2, 4, 1, 5] i) :
    (a ωA 1, a ωA 2, a ωA 3, a ωA 4, a ωA 5) = (1, 3, 5, 5, 5) ∧
      (b ωB 1, b ωB 2, b ωB 3, b ωB 4, b ωB 5) = (2, 3, 4, 4, 4) := by
  have hωA : ωA = ![4, 1, 3, 9, 0] := by
    funext i
    apply Fin.ext
    have := hA i
    fin_cases i <;> simp [num] at this ⊢ <;> omega
  have hωB : ωB = ![6, 1, 3, 0, 4] := by
    funext i
    apply Fin.ext
    have := hB i
    fin_cases i <;> simp [num] at this ⊢ <;> omega
  subst hωA hωB
  decide

/-- A の結果と B の結果の組のうち，A だけで決まる事象 EA と B だけで決まる事象 EB がともに起こるものの
個数は，それぞれの個数の積。 -/
theorem card_filter_and (EA EB : (Fin 5 → Fin 10) → Prop) [DecidablePred EA] [DecidablePred EB] :
    #{ω : (Fin 5 → Fin 10) × (Fin 5 → Fin 10) | EA ω.1 ∧ EB ω.2} =
      #{ωA | EA ωA} * #{ωB | EB ωB} := by
  rw [← card_product, ← filter_product, univ_product_univ]

/-- A だけで決まる事象の確率は，A の結果 10⁵ 通りのうちその事象が起こるものの割合。 -/
theorem prob_fst (EA : (Fin 5 → Fin 10) → Prop) [DecidablePred EA] :
    prob (fun ωA _ ↦ EA ωA) = #{ωA | EA ωA} / 10 ^ 5 := by
  have h := card_filter_and EA (fun _ ↦ True)
  simp only [and_true, filter_true, card_univ, Fintype.card_fun, Fintype.card_fin] at h
  unfold prob
  rw [h]
  push_cast
  field_simp
  ring

/-- B だけで決まる事象の確率は，B の結果 10⁵ 通りのうちその事象が起こるものの割合。 -/
theorem prob_snd (EB : (Fin 5 → Fin 10) → Prop) [DecidablePred EB] :
    prob (fun _ ωB ↦ EB ωB) = #{ωB | EB ωB} / 10 ^ 5 := by
  have h := card_filter_and (fun _ ↦ True) EB
  simp only [true_and, filter_true, card_univ, Fintype.card_fun, Fintype.card_fin] at h
  unfold prob
  rw [h]
  push_cast
  field_simp
  ring

/-- 積の法則：A に関する事象 EA と B に関する事象 EB は独立なので，ともに起こる確率は
それぞれの確率の積。 -/
theorem prob_eq_mul (E : (Fin 5 → Fin 10) → (Fin 5 → Fin 10) → Prop)
    [∀ ωA ωB, Decidable (E ωA ωB)] (EA EB : (Fin 5 → Fin 10) → Prop) [DecidablePred EA]
    [DecidablePred EB] (h : ∀ ωA ωB, E ωA ωB ↔ EA ωA ∧ EB ωB) :
    prob E = prob (fun ωA _ ↦ EA ωA) * prob (fun _ ωB ↦ EB ωB) := by
  rw [prob_fst, prob_snd]
  unfold prob
  rw [filter_congr (fun ω _ ↦ h ω.1 ω.2), card_filter_and]
  push_cast
  ring

/-- 5 の倍数が出たとき：a_n = a_{n-1} + 1（a_{n-1} ≤ 4），a_{n-1}（それ以外）。 -/
theorem stepA_four (j : ℕ) : stepA j 4 = if j ≤ 4 then j + 1 else j := by
  unfold stepA
  simp [num]

/-- 5 の倍数でない数字が出たとき：a_n = a_{n-1} + 2（a_{n-1} ≤ 3），a_{n-1}（それ以外）。 -/
theorem stepA_zero (j : ℕ) : stepA j 0 = if j ≤ 3 then j + 2 else j := by
  unfold stepA
  simp [num]

/-- A で 1 回まわした結果 x に対する (ii) の値は，5 の倍数（5，10）が出たときは x = 4（数字 5）の
ときと，そうでないときは x = 0（数字 1）のときと同じ。 -/
theorem stepA_eq (j : ℕ) (x : Fin 10) :
    stepA j x = if 5 ∣ num x then stepA j 4 else stepA j 0 := by
  rw [stepA_four, stepA_zero]
  unfold stepA
  by_cases hx : 5 ∣ num x <;> simp [hx]

/-- 1 回まわして (ii) の値が条件 Q を満たす結果の個数：5 の倍数は 2 通り，そうでない数字は 8 通り。 -/
theorem card_stepA (Q : ℕ → Prop) [DecidablePred Q] (j : ℕ) :
    #{x | Q (stepA j x)} = (if Q (stepA j 4) then 2 else 0) + (if Q (stepA j 0) then 8 else 0) := by
  have h : univ.filter (fun x : Fin 10 ↦ Q (stepA j x)) =
      univ.filter fun x ↦ if 5 ∣ num x then Q (stepA j 4) else Q (stepA j 0) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [stepA_eq j x, apply_ite Q]
  rw [h]
  by_cases h4 : Q (stepA j 4) <;> by_cases h0 : Q (stepA j 0) <;>
    simp only [h4, h0, ite_true, ite_false] <;> decide

/-- 奇数が出たとき：b_n = b_{n-1} + 2（b_{n-1} ≤ 3），b_{n-1}（それ以外）。 -/
theorem stepB_zero (j : ℕ) : stepB j 0 = if j ≤ 3 then j + 2 else j := by
  unfold stepB
  simp [num]

/-- 偶数が出たとき：b_n = b_{n-1} + 1（b_{n-1} ≤ 4），b_{n-1}（それ以外）。 -/
theorem stepB_one (j : ℕ) : stepB j 1 = if j ≤ 4 then j + 1 else j := by
  unfold stepB
  simp [num]

/-- B で 1 回まわした結果 x に対する (iii) の値は，奇数が出たときは x = 0（数字 1）のときと，
偶数が出たときは x = 1（数字 2）のときと同じ。 -/
theorem stepB_eq (j : ℕ) (x : Fin 10) :
    stepB j x = if Odd (num x) then stepB j 0 else stepB j 1 := by
  rw [stepB_zero, stepB_one]
  unfold stepB
  by_cases hx : Odd (num x)
  · simp [hx, Nat.not_even_iff_odd.mpr hx]
  · simp [hx, Nat.not_odd_iff_even.mp hx]

/-- 1 回まわして (iii) の値が条件 Q を満たす結果の個数：奇数は 5 通り，偶数は 5 通り。 -/
theorem card_stepB (Q : ℕ → Prop) [DecidablePred Q] (j : ℕ) :
    #{x | Q (stepB j x)} = (if Q (stepB j 0) then 5 else 0) + (if Q (stepB j 1) then 5 else 0) := by
  have h : univ.filter (fun x : Fin 10 ↦ Q (stepB j x)) =
      univ.filter fun x ↦ if Odd (num x) then Q (stepB j 0) else Q (stepB j 1) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    rw [stepB_eq j x, apply_ite Q]
  rw [h]
  by_cases h0 : Q (stepB j 0) <;> by_cases h1 : Q (stepB j 1) <;>
    simp only [h0, h1, ite_true, ite_false] <;> decide

/-- (ii) で a_{n-1} ≤ 5 なら a_n ≤ 5。 -/
theorem stepA_le (s : ℕ) (hs : s ≤ 5) (x : Fin 10) : stepA s x ≤ 5 := by
  unfold stepA
  split_ifs <;> omega

/-- (iii) で b_{n-1} ≤ 5 なら b_n ≤ 5。 -/
theorem stepB_le (s : ℕ) (hs : s ≤ 5) (x : Fin 10) : stepB s x ≤ 5 := by
  unfold stepB
  split_ifs <;> omega

/-- a_n から a_{n+1} への推移：a_n = j のとき，5 の倍数が出て a_{n+1} = stepA j 4 となる確率は 1/5，
そうでない数字が出て a_{n+1} = stepA j 0 となる確率は 4/5 なので，(a_n, a_{n+1}) が Q を満たす
確率は Σ_j P(a_n = j)((1/5)[Q(j, stepA j 4)] + (4/5)[Q(j, stepA j 0)])。 -/
theorem probA_step (Q : ℕ → ℕ → Prop) [∀ j k, Decidable (Q j k)] {n : ℕ} (hn : n < 5) :
    prob (fun ωA _ ↦ Q (a ωA n) (a ωA (n + 1))) =
      ∑ j ∈ range 6, prob (fun ωA _ ↦ a ωA n = j) *
        ((if Q j (stepA j 4) then 1 / 5 else 0) + (if Q j (stepA j 0) then 4 / 5 else 0)) := by
  have h : #{ωA | Q (a ωA n) (a ωA (n + 1))} * 10 =
      ∑ j ∈ range 6, #{ωA | a ωA n = j} * #{x | Q j (stepA j x)} :=
    card_step stepA stepA_le Q hn
  have hq : (#{ωA | Q (a ωA n) (a ωA (n + 1))} : ℚ) =
      (∑ j ∈ range 6, (#{ωA | a ωA n = j} : ℚ) * #{x | Q j (stepA j x)}) / 10 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast h
  rw [prob_fst, hq]
  simp_rw [prob_fst]
  rw [sum_div, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [card_stepA (Q j)]
  push_cast
  split_ifs <;> ring

/-- b_n から b_{n+1} への推移：b_n = j のとき，奇数が出て b_{n+1} = stepB j 0 となる確率は 1/2，
偶数が出て b_{n+1} = stepB j 1 となる確率は 1/2 なので，(b_n, b_{n+1}) が Q を満たす確率は
Σ_j P(b_n = j)((1/2)[Q(j, stepB j 0)] + (1/2)[Q(j, stepB j 1)])。 -/
theorem probB_step (Q : ℕ → ℕ → Prop) [∀ j k, Decidable (Q j k)] {n : ℕ} (hn : n < 5) :
    prob (fun _ ωB ↦ Q (b ωB n) (b ωB (n + 1))) =
      ∑ j ∈ range 6, prob (fun _ ωB ↦ b ωB n = j) *
        ((if Q j (stepB j 0) then 1 / 2 else 0) + (if Q j (stepB j 1) then 1 / 2 else 0)) := by
  have h : #{ωB | Q (b ωB n) (b ωB (n + 1))} * 10 =
      ∑ j ∈ range 6, #{ωB | b ωB n = j} * #{x | Q j (stepB j x)} :=
    card_step stepB stepB_le Q hn
  have hq : (#{ωB | Q (b ωB n) (b ωB (n + 1))} : ℚ) =
      (∑ j ∈ range 6, (#{ωB | b ωB n = j} : ℚ) * #{x | Q j (stepB j x)}) / 10 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast h
  rw [prob_snd, hq]
  simp_rw [prob_snd]
  rw [sum_div, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [card_stepB (Q j)]
  push_cast
  split_ifs <;> ring

/-- a₀ = 0 なので，P(a₀ = k) は k = 0 のとき 1，それ以外 0。 -/
theorem probA_zero (k : ℕ) : prob (fun ωA _ ↦ a ωA 0 = k) = if k = 0 then 1 else 0 := by
  rw [prob_fst]
  split_ifs with hk
  · subst hk
    norm_num [a_zero]
  · simp [a_zero, Ne.symm hk]

/-- b₀ = 0 なので，P(b₀ = k) は k = 0 のとき 1，それ以外 0。 -/
theorem probB_zero (k : ℕ) : prob (fun _ ωB ↦ b ωB 0 = k) = if k = 0 then 1 else 0 := by
  rw [prob_snd]
  split_ifs with hk
  · subst hk
    norm_num [b_zero]
  · simp [b_zero, Ne.symm hk]

/-- [1] n = 1：P(a₁ = 1) = 1/5，P(a₁ = 2) = 4/5（ほかの値は確率 0）。 -/
theorem probA_one (k : ℕ) :
    prob (fun ωA _ ↦ a ωA 1 = k) =
      if k = 1 then 1 / 5 else if k = 2 then 4 / 5 else 0 := by
  rw [probA_step (fun _ k' ↦ k' = k) (n := 0) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_zero, stepA_four, stepA_zero]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [2] n = 2：P(a₂ = 2) = 1/25，P(a₂ = 3) = 8/25，P(a₂ = 4) = 16/25（ほかの値は確率 0）。 -/
theorem probA_two (k : ℕ) :
    prob (fun ωA _ ↦ a ωA 2 = k) =
      if k = 2 then 1 / 25 else if k = 3 then 8 / 25 else if k = 4 then 16 / 25 else 0 := by
  rw [probA_step (fun _ k' ↦ k' = k) (n := 1) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_one, stepA_four, stepA_zero]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [3] n = 3：P(a₃ = 3) = 1/125，P(a₃ = 4) = 76/125，P(a₃ = 5) = 48/125（ほかの値は確率 0）。 -/
theorem probA_three (k : ℕ) :
    prob (fun ωA _ ↦ a ωA 3 = k) =
      if k = 3 then 1 / 125 else if k = 4 then 76 / 125 else if k = 5 then 48 / 125 else 0 := by
  rw [probA_step (fun _ k' ↦ k' = k) (n := 2) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_two, stepA_four, stepA_zero]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [4] n = 4：P(a₄ = 4) = 61/125，P(a₄ = 5) = 64/125（ほかの値は確率 0）。 -/
theorem probA_four (k : ℕ) :
    prob (fun ωA _ ↦ a ωA 4 = k) =
      if k = 4 then 61 / 125 else if k = 5 then 64 / 125 else 0 := by
  rw [probA_step (fun _ k' ↦ k' = k) (n := 3) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_three, stepA_four, stepA_zero]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [1] n = 1：P(b₁ = 1) = 1/2，P(b₁ = 2) = 1/2（ほかの値は確率 0）。 -/
theorem probB_one (k : ℕ) :
    prob (fun _ ωB ↦ b ωB 1 = k) =
      if k = 1 then 1 / 2 else if k = 2 then 1 / 2 else 0 := by
  rw [probB_step (fun _ k' ↦ k' = k) (n := 0) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_zero, stepB_zero, stepB_one]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [2] n = 2：P(b₂ = 2) = 1/4，P(b₂ = 3) = 1/2，P(b₂ = 4) = 1/4（ほかの値は確率 0）。 -/
theorem probB_two (k : ℕ) :
    prob (fun _ ωB ↦ b ωB 2 = k) =
      if k = 2 then 1 / 4 else if k = 3 then 1 / 2 else if k = 4 then 1 / 4 else 0 := by
  rw [probB_step (fun _ k' ↦ k' = k) (n := 1) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_one, stepB_zero, stepB_one]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [3] n = 3：P(b₃ = 3) = 1/8，P(b₃ = 4) = 1/2，P(b₃ = 5) = 3/8（ほかの値は確率 0）。 -/
theorem probB_three (k : ℕ) :
    prob (fun _ ωB ↦ b ωB 3 = k) =
      if k = 3 then 1 / 8 else if k = 4 then 1 / 2 else if k = 5 then 3 / 8 else 0 := by
  rw [probB_step (fun _ k' ↦ k' = k) (n := 2) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_two, stepB_zero, stepB_one]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [4] n = 4：P(b₄ = 4) = 5/16，P(b₄ = 5) = 11/16（ほかの値は確率 0）。 -/
theorem probB_four (k : ℕ) :
    prob (fun _ ωB ↦ b ωB 4 = k) =
      if k = 4 then 5 / 16 else if k = 5 then 11 / 16 else 0 := by
  rw [probB_step (fun _ k' ↦ k' = k) (n := 3) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_three, stepB_zero, stepB_one]
  norm_num
  obtain hk | hk := lt_or_ge k 6
  · interval_cases k <;> norm_num
  · have h : ∀ c < 6, (c = k ↔ False) ∧ (k = c ↔ False) := fun c hc ↦
      ⟨iff_false_intro (by omega), iff_false_intro (by omega)⟩
    simp [h]

/-- [3] P(a₂ < 5 かつ a₃ = 5) = 48/125。 -/
theorem probA_lt_eq_five_three : prob (fun ωA _ ↦ a ωA 2 < 5 ∧ a ωA 3 = 5) = 48 / 125 := by
  rw [probA_step (fun j k ↦ j < 5 ∧ k = 5) (n := 2) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_two, stepA_four, stepA_zero]
  norm_num

/-- [3] P(a₃ < 5) = 77/125。 -/
theorem probA_lt_three : prob (fun ωA _ ↦ a ωA 3 < 5) = 77 / 125 := by
  rw [probA_step (fun _ k ↦ k < 5) (n := 2) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_two, stepA_four, stepA_zero]
  norm_num

/-- [4] P(a₃ < 5 かつ a₄ = 5) = 16/125。 -/
theorem probA_lt_eq_five_four : prob (fun ωA _ ↦ a ωA 3 < 5 ∧ a ωA 4 = 5) = 16 / 125 := by
  rw [probA_step (fun j k ↦ j < 5 ∧ k = 5) (n := 3) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_three, stepA_four, stepA_zero]
  norm_num

/-- [4] P(a₄ < 5) = 61/125。 -/
theorem probA_lt_four : prob (fun ωA _ ↦ a ωA 4 < 5) = 61 / 125 := by
  rw [probA_step (fun _ k ↦ k < 5) (n := 3) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_three, stepA_four, stepA_zero]
  norm_num

/-- [5] P(a₄ < 5 かつ a₅ = 5) = 61/625。 -/
theorem probA_lt_eq_five_five : prob (fun ωA _ ↦ a ωA 4 < 5 ∧ a ωA 5 = 5) = 61 / 625 := by
  rw [probA_step (fun j k ↦ j < 5 ∧ k = 5) (n := 4) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_four, stepA_four, stepA_zero]
  norm_num

/-- [5] P(a₅ < 5) = 244/625。 -/
theorem probA_lt_five : prob (fun ωA _ ↦ a ωA 5 < 5) = 244 / 625 := by
  rw [probA_step (fun _ k ↦ k < 5) (n := 4) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probA_four, stepA_four, stepA_zero]
  norm_num

/-- [2] P(b₂ < 5) = 1。 -/
theorem probB_lt_two : prob (fun _ ωB ↦ b ωB 2 < 5) = 1 := by
  rw [probB_step (fun _ k ↦ k < 5) (n := 1) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_one, stepB_zero, stepB_one]
  norm_num

/-- [3] P(b₂ < 5 かつ b₃ = 5) = 3/8。 -/
theorem probB_lt_eq_five_three : prob (fun _ ωB ↦ b ωB 2 < 5 ∧ b ωB 3 = 5) = 3 / 8 := by
  rw [probB_step (fun j k ↦ j < 5 ∧ k = 5) (n := 2) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_two, stepB_zero, stepB_one]
  norm_num

/-- [3] P(b₃ < 5) = 5/8。 -/
theorem probB_lt_three : prob (fun _ ωB ↦ b ωB 3 < 5) = 5 / 8 := by
  rw [probB_step (fun _ k ↦ k < 5) (n := 2) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_two, stepB_zero, stepB_one]
  norm_num

/-- [4] P(b₃ < 5 かつ b₄ = 5) = 5/16。 -/
theorem probB_lt_eq_five_four : prob (fun _ ωB ↦ b ωB 3 < 5 ∧ b ωB 4 = 5) = 5 / 16 := by
  rw [probB_step (fun j k ↦ j < 5 ∧ k = 5) (n := 3) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_three, stepB_zero, stepB_one]
  norm_num

/-- [4] P(b₄ < 5) = 5/16。 -/
theorem probB_lt_four : prob (fun _ ωB ↦ b ωB 4 < 5) = 5 / 16 := by
  rw [probB_step (fun _ k ↦ k < 5) (n := 3) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_three, stepB_zero, stepB_one]
  norm_num

/-- [5] P(b₄ < 5 かつ b₅ = 5) = 5/32。 -/
theorem probB_lt_eq_five_five : prob (fun _ ωB ↦ b ωB 4 < 5 ∧ b ωB 5 = 5) = 5 / 32 := by
  rw [probB_step (fun j k ↦ j < 5 ∧ k = 5) (n := 4) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, probB_four, stepB_zero, stepB_one]
  norm_num

/-- (2) p₃ = 48/125，q₃ = 231/1000。 -/
theorem part2 : p 3 = 48 / 125 ∧ q 3 = 231 / 1000 := by
  constructor
  · unfold p
    rw [prob_eq_mul _ (fun ωA ↦ a ωA 2 < 5 ∧ a ωA 3 = 5) (fun ωB ↦ b ωB 2 < 5)
      (fun _ _ ↦ by norm_num; tauto), probA_lt_eq_five_three, probB_lt_two]
    norm_num
  · unfold q
    rw [prob_eq_mul _ (fun ωA ↦ a ωA 3 < 5) (fun ωB ↦ b ωB 2 < 5 ∧ b ωB 3 = 5)
      (fun _ _ ↦ by norm_num), probA_lt_three, probB_lt_eq_five_three]
    norm_num

/-- (3) p₄ = 2/25，q₄ = 61/400。 -/
theorem part3 : p 4 = 2 / 25 ∧ q 4 = 61 / 400 := by
  constructor
  · unfold p
    rw [prob_eq_mul _ (fun ωA ↦ a ωA 3 < 5 ∧ a ωA 4 = 5) (fun ωB ↦ b ωB 3 < 5)
      (fun _ _ ↦ by norm_num; tauto), probA_lt_eq_five_four, probB_lt_three]
    norm_num
  · unfold q
    rw [prob_eq_mul _ (fun ωA ↦ a ωA 4 < 5) (fun ωB ↦ b ωB 3 < 5 ∧ b ωB 4 = 5)
      (fun _ _ ↦ by norm_num), probA_lt_four, probB_lt_eq_five_four]
    norm_num

/-- (4) p₅ = 61/2000，q₅ = 61/1000。 -/
theorem part4 : p 5 = 61 / 2000 ∧ q 5 = 61 / 1000 := by
  constructor
  · unfold p
    rw [prob_eq_mul _ (fun ωA ↦ a ωA 4 < 5 ∧ a ωA 5 = 5) (fun ωB ↦ b ωB 4 < 5)
      (fun _ _ ↦ by norm_num; tauto), probA_lt_eq_five_five, probB_lt_four]
    norm_num
  · unfold q
    rw [prob_eq_mul _ (fun ωA ↦ a ωA 5 < 5) (fun ωB ↦ b ωB 4 < 5 ∧ b ωB 5 = 5)
      (fun _ _ ↦ by norm_num), probA_lt_five, probB_lt_eq_five_five]
    norm_num

end NyushiMath.YNU.Y2026.Science.Problem02
