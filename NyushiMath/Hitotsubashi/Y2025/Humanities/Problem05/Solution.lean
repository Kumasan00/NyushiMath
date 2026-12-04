module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem05/README.md)

5 点を型 `Pt` の値で，線分を両端の組 `Sym2 Pt` で表す。点の列 P_1, …, P_n は
`P : Fin n → Pt` で持ち，P_k を `pt P k` と書く。P_1, …, P_n が列 P になる確率は，
P_1 = A のとき，各 k = 1, …, n - 1 について P_k を端点とする線分から線分 P_k P_{k+1} を
えらぶ確率を掛け合わせたもの（P_1 ≠ A の列は考えない）。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem05

open Finset

/-- 5 点 A, B, C, D, E。 -/
inductive Pt
  | A | B | C | D | E
  deriving DecidableEq

open Pt

instance : Fintype Pt := ⟨{A, B, C, D, E}, by intro x; cases x <;> decide⟩

/-- 図の 5 本の線分 AB, BC, BD, CE, DE。 -/
def segs : Finset (Sym2 Pt) := {s(A, B), s(B, C), s(B, D), s(C, E), s(D, E)}

/-- P_k = x のとき P_{k+1} = y となる確率：x を端点とする線分からひとつ無作為にえらんだものが
線分 xy である確率（xy が線分でなければ 0）。 -/
def move (x y : Pt) : ℚ :=
  if s(x, y) ∈ segs then 1 / #{e ∈ segs | x ∈ e} else 0

/-- 点の列 P の k 番目の点 P_k（1 ≤ k ≤ n）。範囲外の k では A とするが，使われない。 -/
def pt {n : ℕ} (P : Fin n → Pt) (k : ℕ) : Pt :=
  if h : 1 ≤ k ∧ k ≤ n then P ⟨k - 1, by omega⟩ else A

/-- P_1 = A から始めて P_1, …, P_n が列 P になる確率：k = 1, …, n - 1 について P_k から
P_{k+1} に移る確率の積。 -/
def weight {n : ℕ} (P : Fin n → Pt) : ℚ :=
  ∏ k ∈ Ico 1 n, move (pt P k) (pt P (k + 1))

/-- P_1, …, P_n が事象 S を満たす確率：P_1 = A で S を満たす列 P の確率の和。 -/
def prob (n : ℕ) (S : (Fin n → Pt) → Prop) [DecidablePred S] : ℚ :=
  ∑ P : Fin n → Pt with pt P 1 = A ∧ S P, weight P

/-- (1) の対象 p_n：P_n が A または B である確率。 -/
def p (n : ℕ) : ℚ := prob n fun P ↦ pt P n = A ∨ pt P n = B

/-- (2) の対象 q_n：P_n が A または B であるとき，k = 1, 2, …, n のいずれに対しても
P_k = E とはならない条件付き確率。 -/
def q (n : ℕ) : ℚ :=
  prob n (fun P ↦ (pt P n = A ∨ pt P n = B) ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) /
    prob n (fun P ↦ pt P n = A ∨ pt P n = B)

/-- 線分 xy があれば，x から y に移る確率は 1 / (x を端点とする線分の本数)。 -/
theorem move_of_mem {x y : Pt} (h : s(x, y) ∈ segs) : move x y = 1 / #{e ∈ segs | x ∈ e} := by
  simp [move, h]

/-- 線分 xy がなければ，x から y に移る確率は 0。 -/
theorem move_of_notMem {x y : Pt} (h : s(x, y) ∉ segs) : move x y = 0 := by
  simp [move, h]

/-- A を端点とする線分は 1 本。 -/
theorem deg_A : #{e ∈ segs | A ∈ e} = 1 := by decide

/-- B を端点とする線分は 3 本。 -/
theorem deg_B : #{e ∈ segs | B ∈ e} = 3 := by decide

/-- C を端点とする線分は 2 本。 -/
theorem deg_C : #{e ∈ segs | C ∈ e} = 2 := by decide

/-- D を端点とする線分は 2 本。 -/
theorem deg_D : #{e ∈ segs | D ∈ e} = 2 := by decide

/-- E を端点とする線分は 2 本。 -/
theorem deg_E : #{e ∈ segs | E ∈ e} = 2 := by decide

/-- 5 点についての和を書き下す。 -/
theorem sum_univ_pt (f : Pt → ℚ) : ∑ x, f x = f A + f B + f C + f D + f E := by
  rw [show (Finset.univ : Finset Pt) = {A, B, C, D, E} from rfl]
  simp [Finset.sum_insert]
  ring

/-- 列の末尾に点 y を付け足しても，P_k（k ≤ n）は変わらない。 -/
theorem pt_snoc_of_le {n : ℕ} (Q : Fin n → Pt) (y : Pt) {k : ℕ} (hk : k ≤ n) :
    pt (Fin.snoc (α := fun _ ↦ Pt) Q y) k = pt Q k := by
  unfold pt
  by_cases h : 1 ≤ k
  · simp [h, hk, show k ≤ n + 1 by omega, Fin.snoc, show k - 1 < n by omega]
  · simp [h]

/-- 列の末尾に点 y を付け足すと，P_{n+1} = y。 -/
theorem pt_snoc_last {n : ℕ} (Q : Fin n → Pt) (y : Pt) :
    pt (Fin.snoc (α := fun _ ↦ Pt) Q y) (n + 1) = y := by
  simp [pt, Fin.snoc]

/-- n ≥ 1 のとき，列の末尾に点 y を付け足した列の確率は，もとの列の確率に P_n から y に移る
確率を掛けたもの。 -/
theorem weight_snoc {n : ℕ} (hn : 1 ≤ n) (Q : Fin n → Pt) (y : Pt) :
    weight (Fin.snoc (α := fun _ ↦ Pt) Q y) = weight Q * move (pt Q n) y := by
  unfold weight
  rw [Finset.prod_Ico_succ_top hn, pt_snoc_of_le Q y le_rfl, pt_snoc_last]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  rw [pt_snoc_of_le Q y (by omega), pt_snoc_of_le Q y (by omega)]

/-- 確率を，すべての列についての和で書く。 -/
theorem prob_eq_sum_ite (n : ℕ) (S : (Fin n → Pt) → Prop) [DecidablePred S] :
    prob n S = ∑ P, if pt P 1 = A ∧ S P then weight P else 0 := by
  rw [prob, Finset.sum_filter]

/-- 同値な事象の確率は等しい。 -/
theorem prob_congr {n : ℕ} {S T : (Fin n → Pt) → Prop} [DecidablePred S] [DecidablePred T]
    (h : ∀ P, S P ↔ T P) : prob n S = prob n T := by
  simp only [prob_eq_sum_ite, h]

/-- 排反な事象の和事象の確率は，それぞれの確率の和。 -/
theorem prob_or {n : ℕ} (S T : (Fin n → Pt) → Prop) [DecidablePred S] [DecidablePred T]
    (h : ∀ P, S P → ¬T P) : prob n (fun P ↦ S P ∨ T P) = prob n S + prob n T := by
  simp only [prob_eq_sum_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hS : S P
  · simp [hS, h P hS]
  · simp [hS]

/-- n = 1 のとき，事象 S の確率は，列 P_1 = A が S を満たすかどうかで 1 か 0。 -/
theorem prob_one (S : (Fin 1 → Pt) → Prop) [DecidablePred S] :
    prob 1 S = if S (fun _ ↦ A) then 1 else 0 := by
  rw [prob_eq_sum_ite, Fintype.sum_eq_single (fun _ ↦ A)]
  · simp [pt, weight]
  · intro P hP
    have : pt P 1 ≠ A := by
      intro h
      apply hP
      funext i
      rw [Subsingleton.elim i 0]
      simpa [pt] using h
    simp [this]

/-- n ≥ 1 のとき，P_{n+1} = y で列が条件を満たす確率は，P_n = x で P_1, …, P_n が条件 R を
満たす確率に x から y に移る確率を掛けて，x について足したもの。 -/
theorem prob_succ {n : ℕ} (hn : 1 ≤ n) (S : (Fin (n + 1) → Pt) → Prop) [DecidablePred S]
    (R : (Fin n → Pt) → Prop) [DecidablePred R] (y : Pt)
    (hS : ∀ Q y', S (Fin.snoc (α := fun _ ↦ Pt) Q y') ↔ R Q ∧ y' = y) :
    prob (n + 1) S = ∑ x, prob n (fun Q ↦ pt Q n = x ∧ R Q) * move x y := by
  simp only [prob_eq_sum_ite, Finset.sum_mul]
  rw [← (Fin.snocEquiv fun _ ↦ Pt).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (γ := Pt)]
  apply Finset.sum_congr rfl
  intro Q _
  simp only [Fin.snocEquiv_apply, pt_snoc_of_le Q _ hn, hS, weight_snoc hn]
  rw [Fintype.sum_eq_single y (fun y' hy' ↦ by simp [hy']),
    Fintype.sum_eq_single (pt Q n) (fun x hx ↦ by simp [Ne.symm hx])]
  by_cases h : pt Q 1 = A ∧ R Q <;> simp [h]

/-- n ≥ 1 のとき，P_{n+1} = y の確率は，P_n = x の確率に x から y に移る確率を掛けて
x について足したもの。 -/
theorem dist_succ {n : ℕ} (hn : 1 ≤ n) (y : Pt) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = y) =
      ∑ x, prob n (fun P ↦ pt P n = x) * move x y := by
  rw [prob_succ hn _ (fun _ ↦ True) y (fun Q y' ↦ by simp [pt_snoc_last])]
  simp only [and_true]

/-- n ≥ 1，y ≠ E のとき，P_1, …, P_{n+1} がどれも E でなく P_{n+1} = y である確率は，
P_1, …, P_n がどれも E でなく P_n = x である確率に x から y に移る確率を掛けて
x について足したもの。 -/
theorem avoid_succ {n : ℕ} (hn : 1 ≤ n) {y : Pt} (hy : y ≠ E) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = y ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
      ∑ x, prob n (fun P ↦ pt P n = x ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) * move x y := by
  refine prob_succ hn _ _ y fun Q y' ↦ ?_
  rw [pt_snoc_last]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨fun k hk ↦ ?_, rfl⟩
    rw [Finset.mem_Icc] at hk
    rw [← pt_snoc_of_le Q y' hk.2]
    exact h k (Finset.mem_Icc.2 ⟨hk.1, by omega⟩)
  · rintro ⟨h, rfl⟩
    refine ⟨rfl, fun k hk ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · rw [pt_snoc_of_le Q y' (by omega)]
      exact h k (Finset.mem_Icc.2 ⟨hk.1, by omega⟩)
    · rw [show k = n + 1 by omega, pt_snoc_last]
      exact hy

/-- P_1, …, P_n がどれも E でないとき，P_n = E とはならない。 -/
theorem avoid_E {n : ℕ} (hn : 1 ≤ n) :
    prob n (fun P ↦ pt P n = E ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0 := by
  rw [prob_eq_sum_ite]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  refine ite_eq_right_iff.2 fun ⟨_, h, h'⟩ ↦ ?_
  exact absurd h (h' n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩))

/-- P_{n+1} = A となるのは P_n = B から A に移るとき。 -/
theorem dist_succ_A {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = A) = prob n (fun P ↦ pt P n = B) / 3 := by
  rw [dist_succ hn, sum_univ_pt]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_B]
  ring

/-- P_{n+1} = B となるのは P_n = A, C, D から B に移るとき。 -/
theorem dist_succ_B {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = B) =
      prob n (fun P ↦ pt P n = A) + prob n (fun P ↦ pt P n = C) / 2 +
        prob n (fun P ↦ pt P n = D) / 2 := by
  rw [dist_succ hn, sum_univ_pt]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_A, deg_C, deg_D]
  ring

/-- P_{n+1} = C となるのは P_n = B, E から C に移るとき。 -/
theorem dist_succ_C {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = C) =
      prob n (fun P ↦ pt P n = B) / 3 + prob n (fun P ↦ pt P n = E) / 2 := by
  rw [dist_succ hn, sum_univ_pt]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_B, deg_E]
  ring

/-- P_{n+1} = D となるのは P_n = B, E から D に移るとき。 -/
theorem dist_succ_D {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = D) =
      prob n (fun P ↦ pt P n = B) / 3 + prob n (fun P ↦ pt P n = E) / 2 := by
  rw [dist_succ hn, sum_univ_pt]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_B, deg_E]
  ring

/-- P_{n+1} = E となるのは P_n = C, D から E に移るとき。 -/
theorem dist_succ_E {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = E) =
      prob n (fun P ↦ pt P n = C) / 2 + prob n (fun P ↦ pt P n = D) / 2 := by
  rw [dist_succ hn, sum_univ_pt]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_C, deg_D]
  ring

/-- P_n が A, C, D のいずれか（C, D の確率は等しい）ならば，P_{n+1} は B または E。 -/
theorem dist_step_odd {n : ℕ} (hn : 1 ≤ n) {a c : ℚ}
    (hA : prob n (fun P ↦ pt P n = A) = a) (hB : prob n (fun P ↦ pt P n = B) = 0)
    (hC : prob n (fun P ↦ pt P n = C) = c) (hD : prob n (fun P ↦ pt P n = D) = c)
    (hE : prob n (fun P ↦ pt P n = E) = 0) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = A) = 0 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = B) = a + c ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = C) = 0 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = D) = 0 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = E) = c := by
  rw [dist_succ_A hn, dist_succ_B hn, dist_succ_C hn, dist_succ_D hn, dist_succ_E hn,
    hA, hB, hC, hD, hE]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- P_n が B または E ならば，P_{n+1} は A, C, D のいずれか。 -/
theorem dist_step_even {n : ℕ} (hn : 1 ≤ n) {b e : ℚ}
    (hA : prob n (fun P ↦ pt P n = A) = 0) (hB : prob n (fun P ↦ pt P n = B) = b)
    (hC : prob n (fun P ↦ pt P n = C) = 0) (hD : prob n (fun P ↦ pt P n = D) = 0)
    (hE : prob n (fun P ↦ pt P n = E) = e) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = A) = b / 3 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = B) = 0 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = C) = b / 3 + e / 2 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = D) = b / 3 + e / 2 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = E) = 0 := by
  rw [dist_succ_A hn, dist_succ_B hn, dist_succ_C hn, dist_succ_D hn, dist_succ_E hn,
    hA, hB, hC, hD, hE]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- n = 2m + 1 のとき，P_n = A, C, D の確率はそれぞれ 1/5 + (4/5)(1/6)^m，
2/5 - (2/5)(1/6)^m，2/5 - (2/5)(1/6)^m で，P_n = B, E の確率は 0。 -/
theorem dist_odd (m : ℕ) :
    prob (2 * m + 1) (fun P ↦ pt P (2 * m + 1) = A) = 1 / 5 + 4 / 5 * (1 / 6) ^ m ∧
      prob (2 * m + 1) (fun P ↦ pt P (2 * m + 1) = B) = 0 ∧
      prob (2 * m + 1) (fun P ↦ pt P (2 * m + 1) = C) = 2 / 5 - 2 / 5 * (1 / 6) ^ m ∧
      prob (2 * m + 1) (fun P ↦ pt P (2 * m + 1) = D) = 2 / 5 - 2 / 5 * (1 / 6) ^ m ∧
      prob (2 * m + 1) (fun P ↦ pt P (2 * m + 1) = E) = 0 := by
  induction m with
  | zero => simp [prob_one, pt]; norm_num
  | succ m ih =>
    obtain ⟨hA, hB, hC, hD, hE⟩ := ih
    obtain ⟨hA, hB, hC, hD, hE⟩ := dist_step_odd (by omega) hA hB hC hD hE
    obtain ⟨hA, hB, hC, hD, hE⟩ := dist_step_even (by omega) hA hB hC hD hE
    refine ⟨hA.trans ?_, hB, hC.trans ?_, hD.trans ?_, hE⟩ <;> ring

/-- n = 2m + 2 のとき，P_n = B, E の確率はそれぞれ 3/5 + (2/5)(1/6)^m，
2/5 - (2/5)(1/6)^m で，P_n = A, C, D の確率は 0。 -/
theorem dist_even (m : ℕ) :
    prob (2 * m + 2) (fun P ↦ pt P (2 * m + 2) = A) = 0 ∧
      prob (2 * m + 2) (fun P ↦ pt P (2 * m + 2) = B) = 3 / 5 + 2 / 5 * (1 / 6) ^ m ∧
      prob (2 * m + 2) (fun P ↦ pt P (2 * m + 2) = C) = 0 ∧
      prob (2 * m + 2) (fun P ↦ pt P (2 * m + 2) = D) = 0 ∧
      prob (2 * m + 2) (fun P ↦ pt P (2 * m + 2) = E) = 2 / 5 - 2 / 5 * (1 / 6) ^ m := by
  obtain ⟨hA, hB, hC, hD, hE⟩ := dist_odd m
  obtain ⟨hA, hB, hC, hD, hE⟩ := dist_step_odd (by omega) hA hB hC hD hE
  exact ⟨hA, hB.trans (by ring), hC, hD, hE⟩

/-- p_n は P_n = A の確率と P_n = B の確率の和。 -/
theorem p_eq (n : ℕ) :
    p n = prob n (fun P ↦ pt P n = A) + prob n (fun P ↦ pt P n = B) :=
  prob_or _ _ fun _ h h' ↦ absurd (h.symm.trans h') (by decide)

/-- P_1, …, P_{n+1} がどれも E でなく P_{n+1} = A となるのは P_n = B から A に移るとき。 -/
theorem avoid_succ_A {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = A ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
      prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) / 3 := by
  rw [avoid_succ hn (by decide), sum_univ_pt]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_B]
  ring

/-- P_1, …, P_{n+1} がどれも E でなく P_{n+1} = B となるのは P_n = A, C, D から B に移るとき。 -/
theorem avoid_succ_B {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = B ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
      prob n (fun P ↦ pt P n = A ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) +
        prob n (fun P ↦ pt P n = C ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) / 2 +
        prob n (fun P ↦ pt P n = D ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) / 2 := by
  rw [avoid_succ hn (by decide), sum_univ_pt]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_A, deg_C, deg_D]
  ring

/-- P_1, …, P_{n+1} がどれも E でなく P_{n+1} = C となるのは P_n = B から C に移るとき。 -/
theorem avoid_succ_C {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = C ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
      prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) / 3 := by
  rw [avoid_succ hn (by decide), sum_univ_pt, avoid_E hn]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_B]
  ring

/-- P_1, …, P_{n+1} がどれも E でなく P_{n+1} = D となるのは P_n = B から D に移るとき。 -/
theorem avoid_succ_D {n : ℕ} (hn : 1 ≤ n) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = D ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
      prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) / 3 := by
  rw [avoid_succ hn (by decide), sum_univ_pt, avoid_E hn]
  simp (disch := decide) only [move_of_mem, move_of_notMem, deg_B]
  ring

/-- E を通らずに P_n が A, C, D のいずれか（C, D の確率は等しい）ならば，E を通らずに
P_{n+1} = B となる。 -/
theorem avoid_step_odd {n : ℕ} (hn : 1 ≤ n) {a c : ℚ}
    (hA : prob n (fun P ↦ pt P n = A ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = a)
    (hB : prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0)
    (hC : prob n (fun P ↦ pt P n = C ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = c)
    (hD : prob n (fun P ↦ pt P n = D ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = c) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = A ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) = 0 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = B ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
        a + c ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = C ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) = 0 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = D ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
        0 := by
  rw [avoid_succ_A hn, avoid_succ_B hn, avoid_succ_C hn, avoid_succ_D hn, hA, hB, hC, hD]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- E を通らずに P_n = B ならば，E を通らずに P_{n+1} は A, C, D のいずれか。 -/
theorem avoid_step_even {n : ℕ} (hn : 1 ≤ n) {b : ℚ}
    (hA : prob n (fun P ↦ pt P n = A ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0)
    (hB : prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = b)
    (hC : prob n (fun P ↦ pt P n = C ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0)
    (hD : prob n (fun P ↦ pt P n = D ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0) :
    prob (n + 1) (fun P ↦ pt P (n + 1) = A ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
        b / 3 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = B ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) = 0 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = C ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
        b / 3 ∧
      prob (n + 1) (fun P ↦ pt P (n + 1) = D ∧ ∀ k ∈ Icc (1 : ℕ) (n + (1 : ℕ)), pt P k ≠ E) =
        b / 3 := by
  rw [avoid_succ_A hn, avoid_succ_B hn, avoid_succ_C hn, avoid_succ_D hn, hA, hB, hC, hD]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- n = 2m + 2 のとき，P_1, …, P_n がどれも E でなく P_n = B である確率は (2/3)^m で，
P_n = A, C, D である確率は 0。 -/
theorem avoid_even {m n : ℕ} (hn : n = 2 * m + 2) :
    prob n (fun P ↦ pt P n = A ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0 ∧
      prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = (2 / 3) ^ m ∧
      prob n (fun P ↦ pt P n = C ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0 ∧
      prob n (fun P ↦ pt P n = D ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0 := by
  subst hn
  induction m with
  | zero =>
    obtain ⟨hA, hB, hC, hD⟩ := avoid_step_odd (n := 1) le_rfl (a := 1) (c := 0)
      (by simp [prob_one, pt]) (by simp [prob_one, pt]) (by simp [prob_one, pt])
      (by simp [prob_one, pt])
    exact ⟨hA, hB.trans (by norm_num), hC, hD⟩
  | succ m ih =>
    obtain ⟨hA, hB, hC, hD⟩ := ih
    obtain ⟨hA, hB, hC, hD⟩ := avoid_step_even (by omega) hA hB hC hD
    obtain ⟨hA, hB, hC, hD⟩ := avoid_step_odd (by omega) hA hB hC hD
    exact ⟨hA, hB.trans (by ring), hC, hD⟩

/-- n = 2m + 3 のとき，P_1, …, P_n がどれも E でなく P_n = A である確率は (2/3)^m/3 で，
P_n = B である確率は 0。 -/
theorem avoid_odd {m n : ℕ} (hn : n = 2 * m + 3) :
    prob n (fun P ↦ pt P n = A ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = (2 / 3) ^ m / 3 ∧
      prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) = 0 := by
  subst hn
  obtain ⟨hA, hB, hC, hD⟩ := avoid_even (m := m) rfl
  obtain ⟨hA, hB, -, -⟩ := avoid_step_even (by omega) hA hB hC hD
  exact ⟨hA, hB⟩

/-- q_n の分子は，E を通らずに P_n = A となる確率と P_n = B となる確率の和で，分母は p_n。 -/
theorem q_eq (n : ℕ) :
    q n = (prob n (fun P ↦ pt P n = A ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) +
        prob n (fun P ↦ pt P n = B ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E)) /
      (prob n (fun P ↦ pt P n = A) + prob n (fun P ↦ pt P n = B)) := by
  rw [q, ← p, p_eq, prob_congr fun P ↦ or_and_right]
  rw [prob_or _ _ fun _ h h' ↦ absurd (h.1.symm.trans h'.1) (by decide)]

/-- (1) p_n は，n が奇数なら 1/5 + (4/5)(1/6)^((n-1)/2)，偶数なら 3/5 + (2/5)(1/6)^((n-2)/2)。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    (Odd n → p n = 1 / 5 + 4 / 5 * (1 / 6) ^ ((n - 1) / 2)) ∧
      (Even n → p n = 3 / 5 + 2 / 5 * (1 / 6) ^ ((n - 2) / 2)) := by
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨hA, hB, -⟩ := dist_odd m
    rw [p_eq, hA, hB, show (2 * m + 1 - 1) / 2 = m by omega, add_zero]
  · rintro ⟨m, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hA, hB, -⟩ := dist_even m
    rw [show m + 1 + (m + 1) = 2 * m + 2 by ring, p_eq, hA, hB,
      show (2 * m + 2 - 2) / 2 = m by omega, zero_add]

/-- (2) q_n は，n = 1 なら 1，n が 3 以上の奇数なら 5·2^(n-2)/(6^((n-1)/2) + 4)，
偶数なら 5·2^(n-2)/(3·6^((n-2)/2) + 2)。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (n = 1 → q n = 1) ∧
      (3 ≤ n → Odd n → q n = 5 * 2 ^ (n - 2) / (6 ^ ((n - 1) / 2) + 4)) ∧
      (Even n → q n = 5 * 2 ^ (n - 2) / (3 * 6 ^ ((n - 2) / 2) + 2)) := by
  have h6 (k : ℕ) : (6 : ℚ) ^ k = 2 ^ k * 3 ^ k := by rw [← mul_pow]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    simp [q_eq, prob_one, pt]
  · rintro h3 ⟨m, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hA, hB⟩ := avoid_odd (m := m) (n := 2 * (m + 1) + 1) (by ring)
    obtain ⟨hA', hB', -⟩ := dist_odd (m + 1)
    rw [q_eq, hA, hB, hA', hB', show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega,
      show (2 * (m + 1) + 1 - 1) / 2 = m + 1 by omega, div_pow, one_div_pow, h6]
    field_simp
    ring
  · rintro ⟨m, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hA, hB, -⟩ := avoid_even (m := m) (n := m + 1 + (m + 1)) (by ring)
    obtain ⟨hA', hB', -⟩ := dist_even m
    rw [show m + 1 + (m + 1) = 2 * m + 2 by ring] at hA hB ⊢
    rw [q_eq, hA, hB, hA', hB', show 2 * m + 2 - 2 = 2 * m by omega,
      show 2 * m / 2 = m by omega, div_pow, one_div_pow, h6]
    field_simp
    ring

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem05
