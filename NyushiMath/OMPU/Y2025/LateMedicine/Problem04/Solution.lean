module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.InclusionExclusion

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem04/README.md)

番号札を取り出してもとに戻す試行を 3 回繰り返した結果を `ω : Fin 3 → Fin 10` で表す（`ω 0`，`ω 1`，
`ω 2` が順に 1，2，3 回目の結果で，記録した数字は `ω i + 1`）。10³ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem04

open Finset

/-- 番号札に書かれた数字：`d : Fin 10` は数字 d + 1 の番号札を表す（数字は 1 から 10 まで）。 -/
def num (d : Fin 10) : ℕ := (d : ℕ) + 1

/-- 記録した 3 つの数字の最大値 X。 -/
def X (ω : Fin 3 → Fin 10) : ℕ := max (num (ω 0)) (max (num (ω 1)) (num (ω 2)))

/-- 記録した 3 つの数字の最小値 Y。 -/
def Y (ω : Fin 3 → Fin 10) : ℕ := min (num (ω 0)) (min (num (ω 1)) (num (ω 2)))

/-- 事象 E の確率：試行を 3 回繰り返した結果の 10³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 10) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 10 ^ 3

/-- (3) の対象：X ≧ 8 のとき，Y ≦ 2 である条件付き確率。 -/
def condProb : ℚ := prob (fun ω ↦ 8 ≤ X ω ∧ Y ω ≤ 2) / prob (fun ω ↦ 8 ≤ X ω)

/-- 余事象の確率：E が起こらない確率は 1 - P(E)。 -/
theorem prob_not (E : (Fin 3 → Fin 10) → Prop) [DecidablePred E] :
    prob (fun ω ↦ ¬E ω) = 1 - prob E := by
  have h := NyushiMath.prob_compl (K := ℚ) E
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- 和事象の確率：P(E または F) = P(E) + P(F) - P(E かつ F)。 -/
theorem prob_or (E F : (Fin 3 → Fin 10) → Prop) [DecidablePred E] [DecidablePred F] :
    prob (fun ω ↦ E ω ∨ F ω) = prob E + prob F - prob (fun ω ↦ E ω ∧ F ω) := by
  have h : (#{ω | E ω ∨ F ω} : ℚ) + #{ω | E ω ∧ F ω} = #{ω | E ω} + #{ω | F ω} := by
    rw [filter_or, filter_and]
    exact_mod_cast card_union_add_card_inter _ _
  simp only [prob]
  linear_combination h / 10 ^ 3

/-- 最大値が u 以下であるのは，3 回とも u 以下の数字を取り出すとき。 -/
theorem X_le_iff (ω : Fin 3 → Fin 10) (u : ℕ) : X ω ≤ u ↔ ∀ i, num (ω i) ≤ u := by
  simp [X, Fin.forall_fin_succ]

/-- 最小値が l 以上であるのは，3 回とも l 以上の数字を取り出すとき。 -/
theorem le_Y_iff (ω : Fin 3 → Fin 10) (l : ℕ) : l ≤ Y ω ↔ ∀ i, l ≤ num (ω i) := by
  simp [Y, Fin.forall_fin_succ]

/-- 最小値は最大値以下。 -/
theorem Y_le_X (ω : Fin 3 → Fin 10) : Y ω ≤ X ω :=
  ((le_Y_iff ω _).1 le_rfl 0).trans ((X_le_iff ω _).1 le_rfl 0)

/-- 最小値は，取り出した数字のどれか。 -/
theorem exists_Y_eq (ω : Fin 3 → Fin 10) : ∃ i, Y ω = num (ω i) := by
  rcases min_choice (num (ω 0)) (min (num (ω 1)) (num (ω 2))) with h | h
  · exact ⟨0, h⟩
  · rcases min_choice (num (ω 1)) (num (ω 2)) with h' | h'
    · exact ⟨1, h.trans h'⟩
    · exact ⟨2, h.trans h'⟩

/-- l 以上 u 以下の数字の番号札は u - l + 1 枚。 -/
theorem card_num_between {l u n : ℕ} (hl : 1 ≤ l) (hu : u ≤ 10) (hn : l + n = u + 1) :
    #{d | l ≤ num d ∧ num d ≤ u} = n := by
  have h : ({d | l ≤ num d ∧ num d ≤ u} : Finset (Fin 10)).image num = Icc l u := by
    ext k
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Icc]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hk
      have hk' : k - 1 + 1 = k := Nat.sub_add_cancel (hl.trans hk.1)
      exact ⟨⟨k - 1, by omega⟩, by simpa [num, hk'] using hk, by simp [num, hk']⟩
  have hinj : Function.Injective num := fun a b hab ↦ Fin.ext (Nat.succ_injective hab)
  rw [← card_image_of_injective _ hinj, h, Nat.card_Icc]
  omega

/-- 3 回とも l 以上 u 以下の数字を取り出す（Y ≧ l かつ X ≦ u となる）のは (u - l + 1)³ 通り。 -/
theorem card_between {l u n : ℕ} (hl : 1 ≤ l) (hu : u ≤ 10) (hn : l + n = u + 1) :
    #{ω | l ≤ Y ω ∧ X ω ≤ u} = n ^ 3 := by
  have h := NyushiMath.card_forall (n := 3) fun _ (d : Fin 10) ↦ l ≤ num d ∧ num d ≤ u
  simp only [card_num_between hl hu hn, prod_const, card_univ, Fintype.card_fin] at h
  simp only [le_Y_iff, X_le_iff, ← forall_and]
  exact h

/-- X = Y となるのは，3 回とも同じ数字を取り出すとき。 -/
theorem X_eq_Y_iff (ω : Fin 3 → Fin 10) : X ω = Y ω ↔ ∃ d, ω = fun _ ↦ d := by
  constructor
  · intro h
    have h₁ := (X_le_iff ω _).1 h.le
    have h₂ := (le_Y_iff ω _).1 le_rfl
    refine ⟨ω 0, funext fun i ↦ Fin.ext ?_⟩
    have := h₁ i
    have := h₂ i
    have := h₁ 0
    have := h₂ 0
    simp only [num] at *
    omega
  · rintro ⟨d, rfl⟩
    simp [X, Y]

/-- X = Y となるのは (1，1，1)，(2，2，2)，…，(10，10，10) の 10 通り。 -/
theorem card_X_eq_Y : #{ω | X ω = Y ω} = 10 := by
  have h : ({ω | X ω = Y ω} : Finset _) = univ.image fun (d : Fin 10) (_ : Fin 3) ↦ d := by
    ext ω
    simp [X_eq_Y_iff, eq_comm]
  rw [h, card_image_of_injective _ fun a b hab ↦ congrFun hab 0, card_univ, Fintype.card_fin]

/-- (1) X > Y である確率は 99/100。 -/
theorem part1 : prob (fun ω ↦ Y ω < X ω) = 99 / 100 := by
  -- 余事象は X = Y。
  have h : prob (fun ω ↦ Y ω < X ω) = prob fun ω ↦ ¬X ω = Y ω := by
    simp only [prob, (Y_le_X _).lt_iff_ne, ne_comm, ne_eq]
  rw [h, prob_not, prob, card_X_eq_Y]
  norm_num

/-- 取り出した数字の集合が T ならば，X ≦ Y + 2 は，T のどの 2 つの数字の差も 2 以下であること。 -/
theorem X_le_Y_add_two_iff (ω : Fin 3 → Fin 10) :
    X ω ≤ Y ω + 2 ↔ ∀ a ∈ univ.image ω, ∀ b ∈ univ.image ω, (a : ℕ) ≤ b + 2 := by
  simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h i j
    have h₁ := (X_le_iff ω _).1 h i
    have h₂ := (le_Y_iff ω _).1 le_rfl j
    simp only [num] at h₁ h₂
    omega
  · intro h
    obtain ⟨j, hj⟩ := exists_Y_eq ω
    rw [X_le_iff, hj]
    intro i
    have := h i j
    simp only [num]
    omega

/-- k 種類の数字を取り出す場合：どの k 種類の数字の組についても，ちょうどその k 種類が出る取り出し方が
c 通りなら，X ≦ Y + 2 となる取り出し方は（どの 2 数の差も 2 以下である k 種類の数字の組の数）× c 通り。 -/
theorem card_kinds {k c : ℕ}
    (hc : ∀ T : Finset (Fin 10), #T = k → #{ω : Fin 3 → Fin 10 | univ.image ω = T} = c) :
    #{ω | X ω ≤ Y ω + 2 ∧ #(univ.image ω) = k} =
      #{T : Finset (Fin 10) | (∀ a ∈ T, ∀ b ∈ T, (a : ℕ) ≤ b + 2) ∧ #T = k} * c := by
  rw [card_eq_sum_card_fiberwise (f := fun ω : Fin 3 → Fin 10 ↦ univ.image ω)
    (t := {T : Finset (Fin 10) | (∀ a ∈ T, ∀ b ∈ T, (a : ℕ) ≤ b + 2) ∧ #T = k})
    fun ω hω ↦ by simpa [X_le_Y_add_two_iff] using hω]
  rw [sum_congr rfl fun T hT ↦ ?_, sum_const, smul_eq_mul]
  simp only [mem_filter, mem_univ, true_and] at hT
  rw [← hc T hT.2, filter_filter]
  refine congrArg card (filter_congr fun ω _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩)
  rw [X_le_Y_add_two_iff, h]
  exact hT

/-- 取り出した数字がちょうど 2 種類 a，b である取り出し方は，どちらが 2 回出るかで 2 通り，
並べ方で 3 通りの 6 通り（2 種類の数字だけの列 2³ 通りから 1 種類だけの列 2 通りを除いた数）。 -/
theorem card_image_eq_of_two (T : Finset (Fin 10)) (hT : #T = 2) :
    #{ω : Fin 3 → Fin 10 | univ.image ω = T} = 6 := by
  have h := NyushiMath.ncard_range_eq_of_card_eq_two (n := 3) (by norm_num) hT
  have hs : {ω : Fin 3 → Fin 10 | Set.range ω = ↑T} =
      ↑({ω : Fin 3 → Fin 10 | univ.image ω = T} : Finset _) := by
    ext ω
    simp [← coe_inj]
  rw [hs, Set.ncard_coe_finset] at h
  norm_num at h
  exact_mod_cast h

/-- 取り出した数字がちょうど 3 種類 a，b，c である取り出し方は 3! = 6 通り。 -/
theorem card_image_eq_of_three (T : Finset (Fin 10)) (hT : #T = 3) :
    #{ω : Fin 3 → Fin 10 | univ.image ω = T} = 6 := by
  have h := NyushiMath.ncard_range_eq_of_card_eq_three (n := 3) (by norm_num) hT
  have hs : {ω : Fin 3 → Fin 10 | Set.range ω = ↑T} =
      ↑({ω : Fin 3 → Fin 10 | univ.image ω = T} : Finset _) := by
    ext ω
    simp [← coe_inj]
  rw [hs, Set.ncard_coe_finset] at h
  norm_num at h
  exact_mod_cast h

/-- 差が 2 以下である 2 種類の数字の組は，{1，2}，{2，3}，…，{9，10} の 9 通りと
{1，3}，{2，4}，…，{8，10} の 8 通りの，合わせて 17 通り。 -/
theorem card_pairs :
    #{T : Finset (Fin 10) | (∀ a ∈ T, ∀ b ∈ T, (a : ℕ) ≤ b + 2) ∧ #T = 2} = 17 := by
  let f : Fin 9 → Finset (Fin 10) := fun a ↦ {⟨a, by omega⟩, ⟨a + 1, by omega⟩}
  let g : Fin 8 → Finset (Fin 10) := fun a ↦ {⟨a, by omega⟩, ⟨a + 2, by omega⟩}
  have h : ({T | (∀ a ∈ T, ∀ b ∈ T, (a : ℕ) ≤ b + 2) ∧ #T = 2} : Finset (Finset (Fin 10))) =
      univ.image f ∪ univ.image g := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro ⟨hT, h2⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
      -- 小さい方の数字を x とする。
      wlog hlt : x < y generalizing x y
      · rw [pair_comm] at hT h2 ⊢
        exact this y x hxy.symm hT h2 (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
      have hd := hT y (by simp) x (by simp)
      have hlt' : (x : ℕ) < y := hlt
      rcases (by omega : (y : ℕ) = x + 1 ∨ (y : ℕ) = x + 2) with hy | hy
      · exact .inl ⟨⟨x, by omega⟩, by simp only [f, ← hy]⟩
      · exact .inr ⟨⟨x, by omega⟩, by simp only [g, ← hy]⟩
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨by simp [f]; omega, card_pair (by simp)⟩
      · exact ⟨by simp [g]; omega, card_pair (by simp)⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    have h₁ := (Finset.ext_iff.1 hab ⟨a, by omega⟩).1 (by simp [f])
    have h₂ := (Finset.ext_iff.1 hab ⟨b, by omega⟩).2 (by simp [f])
    simp only [f, mem_insert, mem_singleton, Fin.mk.injEq] at h₁ h₂
    omega
  have hg : Function.Injective g := fun a b hab ↦ by
    have h₁ := (Finset.ext_iff.1 hab ⟨a, by omega⟩).1 (by simp [g])
    have h₂ := (Finset.ext_iff.1 hab ⟨b, by omega⟩).2 (by simp [g])
    simp only [g, mem_insert, mem_singleton, Fin.mk.injEq] at h₁ h₂
    omega
  have hfg : Disjoint (univ.image f) (univ.image g) := by
    simp only [disjoint_left, mem_image, mem_univ, true_and, not_exists]
    rintro _ ⟨a, rfl⟩ b hab
    have h₁ := (Finset.ext_iff.1 hab ⟨b, by omega⟩).1 (by simp [g])
    have h₂ := (Finset.ext_iff.1 hab ⟨b + 2, by omega⟩).1 (by simp [g])
    simp only [f, mem_insert, mem_singleton, Fin.mk.injEq] at h₁ h₂
    omega
  rw [h, card_union_of_disjoint hfg, card_image_of_injective _ hf, card_image_of_injective _ hg]
  simp

/-- どの 2 つの差も 2 以下である 3 種類の数字の組は，連続する 3 つの数の組 {1，2，3}，{2，3，4}，…，
{8，9，10} の 8 通り。 -/
theorem card_triples :
    #{T : Finset (Fin 10) | (∀ a ∈ T, ∀ b ∈ T, (a : ℕ) ≤ b + 2) ∧ #T = 3} = 8 := by
  let f : Fin 8 → Finset (Fin 10) :=
    fun a ↦ {⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨a + 2, by omega⟩}
  have h : ({T | (∀ a ∈ T, ∀ b ∈ T, (a : ℕ) ≤ b + 2) ∧ #T = 3} : Finset (Finset (Fin 10))) =
      univ.image f := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hT, h3⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 h3
      have h₁ := hT x (by simp) y (by simp)
      have h₂ := hT y (by simp) x (by simp)
      have h₃ := hT x (by simp) z (by simp)
      have h₄ := hT z (by simp) x (by simp)
      have h₅ := hT y (by simp) z (by simp)
      have h₆ := hT z (by simp) y (by simp)
      -- 最小の数字を a とすると，3 つの数字は a，a + 1，a + 2。
      refine ⟨⟨min (x : ℕ) (min y z), by omega⟩, ?_⟩
      ext t
      simp only [f, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    · rintro ⟨a, rfl⟩
      refine ⟨by simp [f]; omega, card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩⟩ <;> simp
  have hf : Function.Injective f := fun a b hab ↦ by
    have h₁ := (Finset.ext_iff.1 hab ⟨a, by omega⟩).1 (by simp [f])
    have h₂ := (Finset.ext_iff.1 hab ⟨b, by omega⟩).2 (by simp [f])
    simp only [f, mem_insert, mem_singleton, Fin.mk.injEq] at h₁ h₂
    omega
  rw [h, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

/-- (i) 取り出した数字が 1 種類の場合：X = Y であり，X ≦ Y + 2 となるのは 10 通り。 -/
theorem card_one_kind : #{ω | X ω ≤ Y ω + 2 ∧ #(univ.image ω) = 1} = 10 := by
  refine Eq.trans (congrArg card ?_) card_X_eq_Y
  refine filter_congr fun ω _ ↦ ⟨fun h ↦ ?_, fun h ↦ ⟨by omega, ?_⟩⟩
  · obtain ⟨d, hd⟩ := card_eq_one.1 h.2
    exact (X_eq_Y_iff ω).2
      ⟨d, funext fun i ↦ mem_singleton.1 (hd ▸ mem_image_of_mem ω (mem_univ i))⟩
  · obtain ⟨d, rfl⟩ := (X_eq_Y_iff ω).1 h
    simp [image_const]

/-- (ii) 取り出した数字が 2 種類の場合：X ≦ Y + 2 となるのは 17 × 6 = 102 通り。 -/
theorem card_two_kinds : #{ω | X ω ≤ Y ω + 2 ∧ #(univ.image ω) = 2} = 102 := by
  rw [card_kinds card_image_eq_of_two, card_pairs]

/-- (iii) 取り出した数字が 3 種類の場合：X ≦ Y + 2 となるのは 8 × 3! = 48 通り。 -/
theorem card_three_kinds : #{ω | X ω ≤ Y ω + 2 ∧ #(univ.image ω) = 3} = 48 := by
  rw [card_kinds card_image_eq_of_three, card_triples]

/-- (2) X ≦ Y + 2 である確率は 4/25。 -/
theorem part2 : prob (fun ω ↦ X ω ≤ Y ω + 2) = 4 / 25 := by
  -- 取り出した数字の種類の数（1，2，3）で分ける。
  have h : #{ω | X ω ≤ Y ω + 2} = 160 := by
    rw [card_eq_sum_card_fiberwise (f := fun ω : Fin 3 → Fin 10 ↦ #(univ.image ω)) (t := {1, 2, 3})
      fun ω _ ↦ ?_]
    · simp only [filter_filter]
      rw [sum_insert (by simp), sum_pair (by simp), card_one_kind, card_two_kinds,
        card_three_kinds]
      norm_num
    · have h₁ : 0 < #(univ.image ω) := card_pos.2 (univ_nonempty.image ω)
      have h₂ : #(univ.image ω) ≤ 3 := by simpa using card_image_le (s := univ) (f := ω)
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  rw [prob, h]
  norm_num

/-- 記録した数字は 1 以上 10 以下なので，1 ≦ Y かつ X ≦ 10。 -/
theorem one_le_Y_and_X_le (ω : Fin 3 → Fin 10) : 1 ≤ Y ω ∧ X ω ≤ 10 :=
  ⟨(le_Y_iff ω 1).2 fun i ↦ by simp [num], (X_le_iff ω 10).2 fun i ↦ by simp only [num]; omega⟩

/-- 3 回とも 7 以下を取り出す確率：P(X ≦ 7) = 7³/10³。 -/
theorem prob_X_le_seven : prob (fun ω ↦ X ω ≤ 7) = 7 ^ 3 / 10 ^ 3 := by
  have h := card_between (l := 1) (u := 7) (n := 7) (by norm_num) (by norm_num) (by norm_num)
  simp only [(one_le_Y_and_X_le _).1, true_and] at h
  rw [prob, h]
  norm_num

/-- 3 回とも 3 以上を取り出す確率：P(Y ≧ 3) = 8³/10³。 -/
theorem prob_three_le_Y : prob (fun ω ↦ 3 ≤ Y ω) = 8 ^ 3 / 10 ^ 3 := by
  have h := card_between (l := 3) (u := 10) (n := 8) (by norm_num) (by norm_num) (by norm_num)
  simp only [(one_le_Y_and_X_le _).2, and_true] at h
  rw [prob, h]
  norm_num

/-- 3 回とも 3 以上 7 以下を取り出す確率：P(X ≦ 7 かつ Y ≧ 3) = 5³/10³。 -/
theorem prob_X_le_seven_and_three_le_Y :
    prob (fun ω ↦ X ω ≤ 7 ∧ 3 ≤ Y ω) = 5 ^ 3 / 10 ^ 3 := by
  have h := card_between (l := 3) (u := 7) (n := 5) (by norm_num) (by norm_num) (by norm_num)
  simp only [and_comm (a := 3 ≤ Y _)] at h
  rw [prob, h]
  norm_num

/-- P(X ≧ 8) = 1 - P(X ≦ 7) = 657/1000。 -/
theorem prob_eight_le_X : prob (fun ω ↦ 8 ≤ X ω) = 657 / 1000 := by
  have h : prob (fun ω ↦ 8 ≤ X ω) = prob fun ω ↦ ¬X ω ≤ 7 := by
    simp only [prob, not_le, Nat.lt_iff_add_one_le]
  rw [h, prob_not, prob_X_le_seven]
  norm_num

/-- P(X ≧ 8 かつ Y ≦ 2) = 1 - P(X ≦ 7 または Y ≧ 3) = 270/1000。 -/
theorem prob_eight_le_X_and_Y_le_two :
    prob (fun ω ↦ 8 ≤ X ω ∧ Y ω ≤ 2) = 270 / 1000 := by
  have h : prob (fun ω ↦ 8 ≤ X ω ∧ Y ω ≤ 2) = prob fun ω ↦ ¬(X ω ≤ 7 ∨ 3 ≤ Y ω) := by
    simp only [prob, not_or, not_le, Nat.lt_iff_add_one_le, Nat.reduceAdd,
      Nat.add_le_add_iff_right (n := 1) (k := 2)]
  rw [h, prob_not, prob_or, prob_X_le_seven, prob_three_le_Y, prob_X_le_seven_and_three_le_Y]
  norm_num

/-- (3) X ≧ 8 のとき，Y ≦ 2 である条件付き確率は 30/73。 -/
theorem part3 : condProb = 30 / 73 := by
  rw [condProb, prob_eight_le_X_and_Y_le_two, prob_eight_le_X]
  norm_num

namespace Alt.Minimum

/-- 最小値が y で最大値が y + 2 以下である取り出し方は，3 回とも y 以上 y + 2 以下である取り出し方から，
3 回とも y + 1 以上 y + 2 以下である取り出し方を除いたもの。 -/
theorem card_Y_eq_add (y : ℕ) :
    #{ω | X ω ≤ Y ω + 2 ∧ Y ω = y} + #{ω | y + 1 ≤ Y ω ∧ X ω ≤ y + 2} =
      #{ω | y ≤ Y ω ∧ X ω ≤ y + 2} := by
  rw [← card_filter_add_card_filter_not (s := {ω | y ≤ Y ω ∧ X ω ≤ y + 2}) fun ω ↦ Y ω = y]
  simp only [filter_filter]
  congr 2 <;> refine filter_congr fun ω _ ↦ ?_ <;> omega

/-- 最小値が y（1 ≦ y ≦ 8）で X ≦ Y + 2 となるのは 3³ - 2³ = 19 通り。 -/
theorem card_Y_eq {y : ℕ} (hy : y ∈ Icc 1 8) : #{ω | X ω ≤ Y ω + 2 ∧ Y ω = y} = 19 := by
  rw [mem_Icc] at hy
  have h := card_Y_eq_add y
  rw [card_between (n := 2) (by omega) (by omega) (by omega),
    card_between (n := 3) hy.1 (by omega) (by omega)] at h
  omega

/-- 最小値が 9 で X ≦ Y + 2 となるのは，9，10 だけの列から (10，10，10) を除いた 2³ - 1 = 7 通り。 -/
theorem card_Y_eq_nine : #{ω | X ω ≤ Y ω + 2 ∧ Y ω = 9} = 7 := by
  have h := card_Y_eq_add 9
  have h₁ := card_between (l := 10) (u := 10) (n := 1) (by norm_num) le_rfl rfl
  have h₂ := card_between (l := 9) (u := 10) (n := 2) (by norm_num) le_rfl rfl
  have hX : ∀ ω, X ω ≤ 9 + 2 := fun ω ↦ (one_le_Y_and_X_le ω).2.trans (by norm_num)
  simp only [(one_le_Y_and_X_le _).2, hX, and_true, Nat.reduceAdd] at h h₁ h₂
  omega

/-- 最小値が 10 で X ≦ Y + 2 となるのは (10，10，10) の 1 通り。 -/
theorem card_Y_eq_ten : #{ω | X ω ≤ Y ω + 2 ∧ Y ω = 10} = 1 := by
  rw [← one_pow 3, ← card_between (l := 10) (u := 10) (n := 1) (by norm_num) le_rfl rfl]
  refine congrArg card (filter_congr fun ω _ ↦ ?_)
  have h₁ := (one_le_Y_and_X_le ω).2
  have h₂ := Y_le_X ω
  omega

/-- (2) 別解（最小値で場合分け）：X ≦ Y + 2 である確率は 4/25。 -/
theorem part2 : prob (fun ω ↦ X ω ≤ Y ω + 2) = 4 / 25 := by
  have h : #{ω | X ω ≤ Y ω + 2} = 160 := by
    rw [card_eq_sum_card_fiberwise (f := Y) (t := Icc 1 10) fun ω _ ↦ ?_]
    · simp only [filter_filter]
      rw [sum_Icc_succ_top (by norm_num), sum_Icc_succ_top (by norm_num),
        sum_congr rfl fun y hy ↦ card_Y_eq hy, card_Y_eq_nine, card_Y_eq_ten]
      simp
    · have h₁ := one_le_Y_and_X_le ω
      have h₂ := Y_le_X ω
      exact mem_coe.2 (mem_Icc.2 ⟨h₁.1, h₂.trans h₁.2⟩)
  rw [prob, h]
  norm_num

end Alt.Minimum

end NyushiMath.OMPU.Y2025.LateMedicine.Problem04
