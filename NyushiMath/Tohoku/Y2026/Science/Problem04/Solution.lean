module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem04/README.md)

点 P の位置は `ℤ × ℤ`（第1成分が x 座標，第2成分が y 座標）で表す。

時刻 0 から時刻 n までの移動の仕方を `s : Fin n → Move` で表す（`s i` は時刻 i から時刻 i + 1
への移動）。4ⁿ 通りの移動の仕方はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem04

open Finset

/-- 1 回の移動の 4 通り：(m, n) から (m + 1, n) へ（`right`），(m - 1, n) へ（`left`），
(m, n + 1) へ（`up`），(m, n - 1) へ（`down`）。 -/
inductive Move
  | right | left | up | down
  deriving DecidableEq

instance : Fintype Move :=
  ⟨{.right, .left, .up, .down}, by intro m; cases m <;> decide⟩

/-- 移動による点 P の座標の変化。 -/
def Move.vec : Move → ℤ × ℤ
  | .right => (1, 0)
  | .left => (-1, 0)
  | .up => (0, 1)
  | .down => (0, -1)

/-- 時刻 0 で原点 O にあり，移動の仕方 s で動くときの時刻 t の点 P の位置
（時刻 0 から時刻 t までの移動による変化の和）。 -/
def pos {n : ℕ} (s : Fin n → Move) (t : ℕ) : ℤ × ℤ := ∑ i : Fin n with i.val < t, (s i).vec

/-- 事象 E の確率：時刻 n までの 4ⁿ 通りの移動の仕方 s（どれも同様に確からしい）のうち E を
満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Move) → Prop) [DecidablePred E] : ℚ := #{s | E s} / 4 ^ n

/-- 双曲線 x² - y² = 16。 -/
def hyperbola : Set (ℤ × ℤ) := {p | p.1 ^ 2 - p.2 ^ 2 = 16}

instance : DecidablePred (· ∈ hyperbola) := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- (3) の対象：時刻 8 に点 P が双曲線 x² - y² = 16 上にあるとき，時刻 1，2，…，7 のいずれかに
点 P が点 (4, 2) にある条件付き確率。 -/
def condProb : ℚ :=
  prob 8 (fun s ↦ pos s 8 ∈ hyperbola ∧ ∃ t ∈ Icc (1 : ℕ) 7, pos s t = (4, 2)) /
    prob 8 (fun s ↦ pos s 8 ∈ hyperbola)

/-- 移動による x + y の変化は，右・上なら 1，左・下なら -1。 -/
theorem Move.vec_fst_add_snd (m : Move) :
    m.vec.1 + m.vec.2 = if m = .right ∨ m = .up then 1 else -1 := by
  cases m <;> rfl


/-- 時刻 t の点 P の x + y は，時刻 t までの移動のうち右・上の回数の 2 倍から移動の回数を
引いたもの。 -/
theorem pos_fst_add_snd {n : ℕ} (s : Fin n → Move) (t : ℕ) :
    (pos s t).1 + (pos s t).2 =
      2 * (#{i : Fin n | i.val < t ∧ (s i = .right ∨ s i = .up)} : ℤ) -
        #{i : Fin n | i.val < t} := by
  have h := card_filter_add_card_filter_not (s := ({i : Fin n | i.val < t} : Finset _))
    (fun i ↦ s i = .right ∨ s i = .up)
  simp only [filter_filter] at h
  simp only [pos, Prod.fst_sum, Prod.snd_sum, ← sum_add_distrib, Move.vec_fst_add_snd,
    sum_ite, sum_const, filter_filter]
  rw [← h]
  push_cast
  ring

/-- 同じものを含む順列の公式：k a 個ずつの a（a ∈ α，k a の和が n）を 1 列に並べる仕方，すなわち
各 a の現れる回数が k a である s : Fin n → α は n! / ∏ (k a)! 通り（多項係数）。
（X a の和の n 乗を展開した各項 ∏ X (s i) の，単項式 ∏ X a ^ k a の係数を比べる。） -/
theorem card_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (k : α → ℕ)
    (hk : ∑ a, k a = n) :
    #{s : Fin n → α | ∀ a, #{i | s i = a} = k a} = Nat.multinomial univ k := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) (Finsupp.equivFunOnFinite.symm k) n
  have hd : ((Finsupp.equivFunOnFinite.symm k).sum fun _ m ↦ m) = n := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact hk
  rw [ite_eq_left hd, Finsupp.multinomial_eq_of_support_subset (subset_univ _),
    Finsupp.coe_equivFunOnFinite_symm] at h
  have hexp : (∑ a, MvPolynomial.X a : MvPolynomial α ℕ) ^ n =
      ∑ s : Fin n → α, MvPolynomial.monomial (∑ i, Finsupp.single (s i) 1) 1 := by
    rw [← Fin.prod_const, Fintype.prod_sum]
    congr 1
    ext1 s
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [hexp, MvPolynomial.coeff_sum] at h
  simp only [MvPolynomial.coeff_monomial, sum_boole, Nat.cast_id] at h
  rw [← h]
  congr 1
  ext s
  simp [Finsupp.ext_iff, Finsupp.single_apply]

/-- 時刻 n の点 P の位置は（右の回数 - 左の回数，上の回数 - 下の回数）。 -/
theorem pos_self_eq {n : ℕ} (s : Fin n → Move) :
    pos s n = ((#{i | s i = .right} : ℤ) - #{i | s i = .left},
      (#{i | s i = .up} : ℤ) - #{i | s i = .down}) := by
  have hv : ∀ m : Move, m.vec =
      ((if m = .right then 1 else 0) - (if m = .left then 1 else 0),
        (if m = .up then 1 else 0) - (if m = .down then 1 else 0)) := by
    intro m
    cases m <;> rfl
  ext <;> simp [pos, Prod.fst_sum, Prod.snd_sum, hv, sum_sub_distrib, sum_boole]

/-- 右・左・上・下の回数の和は移動の回数 n。 -/
theorem card_add_card_add_card_add_card {n : ℕ} (s : Fin n → Move) :
    #{i | s i = .right} + #{i | s i = .left} + #{i | s i = .up} + #{i | s i = .down} = n := by
  have h := card_eq_sum_card_fiberwise (f := s) (s := univ) (t := univ) fun _ _ ↦
    mem_coe.2 (mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  have hu : (univ : Finset Move) = {.right, .left, .up, .down} := rfl
  conv_rhs => rw [h, hu]
  simp [add_assoc]

/-- 右・左・上・下の回数が r，l，u，d（r + l + u + d = n）である移動の仕方は
n! / (r! l! u! d!) 通り（同じものを含む順列）。 -/
theorem card_counts (n r l u d : ℕ) (h : r + l + u + d = n) :
    #{s : Fin n → Move | (#{i | s i = .right}, #{i | s i = .left}, #{i | s i = .up},
      #{i | s i = .down}) = (r, l, u, d)} = Nat.multinomial univ ![r, l, u, d] := by
  have hu : (univ : Finset Move) = {.right, .left, .up, .down} := rfl
  let k : Move → ℕ
    | .right => r
    | .left => l
    | .up => u
    | .down => d
  have hk : ∑ m, k m = n := by
    rw [hu]
    simp [k, ← h, add_assoc]
  have hm : Nat.multinomial univ k = Nat.multinomial univ ![r, l, u, d] := by
    simp [Nat.multinomial, hu, k, Fin.sum_univ_four, Fin.prod_univ_four, add_assoc, mul_assoc]
  rw [← hm, ← card_eq_multinomial n k hk]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩ m
    cases m <;> assumption
  · intro h
    exact ⟨h .right, h .left, h .up, h .down⟩

/-- 時刻 n に点 P が点 p にある移動の仕方は，右・左・上・下の回数 (r, l, u, d) が
r + l + u + d = n，r - l = p.1，u - d = p.2 を満たす組 K のそれぞれについての
n! / (r! l! u! d!) の和。 -/
theorem card_pos_eq_sum (n : ℕ) (p : ℤ × ℤ) (K : Finset (ℕ × ℕ × ℕ × ℕ))
    (hK : ∀ r l u d : ℕ, (r, l, u, d) ∈ K ↔
      r + l + u + d = n ∧ (r : ℤ) - l = p.1 ∧ (u : ℤ) - d = p.2) :
    #{s : Fin n → Move | pos s n = p} =
      ∑ c ∈ K, Nat.multinomial univ ![c.1, c.2.1, c.2.2.1, c.2.2.2] := by
  have hset : ({s | pos s n = p} : Finset (Fin n → Move)) =
      K.biUnion fun c ↦ {s | (#{i | s i = .right}, #{i | s i = .left}, #{i | s i = .up},
        #{i | s i = .down}) = c} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro h
      refine ⟨_, (hK _ _ _ _).2 ⟨card_add_card_add_card_add_card s, ?_, ?_⟩, rfl⟩ <;>
        rw [← h, pos_self_eq]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨-, h₁, h₂⟩ := (hK _ _ _ _).1 hc
      rw [pos_self_eq, h₁, h₂]
  rewrite [hset, card_biUnion fun c _ c' _ hcc' ↦ disjoint_filter.2 fun s _ h₁ h₂ ↦ hcc' (h₁ ▸ h₂)]
  refine sum_congr rfl fun c hc ↦ ?_
  obtain ⟨r, l, u, d⟩ := c
  exact card_counts n r l u d ((hK r l u d).1 hc).1

/-- 時刻 8 に点 P が点 (4, 0) にある移動の仕方は 784 通り：右・左・上・下の回数を r，l，u，d とすると
r - l = 4，u - d = 0，r + l + u + d = 8 から (r, l, u, d) = (4, 0, 2, 2)，(5, 1, 1, 1)，(6, 2, 0, 0) で，
8!/(4!0!2!2!) + 8!/(5!1!1!1!) + 8!/(6!2!0!0!) = 420 + 336 + 28 = 784。 -/
theorem card_pos_eq_four_zero : #{s : Fin 8 → Move | pos s 8 = (4, 0)} = 784 := by
  rewrite [card_pos_eq_sum 8 (4, 0) {(4, 0, 2, 2), (5, 1, 1, 1), (6, 2, 0, 0)} fun r l u d ↦ by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    omega]
  simp [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four, Nat.factorial]

/-- 時刻 8 に点 P が点 (-4, 0) にある移動の仕方は 784 通り：(r, l, u, d) = (0, 4, 2, 2)，
(1, 5, 1, 1)，(2, 6, 0, 0) で，8!/(0!4!2!2!) + 8!/(1!5!1!1!) + 8!/(2!6!0!0!) = 784。 -/
theorem card_pos_eq_neg_four_zero : #{s : Fin 8 → Move | pos s 8 = (-4, 0)} = 784 := by
  rewrite [card_pos_eq_sum 8 (-4, 0) {(0, 4, 2, 2), (1, 5, 1, 1), (2, 6, 0, 0)} fun r l u d ↦ by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    omega]
  simp [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four, Nat.factorial]

/-- 時刻 8 に点 P が点 (5, 3) にある移動の仕方は 56 通り：(r, l, u, d) = (5, 0, 3, 0) で，
8!/(5!0!3!0!) = 56。 -/
theorem card_pos_eq_five_three : #{s : Fin 8 → Move | pos s 8 = (5, 3)} = 56 := by
  rewrite [card_pos_eq_sum 8 (5, 3) {(5, 0, 3, 0)} fun r l u d ↦ by
    simp only [mem_singleton, Prod.mk.injEq]
    omega]
  simp [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four, Nat.factorial]

/-- 時刻 8 に点 P が点 (5, -3) にある移動の仕方は 56 通り：(r, l, u, d) = (5, 0, 0, 3) で，
8!/(5!0!0!3!) = 56。 -/
theorem card_pos_eq_five_neg_three : #{s : Fin 8 → Move | pos s 8 = (5, -3)} = 56 := by
  rewrite [card_pos_eq_sum 8 (5, -3) {(5, 0, 0, 3)} fun r l u d ↦ by
    simp only [mem_singleton, Prod.mk.injEq]
    omega]
  simp [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four, Nat.factorial]

/-- 時刻 8 に点 P が点 (-5, 3) にある移動の仕方は 56 通り：(r, l, u, d) = (0, 5, 3, 0) で，
8!/(0!5!3!0!) = 56。 -/
theorem card_pos_eq_neg_five_three : #{s : Fin 8 → Move | pos s 8 = (-5, 3)} = 56 := by
  rewrite [card_pos_eq_sum 8 (-5, 3) {(0, 5, 3, 0)} fun r l u d ↦ by
    simp only [mem_singleton, Prod.mk.injEq]
    omega]
  simp [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four, Nat.factorial]

/-- 時刻 8 に点 P が点 (-5, -3) にある移動の仕方は 56 通り：(r, l, u, d) = (0, 5, 0, 3) で，
8!/(0!5!0!3!) = 56。 -/
theorem card_pos_eq_neg_five_neg_three : #{s : Fin 8 → Move | pos s 8 = (-5, -3)} = 56 := by
  rewrite [card_pos_eq_sum 8 (-5, -3) {(0, 5, 0, 3)} fun r l u d ↦ by
    simp only [mem_singleton, Prod.mk.injEq]
    omega]
  simp [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four, Nat.factorial]

/-- 双曲線 x² - y² = 16 上の格子点は (±4, 0)，(±5, ±3) の 6 点：(x + y)(x - y) = 16 より x + y は
16 の約数で，x + y = ±1，±2，±4，±8，±16 のそれぞれについて x - y を求め，x，y が整数になるものを
とる（x + y と x - y の偶奇は一致する）。 -/
theorem mem_hyperbola_iff (p : ℤ × ℤ) :
    p ∈ hyperbola ↔
      p ∈ ({(4, 0), (-4, 0), (5, 3), (5, -3), (-5, 3), (-5, -3)} : Finset (ℤ × ℤ)) := by
  obtain ⟨x, y⟩ := p
  simp only [hyperbola, Set.mem_ofPred_eq, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have h' : (x + y) * (x - y) = 16 := by linear_combination h
    have hd : (x + y).natAbs ∈ Nat.divisors 16 :=
      Nat.mem_divisors.2 ⟨by simpa using Int.natAbs_dvd_natAbs.2 (Dvd.intro _ h'), by norm_num⟩
    have h16 : Nat.divisors 16 = {1, 2, 4, 8, 16} := by decide
    rw [h16] at hd
    simp only [mem_insert, mem_singleton] at hd
    rcases Int.natAbs_eq (x + y) with he | he <;>
      rcases hd with hk | hk | hk | hk | hk <;> rw [hk] at he <;> push_cast at he <;>
      rw [he] at h' <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num

/-- 時刻 8 に点 P が双曲線 x² - y² = 16 上にある移動の仕方の数は，双曲線上の点 (±4, 0)，(±5, ±3)
ごとの移動の仕方の数の和。 -/
theorem card_hyperbola_eq_sum : #{s : Fin 8 → Move | pos s 8 ∈ hyperbola} =
    ∑ p ∈ ({(4, 0), (-4, 0), (5, 3), (5, -3), (-5, 3), (-5, -3)} : Finset (ℤ × ℤ)),
      #{s : Fin 8 → Move | pos s 8 = p} := by
  have : ({s | pos s 8 ∈ hyperbola} : Finset (Fin 8 → Move)) =
      ({(4, 0), (-4, 0), (5, 3), (5, -3), (-5, 3), (-5, -3)} : Finset (ℤ × ℤ)).biUnion
        fun p ↦ {s | pos s 8 = p} := by
    ext s
    rw [mem_filter, mem_hyperbola_iff, mem_biUnion]
    simp
  -- `rw` の最後の `rfl` は 4⁸ 通りの数え上げを評価しようとするので，`rewrite` を使う。
  rewrite [this, card_biUnion fun p _ q _ hpq ↦ disjoint_filter.2 fun s _ h₁ h₂ ↦ hpq (h₁ ▸ h₂)]
  rfl

/-- 時刻 8 に点 P が双曲線 x² - y² = 16 上にある移動の仕方は，点 (±4, 0)，(±5, ±3) ごとに数えて
784 · 2 + 56 · 4 = 1792 通り。 -/
theorem card_hyperbola : #{s : Fin 8 → Move | pos s 8 ∈ hyperbola} = 1792 := by
  have hsum : ∀ N : ℤ × ℤ → ℕ, N (4, 0) = 784 → N (-4, 0) = 784 → N (5, 3) = 56 →
      N (5, -3) = 56 → N (-5, 3) = 56 → N (-5, -3) = 56 →
      ∑ p ∈ ({(4, 0), (-4, 0), (5, 3), (5, -3), (-5, 3), (-5, -3)} : Finset (ℤ × ℤ)), N p =
        1792 := by
    intro N e₁ e₂ e₃ e₄ e₅ e₆
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton, e₁, e₂, e₃, e₄, e₅, e₆]
    norm_num
  rewrite [card_hyperbola_eq_sum]
  exact hsum (fun p ↦ #{s : Fin 8 → Move | pos s 8 = p}) card_pos_eq_four_zero
    card_pos_eq_neg_four_zero card_pos_eq_five_three card_pos_eq_five_neg_three
    card_pos_eq_neg_five_three card_pos_eq_neg_five_neg_three

/-- 時刻 t（1 ≤ t ≤ 7）に点 P が点 (4, 2) にあるならば t = 6（x + y = 6 になるには 6 回以上の
移動が要り，x + y と t の偶奇は一致する）。 -/
theorem eq_six_of_pos_eq (s : Fin 8 → Move) {t : ℕ} (ht : t ∈ Icc 1 7) (h : pos s t = (4, 2)) :
    t = 6 := by
  have hu := pos_fst_add_snd s t
  have hle : #{i : Fin 8 | i.val < t ∧ (s i = .right ∨ s i = .up)} ≤ #{i : Fin 8 | i.val < t} :=
    card_le_card fun i hi ↦ by
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
  rw [h, Fin.card_filter_val_lt] at hu
  rw [Fin.card_filter_val_lt] at hle
  rw [mem_Icc] at ht
  simp only at hu
  omega

/-- 最初の m 回の移動 f に続けて k 回の移動 g を行うとき，時刻 m の位置は f による時刻 m の位置で，
時刻 m + k の位置は f による時刻 m の位置に g による時刻 k の位置を加えたもの。 -/
theorem pos_append {m k : ℕ} (f : Fin m → Move) (g : Fin k → Move) :
    pos (Fin.append f g) m = pos f m ∧ pos (Fin.append f g) (m + k) = pos f m + pos g k := by
  simp [pos, sum_filter, Fin.sum_univ_add]

/-- 最初の 6 回の移動 f と続く 2 回の移動 g について，時刻 8 に双曲線上にあり，時刻 1，…，7 の
いずれかに点 (4, 2) にあるのは，f で時刻 6 に点 (4, 2) にあり，g で点 (4, 2) から双曲線上に
移るとき。 -/
theorem event_append_iff (f : Fin 6 → Move) (g : Fin 2 → Move) :
    (pos (Fin.append f g) 8 ∈ hyperbola ∧
        ∃ t ∈ Icc (1 : ℕ) 7, pos (Fin.append f g) t = (4, 2)) ↔
      pos f 6 = (4, 2) ∧ (4, 2) + pos g 2 ∈ hyperbola := by
  have h₆ : pos (Fin.append f g) 6 = pos f 6 := (pos_append f g).1
  have h₈ : pos (Fin.append f g) 8 = pos f 6 + pos g 2 := (pos_append f g).2
  constructor
  · rintro ⟨hh, t, ht, h⟩
    obtain rfl := eq_six_of_pos_eq _ ht h
    rw [h₆] at h
    rw [h₈, h] at hh
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    refine ⟨by rwa [h₈, h], 6, by simp, by rw [h₆, h]⟩

/-- 2 回の移動で点 (4, 2) から双曲線 x² - y² = 16 上に移る仕方は 3 通り（点 (4, 0) へ下・下，
点 (5, 3) へ右・上と上・右）。 -/
theorem card_tail : #{g : Fin 2 → Move | (4, 2) + pos g 2 ∈ hyperbola} = 3 := by
  decide

/-- 時刻 8 に点 P が双曲線上にあり，時刻 1，…，7 のいずれかに点 (4, 2) にある移動の仕方の数は，
時刻 6 に点 (4, 2) にある前半 6 回の移動の仕方の数と，点 (4, 2) から双曲線上に移る後半 2 回の
移動の仕方の数の積。 -/
theorem card_hyperbola_through_eq_mul :
    #{s : Fin 8 → Move | pos s 8 ∈ hyperbola ∧ ∃ t ∈ Icc (1 : ℕ) 7, pos s t = (4, 2)} =
      #{f : Fin 6 → Move | pos f 6 = (4, 2)} *
        #{g : Fin 2 → Move | (4, 2) + pos g 2 ∈ hyperbola} := by
  have he : #{x : (Fin 6 → Move) × (Fin 2 → Move) |
        pos x.1 6 = (4, 2) ∧ (4, 2) + pos x.2 2 ∈ hyperbola} =
      #{s : Fin 8 → Move | pos s 8 ∈ hyperbola ∧ ∃ t ∈ Icc (1 : ℕ) 7, pos s t = (4, 2)} :=
    card_equiv (Fin.appendEquiv 6 2) fun x ↦ by
      simp only [mem_filter, mem_univ, true_and]
      exact (event_append_iff x.1 x.2).symm
  have hprod : #{x : (Fin 6 → Move) × (Fin 2 → Move) |
        pos x.1 6 = (4, 2) ∧ (4, 2) + pos x.2 2 ∈ hyperbola} =
      #{f : Fin 6 → Move | pos f 6 = (4, 2)} *
        #{g : Fin 2 → Move | (4, 2) + pos g 2 ∈ hyperbola} := by
    rw [← card_product, ← filter_product, univ_product_univ]
  rewrite [← he, hprod]
  rfl

/-- 6 回の移動で点 (4, 2) に移る仕方は 15 通り：右・左・上・下の回数を r，l，u，d とすると
r - l = 4，u - d = 2，r + l + u + d = 6 から (r, l, u, d) = (4, 0, 2, 0) で，6!/(4!0!2!0!) = 15。 -/
theorem card_pos_six_eq : #{f : Fin 6 → Move | pos f 6 = (4, 2)} = 15 := by
  rewrite [card_pos_eq_sum 6 (4, 2) {(4, 0, 2, 0)} fun r l u d ↦ by
    simp only [mem_singleton, Prod.mk.injEq]
    omega]
  simp [Nat.multinomial, Fin.sum_univ_four, Fin.prod_univ_four, Nat.factorial]

/-- 時刻 8 に点 P が双曲線上にあり，時刻 1，…，7 のいずれかに点 (4, 2) にある移動の仕方は
15 · 3 = 45 通り（時刻 6 に点 (4, 2) にある前半 6 回の移動の仕方が 15 通り，後半 2 回が 3 通り）。 -/
theorem card_hyperbola_through :
    #{s : Fin 8 → Move | pos s 8 ∈ hyperbola ∧ ∃ t ∈ Icc (1 : ℕ) 7, pos s t = (4, 2)} = 45 := by
  rewrite [card_hyperbola_through_eq_mul, card_pos_six_eq, card_tail]
  norm_num

/-- (1) 時刻 8 に点 P が点 (4, 0) にある確率は 49/4096。 -/
theorem part1 : prob 8 (fun s ↦ pos s 8 = (4, 0)) = 49 / 4096 := by
  rw [prob, card_pos_eq_four_zero]
  norm_num

/-- (2) 時刻 8 に点 P が双曲線 x² - y² = 16 上にある確率は 7/256。 -/
theorem part2 : prob 8 (fun s ↦ pos s 8 ∈ hyperbola) = 7 / 256 := by
  rw [prob, card_hyperbola]
  norm_num

/-- (3) 時刻 8 に点 P が双曲線 x² - y² = 16 上にあるとき，時刻 1，2，…，7 のいずれかに点 P が
点 (4, 2) にある条件付き確率は 45/1792。 -/
theorem part3 : condProb = 45 / 1792 := by
  rw [condProb, prob, prob, card_hyperbola_through, card_hyperbola]
  norm_num

namespace Alt.Diagonal

/-- 移動による x - y の変化は，右・下なら 1，左・上なら -1。 -/
theorem Move.vec_fst_sub_snd (m : Move) :
    m.vec.1 - m.vec.2 = if m = .right ∨ m = .down then 1 else -1 := by
  cases m <;> rfl

/-- 時刻 t の点 P の x - y は，時刻 t までの移動のうち右・下の回数の 2 倍から移動の回数を
引いたもの。 -/
theorem pos_fst_sub_snd {n : ℕ} (s : Fin n → Move) (t : ℕ) :
    (pos s t).1 - (pos s t).2 =
      2 * (#{i : Fin n | i.val < t ∧ (s i = .right ∨ s i = .down)} : ℤ) -
        #{i : Fin n | i.val < t} := by
  have h := card_filter_add_card_filter_not (s := ({i : Fin n | i.val < t} : Finset _))
    (fun i ↦ s i = .right ∨ s i = .down)
  simp only [filter_filter] at h
  simp only [pos, Prod.fst_sum, Prod.snd_sum, ← sum_sub_distrib, Move.vec_fst_sub_snd,
    sum_ite, sum_const, filter_filter]
  rw [← h]
  push_cast
  ring

/-- 時刻 n の点 P の x + y は，右・上の回数の 2 倍から n を引いたもの。 -/
theorem pos_fst_add_snd_self {n : ℕ} (s : Fin n → Move) :
    (pos s n).1 + (pos s n).2 = 2 * (#{i | s i = .right ∨ s i = .up} : ℤ) - n := by
  simp [pos_fst_add_snd]

/-- 時刻 n の点 P の x - y は，右・下の回数の 2 倍から n を引いたもの。 -/
theorem pos_fst_sub_snd_self {n : ℕ} (s : Fin n → Move) :
    (pos s n).1 - (pos s n).2 = 2 * (#{i | s i = .right ∨ s i = .down} : ℤ) - n := by
  simp [pos_fst_sub_snd]

/-- 右・上の回数が a，右・下の回数が b である移動の仕方は ₙCₐ ₙC_b 通り（右・上の時刻の集合と
右・下の時刻の集合を選ぶと，移動の仕方がただ1つに決まる）。 -/
theorem card_eq_choose_mul_choose (n a b : ℕ) :
    #{s : Fin n → Move | #{i | s i = .right ∨ s i = .up} = a ∧
      #{i | s i = .right ∨ s i = .down} = b} = n.choose a * n.choose b := by
  have ha := card_powersetCard a (univ : Finset (Fin n))
  have hb := card_powersetCard b (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at ha hb
  rw [← ha, ← hb, ← card_product]
  have hij : ∀ p : Finset (Fin n) × Finset (Fin n),
      (({i | (if i ∈ p.1 then (if i ∈ p.2 then Move.right else .up)
          else if i ∈ p.2 then .down else .left) = .right ∨
          (if i ∈ p.1 then (if i ∈ p.2 then Move.right else .up)
          else if i ∈ p.2 then .down else .left) = .up} : Finset (Fin n)),
        ({i | (if i ∈ p.1 then (if i ∈ p.2 then Move.right else .up)
          else if i ∈ p.2 then .down else .left) = .right ∨
          (if i ∈ p.1 then (if i ∈ p.2 then Move.right else .up)
          else if i ∈ p.2 then .down else .left) = .down} : Finset (Fin n))) = p := by
    rintro ⟨A, B⟩
    simp only [Prod.mk.injEq]
    constructor <;> ext x <;> by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  refine card_nbij' (fun s ↦ (({i | s i = .right ∨ s i = .up} : Finset (Fin n)),
      ({i | s i = .right ∨ s i = .down} : Finset (Fin n))))
    (fun p i ↦ if i ∈ p.1 then (if i ∈ p.2 then .right else .up)
      else if i ∈ p.2 then .down else .left) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_coe, mem_filter] at hs
    simp [mem_powersetCard, hs.2]
  · rintro ⟨A, B⟩ hp
    rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard] at hp
    have := hij (A, B)
    simp only [Prod.mk.injEq] at this
    rw [mem_coe, mem_filter, this.1, this.2]
    exact ⟨mem_univ _, hp.1.2, hp.2.2⟩
  · intro s _
    funext x
    cases h : s x <;> simp [h]
  · intro p _
    exact hij p

/-- 2a = n + p + q，2b = n + p - q のとき，時刻 n に点 P が点 (p, q) にある移動の仕方は
ₙCₐ ₙC_b 通り（x + y，x - y がそれぞれ 2a - n，2b - n になる移動の仕方を数える）。 -/
theorem card_pos_eq (n a b : ℕ) (p : ℤ × ℤ) (ha : 2 * (a : ℤ) = n + p.1 + p.2)
    (hb : 2 * (b : ℤ) = n + p.1 - p.2) :
    #{s : Fin n → Move | pos s n = p} = n.choose a * n.choose b := by
  rw [← card_eq_choose_mul_choose]
  congr 1
  ext s
  have hu := pos_fst_add_snd_self s
  have hv := pos_fst_sub_snd_self s
  simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
  omega

/-- 時刻 8 に点 P が双曲線 x² - y² = 16 上にある移動の仕方は
(₈C₆)² + (₈C₂)² + 2 · ₈C₈ ₈C₅ + 2 · ₈C₃ ₈C₀ = 1792 通り（点 (±4, 0)，(±5, ±3) ごとに数えて足す）。 -/
theorem card_hyperbola : #{s : Fin 8 → Move | pos s 8 ∈ hyperbola} = 1792 := by
  have h₁ := card_pos_eq 8 6 6 (4, 0) (by norm_num) (by norm_num)
  have h₂ := card_pos_eq 8 2 2 (-4, 0) (by norm_num) (by norm_num)
  have h₃ := card_pos_eq 8 8 5 (5, 3) (by norm_num) (by norm_num)
  have h₄ := card_pos_eq 8 5 8 (5, -3) (by norm_num) (by norm_num)
  have h₅ := card_pos_eq 8 3 0 (-5, 3) (by norm_num) (by norm_num)
  have h₆ := card_pos_eq 8 0 3 (-5, -3) (by norm_num) (by norm_num)
  have hsum : ∀ N : ℤ × ℤ → ℕ, N (4, 0) = Nat.choose 8 6 * Nat.choose 8 6 →
      N (-4, 0) = Nat.choose 8 2 * Nat.choose 8 2 → N (5, 3) = Nat.choose 8 8 * Nat.choose 8 5 →
      N (5, -3) = Nat.choose 8 5 * Nat.choose 8 8 → N (-5, 3) = Nat.choose 8 3 * Nat.choose 8 0 →
      N (-5, -3) = Nat.choose 8 0 * Nat.choose 8 3 →
      ∑ p ∈ ({(4, 0), (-4, 0), (5, 3), (5, -3), (-5, 3), (-5, -3)} : Finset (ℤ × ℤ)), N p =
        1792 := by
    intro N e₁ e₂ e₃ e₄ e₅ e₆
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton, e₁, e₂, e₃, e₄, e₅, e₆]
    decide
  rewrite [card_hyperbola_eq_sum]
  exact hsum (fun p ↦ #{s : Fin 8 → Move | pos s 8 = p}) h₁ h₂ h₃ h₄ h₅ h₆

/-- 時刻 8 に点 P が双曲線上にあり，時刻 1，…，7 のいずれかに点 (4, 2) にある移動の仕方は
₆C₆ ₆C₄ · 3 = 45 通り。 -/
theorem card_hyperbola_through :
    #{s : Fin 8 → Move | pos s 8 ∈ hyperbola ∧ ∃ t ∈ Icc (1 : ℕ) 7, pos s t = (4, 2)} = 45 := by
  rw [card_hyperbola_through_eq_mul, card_pos_eq 6 6 4 (4, 2) (by norm_num) (by norm_num),
    card_tail]
  decide

/-- (1) 別解（斜めの座標 x + y，x - y）：時刻 8 に点 P が点 (4, 0) にある確率は 49/4096。 -/
theorem part1 : prob 8 (fun s ↦ pos s 8 = (4, 0)) = 49 / 4096 := by
  rw [prob, card_pos_eq 8 6 6 (4, 0) (by norm_num) (by norm_num)]
  norm_num [Nat.choose]

/-- (2) 別解（斜めの座標 x + y，x - y）：時刻 8 に点 P が双曲線 x² - y² = 16 上にある確率は 7/256。 -/
theorem part2 : prob 8 (fun s ↦ pos s 8 ∈ hyperbola) = 7 / 256 := by
  rw [prob, card_hyperbola]
  norm_num

/-- (3) 別解（斜めの座標 x + y，x - y）：時刻 8 に点 P が双曲線 x² - y² = 16 上にあるとき，
時刻 1，2，…，7 のいずれかに点 P が点 (4, 2) にある条件付き確率は 45/1792。 -/
theorem part3 : condProb = 45 / 1792 := by
  rw [condProb, prob, prob, card_hyperbola_through, card_hyperbola]
  norm_num

end Alt.Diagonal

end NyushiMath.Tohoku.Y2026.Science.Problem04
