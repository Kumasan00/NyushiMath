module

public import Mathlib

/-!
# 3枚の札の最大番号の期待値（京都大学 2026年度入試 理系 第6問・文系 第5問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Common/MaxCardExpectation/README.md)

札は番号で表し，3枚を同時に取り出す取り出し方は {1, …, n} の3元部分集合で表す。
各取り出し方は同様に確からしいので，X の期待値はすべての取り出し方にわたる X の平均である。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation

/-- 袋の中の札：1 から n までの番号が書かれた n 枚の札（同じ番号の札はない）。 -/
def cards (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- 3枚の札を同時に取り出す取り出し方：札の3元部分集合（どれも同様に確からしい）。 -/
def draws (n : ℕ) : Finset (Finset ℕ) := (cards n).powersetCard 3

/-- 取り出した札 s のうち一番大きな番号 X。 -/
def X (s : Finset ℕ) : ℕ := s.sup id

/-- X の期待値：同様に確からしい取り出し方すべてにわたる X の平均。 -/
def expectation (n : ℕ) : ℚ := (∑ s ∈ draws n, (X s : ℚ)) / ((draws n).card : ℚ)

/-- 取り出し方の総数は ₙC₃ = n(n - 1)(n - 2)/6 通り。 -/
theorem card_draws (n : ℕ) : ((draws n).card : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  rw [draws, Finset.card_powersetCard, cards, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.cast_choose_eq_descPochhammer_div]
  simp [descPochhammer_succ_right, Nat.factorial]

/-- 取り出した札の番号はどれも X 以下である。 -/
theorem le_X {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : a ≤ X s :=
  Finset.le_sup (f := id) ha

/-- 取り出した札が空でなければ，番号 X の札は取り出した札の中にある。 -/
theorem X_mem {s : Finset ℕ} (hs : s.Nonempty) : X s ∈ s := by
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup s hs id
  rw [X, h]
  exact ha

/-- X = k (1 ≤ k ≤ n) となる取り出し方は，番号 k の札と k - 1 以下の札2枚を取り出す
ときなので，ₖ₋₁C₂ 通り。 -/
theorem card_X_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((draws n).filter (X · = k)).card = (k - 1).choose 2 := by
  have hnot {t : Finset ℕ} (ht : t ∈ (Finset.Icc 1 (k - 1)).powersetCard 2) : k ∉ t := by
    intro h
    have := Finset.mem_Icc.1 ((Finset.mem_powersetCard.1 ht).1 h)
    omega
  have hmem {s : Finset ℕ} (hs : s ∈ (draws n).filter (X · = k)) : k ∈ s := by
    rw [Finset.mem_filter, draws, Finset.mem_powersetCard] at hs
    rw [← hs.2]
    exact X_mem (Finset.card_pos.1 (by omega))
  rw [← Nat.add_sub_cancel (k - 1) 1, ← Nat.card_Icc 1 (k - 1), ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun s _ ↦ s.erase k) (fun t _ ↦ insert k t) ?_ ?_ ?_ ?_
  · intro s hs
    have hk' := hmem hs
    rw [Finset.mem_filter, draws, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsub, hcard⟩, hX⟩ := hs
    refine Finset.mem_powersetCard.2 ⟨fun a ha ↦ ?_, by rw [Finset.card_erase_of_mem hk', hcard]⟩
    obtain ⟨hak, ha⟩ := Finset.mem_erase.1 ha
    have h₁ := le_X ha
    have h₂ := Finset.mem_Icc.1 (hsub ha)
    rw [Finset.mem_Icc]
    omega
  · intro t ht
    have hk' := hnot ht
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 ht
    rw [Finset.mem_filter, draws, Finset.mem_powersetCard]
    refine ⟨⟨fun a ha ↦ ?_, by rw [Finset.card_insert_of_notMem hk', hcard]⟩, ?_⟩
    · rw [cards, Finset.mem_Icc]
      rcases Finset.mem_insert.1 ha with rfl | ha
      · omega
      · have := Finset.mem_Icc.1 (hsub ha)
        omega
    · refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) (le_X (Finset.mem_insert_self k t))
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact le_rfl
      · have := Finset.mem_Icc.1 (hsub ha)
        simp only [id]
        omega
  · intro s hs
    exact Finset.insert_erase (hmem hs)
  · intro t ht
    exact Finset.erase_insert (hnot ht)

/-- X の値は 1 以上 n 以下である。 -/
theorem X_mem_Icc {n : ℕ} {s : Finset ℕ} (hs : s ∈ draws n) : X s ∈ Finset.Icc 1 n := by
  rw [draws, Finset.mem_powersetCard] at hs
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  exact hs.1 (X_mem hne)

/-- X の総和は ∑ₖ k · (X = k となる取り出し方の数) = ∑ₖ k · ₖ₋₁C₂。 -/
theorem sum_X (n : ℕ) :
    ∑ s ∈ draws n, (X s : ℚ) = ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * ((k - 1).choose 2 : ℕ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun s hs ↦ X_mem_Icc hs)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Finset.sum_congr rfl (g := fun _ ↦ (k : ℚ)) (fun s hs ↦ by rw [(Finset.mem_filter.1 hs).2]),
    Finset.sum_const, card_X_eq hk.1 hk.2, nsmul_eq_mul, mul_comm]

/-- ∑_{k=1}^{n} k · ₖ₋₁C₂ = (n + 1)n(n - 1)(n - 2)/8
（k(k - 1)(k - 2) = {(k + 1)k(k - 1)(k - 2) - k(k - 1)(k - 2)(k - 3)}/4 による和の計算）。 -/
theorem sum_mul_choose (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * ((k - 1).choose 2 : ℕ) =
      ((n : ℚ) + 1) * n * (n - 1) * (n - 2) / 8 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel, Nat.cast_choose_two]
    push_cast
    ring

/-- X の期待値は 3(n + 1)/4 である。 -/
theorem main (n : ℕ) (hn : 3 ≤ n) : expectation n = 3 * ((n : ℚ) + 1) / 4 := by
  have h₁ : (n : ℚ) ≠ 0 := by norm_cast; omega
  have h₂ : (n : ℚ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; norm_cast; omega
  have h₃ : (n : ℚ) - 2 ≠ 0 := by
    rw [sub_ne_zero]; norm_cast; omega
  rw [expectation, sum_X, sum_mul_choose, card_draws]
  field_simp
  ring

namespace Alt.GapSymmetry

/-! 3枚の札を a < b < c と並べ，4つの間隔 (a, b - a, c - b, n + 1 - c) を考える。
間隔の組は和が n + 1 の正整数の順序付き4組であり，取り出し方と一対一に対応する。
成分を入れ替えても間隔の組全体は変わらないので，4成分の平均は等しい。 -/

/-- a < b < c のとき，{a, b, c} の一番大きな番号 X は c である。 -/
theorem X_triple {a b c : ℕ} (hab : a < b) (hbc : b < c) : X {a, b, c} = c := by
  refine le_antisymm ?_ (le_X (by simp))
  have h := X_mem (s := {a, b, c}) (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-- 和が n + 1 の正整数の4組 g から，札 g₀ < g₀ + g₁ < g₀ + g₁ + g₂ の取り出し方が得られる。 -/
theorem mem_draws_of_gaps {n : ℕ} {g : Fin 4 → ℕ}
    (hg : g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i)) :
    {g 0, g 0 + g 1, g 0 + g 1 + g 2} ∈ draws n := by
  rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_four] at hg
  obtain ⟨hsum, hpos⟩ := hg
  have h₀ := hpos 0
  have h₁ := hpos 1
  have h₂ := hpos 2
  have h₃ := hpos 3
  rw [draws, Finset.mem_powersetCard]
  refine ⟨fun x hx ↦ ?_, Finset.card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩⟩
  rw [cards, Finset.mem_Icc]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  omega

/-- 取り出し方 s の札を a < b < c と並べると，間隔 (a, b - a, c - b, n + 1 - c) は
和が n + 1 の正整数の4組で，そこから s が復元される。 -/
theorem exists_gaps {n : ℕ} {s : Finset ℕ} (hs : s ∈ draws n) :
    ∃ g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i),
      {g 0, g 0 + g 1, g 0 + g 1 + g 2} = s := by
  rw [draws, Finset.mem_powersetCard] at hs
  obtain ⟨hsub, hcard⟩ := hs
  set f := s.orderEmbOfFin hcard
  have h₀₁ : f 0 < f 1 := f.strictMono (by decide)
  have h₁₂ : f 1 < f 2 := f.strictMono (by decide)
  have h₀ : f 0 ∈ Finset.Icc 1 n := hsub (s.orderEmbOfFin_mem hcard 0)
  have h₂ : f 2 ∈ Finset.Icc 1 n := hsub (s.orderEmbOfFin_mem hcard 2)
  rw [Finset.mem_Icc] at h₀ h₂
  refine ⟨![f 0, f 1 - f 0, f 2 - f 1, n + 1 - f 2], ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_four]
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Matrix.cons_val]
      omega
    · fin_cases i <;> simp <;> omega
  · simp only [Matrix.cons_val]
    rw [show f 0 + (f 1 - f 0) = f 1 by omega, show f 1 + (f 2 - f 1) = f 2 by omega,
      ← s.image_orderEmbOfFin_univ hcard]
    simp [Fin.univ_succ, f]

/-- a < b < c，a' < b' < c' で {a, b, c} = {a', b', c'} なら，小さい順に a = a'，b = b'，c = c'。 -/
theorem eq_of_triple_eq {a b c a' b' c' : ℕ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') (h : ({a, b, c} : Finset ℕ) = {a', b', c'}) : a = a' ∧ b = b' ∧ c = c' := by
  have hcard : ({a, b, c} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have e₁ := Finset.orderEmbOfFin_unique hcard (f := ![a, b, c])
    (fun i ↦ by fin_cases i <;> simp)
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> simp <;> omega)
  have e₂ := Finset.orderEmbOfFin_unique hcard (f := ![a', b', c'])
    (fun i ↦ by rw [h]; fin_cases i <;> simp)
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i <;> simp <;> omega)
  have e := e₁.trans e₂.symm
  exact ⟨by simpa using congrFun e 0, by simpa using congrFun e 1, by simpa using congrFun e 2⟩

/-- 取り出し方と間隔の組の一対一対応により，X の関数の取り出し方にわたる和は，
g₀ + g₁ + g₂ の関数の間隔の組にわたる和に等しい。 -/
theorem sum_draws_eq (n : ℕ) (f : ℕ → ℚ) :
    ∑ s ∈ draws n, f (X s) =
      ∑ g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i),
        f (g 0 + g 1 + g 2) := by
  symm
  refine Finset.sum_bij (fun g _ ↦ {g 0, g 0 + g 1, g 0 + g 1 + g 2})
    (fun g hg ↦ mem_draws_of_gaps hg) (fun g hg g' hg' h ↦ ?_) (fun s hs ↦ ?_) (fun g hg ↦ ?_)
  · have hp := (Finset.mem_filter.1 hg).2
    have hp' := (Finset.mem_filter.1 hg').2
    have hs := Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 hg).1
    have hs' := Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 hg').1
    rw [Fin.sum_univ_four] at hs hs'
    have := hp 1
    have := hp 2
    have := hp' 1
    have := hp' 2
    obtain ⟨e₀, e₁, e₂⟩ := eq_of_triple_eq (by omega) (by omega) (by omega) (by omega) h
    funext i
    fin_cases i <;> simp <;> omega
  · obtain ⟨g, hg, h⟩ := exists_gaps hs
    exact ⟨g, hg, h⟩
  · have hp := (Finset.mem_filter.1 hg).2
    have := hp 1
    have := hp 2
    rw [X_triple (by omega) (by omega)]

/-- 取り出し方の総数は間隔の組の数に等しい。 -/
theorem card_draws_eq (n : ℕ) :
    ((draws n).card : ℚ) =
      ((Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i)).card := by
  simpa using sum_draws_eq n (fun _ ↦ 1)

/-- 成分 i と j を入れ替えても間隔の組全体は変わらないので，成分 i の総和と成分 j の総和は
等しい。 -/
theorem sum_gap_eq (n : ℕ) (i j : Fin 4) :
    ∑ g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i), (g i : ℚ) =
      ∑ g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i),
        (g j : ℚ) := by
  have hmem {g : Fin 4 → ℕ}
      (hg : g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i)) :
      g ∘ Equiv.swap i j ∈
        (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i) := by
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hg ⊢
    exact ⟨by simp only [Function.comp_apply]; rw [Equiv.sum_comp (Equiv.swap i j) g, hg.1],
      fun k ↦ hg.2 _⟩
  refine Finset.sum_nbij' (fun g ↦ g ∘ Equiv.swap i j) (fun g ↦ g ∘ Equiv.swap i j)
    (fun g hg ↦ hmem hg) (fun g hg ↦ hmem hg) (fun g _ ↦ ?_) (fun g _ ↦ ?_) (fun g _ ↦ ?_)
  · funext k
    simp
  · funext k
    simp
  · simp

/-- 4成分の和はどの組でも n + 1 で，4成分の総和は互いに等しいので，最後の成分の総和は
(n + 1)·(組の数)/4。 -/
theorem sum_last_gap (n : ℕ) :
    ∑ g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i), (g 3 : ℚ) =
      ((n : ℚ) + 1) *
        ((Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i)).card / 4 := by
  have h : ∑ g ∈ (Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i),
      ∑ i, (g i : ℚ) =
        ((n : ℚ) + 1) *
          ((Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i)).card := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (n : ℚ) + 1) fun g hg ↦ ?_, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
    have := Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 hg).1
    exact_mod_cast this
  rw [Finset.sum_comm, Fin.sum_univ_four, sum_gap_eq n 0 3, sum_gap_eq n 1 3,
    sum_gap_eq n 2 3] at h
  linarith

/-- 最後の成分は n + 1 - X なので，X の総和は 3(n + 1)·(組の数)/4。 -/
theorem sum_X_eq (n : ℕ) :
    ∑ s ∈ draws n, (X s : ℚ) =
      3 * ((n : ℚ) + 1) *
        ((Finset.Nat.antidiagonalTuple 4 (n + 1)).filter (fun g ↦ ∀ i, 0 < g i)).card / 4 := by
  rw [sum_draws_eq n (fun x ↦ (x : ℚ))]
  rw [Finset.sum_congr rfl (g := fun g ↦ (n : ℚ) + 1 - g 3) fun g hg ↦ ?_, Finset.sum_sub_distrib,
    sum_last_gap, Finset.sum_const, nsmul_eq_mul]
  · ring
  · have := Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 hg).1
    rw [Fin.sum_univ_four] at this
    have h : ((g 0 + g 1 + g 2 + g 3 : ℕ) : ℚ) = (n : ℚ) + 1 := by exact_mod_cast this
    push_cast at h ⊢
    linarith

/-- 別解（札の間隔の対称性）：X の期待値は 3(n + 1)/4 である。 -/
theorem main (n : ℕ) (hn : 3 ≤ n) : expectation n = 3 * ((n : ℚ) + 1) / 4 := by
  have h : ((draws n).card : ℚ) ≠ 0 := by
    rw [card_draws]
    have h₁ : (n : ℚ) ≠ 0 := by norm_cast; omega
    have h₂ : (n : ℚ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; norm_cast; omega
    have h₃ : (n : ℚ) - 2 ≠ 0 := by
      rw [sub_ne_zero]; norm_cast; omega
    positivity
  rw [card_draws_eq] at h
  rw [expectation, sum_X_eq, card_draws_eq]
  field_simp

end Alt.GapSymmetry

namespace Alt.TailSum

/-! X は 1 ≤ k ≤ X を満たす k の個数なので，X の総和は X ≥ k となる取り出し方の数の
k = 1, …, n にわたる和である。X ≥ k の余事象は3枚とも k - 1 以下となることである。 -/

/-- 取り出し方 s の X は，1 ≤ k ≤ n のうち k ≤ X を満たす k の個数である。 -/
theorem X_eq_card {n : ℕ} {s : Finset ℕ} (hs : s ∈ draws n) :
    X s = ((Finset.Icc 1 n).filter (· ≤ X s)).card := by
  have h := Finset.mem_Icc.1 (X_mem_Icc hs)
  have e : (Finset.Icc 1 n).filter (· ≤ X s) = Finset.Icc 1 (X s) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [e, Nat.card_Icc, Nat.add_sub_cancel]

/-- 和の順序を入れ替えて，X の総和は X ≥ k となる取り出し方の数の k = 1, …, n にわたる和。 -/
theorem sum_X_eq_sum_card (n : ℕ) :
    ∑ s ∈ draws n, X s = ∑ k ∈ Finset.Icc 1 n, ((draws n).filter (k ≤ X ·)).card := by
  rw [Finset.sum_congr rfl fun s hs ↦ X_eq_card hs]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- 取り出し方の総数は ₙC₃ 通り。 -/
theorem card_draws_eq_choose (n : ℕ) : (draws n).card = n.choose 3 := by
  rw [draws, Finset.card_powersetCard, cards, Nat.card_Icc, Nat.add_sub_cancel]

/-- X < k (1 ≤ k ≤ n) となる取り出し方は，3枚とも k - 1 以下の札を取り出すときなので，
ₖ₋₁C₃ 通り。 -/
theorem card_X_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((draws n).filter (X · < k)).card = (k - 1).choose 3 := by
  have e : (draws n).filter (X · < k) = (Finset.Icc 1 (k - 1)).powersetCard 3 := by
    ext s
    simp only [Finset.mem_filter, draws, cards, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hX⟩
      refine ⟨fun a ha ↦ ?_, hcard⟩
      have h₁ := le_X ha
      have h₂ := Finset.mem_Icc.1 (hsub ha)
      rw [Finset.mem_Icc]
      omega
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨fun a ha ↦ ?_, hcard⟩, ?_⟩
      · have := Finset.mem_Icc.1 (hsub ha)
        rw [Finset.mem_Icc]
        omega
      · have := Finset.mem_Icc.1 (hsub (X_mem (Finset.card_pos.1 (by omega))))
        omega
  rw [e, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- X ≥ k (1 ≤ k ≤ n) となる取り出し方は，余事象を除いて ₙC₃ - ₖ₋₁C₃ 通り。 -/
theorem card_X_ge {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (((draws n).filter (k ≤ X ·)).card : ℚ) = n.choose 3 - (k - 1).choose 3 := by
  have h := Finset.card_filter_add_card_filter_not (s := draws n) (fun s ↦ k ≤ X s)
  simp only [not_le] at h
  rw [card_X_lt hk hkn, card_draws_eq_choose] at h
  rw [← h]
  push_cast
  ring

/-- ∑_{k=1}^{n} ₖ₋₁C₃ = ₙC₄（ホッケースティック恒等式）。 -/
theorem sum_choose_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k - 1).choose 3 = n.choose 4 := by
  have h₁ : ∑ k ∈ Finset.Icc 4 n, (k - 1).choose 3 = ∑ k ∈ Finset.Icc 1 n, (k - 1).choose 3 := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by norm_num) le_rfl) fun k hk hk' ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Icc, not_and_or] at hk'
    exact Nat.choose_eq_zero_of_lt (by omega)
  have h₂ : Finset.Icc 4 n = (Finset.Icc 3 (n - 1)).map (addRightEmbedding 1) := by
    rw [Finset.map_add_right_Icc, Nat.sub_add_cancel hn]
  rw [← h₁, h₂, Finset.sum_map]
  simp only [addRightEmbedding_apply, Nat.add_sub_cancel]
  rw [Nat.sum_Icc_choose, Nat.sub_add_cancel hn]

/-- X ≥ k となる取り出し方の数の和は ∑_{k=1}^{n} (ₙC₃ - ₖ₋₁C₃) = n · ₙC₃ - ₙC₄。 -/
theorem sum_card_X_ge {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (((draws n).filter (k ≤ X ·)).card : ℚ) =
      n * n.choose 3 - n.choose 4 := by
  rw [Finset.sum_congr rfl fun k hk ↦ card_X_ge (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← Nat.cast_sum, sum_choose_sub_one (by omega)]

/-- ₙC₄ = ₙC₃ · (n - 3)/4。 -/
theorem choose_four {n : ℕ} (hn : 3 ≤ n) :
    (n.choose 4 : ℚ) = n.choose 3 * ((n : ℚ) - 3) / 4 := by
  have h : ((n.choose 4 * 4 : ℕ) : ℚ) = ((n.choose 3 * (n - 3) : ℕ) : ℚ) := by
    rw [Nat.choose_succ_right_eq n 3]
  push_cast [Nat.cast_sub hn] at h
  linarith

/-- 別解（E[X] = Σ P(X ≥ k)）：X の期待値は 3(n + 1)/4 である。 -/
theorem main (n : ℕ) (hn : 3 ≤ n) : expectation n = 3 * ((n : ℚ) + 1) / 4 := by
  have hsum : ∑ s ∈ draws n, (X s : ℚ) = n * n.choose 3 - n.choose 4 := by
    rw [← sum_card_X_ge hn]
    exact_mod_cast sum_X_eq_sum_card n
  have hc : (n.choose 3 : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [expectation, hsum, card_draws_eq_choose, choose_four hn]
  field_simp
  ring

end Alt.TailSum

end NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation
