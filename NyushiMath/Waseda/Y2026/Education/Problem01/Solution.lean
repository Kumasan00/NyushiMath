module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease

/-!
# 早稲田大学 2026年度入試 教育学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem01/README.md)

(1) のさいころを4回投げた結果は `ω : Fin 4 → Fin 6` で表す（`ω 0`，`ω 1`，`ω 2`，`ω 3` が順に
A，B，C，D の目）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem01

open Filter Topology

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ :=
  (Finset.univ.filter E).card / 6 ^ n

/-- 十の位が p，一の位が q の2桁の整数（p = 2，q = 3 なら 23）。 -/
def twoDigit (p q : ℕ) : ℕ := 10 * p + q

/-- 1回目，2回目の目 A，B を順に並べた2桁の整数 AB。 -/
def AB (ω : Fin 4 → Fin 6) : ℕ := twoDigit (face (ω 0)) (face (ω 1))

/-- 3回目，4回目の目 C，D を順に並べた2桁の整数 CD。 -/
def CD (ω : Fin 4 → Fin 6) : ℕ := twoDigit (face (ω 2)) (face (ω 3))

/-- (2) の対象：不等式 ab + bc + ca + a + b + c + 1 ≦ kabc が，a ≧ √2 - 1 かつ b ≧ √2 かつ
c ≧ √2 + 1 を満たすすべての実数 a，b，c で成立するような実数 k 全体。 -/
def validK : Set ℝ :=
  {k | ∀ a b c : ℝ, √2 - 1 ≤ a → √2 ≤ b → √2 + 1 ≤ c →
    a * b + b * c + c * a + a + b + c + 1 ≤ k * a * b * c}

/-- (3) の関数 f(x) = ∑_{n=1}^{N+1} (3x - n)/(x² - n²)（整数ではない実数 x に対して考える）。 -/
noncomputable def f₃ (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (N + 1), (3 * x - n) / (x ^ 2 - (n : ℝ) ^ 2)

/-- (3) の対象：整数ではない実数 x で f(x) = 0 を満たすもの全体。 -/
def zeros (N : ℕ) : Set ℝ := {x | (∀ m : ℤ, x ≠ m) ∧ f₃ N x = 0}

/-- (4) の関数 f(x) = x⁴ + 2ax³ - 2a²x²。 -/
def f₄ (a x : ℝ) : ℝ := x ^ 4 + 2 * a * x ^ 3 - 2 * a ^ 2 * x ^ 2

/-- (4) の関数 g(x) = x² - a²。 -/
def g (a x : ℝ) : ℝ := x ^ 2 - a ^ 2

/-- (4) の対象：合成関数 f(g(x)) が（実数全体での）最小値をとる x 全体。 -/
def minimizers (a : ℝ) : Set ℝ := {x | IsMinOn (fun y ↦ f₄ a (g a y)) Set.univ x}

/-- (1) 2桁の整数が4の倍数になる目の組は，12，16，24，32，36，44，52，56，64 の9通り
（`Fin 6` の元 d は目 d + 1 を表す）。 -/
def multiplesOfFour : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (0, 5), (1, 3), (2, 1), (2, 5), (3, 3), (4, 1), (4, 5), (5, 3)}

/-- (1) 2つの目を並べた2桁の整数が4の倍数になるのは，`multiplesOfFour` の9通り。 -/
theorem four_dvd_twoDigit_iff (p : Fin 6 × Fin 6) :
    4 ∣ twoDigit (face p.1) (face p.2) ↔ p ∈ multiplesOfFour := by
  revert p
  decide

/-- (1) 9個の4の倍数から選んだ (AB, CD) のうち，最大公約数が 4 であるものは 23 × 2 = 46 通り。 -/
theorem card_gcd_eq_four :
    ((multiplesOfFour ×ˢ multiplesOfFour).filter fun p ↦
      Nat.gcd (twoDigit (face p.1.1) (face p.1.2)) (twoDigit (face p.2.1) (face p.2.2)) = 4).card =
      46 := by
  decide

/-- (1) 最大公約数が 4 なら AB，CD はともに4の倍数だから，そのような目の出方は 46 通り。 -/
theorem card_filter_gcd_eq_four :
    (Finset.univ.filter fun ω : Fin 4 → Fin 6 ↦ Nat.gcd (AB ω) (CD ω) = 4).card = 46 := by
  rw [← card_gcd_eq_four]
  refine Finset.card_nbij' (fun ω ↦ ((ω 0, ω 1), (ω 2, ω 3)))
    (fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]) ?_ ?_ ?_ ?_
  · intro ω hω
    have h : Nat.gcd (AB ω) (CD ω) = 4 := by simpa using hω
    have h₁ : (ω 0, ω 1) ∈ multiplesOfFour :=
      (four_dvd_twoDigit_iff _).1 (h.symm.dvd.trans (Nat.gcd_dvd_left (AB ω) (CD ω)))
    have h₂ : (ω 2, ω 3) ∈ multiplesOfFour :=
      (four_dvd_twoDigit_iff _).1 (h.symm.dvd.trans (Nat.gcd_dvd_right (AB ω) (CD ω)))
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h₁, h₂⟩, h⟩
  · intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
  · intro ω _
    ext i
    fin_cases i <;> rfl
  · intro p _
    rfl

/-- (1) AB と CD の最大公約数が 4 である確率は 23/648。 -/
theorem part1 : prob 4 (fun ω ↦ Nat.gcd (AB ω) (CD ω) = 4) = 23 / 648 := by
  rw [prob, card_filter_gcd_eq_four]
  norm_num

/-- (2) a，b，c > 0 のとき，不等式の両辺を abc で割ると
1/a + 1/b + 1/c + 1/(ab) + 1/(bc) + 1/(ca) + 1/(abc) ≦ k となる。 -/
theorem ineq_iff {a b c k : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * b + b * c + c * a + a + b + c + 1 ≤ k * a * b * c ↔
      1 / a + 1 / b + 1 / c + 1 / (a * b) + 1 / (b * c) + 1 / (c * a) + 1 / (a * b * c) ≤ k := by
  have h : 1 / a + 1 / b + 1 / c + 1 / (a * b) + 1 / (b * c) + 1 / (c * a) + 1 / (a * b * c) =
      (a * b + b * c + c * a + a + b + c + 1) / (a * b * c) := by
    field_simp
    ring
  rw [h, div_le_iff₀ (by positivity), ← mul_assoc, ← mul_assoc]

/-- √2 - 1 > 0。 -/
theorem sqrt_two_sub_one_pos : 0 < √2 - 1 := by
  linarith [Real.one_lt_sqrt_two]

/-- (2) 分母の有理化：1/(√2 - 1) = √2 + 1，1/√2 = √2/2，1/(√2 + 1) = √2 - 1。 -/
theorem one_div_endpoint :
    1 / (√2 - 1) = √2 + 1 ∧ 1 / √2 = √2 / 2 ∧ 1 / (√2 + 1) = √2 - 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff sqrt_two_sub_one_pos.ne']
    linarith
  · rw [div_eq_div_iff (by positivity) (by norm_num)]
    linarith
  · rw [div_eq_iff (by positivity)]
    linarith

/-- (2) a = √2 - 1，b = √2，c = √2 + 1 のときの左辺の値は 3√2 + 3。 -/
theorem value_at_endpoint :
    1 / (√2 - 1) + 1 / √2 + 1 / (√2 + 1) + 1 / ((√2 - 1) * √2) + 1 / (√2 * (√2 + 1)) +
      1 / ((√2 + 1) * (√2 - 1)) + 1 / ((√2 - 1) * √2 * (√2 + 1)) = 3 * √2 + 3 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨h₁, h₂, h₃⟩ := one_div_endpoint
  simp only [one_div, mul_inv] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]
  linear_combination (2 + √2 / 2) * h2

/-- (2) 実数 k の最小値は 3√2 + 3。 -/
theorem part2 : IsLeast validK (3 * √2 + 3) := by
  constructor
  · -- 左辺は a，b，c が最小のときに最大
    intro a b c ha hb hc
    have ha₀ := sqrt_two_sub_one_pos
    have hb₀ : 0 < √2 := by positivity
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    have hc' : 0 < c := by linarith
    rw [ineq_iff ha' hb' hc', ← value_at_endpoint]
    gcongr
  · intro k hk
    rw [← value_at_endpoint]
    exact (ineq_iff sqrt_two_sub_one_pos (by positivity) (by positivity)).1
      (hk _ _ _ le_rfl le_rfl le_rfl)

/-- (3) f(x) を部分分数に分けたときの，分母が 0 になる x 全体：±1，±2，…，±(N + 1)。 -/
def poles (N : ℕ) : Finset ℤ := (Finset.Icc (-(N + 1 : ℤ)) (N + 1)).erase 0

/-- (3) 部分分数 w/(x - m) の分子：m > 0 なら 1，m < 0 なら 2。 -/
def weight (m : ℤ) : ℝ := if 0 < m then 1 else 2

/-- (3) 部分分数の分子は正。 -/
theorem weight_pos (m : ℤ) : 0 < weight m := by
  unfold weight
  split_ifs <;> norm_num

/-- (3) n = 1，…，N + 1 について 1/(x - n) + 2/(x + n) を足したものは，m = ±1，…，±(N + 1) に
ついて w/(x - m) を足したもの。 -/
theorem sum_add_eq_sum_poles (N : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 (N + 1), (1 / (x - (n : ℝ)) + 2 / (x + n)) =
      ∑ m ∈ poles N, weight m / (x - m) := by
  induction N with
  | zero =>
    have h : poles 0 = {1, -1} := by decide
    simp [h, weight]
  | succ N ih =>
    have h : poles (N + 1) = insert (N + 2 : ℤ) (insert (-(N + 2 : ℤ)) (poles N)) := by
      ext m
      simp only [poles, Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have h₁ : (N + 2 : ℤ) ∉ insert (-(N + 2 : ℤ)) (poles N) := by
      simp only [poles, Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]
      omega
    have h₂ : (-(N + 2 : ℤ)) ∉ poles N := by
      simp only [poles, Finset.mem_erase, Finset.mem_Icc]
      omega
    have h₃ : weight (N + 2) = 1 := ite_eq_left (by omega)
    have h₄ : weight (-(N + 2)) = 2 := ite_eq_right (by omega)
    rw [Finset.sum_Icc_succ_top (by omega), ih, h, Finset.sum_insert h₁, Finset.sum_insert h₂,
      h₃, h₄]
    push_cast
    ring

/-- (3) x が ±1，…，±(N + 1) のどれでもないとき，(3x - n)/(x² - n²) = 1/(x - n) + 2/(x + n) から，
f(x) は w/(x - m)（m = ±1，…，±(N + 1)）の和。 -/
theorem f₃_eq_sum {N : ℕ} {x : ℝ} (hx : ∀ m ∈ poles N, x ≠ m) :
    f₃ N x = ∑ m ∈ poles N, weight m / (x - m) := by
  rw [← sum_add_eq_sum_poles, f₃]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have h₁ : x - n ≠ 0 := by
    have := hx n (by simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega)
    exact sub_ne_zero.2 (by exact_mod_cast this)
  have h₂ : x + n ≠ 0 := by
    have := hx (-n) (by simp only [poles, Finset.mem_erase, Finset.mem_Icc]; omega)
    push_cast at this
    exact fun h ↦ this (by linarith)
  rw [show x ^ 2 - (n : ℝ) ^ 2 = (x - n) * (x + n) by ring]
  field_simp
  ring

/-- (3) l，r が ±1，…，±(N + 1) のうちの隣り合う2数であること（開区間 (l, r) で f は連続）。 -/
def IsAdjacent (N : ℕ) (l r : ℤ) : Prop :=
  l ∈ poles N ∧ r ∈ poles N ∧ l < r ∧ ∀ m ∈ poles N, m ≤ l ∨ r ≤ m

/-- (3) 隣り合う2数の間の x は，±1，…，±(N + 1) のどれでもない。 -/
theorem IsAdjacent.ne {N : ℕ} {l r : ℤ} (h : IsAdjacent N l r) {x : ℝ}
    (hx : x ∈ Set.Ioo (l : ℝ) r) : ∀ m ∈ poles N, x ≠ m := by
  rintro m hm rfl
  have h₁ : l < m := by exact_mod_cast hx.1
  have h₂ : m < r := by exact_mod_cast hx.2
  have := h.2.2.2 m hm
  omega

/-- (3) f は各区間 (l, r) で連続。 -/
theorem continuousOn_f₃ {N : ℕ} {l r : ℤ} (h : IsAdjacent N l r) :
    ContinuousOn (f₃ N) (Set.Ioo (l : ℝ) r) := by
  refine ContinuousOn.congr ?_ fun x hx ↦ f₃_eq_sum (h.ne hx)
  exact continuousOn_finsetSum _ fun m hm ↦ continuousOn_const.div (by fun_prop)
    fun x hx ↦ sub_ne_zero.2 (h.ne hx m hm)

/-- (3) f は各区間 (l, r) で狭義単調減少（f'(x) は -w/(x - m)² の和で，負）。 -/
theorem strictAntiOn_f₃ {N : ℕ} {l r : ℤ} (h : IsAdjacent N l r) :
    StrictAntiOn (f₃ N) (Set.Ioo (l : ℝ) r) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_f₃ h) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have hne (m : ℤ) (hm : m ∈ poles N) : x - m ≠ 0 := sub_ne_zero.2 (h.ne hx m hm)
  have hd : HasDerivAt (fun x : ℝ ↦ ∑ m ∈ poles N, weight m / (x - m))
      (∑ m ∈ poles N, -(weight m / (x - m) ^ 2)) x := by
    refine HasDerivAt.fun_sum fun m hm ↦ ?_
    convert (hasDerivAt_const x (weight m)).fun_div ((hasDerivAt_id' x).sub_const (m : ℝ))
      (hne m hm) using 1
    ring
  have he : f₃ N =ᶠ[nhds x] fun x ↦ ∑ m ∈ poles N, weight m / (x - m) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using f₃_eq_sum (h.ne hy)
  rw [(hd.congr_of_eventuallyEq he).deriv]
  refine Finset.sum_neg (fun m hm ↦ neg_lt_zero.2 ?_) ⟨l, h.1⟩
  have := hne m hm
  have := weight_pos m
  positivity

/-- (3) m が ±1，…，±(N + 1) の1つのとき，w/(x - m) 以外の項の和は x = m で連続。 -/
theorem continuousAt_sum_erase (N : ℕ) (m : ℤ) :
    ContinuousAt (fun x : ℝ ↦ ∑ j ∈ (poles N).erase m, weight j / (x - j)) m := by
  refine tendsto_finsetSum _ fun j hj ↦ ContinuousAt.div continuousAt_const (by fun_prop) ?_
  exact sub_ne_zero.2 (by exact_mod_cast (Finset.ne_of_mem_erase hj).symm)

/-- (3) x → l + 0 のとき f(x) → ∞。 -/
theorem tendsto_f₃_left {N : ℕ} {l r : ℤ} (h : IsAdjacent N l r) :
    Tendsto (f₃ N) (𝓝[>] (l : ℝ)) atTop := by
  have h₀ : Tendsto (fun x : ℝ ↦ x - l) (𝓝[>] (l : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_sub_right _).tendsto' _ _ (sub_self _)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 hx
  have h₁ := (tendsto_inv_nhdsGT_zero.comp h₀).const_mul_atTop (weight_pos l)
  refine (h₁.atTop_add ((continuousAt_sum_erase N l).tendsto.mono_left
    nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (l : ℝ) < r by exact_mod_cast h.2.2.1)] with x hx
  rw [f₃_eq_sum (h.ne hx), ← Finset.add_sum_erase _ _ h.1, div_eq_mul_inv]
  rfl

/-- (3) x → r - 0 のとき f(x) → -∞。 -/
theorem tendsto_f₃_right {N : ℕ} {l r : ℤ} (h : IsAdjacent N l r) :
    Tendsto (f₃ N) (𝓝[<] (r : ℝ)) atBot := by
  have h₀ : Tendsto (fun x : ℝ ↦ x - r) (𝓝[<] (r : ℝ)) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_sub_right _).tendsto' _ _ (sub_self _)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_neg.2 hx
  have h₁ := (tendsto_inv_nhdsLT_zero.comp h₀).const_mul_atBot (weight_pos r)
  refine (h₁.atBot_add ((continuousAt_sum_erase N r).tendsto.mono_left
    nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (l : ℝ) < r by exact_mod_cast h.2.2.1)] with x hx
  rw [f₃_eq_sum (h.ne hx), ← Finset.add_sum_erase _ _ h.2.1, div_eq_mul_inv]
  rfl

/-- (3) 中間値の定理から，f(x) = 0 となる x が各区間 (l, r) にある。 -/
theorem exists_f₃_eq_zero {N : ℕ} {l r : ℤ} (h : IsAdjacent N l r) :
    ∃ x ∈ Set.Ioo (l : ℝ) r, f₃ N x = 0 := by
  have hlr : (l : ℝ) < r := by exact_mod_cast h.2.2.1
  exact (continuousOn_f₃ h).surjOn_of_tendsto' (Set.nonempty_Ioo.2 hlr)
    ((tendsto_comp_coe_Ioo_atBot hlr).2 (tendsto_f₃_left h))
    ((tendsto_comp_coe_Ioo_atTop hlr).2 (tendsto_f₃_right h)) (Set.mem_univ 0)

/-- (3) 2N + 1 個の区間を k = -N，…，N で番号づけたときの左端：k > 0 なら (k, k + 1)，
k = 0 なら (-1, 1)，k < 0 なら (k - 1, k)。 -/
def left (k : ℤ) : ℤ := if 0 < k then k else k - 1

/-- (3) 2N + 1 個の区間を k = -N，…，N で番号づけたときの右端。 -/
def right (k : ℤ) : ℤ := if k < 0 then k else k + 1

/-- (3) k = -N，…，N について，k 番目の区間の両端は ±1，…，±(N + 1) のうちの隣り合う2数。 -/
theorem isAdjacent_left_right {N : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    IsAdjacent N (left k) (right k) := by
  simp only [IsAdjacent, poles, Finset.mem_erase, Finset.mem_Icc, left, right] at *
  refine ⟨?_, ?_, ?_, fun m hm ↦ ?_⟩ <;> split_ifs <;> omega

/-- (3) 番号の違う区間は交わらない。 -/
theorem eq_of_mem_Ioo {j k : ℤ} {x : ℝ} (hj : x ∈ Set.Ioo (left j : ℝ) (right j))
    (hk : x ∈ Set.Ioo (left k : ℝ) (right k)) : j = k := by
  have h₁ : left j < right k := by exact_mod_cast hj.1.trans hk.2
  have h₂ : left k < right j := by exact_mod_cast hk.1.trans hj.2
  unfold left right at h₁ h₂
  split_ifs at h₁ h₂ <;> omega

/-- (3) f(0) = ∑ 1/n > 0。 -/
theorem f₃_zero_pos (N : ℕ) : 0 < f₃ N 0 := by
  refine Finset.sum_pos (fun n hn ↦ ?_) ⟨1, by simp⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
  exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)

/-- (3) 区間 (l, r) にある f(x) = 0 の解は整数ではない（区間 (-1, 1) の整数 0 は f(0) > 0）。 -/
theorem mem_zeros_of_mem_Ioo {N : ℕ} {l r : ℤ} (h : IsAdjacent N l r) {x : ℝ}
    (hx : x ∈ Set.Ioo (l : ℝ) r) (hfx : f₃ N x = 0) : x ∈ zeros N := by
  refine ⟨?_, hfx⟩
  rintro m rfl
  by_cases hm : m = 0
  · subst hm
    rw [Int.cast_zero] at hfx
    exact (f₃_zero_pos N).ne' hfx
  · refine h.ne hx m ?_ rfl
    have h₁ : l < m := by exact_mod_cast hx.1
    have h₂ : m < r := by exact_mod_cast hx.2
    have hl := h.1
    have hr := h.2.1
    simp only [poles, Finset.mem_erase, Finset.mem_Icc] at hl hr ⊢
    omega

/-- (3) x > N + 1 のとき f(x) > 0，x < -(N + 1) のとき f(x) < 0 だから，f(x) = 0 の整数でない解は
-(N + 1) < x < N + 1 の範囲にある。 -/
theorem abs_lt_of_mem_zeros {N : ℕ} {x : ℝ} (hx : x ∈ zeros N) : -(N + 1 : ℝ) < x ∧ x < N + 1 := by
  obtain ⟨hint, hfx⟩ := hx
  have hne : (Finset.Icc 1 (N + 1)).Nonempty := ⟨1, by simp⟩
  constructor
  · by_contra! h
    have h := h.lt_of_ne (by exact_mod_cast hint (-(N + 1)))
    refine (Finset.sum_neg (fun n hn ↦ ?_) hne).ne hfx
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hn
    have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast h₁
    have h₂ : (n : ℝ) ≤ N + 1 := by exact_mod_cast h₂
    exact div_neg_of_neg_of_pos (by linarith) (by nlinarith)
  · by_contra! h
    have h := h.lt_of_ne (by exact_mod_cast (hint (N + 1)).symm)
    refine (Finset.sum_pos (fun n hn ↦ ?_) hne).ne' hfx
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hn
    have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast h₁
    have h₂ : (n : ℝ) ≤ N + 1 := by exact_mod_cast h₂
    exact div_pos (by linarith) (by nlinarith)

/-- (3) f(x) = 0 の整数でない解は，2N + 1 個の区間のどれかにある。 -/
theorem exists_mem_Ioo_of_mem_zeros {N : ℕ} {x : ℝ} (hx : x ∈ zeros N) :
    ∃ k ∈ Finset.Icc (-(N : ℤ)) N, x ∈ Set.Ioo (left k : ℝ) (right k) := by
  obtain ⟨h₁, h₂⟩ := abs_lt_of_mem_zeros hx
  have h₃ := (Int.floor_le x).lt_of_ne (hx.1 ⌊x⌋).symm
  have h₄ := Int.lt_floor_add_one x
  have h₅ : -(N + 1 : ℤ) < ⌊x⌋ + 1 := by exact_mod_cast h₁.trans h₄
  have h₆ : ⌊x⌋ < (N + 1 : ℤ) := by exact_mod_cast h₃.trans h₂
  -- x > 0 なら k = ⌊x⌋，x < 0 なら k = ⌊x⌋ + 1 番目の区間
  by_cases h : 0 ≤ ⌊x⌋
  · refine ⟨⌊x⌋, Finset.mem_Icc.2 (by omega), lt_of_le_of_lt ?_ h₃, h₄.trans_le ?_⟩
    · have : left ⌊x⌋ ≤ ⌊x⌋ := by unfold left; split_ifs <;> omega
      exact_mod_cast this
    · have : ⌊x⌋ + 1 ≤ right ⌊x⌋ := by unfold right; split_ifs <;> omega
      exact_mod_cast this
  · refine ⟨⌊x⌋ + 1, Finset.mem_Icc.2 (by omega), lt_of_le_of_lt ?_ h₃, h₄.trans_le ?_⟩
    · have : left (⌊x⌋ + 1) ≤ ⌊x⌋ := by unfold left; split_ifs <;> omega
      exact_mod_cast this
    · have : ⌊x⌋ + 1 ≤ right (⌊x⌋ + 1) := by unfold right; split_ifs <;> omega
      exact_mod_cast this

/-- (3) k = -N，…，N の個数は 2N + 1。 -/
theorem encard_Icc_neg (N : ℕ) : (Finset.Icc (-(N : ℤ)) N : Set ℤ).encard = 2 * N + 1 := by
  rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc,
    show ((N : ℤ) + 1 - -N).toNat = 2 * N + 1 by omega]
  push_cast
  rfl

/-- (3) k 番目の区間にある f(x) = 0 の解 z(k)（k = -N，…，N）がとれ，これらは互いに異なる。 -/
theorem exists_zero_family (N : ℕ) :
    ∃ z : ℤ → ℝ, (∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      z k ∈ Set.Ioo (left k : ℝ) (right k) ∧ f₃ N (z k) = 0) ∧
        Set.InjOn z (Finset.Icc (-(N : ℤ)) N : Set ℤ) := by
  have hex (k : ℤ) : ∃ x : ℝ, k ∈ Finset.Icc (-(N : ℤ)) N →
      x ∈ Set.Ioo (left k : ℝ) (right k) ∧ f₃ N x = 0 := by
    by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
    · obtain ⟨x, hx⟩ := exists_f₃_eq_zero (isAdjacent_left_right hk)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose z hz using hex
  exact ⟨z, hz, fun j hj k hk h ↦ eq_of_mem_Ioo (hz j hj).1 (h ▸ (hz k hk).1)⟩

/-- (3) 整数ではない実数 x で f(x) = 0 を満たすものは 2N + 1 個ある。 -/
theorem part3 (N : ℕ) (_hN : 0 < N) : (zeros N).encard = 2 * N + 1 := by
  obtain ⟨z, hz, hinj⟩ := exists_zero_family N
  -- 解の全体は，各区間の解 z(k) の全体
  have hS : zeros N = z '' (Finset.Icc (-(N : ℤ)) N : Set ℤ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, hxk⟩ := exists_mem_Ioo_of_mem_zeros hx
      exact ⟨k, hk, (strictAntiOn_f₃ (isAdjacent_left_right hk)).injOn (hz k hk).1 hxk
        ((hz k hk).2.trans hx.2.symm)⟩
    · rintro ⟨k, hk, rfl⟩
      exact mem_zeros_of_mem_Ioo (isAdjacent_left_right hk) (hz k hk).1 (hz k hk).2
  rw [hS, hinj.encard_image, encard_Icc_neg]

/-- (4) X ≧ -a² の範囲で f(X) が最小値をとる X 全体。 -/
def argmin (a : ℝ) : Set ℝ := {X | X ∈ Set.Ici (-a ^ 2) ∧ IsMinOn (f₄ a) (Set.Ici (-a ^ 2)) X}

/-- (4) X = g(x) は X ≧ -a² の範囲を動くから，f(g(x)) が x で最小値をとるのは，f(X) が X ≧ -a² の
範囲で X = g(x) において最小値をとるとき。 -/
theorem mem_minimizers_iff {a x : ℝ} : x ∈ minimizers a ↔ g a x ∈ argmin a := by
  have hg (y : ℝ) : g a y ∈ Set.Ici (-a ^ 2) := by
    rw [Set.mem_Ici, g]
    linarith [sq_nonneg y]
  refine ⟨fun h ↦ ⟨hg x, fun X hX ↦ ?_⟩, fun h y _ ↦ h.2 (hg y)⟩
  have hX' : g a (√(X + a ^ 2)) = X := by
    rw [g, Real.sq_sqrt (by linarith [Set.mem_Ici.1 hX])]
    ring
  have h' : f₄ a (g a x) ≤ f₄ a (g a (√(X + a ^ 2))) := h (Set.mem_univ _)
  rwa [hX'] at h'

/-- (4) g(x) = X となる x は X = -a² なら 0 だけ，X > -a² なら ±√(X + a²) の2つだから，f(g(x)) が
ちょうど3つの x で最小値をとるのは，X ≧ -a² の範囲で f(X) が最小値をとる X が，-a² と，-a² より
大きい実数1つのとき。 -/
theorem encard_minimizers_eq_three_iff (a : ℝ) :
    (minimizers a).encard = 3 ↔ ∃ t, -a ^ 2 < t ∧ argmin a = {-a ^ 2, t} := by
  constructor
  · intro h
    have hneg {x : ℝ} (hx : x ∈ minimizers a) : -x ∈ minimizers a := by
      rw [mem_minimizers_iff] at hx ⊢
      rwa [g, neg_sq]
    -- 解は符号を変えても解だから，3つの解は 0，s，-s
    have h₀ : ∃ s, s ≠ 0 ∧ minimizers a = {0, s, -s} := by
      obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Set.encard_eq_three.1 h
      have hx := hneg (hS ▸ (by simp) : x ∈ minimizers a)
      have hy := hneg (hS ▸ (by simp) : y ∈ minimizers a)
      have hz := hneg (hS ▸ (by simp) : z ∈ minimizers a)
      simp only [hS, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
      by_cases hx0 : x = 0
      · subst hx0
        have : z = -y := by grind
        exact ⟨y, hxy.symm, by rw [hS, this]⟩
      by_cases hy0 : y = 0
      · subst hy0
        have : z = -x := by grind
        exact ⟨x, hx0, by rw [hS, this, Set.insert_comm]⟩
      · have hz0 : z = 0 := by grind
        have : y = -x := by grind
        refine ⟨x, hx0, ?_⟩
        rw [hS, this, hz0]
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    obtain ⟨s, hs, hS⟩ := h₀
    refine ⟨g a s, by unfold g; linarith [sq_pos_of_ne_zero hs], ?_⟩
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hX
      have hX₀ : 0 ≤ X + a ^ 2 := by linarith [Set.mem_Ici.1 hX.1]
      have hgX : g a (√(X + a ^ 2)) = X := by
        rw [g, Real.sq_sqrt hX₀]
        ring
      have hmem : √(X + a ^ 2) ∈ minimizers a := mem_minimizers_iff.2 (hgX.symm ▸ hX)
      rw [hS] at hmem
      rcases hmem with h | h | h
      · left; rw [← hgX, h, g]; ring
      · right; rw [← hgX, h]
      · right; rw [← hgX, h, g, g, neg_sq]
    · rintro (rfl | rfl)
      · have := mem_minimizers_iff.1 (hS ▸ (by simp) : (0 : ℝ) ∈ minimizers a)
        rwa [g, zero_pow two_ne_zero, zero_sub] at this
      · exact mem_minimizers_iff.1 (hS ▸ (by simp))
  · rintro ⟨t, ht, hT⟩
    have hpos : 0 < √(t + a ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hS : minimizers a = {0, √(t + a ^ 2), -√(t + a ^ 2)} := by
      ext x
      have h₀ : x ^ 2 - a ^ 2 = -a ^ 2 ↔ x = 0 := by
        rw [← sq_eq_zero_iff (a := x)]
        constructor <;> intro h <;> linarith
      have h₁ : x ^ 2 - a ^ 2 = t ↔ x = √(t + a ^ 2) ∨ x = -√(t + a ^ 2) := by
        rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (by linarith)]
        constructor <;> intro h <;> linarith
      simp only [mem_minimizers_iff, hT, g, Set.mem_insert_iff, Set.mem_singleton_iff, h₀, h₁]
    rw [hS]
    exact Set.encard_eq_three.2 ⟨_, _, _, hpos.ne, by linarith, by linarith, rfl⟩

/-- (4) f'(X) = 4X³ + 6aX² - 4a²X = 2X(X + 2a)(2X - a)。 -/
theorem deriv_f₄ (a X : ℝ) : deriv (f₄ a) X = 2 * X * (X + 2 * a) * (2 * X - a) := by
  have h := (((hasDerivAt_pow 4 X).fun_add ((hasDerivAt_pow 3 X).const_mul (2 * a))).fun_sub
    ((hasDerivAt_pow 2 X).const_mul (2 * a ^ 2))).deriv
  refine h.trans ?_
  norm_num
  ring

/-- (4) f は連続。 -/
theorem continuous_f₄ (a : ℝ) : Continuous (f₄ a) := by
  unfold f₄
  fun_prop

/-- (4) 増減表：f は X ≦ -2a で減少。 -/
theorem strictAntiOn_Iic {a : ℝ} (ha : 0 < a) : StrictAntiOn (f₄ a) (Set.Iic (-2 * a)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (continuous_f₄ a).continuousOn fun X hX ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at hX
  rw [deriv_f₄]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)

/-- (4) 増減表：f は -2a ≦ X ≦ 0 で増加。 -/
theorem strictMonoOn_Icc {a : ℝ} (ha : 0 < a) : StrictMonoOn (f₄ a) (Set.Icc (-2 * a) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_f₄ a).continuousOn fun X hX ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hX
  rw [deriv_f₄]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)

/-- (4) 増減表：f は 0 ≦ X ≦ a/2 で減少。 -/
theorem strictAntiOn_Icc (a : ℝ) : StrictAntiOn (f₄ a) (Set.Icc 0 (a / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_f₄ a).continuousOn fun X hX ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hX
  rw [deriv_f₄]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)

/-- (4) 増減表：f は X ≧ a/2 で増加。 -/
theorem strictMonoOn_Ici {a : ℝ} (ha : 0 < a) : StrictMonoOn (f₄ a) (Set.Ici (a / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_f₄ a).continuousOn fun X hX ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hX
  rw [deriv_f₄]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- (4) 増減表から，X ≧ 0，X ≠ a/2 のとき f(a/2) < f(X)。 -/
theorem f₄_half_lt {a X : ℝ} (ha : 0 < a) (hX : 0 ≤ X) (hne : X ≠ a / 2) :
    f₄ a (a / 2) < f₄ a X :=
  NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.Ici 0) (strictAntiOn_Icc a)
    ((strictMonoOn_Ici ha).mono fun _ hx ↦ hx.2) (Set.mem_Ici.2 (by positivity)) hX hne

/-- (4) 増減表と f(-2a) = -8a⁴ < -3a⁴/16 = f(a/2) から，X ≠ -2a のとき f(-2a) < f(X)。 -/
theorem f₄_neg_two_mul_lt {a X : ℝ} (ha : 0 < a) (hne : X ≠ -2 * a) :
    f₄ a (-2 * a) < f₄ a X := by
  rcases le_total X 0 with hX | hX
  · exact NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.Iic 0)
      ((strictAntiOn_Iic ha).mono fun _ hx ↦ hx.2)
      ((strictMonoOn_Icc ha).mono fun _ hx ↦ ⟨hx.2, hx.1⟩) (Set.mem_Iic.2 (by linarith)) hX hne
  · have h : f₄ a (-2 * a) < f₄ a (a / 2) := by
      unfold f₄
      linarith [pow_pos ha 4]
    rcases eq_or_ne X (a / 2) with rfl | hX'
    · exact h
    · exact h.trans (f₄_half_lt ha hX hX')

/-- (4) X ≧ -a² の範囲で f(X) が最小値をとる X が -a² と，-a² より大きい実数1つであるのは，
-2a ≦ -a²（a ≦ 2）かつ f(-a²) = f(a/2) のとき。 -/
theorem exists_argmin_eq_pair_iff {a : ℝ} (ha : 0 < a) :
    (∃ t, -a ^ 2 < t ∧ argmin a = {-a ^ 2, t}) ↔ a ≤ 2 ∧ f₄ a (-a ^ 2) = f₄ a (a / 2) := by
  have hmem : a / 2 ∈ Set.Ici (-a ^ 2) := Set.mem_Ici.2 (by linarith [sq_nonneg a])
  constructor
  · rintro ⟨t, ht, hT⟩
    have h₁ : -a ^ 2 ∈ argmin a := hT ▸ (by simp)
    have h₂ : t ∈ argmin a := hT ▸ (by simp)
    have ha2 : a ≤ 2 := by
      -- a > 2 なら -2a > -a² で，最小値をとるのは X = -2a だけ
      by_contra! h
      have h₃ : -2 * a ∈ Set.Ici (-a ^ 2) := Set.mem_Ici.2 (by nlinarith)
      have h₄ : -a ^ 2 ≠ -2 * a := by nlinarith
      exact ((h₁.2 h₃).trans_lt (f₄_neg_two_mul_lt ha h₄)).false
    refine ⟨ha2, ?_⟩
    have hle : -2 * a ≤ -a ^ 2 := by nlinarith
    -- t < 0 なら f(-a²) < f(t) だから t ≧ 0 で，最小値をとる t は a/2
    have ht0 : 0 ≤ t := by
      by_contra! h
      exact ((h₂.2 h₁.1).trans_lt
        (strictMonoOn_Icc ha ⟨hle, by linarith⟩ ⟨by linarith, h.le⟩ ht)).false
    have hta : t = a / 2 := by
      by_contra h
      exact ((h₂.2 hmem).trans_lt (f₄_half_lt ha ht0 h)).false
    exact le_antisymm (h₁.2 hmem) (hta ▸ h₂.2 h₁.1)
  · rintro ⟨ha2, he⟩
    have hle : -2 * a ≤ -a ^ 2 := by nlinarith
    have hlt : -a ^ 2 < a / 2 := by linarith [sq_nonneg a]
    -- X ≧ -a² で，X = -a²，a/2 以外では f(X) > f(a/2)
    have key {X : ℝ} (hX : -a ^ 2 ≤ X) (h₁ : X ≠ -a ^ 2) (h₂ : X ≠ a / 2) :
        f₄ a (a / 2) < f₄ a X := by
      rcases le_total X 0 with h | h
      · exact he ▸ strictMonoOn_Icc ha ⟨hle, by linarith [sq_nonneg a]⟩ ⟨by linarith, h⟩
          (hX.lt_of_ne h₁.symm)
      · exact f₄_half_lt ha h h₂
    have hmin : IsMinOn (f₄ a) (Set.Ici (-a ^ 2)) (a / 2) := by
      intro X hX
      by_cases h₁ : X = -a ^ 2
      · exact (h₁ ▸ he).ge
      by_cases h₂ : X = a / 2
      · exact (h₂ ▸ le_rfl : f₄ a (a / 2) ≤ f₄ a X)
      · exact (key hX h₁ h₂).le
    refine ⟨a / 2, hlt, ?_⟩
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hX
      by_contra! h
      exact ((hX.2 hmem).trans_lt (key hX.1 h.1 h.2)).false
    · rintro (rfl | rfl)
      · exact ⟨Set.mem_Ici.2 le_rfl, fun X hX ↦ he.le.trans (hmin hX)⟩
      · exact ⟨hmem, hmin⟩

/-- (4) f(-a²) = f(a/2) は 16a⁴ - 32a³ - 32a² + 3 = (2a + 1)²(4a² - 12a + 3) = 0 と同値で，
0 < a ≦ 2 では a = (3 - √6)/2。 -/
theorem f₄_eq_iff {a : ℝ} (ha : 0 < a) :
    a ≤ 2 ∧ f₄ a (-a ^ 2) = f₄ a (a / 2) ↔ a = (3 - √6) / 2 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6' : 1 < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hf : f₄ a (-a ^ 2) - f₄ a (a / 2) =
      a ^ 4 * (2 * a + 1) ^ 2 * (4 * a ^ 2 - 12 * a + 3) / 16 := by
    unfold f₄
    ring
  have hq : 4 * a ^ 2 - 12 * a + 3 = (2 * a - 3 - √6) * (2 * a - 3 + √6) := by
    linear_combination h6
  constructor
  · rintro ⟨ha2, he⟩
    rw [he, sub_self, eq_comm, div_eq_zero_iff, or_iff_left (by norm_num), mul_eq_zero,
      or_iff_right (by positivity), hq, mul_eq_zero] at hf
    rcases hf with h | h <;> linarith
  · intro h
    refine ⟨by linarith, sub_eq_zero.1 ?_⟩
    rw [hf, hq, show 2 * a - 3 + √6 = 0 by rw [h]; ring]
    ring

/-- (4) f(g(x)) がちょうど3つの x で最小値をとるような a の値は (3 - √6)/2。 -/
theorem part4 (a : ℝ) (ha : 0 < a) : (minimizers a).encard = 3 ↔ a = (3 - √6) / 2 := by
  rw [encard_minimizers_eq_three_iff, exists_argmin_eq_pair_iff ha, f₄_eq_iff ha]

namespace Alt.Factorization

/-- (2) a，b，c > 0 のとき，不等式の両辺に abc を足すと (a + 1)(b + 1)(c + 1) ≦ (k + 1)abc で，
両辺を abc で割ると (1 + 1/a)(1 + 1/b)(1 + 1/c) ≦ k + 1 となる。 -/
theorem ineq_iff_prod_le {a b c k : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * b + b * c + c * a + a + b + c + 1 ≤ k * a * b * c ↔
      (1 + 1 / a) * (1 + 1 / b) * (1 + 1 / c) ≤ k + 1 := by
  have h : (1 + 1 / a) * (1 + 1 / b) * (1 + 1 / c) =
      (a + 1) * (b + 1) * (c + 1) / (a * b * c) := by
    field_simp
  rw [h, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- (2) a = √2 - 1，b = √2，c = √2 + 1 のとき
(1 + 1/a)(1 + 1/b)(1 + 1/c) = (√2 + 2)(1 + √2/2)√2 = 3√2 + 4。 -/
theorem prod_at_endpoint :
    (1 + 1 / (√2 - 1)) * (1 + 1 / √2) * (1 + 1 / (√2 + 1)) = 3 * √2 + 3 + 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨h₁, h₂, h₃⟩ := one_div_endpoint
  rw [h₁, h₂, h₃]
  linear_combination (2 + √2 / 2) * h2

/-- (2) 別解（因数分解）：実数 k の最小値は 3√2 + 3。 -/
theorem part2 : IsLeast validK (3 * √2 + 3) := by
  constructor
  · intro a b c ha hb hc
    have ha₀ := sqrt_two_sub_one_pos
    have hb₀ : 0 < √2 := by positivity
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    have hc' : 0 < c := by linarith
    rw [ineq_iff_prod_le ha' hb' hc', ← prod_at_endpoint]
    gcongr
  · intro k hk
    have h := (ineq_iff_prod_le sqrt_two_sub_one_pos (by positivity) (by positivity)).1
      (hk _ _ _ le_rfl le_rfl le_rfl)
    rw [prod_at_endpoint] at h
    linarith

end Alt.Factorization

namespace Alt.PolynomialDegree

open Polynomial

/-- (3) f(x) の分母を払った多項式 P(x) = f(x)∏(x - m)（m は ±1，…，±(N + 1)）。 -/
noncomputable def numerator (N : ℕ) : ℝ[X] :=
  ∑ m ∈ poles N, C (weight m) * ∏ j ∈ (poles N).erase m, (X - C (j : ℝ))

/-- (3) P(x) は 2N + 1 次以下（各項は 2N + 2 個の1次式から1つを除いた積の定数倍）。 -/
theorem natDegree_numerator_le (N : ℕ) : (numerator N).natDegree ≤ 2 * N + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem hm, poles, Finset.card_erase_of_mem (Finset.mem_Icc.2 (by omega)),
    Int.card_Icc]
  omega

/-- (3) x = 1 では m = 1 の項だけが残り，P(1) ≠ 0。よって P は 0 でない。 -/
theorem numerator_ne_zero (N : ℕ) : numerator N ≠ 0 := by
  have h1 : (1 : ℤ) ∈ poles N := by
    simp only [poles, Finset.mem_erase, Finset.mem_Icc]
    omega
  intro h
  have h := congrArg (eval ((1 : ℤ) : ℝ)) h
  rw [numerator, eval_finsetSum, Finset.sum_eq_single_of_mem 1 h1] at h
  · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at h
    refine mul_ne_zero (weight_pos 1).ne' (Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_) h
    exact sub_ne_zero.2 (by exact_mod_cast (Finset.ne_of_mem_erase hj).symm)
  · intro m _ hm
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hm.symm, h1⟩) (by simp),
      mul_zero]

/-- (3) x が ±1，…，±(N + 1) のどれでもないとき，P(x) = f(x)∏(x - m)。 -/
theorem eval_numerator {N : ℕ} {x : ℝ} (hx : ∀ m ∈ poles N, x ≠ m) :
    (numerator N).eval x = f₃ N x * ∏ m ∈ poles N, (x - m) := by
  rw [f₃_eq_sum hx, numerator, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.mul_prod_erase _ _ hm, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.2 (hx m hm))]
  simp [eval_prod]

/-- (3) f(x) = 0 の整数でない解は P(x) = 0 の解だから，高々 2N + 1 個。 -/
theorem encard_zeros_le (N : ℕ) : (zeros N).encard ≤ 2 * N + 1 := by
  have hsub : zeros N ⊆ ((numerator N).roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (numerator_ne_zero N), IsRoot.def,
      eval_numerator fun m _ ↦ hx.1 m, hx.2, zero_mul]
  calc (zeros N).encard ≤ ((numerator N).roots.toFinset : Set ℝ).encard := Set.encard_le_encard hsub
    _ = ((numerator N).roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((2 * N + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (natDegree_numerator_le N))
    _ = 2 * N + 1 := by push_cast; rfl

/-- (3) 別解（分母を払った多項式の次数）：整数ではない実数 x で f(x) = 0 を満たすものは
2N + 1 個ある。各区間に少なくとも1つあることは中間値の定理から，高々 2N + 1 個であることは
多項式の次数から分かり，f の増減を調べなくてよい。 -/
theorem part3 (N : ℕ) (_hN : 0 < N) : (zeros N).encard = 2 * N + 1 := by
  refine le_antisymm (encard_zeros_le N) ?_
  obtain ⟨z, hz, hinj⟩ := exists_zero_family N
  rw [← encard_Icc_neg, ← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨k, hk, rfl⟩
  exact mem_zeros_of_mem_Ioo (isAdjacent_left_right hk) (hz k hk).1 (hz k hk).2

end Alt.PolynomialDegree

namespace Alt.MinFactorization

/-- (4) f(X) - f(-2a) = (X + 2a)²((X - a)² + a²)。 -/
theorem f₄_sub_neg_two_mul (a X : ℝ) :
    f₄ a X - f₄ a (-2 * a) = (X + 2 * a) ^ 2 * ((X - a) ^ 2 + a ^ 2) := by
  unfold f₄
  ring

/-- (4) f(X) - f(a/2) = (X - a/2)²(X - p)(X - q)，p = -(3 - √6)a/2，q = -(3 + √6)a/2。 -/
theorem f₄_sub_half (a X : ℝ) :
    f₄ a X - f₄ a (a / 2) =
      (X - a / 2) ^ 2 * ((X + (3 - √6) / 2 * a) * (X + (3 + √6) / 2 * a)) := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold f₄
  linear_combination (X - a / 2) ^ 2 * a ^ 2 / 4 * h6

/-- (4) X ≧ -a² の範囲で f(X) が最小値をとる X が -a² と，-a² より大きい実数1つであるのは，
a = (3 - √6)/2 のとき。 -/
theorem exists_argmin_eq_pair_iff {a : ℝ} (ha : 0 < a) :
    (∃ t, -a ^ 2 < t ∧ argmin a = {-a ^ 2, t}) ↔ a = (3 - √6) / 2 := by
  have h6 : 0 < √6 := by positivity
  have hmem : a / 2 ∈ Set.Ici (-a ^ 2) := Set.mem_Ici.2 (by linarith [sq_nonneg a])
  constructor
  · rintro ⟨t, ht, hT⟩
    have h₁ : -a ^ 2 ∈ argmin a := hT ▸ (by simp)
    have h₂ : t ∈ argmin a := hT ▸ (by simp)
    have he : f₄ a (-a ^ 2) = f₄ a t := le_antisymm (h₁.2 h₂.1) (h₂.2 h₁.1)
    -- -2a が範囲にあれば最小値をとるのは -2a だけになるから，-2a < -a²
    have hlt : -2 * a < -a ^ 2 := by
      by_contra! h
      have hu {X : ℝ} (hX : X ∈ argmin a) : X = -2 * a := by
        have h₃ : f₄ a X ≤ f₄ a (-2 * a) := hX.2 (Set.mem_Ici.2 h)
        have h₄ : (X + 2 * a) ^ 2 * ((X - a) ^ 2 + a ^ 2) ≤ 0 := by
          rw [← f₄_sub_neg_two_mul]
          linarith
        have h₅ := nonpos_of_mul_nonpos_left h₄ (by positivity)
        linarith [sq_nonpos_iff _ |>.1 h₅]
      linarith [hu h₁, hu h₂]
    -- t は範囲の内部の点で最小値をとるから f'(t) = 0
    have hd : deriv (f₄ a) t = 0 := (h₂.2.isLocalMin (Ici_mem_nhds ht)).deriv_eq_zero
    rw [deriv_f₄] at hd
    have hta : t = a / 2 := by
      have h₃ : t + 2 * a ≠ 0 := by linarith
      have h₄ : t ≠ 0 := by
        rintro rfl
        have h₅ : f₄ a 0 ≤ f₄ a (a / 2) := h₂.2 hmem
        unfold f₄ at h₅
        linarith [pow_pos ha 4]
      have h₅ := (mul_eq_zero.1 hd).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero h₄) h₃)
      linarith
    -- f(-a²) = f(a/2) から a² = (3 ± √6)a/2
    have hf := f₄_sub_half a (-a ^ 2)
    rw [he, hta, sub_self, eq_comm, mul_eq_zero, or_iff_right (by nlinarith), mul_eq_zero] at hf
    have h6' : 1 < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have ha2 : a < 2 := by nlinarith
    rcases hf with h | h
    · have h₃ : a * ((3 - √6) / 2 - a) = 0 := by linear_combination h
      linarith [(mul_eq_zero.1 h₃).resolve_left ha.ne']
    · have h₃ : a * ((3 + √6) / 2 - a) = 0 := by linear_combination h
      linarith [(mul_eq_zero.1 h₃).resolve_left ha.ne']
  · intro h
    -- このとき f(X) - f(a/2) = (X - a/2)²(X + a²)(X + q)，q = (3 + √6)a/2 > a²
    have hf (X : ℝ) : f₄ a X - f₄ a (a / 2) =
        (X - a / 2) ^ 2 * ((X + a ^ 2) * (X + (3 + √6) / 2 * a)) := by
      rw [f₄_sub_half, ← h, sq a]
    have hq {X : ℝ} (hX : -a ^ 2 ≤ X) : 0 < X + (3 + √6) / 2 * a := by
      have : 0 < a * √6 := by positivity
      have : a ^ 2 = (3 - √6) / 2 * a := by rw [← h, sq]
      linarith
    have hmin : IsMinOn (f₄ a) (Set.Ici (-a ^ 2)) (a / 2) := by
      intro X hX
      have h₁ : 0 ≤ X + a ^ 2 := by linarith [Set.mem_Ici.1 hX]
      have h₂ := hq hX
      exact sub_nonneg.1 (hf X ▸ by positivity)
    refine ⟨a / 2, by linarith [sq_nonneg a], ?_⟩
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hX
      have h₁ := hf X
      rw [le_antisymm (hX.2 hmem) (hmin hX.1), sub_self, eq_comm, mul_eq_zero, sq_eq_zero_iff,
        mul_eq_zero, or_iff_left (hq hX.1).ne'] at h₁
      rcases h₁ with h₁ | h₁
      · right; linarith
      · left; linarith
    · rintro (rfl | rfl)
      · have h₁ := hf (-a ^ 2)
        rw [neg_add_cancel, zero_mul, mul_zero, sub_eq_zero] at h₁
        exact ⟨Set.mem_Ici.2 le_rfl, fun X hX ↦ h₁.le.trans (hmin hX)⟩
      · exact ⟨hmem, hmin⟩

/-- (4) 別解（極小の必要条件と因数分解）：f(g(x)) がちょうど3つの x で最小値をとるような a の値は
(3 - √6)/2。f(X) - f(-2a)，f(X) - f(a/2) を因数分解して符号を見るので，増減表は要らない。 -/
theorem part4 (a : ℝ) (ha : 0 < a) : (minimizers a).encard = 3 ↔ a = (3 - √6) / 2 := by
  rw [encard_minimizers_eq_three_iff, exists_argmin_eq_pair_iff ha]

end Alt.MinFactorization

end NyushiMath.Waseda.Y2026.Education.Problem01
