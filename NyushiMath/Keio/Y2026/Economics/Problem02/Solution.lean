module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 慶應義塾大学 2026年度入試 経済学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem02

/-- 数列 {aₙ}，{bₙ} の定義：a₁ = 4，b₁ = 3，
n = 2m - 1 (m = 1, 2, 3, …) のとき a_{n+1} = -(6/5)aₙ - (9/10)bₙ，b_{n+1} = (9/10)aₙ - (6/5)bₙ，
n = 2m (m = 1, 2, 3, …) のとき a_{n+1} = -(3/2)aₙ，b_{n+1} = (3/2)bₙ。 -/
def IsSeq (a b : ℕ → ℝ) : Prop :=
  a 1 = 4 ∧ b 1 = 3 ∧
    (∀ m n : ℕ, 1 ≤ m → n = 2 * m - 1 →
      a (n + 1) = -(6 / 5) * a n - 9 / 10 * b n ∧ b (n + 1) = 9 / 10 * a n - 6 / 5 * b n) ∧
    ∀ m n : ℕ, 1 ≤ m → n = 2 * m →
      a (n + 1) = -(3 / 2) * a n ∧ b (n + 1) = 3 / 2 * b n

/-- 条件を満たす数列が存在する：(aₙ, bₙ) を n の偶奇で場合分けした漸化式で順に定める。 -/
theorem exists_isSeq : ∃ a b, IsSeq a b := by
  -- `p k` は (a_{k+1}, b_{k+1})
  let p : ℕ → ℝ × ℝ := fun k ↦ Nat.rec (4, 3) (fun k q ↦
    if Even k then (-(6 / 5) * q.1 - 9 / 10 * q.2, 9 / 10 * q.1 - 6 / 5 * q.2)
    else (-(3 / 2) * q.1, 3 / 2 * q.2)) k
  have hp (k : ℕ) : p (k + 1) =
      if Even k then (-(6 / 5) * (p k).1 - 9 / 10 * (p k).2, 9 / 10 * (p k).1 - 6 / 5 * (p k).2)
      else (-(3 / 2) * (p k).1, 3 / 2 * (p k).2) := rfl
  refine ⟨fun n ↦ (p (n - 1)).1, fun n ↦ (p (n - 1)).2, rfl, rfl, ?_, ?_⟩
  · rintro m n hm rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h := hp (2 * k)
    rw [ite_eq_left (by simp)] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro m n hm rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h := hp (2 * k + 1)
    rw [ite_eq_right (by simp)] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- cₙ = (4/3)ⁿ⁻¹ aₙ bₙ (n = 1, 2, 3, …)。 -/
noncomputable def c (a b : ℕ → ℝ) (n : ℕ) : ℝ := (4 / 3) ^ (n - 1) * a n * b n

/-- Sₙ = Σ_{i=1}^{n} cᵢ (n = 1, 2, 3, …)。 -/
noncomputable def S (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, c a b i

/-- T_k = Σ_{i=4k-3}^{4k} cᵢ (k = 1, 2, 3, …)。 -/
noncomputable def T (a b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.Icc (4 * k - 3) (4 * k), c a b i

/-- (a₂, b₂) = (-15/2, 0)，(a₃, b₃) = (45/4, 0)。 -/
theorem second_third {a b : ℕ → ℝ} (h : IsSeq a b) :
    (a 2 = -(15 / 2) ∧ b 2 = 0) ∧ a 3 = 45 / 4 ∧ b 3 = 0 := by
  obtain ⟨ha, hb, hodd, heven⟩ := h
  obtain ⟨ha₂, hb₂⟩ := hodd 1 1 le_rfl rfl
  obtain ⟨ha₃, hb₃⟩ := heven 1 2 le_rfl rfl
  norm_num [ha, hb] at ha₂ hb₂
  norm_num [ha₂, hb₂] at ha₃ hb₃
  exact ⟨⟨ha₂, hb₂⟩, ha₃, hb₃⟩

/-- (a₄, b₄) = (-27/2, 81/8)，(a₅, b₅) = (81/4, 243/16)。 -/
theorem fourth_fifth {a b : ℕ → ℝ} (h : IsSeq a b) :
    (a 4 = -(27 / 2) ∧ b 4 = 81 / 8) ∧ a 5 = 81 / 4 ∧ b 5 = 243 / 16 := by
  obtain ⟨-, ha₃, hb₃⟩ := second_third h
  obtain ⟨-, -, hodd, heven⟩ := h
  obtain ⟨ha₄, hb₄⟩ := hodd 2 3 one_le_two rfl
  obtain ⟨ha₅, hb₅⟩ := heven 2 4 one_le_two rfl
  norm_num [ha₃, hb₃] at ha₄ hb₄
  norm_num [ha₄, hb₄] at ha₅ hb₅
  exact ⟨⟨ha₄, hb₄⟩, ha₅, hb₅⟩

/-- (1) (18)(19)/(20) a₂ = -15/2，(21) b₃ = 0。 -/
theorem part1 {a b : ℕ → ℝ} (h : IsSeq a b) : a 2 = -(15 / 2) ∧ b 3 = 0 := by
  exact ⟨(second_third h).1.1, (second_third h).2.2⟩

/-- (2) r = a₅/a₁ とすると，(22)(23)/(24)(25) r = 81/16，(26) b₅/b₁ = 1・r。 -/
theorem part2 {a b : ℕ → ℝ} (h : IsSeq a b) :
    a 5 / a 1 = 81 / 16 ∧ b 5 / b 1 = a 5 / a 1 := by
  obtain ⟨-, ha₅, hb₅⟩ := fourth_fifth h
  rw [ha₅, hb₅, h.1, h.2.1]
  norm_num

/-- n が偶数のとき a_{n+4} = (81/16)aₙ，b_{n+4} = (81/16)bₙ（漸化式を4回使う）。 -/
theorem add_four_of_even {a b : ℕ → ℝ} (h : IsSeq a b) {m : ℕ} (hm : 1 ≤ m) :
    a (2 * m + 4) = 81 / 16 * a (2 * m) ∧ b (2 * m + 4) = 81 / 16 * b (2 * m) := by
  obtain ⟨-, -, hodd, heven⟩ := h
  obtain ⟨ha₁, hb₁⟩ := heven m (2 * m) hm rfl
  obtain ⟨ha₂, hb₂⟩ := hodd (m + 1) (2 * m + 1) (by omega) (by omega)
  obtain ⟨ha₃, hb₃⟩ := heven (m + 1) (2 * m + 2) (by omega) (by ring)
  obtain ⟨ha₄, hb₄⟩ := hodd (m + 2) (2 * m + 3) (by omega) (by omega)
  constructor
  · rw [ha₄, ha₃, hb₃, ha₂, hb₂, ha₁]
    ring
  · rw [hb₄, ha₃, hb₃, ha₂, hb₂, hb₁]
    ring

/-- n = 1, 2, 3, … に対して a_{n+4} = (81/16)aₙ，b_{n+4} = (81/16)bₙ。
n が 3 以上の奇数のときは，1つ前の偶数番目の項の関係を -3/2 倍・3/2 倍する。 -/
theorem add_four {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 4) = 81 / 16 * a n ∧ b (n + 4) = 81 / 16 * b n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact add_four_of_even h (by omega)
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · obtain ⟨-, ha₅, hb₅⟩ := fourth_fifth h
    norm_num [ha₅, hb₅, h.1, h.2.1]
  · obtain ⟨ha, hb⟩ := add_four_of_even h hm
    obtain ⟨-, -, -, heven⟩ := h
    obtain ⟨ha₁, hb₁⟩ := heven m (2 * m) hm rfl
    obtain ⟨ha₅, hb₅⟩ := heven (m + 2) (2 * m + 4) (by omega) (by ring)
    rw [show 2 * m + 1 + 4 = 2 * m + 4 + 1 by ring, ha₅, hb₅, ha, hb, ha₁, hb₁]
    constructor <;> ring

/-- (3) (27)(28) c_{n+4} = 81cₙ (n = 1, 2, 3, …)。 -/
theorem part3 {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) :
    c a b (n + 4) = 81 * c a b n := by
  obtain ⟨ha, hb⟩ := add_four h hn
  rw [c, c, ha, hb, show n + 4 - 1 = n - 1 + 4 by omega, pow_add]
  ring

/-- c₁ = 12，c₂ = c₃ = 0，c₄ = -324。 -/
theorem c_first {a b : ℕ → ℝ} (h : IsSeq a b) :
    c a b 1 = 12 ∧ c a b 2 = 0 ∧ c a b 3 = 0 ∧ c a b 4 = -324 := by
  obtain ⟨⟨-, hb₂⟩, -, hb₃⟩ := second_third h
  obtain ⟨⟨ha₄, hb₄⟩, -⟩ := fourth_fifth h
  norm_num [c, h.1, h.2.1, hb₂, hb₃, ha₄, hb₄]

/-- T_{k+1} = c_{4k+1} + c_{4k+2} + c_{4k+3} + c_{4k+4}。 -/
theorem T_succ (a b : ℕ → ℝ) (k : ℕ) :
    T a b (k + 1) =
      c a b (4 * k + 1) + c a b (4 * k + 2) + c a b (4 * k + 3) + c a b (4 * k + 4) := by
  rw [T, show 4 * (k + 1) - 3 = 4 * k + 1 by omega, show 4 * (k + 1) = 4 * k + 3 + 1 by ring,
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

/-- (4) (29)(30)(31) T₁ = -312，(32)(33) T_{k+1} = 81T_k (k = 1, 2, 3, …)。 -/
theorem part4 {a b : ℕ → ℝ} (h : IsSeq a b) :
    T a b 1 = -312 ∧ ∀ k : ℕ, 1 ≤ k → T a b (k + 1) = 81 * T a b k := by
  constructor
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := c_first h
    rw [T_succ a b 0, h₁, h₂, h₃, h₄]
    norm_num
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [T_succ, T_succ, show 4 * (j + 1) + 1 = 4 * j + 1 + 4 by ring,
      show 4 * (j + 1) + 2 = 4 * j + 2 + 4 by ring, show 4 * (j + 1) + 3 = 4 * j + 3 + 4 by ring,
      show 4 * (j + 1) + 4 = 4 * j + 4 + 4 by ring, part3 h (by omega), part3 h (by omega),
      part3 h (by omega), part3 h (by omega)]
    ring

/-- (5) の問題文が注意する事実：m ≧ 1 に対して S_{4m} = Σ_{k=1}^{m} T_k。 -/
theorem S_four_mul (a b : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    S a b (4 * m) = ∑ k ∈ Finset.Icc 1 m, T a b k := by
  induction m, hm using Nat.le_induction with
  | base => simp [S, T]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, S, S, T,
      show 4 * (m + 1) - 3 = 4 * m + 1 by omega, show 4 * (m + 1) = 4 * m + 3 + 1 by ring]
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 3 + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 2 + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 1 + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ 4 * m + 1 by omega),
      Finset.sum_Icc_succ_top (show 4 * m + 1 ≤ 4 * m + 3 + 1 by omega),
      Finset.sum_Icc_succ_top (show 4 * m + 1 ≤ 4 * m + 2 + 1 by omega),
      Finset.sum_Icc_succ_top (show 4 * m + 1 ≤ 4 * m + 1 + 1 by omega),
      Finset.Icc_self, Finset.sum_singleton]
    ring

/-- {T_k} は初項 -312，公比 81 の等比数列：T_{k+1} = -312・81ᵏ。 -/
theorem T_eq {a b : ℕ → ℝ} (h : IsSeq a b) (k : ℕ) : T a b (k + 1) = -312 * 81 ^ k := by
  rw [NyushiMath.eq_mul_pow_of_succ_of_one_le (part4 h).2 (by omega), (part4 h).1,
    Nat.add_sub_cancel]

/-- 等比数列の和の公式により S_{4m} = (39/10)(1 - 81ᵐ)。 -/
theorem S_four_mul_eq {a b : ℕ → ℝ} (h : IsSeq a b) {m : ℕ} (hm : 1 ≤ m) :
    S a b (4 * m) = 39 / 10 * (1 - 81 ^ m) := by
  calc S a b (4 * m) = ∑ k ∈ Finset.range m, T a b (k + 1) := by
        rw [S_four_mul a b hm, Finset.range_eq_Ico, Finset.sum_Ico_add' (T a b) 0 m 1]
        rfl
    _ = -312 * ((81 ^ m - 1) / (81 - 1)) := by
        rw [Finset.sum_congr rfl fun k _ ↦ T_eq h k, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
    _ = 39 / 10 * (1 - 81 ^ m) := by ring

/-- c_{4k+2} = c_{4k+3} = 0，c_{4k+4} = -324・81ᵏ。 -/
theorem c_four_mul_add {a b : ℕ → ℝ} (h : IsSeq a b) (k : ℕ) :
    c a b (4 * k + 2) = 0 ∧ c a b (4 * k + 3) = 0 ∧ c a b (4 * k + 4) = -324 * 81 ^ k := by
  induction k with
  | zero => simpa using (c_first h).2
  | succ k ih =>
    obtain ⟨h₂, h₃, h₄⟩ := ih
    rw [show 4 * (k + 1) + 2 = 4 * k + 2 + 4 by ring, show 4 * (k + 1) + 3 = 4 * k + 3 + 4 by ring,
      show 4 * (k + 1) + 4 = 4 * k + 4 + 4 by ring, part3 h (by omega), part3 h (by omega),
      part3 h (by omega), h₂, h₃, h₄]
    exact ⟨by ring, by ring, by ring⟩

/-- S_{n+1} = Sₙ + c_{n+1}。 -/
theorem S_succ (a b : ℕ → ℝ) (n : ℕ) : S a b (n + 1) = S a b n + c a b (n + 1) :=
  Finset.sum_Icc_succ_top (by omega) _

/-- (5) (34)(35)/(36)(37) u = 39/10，(38)(39) v = 81 として，m ≧ 1 に対して S_{4m} = u(1 - vᵐ)，
(40)/(41)(42) n = 4m - 3, 4m - 2, 4m - 1 のとき Sₙ = u + (1/10)vᵐ。 -/
theorem part5 {a b : ℕ → ℝ} (h : IsSeq a b) {m : ℕ} (hm : 1 ≤ m) :
    S a b (4 * m) = 39 / 10 * (1 - 81 ^ m) ∧
      ∀ n ∈ ({4 * m - 3, 4 * m - 2, 4 * m - 1} : Set ℕ),
        S a b n = 39 / 10 + 1 / 10 * 81 ^ m := by
  refine ⟨S_four_mul_eq h hm, ?_⟩
  have hS := S_four_mul_eq h hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨h₂, h₃, h₄⟩ := c_four_mul_add h k
  -- S_{4m} から c_{4m}，c_{4m-1}，c_{4m-2} を順に除く
  have hS₃ : S a b (4 * k + 3) = 39 / 10 + 1 / 10 * 81 ^ (k + 1) := by
    rw [show 4 * (k + 1) = 4 * k + 3 + 1 by ring, S_succ, h₄] at hS
    rw [eq_sub_of_add_eq hS]
    ring
  have hS₂ : S a b (4 * k + 2) = 39 / 10 + 1 / 10 * 81 ^ (k + 1) := by
    rw [← hS₃, S_succ a b (4 * k + 2), h₃, add_zero]
  have hS₁ : S a b (4 * k + 1) = 39 / 10 + 1 / 10 * 81 ^ (k + 1) := by
    rw [← hS₂, S_succ a b (4 * k + 1), h₂, add_zero]
  rintro n (rfl | rfl | rfl)
  · exact hS₁
  · exact hS₂
  · exact hS₃

namespace Alt.Complex

open ComplexConjugate

/-- 点 (aₙ, bₙ) を表す複素数 zₙ = aₙ + bₙi。 -/
def z (a b : ℕ → ℝ) (n : ℕ) : ℂ := ⟨a n, b n⟩

/-- 絶対値 3/2 の複素数 w = -6/5 + (9/10)i。 -/
noncomputable def w : ℂ := ⟨-(6 / 5), 9 / 10⟩

/-- w の共役と w の積は |w|² = 9/4。 -/
theorem conj_w_mul_w : conj w * w = 9 / 4 := by
  apply Complex.ext <;> norm_num [w]

/-- n が奇数のとき z_{n+1} = wzₙ（原点を中心とする回転と 3/2 倍の拡大）。 -/
theorem z_succ_of_odd {a b : ℕ → ℝ} (h : IsSeq a b) {m n : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m - 1) :
    z a b (n + 1) = w * z a b n := by
  obtain ⟨ha, hb⟩ := h.2.2.1 m n hm hn
  apply Complex.ext
  · simp only [z, w, Complex.mul_re, ha]
  · simp only [z, w, Complex.mul_im, hb]
    ring

/-- n が偶数のとき z_{n+1} = -(3/2)z̄ₙ（虚軸に関する対称移動と 3/2 倍の拡大）。 -/
theorem z_succ_of_even {a b : ℕ → ℝ} (h : IsSeq a b) {m n : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    z a b (n + 1) = -(3 / 2) * conj (z a b n) := by
  obtain ⟨ha, hb⟩ := h.2.2.2 m n hm hn
  apply Complex.ext <;> norm_num [z, ha, hb]

/-- z_{n+4} = (81/16)zₙ：間に対称移動をはさむので，2回の回転は打ち消しあう。 -/
theorem z_add_four {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) :
    z a b (n + 4) = 81 / 16 * z a b n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [z_succ_of_odd h (m := m + 2) (by omega) (by omega),
      z_succ_of_even h (m := m + 1) (by omega) (by omega),
      z_succ_of_odd h (m := m + 1) (by omega) (by omega),
      z_succ_of_even h (m := m) (by omega) (by omega)]
    simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_conj]
    linear_combination (9 / 4) * z a b (2 * m) * conj_w_mul_w
  · rw [z_succ_of_even h (m := m + 2) (by omega) (by omega),
      z_succ_of_odd h (m := m + 2) (by omega) (by omega),
      z_succ_of_even h (m := m + 1) (by omega) (by omega),
      z_succ_of_odd h (m := m + 1) (by omega) (by omega)]
    simp only [map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_conj]
    linear_combination (9 / 4) * z a b (2 * m + 1) * conj_w_mul_w

/-- z_{n+4} = (81/16)zₙ の実部と虚部を比べて a_{n+4} = (81/16)aₙ，b_{n+4} = (81/16)bₙ。 -/
theorem add_four {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 4) = 81 / 16 * a n ∧ b (n + 4) = 81 / 16 * b n := by
  have hz : z a b (n + 4) = ((81 / 16 : ℝ) : ℂ) * z a b n := by
    rw [z_add_four h hn]
    norm_num
  exact ⟨by simpa [z] using congrArg Complex.re hz, by simpa [z] using congrArg Complex.im hz⟩

/-- (2) 別解（複素数平面）：r = a₅/a₁ とすると，(22)(23)/(24)(25) r = 81/16，(26) b₅/b₁ = 1・r。 -/
theorem part2 {a b : ℕ → ℝ} (h : IsSeq a b) :
    a 5 / a 1 = 81 / 16 ∧ b 5 / b 1 = a 5 / a 1 := by
  obtain ⟨ha, hb⟩ := add_four h le_rfl
  have ha₁ : a 1 ≠ 0 := by norm_num [h.1]
  have hb₁ : b 1 ≠ 0 := by norm_num [h.2.1]
  rw [ha, hb, mul_div_cancel_right₀ _ ha₁, mul_div_cancel_right₀ _ hb₁]
  exact ⟨rfl, rfl⟩

/-- (3) 別解（複素数平面）：(27)(28) c_{n+4} = 81cₙ (n = 1, 2, 3, …)。 -/
theorem part3 {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) :
    c a b (n + 4) = 81 * c a b n := by
  obtain ⟨ha, hb⟩ := add_four h hn
  rw [c, c, ha, hb, show n + 4 - 1 = n - 1 + 4 by omega, pow_add]
  ring

end Alt.Complex

namespace Alt.SumRecurrence

/-- S₁ = S₂ = S₃ = 12，S₄ = -312。 -/
theorem S_first {a b : ℕ → ℝ} (h : IsSeq a b) :
    S a b 1 = 12 ∧ S a b 2 = 12 ∧ S a b 3 = 12 ∧ S a b 4 = -312 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c_first h
  have hS₁ : S a b 1 = 12 := by simp [S, h₁]
  have hS₂ : S a b 2 = 12 := by rw [S_succ, hS₁, h₂, add_zero]
  have hS₃ : S a b 3 = 12 := by rw [S_succ, hS₂, h₃, add_zero]
  exact ⟨hS₁, hS₂, hS₃, by rw [S_succ, hS₃, h₄]; norm_num⟩

/-- 和の漸化式：S_{n+4} = (c₁ + c₂ + c₃ + c₄) + 81(c₁ + … + cₙ) = 81Sₙ - 312。 -/
theorem S_add_four {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) :
    S a b (n + 4) = 81 * S a b n - 312 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨hS₁, -, -, hS₄⟩ := S_first h
    rw [S_succ, hS₄, part3 h le_rfl, (c_first h).1, hS₁]
    norm_num
  | succ n hn ih =>
    rw [show n + 1 + 4 = n + 4 + 1 by ring, S_succ, ih, S_succ,
      show n + 4 + 1 = n + 1 + 4 by ring, part3 h (by omega)]
    ring

/-- 81x - 312 = x の解 39/10 を引くと等比数列になる：S_{n+4k} - 39/10 = 81ᵏ(Sₙ - 39/10)。 -/
theorem S_add_four_mul {a b : ℕ → ℝ} (h : IsSeq a b) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    S a b (n + 4 * k) - 39 / 10 = 81 ^ k * (S a b n - 39 / 10) := by
  have := NyushiMath.eq_of_succ_eq_mul_add (a := fun k ↦ S a b (n + 4 * k)) (p := 81) (q := -312)
    (by norm_num) (fun k ↦ S_add_four h (n := n + 4 * k) (by omega)) k
  norm_num at this
  linear_combination this

/-- (5) 別解（和の漸化式）：(34)(35)/(36)(37) u = 39/10，(38)(39) v = 81 として，m ≧ 1 に対して
S_{4m} = u(1 - vᵐ)，(40)/(41)(42) n = 4m - 3, 4m - 2, 4m - 1 のとき Sₙ = u + (1/10)vᵐ。 -/
theorem part5 {a b : ℕ → ℝ} (h : IsSeq a b) {m : ℕ} (hm : 1 ≤ m) :
    S a b (4 * m) = 39 / 10 * (1 - 81 ^ m) ∧
      ∀ n ∈ ({4 * m - 3, 4 * m - 2, 4 * m - 1} : Set ℕ),
        S a b n = 39 / 10 + 1 / 10 * 81 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hS₁, hS₂, hS₃, hS₄⟩ := S_first h
  constructor
  · have := S_add_four_mul h (n := 4) (by omega) k
    rw [show 4 * (k + 1) = 4 + 4 * k by ring, pow_succ]
    rw [hS₄] at this
    linear_combination this
  · -- S₁ = S₂ = S₃ = 12 なので，3つの場合は同じ計算になる
    have key {j : ℕ} (hj : 1 ≤ j) (hS : S a b j = 12) :
        S a b (j + 4 * k) = 39 / 10 + 1 / 10 * 81 ^ (k + 1) := by
      have := S_add_four_mul h hj k
      rw [hS] at this
      rw [pow_succ]
      linear_combination this
    rintro n (rfl | rfl | rfl)
    · rw [show 4 * (k + 1) - 3 = 1 + 4 * k by omega, key le_rfl hS₁]
    · rw [show 4 * (k + 1) - 2 = 2 + 4 * k by omega, key (by omega) hS₂]
    · rw [show 4 * (k + 1) - 1 = 3 + 4 * k by omega, key (by omega) hS₃]

end Alt.SumRecurrence

end NyushiMath.Keio.Y2026.Economics.Problem02
