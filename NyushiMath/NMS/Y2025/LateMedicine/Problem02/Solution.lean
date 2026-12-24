module

public import Mathlib
import NyushiMath.Lib.Sum
import NyushiMath.Lib.Volume

/-!
# 日本医科大学 2025年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem02

open Filter MeasureTheory Set Real Topology

/-- 不等式 x² + (y - b)²/a² ≤ 1 により定まる領域（0 < a の範囲でだけ使う）。 -/
def D (a b : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - b) ^ 2 / a ^ 2 ≤ 1}

/-- 領域 D を x 軸の周りに1回転させてできる立体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D a b, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 立体の体積 V(a, b)。 -/
noncomputable def V (a b : ℝ) : ℝ := (volume (solid a b)).toReal

/-- 問2 の W_{n,j}(a) = V(aⁿ⁻¹, 1 + (2j - 1)/2ⁿ⁻¹)（n ≥ 1，j ≥ 1 の範囲でだけ使う）。 -/
noncomputable def W (n j : ℕ) (a : ℝ) : ℝ := V (a ^ (n - 1)) (1 + (2 * j - 1) / 2 ^ (n - 1))

/-- 問2 の Xₙ(a) = ∑_{j=1}^{2ⁿ⁻¹} W_{n,j}(a)（n ≥ 1 の範囲でだけ使う）。 -/
noncomputable def X (n : ℕ) (a : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 (2 ^ (n - 1)), W n j a

/-- 領域 D は，-1 ≤ x ≤ 1 で2曲線 y = b - a√(1 - x²), y = b + a√(1 - x²) の間の部分。 -/
theorem D_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    D a b = {p | p.1 ∈ Icc (-1) 1 ∧
      p.2 ∈ Icc (b - a * √(1 - p.1 ^ 2)) (b + a * √(1 - p.1 ^ 2))} := by
  ext ⟨x, y⟩
  simp only [D, mem_ofPred_eq, mem_Icc]
  rw [← div_pow]
  constructor
  · intro h
    have h₁ : ((y - b) / a) ^ 2 ≤ 1 - x ^ 2 := by linarith
    have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((y - b) / a)]
    obtain ⟨h₂, h₃⟩ := abs_le.1 (Real.abs_le_sqrt h₁)
    rw [le_div_iff₀ ha] at h₂
    rw [div_le_iff₀ ha] at h₃
    exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one x).1 hx), by linarith, by linarith⟩
  · rintro ⟨hx, h₂, h₃⟩
    have hx₁ : 0 ≤ 1 - x ^ 2 := by nlinarith
    have h : |(y - b) / a| ≤ √(1 - x ^ 2) := by
      rw [abs_le, le_div_iff₀ ha, div_le_iff₀ ha]
      constructor <;> linarith
    have := (Real.le_sqrt (abs_nonneg _) hx₁).1 h
    rw [sq_abs] at this
    linarith

/-- 0 < a ≤ b のとき V(a, b) = 2π²ab（問2 の n = 1 では a = 1，b = 2 の場合を使うので，
a < 1 < b よりも広い範囲で示す）。
V = π∫_{-1}^{1} {(b + a√(1 - x²))² - (b - a√(1 - x²))²} dx = 4πab∫_{-1}^{1} √(1 - x²) dx。 -/
theorem V_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : V a b = 2 * π ^ 2 * a * b := by
  have hg₀ : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ b - a * √(1 - x ^ 2) := fun x _ ↦ by
    have : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg x])
    nlinarith
  have hgf : ∀ x ∈ Icc (-1 : ℝ) 1, b - a * √(1 - x ^ 2) ≤ b + a * √(1 - x ^ 2) := fun x _ ↦ by
    have : 0 ≤ a * √(1 - x ^ 2) := by positivity
    linarith
  rw [V, solid, D_eq ha, NyushiMath.solid_of_revolution_Icc_eq_of_nonneg
      (g := fun x ↦ b - a * √(1 - x ^ 2)) (f := fun x ↦ b + a * √(1 - x ^ 2)) hg₀ hgf,
    NyushiMath.volume_solid_of_revolution (by fun_prop) (by fun_prop) (by norm_num) hg₀ hgf]
  have h (x : ℝ) : (b + a * √(1 - x ^ 2)) ^ 2 - (b - a * √(1 - x ^ 2)) ^ 2 =
      4 * a * b * √(1 - x ^ 2) := by ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq]
  ring

/-- 問1 0 < a < 1 < b のとき，V(a, b) = 2π²ab。 -/
theorem part1 {a b : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b) : V a b = 2 * π ^ 2 * a * b :=
  V_eq ha₀ (ha₁.trans hb).le

/-- W_{n,j}(a) = 2π²aⁿ⁻¹{1 + (2j - 1)/2ⁿ⁻¹}。 -/
theorem W_eq {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {n j : ℕ} (hj : 1 ≤ j) :
    W n j a = 2 * π ^ 2 * a ^ (n - 1) * (1 + (2 * j - 1) / 2 ^ (n - 1)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h : (0 : ℝ) ≤ (2 * j - 1) / 2 ^ (n - 1) := div_nonneg (by linarith) (by positivity)
  exact V_eq (by positivity) ((pow_le_one₀ ha₀.le ha₁.le).trans (by linarith))

/-- ∑_{j=1}^{m} {1 + (2j - 1)/m} = 2m。 -/
theorem sum_one_add_div {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (1 + (2 * (j : ℝ) - 1) / m) = 2 * m := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    NyushiMath.sum_Icc_id]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- 問2 0 < a < 1，n ≥ 1 のとき，Xₙ(a) = 4π²(2a)ⁿ⁻¹。 -/
theorem part2 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {n : ℕ} (_hn : 1 ≤ n) :
    X n a = 4 * π ^ 2 * (2 * a) ^ (n - 1) := by
  have hsum := sum_one_add_div (m := 2 ^ (n - 1)) Nat.one_le_two_pow
  push_cast at hsum
  rw [X, Finset.sum_congr rfl fun j hj ↦ W_eq ha₀ ha₁ (Finset.mem_Icc.1 hj).1, ← Finset.mul_sum,
    hsum, mul_pow]
  ring

/-- 部分和：0 < a < 1，a ≠ 1/2 のとき，r = 2a とおくと
∑_{n=1}^{N} nXₙ(a) = 4π²{(1 - r^N)/(1 - r)² - Nr^N/(1 - r)}。 -/
theorem sum_mul_X {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (h : 2 * a ≠ 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, n * X n a =
      4 * π ^ 2 * ((1 - (2 * a) ^ N) / (1 - 2 * a) ^ 2 - N * (2 * a) ^ N / (1 - 2 * a)) := by
  rw [← NyushiMath.sum_range_succ_mul_pow h, Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [part2 ha₀ ha₁ (Nat.le_add_right 1 k), Nat.add_sub_cancel_left]
  push_cast
  ring

/-- 0 < a < 1/2 のとき，∑_{n=1}^∞ nXₙ(a) は 4π²/(1 - 2a)² に収束する（nrⁿ → 0 を使う）。 -/
theorem tendsto_sum_mul_X {a : ℝ} (ha₀ : 0 < a) (ha : a < 1 / 2) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, n * X n a) atTop
      (𝓝 (4 * π ^ 2 / (1 - 2 * a) ^ 2)) := by
  have hr₀ : 0 ≤ 2 * a := by linarith
  have hr₁ : 2 * a < 1 := by linarith
  simp only [sum_mul_X ha₀ (by linarith) hr₁.ne]
  have h := ((((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_sub 1).div_const
    ((1 - 2 * a) ^ 2)).sub ((tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).div_const
      (1 - 2 * a))).const_mul (4 * π ^ 2)
  convert h using 2
  ring

/-- ∑_{n=1}^∞ nXₙ(a) が収束するなら，一般項 nXₙ(a) は 0 に収束するので a < 1/2
（a ≥ 1/2 なら nXₙ(a) ≥ 4π²）。 -/
theorem lt_half_of_tendsto {a S : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (h : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, n * X n a) atTop (𝓝 S)) : a < 1 / 2 := by
  by_contra! ha
  have h₀ := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at h₀
  refine (by positivity : 0 < 4 * π ^ 2).not_ge (ge_of_tendsto' h₀ fun N ↦ ?_)
  simp only [Function.comp_apply]
  rw [Finset.sum_Icc_succ_top (by omega), add_sub_cancel_left, part2 ha₀ ha₁ (by omega),
    Nat.add_sub_cancel]
  have h₁ : 1 ≤ (2 * a) ^ N := one_le_pow₀ (by linarith)
  have h₂ : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 N
  calc 4 * π ^ 2 = 1 * (4 * π ^ 2 * 1) := by ring
    _ ≤ ((N + 1 : ℕ) : ℝ) * (4 * π ^ 2 * (2 * a) ^ N) := by gcongr

/-- 問3 0 < a < 1 のとき，無限級数 ∑_{n=1}^∞ nXₙ(a) が収束するための必要十分条件は 0 < a < 1/2 で，
そのときの和は 4π²/(1 - 2a)²。 -/
theorem part3 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ((∃ S, Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, n * X n a) atTop (𝓝 S)) ↔ a ∈ Ioo 0 (1 / 2)) ∧
      (a ∈ Ioo 0 (1 / 2) → Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, n * X n a) atTop
        (𝓝 (4 * π ^ 2 / (1 - 2 * a) ^ 2))) :=
  ⟨⟨fun ⟨_, h⟩ ↦ ⟨ha₀, lt_half_of_tendsto ha₀ ha₁ h⟩,
    fun h ↦ ⟨_, tendsto_sum_mul_X h.1 h.2⟩⟩, fun h ↦ tendsto_sum_mul_X h.1 h.2⟩

namespace Alt.Shell

/-- 立体は，x 軸からの距離 r = √(y² + z²) が b - a ≤ r ≤ b + a で，
-√(1 - (r - b)²/a²) ≤ x ≤ √(1 - (r - b)²/a²) である点 (x, y, z) 全体。 -/
theorem mem_solid_iff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (q : ℝ × ℝ × ℝ) :
    q ∈ solid a b ↔ √(q.2.1 ^ 2 + q.2.2 ^ 2) ∈ Icc (b - a) (b + a) ∧
      q.1 ∈ Icc (-√(1 - ((√(q.2.1 ^ 2 + q.2.2 ^ 2) - b) / a) ^ 2))
        √(1 - ((√(q.2.1 ^ 2 + q.2.2 ^ 2) - b) / a) ^ 2) := by
  have hD (r : ℝ) : (q.1, r) ∈ D a b ↔ r ∈ Icc (b - a) (b + a) ∧
      q.1 ∈ Icc (-√(1 - ((r - b) / a) ^ 2)) √(1 - ((r - b) / a) ^ 2) := by
    simp only [D, mem_ofPred_eq, mem_Icc]
    rw [← div_pow]
    have hr : (b - a ≤ r ∧ r ≤ b + a) ↔ ((r - b) / a) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le, le_div_iff₀ ha, div_le_iff₀ ha]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hr, ← abs_le]
    constructor
    · intro h
      exact ⟨by nlinarith [sq_nonneg q.1], Real.abs_le_sqrt (by linarith)⟩
    · rintro ⟨h₁, h₂⟩
      have := (Real.le_sqrt (abs_nonneg _) (sub_nonneg.2 h₁)).1 h₂
      rw [sq_abs] at this
      linarith
  rw [← hD, solid, NyushiMath.mem_solid_of_revolution_iff]
  constructor
  · rintro ⟨t, ht, hs⟩
    -- D は x 軸より上（y ≥ b - a ≥ 0）にあるので t ≥ 0
    have ht₀ : 0 ≤ t := (sub_nonneg.2 hab).trans ((hD t).1 ht).1.1
    rwa [hs, Real.sqrt_sq ht₀]
  · exact fun h ↦ ⟨_, h, (Real.sq_sqrt (by positivity)).symm⟩

/-- 体積は 2π∫_{b-a}^{b+a} r·2√(1 - (r - b)²/a²) dr（バウムクーヘン積分）。 -/
theorem V_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    V a b = 2 * π * ∫ r in (b - a)..(b + a), r * (2 * √(1 - ((r - b) / a) ^ 2)) := by
  let f : ℝ → ℝ := fun r ↦ √(1 - ((r - b) / a) ^ 2)
  have hf : Continuous f := by fun_prop
  -- T は立体の x 座標と y 座標を入れ替えた，y 軸のまわりの回転体
  let T : Set (ℝ × ℝ × ℝ) := {q | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc (b - a) (b + a) ∧
    q.2.1 ∈ Icc (-f √(q.1 ^ 2 + q.2.2 ^ 2)) (f √(q.1 ^ 2 + q.2.2 ^ 2))}
  have hT : MeasurableSet T := by
    refine IsClosed.measurableSet (IsClosed.inter (isClosed_Icc.preimage (by fun_prop))
      (IsClosed.inter (isClosed_le ?_ ?_) (isClosed_le ?_ ?_))) <;> fun_prop
  have hS : solid a b = (fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2)) ⁻¹' T :=
    Set.ext fun q ↦ mem_solid_iff ha hab q
  rw [V, hS, NyushiMath.volume_preserving_swap_xy.measure_preimage hT.nullMeasurableSet,
    NyushiMath.volume_shell (f := f) (g := fun r ↦ -f r) hf.continuousOn hf.neg.continuousOn
      (sub_nonneg.2 hab) (by linarith) fun r _ ↦ neg_le_self (Real.sqrt_nonneg _)]
  simp only [f, sub_neg_eq_add, two_mul]

/-- 奇関数の積分：∫_{-1}^{1} t√(1 - t²) dt = 0。 -/
theorem integral_mul_sqrt : ∫ t in (-1 : ℝ)..1, t * √(1 - t ^ 2) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun t : ℝ ↦ t * √(1 - t ^ 2)
  simp only [neg_sq, neg_neg, neg_mul, intervalIntegral.integral_neg] at h
  linarith

/-- r = b + at と置換して
∫_{b-a}^{b+a} r·2√(1 - (r - b)²/a²) dr = 2a∫_{-1}^{1} (b + at)√(1 - t²) dt = πab。 -/
theorem integral_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ r in (b - a)..(b + a), r * (2 * √(1 - ((r - b) / a) ^ 2)) = π * a * b := by
  have h := intervalIntegral.mul_integral_comp_add_mul (a := -1) (b := 1)
    (f := fun r ↦ r * (2 * √(1 - ((r - b) / a) ^ 2))) a b
  have h₁ (t : ℝ) : (b + a * t) * (2 * √(1 - ((b + a * t - b) / a) ^ 2)) =
      2 * b * √(1 - t ^ 2) + 2 * a * (t * √(1 - t ^ 2)) := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha.ne']
    ring
  simp only [h₁] at h
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sqrt_one_sub_sq, integral_mul_sqrt] at h
  rw [show b - a = b + a * -1 by ring, show b + a = b + a * 1 by ring, ← h]
  ring

/-- 問1 別解（バウムクーヘン積分）：0 < a < 1 < b のとき，V(a, b) = 2π²ab。 -/
theorem part1 {a b : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b) : V a b = 2 * π ^ 2 * a * b := by
  rw [V_eq_integral ha₀ (ha₁.trans hb).le, integral_eq ha₀]
  ring

end Alt.Shell

end NyushiMath.NMS.Y2025.LateMedicine.Problem02
