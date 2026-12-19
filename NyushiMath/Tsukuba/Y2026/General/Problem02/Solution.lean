module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 筑波大学 2026年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem02

open Real

/-- 数列 {xₙ}，{yₙ} の定義：x₁ = 0，y₁ = 1，x_{n+1} = a xₙ + b yₙ，y_{n+1} = c xₙ + d yₙ
(n = 1, 2, 3, …)。 -/
def Seq (a b c d : ℝ) (x y : ℕ → ℝ) : Prop :=
  x 1 = 0 ∧ y 1 = 1 ∧
    ∀ n ≥ 1, x (n + 1) = a * x n + b * y n ∧ y (n + 1) = c * x n + d * y n

/-- 条件：x₂ = -2 sin θ，y₂ = 2 cos θ，x₃ = -4 sin 2θ，y₃ = 4 cos 2θ。 -/
def Cond (θ : ℝ) (x y : ℕ → ℝ) : Prop :=
  x 2 = -2 * sin θ ∧ y 2 = 2 * cos θ ∧ x 3 = -4 * sin (2 * θ) ∧ y 3 = 4 * cos (2 * θ)

/-- 一般の θ について，a = 2 cos θ，b = -2 sin θ，c = 2 sin θ，d = 2 cos θ，
xₙ = -2ⁿ⁻¹ sin (n - 1)θ，yₙ = 2ⁿ⁻¹ cos (n - 1)θ は漸化式と条件を満たす。 -/
theorem seq_cond_of_formula (θ : ℝ) :
    Seq (2 * cos θ) (-2 * sin θ) (2 * sin θ) (2 * cos θ)
      (fun n ↦ -2 ^ (n - 1) * sin (((n : ℝ) - 1) * θ))
      (fun n ↦ 2 ^ (n - 1) * cos (((n : ℝ) - 1) * θ)) ∧
    Cond θ (fun n ↦ -2 ^ (n - 1) * sin (((n : ℝ) - 1) * θ))
      (fun n ↦ 2 ^ (n - 1) * cos (((n : ℝ) - 1) * θ)) := by
  refine ⟨⟨by simp, by simp, fun n hn ↦ ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hs : sin ((m : ℝ) * θ + θ) = sin (m * θ) * cos θ + cos (m * θ) * sin θ := sin_add _ _
    have hc : cos ((m : ℝ) * θ + θ) = cos (m * θ) * cos θ - sin (m * θ) * sin θ := cos_add _ _
    rw [show ((m : ℝ) + 1) * θ = m * θ + θ by ring, hs, hc, pow_succ]
    constructor <;> ring
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- θ = π/2 のとき，条件を満たす a, b, c, d と数列 {xₙ}，{yₙ} が存在する。 -/
theorem exists_of_eq_pi_div_two :
    ∃ (a b c d : ℝ) (x y : ℕ → ℝ), Seq a b c d x y ∧ Cond (π / 2) x y :=
  ⟨_, _, _, _, _, _, seq_cond_of_formula (π / 2)⟩

/-- 0 < θ < π のとき，条件を満たす a, b, c, d と数列 {xₙ}，{yₙ} が存在する。 -/
theorem exists_of_mem_Ioo {θ : ℝ} (_hθ : θ ∈ Set.Ioo 0 π) :
    ∃ (a b c d : ℝ) (x y : ℕ → ℝ), Seq a b c d x y ∧ Cond θ x y :=
  ⟨_, _, _, _, _, _, seq_cond_of_formula θ⟩

/-- 漸化式の n = 1, 2 の場合に条件を代入すると，-2 sin θ = b，2 cos θ = d，
-4 sin 2θ = -2a sin θ + 2b cos θ，4 cos 2θ = -2c sin θ + 2d cos θ。 -/
theorem eqs_of_seq_cond {θ a b c d : ℝ} {x y : ℕ → ℝ} (hs : Seq a b c d x y)
    (hc : Cond θ x y) :
    -2 * sin θ = b ∧ 2 * cos θ = d ∧
      -4 * sin (2 * θ) = a * (-2 * sin θ) + b * (2 * cos θ) ∧
      4 * cos (2 * θ) = c * (-2 * sin θ) + d * (2 * cos θ) := by
  obtain ⟨hx1, hy1, hrec⟩ := hs
  obtain ⟨hx2, hy2, hx3, hy3⟩ := hc
  obtain ⟨h1x, h1y⟩ := hrec 1 le_rfl
  obtain ⟨h2x, h2y⟩ := hrec 2 (by norm_num)
  norm_num at h1x h1y h2x h2y
  rw [hx1, hy1] at h1x h1y
  rw [h2x, hx2, hy2] at hx3
  rw [h2y, hx2, hy2] at hy3
  refine ⟨?_, ?_, hx3.symm, hy3.symm⟩
  · rw [← hx2, h1x]; ring
  · rw [← hy2, h1y]; ring

/-- (1) θ = π/2 のとき，a = 0，b = -2，c = 2，d = 0。 -/
theorem part1 {a b c d : ℝ} {x y : ℕ → ℝ} (hs : Seq a b c d x y) (hc : Cond (π / 2) x y) :
    a = 0 ∧ b = -2 ∧ c = 2 ∧ d = 0 := by
  obtain ⟨hb, hd, h3, h4⟩ := eqs_of_seq_cond hs hc
  rw [show 2 * (π / 2) = π by ring, sin_pi, cos_pi, sin_pi_div_two, cos_pi_div_two] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- (2) 0 < θ < π のとき，a = 2 cos θ，b = -2 sin θ，c = 2 sin θ，d = 2 cos θ。 -/
theorem part2 {θ a b c d : ℝ} {x y : ℕ → ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hs : Seq a b c d x y)
    (hc : Cond θ x y) :
    a = 2 * cos θ ∧ b = -2 * sin θ ∧ c = 2 * sin θ ∧ d = 2 * cos θ := by
  obtain ⟨hb, hd, h3, h4⟩ := eqs_of_seq_cond hs hc
  -- 0 < θ < π より sin θ ≠ 0
  have hsin : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [sin_two_mul, ← hb] at h3
  rw [cos_two_mul, ← hd] at h4
  -- ③：2 sin θ (2 cos θ - a) = 0，④：2 sin θ (2 sin θ - c) = 0
  have ha : 2 * sin θ * (2 * cos θ - a) = 0 := by linear_combination -h3
  have hc' : 2 * sin θ * (2 * sin θ - c) = 0 := by
    linear_combination -h4 + 4 * sin_sq_add_cos_sq θ
  have h2 : (2 : ℝ) * sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
  refine ⟨?_, hb.symm, ?_, hd.symm⟩
  · linarith [(mul_eq_zero.1 ha).resolve_left h2]
  · linarith [(mul_eq_zero.1 hc').resolve_left h2]

/-- (3) 0 < θ < π のとき，一般項は xₙ = -2ⁿ⁻¹ sin (n - 1)θ，yₙ = 2ⁿ⁻¹ cos (n - 1)θ
(n = 1, 2, 3, …)。 -/
theorem part3 {θ a b c d : ℝ} {x y : ℕ → ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hs : Seq a b c d x y)
    (hc : Cond θ x y) :
    ∀ n ≥ 1, x n = -2 ^ (n - 1) * sin (((n : ℝ) - 1) * θ) ∧
      y n = 2 ^ (n - 1) * cos (((n : ℝ) - 1) * θ) := by
  obtain ⟨ha, hb, hc', hd⟩ := part2 hθ hs hc
  obtain ⟨hx1, hy1, hrec⟩ := hs
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [hx1, hy1]
  | succ k hk ih =>
    -- n = k で成り立てば，加法定理より n = k + 1 でも成り立つ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨hxk, hyk⟩ := ih
    obtain ⟨hx, hy⟩ := hrec (m + 1) hk
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hxk hyk ⊢
    rw [hx, hy, hxk, hyk, ha, hb, hc', hd, show ((m : ℝ) + 1) * θ = m * θ + θ by ring, sin_add,
      cos_add, pow_succ]
    constructor <;> ring

/-- xₙ = -2ⁿ⁻¹ sin (n - 1)θ = 256，yₙ = 2ⁿ⁻¹ cos (n - 1)θ = 0 ならば，cos (n - 1)θ = 0 より
sin (n - 1)θ = ±1 なので 2ⁿ⁻¹ = 2⁸，すなわち n = 9 で，sin 8θ = -1。 -/
theorem eq_nine_of {n : ℕ} {θ : ℝ} (hn : 1 ≤ n)
    (hx : -2 ^ (n - 1) * sin (((n : ℝ) - 1) * θ) = 256)
    (hy : 2 ^ (n - 1) * cos (((n : ℝ) - 1) * θ) = 0) :
    n = 9 ∧ sin (8 * θ) = -1 := by
  have hpos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hcos : cos (((n : ℝ) - 1) * θ) = 0 := (mul_eq_zero.1 hy).resolve_left hpos.ne'
  -- sin² = 1 なので (2ⁿ⁻¹)² = 256²
  have hsq : sin (((n : ℝ) - 1) * θ) ^ 2 = 1 := by
    nlinarith [sin_sq_add_cos_sq (((n : ℝ) - 1) * θ)]
  have h2 : ((2 : ℝ) ^ (n - 1)) ^ 2 = (2 ^ 8) ^ 2 := by
    have : (-2 ^ (n - 1) * sin (((n : ℝ) - 1) * θ)) ^ 2 = 256 ^ 2 := by rw [hx]
    rw [mul_pow, hsq, neg_sq, mul_one] at this
    rw [this]
    norm_num
  have h3 : (2 : ℝ) ^ (n - 1) = 2 ^ 8 :=
    (pow_left_inj₀ hpos.le (by norm_num) two_ne_zero).1 h2
  have h4 : n - 1 = 8 := pow_right_injective₀ (by norm_num) (by norm_num) h3
  have hn9 : n = 9 := by omega
  subst hn9
  norm_num at hx
  refine ⟨rfl, by linarith⟩

/-- 0 < θ < π のとき，sin 8θ = -1 となるのは 8θ = 3π/2 + 2mπ（m は整数），
すなわち θ = 3π/16，7π/16，11π/16，15π/16 のとき。 -/
theorem sin_eight_mul_eq_neg_one_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    sin (8 * θ) = -1 ↔
      θ = 3 * π / 16 ∨ θ = 7 * π / 16 ∨ θ = 11 * π / 16 ∨ θ = 15 * π / 16 := by
  -- sin 8θ = -1 は cos (8θ + π/2) = 1 と同じ
  rw [← neg_eq_iff_eq_neg, ← cos_add_pi_div_two, cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    -- θ = (4k - 1)π/16 で，0 < θ < π より 1 ≤ k ≤ 4
    have hθk : θ = (4 * k - 1) * π / 16 := by linarith
    obtain ⟨h0, hπ⟩ := hθ
    rw [hθk] at h0 hπ
    have hk1 : (1 : ℤ) ≤ k := by
      have : (0 : ℝ) < 4 * k - 1 := by
        rcases lt_or_ge 0 (4 * (k : ℝ) - 1) with h | h
        · exact h
        · nlinarith [pi_pos]
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    have hk4 : k ≤ 4 := by
      have : 4 * (k : ℝ) - 1 < 16 := by
        rcases lt_or_ge (4 * (k : ℝ) - 1) 16 with h | h
        · exact h
        · nlinarith [pi_pos]
      have : (k : ℝ) < 5 := by linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    interval_cases k <;> norm_num at hθk <;> rw [hθk] <;> norm_num [mul_div_assoc]
  · rintro (h | h | h | h) <;> subst h
    · exact ⟨1, by ring⟩
    · exact ⟨2, by ring⟩
    · exact ⟨3, by ring⟩
    · exact ⟨4, by ring⟩

/-- (4) の対象：0 < θ < π で，条件を満たす a, b, c, d と数列 {xₙ}，{yₙ} について
xₙ = 256，yₙ = 0 となる自然数 n と θ の組 (n, θ) 全体。 -/
def pairs : Set (ℕ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.2 ∈ Set.Ioo 0 π ∧
    ∃ (a b c d : ℝ) (x y : ℕ → ℝ), Seq a b c d x y ∧ Cond p.2 x y ∧
      x p.1 = 256 ∧ y p.1 = 0}

/-- (4) xₙ = 256，yₙ = 0 を満たす組は (n, θ) = (9, 3π/16)，(9, 7π/16)，(9, 11π/16)，
(9, 15π/16)。 -/
theorem part4 :
    pairs = {(9, 3 * π / 16), (9, 7 * π / 16), (9, 11 * π / 16), (9, 15 * π / 16)} := by
  ext ⟨n, θ⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hn, hθ, a, b, c, d, x, y, hs, hc, hx, hy⟩
    -- (3) の一般項を代入する
    obtain ⟨hxn, hyn⟩ := part3 hθ hs hc n hn
    obtain ⟨rfl, h8⟩ := eq_nine_of hn (hxn ▸ hx) (hyn ▸ hy)
    have := (sin_eight_mul_eq_neg_one_iff hθ).1 h8
    tauto
  · intro h
    have hn : n = 9 := by rcases h with h | h | h | h <;> exact h.1
    have hθ' : θ = 3 * π / 16 ∨ θ = 7 * π / 16 ∨ θ = 11 * π / 16 ∨ θ = 15 * π / 16 := by
      rcases h with h | h | h | h <;> simp [h.2]
    subst hn
    have hθ : θ ∈ Set.Ioo 0 π := by
      rcases hθ' with h | h | h | h <;> subst h <;> constructor <;> linarith [pi_pos]
    have h8 := (sin_eight_mul_eq_neg_one_iff hθ).2 hθ'
    have hc8 : cos (8 * θ) = 0 := by
      have := sin_sq_add_cos_sq (8 * θ)
      rw [h8] at this
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
    obtain ⟨a, b, c, d, x, y, hs, hc⟩ := exists_of_mem_Ioo hθ
    obtain ⟨hx, hy⟩ := part3 hθ hs hc 9 (by norm_num)
    refine ⟨by norm_num, hθ, a, b, c, d, x, y, hs, hc, ?_, ?_⟩
    · rw [hx]; norm_num [h8]
    · rw [hy]; norm_num [hc8]

namespace Alt.Complex

open _root_.Complex (I I_sq ofReal_cos ofReal_sin ofReal_natCast ofReal_mul ofReal_add
  ofReal_neg ofReal_ofNat ofReal_one ofReal_zero ofReal_pow)

/-- 複素数 wₙ = yₙ - i xₙ とおくと，(2) の a, b, c, d のもとで w_{n+1} = 2(cos θ + i sin θ) wₙ。 -/
theorem w_succ {θ : ℝ} {x y : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hs : Seq (2 * cos θ) (-2 * sin θ) (2 * sin θ) (2 * cos θ) x y) :
    (y (n + 1) : ℂ) - x (n + 1) * I = 2 * (cos θ + sin θ * I) * (y n - x n * I) := by
  obtain ⟨hx, hy⟩ := hs.2.2 n hn
  rw [hx, hy]
  simp only [ofReal_add, ofReal_mul, ofReal_neg, ofReal_ofNat]
  linear_combination (2 * (sin θ : ℂ) * x n) * I_sq

/-- (3) 別解（複素数平面）：wₙ = yₙ - i xₙ は公比 2(cos θ + i sin θ) の等比数列なので，
ド・モアブルの定理より wₙ = 2ⁿ⁻¹(cos (n - 1)θ + i sin (n - 1)θ)。実部・虚部を比べて
xₙ = -2ⁿ⁻¹ sin (n - 1)θ，yₙ = 2ⁿ⁻¹ cos (n - 1)θ (n = 1, 2, 3, …)。 -/
theorem part3 {θ a b c d : ℝ} {x y : ℕ → ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hs : Seq a b c d x y)
    (hc : Cond θ x y) :
    ∀ n ≥ 1, x n = -2 ^ (n - 1) * sin (((n : ℝ) - 1) * θ) ∧
      y n = 2 ^ (n - 1) * cos (((n : ℝ) - 1) * θ) := by
  obtain ⟨ha, hb, hc', hd⟩ := Problem02.part2 hθ hs hc
  subst ha hb hc' hd
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- 等比数列 wₙ = w₁ (2(cos θ + i sin θ))ⁿ⁻¹，w₁ = 1
  have hw := NyushiMath.eq_mul_pow_of_succ
    (a := fun m ↦ (y (m + 1) : ℂ) - x (m + 1) * I) (r := 2 * (cos θ + sin θ * I))
    (fun m ↦ w_succ (Nat.le_add_left 1 m) hs) m
  simp only [zero_add, hs.1, hs.2.1, ofReal_one, ofReal_zero, zero_mul, sub_zero, one_mul] at hw
  -- ド・モアブルの定理
  rw [mul_pow, ofReal_cos, ofReal_sin, _root_.Complex.cos_add_sin_I,
    ← _root_.Complex.exp_natCast_mul, ← ofReal_natCast, ← mul_assoc, ← ofReal_mul,
    _root_.Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at hw
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [show (2 : ℂ) ^ m = ((2 ^ m : ℝ) : ℂ) by rw [ofReal_pow, ofReal_ofNat]] at hw
  -- 実部・虚部を比べる
  simp only [_root_.Complex.ext_iff, _root_.Complex.sub_re, _root_.Complex.sub_im,
    _root_.Complex.mul_re, _root_.Complex.mul_im, _root_.Complex.add_re, _root_.Complex.add_im,
    _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, _root_.Complex.I_re,
    _root_.Complex.I_im] at hw
  constructor <;> linarith [hw.1, hw.2]

end Alt.Complex

end NyushiMath.Tsukuba.Y2026.General.Problem02
