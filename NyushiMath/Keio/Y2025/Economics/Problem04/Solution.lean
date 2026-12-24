module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 経済学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem04/README.md)

自然数 m，n，N は 1 以上の `ℕ` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem04

/-- 曲線 y = -x² を表す関数。 -/
def f (x : ℝ) : ℝ := -x ^ 2

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 点 P は P_m：曲線上の点 (-p, -p²) における接線と直線 y = 2m の交点（ただ1つの共有点）。 -/
def IsP (p : ℝ) (m : ℕ) (P : ℝ × ℝ) : Prop :=
  tangent (-p) ∩ {X | X.2 = 2 * m} = {P}

/-- N は，P_m の x 座標が 1 以下となる自然数 m の最大値。 -/
def IsN (p : ℝ) (N : ℕ) : Prop :=
  IsGreatest {m : ℕ | 1 ≤ m ∧ ∃ P, IsP p m P ∧ P.1 ≤ 1} N

/-- a = 3n log₃ 6 - log₃ 2 + n。 -/
noncomputable def a (n : ℕ) : ℝ := 3 * n * Real.logb 3 6 - Real.logb 3 2 + n

/-- 点 (-p, -p²) における接線の方程式は y = 2px + p²（y' = -2x）。 -/
theorem mem_tangent_iff (p : ℝ) (X : ℝ × ℝ) : X ∈ tangent (-p) ↔ X.2 = 2 * p * X.1 + p ^ 2 := by
  have hd : deriv f (-p) = 2 * p :=
    ((hasDerivAt_pow 2 (-p)).fun_neg.congr_deriv (by ring)).deriv
  have he : 2 * p * (X.1 - -p) + f (-p) = 2 * p * X.1 + p ^ 2 := by
    unfold f
    ring
  rw [tangent, Set.mem_ofPred_eq, hd, he]

/-- 接線 y = 2px + p² と直線 y = 2m の交点は，2m = 2px + p² を解いて ((2m - p²)/(2p), 2m)。 -/
theorem tangent_inter_eq {p : ℝ} (hp : 0 < p) (m : ℕ) :
    tangent (-p) ∩ {X | X.2 = 2 * m} = {((2 * m - p ^ 2) / (2 * p), 2 * (m : ℝ))} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_tangent_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq, eq_div_iff (by positivity : 2 * p ≠ 0)]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨by linarith, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨by linarith, rfl⟩

/-- 交点 P_m は存在する。 -/
theorem exists_isP {p : ℝ} (hp : 0 < p) (m : ℕ) : ∃ P, IsP p m P :=
  ⟨_, tangent_inter_eq hp m⟩

/-- (1) P_m の x 座標は (2m - p²)/(2p)。 -/
theorem part1 {p : ℝ} (hp : 0 < p) {m : ℕ} (_hm : 1 ≤ m) {P : ℝ × ℝ} (hP : IsP p m P) :
    P.1 = (2 * m - p ^ 2) / (2 * p) := by
  rw [IsP, tangent_inter_eq hp m, Set.singleton_eq_singleton_iff] at hP
  rw [← hP]

/-- P_m の x 座標が 1 以下となる条件は m ≦ p²/2 + p。 -/
theorem exists_isP_le_one_iff {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) :
    (∃ P, IsP p m P ∧ P.1 ≤ 1) ↔ (m : ℝ) ≤ p ^ 2 / 2 + p := by
  have hx : (2 * m - p ^ 2) / (2 * p) ≤ 1 ↔ (m : ℝ) ≤ p ^ 2 / 2 + p := by
    rw [div_le_one (by positivity)]
    constructor <;> intro h <;> linarith
  rw [← hx]
  constructor
  · rintro ⟨P, hP, h⟩
    rwa [part1 hp hm hP] at h
  · intro h
    obtain ⟨P, hP⟩ := exists_isP hp m
    exact ⟨P, hP, by rwa [part1 hp hm hP]⟩

/-- m の最大値が N（≧ 1）である条件は N ≦ p²/2 + p < N + 1。 -/
theorem isN_iff {p : ℝ} (hp : 0 < p) (N : ℕ) :
    IsN p N ↔ 1 ≤ N ∧ (N : ℝ) ≤ p ^ 2 / 2 + p ∧ p ^ 2 / 2 + p < N + 1 := by
  constructor
  · rintro ⟨⟨hN, h⟩, hmax⟩
    refine ⟨hN, (exists_isP_le_one_iff hp hN).1 h, ?_⟩
    by_contra! hlt
    have := hmax ⟨by omega, (exists_isP_le_one_iff hp (m := N + 1) (by omega)).2
      (by exact_mod_cast hlt)⟩
    omega
  · rintro ⟨hN, h, hlt⟩
    refine ⟨⟨hN, (exists_isP_le_one_iff hp hN).2 h⟩, fun m ⟨hm, hP⟩ ↦ ?_⟩
    have : (m : ℝ) < N + 1 := ((exists_isP_le_one_iff hp hm).1 hP).trans_lt hlt
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

/-- (2) N = 40 が成り立つ p（p > 0）の範囲は 8 ≤ p < -1 + √83。 -/
theorem part2 (p : ℝ) : (0 < p ∧ IsN p 40) ↔ p ∈ Set.Ico 8 (-1 + √83) := by
  have hsq (hp : 0 < p) : p < -1 + √83 ↔ (p + 1) ^ 2 < 83 := by
    rw [← Real.lt_sqrt (by linarith)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨hp, hN⟩
    obtain ⟨-, h₁, h₂⟩ := (isN_iff hp 40).1 hN
    push_cast at h₁ h₂
    have h₃ : 0 ≤ (p + 10) * (p - 8) := by linarith
    refine ⟨?_, (hsq hp).2 (by linarith)⟩
    linarith [nonneg_of_mul_nonneg_right h₃ (by linarith)]
  · rintro ⟨h₁, h₂⟩
    have hp : 0 < p := by linarith
    have h₃ : 0 ≤ (p + 10) * (p - 8) := mul_nonneg (by linarith) (by linarith)
    have h₄ := (hsq hp).1 h₂
    refine ⟨hp, (isN_iff hp 40).2 ⟨by norm_num, ?_, ?_⟩⟩ <;> push_cast <;> linarith

/-- a = log₃ (2^(3n - 1)・3^(4n))。 -/
theorem a_eq_logb {n : ℕ} (hn : 1 ≤ n) : a n = Real.logb 3 (2 ^ (3 * n - 1) * 3 ^ (4 * n)) := by
  have h6 : Real.logb 3 6 = Real.logb 3 2 + 1 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  rw [a, h6, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- (3) 3^a の素因数分解は 3^a = 2^(3n - 1)・3^(4n)（n ≥ 1 なので 3n - 1 は自然数の引き算でよい）。 -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ a n = ((2 ^ (3 * n - 1) * 3 ^ (4 * n) : ℕ) : ℝ) := by
  rw [a_eq_logb hn, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  push_cast
  rfl

/-- p = 3^a = 2^(3n - 1)・3^(4n) は偶数なので p²/2 + p は自然数であり，
N = p²/2 + p = 2^(6n - 3)・3^(8n) + 2^(3n - 1)・3^(4n)。 -/
theorem isN_rpow_a_iff {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    IsN (3 ^ a n) N ↔
      N = 2 ^ (6 * n - 3) * 3 ^ (8 * n) + 2 ^ (3 * n - 1) * 3 ^ (4 * n) := by
  have hval : ((3 : ℝ) ^ a n) ^ 2 / 2 + 3 ^ a n =
      ((2 ^ (6 * n - 3) * 3 ^ (8 * n) + 2 ^ (3 * n - 1) * 3 ^ (4 * n) : ℕ) : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [part3 hn, show 6 * (k + 1) - 3 = 6 * k + 3 by omega,
      show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
    push_cast
    ring
  have hpos : 1 ≤ 2 ^ (6 * n - 3) * 3 ^ (8 * n) + 2 ^ (3 * n - 1) * 3 ^ (4 * n) :=
    Nat.succ_le_of_lt (by positivity)
  rw [isN_iff (by positivity), hval]
  norm_cast
  omega

/-- p = 3^a のとき，P_m の x 座標が 1 以下となる m の最大値 N は存在する。 -/
theorem exists_isN {n : ℕ} (hn : 1 ≤ n) : ∃ N, IsN (3 ^ a n) N :=
  ⟨_, (isN_rpow_a_iff hn _).2 rfl⟩

/-- 問題文で与えられた不等式 1.58 < log₂ 3 < 1.59（2¹⁵⁸ < 3¹⁰⁰ < 2¹⁵⁹ による）。 -/
theorem logb_two_three_bounds : 1.58 < Real.logb 2 3 ∧ Real.logb 2 3 < 1.59 := by
  have h₁ : Real.logb 2 (2 ^ 158) < Real.logb 2 (3 ^ 100) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h₂ : Real.logb 2 (3 ^ 100) < Real.logb 2 (2 ^ 159) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  simp only [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h₁ h₂
  constructor <;> norm_num at h₁ h₂ ⊢ <;> linarith

/-- 底が 2 の対数をとると，2^k・3^l < 2^M は k + l log₂ 3 < M と同値。 -/
theorem two_pow_mul_three_pow_lt_iff (k l M : ℕ) :
    2 ^ k * 3 ^ l < 2 ^ M ↔ k + l * Real.logb 2 3 < M := by
  have h : Real.logb 2 (2 ^ k * 3 ^ l) = k + l * Real.logb 2 3 := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
  rw [← h, Real.logb_lt_iff_lt_rpow one_lt_two (by positivity), Real.rpow_natCast]
  norm_cast

/-- 必要条件：p²/2 = 2^(6n - 3)・3^(8n) < 2¹⁰⁰⁰ ならば n < 1003/(8・1.58 + 6) = 53.8… より n ≦ 53。 -/
theorem le_of_two_pow_mul_three_pow_lt {n : ℕ} (hn : 1 ≤ n)
    (h : 2 ^ (6 * n - 3) * 3 ^ (8 * n) < 2 ^ 1000) : n ≤ 53 := by
  rw [two_pow_mul_three_pow_lt_iff, Nat.cast_sub (by omega)] at h
  push_cast at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := mul_le_mul_of_nonneg_left logb_two_three_bounds.1.le (by linarith : (0 : ℝ) ≤ 8 * n)
  have : (n : ℝ) < 54 := by linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

/-- n = 53 のとき，p²/2 = 2³¹⁵・3⁴²⁴ < 2⁹⁹⁰，p = 2¹⁵⁸・3²¹² < 2⁴⁹⁶ より N < 2¹⁰⁰⁰。 -/
theorem lt_of_eq_fifty_three : 2 ^ 315 * 3 ^ 424 + 2 ^ 158 * 3 ^ 212 < 2 ^ 1000 := by
  have hL := logb_two_three_bounds.2
  have h₁ : 2 ^ 315 * 3 ^ 424 < 2 ^ 990 :=
    (two_pow_mul_three_pow_lt_iff _ _ _).2 (by push_cast; linarith)
  have h₂ : 2 ^ 158 * 3 ^ 212 < 2 ^ 496 :=
    (two_pow_mul_three_pow_lt_iff _ _ _).2 (by push_cast; linarith)
  calc 2 ^ 315 * 3 ^ 424 + 2 ^ 158 * 3 ^ 212 < 2 ^ 990 + 2 ^ 496 := add_lt_add h₁ h₂
    _ ≤ 2 ^ 999 + 2 ^ 999 := by gcongr <;> norm_num
    _ = 2 ^ 1000 := by rw [← two_mul, ← pow_succ']

/-- (4) p = 3^a のとき，N < 2¹⁰⁰⁰ となる自然数 n の最大値は 53。（問題文の
1.58 < log₂ 3 < 1.59 は正しい不等式なので，仮定にせず証明の中で示す。） -/
theorem part4 : IsGreatest {n : ℕ | 1 ≤ n ∧ ∃ N, IsN (3 ^ a n) N ∧ N < 2 ^ 1000} 53 := by
  constructor
  · exact ⟨by norm_num, _, (isN_rpow_a_iff (by norm_num) _).2 rfl,
      by simpa only [Nat.reduceMul, Nat.reduceSub] using lt_of_eq_fifty_three⟩
  · rintro n ⟨hn, N, hN, hlt⟩
    rw [isN_rpow_a_iff hn] at hN
    exact le_of_two_pow_mul_three_pow_lt hn ((Nat.le_add_right _ _).trans_lt (hN ▸ hlt))

namespace Alt.PowerComparison

/-- 必要条件：n ≧ 54 ならば，3¹² > 2¹⁹ より 3^(8n) ≧ (3¹²)³⁶ > (2¹⁹)³⁶ = 2⁶⁸⁴ なので，
2^(6n - 3)・3^(8n) > 2³²¹・2⁶⁸⁴ > 2¹⁰⁰⁰。 -/
theorem lt_two_pow_mul_three_pow {n : ℕ} (hn : 54 ≤ n) :
    2 ^ 1000 < 2 ^ (6 * n - 3) * 3 ^ (8 * n) := by
  have h : 2 ^ 1005 ≤ 2 ^ (6 * n - 3) * 3 ^ (8 * n) :=
    calc 2 ^ 1005 = 2 ^ 321 * (2 ^ 19) ^ 36 := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ 321 * (3 ^ 12) ^ 36 := by gcongr 2 ^ 321 * ?_ ^ 36; norm_num
      _ = 2 ^ 321 * 3 ^ 432 := by rw [← pow_mul]
      _ ≤ 2 ^ (6 * n - 3) * 3 ^ (8 * n) := by gcongr <;> omega
  exact (pow_lt_pow_right₀ one_lt_two (by norm_num : 1000 < 1005)).trans_le h

/-- n = 53 のとき，3⁵ < 2⁸ より 3²¹² = (3⁵)⁴²・3² < 2³³⁶・2⁴ = 2³⁴⁰ なので，
N = 2³¹⁵・(3²¹²)² + 2¹⁵⁸・3²¹² < 2⁹⁹⁵ + 2⁴⁹⁸ < 2¹⁰⁰⁰。 -/
theorem lt_of_eq_fifty_three : 2 ^ 315 * 3 ^ 424 + 2 ^ 158 * 3 ^ 212 < 2 ^ 1000 := by
  have h : 3 ^ 212 ≤ 2 ^ 340 :=
    calc 3 ^ 212 = (3 ^ 5) ^ 42 * 3 ^ 2 := by rw [← pow_mul, ← pow_add]
      _ ≤ (2 ^ 8) ^ 42 * 2 ^ 4 := by gcongr ?_ ^ 42 * ?_ <;> norm_num
      _ = 2 ^ 340 := by rw [← pow_mul, ← pow_add]
  calc 2 ^ 315 * 3 ^ 424 + 2 ^ 158 * 3 ^ 212
      = 2 ^ 315 * (3 ^ 212) ^ 2 + 2 ^ 158 * 3 ^ 212 := by rw [← pow_mul]
    _ ≤ 2 ^ 315 * (2 ^ 340) ^ 2 + 2 ^ 158 * 2 ^ 340 := by gcongr
    _ = 2 ^ 995 + 2 ^ 498 := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ < 2 ^ 999 + 2 ^ 999 := by gcongr <;> norm_num
    _ = 2 ^ 1000 := by rw [← two_mul, ← pow_succ']

/-- (4) 別解（2 と 3 の累乗の比較）：3¹² > 2¹⁹ と 3⁵ < 2⁸ を使い，対数の近似値を使わずに
N と 2¹⁰⁰⁰ を比べると，n の最大値は 53。 -/
theorem part4 : IsGreatest {n : ℕ | 1 ≤ n ∧ ∃ N, IsN (3 ^ a n) N ∧ N < 2 ^ 1000} 53 := by
  constructor
  · exact ⟨by norm_num, _, (isN_rpow_a_iff (by norm_num) _).2 rfl,
      by simpa only [Nat.reduceMul, Nat.reduceSub] using lt_of_eq_fifty_three⟩
  · rintro n ⟨hn, N, hN, hlt⟩
    rw [isN_rpow_a_iff hn] at hN
    by_contra! h
    exact lt_asymm (lt_two_pow_mul_three_pow h) ((Nat.le_add_right _ _).trans_lt (hN ▸ hlt))

end Alt.PowerComparison

end NyushiMath.Keio.Y2025.Economics.Problem04
