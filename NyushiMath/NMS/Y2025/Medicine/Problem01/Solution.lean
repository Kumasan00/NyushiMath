module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.ComplexPlane

/-!
# 日本医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem01/README.md)

さいころを n 回投げた結果を目の列 `ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果で，
出た目は `ω i + 1`）。6ⁿ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem01

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 規則：4 以下の目が出たら現在の点に対応する複素数 w に √2 i を掛け，5 または 6 の目が出たら
1 + i で割る。 -/
noncomputable def move (d : Fin 6) (w : ℂ) : ℂ :=
  if face d ≤ 4 then w * (√2 * Complex.I) else w / (1 + Complex.I)

/-- さいころを n 回投げた目の列が ω のときの点 z：z_0 = 1 から出発し，n - 1 回目までの目
（`Fin.init ω`）で決まる点を，n 回目の目（`ω (Fin.last _)`）に応じて規則に従って動かす。 -/
noncomputable def z : {n : ℕ} → (Fin n → Fin 6) → ℂ
  | 0, _ => 1
  | n + 1, ω => move (ω (Fin.last n)) (z (Fin.init ω))

/-- 目の列 ω で，4 以下の目が出た回数。 -/
def count {n : ℕ} (ω : Fin n → Fin 6) : ℕ := #{i | face (ω i) ≤ 4}

/-- 確率 P_{n,k}：さいころを n 回投げた 6ⁿ 通りの目の列（どれも同様に確からしい）のうち，4 以下の
目が k 回出るものの割合。 -/
def P (n k : ℕ) : ℚ := #{ω : Fin n → Fin 6 | count ω = k} / 6 ^ n

/-- z_{n,k} = w：さいころを n 回投げて 4 以下の目が k 回出る場合の点 z に対応する複素数が（目の出る
順によらず）w である。そのような目の列 ω 全体での z の値の集合が {w} であることで表す。 -/
def IsZ (n k : ℕ) (w : ℂ) : Prop := z '' {ω : Fin n → Fin 6 | count ω = k} = {w}

/-- 問2 の対象：確率 P_{n,k}（k = 0，1，…，n）が最大値をとる k 全体。 -/
def maxPoints (n : ℕ) : Set ℕ := {k ∈ Set.Iic n | IsMaxOn (P n) (Set.Iic n) k}

/-- 問3 の対象：複素数 z_{n,k} が純虚数（実部が 0 で虚部が 0 でない）となる k（k = 0，1，…，n）
全体。 -/
def imaginaryPoints (n : ℕ) : Set ℕ := {k ∈ Set.Iic n | ∃ w, IsZ n k w ∧ w.re = 0 ∧ w.im ≠ 0}

/-- 6 つの目のうち 4 以下の目は 4 つ，5 または 6 の目は 2 つなので，4 以下の目がちょうど k 回出る目の列は
ₙCₖ 4ᵏ 2ⁿ⁻ᵏ 通り。 -/
theorem card_count_eq (n k : ℕ) :
    #{ω : Fin n → Fin 6 | count ω = k} = n.choose k * 4 ^ k * 2 ^ (n - k) :=
  NyushiMath.card_card_filter_eq (fun d : Fin 6 ↦ face d ≤ 4) k

/-- 問1 の確率：P_{n,k} = ₙCₖ (4/6)ᵏ (2/6)ⁿ⁻ᵏ = ₙCₖ 2ᵏ/3ⁿ。 -/
theorem P_eq {n k : ℕ} (hk : k ≤ n) : P n k = n.choose k * (2 ^ k / 3 ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h4 : (4 : ℚ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h6 : (6 : ℚ) ^ (k + m) = 2 ^ k * 2 ^ m * 3 ^ (k + m) := by
    rw [← pow_add, ← mul_pow]; norm_num
  rw [P, card_count_eq, Nat.add_sub_cancel_left, h6]
  push_cast
  rw [h4]
  field_simp

/-- n + 1 回の目の列で 4 以下の目が出る回数は，n 回目までの回数に，最後の目が 4 以下なら 1 を足した
もの。 -/
theorem count_succ {n : ℕ} (ω : Fin (n + 1) → Fin 6) :
    count ω = count (Fin.init ω) + if face (ω (Fin.last n)) ≤ 4 then 1 else 0 := by
  rw [count, count, card_filter, card_filter, Fin.sum_univ_castSucc]
  rfl

/-- 4 以下の目が出る回数は n 以下。 -/
theorem count_le {n : ℕ} (ω : Fin n → Fin 6) : count ω ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

/-- 1 + i ≠ 0。 -/
theorem one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.re h

/-- 4 以下の目が k 回，5 または 6 の目が n - k 回出たときの点は，目の出る順によらず
z = (√2 i)ᵏ/(1 + i)ⁿ⁻ᵏ。 -/
theorem z_eq {n : ℕ} (ω : Fin n → Fin 6) :
    z ω = (√2 * Complex.I) ^ count ω / (1 + Complex.I) ^ (n - count ω) := by
  induction n with
  | zero => simp [z, count]
  | succ n ih =>
    have h1 := one_add_I_ne_zero
    have hle := count_le (Fin.init ω)
    rw [z, move, ih, count_succ]
    split_ifs
    · rw [Nat.add_sub_add_right, pow_succ]
      ring
    · rw [add_zero, Nat.sub_add_comm hle, pow_succ, div_div]

/-- √2 i と 1 + i を極形式で表して計算する：
(√2 i)ᵏ/(1 + i)ⁿ⁻ᵏ = 2^((2k - n)/2) {cos((3k - n)π/4) + i sin((3k - n)π/4)}。 -/
theorem pow_div_pow_eq_polar {n k : ℕ} (hk : k ≤ n) :
    (√2 * Complex.I) ^ k / (1 + Complex.I) ^ (n - k) =
      ((2 : ℝ) ^ ((2 * k - n) / 2 : ℝ) : ℝ) *
        (Real.cos ((3 * k - n) / 4 * Real.pi) +
          Complex.I * Real.sin ((3 * k - n) / 4 * Real.pi)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- √2 i は絶対値 √2，偏角 π/2，1 + i は絶対値 √2，偏角 π/4
  have h₁ : (√2 * Complex.I : ℂ) =
      (√2 : ℝ) * (Real.cos (Real.pi / 2) + Real.sin (Real.pi / 2) * Complex.I) := by simp
  have hs : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (zero_le_two (α := ℝ))
  have h₂ : (1 + Complex.I : ℂ) =
      (√2 : ℝ) * (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4) * Complex.I) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    linear_combination (-(1 + Complex.I) / 2) * hs
  -- 絶対値は √2ᵏ = 2^((2k - n)/2) √2ⁿ⁻ᵏ
  have hr : (√2 : ℝ) ^ k =
      (2 : ℝ) ^ ((2 * k - (k + m : ℕ)) / 2 : ℝ) * (√2 : ℝ) ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast zero_le_two,
      ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  -- 偏角は kπ/2 = (3k - n)π/4 + (n - k)π/4
  have hθ : (k * (Real.pi / 2) : ℝ) =
      (3 * k - (k + m : ℕ)) / 4 * Real.pi + m * (Real.pi / 4) := by
    push_cast
    ring
  rw [Nat.add_sub_cancel_left, div_eq_iff (pow_ne_zero _ one_add_I_ne_zero), h₁, h₂,
    NyushiMath.polar_pow, NyushiMath.polar_pow, hr, hθ, Real.cos_add, Real.sin_add]
  generalize (2 : ℝ) ^ ((2 * k - (k + m : ℕ)) / 2 : ℝ) = r
  push_cast
  linear_combination -(r : ℂ) * (√2 : ℂ) ^ m *
    Complex.sin ((3 * k - (k + m)) / 4 * Real.pi) * Complex.sin (m * (Real.pi / 4)) *
    Complex.I_sq

/-- 問1 の複素数：z_{n,k} = 2^((2k - n)/2) {cos((3k - n)π/4) + i sin((3k - n)π/4)}。 -/
theorem isZ_polar {n k : ℕ} (hk : k ≤ n) :
    IsZ n k (((2 : ℝ) ^ ((2 * k - n) / 2 : ℝ) : ℝ) *
      (Real.cos ((3 * k - n) / 4 * Real.pi) +
        Complex.I * Real.sin ((3 * k - n) / 4 * Real.pi))) := by
  -- 4 以下の目が k 回出る目の列は存在する
  have hne : {ω : Fin n → Fin 6 | count ω = k}.Nonempty := by
    have hpos : 0 < #{ω : Fin n → Fin 6 | count ω = k} := by
      rw [card_count_eq]
      have := Nat.choose_pos hk
      positivity
    obtain ⟨ω, hω⟩ := card_pos.1 hpos
    exact ⟨ω, (mem_filter.1 hω).2⟩
  refine (Set.eq_singleton_iff_nonempty_unique_mem).2 ⟨hne.image z, ?_⟩
  rintro _ ⟨ω, rfl, rfl⟩
  rw [z_eq, pow_div_pow_eq_polar hk]

/-- 問1 (ア) 2，(イ) 3：P_{n,k} = ₙCₖ 2ᵏ/3ⁿ，(ウ) 2，(エ) 2，(オ) 2，(カ) 3，(キ) 4：
z_{n,k} = 2^((2k - n)/2) {cos((3k - n)π/4) + i sin((3k - n)π/4)}。 -/
theorem part1 {n k : ℕ} (_hn : 1 ≤ n) (hk : k ≤ n) :
    P n k = n.choose k * (2 ^ k / 3 ^ n) ∧
      IsZ n k (((2 : ℝ) ^ ((2 * k - n) / 2 : ℝ) : ℝ) *
        (Real.cos ((3 * k - n) / 4 * Real.pi) +
          Complex.I * Real.sin ((3 * k - n) / 4 * Real.pi))) := by
  exact ⟨P_eq hk, isZ_polar hk⟩

/-- 隣り合う確率の比：P_{n,k+1}/P_{n,k} = 2(n - k)/(k + 1)。 -/
theorem P_succ_mul {n k : ℕ} (hk : k < n) :
    P n (k + 1) * (k + 1) = P n k * (2 * (n - k)) := by
  have h : (n.choose (k + 1) * (k + 1) : ℚ) = n.choose k * (n - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [P_eq hk, P_eq hk.le, pow_succ]
  linear_combination (2 ^ k * 2 / 3 ^ n : ℚ) * h

/-- k ≤ n のとき P_{n,k} > 0。 -/
theorem P_pos {n k : ℕ} (hk : k ≤ n) : 0 < P n k := by
  have := Nat.choose_pos hk
  rw [P_eq hk]
  positivity

/-- P_{2025,k+1} > P_{2025,k} となるのは 2(2025 - k) > k + 1，つまり k ≤ 1349 のときなので，
P_{2025,k} は k ≤ 1350 で増加する。 -/
theorem strictMonoOn_P : StrictMonoOn (P 2025) (Set.Iic 1350) := by
  refine strictMonoOn_of_lt_succ Set.ordConnected_Iic fun k _ _ hk ↦ ?_
  rw [Order.succ_eq_add_one, Set.mem_Iic] at hk
  rw [Order.succ_eq_add_one]
  have h := P_succ_mul (n := 2025) (k := k) (by omega)
  have hk' : (k : ℚ) + 1 ≤ 1350 := by exact_mod_cast hk
  have hp := P_pos (n := 2025) (k := k) (by omega)
  refine lt_of_mul_lt_mul_right (a := (k + 1 : ℚ)) ?_ (by positivity)
  rw [h]
  refine mul_lt_mul_of_pos_left ?_ hp
  push_cast
  linarith

/-- k ≥ 1350 では 2(2025 - k) < k + 1 なので，P_{2025,k} は 1350 ≤ k ≤ 2025 で減少する。 -/
theorem strictAntiOn_P : StrictAntiOn (P 2025) (Set.Icc 1350 2025) := by
  refine strictAntiOn_of_succ_lt Set.ordConnected_Icc fun k _ hk hk₁ ↦ ?_
  rw [Order.succ_eq_add_one] at hk₁ ⊢
  have h := P_succ_mul (n := 2025) (k := k) hk₁.2
  have hk' : (1350 : ℚ) ≤ k := by exact_mod_cast hk.1
  have hp := P_pos (n := 2025) (k := k) hk.2
  refine lt_of_mul_lt_mul_right (a := (k + 1 : ℚ)) ?_ (by positivity)
  rw [h]
  refine mul_lt_mul_of_pos_left ?_ hp
  push_cast
  linarith

/-- k ≤ 2025，k ≠ 1350 なら P_{2025,k} < P_{2025,1350}。 -/
theorem P_lt {k : ℕ} (hk : k ≤ 2025) (hne : k ≠ 1350) : P 2025 k < P 2025 1350 := by
  rcases hne.lt_or_gt with h | h
  · exact strictMonoOn_P h.le (Set.mem_Iic.2 le_rfl) h
  · exact strictAntiOn_P ⟨le_rfl, by norm_num⟩ ⟨h.le, hk⟩ h

/-- 問2 (ク) 確率 P_{2025,k} が最大値をとるのは k = 1350 のとき（だけ）。 -/
theorem part2 : maxPoints 2025 = {1350} := by
  ext k
  simp only [maxPoints, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk, hmax⟩
    by_contra hne
    exact (P_lt hk hne).not_ge (hmax (Set.mem_Iic.2 (by norm_num)))
  · rintro rfl
    refine ⟨by norm_num, fun j hj ↦ ?_⟩
    rcases eq_or_ne j 1350 with rfl | hne
    · exact le_rfl (a := P 2025 1350)
    · exact (P_lt hj hne).le

/-- z_{n,k} が純虚数となるのは cos((3k - n)π/4) = 0 のとき（絶対値は正で，このとき sin は 0 でない）。 -/
theorem exists_isZ_imaginary_iff {n k : ℕ} (hk : k ≤ n) :
    (∃ w, IsZ n k w ∧ w.re = 0 ∧ w.im ≠ 0) ↔ Real.cos ((3 * k - n) / 4 * Real.pi) = 0 := by
  have hr : (0 : ℝ) < 2 ^ ((2 * k - n) / 2 : ℝ) := by positivity
  have hz := isZ_polar hk
  set r : ℝ := 2 ^ ((2 * k - n) / 2 : ℝ)
  set θ : ℝ := (3 * k - n) / 4 * Real.pi
  have hre : ((r : ℂ) * (Real.cos θ + Complex.I * Real.sin θ)).re = r * Real.cos θ := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : ((r : ℂ) * (Real.cos θ + Complex.I * Real.sin θ)).im = r * Real.sin θ := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  constructor
  · rintro ⟨w, hw, hw₀, -⟩
    obtain rfl := Set.singleton_injective (hw.symm.trans hz)
    rw [hre] at hw₀
    exact (mul_eq_zero.1 hw₀).resolve_left hr.ne'
  · intro hc
    refine ⟨_, hz, by rw [hre, hc, mul_zero], ?_⟩
    rw [him]
    refine mul_ne_zero hr.ne' fun hs ↦ ?_
    have := Real.sin_sq_add_cos_sq θ
    simp [hs, hc] at this

/-- cos((3k - 2025)π/4) = 0 となるのは，3k - 2025 が 4 で割って 2 余る整数のとき，つまり k を 4 で
割った余りが 1 のとき。 -/
theorem cos_eq_zero_iff_mod (k : ℕ) :
    Real.cos ((3 * k - (2025 : ℕ)) / 4 * Real.pi) = 0 ↔ k % 4 = 1 := by
  have h (m : ℤ) : (3 * k - (2025 : ℕ)) / 4 * Real.pi = (2 * m + 1) * Real.pi / 2 ↔
      3 * (k : ℤ) - 2025 = 4 * m + 2 := by
    rw [mul_div_right_comm, mul_left_inj' Real.pi_ne_zero, ← @Int.cast_inj ℝ]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [Real.cos_eq_zero_iff, h]
  constructor
  · rintro ⟨m, hm⟩
    omega
  · intro hk
    exact ⟨(3 * (k : ℤ) - 2027) / 4, by omega⟩

/-- z_{2025,k} が純虚数となる k は，k = 4j + 1（j = 0，1，…，506）。 -/
theorem imaginaryPoints_eq :
    imaginaryPoints 2025 = (fun j ↦ 4 * j + 1) '' (range 507 : Set ℕ) := by
  ext k
  simp only [imaginaryPoints, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_image, mem_coe, mem_range]
  constructor
  · rintro ⟨hk, h⟩
    have := (cos_eq_zero_iff_mod k).1 ((exists_isZ_imaginary_iff hk).1 h)
    exact ⟨k / 4, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hk : 4 * j + 1 ≤ 2025 := by omega
    exact ⟨hk, (exists_isZ_imaginary_iff hk).2 ((cos_eq_zero_iff_mod _).2 (by omega))⟩

/-- 問3 (ケ) 複素数 z_{2025,k} が純虚数となる k は 507 個ある。 -/
theorem part3 : (imaginaryPoints 2025).ncard = 507 := by
  rw [imaginaryPoints_eq, Set.ncard_image_of_injective _ fun a b h ↦ by simpa using h,
    Set.ncard_coe_finset, card_range]

end NyushiMath.NMS.Y2025.Medicine.Problem01
