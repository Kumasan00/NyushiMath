module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.RiemannSum

/-!
# 日本医科大学 2025年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem04/README.md)

複素数 `u` と実数 `r` についての不等式 u > r は，「`u` は実数（虚部が 0）で，実部が `r` より大きい」
と表す。N_n 個の実数 θ_{n,k}（k = 1, 2, …, N_n）は `θ n : ℕ → ℝ` で表し，`Set.Icc 1 (N n)` の外の
番号での値は使わない。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem04

open Complex Filter Topology
open scoped ComplexConjugate

/-- z の条件：|z| = 1，かつ (z - z̄)/(2i) > 0。 -/
def Admissible (z : ℂ) : Prop :=
  ‖z‖ = 1 ∧ ((z - conj z) / (2 * I)).im = 0 ∧ 0 < ((z - conj z) / (2 * I)).re

/-- 規則 (R_n[z]) の点 A を表す複素数 α_n = z^{4n}。 -/
def α (n : ℕ) (z : ℂ) : ℂ := z ^ (4 * n)

/-- 規則 (R_n[z]) の点 B を表す複素数 β_n = |z + 1|² z^{4n+1}。 -/
noncomputable def β (n : ℕ) (z : ℂ) : ℂ := (‖z + 1‖ : ℂ) ^ 2 * z ^ (4 * n + 1)

/-- 規則 (R_n[z]) の点 C を表す複素数 γ_n = z^{4n+2}。 -/
def γ (n : ℕ) (z : ℂ) : ℂ := z ^ (4 * n + 2)

/-- 規則 (R_n[z]) により定まる，三角形 ABC の重心を表す複素数 w_n。 -/
noncomputable def w (n : ℕ) (z : ℂ) : ℂ := (α n z + β n z + γ n z) / 3

/-- (u - ū)/(2i) は u の虚部に等しい。 -/
theorem sub_conj_div (u : ℂ) : (u - conj u) / (2 * I) = (u.im : ℂ) := by
  rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero), Complex.sub_conj]
  push_cast
  ring

/-- z の条件は，|z| = 1 かつ z の虚部が正であることと同じ。 -/
theorem admissible_iff (z : ℂ) : Admissible z ↔ ‖z‖ = 1 ∧ 0 < z.im := by
  rw [Admissible, sub_conj_div]
  simp

/-- |z| = 1 のとき z̄ z = 1。 -/
theorem conj_mul_self {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [Complex.conj_mul', hz]
  norm_num

/-- |z| = 1 のとき |z + 1|² = 2 + 2 Re z。 -/
theorem norm_add_one_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖z + 1‖ ^ 2 = 2 + 2 * z.re := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, add_zero]
  linarith

/-- 規則 (R_n[z]) の3点 A，B，C は三角形をなす（同一直線上にない）。 -/
theorem affineIndependent_abc {z : ℂ} (hz : Admissible z) (n : ℕ) :
    AffineIndependent ℝ ![α n z, β n z, γ n z] := by
  obtain ⟨h1, him⟩ := (admissible_iff z).1 hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  have hc := conj_mul_self h1
  have hd : z - conj z = 2 * z.im * I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  have hd0 : z - conj z ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 him.ne')) I_ne_zero
  -- 3点を z^{4n+1} で割ると z̄，|z + 1|²，z になる。
  have hγα : γ n z - α n z = z ^ (4 * n + 1) * (z - conj z) := by
    rw [γ, α]
    linear_combination z ^ (4 * n) * hc
  have hβα : β n z - α n z = z ^ (4 * n + 1) * ((‖z + 1‖ : ℂ) ^ 2 - conj z) := by
    rw [β, α]
    linear_combination z ^ (4 * n) * hc
  have hαγ : α n z ≠ γ n z := by
    rw [ne_comm, ← sub_ne_zero, hγα]
    exact mul_ne_zero (pow_ne_zero _ hz0) hd0
  rw [affineIndependent_iff_not_collinear_set, Set.pair_comm,
    NyushiMath.collinear_iff_im_div_eq_zero hαγ, hγα, hβα,
    mul_div_mul_left _ _ (pow_ne_zero _ hz0)]
  -- z̄ と z を通る直線の上で実部は Re z で一定だが，|z + 1|² = 2 + 2 Re z ≠ Re z。
  intro h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ((‖z + 1‖ : ℂ) ^ 2 - conj z) / (z - conj z) = t :=
    ⟨_, Complex.ext rfl (by simpa using h)⟩
  rw [div_eq_iff hd0, hd] at ht
  have hre := congrArg Complex.re ht
  rw [← Complex.ofReal_pow, norm_add_one_sq h1] at hre
  simp at hre
  have := Complex.abs_re_le_norm z
  rw [h1, abs_le] at this
  linarith

/-- w_n が2つの条件 (i) w_n + w̄_n = 0，(ii) (w_n - w̄_n)/(2i) > 2/3 を共に満たす複素数 z の全体。 -/
def solutions (n : ℕ) : Set ℂ :=
  {z | Admissible z ∧ w n z + conj (w n z) = 0 ∧
    ((w n z - conj (w n z)) / (2 * I)).im = 0 ∧ 2 / 3 < ((w n z - conj (w n z)) / (2 * I)).re}

/-- 偏角が θ の複素数 cos θ + i sin θ（z_{n,k} は θ = θ_{n,k} の場合）。 -/
noncomputable def point (θ : ℝ) : ℂ := Real.cos θ + I * Real.sin θ

/-- cos θ + i sin θ = e^{iθ}。 -/
theorem point_eq_exp (θ : ℝ) : point θ = exp (θ * I) := by
  rw [point, Complex.exp_mul_I, ofReal_cos, ofReal_sin, mul_comm I]

/-- cos θ + i sin θ の実部は cos θ。 -/
theorem point_re (θ : ℝ) : (point θ).re = Real.cos θ := by
  simp [point, -ofReal_cos, -ofReal_sin]

/-- cos θ + i sin θ の虚部は sin θ。 -/
theorem point_im (θ : ℝ) : (point θ).im = Real.sin θ := by
  simp [point, -ofReal_cos, -ofReal_sin]

/-- |cos θ + i sin θ| = 1。 -/
theorem norm_point (θ : ℝ) : ‖point θ‖ = 1 := by
  rw [point_eq_exp, Complex.norm_exp_ofReal_mul_I]

/-- ド・モアブルの定理：(cos θ + i sin θ)^m = cos mθ + i sin mθ。 -/
theorem point_pow (θ : ℝ) (m : ℕ) : point θ ^ m = point (m * θ) := by
  rw [point_eq_exp, point_eq_exp, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- 0 < θ < π なら z = cos θ + i sin θ は z の条件を満たす。 -/
theorem admissible_point {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) : Admissible (point θ) :=
  (admissible_iff _).2 ⟨norm_point θ, by
    rw [point_im]
    exact Real.sin_pos_of_pos_of_lt_pi h0 hπ⟩

/-- z の条件を満たす z は，0 < θ < π を用いて z = cos θ + i sin θ と表される。 -/
theorem exists_eq_point {z : ℂ} (hz : Admissible z) :
    ∃ θ, 0 < θ ∧ θ < Real.pi ∧ z = point θ := by
  obtain ⟨h1, him⟩ := (admissible_iff z).1 hz
  have he : z = point (arg z) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [h1, ofReal_one, one_mul] at this
    rw [point_eq_exp, this]
  have h0 : 0 < arg z := by
    by_contra! h
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg z).le
    rw [← point_im, ← he] at this
    linarith
  refine ⟨arg z, h0, lt_of_le_of_ne (Complex.arg_le_pi z) fun h ↦ ?_, he⟩
  rw [he, point_im, h, Real.sin_pi] at him
  exact lt_irrefl _ him

/-- 0 < θ < π の範囲で，θ が異なれば cos θ + i sin θ も異なる。 -/
theorem point_injOn : Set.InjOn point (Set.Ioo 0 Real.pi) := by
  intro a ha b hb h
  have hc := congrArg Complex.re h
  rw [point_re, point_re] at hc
  exact Real.injOn_cos (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb) hc

/-- z = cos θ + i sin θ のとき w_n = (2/3)(1 + 2 cos θ) z^{4n+1}。 -/
theorem w_point (n : ℕ) (θ : ℝ) :
    w n (point θ) = ((2 / 3 * (1 + 2 * Real.cos θ) : ℝ) : ℂ) * point ((4 * n + 1) * θ) := by
  have hc := conj_mul_self (norm_point θ)
  have hs := Complex.add_conj (point θ)
  have hn : (‖point θ + 1‖ : ℂ) ^ 2 = ((2 + 2 * Real.cos θ : ℝ) : ℂ) := by
    rw [← ofReal_pow, norm_add_one_sq (norm_point θ), point_re]
  have hp : point ((4 * n + 1) * θ) = point θ ^ (4 * n + 1) := by
    rw [point_pow]
    push_cast
    rfl
  rw [point_re] at hs
  rw [w, α, β, γ, hn, hp]
  push_cast at hs ⊢
  linear_combination (point θ ^ (4 * n + 1) / 3) * hs - (point θ ^ (4 * n) / 3) * hc

/-- z = cos θ + i sin θ（0 < θ < π）が条件 (i)，(ii) を満たすのは，cos (4n+1)θ = 0 かつ
(1 + 2 cos θ) sin (4n+1)θ > 1 のとき。 -/
theorem point_mem_solutions_iff (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    point θ ∈ solutions n ↔
      Real.cos ((4 * n + 1) * θ) = 0 ∧
        1 < (1 + 2 * Real.cos θ) * Real.sin ((4 * n + 1) * θ) := by
  rw [solutions, Set.mem_ofPred_eq, sub_conj_div, Complex.add_conj, w_point, re_ofReal_mul,
    im_ofReal_mul, point_re, point_im, ofReal_im, ofReal_re, ofReal_eq_zero]
  constructor
  · rintro ⟨-, h1, -, h2⟩
    have h3 : 1 < (1 + 2 * Real.cos θ) * Real.sin ((4 * n + 1) * θ) := by linarith
    refine ⟨?_, h3⟩
    have hne : 1 + 2 * Real.cos θ ≠ 0 := by
      intro h
      rw [h, zero_mul] at h3
      linarith
    have h4 : (1 + 2 * Real.cos θ) * Real.cos ((4 * n + 1) * θ) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left hne
  · rintro ⟨h1, h2⟩
    refine ⟨admissible_point h0 hπ, ?_, rfl, by linarith⟩
    rw [h1]
    ring

/-- 問1 の答えの角 (4k - 3)π/(2(4n + 1))。 -/
noncomputable def angle (n k : ℕ) : ℝ := (4 * k - 3) / (2 * (4 * n + 1)) * Real.pi

/-- (4n + 1)θ = (4k - 3)π/2 = π/2 + 2(k - 1)π（θ = (4k - 3)π/(2(4n + 1))）。 -/
theorem mul_angle (n k : ℕ) :
    (4 * n + 1) * angle n k = Real.pi / 2 + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
  have : (4 * n + 1 : ℝ) ≠ 0 := by positivity
  rw [angle]
  push_cast
  field_simp
  ring

/-- 1 ≦ k ≦ n のとき 0 < (4k - 3)π/(2(4n + 1)) < π/2。 -/
theorem angle_mem {n k : ℕ} (hk : k ∈ Set.Icc 1 n) :
    0 < angle n k ∧ angle n k < Real.pi / 2 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) ≤ n := by exact_mod_cast hk.2
  have h := mul_angle n k
  push_cast at h
  have hπ := Real.pi_pos
  constructor
  · rw [angle]
    have : (0 : ℝ) < 4 * k - 3 := by linarith
    positivity
  · by_contra! h3
    have : (4 * n + 1 : ℝ) * (Real.pi / 2) ≤ (4 * n + 1) * angle n k :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith

/-- (4k - 3)π/(2(4n + 1)) は k について狭義単調増加。 -/
theorem angle_strictMono (n : ℕ) : StrictMono (angle n) := by
  intro a b hab
  have : (a : ℝ) < b := by exact_mod_cast hab
  rw [angle, angle]
  gcongr

/-- θ = (4k - 3)π/(2(4n + 1)) のとき，(4n + 1)θ は π/2 と 2π の整数倍だけ異なるので，
cos (4n+1)θ = 0，sin (4n+1)θ = 1。 -/
theorem cos_sin_mul_angle (n k : ℕ) :
    Real.cos ((4 * n + 1) * angle n k) = 0 ∧ Real.sin ((4 * n + 1) * angle n k) = 1 := by
  rw [mul_angle, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact ⟨Real.cos_pi_div_two, Real.sin_pi_div_two⟩

/-- 0 < θ < π のとき，cos (4n+1)θ = 0 かつ (1 + 2 cos θ) sin (4n+1)θ > 1 となるのは，
θ = (4k - 3)π/(2(4n + 1))（k = 1, 2, …, n）のとき。 -/
theorem condition_iff (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    (Real.cos ((4 * n + 1) * θ) = 0 ∧ 1 < (1 + 2 * Real.cos θ) * Real.sin ((4 * n + 1) * θ)) ↔
      ∃ k ∈ Set.Icc 1 n, θ = angle n k := by
  constructor
  · rintro ⟨h1, h2⟩
    -- sin (4n+1)θ = -1 なら 1 + 2 cos θ < -1 となり不適。
    have hs : Real.sin ((4 * n + 1) * θ) = 1 := by
      rcases Real.cos_eq_zero_iff_sin_eq.1 h1 with h | h
      · exact h
      · rw [h] at h2
        linarith [Real.neg_one_le_cos θ]
    -- よって cos θ > 0，すなわち θ < π/2。
    have hθ : θ < Real.pi / 2 := by
      by_contra! h
      have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
      rw [hs] at h2
      linarith
    obtain ⟨m, hm⟩ := Real.sin_eq_one_iff.1 hs
    have hpi := Real.pi_pos
    have hn : (0 : ℝ) < 4 * n + 1 := by positivity
    have hm0 : 0 ≤ m := by
      by_contra! h
      have h' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [mul_pos hn h0]
    have hmn : m < n := by
      by_contra! h
      have h' : (n : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [mul_lt_mul_of_pos_left hθ hn]
    lift m to ℕ using hm0
    refine ⟨m + 1, ⟨by omega, by omega⟩, mul_left_cancel₀ hn.ne' ?_⟩
    rw [mul_angle, ← hm]
    push_cast
    ring
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hc, hs⟩ := cos_sin_mul_angle n k
    have := Real.cos_pos_of_mem_Ioo (x := angle n k)
      ⟨by linarith [(angle_mem hk).1, Real.pi_pos], (angle_mem hk).2⟩
    refine ⟨hc, ?_⟩
    rw [hs]
    linarith

/-- (i)，(ii) を共に満たす z の全体は，θ = (4k - 3)π/(2(4n + 1))（k = 1, 2, …, n）に対する
cos θ + i sin θ の全体。 -/
theorem image_angle (n : ℕ) : (fun k ↦ point (angle n k)) '' Set.Icc 1 n = solutions n := by
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h0 := (angle_mem hk).1
    have hπ : angle n k < Real.pi := by linarith [(angle_mem hk).2, Real.pi_pos]
    exact (point_mem_solutions_iff n h0 hπ).2 ((condition_iff n h0 hπ).2 ⟨k, hk, rfl⟩)
  · intro hz
    obtain ⟨θ, h0, hπ, rfl⟩ := exists_eq_point hz.1
    obtain ⟨k, hk, rfl⟩ := (condition_iff n h0 hπ).1 ((point_mem_solutions_iff n h0 hπ).1 hz)
    exact ⟨k, hk, rfl⟩

/-- (i)，(ii) を共に満たす z の個数は n。 -/
theorem encard_solutions (n : ℕ) : (solutions n).encard = n := by
  rw [← image_angle, Set.InjOn.encard_image, ← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard,
    Nat.card_Icc, Nat.add_sub_cancel]
  intro a ha b hb h
  have hmem {k : ℕ} (hk : k ∈ Set.Icc 1 n) : angle n k ∈ Set.Ioo 0 Real.pi :=
    ⟨(angle_mem hk).1, by linarith [(angle_mem hk).2, Real.pi_pos]⟩
  exact (angle_strictMono n).injective (point_injOn (hmem ha) (hmem hb) h)

/-- N_n と θ_{n,k} の条件：(i)，(ii) を共に満たす複素数 z の個数は（有限で）N であり，それら N 個の
複素数は cos θ_k + i sin θ_k（k = 1, 2, …, N，0 < θ_1 < θ_2 < … < θ_N < π）と表される。 -/
def IsArgs (n N : ℕ) (θ : ℕ → ℝ) : Prop :=
  (solutions n).encard = N ∧ (∀ k ∈ Set.Icc 1 N, 0 < θ k ∧ θ k < Real.pi) ∧
    StrictMonoOn θ (Set.Icc 1 N) ∧ (fun k ↦ point (θ k)) '' Set.Icc 1 N = solutions n

/-- 1 以上の各整数 n に対して，N_n と θ_{n,k} が存在する。 -/
theorem exists_isArgs {n : ℕ} (_hn : 1 ≤ n) : ∃ N θ, IsArgs n N θ := by
  exact ⟨n, angle n, encard_solutions n,
    fun k hk ↦ ⟨(angle_mem hk).1, by linarith [(angle_mem hk).2, Real.pi_pos]⟩,
    (angle_strictMono n).strictMonoOn _, image_angle n⟩

/-- 問1 N_n = n，θ_{n,k} = (4k - 3)π/(2(4n + 1))（k = 1, 2, …, n）。 -/
theorem part1 {n N : ℕ} (_hn : 1 ≤ n) {θ : ℕ → ℝ} (h : IsArgs n N θ) :
    N = n ∧ ∀ k ∈ Set.Icc 1 n, θ k = (4 * k - 3) / (2 * (4 * n + 1)) * Real.pi := by
  have hN : N = n := by
    have := h.1
    rw [encard_solutions] at this
    exact_mod_cast this.symm
  subst hN
  obtain ⟨-, hθ, hmono, himg⟩ := h
  refine ⟨rfl, ?_⟩
  -- 偏角の集合が等しい。
  have hset : θ '' Set.Icc 1 N = angle N '' Set.Icc 1 N := by
    have hsub : angle N '' Set.Icc 1 N ⊆ Set.Ioo 0 Real.pi := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨(angle_mem hk).1, by linarith [(angle_mem hk).2, Real.pi_pos]⟩
    have hsub' : θ '' Set.Icc 1 N ⊆ Set.Ioo 0 Real.pi := by
      rintro _ ⟨k, hk, rfl⟩
      exact hθ k hk
    rw [← point_injOn.image_eq_image_iff hsub' hsub, Set.image_image, Set.image_image, himg,
      image_angle]
  -- 小さい順に並べたものどうしなので，各番号で等しい。
  have hfun : (fun k : Set.Icc 1 N ↦ θ k) = fun k : Set.Icc 1 N ↦ angle N k := by
    have h1 : StrictMono fun k : Set.Icc 1 N ↦ θ k := fun a b hab ↦ hmono a.prop b.prop hab
    have h2 : StrictMono fun k : Set.Icc 1 N ↦ angle N k := fun a b hab ↦ angle_strictMono N hab
    refine (h1.range_inj_of_wellFoundedLT h2).1 ?_
    rw [← Set.image_eq_range, ← Set.image_eq_range, hset]
  exact fun k hk ↦ congrFun hfun ⟨k, hk⟩

/-- 問2 (z_{n,k})^{4n+1} = i（k = 1, 2, …, N_n）。 -/
theorem part2 {n N : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (h : IsArgs n N θ) :
    ∀ k ∈ Set.Icc 1 N, point (θ k) ^ (4 * n + 1) = I := by
  obtain ⟨rfl, hθ⟩ := part1 hn h
  intro k hk
  have hk' : θ k = angle N k := hθ k hk
  obtain ⟨hc, hs⟩ := cos_sin_mul_angle N k
  rw [hk', point_pow]
  push_cast
  rw [point, hc, hs]
  simp

/-- 問3 (k - 1)π/(2N_n) ≦ θ_{n,k} ≦ kπ/(2N_n)（k = 1, 2, …, N_n）。 -/
theorem part3 {n N : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (h : IsArgs n N θ) :
    ∀ k ∈ Set.Icc 1 N,
      (k - 1) / (2 * N) * Real.pi ≤ θ k ∧ θ k ≤ k / (2 * N) * Real.pi := by
  obtain ⟨rfl, hθ⟩ := part1 hn h
  intro k hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have h2 : (k : ℝ) ≤ N := by exact_mod_cast hk.2
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hπ := Real.pi_pos
  rw [hθ k hk]
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ hπ.le <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith

/-- 問4 の平均を cos θ_{n,k} の平均で表す：
(1/N_n) ∑ w_{n,k}/i = 2/3 + (4/3)・(1/n) ∑ cos θ_{n,k}（和は番号を 0 から n - 1 にずらして書く）。 -/
theorem average_eq {n N : ℕ} (hn : 1 ≤ n) {θ : ℕ → ℝ} (h : IsArgs n N θ) :
    1 / (N : ℂ) * ∑ k ∈ Finset.Icc 1 N, w n (point (θ k)) / I =
      ((2 / 3 + 4 / 3 * (1 / (n : ℝ) * ∑ k ∈ Finset.range n, Real.cos (θ (k + 1))) : ℝ) : ℂ) := by
  have hpow := part2 hn h
  obtain ⟨rfl, -⟩ := part1 hn h
  have hN : (N : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  have hterm : ∀ k ∈ Finset.Icc 1 N, w N (point (θ k)) / I =
      2 / 3 + 4 / 3 * (Real.cos (θ k) : ℂ) := by
    intro k hk
    have hp := hpow k (Finset.mem_Icc.1 hk)
    rw [point_pow] at hp
    push_cast at hp
    rw [w_point, hp, mul_div_cancel_right₀ _ I_ne_zero]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun k ↦ Real.cos (θ k)) 0 N 1, zero_add, Finset.Ico_add_one_right_eq_Icc]
  push_cast
  field_simp

/-- 問3 の評価と区分求積法より (1/n) ∑_{k=1}^{n} cos θ_{n,k} → ∫_0^1 cos (πx/2) dx。 -/
theorem tendsto_average_cos {N : ℕ → ℕ} {θ : ℕ → ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → IsArgs n (N n) (θ n)) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.range n, Real.cos (θ n (k + 1))) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, Real.cos (Real.pi / 2 * x))) := by
  have hπ := Real.pi_pos
  refine (NyushiMath.tendsto_riemannSum (f := fun x ↦ Real.cos (Real.pi / 2 * x))
    (t := fun n k ↦ θ n (k + 1) / (Real.pi / 2)) (by fun_prop) ?_).congr fun n ↦ ?_
  · intro n k hk
    have hn : 1 ≤ n := by omega
    have h3 := part3 hn (h n hn)
    rw [(part1 hn (h n hn)).1] at h3
    obtain ⟨h1, h2⟩ := h3 (k + 1) ⟨by omega, by omega⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast at h1 h2
    constructor
    · rw [le_div_iff₀ (by positivity)]
      refine le_of_eq_of_le ?_ h1
      field_simp
      ring
    · rw [div_le_iff₀ (by positivity)]
      refine h2.trans_eq ?_
      field_simp
  · have : Real.pi / 2 ≠ 0 := by positivity
    simp only [mul_div_cancel₀ _ this]

/-- ∫_0^1 cos (πx/2) dx = 2/π。 -/
theorem integral_cos_pi_div_two_mul :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi / 2 * x) = 2 / Real.pi := by
  have hπ : Real.pi / 2 ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hπ, integral_cos,
    mul_zero, mul_one, Real.sin_pi_div_two, Real.sin_zero, smul_eq_mul, sub_zero, mul_one, inv_div]

/-- (1/n) ∑_{k=1}^{n} cos θ_{n,k} → 2/π から問4 の極限が得られる。 -/
theorem tendsto_of_tendsto_average_cos {N : ℕ → ℕ} {θ : ℕ → ℕ → ℝ}
    (h : ∀ n, 1 ≤ n → IsArgs n (N n) (θ n))
    (hc : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.range n, Real.cos (θ n (k + 1))) atTop
      (𝓝 (2 / Real.pi))) :
    Tendsto (fun n ↦ 1 / (N n : ℂ) * ∑ k ∈ Finset.Icc 1 (N n), w n (point (θ n k)) / I)
      atTop (𝓝 ((2 / 3 * (1 + 4 / Real.pi) : ℝ) : ℂ)) := by
  have hr := (hc.const_mul (4 / 3)).const_add (2 / 3)
  rw [show 2 / 3 + 4 / 3 * (2 / Real.pi) = 2 / 3 * (1 + 4 / Real.pi) by ring] at hr
  refine ((Complex.continuous_ofReal.tendsto _).comp hr).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (average_eq hn (h n hn)).symm

/-- 問4 w_{n,k} を z = z_{n,k} に対する w_n とすると，n → ∞ のとき
(1/N_n) ∑_{k=1}^{N_n} w_{n,k}/i → (2/3)(1 + 4/π)。 -/
theorem part4 {N : ℕ → ℕ} {θ : ℕ → ℕ → ℝ} (h : ∀ n, 1 ≤ n → IsArgs n (N n) (θ n)) :
    Tendsto (fun n ↦ 1 / (N n : ℂ) * ∑ k ∈ Finset.Icc 1 (N n), w n (point (θ n k)) / I)
      atTop (𝓝 ((2 / 3 * (1 + 4 / Real.pi) : ℝ) : ℂ)) := by
  refine tendsto_of_tendsto_average_cos h ?_
  rw [← integral_cos_pi_div_two_mul]
  exact tendsto_average_cos h

namespace Alt.ClosedForm

/-- θ_{n,k} は公差 2π/(4n + 1) の等差数列なので，和が次の形に求まる：
sin (π/(4n + 1)) ∑_{k=1}^{n} cos θ_{n,k} = sin (nπ/(4n + 1)) cos ((2n - 1)π/(2(4n + 1)))。 -/
theorem sin_mul_sum_cos_angle (n : ℕ) :
    Real.sin (Real.pi / (4 * n + 1)) * ∑ k ∈ Finset.range n, Real.cos (angle n (k + 1)) =
      Real.sin (n / (4 * n + 1) * Real.pi) *
        Real.cos ((2 * n - 1) / (2 * (4 * n + 1)) * Real.pi) := by
  have hn : (4 * n + 1 : ℝ) ≠ 0 := by positivity
  have h := Real.sin_mul_sum_cos n (2 * Real.pi / (4 * n + 1)) (Real.pi / (2 * (4 * n + 1)))
  convert h using 2
  · congr 1
    field_simp
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg Real.cos ?_
    rw [angle]
    push_cast
    field_simp
    ring
  · congr 1
    field_simp
  · congr 1
    field_simp
    ring

/-- n/(4n + 1) → 1/4。 -/
theorem tendsto_div_four_mul_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (4 * n + 1)) atTop (𝓝 (1 / 4)) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / (4 + 1 / (n : ℝ))) atTop (𝓝 (1 / (4 + 0))) :=
    tendsto_const_nhds.div (tendsto_one_div_atTop_nhds_zero_nat.const_add 4) (by norm_num)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

/-- 1/(4n + 1) → 0。 -/
theorem tendsto_one_div_four_mul_add_one :
    Tendsto (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_div_four_mul_add_one.const_mul 4).const_sub 1
  norm_num only at h
  refine h.congr fun n ↦ ?_
  have : (4 * n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- sin x/x → 1（x → 0）より n sin (π/(4n + 1)) → π/4。 -/
theorem tendsto_mul_sin :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.sin (Real.pi / (4 * n + 1))) atTop
      (𝓝 (Real.pi / 4)) := by
  have h0 : Tendsto (fun n : ℕ ↦ Real.pi / (4 * (n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_four_mul_add_one.const_mul Real.pi
  have h1 := (Real.continuous_sinc.tendsto 0).comp h0
  rw [Real.sinc_zero] at h1
  have h2 := (tendsto_div_four_mul_add_one.const_mul Real.pi).mul h1
  rw [show Real.pi * (1 / 4) * 1 = Real.pi / 4 by ring] at h2
  refine h2.congr fun n ↦ ?_
  have hn : (4 * n + 1 : ℝ) ≠ 0 := by positivity
  have hx : Real.pi / (4 * (n : ℝ) + 1) ≠ 0 := div_ne_zero Real.pi_ne_zero hn
  rw [Function.comp_apply, Real.sinc_of_ne_zero hx]
  field_simp

/-- (1/n) ∑_{k=1}^{n} cos θ_{n,k} → sin (π/4) cos (π/4)/(π/4) = 2/π。 -/
theorem tendsto_average_cos_angle :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.range n, Real.cos (angle n (k + 1))) atTop
      (𝓝 (2 / Real.pi)) := by
  have hπ := Real.pi_pos
  have hu : Tendsto (fun n : ℕ ↦ Real.sin (n / (4 * n + 1) * Real.pi)) atTop
      (𝓝 (Real.sin (1 / 4 * Real.pi))) :=
    (Real.continuous_sin.tendsto _).comp (tendsto_div_four_mul_add_one.mul_const _)
  have hv : Tendsto (fun n : ℕ ↦ Real.cos ((2 * n - 1) / (2 * (4 * n + 1)) * Real.pi)) atTop
      (𝓝 (Real.cos (1 / 4 * Real.pi))) := by
    refine (Real.continuous_cos.tendsto _).comp (Tendsto.mul_const _ ?_)
    have h := tendsto_div_four_mul_add_one.sub (tendsto_one_div_four_mul_add_one.div_const 2)
    rw [zero_div, sub_zero] at h
    refine h.congr fun n ↦ ?_
    have hn : (4 * n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have h := (hu.mul hv).div tendsto_mul_sin (by positivity)
  have hval : Real.sin (1 / 4 * Real.pi) * Real.cos (1 / 4 * Real.pi) / (Real.pi / 4) =
      2 / Real.pi := by
    rw [show 1 / 4 * Real.pi = Real.pi / 4 by ring, Real.sin_pi_div_four, Real.cos_pi_div_four]
    field_simp
    norm_num
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sin (Real.pi / (4 * n + 1)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self hπ (by linarith))).ne'
  rw [Pi.div_apply, ← sin_mul_sum_cos_angle]
  field_simp

/-- 問4 別解（等差数列の角の cos の和の公式）：w_{n,k} を z = z_{n,k} に対する w_n とすると，
n → ∞ のとき (1/N_n) ∑_{k=1}^{N_n} w_{n,k}/i → (2/3)(1 + 4/π)。 -/
theorem part4 {N : ℕ → ℕ} {θ : ℕ → ℕ → ℝ} (h : ∀ n, 1 ≤ n → IsArgs n (N n) (θ n)) :
    Tendsto (fun n ↦ 1 / (N n : ℂ) * ∑ k ∈ Finset.Icc 1 (N n), w n (point (θ n k)) / I)
      atTop (𝓝 ((2 / 3 * (1 + 4 / Real.pi) : ℝ) : ℂ)) := by
  refine tendsto_of_tendsto_average_cos h (tendsto_average_cos_angle.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ congrArg Real.cos ?_)
  have := Finset.mem_range.1 hk
  exact ((part1 hn (h n hn)).2 (k + 1) ⟨by omega, by omega⟩).symm

end Alt.ClosedForm

end NyushiMath.NMS.Y2025.LateMedicine.Problem04
