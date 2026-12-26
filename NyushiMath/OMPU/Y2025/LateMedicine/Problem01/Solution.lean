module

public import Mathlib
import NyushiMath.Lib.Limit
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.Recurrence

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem01/README.md)

(2) の点 A₁，A₂，… と B₁，B₂，… を `A B : ℕ → ℝ × ℝ` の `A 1`，`A 2`，… と `B 1`，`B 2`，… で，
数列 {a_n}，{b_n} も `ℕ → ℝ` の番号 1 以降で表す（番号 0 の値は使わない）。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem01

open Filter Real Set Topology

/-- 関数 f(x) = (1/2)(x + 9/x)（定義域は x ≠ 0）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / 2 * (x + 9 / x)

/-- 曲線 C: y = f(x)（x ≠ 0）。 -/
def C : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ p.2 = f p.1}

/-- 直線 y = (1/2)x。 -/
def L : Set (ℝ × ℝ) := {p | p.2 = 1 / 2 * p.1}

/-- 点 P を通り y 軸に平行な直線。 -/
def vertical (P : ℝ × ℝ) : Set (ℝ × ℝ) := {p | p.1 = P.1}

/-- C 上の点 P における C の接線：P を通り，傾きが微分係数 f'(P の x 座標) の直線。 -/
noncomputable def tangent (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv f P.1 * (p.1 - P.1) + P.2}

/-- (2) の点の定め方：A₁(1, f(1)) で，n = 1，2，3，… に対して，A_n を通り y 軸に平行な直線と
直線 y = (1/2)x との交点が B_n，B_n から C に引いた接線の接点が A_{n+1}（A_{n+1} は C 上の点で，
そこでの C の接線が B_n を通る）。 -/
def Setting (A B : ℕ → ℝ × ℝ) : Prop :=
  A 1 = (1, f 1) ∧ ∀ n ≥ 1,
    vertical (A n) ∩ L = {B n} ∧ A (n + 1) ∈ C ∧ B n ∈ tangent (A (n + 1))

/-- (2)(i) の数列 {a_n}：A_n(a_n, f(a_n))（n = 1，2，3，…）。 -/
def IsSeqA (A : ℕ → ℝ × ℝ) (a : ℕ → ℝ) : Prop := ∀ n ≥ 1, A n = (a n, f (a n))

/-- (2)(ii) の数列 b_n = (log₂ a_{2n})(log₂ a_{2n+2})。 -/
noncomputable def b (a : ℕ → ℝ) (n : ℕ) : ℝ := logb 2 (a (2 * n)) * logb 2 (a (2 * n + 2))

/-- f は奇関数：f(-x) = -f(x)。 -/
theorem f_neg (x : ℝ) : f (-x) = -f x := by
  unfold f
  rw [div_neg]
  ring

/-- f(3) = 3。 -/
theorem f_three : f 3 = 3 := by norm_num [f]

/-- x ≠ 0 で f'(x) = (1/2)(1 - 9/x²)。 -/
theorem hasDerivAt_f {x : ℝ} (hx : x ≠ 0) : HasDerivAt f (1 / 2 * (1 - 9 / x ^ 2)) x := by
  have h := ((hasDerivAt_id x).add ((hasDerivAt_inv hx).const_mul 9)).const_mul (1 / 2)
  refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  · ring
  · simp [f, div_eq_mul_inv]

/-- f は x ≧ 3 で増加する（x > 3 で f'(x) > 0）。 -/
theorem strictMonoOn_Ici_three : StrictMonoOn f (Ici 3) := by
  have h0 : ∀ x ∈ Ici (3 : ℝ), x ≠ 0 := fun x hx ↦ (three_pos.trans_le hx).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ici 3)
    (fun x hx ↦ (hasDerivAt_f (h0 x hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hasDerivAt_f (h0 x hx.le)).deriv]
  have : 9 / x ^ 2 < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  linarith

/-- f は 0 < x ≦ 3 で減少する（0 < x < 3 で f'(x) < 0）。 -/
theorem strictAntiOn_Ioc_zero_three : StrictAntiOn f (Ioc 0 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 3)
    (fun x hx ↦ (hasDerivAt_f hx.1.ne').continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioc, mem_Ioo] at hx
  rw [(hasDerivAt_f hx.1.ne').deriv]
  have : 1 < 9 / x ^ 2 := (one_lt_div (pow_pos hx.1 2)).2 (by nlinarith)
  linarith

/-- 原点対称なので，f は x ≦ -3 で増加する。 -/
theorem strictMonoOn_Iic_neg_three : StrictMonoOn f (Iic (-3)) := fun x hx y hy hxy ↦ by
  have := strictMonoOn_Ici_three (le_neg.2 hy) (le_neg.2 hx) (neg_lt_neg hxy)
  rw [f_neg, f_neg] at this
  exact neg_lt_neg_iff.1 this

/-- 原点対称なので，f は -3 ≦ x < 0 で減少する。 -/
theorem strictAntiOn_Ico_neg_three_zero : StrictAntiOn f (Ico (-3) 0) := fun x hx y hy hxy ↦ by
  have := strictAntiOn_Ioc_zero_three ⟨neg_pos.2 hy.2, neg_le.1 hy.1⟩
    ⟨neg_pos.2 hx.2, neg_le.1 hx.1⟩ (neg_lt_neg hxy)
  rw [f_neg, f_neg] at this
  exact neg_lt_neg_iff.1 this

/-- 増減表から，x > 0 で f(x) ≧ f(3) = 3。 -/
theorem three_le_f {x : ℝ} (hx : 0 < x) : 3 ≤ f x := by
  rw [← f_three]
  rcases le_total x 3 with h | h
  · exact strictAntiOn_Ioc_zero_three.antitoneOn ⟨hx, h⟩ ⟨three_pos, le_rfl⟩ h
  · exact strictMonoOn_Ici_three.monotoneOn self_mem_Ici h h

/-- x ≠ 0 で f'(x) = 0 となるのは x = ±3 だけ。 -/
theorem eq_of_deriv_eq_zero {x : ℝ} (hx : x ≠ 0) (h : deriv f x = 0) : x = 3 ∨ x = -3 := by
  rw [(hasDerivAt_f hx).deriv] at h
  have h9 : 9 / x ^ 2 = 1 := by linarith
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hx)] at h9
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)

/-- 原点対称なので，f が x で極大になることと -x で極小になることは同値。 -/
theorem isLocalMax_iff_isLocalMin_neg {x : ℝ} : IsLocalMax f x ↔ IsLocalMin f (-x) := by
  have key : ∀ {g : ℝ → Prop} {x : ℝ}, (∀ᶠ y in 𝓝 x, g y) → ∀ᶠ y in 𝓝 (-x), g (-y) :=
    fun {g x} h ↦ (continuous_neg.tendsto' (-x) x (neg_neg x)).eventually h
  constructor <;> intro h
  · filter_upwards [key h] with y hy
    rw [f_neg] at hy ⊢
    linarith
  · have := key h
    rw [neg_neg] at this
    filter_upwards [this] with y hy
    rw [f_neg, f_neg] at hy
    linarith

/-- f が極小となるのは x = 3 だけ。 -/
theorem setOf_isLocalMin : {x | x ≠ 0 ∧ IsLocalMin f x} = {3} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine (eq_of_deriv_eq_zero hx h.deriv_eq_zero).resolve_right ?_
    rintro rfl
    exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := -4) (by norm_num)
      (strictMonoOn_Iic_neg_three.mono Icc_subset_Iic_self) h
  · rintro rfl
    refine ⟨three_ne_zero, ?_⟩
    filter_upwards [Ioi_mem_nhds (three_pos : (0 : ℝ) < 3)] with x hx
    rw [f_three]
    exact three_le_f hx

/-- 原点対称なので，f が極大となるのは x = -3 だけ。 -/
theorem setOf_isLocalMax : {x | x ≠ 0 ∧ IsLocalMax f x} = {-3} := by
  ext x
  have h := Set.ext_iff.1 setOf_isLocalMin (-x)
  simp only [mem_ofPred_eq, mem_singleton_iff, neg_ne_zero] at h ⊢
  rw [isLocalMax_iff_isLocalMin_neg, h, neg_eq_iff_eq_neg]

/-- x → +0 のとき f(x) → ∞。 -/
theorem tendsto_f_zero_right : Tendsto f (𝓝[>] 0) atTop := by
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact (hx.add_atTop (NyushiMath.tendsto_div_atTop_of_pos_of_pos (by norm_num : (0 : ℝ) < 9)
    tendsto_const_nhds hx self_mem_nhdsWithin)).const_mul_atTop (by norm_num)

/-- x → -0 のとき f(x) → -∞。 -/
theorem tendsto_f_zero_left : Tendsto f (𝓝[<] 0) atBot := by
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact (hx.add_atBot (NyushiMath.tendsto_div_atBot_of_pos_of_neg (by norm_num : (0 : ℝ) < 9)
    tendsto_const_nhds hx self_mem_nhdsWithin)).const_mul_atBot (by norm_num)

/-- f(x) - x/2 = (9/2)/x。 -/
theorem f_sub_half (x : ℝ) : f x - x / 2 = 9 / 2 / x := by
  unfold f
  ring

/-- x → ∞ のとき f(x) - x/2 → 0。 -/
theorem tendsto_f_sub_atTop : Tendsto (fun x ↦ f x - x / 2) atTop (𝓝 0) := by
  simp only [f_sub_half]
  exact tendsto_id.const_div_atTop _

/-- x → -∞ のとき f(x) - x/2 → 0。 -/
theorem tendsto_f_sub_atBot : Tendsto (fun x ↦ f x - x / 2) atBot (𝓝 0) := by
  simp only [f_sub_half]
  exact tendsto_id.const_div_atBot _

/-- f は奇関数なので，C は原点に関して対称である。 -/
theorem mem_C_iff_neg_mem_C (p : ℝ × ℝ) : p ∈ C ↔ -p ∈ C := by
  simp only [C, mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, neg_ne_zero, f_neg, neg_inj]

/-- 点 (s, s/2) が C 上の点 (t, f(t)) での接線
y = (1/2)(1 - 9/t²)(x - t) + (1/2)(t + 9/t) の上にあれば t = s/2。 -/
theorem eq_half_of_mem_tangent {s t : ℝ} (ht : t ≠ 0)
    (h : (s, 1 / 2 * s) ∈ tangent (t, f t)) : t = s / 2 := by
  simp only [tangent, mem_ofPred_eq, (hasDerivAt_f ht).deriv, f] at h
  field_simp at h
  linarith

/-- 点 (s, s/2)（s ≠ 0）は，C 上の点 (s/2, f(s/2)) での接線の上にある。 -/
theorem mem_tangent_half {s : ℝ} (hs : s ≠ 0) :
    (s, 1 / 2 * s) ∈ tangent (s / 2, f (s / 2)) := by
  simp only [tangent, mem_ofPred_eq, (hasDerivAt_f (div_ne_zero hs two_ne_zero)).deriv, f]
  field_simp
  ring

/-- 点 (s, y) を通り y 軸に平行な直線と直線 y = (1/2)x の交点は (s, s/2)。 -/
theorem vertical_inter_L (s y : ℝ) : vertical (s, y) ∩ L = {(s, 1 / 2 * s)} := by
  ext ⟨u, v⟩
  simp only [vertical, L, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩

/-- (2) の条件を満たす点列 A_n，B_n と数列 {a_n} が存在する。 -/
theorem exists_setting : ∃ A B a, Setting A B ∧ IsSeqA A a := by
  have h0 (n : ℕ) : (2 : ℝ) ^ (1 - (n : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
  refine ⟨fun n ↦ (2 ^ (1 - (n : ℤ)), f (2 ^ (1 - (n : ℤ)))),
    fun n ↦ (2 ^ (1 - (n : ℤ)), 1 / 2 * 2 ^ (1 - (n : ℤ))), fun n ↦ 2 ^ (1 - (n : ℤ)),
    ⟨by simp, fun n _ ↦ ⟨vertical_inter_L _ _, ⟨h0 _, rfl⟩, ?_⟩⟩, fun _ _ ↦ rfl⟩
  have hsucc : (2 : ℝ) ^ (1 - ((n + 1 : ℕ) : ℤ)) = 2 ^ (1 - (n : ℤ)) / 2 := by
    rw [div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero]
    push_cast
    congr 1
    ring
  simp only [hsucc]
  exact mem_tangent_half (h0 n)

/-- (1) f は x < -3 と x > 3 で増加，-3 < x < 0 と 0 < x < 3 で減少し，極大となるのは x = -3 だけで
極大値は -3，極小となるのは x = 3 だけで極小値は 3。x → +0 で f(x) → ∞，x → -0 で f(x) → -∞
（漸近線 x = 0），x → ±∞ で f(x) - x/2 → 0（漸近線 y = x/2）。C は原点に関して対称である。 -/
theorem part1 :
    StrictMonoOn f (Iio (-3)) ∧ StrictAntiOn f (Ioo (-3) 0) ∧
      StrictAntiOn f (Ioo 0 3) ∧ StrictMonoOn f (Ioi 3) ∧
      {x | x ≠ 0 ∧ IsLocalMax f x} = {-3} ∧ f (-3) = -3 ∧
      {x | x ≠ 0 ∧ IsLocalMin f x} = {3} ∧ f 3 = 3 ∧
      Tendsto f (𝓝[>] 0) atTop ∧ Tendsto f (𝓝[<] 0) atBot ∧
      Tendsto (fun x ↦ f x - x / 2) atTop (𝓝 0) ∧ Tendsto (fun x ↦ f x - x / 2) atBot (𝓝 0) ∧
      (∀ p, p ∈ C ↔ -p ∈ C) := by
  have hmono := strictMonoOn_Ici_three
  have hanti := strictAntiOn_Ioc_zero_three
  exact ⟨strictMonoOn_Iic_neg_three.mono Iio_subset_Iic_self,
    strictAntiOn_Ico_neg_three_zero.mono Ioo_subset_Ico_self,
    hanti.mono Ioo_subset_Ioc_self, hmono.mono Ioi_subset_Ici_self,
    setOf_isLocalMax, by rw [f_neg, f_three], setOf_isLocalMin, f_three,
    tendsto_f_zero_right, tendsto_f_zero_left, tendsto_f_sub_atTop, tendsto_f_sub_atBot,
    mem_C_iff_neg_mem_C⟩

/-- a₁ = 1。 -/
theorem seqA_one {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a) :
    a 1 = 1 :=
  congrArg Prod.fst ((ha 1 le_rfl).symm.trans h.1)

/-- A_n は C 上の点なので a_n ≠ 0。 -/
theorem seqA_ne_zero {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a) :
    ∀ n ≥ 1, a n ≠ 0 := by
  intro n hn
  obtain rfl | ⟨m, hm, rfl⟩ : n = 1 ∨ ∃ m ≥ 1, n = m + 1 := by
    rcases hn.eq_or_lt with h1 | h1
    · exact .inl h1.symm
    · exact .inr ⟨n - 1, by omega, by omega⟩
  · rw [seqA_one h ha]
    exact one_ne_zero
  · have hC := (h.2 m hm).2.1.1
    rwa [ha (m + 1) hn] at hC

/-- B_n の座標は (a_n, a_n/2) で，これが A_{n+1} での C の接線の上にある。 -/
theorem mem_tangent_seqA {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a)
    {n : ℕ} (hn : 1 ≤ n) :
    (a n, 1 / 2 * a n) ∈ tangent (a (n + 1), f (a (n + 1))) := by
  obtain ⟨hB, -, hT⟩ := h.2 n hn
  rw [ha n hn, vertical_inter_L, singleton_eq_singleton_iff] at hB
  rwa [← hB, ha (n + 1) (by omega)] at hT

/-- n ≧ 1 のとき (1/2)^{n-1} = 2^{1-n}。 -/
theorem half_pow_eq {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ (n - 1) = 2 ^ (1 - (n : ℤ)) := by
  rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_sub hn, Nat.cast_one, neg_sub]

/-- (2)(i) a_{n+1} = a_n/2 であり，一般項は a_n = 2^{1-n}（n = 1，2，3，…）。 -/
theorem part2_1 {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a) :
    (∀ n ≥ 1, a (n + 1) = a n / 2) ∧ ∀ n ≥ 1, a n = 2 ^ (1 - (n : ℤ)) := by
  have hsucc : ∀ n ≥ 1, a (n + 1) = a n / 2 := fun n hn ↦
    eq_half_of_mem_tangent (seqA_ne_zero h ha (n + 1) (by omega)) (mem_tangent_seqA h ha hn)
  refine ⟨hsucc, fun n hn ↦ ?_⟩
  have hgeom := NyushiMath.eq_mul_pow_of_succ_of_one_le (a := a) (r := 1 / 2)
    (fun n hn ↦ by rw [hsucc n hn]; ring) hn
  rw [hgeom, seqA_one h ha, one_mul, half_pow_eq hn]

/-- n ≧ 1 のとき b_n = (2n - 1)(2n + 1)。 -/
theorem b_eq {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a)
    {n : ℕ} (hn : 1 ≤ n) : b a n = (2 * n - 1) * (2 * n + 1) := by
  have hlog (m : ℕ) (hm : 1 ≤ m) : logb 2 (a m) = 1 - m := by
    rw [(part2_1 h ha).2 m hm, ← rpow_intCast, logb_rpow two_pos (by norm_num)]
    push_cast
    rfl
  rw [b, hlog _ (by omega), hlog _ (by omega)]
  push_cast
  ring

/-- 部分和は Σ_{n=1}^N 1/b_n = (1/2)(1 - 1/(2N + 1))
（1/b_n = (1/2){1/(2n - 1) - 1/(2n + 1)} の和）。 -/
theorem sum_one_div_b {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a)
    (N : ℕ) : ∑ n ∈ Finset.range N, 1 / b a (n + 1) = 1 / 2 * (1 - 1 / (2 * N + 1)) := by
  have hterm (n : ℕ) : 1 / b a (n + 1) =
      1 / 2 * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by
    have h₁ : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h₃ : 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 := by ring
    rw [b_eq h ha (by omega)]
    push_cast
    rw [h₃]
    field_simp
    ring
  simp only [hterm, ← Finset.mul_sum]
  rw [Finset.sum_range_sub' fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1)]
  norm_num

/-- (2)(ii) 無限級数 Σ_{n=1}^∞ 1/b_n の和は 1/2。 -/
theorem part2_2 {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a) :
    HasSum (fun n : ℕ ↦ 1 / b a (n + 1)) (1 / 2) := by
  have hnonneg (n : ℕ) : 0 ≤ 1 / b a (n + 1) := by
    rw [b_eq h ha (by omega)]
    push_cast
    have : 0 ≤ 2 * ((n : ℝ) + 1) - 1 := by linarith [n.cast_nonneg (α := ℝ)]
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  simp only [sum_one_div_b h ha]
  have hden : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have h := ((hden.const_div_atTop 1).const_sub 1).const_mul (1 / 2)
  rwa [sub_zero, mul_one] at h

namespace Alt.Algebraic

/-- x，y ≠ 0 のとき f(y) - f(x) = (y - x)(xy - 9)/(2xy)。 -/
theorem f_sub_f {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    f y - f x = (y - x) * (x * y - 9) / (2 * (x * y)) := by
  unfold f
  field_simp
  ring

/-- xy > 9 となる x < y では f(x) < f(y)。 -/
theorem f_lt_f {x y : ℝ} (hxy : x < y) (h : 9 < x * y) : f x < f y := by
  have h0 : x * y ≠ 0 := by positivity
  rw [← sub_pos, f_sub_f (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  exact div_pos (mul_pos (sub_pos.2 hxy) (sub_pos.2 h)) (by linarith)

/-- 0 < xy < 9 となる x < y では f(y) < f(x)。 -/
theorem f_gt_f {x y : ℝ} (hxy : x < y) (h0 : 0 < x * y) (h : x * y < 9) : f y < f x := by
  rw [← sub_neg, f_sub_f (left_ne_zero_of_mul h0.ne') (right_ne_zero_of_mul h0.ne')]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hxy) (sub_neg.2 h)) (by linarith)

/-- f は x > 3 で増加する。 -/
theorem strictMonoOn_Ioi_three : StrictMonoOn f (Ioi 3) := fun x hx y hy hxy ↦
  f_lt_f hxy (by rw [mem_Ioi] at hx hy; nlinarith)

/-- f は 0 < x < 3 で減少する。 -/
theorem strictAntiOn_Ioo_zero_three : StrictAntiOn f (Ioo 0 3) := fun x hx y hy hxy ↦
  f_gt_f hxy (mul_pos hx.1 hy.1) (by nlinarith [hx.1, hx.2, hy.1, hy.2])

/-- f は x < -3 で増加する。 -/
theorem strictMonoOn_Iio_neg_three : StrictMonoOn f (Iio (-3)) := fun x hx y hy hxy ↦
  f_lt_f hxy (by rw [mem_Iio] at hx hy; nlinarith)

/-- f は -3 < x < 0 で減少する。 -/
theorem strictAntiOn_Ioo_neg_three_zero : StrictAntiOn f (Ioo (-3) 0) := fun x hx y hy hxy ↦
  f_gt_f hxy (mul_pos_of_neg_of_neg hx.2 hy.2) (by nlinarith [hx.1, hx.2, hy.1, hy.2])

/-- 相加平均と相乗平均の関係：x > 0 で f(x) = (x + 9/x)/2 ≧ √(x・9/x) = 3
（差をとると f(x) - 3 = (x - 3)²/(2x) ≧ 0）。 -/
theorem three_le_f {x : ℝ} (hx : 0 < x) : 3 ≤ f x := by
  have h : f x - 3 = (x - 3) ^ 2 / (2 * x) := by
    unfold f
    field_simp
    ring
  have : 0 ≤ (x - 3) ^ 2 / (2 * x) := by positivity
  linarith

/-- 開区間で狭義単調な関数はその区間で極小にならない。よって f が極小となるのは x = 3 だけ
（x = -3 では左側の値のほうが小さい）。 -/
theorem setOf_isLocalMin : {x | x ≠ 0 ∧ IsLocalMin f x} = {3} := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    by_contra hx3
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rcases le_or_gt x (-3) with h3 | h3
      · refine NyushiMath.not_isLocalMin_of_left ?_ h
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [mem_Iio] at hy
        exact f_lt_f hy (by nlinarith)
      · refine NyushiMath.not_isLocalMin_of_right ?_ h
        filter_upwards [Ioo_mem_nhdsGT hneg] with y hy
        exact strictAntiOn_Ioo_neg_three_zero ⟨h3, hneg⟩ ⟨h3.trans hy.1, hy.2⟩ hy.1
    · rcases lt_or_gt_of_ne hx3 with h3 | h3
      · refine NyushiMath.not_isLocalMin_of_right ?_ h
        filter_upwards [Ioo_mem_nhdsGT h3] with y hy
        exact strictAntiOn_Ioo_zero_three ⟨hpos, h3⟩ ⟨hpos.trans hy.1, hy.2⟩ hy.1
      · refine NyushiMath.not_isLocalMin_of_left ?_ h
        filter_upwards [Ioo_mem_nhdsLT h3] with y hy
        exact strictMonoOn_Ioi_three hy.1 h3 hy.2
  · rintro rfl
    refine ⟨three_ne_zero, ?_⟩
    filter_upwards [Ioi_mem_nhds (three_pos : (0 : ℝ) < 3)] with x hx
    rw [f_three]
    exact three_le_f hx

/-- 原点対称なので，f が極大となるのは x = -3 だけ。 -/
theorem setOf_isLocalMax : {x | x ≠ 0 ∧ IsLocalMax f x} = {-3} := by
  ext x
  have h := Set.ext_iff.1 setOf_isLocalMin (-x)
  simp only [mem_ofPred_eq, mem_singleton_iff, neg_ne_zero] at h ⊢
  rw [isLocalMax_iff_isLocalMin_neg, h, neg_eq_iff_eq_neg]

/-- (1) 別解（微分を使わず，差 f(y) - f(x) の因数分解と相加・相乗平均の関係）：
f の増減，極値，漸近線と C の対称性。 -/
theorem part1 :
    StrictMonoOn f (Iio (-3)) ∧ StrictAntiOn f (Ioo (-3) 0) ∧
      StrictAntiOn f (Ioo 0 3) ∧ StrictMonoOn f (Ioi 3) ∧
      {x | x ≠ 0 ∧ IsLocalMax f x} = {-3} ∧ f (-3) = -3 ∧
      {x | x ≠ 0 ∧ IsLocalMin f x} = {3} ∧ f 3 = 3 ∧
      Tendsto f (𝓝[>] 0) atTop ∧ Tendsto f (𝓝[<] 0) atBot ∧
      Tendsto (fun x ↦ f x - x / 2) atTop (𝓝 0) ∧ Tendsto (fun x ↦ f x - x / 2) atBot (𝓝 0) ∧
      (∀ p, p ∈ C ↔ -p ∈ C) := by
  exact ⟨strictMonoOn_Iio_neg_three, strictAntiOn_Ioo_neg_three_zero,
    strictAntiOn_Ioo_zero_three, strictMonoOn_Ioi_three,
    setOf_isLocalMax, by rw [f_neg, f_three], setOf_isLocalMin, f_three,
    tendsto_f_zero_right, tendsto_f_zero_left, tendsto_f_sub_atTop, tendsto_f_sub_atBot,
    mem_C_iff_neg_mem_C⟩

end Alt.Algebraic

namespace Alt.Discriminant

/-- 直線 y = mx + n が x = t で C に接するなら，C と直線の共有点の x 座標の方程式
(1/2 - m)x² - nx + 9/2 = 0 は x = t を重解にもつ。 -/
theorem eq_mul_sq_of_tangent {t m n : ℝ} (ht : t ≠ 0) (hm : deriv f t = m)
    (hn : f t = m * t + n) (x : ℝ) :
    (1 / 2 - m) * x ^ 2 - n * x + 9 / 2 = (1 / 2 - m) * (x - t) ^ 2 := by
  -- 傾きが等しいことから (1/2 - m)t² = 9/2
  have hk : (1 / 2 - m) * t ^ 2 = 9 / 2 := by
    rw [← hm, (hasDerivAt_f ht).deriv]
    field_simp
    ring
  -- (t, f(t)) を通ることから nt = 9 = 2(1/2 - m)t²
  have hf : t * f t = 1 / 2 * t ^ 2 + 9 / 2 := by
    unfold f
    field_simp
  have hnt : n = 2 * (1 / 2 - m) * t :=
    mul_left_cancel₀ ht (by linear_combination -t * hn + hf - hk)
  rw [hnt]
  linear_combination -hk

/-- 直線 y = mx + n が C に接するなら，共有点の方程式 (1/2 - m)x² - nx + 9/2 = 0 は重解をもつので，
x² の係数は 0 でなく，判別式は 0。 -/
theorem discrim_eq_zero_of_tangent {t m n : ℝ} (ht : t ≠ 0) (hm : deriv f t = m)
    (hn : f t = m * t + n) :
    1 / 2 - m ≠ 0 ∧ n ^ 2 - 4 * (1 / 2 - m) * (9 / 2) = 0 := by
  have h := eq_mul_sq_of_tangent ht hm hn
  -- 両辺の係数を比べる
  have h₀ : 9 / 2 = (1 / 2 - m) * t ^ 2 := by linear_combination h 0
  have h₁ : n = 2 * (1 / 2 - m) * t := by linear_combination h 0 - h 1
  refine ⟨fun hk ↦ ?_, by rw [h₀, h₁]; ring⟩
  rw [hk] at h₀
  norm_num at h₀

/-- 点 (s, s/2) を通る傾き m の直線 y = mx + (1/2 - m)s が C に接するなら，共有点の方程式は
(1/2 - m)x² - (1/2 - m)sx + 9/2 = 0 で，判別式が 0 なので，接点の x 座標は重解
t = (1/2 - m)s/(2(1/2 - m)) = s/2。 -/
theorem eq_half_of_mem_tangent {s t : ℝ} (ht : t ≠ 0)
    (h : (s, 1 / 2 * s) ∈ tangent (t, f t)) : t = s / 2 := by
  obtain ⟨m, hm⟩ : ∃ m, deriv f t = m := ⟨_, rfl⟩
  simp only [tangent, mem_ofPred_eq, hm] at h
  have hn : f t = m * t + (1 / 2 - m) * s := by linear_combination -h
  obtain ⟨hk, hD⟩ := discrim_eq_zero_of_tangent ht hm hn
  have hroot := eq_mul_sq_of_tangent ht hm hn t
  rw [sub_self, zero_pow two_ne_zero, mul_zero] at hroot
  -- 判別式が 0 なので，方程式は {2(1/2 - m)x - (1/2 - m)s}² = 0 と書ける
  have hsq : ((1 / 2 - m) * (2 * t - s)) ^ 2 = 0 := by
    linear_combination 4 * (1 / 2 - m) * hroot + hD
  have := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)).resolve_left hk
  linarith

/-- (2)(i) 別解（判別式）：B_n を通る直線と C の共有点の x 座標の2次方程式が重解をもつことから，
a_{n+1} = a_n/2，a_n = 2^{1-n}。 -/
theorem part2_1 {A B : ℕ → ℝ × ℝ} {a : ℕ → ℝ} (h : Setting A B) (ha : IsSeqA A a) :
    (∀ n ≥ 1, a (n + 1) = a n / 2) ∧ ∀ n ≥ 1, a n = 2 ^ (1 - (n : ℤ)) := by
  have hsucc : ∀ n ≥ 1, a (n + 1) = a n / 2 := fun n hn ↦
    eq_half_of_mem_tangent (seqA_ne_zero h ha (n + 1) (by omega)) (mem_tangent_seqA h ha hn)
  refine ⟨hsucc, fun n hn ↦ ?_⟩
  have hgeom := NyushiMath.eq_mul_pow_of_succ_of_one_le (a := a) (r := 1 / 2)
    (fun n hn ↦ by rw [hsucc n hn]; ring) hn
  rw [hgeom, seqA_one h ha, one_mul, half_pow_eq hn]

end Alt.Discriminant

end NyushiMath.OMPU.Y2025.LateMedicine.Problem01
