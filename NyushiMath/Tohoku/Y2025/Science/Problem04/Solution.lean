module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 東北大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = n log x（定義域は x > 0）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := n * log x

/-- 関数 g(x) = a xⁿ。 -/
def g (n : ℕ) (a x : ℝ) : ℝ := a * x ^ n

/-- 曲線 y = h(x) の x = t における接線：点 (t, h(t)) を通り，傾きが微分係数 h'(t) の直線。 -/
noncomputable def tangent (h : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv h t * (X.1 - t) + h t}

/-- 条件：曲線 y = f(x) と y = g(x) が x = t（t > 0）に共有点をもち，その共有点における
2つの曲線の接線が一致する。 -/
def CommonTangent (n : ℕ) (a t : ℝ) : Prop :=
  0 < t ∧ f n t = g n a t ∧ tangent (f n) t = tangent (g n a) t

/-- 曲線 y = f(x)（x > 0 の部分）。 -/
def curveF (n : ℕ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = f n p.1}

/-- 曲線 y = g(x)。 -/
def curveG (n : ℕ) (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = g n a p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 2つの曲線と x 軸で囲まれた部分：2つの曲線，x 軸のどれの上にもない点のうち，これらを横切らずに
行ける範囲（和集合の補集合の連結成分）が有界であるもの全体。境界は含めない（面積は変わらない）。 -/
def region (n : ℕ) (a : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∉ curveF n ∪ curveG n a ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (curveF n ∪ curveG n a ∪ xAxis)ᶜ p)}

/-- 囲まれた部分の面積。 -/
noncomputable def area (n : ℕ) (a : ℝ) : ℝ := (volume (region n a)).toReal

/-- t > 0 のとき f'(t) = n/t。 -/
theorem deriv_f (n : ℕ) {t : ℝ} (ht : 0 < t) : deriv (f n) t = n / t := by
  have h := ((hasDerivAt_log ht.ne').const_mul (n : ℝ)).deriv
  rw [show (fun x ↦ (n : ℝ) * log x) = f n from rfl] at h
  rw [h, div_eq_mul_inv]

/-- g'(t) = a n tⁿ⁻¹。 -/
theorem deriv_g (n : ℕ) (a t : ℝ) : deriv (g n a) t = a * (n * t ^ (n - 1)) := by
  have h := ((hasDerivAt_pow n t).const_mul a).deriv
  rw [show (fun x ↦ a * x ^ n) = g n a from rfl] at h
  exact h

/-- 2曲線が x = t に共有点をもつとき，そこでの接線が一致するのは微分係数が等しいとき。 -/
theorem tangent_eq_iff {h k : ℝ → ℝ} {t : ℝ} (hhk : h t = k t) :
    tangent h t = tangent k t ↔ deriv h t = deriv k t := by
  constructor
  · intro heq
    have hmem : ((t + 1, deriv h t * (t + 1 - t) + h t) : ℝ × ℝ) ∈ tangent k t := by
      rw [← heq]
      rfl
    change deriv h t * (t + 1 - t) + h t = deriv k t * (t + 1 - t) + k t at hmem
    rw [hhk] at hmem
    linarith
  · intro hd
    unfold tangent
    rw [hd, hhk]

/-- 条件は f(t) = g(t)，f'(t) = g'(t)，すなわち n log t = a tⁿ，n/t = a n tⁿ⁻¹（t > 0）。 -/
theorem commonTangent_iff (n : ℕ) (a t : ℝ) :
    CommonTangent n a t ↔
      0 < t ∧ n * log t = a * t ^ n ∧ (n : ℝ) / t = a * (n * t ^ (n - 1)) := by
  constructor
  · rintro ⟨ht, hfg, htan⟩
    rw [tangent_eq_iff hfg, deriv_f n ht, deriv_g] at htan
    exact ⟨ht, hfg, htan⟩
  · rintro ⟨ht, hfg, hd⟩
    refine ⟨ht, hfg, ?_⟩
    rw [tangent_eq_iff hfg, deriv_f n ht, deriv_g]
    exact hd

/-- t > 0 のとき，n/t = a n tⁿ⁻¹ ⟺ a tⁿ = 1。 -/
theorem slope_eq_iff {n : ℕ} (hn : 0 < n) {a t : ℝ} (ht : 0 < t) :
    (n : ℝ) / t = a * (n * t ^ (n - 1)) ↔ a * t ^ n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpow : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [div_eq_iff ht.ne', hpow,
    show a * (n * t ^ (n - 1)) * t = n * (a * (t ^ (n - 1) * t)) by ring]
  constructor
  · intro h
    exact (mul_eq_left₀ hn').1 h.symm
  · intro h
    rw [h, mul_one]

/-- t > 0 のとき，n log t = 1 ⟺ t = e^(1/n)。 -/
theorem log_eq_one_iff {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    n * log t = 1 ↔ t = exp (1 / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    rw [← exp_log ht, show log t = 1 / n by field_simp; linarith]
  · rintro rfl
    rw [log_exp]
    field_simp

/-- a (e^(1/n))ⁿ = 1 ⟺ a = 1/e。 -/
theorem mul_exp_pow_eq_one_iff {n : ℕ} (hn : 0 < n) (a : ℝ) :
    a * exp (1 / n) ^ n = 1 ↔ a = 1 / exp 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← exp_nat_mul, mul_one_div_cancel hn', eq_div_iff (exp_pos 1).ne']

/-- 条件は t = e^(1/n)，a = 1/e と同値。 -/
theorem commonTangent_iff_eq {n : ℕ} (hn : 0 < n) (a t : ℝ) :
    CommonTangent n a t ↔ t = exp (1 / n) ∧ a = 1 / exp 1 := by
  rw [commonTangent_iff]
  constructor
  · rintro ⟨ht, hfg, hd⟩
    rw [slope_eq_iff hn ht] at hd
    rw [hd, log_eq_one_iff hn ht] at hfg
    subst hfg
    exact ⟨rfl, (mul_exp_pow_eq_one_iff hn a).1 hd⟩
  · rintro ⟨rfl, rfl⟩
    have hd : 1 / exp 1 * exp (1 / n) ^ n = 1 := (mul_exp_pow_eq_one_iff hn _).2 rfl
    refine ⟨exp_pos _, ?_, (slope_eq_iff hn (exp_pos _)).2 hd⟩
    rw [hd, log_eq_one_iff hn (exp_pos _)]

/-- (1) 2曲線が共有点をもち，そこで接線が一致するのは a = 1/e のときである。 -/
theorem part1 (n : ℕ) (hn : 0 < n) (a : ℝ) (_ha : 0 < a) :
    (∃ t, CommonTangent n a t) ↔ a = 1 / exp 1 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ((commonTangent_iff_eq hn a t).1 ht).2
  · intro ha'
    exact ⟨exp (1 / n), (commonTangent_iff_eq hn a _).2 ⟨rfl, ha'⟩⟩

/-- a = 1/e のとき，h(x) = g(x) - f(x) の導関数は h'(x) = n xⁿ⁻¹/e - n/x（x > 0）。 -/
theorem hasDerivAt_g_sub_f (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ g n (1 / exp 1) x - f n x)
      (1 / exp 1 * (n * x ^ (n - 1)) - n * x⁻¹) x :=
  ((hasDerivAt_pow n x).const_mul _).sub ((hasDerivAt_log hx.ne').const_mul _)

/-- h'(x) = n(xⁿ - e)/(e x)（x > 0）。 -/
theorem g_sub_f_deriv_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    1 / exp 1 * (n * x ^ (n - 1)) - n * x⁻¹ = n * (x ^ n - exp 1) / (exp 1 * x) := by
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  have hx' : x ≠ 0 := hx.ne'
  have hpow : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp

/-- (e^(1/n))ⁿ = e。 -/
theorem exp_one_div_pow {n : ℕ} (hn : 0 < n) : exp (1 / n) ^ n = exp 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← exp_nat_mul, mul_one_div_cancel hn']

/-- 0 < x < e^(1/n) では xⁿ < e より h'(x) < 0 なので，h は 0 < x ≤ e^(1/n) で減少する。 -/
theorem g_sub_f_antitoneOn {n : ℕ} (hn : 0 < n) :
    AntitoneOn (fun x ↦ g n (1 / exp 1) x - f n x) (Set.Ioc 0 (exp (1 / n))) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (fun x hx ↦ (hasDerivAt_g_sub_f n hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_g_sub_f n (interior_subset hx : x ∈ Set.Ioc _ _).1).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [g_sub_f_deriv_eq hn hx.1]
  have hxn : x ^ n ≤ exp 1 := by
    rw [← exp_one_div_pow hn]
    exact pow_le_pow_left₀ hx.1.le hx.2.le n
  have hpos : 0 < exp 1 * x := mul_pos (exp_pos 1) hx.1
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.2 hxn)) hpos.le

/-- x > e^(1/n) では xⁿ > e より h'(x) > 0 なので，h は x ≥ e^(1/n) で増加する。 -/
theorem g_sub_f_monotoneOn {n : ℕ} (hn : 0 < n) :
    MonotoneOn (fun x ↦ g n (1 / exp 1) x - f n x) (Set.Ici (exp (1 / n))) := by
  have ht : 0 < exp (1 / (n : ℝ)) := exp_pos _
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx ↦ (hasDerivAt_g_sub_f n (ht.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_g_sub_f n
      (ht.trans_le (interior_subset hx : x ∈ Set.Ici _))).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := ht.trans hx
  rw [g_sub_f_deriv_eq hn hx0]
  have hxn : exp 1 ≤ x ^ n := by
    rw [← exp_one_div_pow hn]
    exact pow_le_pow_left₀ ht.le hx.le n
  have hpos : 0 < exp 1 * x := mul_pos (exp_pos 1) hx0
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hxn)) hpos.le

/-- 共有点 x = e^(1/n) で h(e^(1/n)) = 0。 -/
theorem g_sub_f_at_tangent {n : ℕ} (hn : 0 < n) :
    g n (1 / exp 1) (exp (1 / n)) - f n (exp (1 / n)) = 0 :=
  sub_eq_zero.2 ((commonTangent_iff_eq hn _ _).2 ⟨rfl, rfl⟩).2.1.symm

/-- a = 1/e のとき，x > 0 で h(x) = g(x) - f(x) ≥ h(e^(1/n)) = 0，すなわち f(x) ≤ g(x)。 -/
theorem f_le_g (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) : f n x ≤ g n (1 / exp 1) x := by
  have ht : 0 < exp (1 / (n : ℝ)) := exp_pos _
  have h0 := g_sub_f_at_tangent hn
  rcases le_total x (exp (1 / n)) with h | h
  · have hh := g_sub_f_antitoneOn hn ⟨hx, h⟩ ⟨ht, le_rfl⟩ h
    dsimp only at hh
    linarith
  · have hh := g_sub_f_monotoneOn hn (Set.mem_Ici.2 le_rfl) h h
    dsimp only at hh
    linarith

/-- y = f(max(x, 1)) は連続。 -/
theorem continuous_f_max (n : ℕ) : Continuous fun x ↦ f n (max x 1) := by
  unfold f
  exact continuous_const.mul ((continuous_id.max continuous_const).log fun x ↦
    (zero_lt_one.trans_le (le_max_right x 1)).ne')

/-- 2つの曲線，x 軸のどれの上にもない点 p は，p.1 > 0 なら p.2 ≠ f(p.1)，p.2 ≠ g(p.1)，p.2 ≠ 0 を
満たす点。 -/
theorem notMem_iff {n : ℕ} {a : ℝ} {p : ℝ × ℝ} :
    p ∉ curveF n ∪ curveG n a ∪ xAxis ↔
      (0 < p.1 → p.2 ≠ f n p.1) ∧ p.2 ≠ g n a p.1 ∧ p.2 ≠ 0 := by
  simp only [curveF, curveG, xAxis, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, ne_eq,
    and_assoc]

/-- 0 < x < e^(1/n) では xⁿ < e より h'(x) < 0 なので，h は 0 < x ≤ e^(1/n) で狭義に減少する。 -/
theorem g_sub_f_strictAntiOn {n : ℕ} (hn : 0 < n) :
    StrictAntiOn (fun x ↦ g n (1 / exp 1) x - f n x) (Set.Ioc 0 (exp (1 / n))) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc _ _)
    (fun x hx ↦ (hasDerivAt_g_sub_f n hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_g_sub_f n (interior_subset hx : x ∈ Set.Ioc _ _).1).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [g_sub_f_deriv_eq hn hx.1]
  have hxn : x ^ n < exp 1 := by
    rw [← exp_one_div_pow hn]
    exact pow_lt_pow_left₀ hx.2 hx.1.le hn.ne'
  have hpos : 0 < exp 1 * x := mul_pos (exp_pos 1) hx.1
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by exact_mod_cast hn) (sub_neg.2 hxn)) hpos

/-- x > e^(1/n) では xⁿ > e より h'(x) > 0 なので，h は x ≥ e^(1/n) で狭義に増加する。 -/
theorem g_sub_f_strictMonoOn {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (fun x ↦ g n (1 / exp 1) x - f n x) (Set.Ici (exp (1 / n))) := by
  have ht : 0 < exp (1 / (n : ℝ)) := exp_pos _
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (fun x hx ↦ (hasDerivAt_g_sub_f n (ht.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_g_sub_f n
      (ht.trans_le (interior_subset hx : x ∈ Set.Ici _))).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := ht.trans hx
  rw [g_sub_f_deriv_eq hn hx0]
  have hxn : exp 1 < x ^ n := by
    rw [← exp_one_div_pow hn]
    exact pow_lt_pow_left₀ hx ht.le hn.ne'
  have hpos : 0 < exp 1 * x := mul_pos (exp_pos 1) hx0
  exact div_pos (mul_pos (by exact_mod_cast hn) (sub_pos.2 hxn)) hpos

/-- a = 1/e のとき，x > 0，x ≠ e^(1/n) で h(x) = g(x) - f(x) > h(e^(1/n)) = 0，すなわち
f(x) < g(x)（h は 0 < x ≤ e^(1/n) で狭義に減少，x ≥ e^(1/n) で狭義に増加）。 -/
theorem f_lt_g {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) (hxt : x ≠ exp (1 / n)) :
    f n x < g n (1 / exp 1) x := by
  have ht : 0 < exp (1 / (n : ℝ)) := exp_pos _
  have h0 := g_sub_f_at_tangent hn
  rcases lt_or_gt_of_ne hxt with h | h
  · have hh := g_sub_f_strictAntiOn hn ⟨hx, h.le⟩ ⟨ht, le_rfl⟩ h
    dsimp only at hh
    linarith
  · have hh := g_sub_f_strictMonoOn hn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h
    dsimp only at hh
    linarith

/-- f(max(x, 1)) ≥ 0（log(max(x, 1)) ≥ log 1 = 0）。 -/
theorem f_max_nonneg (n : ℕ) (x : ℝ) : 0 ≤ f n (max x 1) := by
  unfold f
  exact mul_nonneg (Nat.cast_nonneg n) (log_nonneg (le_max_right x 1))

/-- 0 < x < e^(1/n) で f(max(x, 1)) < y < g(x) の部分は，2つの曲線，x 軸のどれとも交わらない
（y > f(max(x, 1)) ≥ 0，x ≤ 1 では f(x) ≤ 0 < y）。 -/
theorem regionBetween_subset {n : ℕ} :
    regionBetween (fun x ↦ f n (max x 1)) (g n (1 / exp 1)) (Set.Ioo 0 (exp (1 / n))) ⊆
      (curveF n ∪ curveG n (1 / exp 1) ∪ xAxis)ᶜ := by
  rintro ⟨x, y⟩ ⟨⟨hx, -⟩, h₁, h₂⟩
  have h₀ := f_max_nonneg n x
  refine notMem_iff.2 ⟨fun _ ↦ ?_, h₂.ne, (h₀.trans_lt h₁).ne'⟩
  simp only at h₁ ⊢
  rcases le_total x 1 with h | h
  · have : f n x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (log_nonpos hx.le h)
    exact (by linarith : f n x < y).ne'
  · rw [max_eq_left h] at h₁
    exact h₁.ne'

/-- 0 ≤ x ≤ e^(1/n)，f(max(x, 1)) ≤ y ≤ g(x) の点で，2つの曲線，x 軸のどれの上にもないものは，
0 < x < e^(1/n)，f(max(x, 1)) < y < g(x) を満たす（x = 0 なら y = 0，x = e^(1/n) なら
y = f(x) = g(x)，y = f(max(x, 1)) なら x ≤ 1 で y = 0，x > 1 で y = f(x)）。 -/
theorem mem_regionBetween {n : ℕ} (hn : 0 < n) (q : ℝ × ℝ) (hx : q.1 ∈ Set.Icc 0 (exp (1 / n)))
    (hy : q.2 ∈ Set.Icc (f n (max q.1 1)) (g n (1 / exp 1) q.1))
    (hq : q ∈ (curveF n ∪ curveG n (1 / exp 1) ∪ xAxis)ᶜ) :
    q ∈ regionBetween (fun x ↦ f n (max x 1)) (g n (1 / exp 1)) (Set.Ioo 0 (exp (1 / n))) := by
  obtain ⟨x, y⟩ := q
  obtain ⟨hf, hg, h0⟩ := notMem_iff.1 hq
  obtain ⟨hx₀, hxt⟩ := hx
  obtain ⟨h₁, h₂⟩ := hy
  simp only at hf hg h0 hx₀ hxt h₁ h₂
  have hf1 : f n 1 = 0 := by simp [f]
  have hx₀' : 0 < x := lt_of_le_of_ne hx₀ fun h ↦ by
    subst h
    rw [max_eq_right zero_le_one, hf1] at h₁
    have : g n (1 / exp 1) 0 = 0 := by simp [g, hn.ne']
    exact h0 (le_antisymm (this ▸ h₂) h₁)
  refine ⟨⟨hx₀', lt_of_le_of_ne hxt fun h ↦ ?_⟩, lt_of_le_of_ne h₁ fun h ↦ ?_,
    lt_of_le_of_ne h₂ hg⟩
  · subst h
    have h1t : 1 ≤ exp (1 / (n : ℝ)) := one_le_exp (by positivity)
    rw [max_eq_left h1t] at h₁
    have := g_sub_f_at_tangent hn
    exact hg (le_antisymm h₂ (by linarith))
  · simp only at h
    rcases le_total x 1 with hx1 | hx1
    · rw [max_eq_right hx1, hf1] at h
      exact h0 h.symm
    · rw [max_eq_left hx1] at h
      exact hf hx₀' h.symm

/-- x ≤ 0 の点 (x, y)（y ≠ 0，y ≠ g(x)）を含む連結成分は有界でない：λ ≥ 1 として点 (λx, λⁿy) を
とる道は，x ≤ 0 の範囲にあり，g(λx) = λⁿg(x) より曲線 y = g(x) とも x 軸とも交わらない。 -/
theorem not_isBounded_of_nonpos {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : x ≤ 0) (h0 : y ≠ 0)
    (hg : y ≠ g n (1 / exp 1) x) :
    ¬ Bornology.IsBounded
      (connectedComponentIn (curveF n ∪ curveG n (1 / exp 1) ∪ xAxis)ᶜ (x, y)) := by
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun τ ↦ ((1 + τ) * x, (1 + τ) ^ n * y)) (by fun_prop) (by simp) (fun τ hτ ↦ ?_)
    (fun C ↦ ⟨|C| / |y|, by positivity, Or.inr ?_⟩)
  · have hne : (1 + τ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
    refine notMem_iff.2 ⟨fun h ↦ ?_, fun h ↦ hg ?_, mul_ne_zero hne h0⟩
    · simp only at h
      nlinarith
    · simp only [g, mul_pow] at h
      exact mul_left_cancel₀ hne (by rw [h, g]; ring)
  · have hy := abs_pos.2 h0
    have hl : 1 ≤ 1 + |C| / |y| := by linarith [(by positivity : 0 ≤ |C| / |y|)]
    simp only
    rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 + |C| / |y|)]
    have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ hl hn.ne') hy.le
    have h₂ : (1 + |C| / |y|) * |y| = |y| + |C| := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hy.ne']
    linarith [le_abs_self C]

/-- 0 < x，f(x) < y < 0 の点 (x, y) を含む連結成分は有界でない：y 軸まで左へ（y 座標は f より上）
進み，そこから y 軸に沿って下へ進む道がとれる。 -/
theorem not_isBounded_of_f_lt_neg {n : ℕ} {x y : ℝ} (hx : 0 < x) (hf : f n x < y) (hy : y < 0) :
    ¬ Bornology.IsBounded
      (connectedComponentIn (curveF n ∪ curveG n (1 / exp 1) ∪ xAxis)ᶜ (x, y)) := by
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun τ ↦ (max (x - τ) 0, y - max (τ - x) 0)) (by fun_prop) ?_ (fun τ hτ ↦ ?_)
    (fun C ↦ ⟨x + |C|, by positivity, Or.inr ?_⟩)
  · simp [hx.le]
  · have h₂ : y - max (τ - x) 0 < 0 := by linarith [le_max_right (τ - x) 0]
    refine notMem_iff.2 ⟨fun h ↦ ?_, ?_, h₂.ne⟩
    · simp only at h ⊢
      have hτx : τ < x := by
        by_contra! hτx
        rw [max_eq_right (by linarith)] at h
        exact lt_irrefl _ h
      rw [max_eq_left (by linarith : 0 ≤ x - τ)] at h ⊢
      rw [max_eq_right (by linarith : τ - x ≤ 0), sub_zero]
      have : f n (x - τ) ≤ f n x :=
        mul_le_mul_of_nonneg_left (log_le_log h (by linarith)) (Nat.cast_nonneg n)
      exact (by linarith : f n (x - τ) < y).ne'
    · simp only
      have : 0 ≤ g n (1 / exp 1) (max (x - τ) 0) := by
        unfold g
        have := le_max_right (x - τ) 0
        positivity
      exact (by linarith : y - max (τ - x) 0 < g n (1 / exp 1) (max (x - τ) 0)).ne
  · simp only [add_sub_cancel_left, max_eq_left (abs_nonneg C)]
    rw [lt_abs]
    right
    linarith [le_abs_self C]

/-- x > e^(1/n)，f(x) < y < g(x) の点 (x, y) を含む連結成分は有界でない：2曲線の間を，
差 g - f を同じ比 s で分ける点をとりながら右へ進む道がとれる（x > e^(1/n) で 0 < f < g）。 -/
theorem not_isBounded_of_gt {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : exp (1 / n) < x)
    (hf : f n x < y) (hg : y < g n (1 / exp 1) x) :
    ¬ Bornology.IsBounded
      (connectedComponentIn (curveF n ∪ curveG n (1 / exp 1) ∪ xAxis)ᶜ (x, y)) := by
  have ht1 : 1 ≤ exp (1 / (n : ℝ)) := one_le_exp (by positivity)
  have hx0 : 0 < x := by linarith
  set s := (y - f n x) / (g n (1 / exp 1) x - f n x) with hs
  have hd : 0 < g n (1 / exp 1) x - f n x := by linarith
  have hs₀ : 0 < s := div_pos (by linarith) hd
  have hs₁ : s < 1 := by rw [hs, div_lt_one hd]; linarith
  have hX : Continuous fun τ : ℝ ↦ x + |τ| := continuous_const.add continuous_abs
  have hc : Continuous fun τ : ℝ ↦ f n (x + |τ|) := continuous_const.mul
    (hX.log fun τ ↦ (add_pos_of_pos_of_nonneg hx0 (abs_nonneg τ)).ne')
  have hgc : Continuous (g n (1 / exp 1)) := by unfold g; fun_prop
  refine NyushiMath.not_isBounded_connectedComponentIn_of_path
    (fun τ ↦ (x + |τ|, f n (x + |τ|) + s * (g n (1 / exp 1) (x + |τ|) - f n (x + |τ|))))
    (hX.prodMk (hc.add (continuous_const.mul ((hgc.comp hX).sub hc)))) ?_ (fun τ hτ ↦ ?_)
    (fun C ↦ ⟨|C| + |x| + 1, by positivity, Or.inl ?_⟩)
  · simp only [abs_zero, add_zero, Prod.mk.injEq, true_and]
    rw [hs, div_mul_cancel₀ _ hd.ne']
    ring
  · rw [abs_of_nonneg hτ]
    have hx' : exp (1 / n) < x + τ := by linarith
    have hD : 0 < g n (1 / exp 1) (x + τ) - f n (x + τ) :=
      sub_pos.2 (f_lt_g hn (by linarith) hx'.ne')
    have hfp : 0 < f n (x + τ) := by
      unfold f
      exact mul_pos (by exact_mod_cast hn) (log_pos (by linarith))
    have e₁ := mul_pos hs₀ hD
    have e₂ := mul_pos (sub_pos.2 hs₁) hD
    refine notMem_iff.2 ⟨fun _ ↦ ?_, ?_, ?_⟩ <;> simp only
    · exact (by linarith : f n (x + τ) <
        f n (x + τ) + s * (g n (1 / exp 1) (x + τ) - f n (x + τ))).ne'
    · exact (by linarith : f n (x + τ) + s * (g n (1 / exp 1) (x + τ) - f n (x + τ)) <
        g n (1 / exp 1) (x + τ)).ne
    · exact (by linarith : 0 <
        f n (x + τ) + s * (g n (1 / exp 1) (x + τ) - f n (x + τ))).ne'
  · simp only
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |C| + |x| + 1), lt_abs]
    left
    linarith [le_abs_self C, neg_abs_le x]

/-- 0 < x < e^(1/n)，f(max(x, 1)) < y < g(x) の部分の外にあり，2つの曲線，x 軸のどれの上にもない
点 (x, y) を含む連結成分は有界でない：x ≤ 0 なら上の道，x > 0 では，g より上なら上向き，
f より下で y < 0 なら下向き，f より下で y > 0 なら右向きの半直線，f < y < 0 なら y 軸を越える道，
f < y < g で y > 0 なら（x > e^(1/n) となり）2曲線の間を右へ進む道がとれる。 -/
theorem not_isBounded {n : ℕ} (hn : 0 < n) (p : ℝ × ℝ)
    (hpS : p ∉ curveF n ∪ curveG n (1 / exp 1) ∪ xAxis)
    (hR : p ∉ regionBetween (fun x ↦ f n (max x 1)) (g n (1 / exp 1))
      (Set.Ioo 0 (exp (1 / n)))) :
    ¬ Bornology.IsBounded
      (connectedComponentIn (curveF n ∪ curveG n (1 / exp 1) ∪ xAxis)ᶜ p) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hf, hg, h0⟩ := notMem_iff.1 hpS
  simp only at hf hg h0
  rcases le_or_gt x 0 with hx | hx
  · exact not_isBounded_of_nonpos hn hx h0 hg
  have hfg := f_le_g n hn hx
  have hgp : 0 < g n (1 / exp 1) x := by unfold g; positivity
  rcases lt_or_gt_of_ne hg with hg | hg
  swap
  · -- g より上：上向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
      (fun τ hτ ↦ notMem_iff.2 ⟨fun _ ↦ ?_, ?_, ?_⟩) <;> simp only [mul_zero, add_zero, mul_one]
    · exact (by linarith : f n x < y + τ).ne'
    · exact (by linarith : g n (1 / exp 1) x < y + τ).ne'
    · exact (by linarith : 0 < y + τ).ne'
  rcases lt_or_gt_of_ne (hf hx) with hf' | hf' <;> rcases lt_or_gt_of_ne h0 with hy | hy
  · -- f より下で y < 0：下向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
      (fun τ hτ ↦ notMem_iff.2 ⟨fun _ ↦ ?_, ?_, ?_⟩) <;>
      simp only [mul_zero, add_zero, mul_neg, mul_one]
    · exact (by linarith : y + -τ < f n x).ne
    · exact (by linarith : y + -τ < g n (1 / exp 1) x).ne
    · exact (by linarith : y + -τ < 0).ne
  · -- f より下で y > 0：右向きの半直線（f は増加）
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp)
      (fun τ hτ ↦ notMem_iff.2 ⟨fun _ ↦ ?_, ?_, ?_⟩) <;> simp only [mul_zero, add_zero, mul_one]
    · have : f n x ≤ f n (x + τ) :=
        mul_le_mul_of_nonneg_left (log_le_log hx (by linarith)) (Nat.cast_nonneg n)
      exact (by linarith : y < f n (x + τ)).ne
    · have : f n x ≤ f n (x + τ) :=
        mul_le_mul_of_nonneg_left (log_le_log hx (by linarith)) (Nat.cast_nonneg n)
      have := f_le_g n hn (by linarith : 0 < x + τ)
      exact (by linarith : y < g n (1 / exp 1) (x + τ)).ne
    · exact hy.ne'
  · exact not_isBounded_of_f_lt_neg hx hf' hy
  · -- f < y < g で y > 0：0 < x < e^(1/n) では囲まれた部分に入り，x = e^(1/n) では f = g
    have hxt : exp (1 / n) < x := by
      by_contra! hxt
      rcases hxt.lt_or_eq with hxt | rfl
      · refine hR ⟨⟨hx, hxt⟩, ?_, hg⟩
        rcases le_total x 1 with hx1 | hx1
        · simp only
          rw [max_eq_right hx1, show f n 1 = 0 by simp [f]]
          exact hy
        · simp only
          rw [max_eq_left hx1]
          exact hf'
      · have := g_sub_f_at_tangent hn
        linarith
    exact not_isBounded_of_gt hn hxt hf' hg

/-- n > 0，a = 1/e のとき，囲まれた部分は 0 < x < e^(1/n) で f(max(x, 1)) < y < g(x) の部分
（下側は 0 < x ≤ 1 で x 軸，1 ≤ x で y = f(x)）。 -/
theorem region_eq {n : ℕ} (hn : 0 < n) :
    region n (1 / exp 1) =
      regionBetween (fun x ↦ f n (max x 1)) (g n (1 / exp 1)) (Set.Ioo 0 (exp (1 / n))) := by
  have hgc : Continuous (g n (1 / exp 1)) := by unfold g; fun_prop
  refine NyushiMath.enclosed_eq_regionBetween (continuous_f_max n) hgc (fun x hx ↦ ?_)
    regionBetween_subset (mem_regionBetween hn) (not_isBounded hn)
  rcases le_total x 1 with hx1 | hx1
  · rw [max_eq_right hx1, show f n 1 = 0 by simp [f]]
    unfold g
    have := hx.1
    positivity
  · rw [max_eq_left hx1]
    exact f_lt_g hn hx.1 hx.2.ne

/-- 0 ≤ a，1 ≤ t で，1 ≤ x ≤ t において f(x) ≤ g(x) のとき，0 < x < t で
f(max(x, 1)) < y < g(x) の部分の面積は ∫_0^t g(x) dx - ∫_1^t f(x) dx。 -/
theorem area_eq_integral (n : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t)
    (hfg : ∀ x ∈ Set.Icc 1 t, f n x ≤ g n a x) :
    (volume (regionBetween (fun x ↦ f n (max x 1)) (g n a) (Set.Ioo 0 t))).toReal =
      (∫ x in (0 : ℝ)..t, g n a x) - ∫ x in (1 : ℝ)..t, f n x := by
  have hgc : Continuous (g n a) := by unfold g; fun_prop
  have hfc := continuous_f_max n
  have hf1 : f n 1 = 0 := by simp [f]
  rw [NyushiMath.area_regionBetween (zero_le_one.trans ht) hfc.integrableOn_Icc
    hgc.integrableOn_Icc ?_, intervalIntegral.integral_sub (hgc.intervalIntegrable 0 t)
    (hfc.intervalIntegrable 0 t), ← intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable 0 1) (hfc.intervalIntegrable 1 t)]
  · -- 0 ≤ x ≤ 1 では f(max(x, 1)) = f(1) = 0，1 ≤ x ≤ t では f(max(x, 1)) = f(x)。
    have e₁ : ∫ x in (0 : ℝ)..1, f n (max x 1) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_]
      · simp
      · rw [Set.uIcc_of_le zero_le_one] at hx
        simp only [max_eq_right hx.2, hf1]
    have e₂ : ∫ x in (1 : ℝ)..t, f n (max x 1) = ∫ x in (1 : ℝ)..t, f n x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le ht] at hx
      simp only [max_eq_left hx.1]
    rw [e₁, e₂, zero_add]
  · intro x hx
    rcases le_total x 1 with h | h
    · rw [max_eq_right h, hf1]
      unfold g
      exact mul_nonneg ha (pow_nonneg hx.1.le n)
    · rw [max_eq_left h]
      exact hfg x ⟨h, hx.2.le⟩

/-- ∫_0^t g(x) dx = a tⁿ⁺¹/(n + 1)。 -/
theorem integral_g (n : ℕ) (a t : ℝ) :
    ∫ x in (0 : ℝ)..t, g n a x = a * (t ^ (n + 1) / (n + 1)) := by
  unfold g
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

/-- ∫_1^t f(x) dx = n (t log t - t + 1)。 -/
theorem integral_f (n : ℕ) (t : ℝ) :
    ∫ x in (1 : ℝ)..t, f n x = n * (t * log t - t + 1) := by
  unfold f
  rw [intervalIntegral.integral_const_mul, integral_log, log_one]
  ring

/-- (2) 2曲線と x 軸で囲まれた部分の面積は S_n = n²/(n + 1) e^(1/n) - n である。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (t : ℝ) (h : CommonTangent n a t) :
    area n a = (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n := by
  obtain ⟨rfl, rfl⟩ := (commonTangent_iff_eq hn a t).1 h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : 1 ≤ exp (1 / (n : ℝ)) := one_le_exp (by positivity)
  rw [area, region_eq hn,
    area_eq_integral n ha.le h1 fun x hx ↦ f_le_g n hn (zero_lt_one.trans_le hx.1),
    integral_g, integral_f, log_exp, pow_succ, ← exp_nat_mul, mul_one_div_cancel hn']
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp
  ring

/-- n(e^(1/n) - 1) = (e^(1/n) - e⁰)/(1/n - 0) → (eˣ)'(0) = 1（n → ∞）。 -/
theorem tendsto_mul_exp_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (exp (1 / n) - 1)) atTop (𝓝 1) := by
  have hd := (hasDerivAt_exp 0).tendsto_slope_zero_right
  rw [exp_zero] at hd
  have hn : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat,
      eventually_atTop.2 ⟨1, fun n hn ↦ by
        change 0 < 1 / (n : ℝ)
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity⟩⟩
  refine (hd.comp hn).congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  field_simp

/-- (3) (2) で求めた S_n について lim_{n → ∞} S_n = 0 である。 -/
theorem part3 (S : ℕ → ℝ)
    (hS : ∀ n, 0 < n → ∃ a t, 0 < a ∧ CommonTangent n a t ∧ S n = area n a) :
    Tendsto S atTop (𝓝 0) := by
  -- S_n = -n/(n + 1) e^(1/n) + n(e^(1/n) - 1)。
  have hS' : ∀ᶠ n : ℕ in atTop,
      -((n : ℝ) / (n + 1) * exp (1 / n)) + n * (exp (1 / n) - 1) = S n := by
    refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨a, t, ha, h, hSn⟩ := hS n hn
    rw [hSn, part2 n hn a ha t h]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hexp : Tendsto (fun n : ℕ ↦ exp (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_exp.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul hexp).neg.add tendsto_mul_exp_sub_one
  rw [mul_one, neg_add_cancel] at h
  exact h.congr' hS'

namespace Alt.LogInequality

/-- a = 1/e のとき，x > 0 で f(x) ≤ g(x)：不等式 log y ≤ y - 1 に y = xⁿ/e を代入すると
n log x - 1 ≤ xⁿ/e - 1。 -/
theorem f_le_g (n : ℕ) {x : ℝ} (hx : 0 < x) : f n x ≤ g n (1 / exp 1) x := by
  have hy : 0 < x ^ n / exp 1 := by positivity
  have h := log_le_sub_one_of_pos hy
  rw [log_div (pow_pos hx n).ne' (exp_pos 1).ne', log_exp, log_pow] at h
  unfold f g
  linarith [show 1 / exp 1 * x ^ n = x ^ n / exp 1 by ring]

/-- (2) 別解（不等式 log y ≤ y - 1）：2曲線と x 軸で囲まれた部分の面積は
S_n = n²/(n + 1) e^(1/n) - n である。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (t : ℝ) (h : CommonTangent n a t) :
    area n a = (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n := by
  obtain ⟨rfl, rfl⟩ := (commonTangent_iff_eq hn a t).1 h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : 1 ≤ exp (1 / (n : ℝ)) := one_le_exp (by positivity)
  rw [area, region_eq hn, area_eq_integral n ha.le h1 fun x hx ↦
      LogInequality.f_le_g n (zero_lt_one.trans_le hx.1),
    integral_g, integral_f, log_exp, pow_succ, ← exp_nat_mul, mul_one_div_cancel hn']
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp
  ring

end Alt.LogInequality

namespace Alt.IntegralInY

/-- f(max(x, 1)) < y ⟺ 0 < y かつ x < e^(y/n)（n log(max(x, 1)) < y ⟺ max(x, 1) < e^(y/n)）。 -/
theorem f_max_lt_iff {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    f n (max x 1) < y ↔ 0 < y ∧ x < exp (y / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold f
  rw [← lt_div_iff₀' hn', log_lt_iff_lt_exp (zero_lt_one.trans_le (le_max_right x 1)),
    max_lt_iff, one_lt_exp_iff, div_pos_iff_of_pos_right hn', and_comm]

/-- x ≥ 0，y ≥ 0 のとき，a = 1/e で y < g(x) ⟺ (ey)^(1/n) < x
（y = xⁿ/e を x ≥ 0 について解くと x = (ey)^(1/n)）。 -/
theorem lt_g_iff {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y < g n (1 / exp 1) x ↔ (exp 1 * y) ^ (n : ℝ)⁻¹ < x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold g
  rw [one_div_mul_eq_div, lt_div_iff₀' (exp_pos 1),
    rpow_inv_lt_iff_of_pos (mul_nonneg (exp_pos 1).le hy) hx hn', rpow_natCast]

/-- y ≥ 0 で ey ≤ e^y（e^(y - 1) ≥ (y - 1) + 1）より (ey)^(1/n) ≤ e^(y/n)。 -/
theorem rpow_le_exp {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    (exp 1 * y) ^ (n : ℝ)⁻¹ ≤ exp (y / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : exp 1 * y ≤ exp y := by
    have h1 := add_one_le_exp (y - 1)
    rw [sub_add_cancel] at h1
    calc exp 1 * y ≤ exp 1 * exp (y - 1) := mul_le_mul_of_nonneg_left h1 (exp_pos 1).le
      _ = exp y := by rw [← exp_add, add_sub_cancel]
  rw [div_eq_mul_inv, exp_mul]
  exact rpow_le_rpow (mul_nonneg (exp_pos 1).le hy) h (inv_pos.2 hn').le

/-- 0 < x < e^(1/n) で f(max(x, 1)) < y < g(x) の部分（a = 1/e）は，0 < y < 1 で
(ey)^(1/n) < x < e^(y/n) の部分。 -/
theorem regionBetween_eq_swap {n : ℕ} (hn : 0 < n) :
    regionBetween (fun x ↦ f n (max x 1)) (g n (1 / exp 1)) (Set.Ioo 0 (exp (1 / n))) =
      Prod.swap ⁻¹' regionBetween (fun y ↦ (exp 1 * y) ^ (n : ℝ)⁻¹) (fun y ↦ exp (y / n))
        (Set.Ioo 0 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  ext ⟨x, y⟩
  simp only [regionBetween, Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hx, hxt⟩, hf, hg⟩
    obtain ⟨hy, hxe⟩ := (f_max_lt_iff hn x y).1 hf
    -- x < e^(1/n) より y < xⁿ/e < 1。
    have hxn : x ^ n < exp 1 := by
      rw [← exp_one_div_pow hn]
      exact pow_lt_pow_left₀ hxt hx.le hn.ne'
    have hy1 : y < 1 := by
      unfold g at hg
      calc y < 1 / exp 1 * x ^ n := hg
        _ < 1 / exp 1 * exp 1 := by gcongr
        _ = 1 := one_div_mul_cancel (exp_pos 1).ne'
    exact ⟨⟨hy, hy1⟩, (lt_g_iff hn hx.le hy.le).1 hg, hxe⟩
  · rintro ⟨⟨hy, hy1⟩, hl, hu⟩
    have hx : 0 < x := (rpow_pos_of_pos (mul_pos (exp_pos 1) hy) _).trans hl
    have hyt : exp (y / n) < exp (1 / n) := exp_lt_exp.2 (by gcongr)
    exact ⟨⟨hx, hu.trans hyt⟩, (f_max_lt_iff hn x y).2 ⟨hy, hu⟩, (lt_g_iff hn hx.le hy.le).2 hl⟩

/-- 面積を y で積分すると ∫_0^1 e^(y/n) dy - ∫_0^1 (ey)^(1/n) dy。 -/
theorem area_eq_integral {n : ℕ} (hn : 0 < n) :
    area n (1 / exp 1) =
      (∫ y in (0 : ℝ)..1, exp (y / n)) - ∫ y in (0 : ℝ)..1, (exp 1 * y) ^ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfc : Continuous fun y : ℝ ↦ (exp 1 * y) ^ (n : ℝ)⁻¹ :=
    (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (inv_pos.2 hn').le
  have hgc : Continuous fun y : ℝ ↦ exp (y / n) := by fun_prop
  rw [area, region_eq hn, IntegralInY.regionBetween_eq_swap hn, Measure.volume_eq_prod,
    (Measure.measurePreserving_swap).measure_preimage (measurableSet_regionBetween
      hfc.measurable hgc.measurable measurableSet_Ioo).nullMeasurableSet,
    ← Measure.volume_eq_prod,
    NyushiMath.area_regionBetween zero_le_one hfc.integrableOn_Icc hgc.integrableOn_Icc
      fun y hy ↦ rpow_le_exp hn hy.1.le,
    intervalIntegral.integral_sub (hgc.intervalIntegrable 0 1) (hfc.intervalIntegrable 0 1)]

/-- ∫_0^1 e^(y/n) dy = n(e^(1/n) - 1)。 -/
theorem integral_exp_div {n : ℕ} (hn : 0 < n) :
    ∫ y in (0 : ℝ)..1, exp (y / n) = n * (exp (1 / n) - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_div exp hn', integral_exp, zero_div, exp_zero, smul_eq_mul]

/-- ∫_0^1 (ey)^(1/n) dy = e^(1/n) ∫_0^1 y^(1/n) dy = n/(n + 1) · e^(1/n)。 -/
theorem integral_mul_rpow {n : ℕ} (hn : 0 < n) :
    ∫ y in (0 : ℝ)..1, (exp 1 * y) ^ (n : ℝ)⁻¹ = n / (n + 1) * exp (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∫ y in (0 : ℝ)..1, (exp 1 * y) ^ (n : ℝ)⁻¹ =
      ∫ y in (0 : ℝ)..1, exp 1 ^ (n : ℝ)⁻¹ * y ^ (n : ℝ)⁻¹ := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    exact mul_rpow (exp_pos 1).le hy.1
  have hr : (n : ℝ)⁻¹ + 1 ≠ 0 := by positivity
  have hr' : -1 < (n : ℝ)⁻¹ := by linarith [inv_pos.2 hn']
  rw [h, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr'), one_rpow,
    zero_rpow hr, exp_one_rpow, one_div]
  field_simp
  ring

/-- (2) 別解（y で積分）：2曲線と x 軸で囲まれた部分の面積は
S_n = n²/(n + 1) e^(1/n) - n である。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (t : ℝ) (h : CommonTangent n a t) :
    area n a = (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n := by
  obtain ⟨rfl, rfl⟩ := (commonTangent_iff_eq hn a t).1 h
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [IntegralInY.area_eq_integral hn, integral_exp_div hn, integral_mul_rpow hn]
  field_simp
  ring

end Alt.IntegralInY

namespace Alt.Squeeze

/-- 0 < x < 1 で eˣ ≤ 1/(1 - x) より，n ≥ 2 のとき e^(1/n) ≤ n/(n - 1)。 -/
theorem exp_one_div_le {n : ℕ} (hn : 2 ≤ n) : exp (1 / (n : ℝ)) ≤ n / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) / n < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h := exp_bound_div_one_sub_of_interval (by positivity) h1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1' : 1 - 1 / (n : ℝ) ≠ 0 := (sub_pos.2 h1).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rwa [show 1 / (1 - 1 / (n : ℝ)) = n / ((n : ℝ) - 1) by
    rw [div_eq_div_iff h1' hn1]
    field_simp] at h

/-- n ≥ 2 のとき S_n = n²/(n + 1) e^(1/n) - n ≤ n²/(n + 1) · n/(n - 1) - n = n/(n² - 1)。 -/
theorem area_formula_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n ≤ n / ((n : ℝ) ^ 2 - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hn3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hc : 0 ≤ (n : ℝ) ^ 2 / ((n : ℝ) + 1) := by positivity
  have key : (n : ℝ) ^ 2 / ((n : ℝ) + 1) * (n / ((n : ℝ) - 1)) - n = n / ((n : ℝ) ^ 2 - 1) := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left (exp_one_div_le hn) hc]

/-- n/(n² - 1) = (1/n)/(1 - (1/n)²) → 0/(1 - 0²) = 0（n → ∞）。 -/
theorem tendsto_div_sq_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) ^ 2 - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 := h.div (tendsto_const_nhds.sub (h.pow 2)) (by norm_num : (1 : ℝ) - 0 ^ 2 ≠ 0)
  rw [zero_div] at h2
  refine h2.congr' (eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hn4 : 1 - (1 / (n : ℝ)) ^ 2 ≠ 0 := by
    rw [div_pow, one_pow, one_sub_div (pow_ne_zero 2 hn0)]
    exact div_ne_zero hn3 (pow_ne_zero 2 hn0)
  rw [Pi.div_apply, div_eq_div_iff hn4 hn3]
  field_simp

/-- (3) 別解（はさみうちの原理）：(2) で求めた S_n について lim_{n → ∞} S_n = 0 である。 -/
theorem part3 (S : ℕ → ℝ)
    (hS : ∀ n, 0 < n → ∃ a t, 0 < a ∧ CommonTangent n a t ∧ S n = area n a) :
    Tendsto S atTop (𝓝 0) := by
  -- 面積だから 0 ≤ S_n，n ≥ 2 で S_n ≤ n/(n² - 1)。
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_div_sq_sub_one
    (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
  · obtain ⟨a, t, -, -, hSn⟩ := hS n hn
    rw [hSn]
    exact ENNReal.toReal_nonneg
  · obtain ⟨a, t, ha, h, hSn⟩ := hS n (by omega)
    rw [hSn, part2 n (by omega) a ha t h]
    exact area_formula_le hn

end Alt.Squeeze

end NyushiMath.Tohoku.Y2025.Science.Problem04
