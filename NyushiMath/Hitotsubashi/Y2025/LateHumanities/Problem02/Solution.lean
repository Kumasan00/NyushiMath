module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.MeanInequality

/-!
# 一橋大学 2025年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem02

open MeasureTheory Set

/-- f(x) = x³。 -/
def f (x : ℝ) : ℝ := x ^ 3

/-- 4 点 (k - 1, f(k - 1)), (k + 1, f(k - 1)), (k + 1, f(k + 1)), (k - 1, f(k + 1)) を頂点とする
長方形（4頂点の凸包。周と内部）。 -/
def rect (k : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(k - 1, f (k - 1)), (k + 1, f (k - 1)), (k + 1, f (k + 1)), (k - 1, f (k + 1))}

/-- 長方形の中で y = f(x) のグラフの下側にある部分。 -/
def below (k : ℝ) : Set (ℝ × ℝ) := {p | p ∈ rect k ∧ p.2 ≤ f p.1}

/-- 長方形の面積 S。 -/
noncomputable def S (k : ℝ) : ℝ := (volume (rect k)).toReal

/-- 長方形の中でグラフの下側にある部分の面積 T。 -/
noncomputable def T (k : ℝ) : ℝ := (volume (below k)).toReal

/-- m = T/S。 -/
noncomputable def m (k : ℝ) : ℝ := T k / S k

/-- 問いの対象：k のとき m が最大となる。 -/
def IsMaximizer (k : ℝ) : Prop := IsGreatest (m '' univ) (m k)

/-- f は単調増加。 -/
theorem f_mono : Monotone f := fun _ _ h ↦ (Odd.strictMono_pow (by decide)).monotone h

/-- 長方形は k - 1 ≤ x ≤ k + 1，f(k - 1) ≤ y ≤ f(k + 1) の部分（f が単調増加なので
f(k - 1) ≤ f(k + 1)）。 -/
theorem rect_eq (k : ℝ) : rect k = Icc (k - 1) (k + 1) ×ˢ Icc (f (k - 1)) (f (k + 1)) := by
  have h4 : ({(k - 1, f (k - 1)), (k + 1, f (k - 1)), (k + 1, f (k + 1)), (k - 1, f (k + 1))} :
      Set (ℝ × ℝ)) = ({k - 1, k + 1} : Set ℝ) ×ˢ ({f (k - 1), f (k + 1)} : Set ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_insert_iff, mem_singleton_iff, mem_prod, Prod.mk.injEq]
    tauto
  rw [rect, h4, convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc (by linarith),
    segment_eq_Icc (f_mono (by linarith))]

/-- グラフの下側の部分は，k - 1 ≤ x ≤ k + 1 で f(k - 1) ≤ y ≤ f(x) の部分（f が単調増加なので
y ≤ f(k + 1) は自動的に満たされる）。 -/
theorem below_eq (k : ℝ) :
    below k = {p : ℝ × ℝ | p.1 ∈ Icc (k - 1) (k + 1) ∧ p.2 ∈ Icc (f (k - 1)) (f p.1)} := by
  ext p
  simp only [below, rect_eq, mem_ofPred_eq, mem_prod, mem_Icc]
  constructor
  · rintro ⟨⟨hx, hy₁, -⟩, hy₂⟩
    exact ⟨hx, hy₁, hy₂⟩
  · rintro ⟨hx, hy₁, hy₂⟩
    exact ⟨⟨hx, hy₁, hy₂.trans (f_mono hx.2)⟩, hy₂⟩

/-- 長方形の面積は S = 2(f(k + 1) - f(k - 1)) = 4(3k² + 1)。 -/
theorem S_eq (k : ℝ) : S k = 4 * (3 * k ^ 2 + 1) := by
  rw [S, rect_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (sub_nonneg.2 (f_mono (by linarith)))]
  unfold f
  ring

/-- T = ∫_{k-1}^{k+1} (f(x) - f(k - 1)) dx = 6k² - 4k + 2。 -/
theorem T_eq (k : ℝ) : T k = 6 * k ^ 2 - 4 * k + 2 := by
  have hc : Continuous f := by unfold f; fun_prop
  rw [T, below_eq, NyushiMath.area_between (f := fun _ ↦ f (k - 1)) measurable_const
    hc.measurable (by linarith) continuous_const.integrableOn_Icc hc.integrableOn_Icc
    (fun x hx ↦ f_mono hx.1)]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
  simp only [f, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- m = 1/2 - k/(3k² + 1)。 -/
theorem m_eq (k : ℝ) : m k = 1 / 2 - k / (3 * k ^ 2 + 1) := by
  have : 0 < 3 * k ^ 2 + 1 := by positivity
  rw [m, S_eq, T_eq]
  field_simp
  ring

/-- -k/(3k² + 1) ≤ √3/6 で，等号は k = -√3/3 のときに限る（√3(√3k + 1)² ≥ 0 による）。 -/
theorem neg_div_le (k : ℝ) :
    -k / (3 * k ^ 2 + 1) ≤ √3 / 6 ∧ (-k / (3 * k ^ 2 + 1) = √3 / 6 ↔ k = -√3 / 3) := by
  have hpos : 0 < 3 * k ^ 2 + 1 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have key : √3 / 6 - -k / (3 * k ^ 2 + 1) = √3 * (√3 * k + 1) ^ 2 / (6 * (3 * k ^ 2 + 1)) := by
    field_simp
    linear_combination (-2 * k - k ^ 2 * √3) * h3
  have hnn : 0 ≤ √3 * (√3 * k + 1) ^ 2 / (6 * (3 * k ^ 2 + 1)) := by positivity
  refine ⟨by linarith, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h0 : √3 * (√3 * k + 1) ^ 2 / (6 * (3 * k ^ 2 + 1)) = 0 := by linarith
    have h1 : √3 * k + 1 = 0 := by
      have := (div_eq_zero_iff.1 h0).resolve_right (by positivity)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left hs.ne')
    field_simp
    linear_combination √3 * h1 - k * h3
  · have h1 : √3 * k + 1 = 0 := by rw [h]; linear_combination -h3 / 3
    have : √3 / 6 - -k / (3 * k ^ 2 + 1) = 0 := by rw [key, h1]; simp
    linarith

/-- m の最大値は (3 + √3)/6 で，そのときの k の値は -√3/3。 -/
theorem main :
    IsGreatest (m '' univ) ((3 + √3) / 6) ∧ (∀ k, IsMaximizer k ↔ k = -√3 / 3) := by
  have hm (k : ℝ) : m k = 1 / 2 + -k / (3 * k ^ 2 + 1) := by rw [m_eq, neg_div]; ring
  have hval : m (-√3 / 3) = (3 + √3) / 6 := by
    rw [hm, (neg_div_le _).2.2 rfl]
    ring
  have hmax : IsGreatest (m '' univ) ((3 + √3) / 6) := by
    refine ⟨⟨-√3 / 3, trivial, hval⟩, ?_⟩
    rintro _ ⟨k, -, rfl⟩
    rw [hm]
    linarith [(neg_div_le k).1]
  refine ⟨hmax, fun k ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have := hmax.unique h
    rw [hm] at this
    exact (neg_div_le k).2.1 (by linarith)
  · rintro rfl
    rw [IsMaximizer, hval]
    exact hmax

namespace Alt.AMGM

/-- k ≥ 0 なら m = 1/2 - k/(3k² + 1) ≤ 1/2。 -/
theorem m_le_half_of_nonneg {k : ℝ} (hk : 0 ≤ k) : m k ≤ 1 / 2 := by
  rw [m_eq]
  have : 0 ≤ k / (3 * k ^ 2 + 1) := by positivity
  linarith

/-- k < 0 なら m = 1/2 + 1/{3·(-k) + 1/(-k)}。 -/
theorem m_eq_of_neg {k : ℝ} (hk : k < 0) : m k = 1 / 2 + 1 / (3 * -k + 1 / -k) := by
  have hk0 : k ≠ 0 := hk.ne
  have hsum : 3 * -k + 1 / -k = (3 * k ^ 2 + 1) / -k := by
    field_simp
    ring
  rw [m_eq, hsum, one_div_div]
  ring

/-- k < 0 なら 3·(-k) + 1/(-k) ≥ 2√(3·1) = 2√3。 -/
theorem two_sqrt_three_le {k : ℝ} (hk : k < 0) : 2 * √3 ≤ 3 * -k + 1 / -k := by
  have := NyushiMath.two_mul_sqrt_mul_le_mul_add_div (a := 3) (b := 1) (by norm_num) zero_le_one
    (neg_pos.2 hk)
  rwa [mul_one] at this

/-- 1/2 + 1/(2√3) = (3 + √3)/6。 -/
theorem half_add_inv_eq : 1 / 2 + 1 / (2 * √3) = (3 + √3) / 6 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  field_simp
  linear_combination -2 * h3

/-- k < 0 なら m ≤ 1/2 + 1/(2√3) = (3 + √3)/6。 -/
theorem m_le_of_neg {k : ℝ} (hk : k < 0) : m k ≤ (3 + √3) / 6 := by
  have hs : 0 < 2 * √3 := by positivity
  rw [m_eq_of_neg hk, ← half_add_inv_eq]
  have := one_div_le_one_div_of_le hs (two_sqrt_three_le hk)
  linarith

/-- k = -√3/3 で m = (3 + √3)/6（3·(√3/3) + 1/(√3/3) = √3 + √3 = 2√3）。 -/
theorem m_neg_sqrt_three : m (-√3 / 3) = (3 + √3) / 6 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have hsum : 3 * -(-√3 / 3) + 1 / -(-√3 / 3) = 2 * √3 := by
    field_simp
    linear_combination -h3
  rw [m_eq_of_neg (by linarith), hsum, half_add_inv_eq]

/-- m = (3 + √3)/6 なら k = -√3/3：k ≥ 0 では m ≤ 1/2 < (3 + √3)/6。k < 0 では相加平均と
相乗平均の関係の等号が成り立つので -k = √(1/3) = √3/3。 -/
theorem eq_of_m_eq {k : ℝ} (h : m k = (3 + √3) / 6) : k = -√3 / 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  rcases le_or_gt 0 k with hk | hk
  · have := m_le_half_of_nonneg hk
    linarith
  · have hpos : 0 < 3 * -k + 1 / -k := lt_of_lt_of_le (by positivity) (two_sqrt_three_le hk)
    have h1 : 1 / (3 * -k + 1 / -k) = 1 / (2 * √3) := by
      rw [m_eq_of_neg hk, ← half_add_inv_eq] at h
      linarith
    have h2 : 3 * -k + 1 / -k = 2 * √(3 * 1) := by
      rw [mul_one]
      rw [div_eq_div_iff hpos.ne' (by positivity)] at h1
      linarith
    have h4 := (NyushiMath.mul_add_div_eq_two_mul_sqrt_mul_iff (by norm_num) zero_le_one
      (neg_pos.2 hk)).1 h2
    have h5 : √(1 / 3) = √3 / 3 := by
      rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_one]
      field_simp
      linear_combination -h3
    linarith

/-- 別解（相加平均と相乗平均の関係）：m の最大値は (3 + √3)/6 で，そのときの k の値は -√3/3。 -/
theorem main :
    IsGreatest (m '' univ) ((3 + √3) / 6) ∧ (∀ k, IsMaximizer k ↔ k = -√3 / 3) := by
  have hle (k : ℝ) : m k ≤ (3 + √3) / 6 := by
    rcases le_or_gt 0 k with hk | hk
    · have := m_le_half_of_nonneg hk
      have : 0 ≤ √3 := Real.sqrt_nonneg 3
      linarith
    · exact m_le_of_neg hk
  have hmax : IsGreatest (m '' univ) ((3 + √3) / 6) := by
    refine ⟨⟨-√3 / 3, trivial, m_neg_sqrt_three⟩, ?_⟩
    rintro _ ⟨k, -, rfl⟩
    exact hle k
  refine ⟨hmax, fun k ↦ ⟨fun h ↦ eq_of_m_eq (hmax.unique h).symm, ?_⟩⟩
  rintro rfl
  rw [IsMaximizer, m_neg_sqrt_three]
  exact hmax

end Alt.AMGM

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem02
