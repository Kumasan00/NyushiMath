module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.IntermediateValue
import NyushiMath.Lib.Quadratic

/-!
# 日本医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem03

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
def O : Plane := !₂[0, 0]

/-- 曲線 C₁: y = 1/x（x > 0）の式の右辺の関数。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / x

/-- C₁ 上の点 P(t, 1/t)（t > 0）における C₁ の接線 L：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の
直線。 -/
noncomputable def L (t : ℝ) : Set Plane := {X | X 1 = deriv f t * (X 0 - t) + f t}

/-- H は O から L に下ろした垂線 OH の足：H は L 上にあり，OH ⊥ L（L 上のどの点 Y についても
OH→ · HY→ = 0）。 -/
def IsH (t : ℝ) (H : Plane) : Prop := H ∈ L t ∧ ∀ Y ∈ L t, inner ℝ (H - O) (Y - H) = 0

/-- 点 P(t, 1/t) が C₁ 上を動く（t が t > 0 の範囲を動く）ときの H の軌跡 C₂。 -/
def C₂ : Set Plane := {H | ∃ t, 0 < t ∧ IsH t H}

/-- 点 (1 - r/√2, 1 - r/√2) を中心とする半径 r の円 C(r)。 -/
noncomputable def C (r : ℝ) : Set Plane := Metric.sphere !₂[1 - r / √2, 1 - r / √2] r

/-- C₂ と C(r) の共有点の個数 N(r)。 -/
noncomputable def N (r : ℝ) : ℕ∞ := (C₂ ∩ C r).encard

/-- (1/x)' = -1/x² だから，t > 0 のとき L の方程式は y = -(1/t²)x + 2/t。 -/
theorem mem_L_iff {t : ℝ} (ht : 0 < t) (X : Plane) :
    X ∈ L t ↔ X 1 = -(1 / t ^ 2) * X 0 + 2 / t := by
  have hf : deriv f t = -(1 / t ^ 2) := by
    have h : f = fun x ↦ x⁻¹ := funext fun x ↦ one_div x
    rw [h, (hasDerivAt_inv ht.ne').deriv, one_div]
  have h : -(1 / t ^ 2) * (X 0 - t) + 1 / t = -(1 / t ^ 2) * X 0 + 2 / t := by
    field_simp
    ring
  rw [L, Set.mem_ofPred_eq, hf, f, h]

/-- 直線 OH は傾き -1/t² の直線 L に垂直だから傾きは t² で，H は直線 y = t²x と L の交点。 -/
theorem isH_iff_mem_line {t : ℝ} (ht : 0 < t) (H : Plane) :
    IsH t H ↔ H 1 = t ^ 2 * H 0 ∧ H 1 = -(1 / t ^ 2) * H 0 + 2 / t := by
  have ht0 := ht.ne'
  rw [IsH, mem_L_iff ht, and_comm]
  refine and_congr_left fun hH ↦ ?_
  -- L 上の点 Y について OH→ · HY→ = (x_H - y_H/t²)(x_Y - x_H)。
  have key (Y : Plane) (hY : Y ∈ L t) :
      inner ℝ (H - O) (Y - H) = (H 0 - H 1 / t ^ 2) * (Y 0 - H 0) := by
    rw [mem_L_iff ht] at hY
    have hYH : Y 1 - H 1 = -(1 / t ^ 2) * (Y 0 - H 0) := by linear_combination hY - hH
    have h0 : (H - O) 0 = H 0 := by simp [O]
    have h1 : (H - O) 1 = H 1 := by simp [O]
    rw [NyushiMath.inner_eq_fin_two, h0, h1, PiLp.sub_apply, PiLp.sub_apply, hYH]
    ring
  have hiff : H 0 - H 1 / t ^ 2 = 0 ↔ H 1 = t ^ 2 * H 0 := by
    rw [sub_eq_zero, eq_div_iff (by positivity), eq_comm, mul_comm]
  rw [← hiff]
  constructor
  · intro h
    -- x 座標が H より 1 大きい L 上の点をとる。
    have hY : (!₂[H 0 + 1, -(1 / t ^ 2) * (H 0 + 1) + 2 / t] : Plane) ∈ L t := by
      rw [mem_L_iff ht]
      simp
    have h' := h _ hY
    rw [key _ hY] at h'
    simpa using h'
  · intro h Y hY
    rw [key Y hY, h, zero_mul]

/-- y = t²x と y = -(1/t²)x + 2/t を連立すると (t⁴ + 1)x = 2t で，
H の座標は (2t/(t⁴ + 1), 2t³/(t⁴ + 1))。 -/
theorem isH_iff {t : ℝ} (ht : 0 < t) (H : Plane) :
    IsH t H ↔ H = !₂[2 * t / (t ^ 4 + 1), 2 * t ^ 3 / (t ^ 4 + 1)] := by
  have ht0 := ht.ne'
  have ht4 : t ^ 4 + 1 ≠ 0 := by positivity
  rw [isH_iff_mem_line ht, NyushiMath.eq_vec_iff_fin_two]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : H 0 = 2 * t / (t ^ 4 + 1) := by
      rw [h₁] at h₂
      field_simp at h₂
      rw [eq_div_iff ht4]
      linear_combination h₂
    refine ⟨hx, ?_⟩
    rw [h₁, hx]
    ring
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    constructor
    · ring
    · field_simp
      ring

/-- t > 0 のとき，O から L に下ろした垂線の足 H はただ1つ存在する。 -/
theorem existsUnique_isH {t : ℝ} (ht : 0 < t) : ∃! H, IsH t H :=
  ⟨_, (isH_iff ht _).2 rfl, fun _ hH ↦ (isH_iff ht _).1 hH⟩

/-- 問1 L の方程式は y = -(1/t²)x + 2/t。 -/
theorem part1 (t : ℝ) (ht : 0 < t) : L t = {X | X 1 = -(1 / t ^ 2) * X 0 + 2 / t} :=
  Set.ext fun X ↦ mem_L_iff ht X

/-- 問2 H(x(t), y(t)) の座標は x(t) = 2t/(t⁴ + 1)，y(t) = 2t³/(t⁴ + 1)。 -/
theorem part2 (t : ℝ) (ht : 0 < t) (H : Plane) :
    IsH t H ↔ H = !₂[2 * t / (t ^ 4 + 1), 2 * t ^ 3 / (t ^ 4 + 1)] :=
  isH_iff ht H

/-- H(x(t), y(t)) が C(r) 上にある条件は，円の方程式に代入して整理すると
(t - 1)²{(1 - √2 r)t² - √2 r t + (1 - √2 r)} = 0，つまり t = 1 または { } の中が 0。 -/
theorem mem_C_iff {r : ℝ} (hr : 0 < r) (t : ℝ) :
    !₂[2 * t / (t ^ 4 + 1), 2 * t ^ 3 / (t ^ 4 + 1)] ∈ C r ↔
      t = 1 ∨ (1 - √2 * r) * t ^ 2 + -(√2 * r) * t + (1 - √2 * r) = 0 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have ht4 : t ^ 4 + 1 ≠ 0 := by positivity
  have hc : r / √2 = √2 * r / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    linear_combination -r * h2
  have key : (2 * t / (t ^ 4 + 1) - (1 - √2 * r / 2)) ^ 2 +
      (2 * t ^ 3 / (t ^ 4 + 1) - (1 - √2 * r / 2)) ^ 2 - r ^ 2 =
      2 * ((t - 1) ^ 2 * ((1 - √2 * r) * t ^ 2 + -(√2 * r) * t + (1 - √2 * r))) / (t ^ 4 + 1) := by
    field_simp
    linear_combination (2 * r ^ 2 * (t ^ 4 + 1) ^ 2) * h2
  rw [C, Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr.le, NyushiMath.dist_sq_eq_fin_two, hc,
    ← sub_eq_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [key, div_eq_zero_iff, or_iff_left ht4, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero,
    sq_eq_zero_iff, sub_eq_zero]

/-- y(t)/x(t) = t² だから，t > 0 の異なる値には C₂ 上の異なる点が対応する。 -/
theorem injOn_foot : Set.InjOn
    (fun t : ℝ ↦ (!₂[2 * t / (t ^ 4 + 1), 2 * t ^ 3 / (t ^ 4 + 1)] : Plane)) (Set.Ioi 0) := by
  intro t (ht : 0 < t) u (hu : 0 < u) h
  obtain ⟨hx, hy⟩ := NyushiMath.vec_eq_iff_fin_two.1 h
  have hpos : 0 < 2 * u / (u ^ 4 + 1) := by positivity
  have hsq : t ^ 2 = u ^ 2 := by
    refine mul_right_cancel₀ hpos.ne' ?_
    calc t ^ 2 * (2 * u / (u ^ 4 + 1)) = t ^ 2 * (2 * t / (t ^ 4 + 1)) := by rw [hx]
      _ = 2 * t ^ 3 / (t ^ 4 + 1) := by ring
      _ = 2 * u ^ 3 / (u ^ 4 + 1) := hy
      _ = u ^ 2 * (2 * u / (u ^ 4 + 1)) := by ring
  exact (sq_eq_sq₀ ht.le hu.le).1 hsq

/-- N(r) は，t = 1 または (1 - √2 r)t² - √2 r t + (1 - √2 r) = 0 を満たす t > 0 の個数。 -/
theorem N_eq_encard {r : ℝ} (hr : 0 < r) :
    N r = {t : ℝ | 0 < t ∧
      (t = 1 ∨ (1 - √2 * r) * t ^ 2 + -(√2 * r) * t + (1 - √2 * r) = 0)}.encard := by
  have hinj := injOn_foot.mono (Set.sep_subset (Set.Ioi 0) fun t ↦
    t = 1 ∨ (1 - √2 * r) * t ^ 2 + -(√2 * r) * t + (1 - √2 * r) = 0)
  refine Eq.trans ?_ hinj.encard_image
  rw [N]
  congr 1
  ext H
  constructor
  · rintro ⟨⟨t, ht, hH⟩, hC⟩
    obtain rfl := (isH_iff ht H).1 hH
    exact ⟨t, ⟨ht, (mem_C_iff hr t).1 hC⟩, rfl⟩
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    exact ⟨⟨t, ht, (isH_iff ht _).2 rfl⟩, (mem_C_iff hr t).2 h⟩

/-- 0 < r < √2/2 のとき 0 < √2 r < 1。 -/
theorem sqrt_two_mul_mem {r : ℝ} (hr : 0 < r) (hr' : r < √2 / 2) : 0 < √2 * r ∧ √2 * r < 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  exact ⟨by positivity, by nlinarith [mul_lt_mul_of_pos_left hr' h0]⟩

/-- r ≦ √2/3 ⟺ √2 r ≦ 2/3。 -/
theorem le_sqrt_two_div_three_iff {r : ℝ} : r ≤ √2 / 3 ↔ √2 * r ≤ 2 / 3 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h : (2 : ℝ) / 3 = √2 * (√2 / 3) := by linear_combination -h2 / 3
  rw [h, mul_le_mul_iff_right₀ (by positivity)]

/-- √2 r ≦ 2/3 のとき，判別式は (3√2 r - 2)(2 - √2 r) ≦ 0 で，2次方程式
(1 - √2 r)t² - √2 r t + (1 - √2 r) = 0 は t = 1 以外の正の解をもたない（s = √2 r）。 -/
theorem eq_one_of_quadratic {s t : ℝ} (hs : s ≤ 2 / 3)
    (h : (1 - s) * t ^ 2 + -s * t + (1 - s) = 0) : t = 1 := by
  -- 平方完成：(2(1 - s)t - s)² = (3s - 2)(2 - s) ≦ 0。
  have hsq : (2 * (1 - s) * t - s) ^ 2 = (3 * s - 2) * (2 - s) := by
    linear_combination 4 * (1 - s) * h
  have hD : (3 * s - 2) * (2 - s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h0 : (3 * s - 2) * (2 - s) = 0 := le_antisymm hD (hsq ▸ sq_nonneg _)
  -- 判別式が 0 になるのは s = 2/3 のときで，重解は t = 1。
  have hs' : s = 2 / 3 := by
    rcases mul_eq_zero.1 h0 with h' | h' <;> linarith
  rw [h0, sq_eq_zero_iff, hs'] at hsq
  linarith

/-- 2/3 < √2 r < 1 のとき，判別式は (3√2 r - 2)(2 - √2 r) > 0 で，2次方程式
(1 - √2 r)t² - √2 r t + (1 - √2 r) = 0 は異なる2つの実数解をもつ（s = √2 r）。 -/
theorem encard_quadratic {s : ℝ} (hs : 2 / 3 < s) (hs' : s < 1) :
    {t : ℝ | (1 - s) * t ^ 2 + -s * t + (1 - s) = 0}.encard = 2 := by
  have hD : 0 < (-s) ^ 2 - 4 * (1 - s) * (1 - s) := by
    have : 0 < (3 * s - 2) * (2 - s) := mul_pos (by linarith) (by linarith)
    linarith
  rw [NyushiMath.encard_quadratic_eq_zero (by linarith), ite_eq_left hD]

/-- 0 < √2 r < 1 のとき，(1 - √2 r)(t² + 1) = √2 r t の実数解はすべて正（s = √2 r）。 -/
theorem pos_of_quadratic {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (h : (1 - s) * t ^ 2 + -s * t + (1 - s) = 0) : 0 < t := by
  have h1 : 0 < (1 - s) * (t ^ 2 + 1) := mul_pos (by linarith) (by positivity)
  exact pos_of_mul_pos_right (a := s) (by linarith) hs.le

/-- 問3 0 < r < √2/2 のとき，C₂ と C(r) の共有点の個数 N(r) は，0 < r ≦ √2/3 ならば 1，
√2/3 < r < √2/2 ならば 3。 -/
theorem part3 (r : ℝ) (hr : 0 < r) (hr' : r < √2 / 2) :
    (r ≤ √2 / 3 → N r = 1) ∧ (√2 / 3 < r → N r = 3) := by
  obtain ⟨hs0, hs1⟩ := sqrt_two_mul_mem hr hr'
  rw [N_eq_encard hr, ← not_le, le_sqrt_two_div_three_iff, not_le]
  generalize √2 * r = s at hs0 hs1 ⊢
  constructor
  -- r ≦ √2/3 のとき，t = 1 だけ。
  · intro hs
    rw [Set.encard_eq_one]
    refine ⟨1, Set.ext fun t ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨-, h | h⟩
      · exact h
      · exact eq_one_of_quadratic hs h
    · rintro rfl
      exact ⟨one_pos, Or.inl rfl⟩
  -- r > √2/3 のとき，2次方程式の2つの正の解と t = 1（2次式の値は 2 - 3√2 r ≠ 0）。
  · intro hs
    have hset : {t : ℝ | 0 < t ∧ (t = 1 ∨ (1 - s) * t ^ 2 + -s * t + (1 - s) = 0)} =
        insert 1 {t | (1 - s) * t ^ 2 + -s * t + (1 - s) = 0} := by
      ext t
      refine and_iff_right_of_imp ?_
      rintro (rfl | h)
      · exact one_pos
      · exact pos_of_quadratic hs0 hs1 h
    have h1 : (1 : ℝ) ∉ {t : ℝ | (1 - s) * t ^ 2 + -s * t + (1 - s) = 0} := by
      intro (h : (1 - s) * 1 ^ 2 + -s * 1 + (1 - s) = 0)
      linarith
    rw [hset, Set.encard_insert_of_notMem h1, encard_quadratic hs hs1]
    norm_num

namespace Alt.ConstantSeparation

/-- 2次方程式を定数 √2 r について整理すると t/(t² + t + 1) = 1 - √2 r（s = √2 r）。 -/
theorem quadratic_iff {s t : ℝ} :
    (1 - s) * t ^ 2 + -s * t + (1 - s) = 0 ↔ t / (t ^ 2 + t + 1) = 1 - s := by
  have h : t ^ 2 + t + 1 ≠ 0 := by nlinarith [sq_nonneg (t + 1)]
  rw [div_eq_iff h]
  constructor <;> intro h <;> linear_combination -h

/-- g(t) = t/(t² + t + 1) の導関数は g'(t) = (1 - t²)/(t² + t + 1)²。 -/
theorem hasDerivAt_g (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + t + 1)) ((1 - t ^ 2) / (t ^ 2 + t + 1) ^ 2) t := by
  have h : t ^ 2 + t + 1 ≠ 0 := by nlinarith [sq_nonneg (t + 1)]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + 1) (2 * t + 1) t := by
    simpa using ((hasDerivAt_pow 2 t).add (hasDerivAt_id t)).add_const 1
  refine ((hasDerivAt_id t).div hd h).congr_deriv ?_
  simp only [id]
  ring

/-- g(t) = t/(t² + t + 1) は連続。 -/
theorem continuous_g : Continuous fun t : ℝ ↦ t / (t ^ 2 + t + 1) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_g t).continuousAt

/-- g(t) = t/(t² + t + 1) は 0 < t ≦ 1 で単調増加。 -/
theorem strictMonoOn_g :
    StrictMonoOn (fun t : ℝ ↦ t / (t ^ 2 + t + 1)) (Set.Ioi 0 ∩ Set.Iic 1) := by
  refine strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Iic 1))
    continuous_g.continuousOn fun t ht ↦ ?_
  rw [Set.Ioi_inter_Iic, interior_Ioc] at ht
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h0 := ht.1
  rw [(hasDerivAt_g t).deriv]
  positivity

/-- g(t) = t/(t² + t + 1) は t ≧ 1 で単調減少。 -/
theorem strictAntiOn_g :
    StrictAntiOn (fun t : ℝ ↦ t / (t ^ 2 + t + 1)) (Set.Ioi 0 ∩ Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg ((convex_Ioi 0).inter (convex_Ici 1))
    continuous_g.continuousOn fun t ht ↦ ?_
  rw [interior_inter, interior_Ioi, interior_Ici] at ht
  have h0 : 0 < t := ht.1
  have h1 : 1 < t := ht.2
  rw [(hasDerivAt_g t).deriv]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- 0 < k < 1/3 のとき，g は最大値 g(1) = 1/3 をとり，t → +0 と t → ∞ で g(t) → 0 だから，
g(t) = k の正の解は 1 の左右に1つずつある。 -/
theorem exists_g_eq {k : ℝ} (hk : 0 < k) (hk' : k < 1 / 3) :
    ∃ x₁ x₂, x₁ < 1 ∧ 1 < x₂ ∧
      {t ∈ Set.Ioi (0 : ℝ) | t / (t ^ 2 + t + 1) = k} = {x₁, x₂} := by
  have hk1 : 1 < 1 / k := by rw [lt_div_iff₀ hk]; linarith
  -- g(k) < k，g(1/k) < k。
  refine NyushiMath.eq_pair_of_strictMonoOn_of_strictAntiOn Set.ordConnected_Ioi strictMonoOn_g
    strictAntiOn_g continuous_g.continuousOn (Set.mem_Ioi.2 one_pos) (by norm_num; linarith)
    (u := k) (v := 1 / k) hk (by linarith) ?_ (Set.mem_Ioi.2 (by positivity)) hk1 ?_
  · exact div_lt_self hk (by nlinarith)
  · rw [div_lt_iff₀ (by positivity)]
    have h : k * ((1 / k) ^ 2 + 1 / k + 1) = 1 / k + 1 + k := by
      field_simp
    rw [h]
    linarith

/-- 問3 別解（定数分離）：0 < r < √2/2 のとき，C₂ と C(r) の共有点の個数 N(r) は，0 < r ≦ √2/3 ならば 1，
√2/3 < r < √2/2 ならば 3。 -/
theorem part3 (r : ℝ) (hr : 0 < r) (hr' : r < √2 / 2) :
    (r ≤ √2 / 3 → N r = 1) ∧ (√2 / 3 < r → N r = 3) := by
  obtain ⟨hs0, hs1⟩ := sqrt_two_mul_mem hr hr'
  rw [N_eq_encard hr, ← not_le, le_sqrt_two_div_three_iff, not_le]
  simp only [quadratic_iff]
  generalize √2 * r = s at hs0 hs1 ⊢
  have hg1 : (1 : ℝ) / (1 ^ 2 + 1 + 1) = 1 / 3 := by norm_num
  constructor
  -- 1 - √2 r ≧ 1/3 のとき，g(t) = 1 - √2 r の正の解は，あっても t = 1 だけ。
  · intro hs
    rw [Set.encard_eq_one]
    refine ⟨1, Set.ext fun t ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨ht, h | h⟩
      · exact h
      · by_contra hne
        have hlt := NyushiMath.lt_of_strictMonoOn_of_strictAntiOn strictMonoOn_g strictAntiOn_g
          (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 ht) hne
        simp only [h, hg1] at hlt
        linarith
    · rintro rfl
      exact ⟨one_pos, Or.inl rfl⟩
  -- 0 < 1 - √2 r < 1/3 のとき，1 の左右の2つの解と t = 1。
  · intro hs
    obtain ⟨x₁, x₂, h₁, h₂, h⟩ := exists_g_eq (k := 1 - s) (by linarith) (by linarith)
    have hset : {t : ℝ | 0 < t ∧ (t = 1 ∨ t / (t ^ 2 + t + 1) = 1 - s)} = {1, x₁, x₂} := by
      rw [← h]
      ext t
      constructor
      · rintro ⟨ht, rfl | h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, h'⟩
      · rintro (rfl | ⟨ht, h'⟩)
        · exact ⟨one_pos, Or.inl rfl⟩
        · exact ⟨ht, Or.inr h'⟩
    rw [hset, Set.encard_eq_three]
    exact ⟨1, x₁, x₂, h₁.ne', h₂.ne, (h₁.trans h₂).ne, rfl⟩

end Alt.ConstantSeparation

end NyushiMath.NMS.Y2026.Medicine.Problem03
