module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.RegionBetween

/-!
# 東京理科大学 2026年度入試 理学部第一部 学部共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/SciCommon/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.SciCommon.Problem03

open MeasureTheory
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C の式 y = -x² の右辺の関数。 -/
def f (x : ℝ) : ℝ := -x ^ 2

/-- 放物線 C: y = -x²。 -/
def C : Set Plane := {X | X 1 = f (X 0)}

/-- C 上の x 座標が u の点における C の接線：点 (u, f(u)) を通り，傾きが微分係数 f'(u) の直線。 -/
noncomputable def tangent (u : ℝ) : Set Plane :=
  {X | X 1 = deriv f u * (X 0 - u) + f u}

/-- C 上の x 座標が u の点における C の法線：点 (u, f(u)) を通り，そこでの接線（方向ベクトル
(1, f'(u))）に垂直な直線。 -/
noncomputable def normal (u : ℝ) : Set Plane :=
  {X | ⟪X - !₂[u, f u], !₂[1, deriv f u]⟫_ℝ = 0}

/-- α，β の条件：C の接線で点 (s, t) を通るものは2つで，その接点の x 座標は α と β であり，
小さい方（l₁ の接点の x 座標）が α，もう一方（l₂ の接点の x 座標）が β である。 -/
def IsContacts (s t α β : ℝ) : Prop :=
  {u | !₂[s, t] ∈ tangent u} = {α, β} ∧ α < β

/-- R の条件：点 (s, t) を通る2本の接線の接点における C の法線の交点である。 -/
def IsR (s t : ℝ) (R : Plane) : Prop :=
  ∃ α β, IsContacts s t α β ∧ normal α ∩ normal β = {R}

/-- (3) の対象：点 (s, t) が直線 y = k 上を動くときの点 R の軌跡 C_k。 -/
def locus (k : ℝ) : Set Plane := {R | ∃ s, IsR s k R}

/-- (4) の対象：C と C_k が2つの交点をもつような k（k > 0）の値の範囲。 -/
def kRange : Set ℝ := {k | 0 < k ∧ (C ∩ locus k).encard = 2}

/-- C と C_k で囲まれた部分：C 上にも C_k 上にもない点のうち，C と C_k を横切らずに行ける範囲
（C と C_k の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (k : ℝ) : Set Plane :=
  closure {p | p ∉ C ∪ locus k ∧ Bornology.IsBounded (connectedComponentIn (C ∪ locus k)ᶜ p)}

/-- C と C_k で囲まれた部分の面積 S_k。 -/
noncomputable def S (k : ℝ) : ℝ := (volume (region k)).toReal

/-- y = -x² の微分：f'(u) = -2u。 -/
theorem deriv_f (u : ℝ) : deriv f u = -2 * u := by
  have : f = fun x ↦ -x ^ 2 := rfl
  rw [this, deriv.fun_neg, deriv_pow_field]
  ring

/-- 接線 y = -2ux + u² が点 (s, t) を通るのは，u が2次方程式 u² - 2su - t = 0 の解のとき。 -/
theorem mem_tangent_iff (s t u : ℝ) : !₂[s, t] ∈ tangent u ↔ u ^ 2 - 2 * s * u - t = 0 := by
  have h : !₂[s, t] ∈ tangent u ↔ t = deriv f u * (s - u) + f u := Iff.rfl
  rw [h, deriv_f, f]
  constructor <;> intro h <;> linarith

/-- t > 0 のとき，u² - 2su - t = 0 の解，つまり点 (s, t) を通る接線の接点の x 座標は
u = s ± √(s² + t)（s² + t > 0）。 -/
theorem setOf_mem_tangent (s : ℝ) {t : ℝ} (ht : 0 < t) :
    {u | !₂[s, t] ∈ tangent u} = {s - √(s ^ 2 + t), s + √(s ^ 2 + t)} := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + t)
  ext u
  simp only [Set.mem_ofPred_eq, mem_tangent_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h : u ^ 2 - 2 * s * u - t = (u - (s - √(s ^ 2 + t))) * (u - (s + √(s ^ 2 + t))) := by
    linear_combination hsq
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- t > 0 のとき，C の接線で点 (s, t) を通るものはちょうど2つあり，接点の x 座標 α，β（α < β）が
存在する。 -/
theorem exists_isContacts (s : ℝ) {t : ℝ} (ht : 0 < t) : ∃ α β, IsContacts s t α β := by
  have : 0 < √(s ^ 2 + t) := Real.sqrt_pos.2 (by positivity)
  exact ⟨_, _, setOf_mem_tangent s ht, by linarith⟩

/-- (1) α = s - √(s² + t)，β = s + √(s² + t)。 -/
theorem part1 {s t α β : ℝ} (ht : 0 < t) (h : IsContacts s t α β) :
    α = s - √(s ^ 2 + t) ∧ β = s + √(s ^ 2 + t) := by
  obtain ⟨h, hlt⟩ := h
  rw [setOf_mem_tangent s ht, Set.pair_eq_pair_iff] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨h₁.symm, h₂.symm⟩
  · have := Real.sqrt_nonneg (s ^ 2 + t)
    linarith

/-- 解と係数の関係：α + β = 2s，αβ = -t。 -/
theorem add_and_mul_of_isContacts {s t α β : ℝ} (ht : 0 < t) (h : IsContacts s t α β) :
    α + β = 2 * s ∧ α * β = -t := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + t)
  obtain ⟨rfl, rfl⟩ := part1 ht h
  exact ⟨by ring, by linear_combination -hsq⟩

/-- C 上の x 座標が u の点における法線の方程式は x = 2uy + 2u³ + u
（u ≠ 0 なら y = x/(2u) - u² - 1/2）。 -/
theorem mem_normal_iff (u : ℝ) (X : Plane) :
    X ∈ normal u ↔ X 0 = 2 * u * X 1 + 2 * u ^ 3 + u := by
  have h : ⟪X - !₂[u, f u], !₂[1, deriv f u]⟫_ℝ = X 0 - u + (X 1 + u ^ 2) * (-2 * u) := by
    rw [deriv_f, f]
    simp [NyushiMath.inner_eq_fin_two]
  rw [normal, Set.mem_ofPred_eq, h]
  constructor <;> intro h' <;> linarith

/-- α ≠ β のとき，2つの法線の交点は1点で，
(-2αβ(α + β), -{(α + β)² - αβ} - 1/2)。 -/
theorem normal_inter_normal {α β : ℝ} (h : α ≠ β) :
    normal α ∩ normal β =
      {!₂[-2 * (α * β) * (α + β), -((α + β) ^ 2 - α * β) - 1 / 2]} := by
  ext X
  rw [Set.mem_inter_iff, mem_normal_iff, mem_normal_iff, Set.mem_singleton_iff,
    NyushiMath.eq_vec_iff_fin_two]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hy : (α - β) * (X 1 + ((α + β) ^ 2 - α * β) + 1 / 2) = 0 := by
      linear_combination (h₂ - h₁) / 2
    have hy' := (mul_eq_zero.1 hy).resolve_left (sub_ne_zero.2 h)
    exact ⟨by linear_combination h₁ + 2 * α * hy', by linear_combination hy'⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
    constructor <;> ring

/-- 2つの接点における法線の交点は (4st, -4s² - t - 1/2) の1点
（交点の座標に α + β = 2s，αβ = -t を代入）。 -/
theorem isR_iff {s t : ℝ} {R : Plane} (ht : 0 < t) :
    IsR s t R ↔ R = !₂[4 * s * t, -4 * s ^ 2 - t - 1 / 2] := by
  have key {α β : ℝ} (h : IsContacts s t α β) :
      normal α ∩ normal β = {!₂[4 * s * t, -4 * s ^ 2 - t - 1 / 2]} := by
    obtain ⟨hadd, hmul⟩ := add_and_mul_of_isContacts ht h
    rw [normal_inter_normal h.2.ne, hadd, hmul]
    exact congrArg _ (NyushiMath.vec_eq_iff_fin_two.2 ⟨by ring, by ring⟩)
  constructor
  · rintro ⟨α, β, h, hR⟩
    rw [key h] at hR
    exact (Set.singleton_eq_singleton_iff.1 hR).symm
  · rintro rfl
    obtain ⟨α, β, h⟩ := exists_isContacts s ht
    exact ⟨α, β, h, key h⟩

/-- t > 0 のとき，2つの接点における C の法線の交点 R がただ1つ存在する。 -/
theorem existsUnique_isR (s : ℝ) {t : ℝ} (ht : 0 < t) : ∃! R, IsR s t R :=
  ⟨_, (isR_iff ht).2 rfl, fun _ hR ↦ (isR_iff ht).1 hR⟩

/-- (2) R の座標は (4st, -4s² - t - 1/2)。 -/
theorem part2 {s t : ℝ} {R : Plane} (ht : 0 < t) (hR : IsR s t R) :
    R = !₂[4 * s * t, -4 * s ^ 2 - t - 1 / 2] :=
  (isR_iff ht).1 hR

/-- (3) 点 R の軌跡 C_k の方程式は y = -x²/(4k²) - k - 1/2。 -/
theorem part3 {k : ℝ} (hk : 0 < k) :
    locus k = {X | X 1 = -(X 0) ^ 2 / (4 * k ^ 2) - k - 1 / 2} := by
  ext X
  simp only [locus, Set.mem_ofPred_eq, isR_iff hk, NyushiMath.eq_vec_iff_fin_two]
  constructor
  -- x = 4ks から s = x/(4k) で，これを y = -4s² - k - 1/2 に代入する。
  · rintro ⟨s, hx, hy⟩
    have hs : s = X 0 / (4 * k) := by rw [hx]; field_simp
    rw [hy, hs]
    field_simp
  -- 逆に，どの x に対しても s = x/(4k) がとれる。
  · intro h
    refine ⟨X 0 / (4 * k), by field_simp, ?_⟩
    rw [h]
    field_simp

/-- C と C_k の式から y を消去した方程式 -x² = -x²/(4k²) - k - 1/2 は，
(4k² - 1)x² = 4k³ + 2k² と変形できる。 -/
theorem f_eq_iff {k : ℝ} (hk : 0 < k) (x : ℝ) :
    f x = -x ^ 2 / (4 * k ^ 2) - k - 1 / 2 ↔ (4 * k ^ 2 - 1) * x ^ 2 = 4 * k ^ 3 + 2 * k ^ 2 := by
  rw [f]
  field_simp
  constructor <;> intro h <;> linarith

/-- C と C_k の交点の個数は，x の方程式 (4k² - 1)x² = 4k³ + 2k² の異なる実数解の個数に等しい。 -/
theorem encard_C_inter_locus {k : ℝ} (hk : 0 < k) :
    (C ∩ locus k).encard = {x : ℝ | (4 * k ^ 2 - 1) * x ^ 2 = 4 * k ^ 3 + 2 * k ^ 2}.encard := by
  have h : C ∩ locus k = (fun x ↦ !₂[x, f x]) ''
      {x : ℝ | (4 * k ^ 2 - 1) * x ^ 2 = 4 * k ^ 3 + 2 * k ^ 2} := by
    ext X
    simp only [part3 hk, C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, ← f_eq_iff hk]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨X 0, h₁ ▸ h₂, (NyushiMath.eq_vec_iff_fin_two.2 ⟨rfl, h₁⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
  rw [h, Function.Injective.encard_image]
  exact fun x y hxy ↦ (NyushiMath.vec_eq_iff_fin_two.1 hxy).1

/-- (4) C と C_k が2つの交点をもつような k の値の範囲は k > 1/2。 -/
theorem part4 : kRange = Set.Ioi (1 / 2) := by
  ext k
  rw [kRange, Set.mem_ofPred_eq, Set.mem_Ioi]
  have hiff (hk : 0 < k) : 0 < 4 * k ^ 2 - 1 ↔ 1 / 2 < k := by
    constructor <;> intro h <;> nlinarith
  constructor
  -- 4k² - 1 ≤ 0 なら，左辺 ≤ 0 < 右辺 となり実数解はない。
  · rintro ⟨hk, h⟩
    rw [encard_C_inter_locus hk] at h
    by_contra hk'
    rw [← hiff hk, not_lt] at hk'
    have hempty : {x : ℝ | (4 * k ^ 2 - 1) * x ^ 2 = 4 * k ^ 3 + 2 * k ^ 2} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h₁ : 0 < 4 * k ^ 3 + 2 * k ^ 2 := by positivity
      have h₂ := mul_nonpos_of_nonpos_of_nonneg hk' (sq_nonneg x)
      exact (h₂.trans_lt h₁).ne hx
    simp [hempty] at h
  -- 4k² - 1 > 0 なら，4k³ + 2k² > 0 より異なる2つの実数解をもつ。
  · intro hk'
    have hk : 0 < k := by linarith
    refine ⟨hk, ?_⟩
    rw [encard_C_inter_locus hk, NyushiMath.encard_mul_sq_eq ((hiff hk).2 hk'),
      ite_eq_left (by positivity)]

/-- C と C_k の x² の係数の差：1 - 1/(4k²) = (2k - 1)(2k + 1)/(4k²)。 -/
theorem one_sub_eq {k : ℝ} (hk : k ≠ 0) :
    1 - 1 / (4 * k ^ 2) = (2 * k - 1) * (2 * k + 1) / (4 * k ^ 2) := by
  field_simp
  ring

/-- k > 1/2 のとき，γ = √2k/√(2k - 1) とおくと，C と C_k の交点の x 座標は ±γ で，
-x² - {-x²/(4k²) - k - 1/2} = (1 - 1/(4k²))(x + γ)(γ - x)。 -/
theorem f_sub_eq {k : ℝ} (hk : 1 / 2 < k) (x : ℝ) :
    f x - (-x ^ 2 / (4 * k ^ 2) - k - 1 / 2) =
      (1 - 1 / (4 * k ^ 2)) * (x - -(√2 * k / √(2 * k - 1))) * (√2 * k / √(2 * k - 1) - x) := by
  have hk₀ : k ≠ 0 := by linarith
  have hk₁ : 2 * k - 1 ≠ 0 := by linarith
  have hγ : (√2 * k / √(2 * k - 1)) ^ 2 = 2 * k ^ 2 / (2 * k - 1) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
  have h : (1 - 1 / (4 * k ^ 2)) * (2 * k ^ 2 / (2 * k - 1)) = k + 1 / 2 := by
    rw [one_sub_eq hk₀]
    field_simp
    norm_num
  rw [f]
  linear_combination -(1 - 1 / (4 * k ^ 2)) * hγ - h

/-- (5) k が (4) の範囲にあるとき，S_k = 2√2 k(2k + 1)/(3√(2k - 1))。 -/
theorem part5 {k : ℝ} (hk : k ∈ kRange) :
    S k = 2 * √2 * k * (2 * k + 1) / (3 * √(2 * k - 1)) := by
  rw [part4, Set.mem_Ioi] at hk
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < 2 * k - 1 := by linarith
  have hr : 0 < √(2 * k - 1) := Real.sqrt_pos.2 hk₁
  have hγ : 0 < √2 * k / √(2 * k - 1) := by positivity
  have hc : 0 < 1 - 1 / (4 * k ^ 2) := by
    rw [one_sub_eq hk₀.ne']
    positivity
  -- 上の C と下の C_k の差の積分を1/6公式で計算する。
  have hS : S k = (1 - 1 / (4 * k ^ 2)) *
      (√2 * k / √(2 * k - 1) - -(√2 * k / √(2 * k - 1))) ^ 3 / 6 := by
    rw [S, ← NyushiMath.volume_preimage_toLp_fin_two, region,
      NyushiMath.preimage_toLp_fin_two_closure_enclosed]
    refine NyushiMath.area_closure_enclosed_sub_mul_sub
      (u := fun x ↦ -x ^ 2 / (4 * k ^ 2) - k - 1 / 2) (v := f) (by fun_prop)
      (by unfold f; fun_prop) (fun q ↦ ?_) hc (by linarith) (f_sub_eq hk)
    rw [part3 hk₀]
    exact or_comm
  have h2 : √2 ^ 3 = 2 * √2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have hr3 : √(2 * k - 1) ^ 3 = (2 * k - 1) * √(2 * k - 1) := by
    rw [pow_succ, Real.sq_sqrt hk₁.le]
  have hcube : (√2 * k / √(2 * k - 1) - -(√2 * k / √(2 * k - 1))) ^ 3 =
      16 * √2 * k ^ 3 / ((2 * k - 1) * √(2 * k - 1)) := by
    rw [sub_neg_eq_add, ← two_mul, mul_pow, div_pow, mul_pow, h2, hr3]
    ring
  rw [hS, hcube, one_sub_eq hk₀.ne']
  field_simp
  ring

/-- k が (4) の範囲にあるとき，S_k/k = 2√2(2k + 1)/(3√(2k - 1))。 -/
theorem S_div_eq {k : ℝ} (hk : k ∈ kRange) :
    S k / k = 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1)) := by
  have hk₀ : k ≠ 0 := hk.1.ne'
  rw [part5 hk]
  field_simp

/-- k > 1/2 のとき，2√2(2k + 1)/(3√(2k - 1)) の導関数は
(2√2/3)・(2k - 3)/((2k - 1)√(2k - 1))。 -/
theorem hasDerivAt_ratio {k : ℝ} (hk : 1 / 2 < k) :
    HasDerivAt (fun k ↦ 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1)))
      (2 * √2 / 3 * ((2 * k - 3) / ((2 * k - 1) * √(2 * k - 1)))) k := by
  have hk₁ : 0 < 2 * k - 1 := by linarith
  have hr : 0 < √(2 * k - 1) := Real.sqrt_pos.2 hk₁
  have hsq := Real.sq_sqrt hk₁.le
  have h₁ : HasDerivAt (fun k : ℝ ↦ 2 * √2 * (2 * k + 1)) (2 * √2 * 2) k := by
    simpa using (((hasDerivAt_id k).const_mul 2).add_const 1).const_mul (2 * √2)
  have h₂ : HasDerivAt (fun k : ℝ ↦ 2 * k - 1) 2 k := by
    simpa using ((hasDerivAt_id k).const_mul 2).sub_const 1
  have h₃ := h₁.div ((h₂.sqrt hk₁.ne').const_mul 3) (by positivity)
  refine h₃.congr_deriv ?_
  generalize √(2 * k - 1) = r at hr hsq ⊢
  have hk₂ : k = (r ^ 2 + 1) / 2 := by linarith
  subst hk₂
  rw [show 2 * ((r ^ 2 + 1) / 2) - 1 = r ^ 2 by ring]
  field_simp
  ring

/-- k = 3/2 のとき 2√2(2k + 1)/(3√(2k - 1)) = 8/3。 -/
theorem ratio_three_halves : 2 * √2 * (2 * (3 / 2) + 1) / (3 * √(2 * (3 / 2) - 1)) = 8 / 3 := by
  rw [show (2 : ℝ) * (3 / 2) - 1 = 2 by norm_num]
  field_simp
  norm_num

/-- 増減表：2√2(2k + 1)/(3√(2k - 1)) は 1/2 < k ≤ 3/2 で減少，k ≥ 3/2 で増加し，k = 3/2 で
最小値 8/3 をとる。 -/
theorem le_ratio {k : ℝ} (hk : 1 / 2 < k) :
    8 / 3 ≤ 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1)) := by
  have hc : ContinuousOn (fun k ↦ 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1))) (Set.Ioi (1 / 2)) :=
    fun x hx ↦ (hasDerivAt_ratio hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun k ↦ 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1)))
      (Set.Ioi (1 / 2) ∩ Set.Iic (3 / 2)) := by
    refine strictAntiOn_of_deriv_neg ((convex_Ioi _).inter (convex_Iic _))
      (hc.mono Set.inter_subset_left) fun x hx ↦ ?_
    rw [Set.Ioi_inter_Iic, interior_Ioc] at hx
    have hx₁ : 0 < 2 * x - 1 := by linarith [hx.1]
    rw [(hasDerivAt_ratio hx.1).deriv]
    exact mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (by linarith [hx.2]) (by positivity))
  have hmono : StrictMonoOn (fun k ↦ 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1)))
      (Set.Ioi (1 / 2) ∩ Set.Ici (3 / 2)) := by
    refine strictMonoOn_of_deriv_pos ((convex_Ioi _).inter (convex_Ici _))
      (hc.mono Set.inter_subset_left) fun x hx ↦ ?_
    have hx₂ := (interior_mono Set.inter_subset_right).trans interior_Ici.subset hx
    have hx₁ : 1 / 2 < x := by linarith [Set.mem_Ioi.1 hx₂]
    have hx₀ : 0 < 2 * x - 1 := by linarith
    rw [(hasDerivAt_ratio hx₁).deriv]
    exact mul_pos (by positivity)
      (div_pos (by linarith [Set.mem_Ioi.1 hx₂]) (by positivity))
  rcases eq_or_ne k (3 / 2) with rfl | hne
  · exact ratio_three_halves.ge
  · have h := NyushiMath.lt_of_strictAntiOn_of_strictMonoOn hanti hmono
      (Set.mem_Ioi.2 (by norm_num)) hk hne
    exact ratio_three_halves.ge.trans h.le

/-- k → ∞ のとき 2√2(2k + 1)/(3√(2k - 1)) → ∞。 -/
theorem tendsto_ratio_atTop :
    Filter.Tendsto (fun k ↦ 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1))) Filter.atTop
      Filter.atTop := by
  -- 2k + 1 ≥ 2k - 1 より，値は (2√2/3)√(2k - 1) 以上。
  have h : Filter.Tendsto (fun k : ℝ ↦ 2 * √2 / 3 * √(2 * k - 1)) Filter.atTop Filter.atTop :=
    (Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_right _ (-1)
      (Filter.tendsto_id.const_mul_atTop two_pos))).const_mul_atTop (by positivity)
  refine Filter.tendsto_atTop_mono' _ ?_ h
  filter_upwards [Filter.eventually_gt_atTop (1 / 2 : ℝ)] with k hk
  have hk₁ : 0 < 2 * k - 1 := by linarith
  have hr : 0 < √(2 * k - 1) := Real.sqrt_pos.2 hk₁
  rw [le_div_iff₀ (by positivity)]
  have : 2 * √2 / 3 * √(2 * k - 1) * (3 * √(2 * k - 1)) = 2 * √2 * (2 * k - 1) := by
    linear_combination 2 * √2 * Real.sq_sqrt hk₁.le
  rw [this]
  gcongr
  linarith

/-- (6) k が (4) の範囲を動くとき，S_k/k のとり得る値の範囲は S_k/k ≥ 8/3。 -/
theorem part6 : (fun k ↦ S k / k) '' kRange = Set.Ici (8 / 3) := by
  rw [Set.image_congr fun k hk ↦ S_div_eq hk, part4]
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun k hk ↦ le_ratio hk) fun y hy ↦ ?_
  -- k = 3/2 で 8/3 をとり，k → ∞ で ∞ に発散するので，中間値の定理から 8/3 以上のすべての値をとる。
  obtain ⟨K, hKy, hK⟩ := ((tendsto_ratio_atTop.eventually_ge_atTop y).and
    (Filter.eventually_ge_atTop (3 / 2 : ℝ))).exists
  have hc : ContinuousOn (fun k ↦ 2 * √2 * (2 * k + 1) / (3 * √(2 * k - 1)))
      (Set.Icc (3 / 2) K) := fun x hx ↦
    (hasDerivAt_ratio (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨k, hk, rfl⟩ := intermediate_value_Icc hK hc ⟨ratio_three_halves.trans_le hy, hKy⟩
  exact ⟨k, Set.mem_Ioi.2 (by linarith [hk.1]), rfl⟩

namespace Alt.Vieta

/-- 3次方程式 u³ + pu + q = 0 が相異なる2解 α，β をもつとき，残りの解を γ とすると，解と係数の関係
α + β + γ = 0，αβ + βγ + γα = p，αβγ = -q が成り立つ。 -/
theorem exists_third_root {p q α β : ℝ} (h : α ≠ β) (hα : α ^ 3 + p * α + q = 0)
    (hβ : β ^ 3 + p * β + q = 0) :
    ∃ γ, α + β + γ = 0 ∧ α * β + β * γ + γ * α = p ∧ α * β * γ = -q := by
  have hp : (α - β) * (α ^ 2 + α * β + β ^ 2 + p) = 0 := by linear_combination hα - hβ
  have hp' := (mul_eq_zero.1 hp).resolve_left (sub_ne_zero.2 h)
  exact ⟨-(α + β), by ring, by linear_combination -hp', by linear_combination hα - α * hp'⟩

/-- (2) 別解（3次方程式の解と係数の関係）：R の座標は (4st, -4s² - t - 1/2)。 -/
theorem part2 {s t : ℝ} {R : Plane} (ht : 0 < t) (hR : IsR s t R) :
    R = !₂[4 * s * t, -4 * s ^ 2 - t - 1 / 2] := by
  obtain ⟨α, β, h, hR⟩ := hR
  obtain ⟨hadd, hmul⟩ := add_and_mul_of_isContacts ht h
  have hmem : R ∈ normal α ∩ normal β := hR ▸ Set.mem_singleton R
  rw [Set.mem_inter_iff, mem_normal_iff, mem_normal_iff] at hmem
  -- R(x, y) を通る法線の足の x 座標 u は u³ + (y + 1/2)u - x/2 = 0 の解で，α，β はその2つ。
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_third_root (p := R 1 + 1 / 2) (q := -(R 0 / 2)) h.2.ne
    (by linarith [hmem.1]) (by linarith [hmem.2])
  -- 残りの解は γ = -(α + β) = -2s で，x/2 = αβγ，y + 1/2 = αβ + γ(α + β)。
  have hγ : γ = -2 * s := by linarith
  subst hγ
  refine NyushiMath.eq_vec_iff_fin_two.2 ⟨?_, ?_⟩
  · linear_combination -2 * h₃ - 4 * s * hmul
  · linear_combination -h₂ + hmul - 2 * s * hadd

end Alt.Vieta

namespace Alt.Discriminant

/-- k が (4) の範囲にあるとき，m = √(2k - 1) とおくと S_k/k = (2√2/3)(m + 2/m)。 -/
theorem S_div_eq_add {k : ℝ} (hk : k ∈ kRange) :
    S k / k = 2 * √2 / 3 * (√(2 * k - 1) + 2 / √(2 * k - 1)) := by
  have hk' : 1 / 2 < k := by rwa [part4] at hk
  have hk₁ : 0 < 2 * k - 1 := by linarith
  have hr : 0 < √(2 * k - 1) := Real.sqrt_pos.2 hk₁
  rw [S_div_eq hk]
  field_simp
  linear_combination -Real.sq_sqrt hk₁.le

/-- m + 2/m = q を満たす正の実数 m が存在するのは，2次方程式 m² - qm + 2 = 0 が正の解をもつとき，
つまり（2解の積が 2 > 0 なので）判別式 q² - 8 ≥ 0 かつ2解の和 q > 0 のときで，q ≥ 2√2 と同値。 -/
theorem exists_add_div_eq_iff (q : ℝ) : (∃ m > 0, m + 2 / m = q) ↔ 2 * √2 ≤ q := by
  have h : (∃ m > 0, m + 2 / m = q) ↔ ∃ m > (0 : ℝ), 1 * m ^ 2 + -q * m + 2 = 0 := by
    refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
    have hm₀ : m ≠ 0 := ne_of_gt hm
    field_simp
    constructor <;> intro h <;> linarith
  have hs : (2 * √2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h, NyushiMath.exists_quadratic_eq_zero_Ioi_iff one_pos]
  constructor
  · rintro (h | ⟨hD, hq⟩)
    · norm_num at h
    · exact le_of_sq_le_sq (by linarith) (by linarith)
  · intro hq
    have hs₀ : 0 < 2 * √2 := by positivity
    exact Or.inr ⟨by nlinarith, by linarith⟩

/-- (6) 別解（置き換えと判別式）：S_k/k のとり得る値の範囲は S_k/k ≥ 8/3。 -/
theorem part6 : (fun k ↦ S k / k) '' kRange = Set.Ici (8 / 3) := by
  have h2 := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have h2₀ : 0 < √2 := by positivity
  ext y
  -- y = (2√2/3)q とおくと，y ≥ 8/3 は q ≥ 2√2 と同値。
  obtain ⟨q, rfl⟩ : ∃ q, y = 2 * √2 / 3 * q := ⟨3 / (2 * √2) * y, by field_simp⟩
  have hy : 2 * √2 / 3 * q ∈ Set.Ici (8 / 3) ↔ 2 * √2 ≤ q := by
    rw [Set.mem_Ici, show (8 : ℝ) / 3 = 2 * √2 / 3 * (2 * √2) by linear_combination -4 / 3 * h2]
    exact mul_le_mul_iff_right₀ (by positivity)
  rw [hy, ← exists_add_div_eq_iff]
  constructor
  · rintro ⟨k, hk, hkq⟩
    have hk' : 1 / 2 < k := by rwa [part4] at hk
    refine ⟨√(2 * k - 1), Real.sqrt_pos.2 (by linarith), ?_⟩
    dsimp only at hkq
    rw [S_div_eq_add hk] at hkq
    exact mul_left_cancel₀ (by positivity) hkq
  -- m > 0 に対して k = (m² + 1)/2 > 1/2 とすれば √(2k - 1) = m。
  · rintro ⟨m, hm, rfl⟩
    have hk : (m ^ 2 + 1) / 2 ∈ kRange := by
      rw [part4, Set.mem_Ioi]
      have : 0 < m ^ 2 := by positivity
      linarith
    refine ⟨(m ^ 2 + 1) / 2, hk, ?_⟩
    dsimp only
    rw [S_div_eq_add hk, show 2 * ((m ^ 2 + 1) / 2) - 1 = m ^ 2 by ring, Real.sqrt_sq hm.le]

end Alt.Discriminant

end NyushiMath.TUS.Y2026.SciCommon.Problem03
