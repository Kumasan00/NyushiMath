module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Volume

/-!
# 東京理科大学 2026年度入試 理学部第一部 数学科・応用数学科指定 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/Math/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.Math.Problem02

open MeasureTheory
open scoped Real

/-- y ≥ x² + z² かつ x ≥ y² + z² をみたす点 (x, y, z) の全体からなる立体 D。 -/
def D : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ≥ p.1 ^ 2 + p.2.2 ^ 2 ∧ p.1 ≥ p.2.1 ^ 2 + p.2.2 ^ 2}

/-- 平面 z = k。 -/
def plane (k : ℝ) : Set (ℝ × ℝ × ℝ) := {p | p.2.2 = k}

/-- (3)(a) の対象：立体 D と平面 z = k が共有点をもつような実数 k 全体。 -/
def heights : Set ℝ := {k | (D ∩ plane k).Nonempty}

/-- 平面 z = k で立体 D を切った切り口（平面 z = k 上の点 (x, y, k) を (x, y) で表す）。 -/
def crossSection (k : ℝ) : Set (ℝ × ℝ) := {q | (q.1, q.2, k) ∈ D}

/-- x ≠ y のとき，y = x² + a と x = y² + a は，2式の差と和をとると，x + y = -1，xy = a + 1 と同値。 -/
theorem curves_iff_of_ne {a x y : ℝ} (hxy : x ≠ y) :
    y = x ^ 2 + a ∧ x = y ^ 2 + a ↔ x + y = -1 ∧ x * y = a + 1 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h : (x - y) * (x + y + 1) = 0 := by linear_combination h₂ - h₁
    have hs : x + y = -1 := by
      linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hxy)
    exact ⟨hs, by linear_combination (1 / 2) * (h₁ + h₂) + (1 / 2) * (x + y - 2) * hs⟩
  · rintro ⟨hs, hp⟩
    exact ⟨by linear_combination (1 - x) * hs + hp, by linear_combination (1 - y) * hs + hp⟩

/-- (1) y = x² + a と x = y² + a をともにみたし，かつ x ≠ y である実数 x，y が存在するような a の範囲は
a < -3/4。 -/
theorem part1 (a : ℝ) :
    (∃ x y : ℝ, y = x ^ 2 + a ∧ x = y ^ 2 + a ∧ x ≠ y) ↔ a < -3 / 4 := by
  -- x，y は t² + t + a + 1 = 0 の異なる2つの実数解
  have h := NyushiMath.exists_ne_add_eq_mul_eq_iff (-1) (a + 1)
  calc _ ↔ ∃ x y : ℝ, x ≠ y ∧ x + y = -1 ∧ x * y = a + 1 := by
        refine exists₂_congr fun x y ↦ ?_
        rw [← and_assoc, and_comm]
        exact and_congr_right curves_iff_of_ne
    _ ↔ 0 < (-1) ^ 2 - 4 * (a + 1) := h
    _ ↔ a < -3 / 4 := by constructor <;> intro h <;> linarith

/-- (2) y = x² + a と x = y² + a をともにみたし，かつ x = y である実数 x，y が存在するような a の範囲は
a ≤ 1/4。 -/
theorem part2 (a : ℝ) :
    (∃ x y : ℝ, y = x ^ 2 + a ∧ x = y ^ 2 + a ∧ x = y) ↔ a ≤ 1 / 4 := by
  -- x は x² - x + a = 0 の実数解
  have h := NyushiMath.exists_quadratic_eq_zero_iff (a := 1) (b := -1) (c := a) one_ne_zero
  calc _ ↔ ∃ x : ℝ, 1 * x ^ 2 + -1 * x + a = 0 := by
        constructor
        · rintro ⟨x, _, h₁, _, rfl⟩
          exact ⟨x, by linear_combination -h₁⟩
        · rintro ⟨x, hx⟩
          exact ⟨x, x, by linear_combination -hx, by linear_combination -hx, rfl⟩
    _ ↔ 0 ≤ (-1) ^ 2 - 4 * 1 * a := h
    _ ↔ a ≤ 1 / 4 := by constructor <;> intro h <;> linarith

/-- 2つの放物線 y = x² + k²，x = y² + k² の共有点は，(1) より k² < -3/4 となることはないので，
すべて直線 y = x 上にある。 -/
theorem eq_of_mem_curves {k x y : ℝ} (h₁ : y = x ^ 2 + k ^ 2) (h₂ : x = y ^ 2 + k ^ 2) : x = y := by
  by_contra hxy
  have := (part1 (k ^ 2)).1 ⟨x, y, h₁, h₂, hxy⟩
  linarith [sq_nonneg k]

/-- (1)(2) より，2つの放物線 y = x² + k²，x = y² + k² が共有点をもつのは k² ≤ 1/4 のとき。 -/
theorem exists_mem_curves_iff (k : ℝ) :
    (∃ x y : ℝ, y = x ^ 2 + k ^ 2 ∧ x = y ^ 2 + k ^ 2) ↔ k ^ 2 ≤ 1 / 4 := by
  rw [← part2]
  exact exists₂_congr fun x y ↦
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂, eq_of_mem_curves h₁ h₂⟩, fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩⟩

/-- 切り口は直線 y = x に関して対称。 -/
theorem swap_mem_crossSection {k : ℝ} {q : ℝ × ℝ} (hq : q ∈ crossSection k) :
    q.swap ∈ crossSection k := ⟨hq.2, hq.1⟩

/-- 切り口の y ≤ x の部分は，放物線 y = x² + k² と直線 y = x の間の部分である
（このとき 0 ≤ y ≤ x なので，x ≥ x² + k² ≥ y² + k² は自動的に成り立つ）。 -/
theorem mem_crossSection_iff_of_le {k : ℝ} {q : ℝ × ℝ} (hq : q.2 ≤ q.1) :
    q ∈ crossSection k ↔ q.1 ^ 2 + k ^ 2 ≤ q.2 := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hy : 0 ≤ q.2 := le_trans (by positivity) h
  have := pow_le_pow_left₀ hy hq 2
  change q.2 ^ 2 + k ^ 2 ≤ q.1
  linarith

/-- 不等式 y ≥ x² + k² と x ≥ y² + k² の表す2つの領域が共有点をもつのは，
2つの放物線 y = x² + k²，x = y² + k² が共有点をもつとき。 -/
theorem crossSection_nonempty_iff (k : ℝ) :
    (crossSection k).Nonempty ↔ ∃ x y : ℝ, y = x ^ 2 + k ^ 2 ∧ x = y ^ 2 + k ^ 2 := by
  constructor
  · rintro ⟨q, hq⟩
    -- 対称性より y ≤ x としてよい
    wlog hle : q.2 ≤ q.1 generalizing q
    · exact this q.swap (swap_mem_crossSection hq) (le_of_not_ge hle)
    -- 直線 y = x 上で x² + k² - x は，0 で 0 以上，q の x 座標で 0 以下になる
    have h₁ := (mem_crossSection_iff_of_le hle).1 hq
    have hx : 0 ≤ q.1 := (le_trans (by positivity) h₁).trans hle
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hx
      (f := fun t ↦ t ^ 2 + k ^ 2 - t) (by fun_prop)
      (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith [sq_nonneg k]⟩)
    exact ⟨t, t, by linarith, by linarith⟩
  · rintro ⟨x, y, h₁, h₂⟩
    exact ⟨(x, y), h₁.ge, h₂.ge⟩

/-- 立体 D と平面 z = k が共有点をもつのは，切り口が空でないとき。 -/
theorem mem_heights_iff_nonempty (k : ℝ) : k ∈ heights ↔ (crossSection k).Nonempty := by
  constructor
  · rintro ⟨⟨x, y, z⟩, hD, rfl⟩
    exact ⟨(x, y), hD⟩
  · rintro ⟨q, hq⟩
    exact ⟨(q.1, q.2, k), hq, rfl⟩

/-- 立体 D と平面 z = k が共有点をもつのは k² ≤ 1/4 のとき。 -/
theorem mem_heights_iff (k : ℝ) : k ∈ heights ↔ k ^ 2 ≤ 1 / 4 := by
  rw [mem_heights_iff_nonempty, crossSection_nonempty_iff, exists_mem_curves_iff]

/-- (3)(a) 立体 D と平面 z = k が共有点をもつための k の範囲は -1/2 ≤ k ≤ 1/2。 -/
theorem part3_1 : heights = Set.Icc (-1 / 2) (1 / 2) := by
  ext k
  rw [mem_heights_iff, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, sq_le_sq,
    abs_of_pos (one_half_pos (α := ℝ)), abs_le, Set.mem_Icc, neg_div]

/-- 直線 y = x に関して対称な有界閉集合の面積は，y ≤ x の部分の面積の2倍。 -/
theorem volume_eq_two_mul_of_symm {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hsymm : ∀ q ∈ S, q.swap ∈ S) :
    (volume S).toReal = 2 * (volume (S ∩ {q | q.2 ≤ q.1})).toReal := by
  have hc : IsCompact (S ∩ {q | q.2 ≤ q.1}) :=
    hS.inter_right (isClosed_le continuous_snd continuous_fst)
  have hc' : IsCompact (Prod.swap ⁻¹' (S ∩ {q | q.2 ≤ q.1})) :=
    (Homeomorph.prodComm ℝ ℝ).isCompact_preimage.2 hc
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Measure.measurePreserving_swap
  have hU : S = S ∩ {q | q.2 ≤ q.1} ∪ Prod.swap ⁻¹' (S ∩ {q | q.2 ≤ q.1}) := by
    ext q
    constructor
    · intro hq
      exact (le_total q.2 q.1).imp (fun h ↦ ⟨hq, h⟩) fun h ↦ ⟨hsymm q hq, h⟩
    · rintro (hq | hq)
      · exact hq.1
      · exact hsymm _ hq.1
  conv_lhs => rw [hU]
  rw [NyushiMath.volume_union_of_inter_subset_line hc hc' (a := 1) (b := -1)
      (Or.inl one_ne_zero) 0, hswap.measure_preimage hc.measurableSet.nullMeasurableSet, two_mul]
  rintro q ⟨h₁, h₂⟩
  have h₁' : q.2 ≤ q.1 := h₁.2
  have h₂' : q.1 ≤ q.2 := h₂.2
  change 1 * q.1 + -1 * q.2 = 0
  linarith

/-- 立体 D は有界で，0 ≤ x ≤ 2，0 ≤ y ≤ 2，-1/2 ≤ z ≤ 1/2 の範囲にある。 -/
theorem D_subset : D ⊆ Set.Icc 0 2 ×ˢ Set.Icc 0 2 ×ˢ Set.Icc (-1 / 2) (1 / 2) := by
  rintro ⟨x, y, z⟩ hq
  have hz : z ∈ heights := ⟨(x, y, z), hq, rfl⟩
  rw [part3_1] at hz
  have h₁ : x ^ 2 + z ^ 2 ≤ y := hq.1
  have h₂ : y ^ 2 + z ^ 2 ≤ x := hq.2
  have hx₀ : 0 ≤ x := le_trans (by positivity) h₂
  have hy₀ : 0 ≤ y := le_trans (by positivity) h₁
  -- 2式の和から (x - 1/2)² + (y - 1/2)² ≤ 1/2
  have h : (x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2 ≤ 1 / 2 := by linarith [sq_nonneg z]
  have hx : x ≤ 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hy : y ≤ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  exact ⟨⟨hx₀, hx⟩, ⟨hy₀, hy⟩, hz⟩

/-- 立体 D は有界閉集合。 -/
theorem isCompact_D : IsCompact D := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_ D_subset
  have h₁ : IsClosed {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.2 ^ 2 ≤ p.2.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h₂ : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ^ 2 + p.2.2 ^ 2 ≤ p.1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h₁.inter h₂

/-- 切り口は有界閉集合。 -/
theorem isCompact_crossSection (k : ℝ) : IsCompact (crossSection k) := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 2)
    |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2))).of_isClosed_subset
    (isCompact_D.isClosed.preimage (by fun_prop)) fun q hq ↦ ?_
  obtain ⟨h₁, h₂, _⟩ := D_subset hq
  exact ⟨h₁, h₂⟩

/-- k が (a) の範囲にあるとき，2つの放物線の共有点の x 座標，すなわち x² - x + k² = 0 の2解
α ≤ β があり，解と係数の関係から α + β = 1，αβ = k²。 -/
theorem exists_roots {k : ℝ} (hk : k ∈ heights) : ∃ α β : ℝ, α ≤ β ∧ α + β = 1 ∧ α * β = k ^ 2 := by
  obtain ⟨x, _, h, _, rfl⟩ := (part2 _).2 ((mem_heights_iff k).1 hk)
  rcases le_total x (1 - x) with hx | hx
  · exact ⟨x, 1 - x, hx, by ring, by linear_combination h⟩
  · exact ⟨1 - x, x, hx, by ring, by linear_combination h⟩

/-- 切り口の y ≤ x の部分は，α ≤ x ≤ β で放物線 y = x² + k² と直線 y = x の間の部分である。 -/
theorem crossSection_inter_eq {k α β : ℝ} (hαβ : α ≤ β) (hs : α + β = 1) (hp : α * β = k ^ 2) :
    crossSection k ∩ {q | q.2 ≤ q.1} =
      {q | q.1 ∈ Set.Icc α β ∧ q.2 ∈ Set.Icc (q.1 ^ 2 + k ^ 2) q.1} := by
  ext q
  constructor
  · rintro ⟨hq, hle⟩
    have h := (mem_crossSection_iff_of_le hle).1 hq
    have hf : (q.1 - α) * (q.1 - β) ≤ 0 := by
      have hle' : q.2 ≤ q.1 := hle
      linear_combination h + hle' - q.1 * hs + hp
    exact ⟨⟨by nlinarith, by nlinarith⟩, h, hle⟩
  · rintro ⟨_, h, hle⟩
    exact ⟨(mem_crossSection_iff_of_le hle).2 h, hle⟩

/-- 2解の差について β - α = √((α + β)² - 4αβ) なので，(β - α)³ = (1 - 4k²)^(3/2)。 -/
theorem sub_pow_three_eq {k α β : ℝ} (hαβ : α ≤ β) (hs : α + β = 1) (hp : α * β = k ^ 2) :
    (β - α) ^ 3 = (1 - 4 * k ^ 2) ^ ((3 : ℝ) / 2) := by
  have h : 1 - 4 * k ^ 2 = (β - α) ^ 2 := by linear_combination 4 * hp - (α + β + 1) * hs
  rw [h, ← Real.rpow_natCast (β - α) 2, ← Real.rpow_mul (sub_nonneg.2 hαβ),
    ← Real.rpow_natCast (β - α) 3]
  norm_num

/-- (3)(b) k が (a) の条件をみたすとき，平面 z = k で D を切った切り口の面積は (1/3)(1 - 4k²)^(3/2)。 -/
theorem part3_2 {k : ℝ} (hk : k ∈ heights) :
    (volume (crossSection k)).toReal = 1 / 3 * (1 - 4 * k ^ 2) ^ ((3 : ℝ) / 2) := by
  obtain ⟨α, β, hαβ, hs, hp⟩ := exists_roots hk
  -- 直線 y = x に関する対称性と 1/6 公式
  rw [volume_eq_two_mul_of_symm (isCompact_crossSection k) fun _ ↦ swap_mem_crossSection,
    crossSection_inter_eq hαβ hs hp,
    NyushiMath.area_between_sub_mul_sub (u := fun x ↦ x ^ 2 + k ^ 2) (v := fun x ↦ x)
      zero_le_one hαβ (by fun_prop) (by fun_prop) fun x _ ↦ by linear_combination (-x) * hs + hp,
    ← sub_pow_three_eq hαβ hs hp]
  ring

/-- 立体 D の体積は，切り口の面積を -1/2 ≤ z ≤ 1/2 で積分したもの。 -/
theorem volume_D_eq_integral :
    (volume D).toReal =
      ∫ z in (-(1 / 2) : ℝ)..(1 / 2), 1 / 3 * (1 - 4 * z ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [NyushiMath.volume_eq_integral_slice_z isCompact_D.measurableSet isCompact_D.isBounded
    (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2) fun q hq ↦ by
      rw [← neg_div]
      exact (D_subset hq).2.2]
  refine intervalIntegral.integral_congr fun z hz ↦ part3_2 ?_
  rwa [part3_1, neg_div, ← Set.uIcc_of_le (by norm_num)]

/-- ∫₀^{π/2} cos⁴ θ dθ = 3π/16。 -/
theorem integral_cos_pow_four : ∫ θ in (0 : ℝ)..π / 2, Real.cos θ ^ 4 = 3 * π / 16 := by
  have h₂ : ∫ θ in (0 : ℝ)..π / 2, Real.cos θ ^ 2 = π / 4 := by
    rw [integral_cos_sq]
    simp
    ring
  have h := integral_cos_pow (a := 0) (b := π / 2) (n := 2)
  norm_num [h₂] at h
  linarith

/-- z = (1/2) sin θ（0 ≤ θ ≤ π/2）とおくと，cos θ ≥ 0 より (1 - 4z²)^(3/2) = cos³ θ。 -/
theorem rpow_eq_cos_pow_three {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) :
    (1 - 4 * (1 / 2 * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2) = Real.cos θ ^ 3 := by
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  rw [show 1 - 4 * (1 / 2 * Real.sin θ) ^ 2 = Real.cos θ ^ 2 by rw [Real.cos_sq']; ring,
    ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos, ← Real.rpow_natCast (Real.cos θ) 3]
  norm_num

/-- (1 - 4z²)^(3/2) は 0 ≤ z ≤ 1/2 で連続。 -/
theorem continuousOn_rpow :
    ContinuousOn (fun z : ℝ ↦ (1 - 4 * z ^ 2) ^ ((3 : ℝ) / 2)) (Set.Icc 0 (1 / 2)) :=
  ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by norm_num)

/-- z = (1/2) sin θ と置換すると，∫₀^{1/2} (1 - 4z²)^(3/2) dz = (1/2)∫₀^{π/2} cos⁴ θ dθ。 -/
theorem integral_eq_integral_cos :
    ∫ z in (0 : ℝ)..1 / 2, (1 - 4 * z ^ 2) ^ ((3 : ℝ) / 2) =
      1 / 2 * ∫ θ in (0 : ℝ)..π / 2, Real.cos θ ^ 4 := by
  have hsub : (fun θ ↦ 1 / 2 * Real.sin θ) '' Set.uIcc 0 (π / 2) ⊆ Set.Icc 0 (1 / 2) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Set.uIcc_of_le (by positivity)] at hθ
    have h₀ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    exact ⟨by positivity, by linarith [Real.sin_le_one θ]⟩
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := π / 2)
    (f := fun θ ↦ 1 / 2 * Real.sin θ) (f' := fun θ ↦ 1 / 2 * Real.cos θ)
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul _) (by fun_prop)
    (continuousOn_rpow.mono hsub)
  simp only [Real.sin_zero, Real.sin_pi_div_two, mul_zero, mul_one] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hθ
  simp only [Function.comp_apply]
  rw [rpow_eq_cos_pow_three hθ]
  ring

/-- (3)(c) 立体 D の体積は π/16。 -/
theorem part3_3 : (volume D).toReal = π / 16 := by
  -- 被積分関数は偶関数
  rw [volume_D_eq_integral, intervalIntegral.integral_const_mul,
    NyushiMath.integral_of_even (fun z ↦ by rw [neg_sq])
      (continuousOn_rpow.intervalIntegrable_of_Icc (by norm_num)), integral_eq_integral_cos,
    integral_cos_pow_four]
  ring

namespace Alt.AddInequalities

/-- (3)(a) 別解（2式の和）：y ≥ x² + k² と x ≥ y² + k² の和から
2k² ≤ x + y - x² - y² = 1/2 - (x - 1/2)² - (y - 1/2)² ≤ 1/2。逆に k² ≤ 1/4 なら，
点 (1/2, 1/2, k) が共有点である。 -/
theorem part3_1 : heights = Set.Icc (-1 / 2) (1 / 2) := by
  ext k
  constructor
  · rintro ⟨⟨x, y, z⟩, ⟨h₁, h₂⟩, rfl⟩
    have h : z ^ 2 ≤ (1 / 2) ^ 2 := by
      simp only [ge_iff_le] at h₁ h₂
      linarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]
    rw [neg_div]
    exact abs_le.1 (abs_le_of_sq_le_sq h one_half_pos.le)
  · rintro ⟨h₁, h₂⟩
    have h : (1 / 2 : ℝ) ^ 2 + k ^ 2 ≤ 1 / 2 := by nlinarith
    exact ⟨(1 / 2, 1 / 2, k), ⟨h, h⟩, rfl⟩

end Alt.AddInequalities

namespace Alt.Vertical

/-- k² = αβ，α + β = 1 より，α - k² = α²。 -/
theorem sub_sq_eq {k α β : ℝ} (hs : α + β = 1) (hp : α * β = k ^ 2) : α - k ^ 2 = α ^ 2 := by
  linear_combination hp - α * hs

/-- 切り口は，α ≤ x ≤ β で2曲線 y = x² + k² と y = √(x - k²) の間の部分である。 -/
theorem crossSection_eq {k α β : ℝ} (hαβ : α ≤ β) (hs : α + β = 1)
    (hp : α * β = k ^ 2) :
    crossSection k =
      {q | q.1 ∈ Set.Icc α β ∧ q.2 ∈ Set.Icc (q.1 ^ 2 + k ^ 2) √(q.1 - k ^ 2)} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h₁, h₂⟩
    simp only [ge_iff_le] at h₁ h₂
    have hx : 0 ≤ x := le_trans (by positivity) h₂
    have hxx : x ^ 2 + k ^ 2 ≤ x := by
      rcases le_total y x with h | h
      · exact h₁.trans h
      · linarith [pow_le_pow_left₀ hx h 2]
    have hf : (x - α) * (x - β) ≤ 0 := by linear_combination hxx - x * hs + hp
    exact ⟨⟨by nlinarith, by nlinarith⟩, h₁, Real.le_sqrt_of_sq_le (by linarith)⟩
  · rintro ⟨⟨hx, _⟩, h₁, h₂⟩
    have hy : 0 ≤ y := le_trans (by positivity) h₁
    -- x ≥ α より x - k² ≥ α² ≥ 0
    have hxk : 0 ≤ x - k ^ 2 := by
      linarith [sub_sq_eq hs hp, sq_nonneg α, (hx : α ≤ x)]
    have h := (Real.le_sqrt hy hxk).1 h₂
    exact ⟨h₁, (by linarith : y ^ 2 + k ^ 2 ≤ x)⟩

/-- α ≤ x ≤ β で x² + k² ≤ √(x - k²)。 -/
theorem sq_add_le_sqrt {k α β x : ℝ} (hs : α + β = 1) (hp : α * β = k ^ 2)
    (hx : x ∈ Set.Icc α β) : x ^ 2 + k ^ 2 ≤ √(x - k ^ 2) := by
  have hxx : x ^ 2 + k ^ 2 ≤ x := by
    linear_combination mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2) + x * hs - hp
  refine Real.le_sqrt_of_sq_le ?_
  linarith [pow_le_pow_left₀ (by positivity) hxx 2]

/-- √(x - k²) の定積分：β - k² = β²，α - k² = α² より，
∫_α^β √(x - k²) dx = (2/3)(β³ - α³)。 -/
theorem integral_sqrt_sub {k α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : α + β = 1)
    (hp : α * β = k ^ 2) :
    ∫ x in α..β, √(x - k ^ 2) = 2 / 3 * (β ^ 3 - α ^ 3) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ √x), sub_sq_eq hs hp,
    sub_sq_eq ((add_comm β α).trans hs) ((mul_comm β α).trans hp),
    NyushiMath.integral_sqrt (sq_nonneg α) (sq_nonneg β), Real.sqrt_sq hα, Real.sqrt_sq hβ]
  ring

/-- (3)(b) 別解（x で積分）：切り口は α ≤ x ≤ β で2曲線 y = x² + k² と y = √(x - k²) の間の部分なので，
対称性を使わずに，面積は ∫_α^β (√(x - k²) - (x² + k²)) dx = (β - α)³/3。 -/
theorem part3_2 {k : ℝ} (hk : k ∈ heights) :
    (volume (crossSection k)).toReal = 1 / 3 * (1 - 4 * k ^ 2) ^ ((3 : ℝ) / 2) := by
  obtain ⟨α, β, hαβ, hs, hp⟩ := exists_roots hk
  have hα : 0 ≤ α := by linarith [sub_sq_eq hs hp, sq_nonneg α, sq_nonneg k]
  have hu : Continuous fun x : ℝ ↦ x ^ 2 + k ^ 2 := by fun_prop
  have hv : Continuous fun x : ℝ ↦ √(x - k ^ 2) := by fun_prop
  rw [crossSection_eq hαβ hs hp,
    NyushiMath.area_between (f := fun x ↦ x ^ 2 + k ^ 2) (g := fun x ↦ √(x - k ^ 2)) hαβ
      hu.integrableOn_Icc hv.integrableOn_Icc fun x hx ↦ sq_add_le_sqrt hs hp hx,
    intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (hu.intervalIntegrable _ _),
    integral_sqrt_sub hα (hα.trans hαβ) hs hp,
    intervalIntegral.integral_add (by simp) (by simp), integral_pow,
    intervalIntegral.integral_const, smul_eq_mul, ← sub_pow_three_eq hαβ hs hp]
  norm_num
  linear_combination (β - α) * hp

end Alt.Vertical

namespace Alt.ParallelPlane

/-- 立体 D は平面 y = x に関して対称なので，体積は y ≤ x の部分の体積の2倍。 -/
theorem volume_D_eq_two_mul :
    (volume D).toReal = 2 * (volume (D ∩ {q | q.2.1 ≤ q.1})).toReal := by
  set S := D ∩ {q : ℝ × ℝ × ℝ | q.2.1 ≤ q.1}
  have hS : IsCompact S :=
    isCompact_D.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hswap := NyushiMath.volume_preserving_swap_xy
  -- 平面 y = x に関して対称な部分
  set S' := (fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2)) ⁻¹' S
  have hU : D = S ∪ S' := by
    ext q
    constructor
    · intro hq
      exact (le_total q.2.1 q.1).imp (fun h ↦ ⟨hq, h⟩) fun h ↦ ⟨⟨hq.2, hq.1⟩, h⟩
    · rintro (hq | hq)
      · exact hq.1
      · exact ⟨hq.1.2, hq.1.1⟩
  have hS' : IsCompact S' :=
    isCompact_D.of_isClosed_subset (hS.isClosed.preimage (by fun_prop))
      (hU ▸ Set.subset_union_right)
  have hvol : volume S' = volume S :=
    hswap.measure_preimage hS.measurableSet.nullMeasurableSet
  -- 重なりは平面 y = x 上にあり，体積は 0
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hf : LinearMap.fst ℝ ℝ (ℝ × ℝ) - LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ) ≠ 0 :=
    fun h ↦ by simpa using LinearMap.congr_fun h (1, 0, 0)
  rw [hU, NyushiMath.volume_union_of_inter_subset_hyperplane volume hS hS' hf 0, hvol, two_mul]
  rintro q ⟨h₁, h₂⟩
  have h₁' : q.2.1 ≤ q.1 := h₁.2
  have h₂' : q.1 ≤ q.2.1 := h₂.2
  change q.1 - q.2.1 = 0
  linarith

/-- (x, y, z) ↦ (x, x - y, z) は体積を変えない（x ごとの切り口を対称移動・平行移動するだけ）。 -/
theorem measurePreserving_sub :
    MeasurePreserving (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.1 - q.2.1, q.2.2)) := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product
    (g := fun (x : ℝ) (w : ℝ × ℝ) ↦ (x - w.1, w.2)) (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦
      ((Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)).map_eq)

/-- D の y ≤ x の部分を平面 x - y = c で切ると，切り口の点の x，z は，0 ≤ c ≤ 1/4 で
円 (x - 1/2)² + z² = 1/4 - c の周および内部を動く。 -/
theorem half_eq_preimage :
    D ∩ {q | q.2.1 ≤ q.1} = (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.1 - q.2.1, q.2.2)) ⁻¹'
      {q | q.2.1 ∈ Set.Icc 0 (1 / 4) ∧ 0 ^ 2 ≤ (q.1 - 1 / 2) ^ 2 + q.2.2 ^ 2 ∧
        (q.1 - 1 / 2) ^ 2 + q.2.2 ^ 2 ≤ √(1 / 4 - q.2.1) ^ 2} := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hD, hle⟩
    have h : x ^ 2 + z ^ 2 ≤ y := hD.1
    have hc : (x - 1 / 2) ^ 2 + z ^ 2 ≤ 1 / 4 - (x - y) := by linarith
    have h₀ : 0 ≤ (x - 1 / 2) ^ 2 + z ^ 2 := by positivity
    rw [Real.sq_sqrt (h₀.trans hc)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, hc⟩
  · rintro ⟨⟨h₀, h₁⟩, _, h⟩
    rw [Real.sq_sqrt (by linarith)] at h
    have hle : y ≤ x := by linarith
    exact ⟨(mem_crossSection_iff_of_le (k := z) (q := (x, y)) hle).2
      (by linarith : x ^ 2 + z ^ 2 ≤ y), hle⟩

/-- (3)(c) 別解（平面 y = x に平行な平面で切る）：D の y ≤ x の部分を平面 x - y = c（0 ≤ c ≤ 1/4）で
切った切り口を zx 平面に正射影すると，半径 √(1/4 - c) の円の周および内部になる。(x, y, z) を
(x, x - y, z) にうつしても体積は変わらないので，この部分の体積は π∫₀^{1/4} (1/4 - c) dc = π/32 で，
D の体積はその2倍。 -/
theorem part3_3 : (volume D).toReal = π / 16 := by
  have hf : ContinuousOn (fun c : ℝ ↦ √(1 / 4 - c)) (Set.Icc 0 (1 / 4)) := by fun_prop
  have hm : MeasurableSet {q : ℝ × ℝ × ℝ | q.2.1 ∈ Set.Icc 0 (1 / 4) ∧
      0 ^ 2 ≤ (q.1 - 1 / 2) ^ 2 + q.2.2 ^ 2 ∧
        (q.1 - 1 / 2) ^ 2 + q.2.2 ^ 2 ≤ √(1 / 4 - q.2.1) ^ 2} := by
    simp only [Set.mem_Icc, Set.ofPred_and]
    refine ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
      ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop
  have hint : ∫ c in (0 : ℝ)..1 / 4, (√(1 / 4 - c) ^ 2 - 0 ^ 2) = 1 / 32 := by
    rw [intervalIntegral.integral_congr (g := fun c ↦ 1 / 4 - c) fun c hc ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hc
        simp only
        rw [Real.sq_sqrt (by linarith [hc.2])]
        ring,
      intervalIntegral.integral_sub (by simp) (by simp), integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [volume_D_eq_two_mul, half_eq_preimage,
    measurePreserving_sub.measure_preimage hm.nullMeasurableSet,
    NyushiMath.volume_solid_of_revolution_x_eq (f := fun c ↦ √(1 / 4 - c)) (g := fun _ ↦ 0) hf
      continuousOn_const (1 / 2) (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ Real.sqrt_nonneg _),
    hint]
  ring

end Alt.ParallelPlane

end NyushiMath.TUS.Y2026.Math.Problem02
