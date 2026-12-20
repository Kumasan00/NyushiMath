module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Graph
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 神戸大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem04

open MeasureTheory Set Real

/-- 関数 y = 1 - (2/π)|π/2 - x|（0 ≤ x ≤ π で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 - 2 / π * |π / 2 - x|

/-- C₁：y = 1 - (2/π)|π/2 - x|（0 ≤ x ≤ π）のグラフ。 -/
def C₁ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 π ∧ p.2 = f p.1}

/-- C₂：y = sin x（0 ≤ x ≤ π）のグラフ。 -/
def C₂ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 π ∧ p.2 = sin p.1}

/-- C₁ と C₂ で囲まれた部分：C₁ 上にも C₂ 上にもない点のうち，C₁ と C₂ を横切らずに行ける範囲
（C₁ と C₂ の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ C₁ ∪ C₂ ∧ Bornology.IsBounded (connectedComponentIn (C₁ ∪ C₂)ᶜ p)}

/-- 囲まれた部分を直線 x = π/2 の周りに1回転してできる立体：座標平面を座標空間の平面 z = 0 と
みなし，囲まれた部分の点 (x, y) を直線 x = π/2（z = 0）の周りに角 θ だけ回転した点
(π/2 + (x - π/2) cos θ, y, (x - π/2) sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ region, ∃ θ : ℝ, q = (π / 2 + (p.1 - π / 2) * cos θ, p.2, (p.1 - π / 2) * sin θ)}

/-! ### (1) C₁ と C₂ の概形 -/

/-- 0 ≤ x ≤ π/2 では C₁ の式は y = (2/π)x。 -/
theorem f_of_le {x : ℝ} (hx : x ≤ π / 2) : f x = 2 / π * x := by
  have hπ := pi_pos
  rw [f, abs_of_nonneg (by linarith)]
  field_simp
  ring

/-- π/2 ≤ x では C₁ の式は y = -(2/π)x + 2。 -/
theorem f_of_ge {x : ℝ} (hx : π / 2 ≤ x) : f x = -(2 / π) * x + 2 := by
  have hπ := pi_pos
  rw [f, abs_of_nonpos (by linarith)]
  field_simp
  ring

/-- C₁ は直線 x = π/2 に関して対称：f(π - x) = f(x)。 -/
theorem f_pi_sub (x : ℝ) : f (π - x) = f x := by
  simp only [f]
  rw [show π / 2 - (π - x) = -(π / 2 - x) by ring, abs_neg]

/-- C₁ は (0, 0)，(π/2, 1) を結ぶ線分と (π/2, 1)，(π, 0) を結ぶ線分の和。 -/
theorem C₁_eq : C₁ = segment ℝ (0, 0) (π / 2, 1) ∪ segment ℝ (π / 2, 1) (π, 0) := by
  have hπ := pi_pos
  -- 2本の線分は，直線 y = (2/π)x の 0 ≤ x ≤ π/2 の部分と，直線 y = -(2/π)x + 2 の
  -- π/2 ≤ x ≤ π の部分。
  rw [NyushiMath.segment_eq_of_snd_eq (m := 2 / π) (k := 0) (by simp) (by field_simp; ring),
    NyushiMath.segment_eq_of_snd_eq (m := -(2 / π)) (k := 2) (by field_simp; ring)
      (by field_simp; ring), uIcc_of_le (by positivity), uIcc_of_le (by linarith)]
  ext ⟨x, y⟩
  simp only [C₁, mem_ofPred_eq, mem_union, mem_Icc, add_zero]
  constructor
  · rintro ⟨⟨hx₀, hxπ⟩, rfl⟩
    rcases le_total x (π / 2) with h | h
    · exact Or.inl ⟨⟨hx₀, h⟩, f_of_le h⟩
    · exact Or.inr ⟨⟨h, hxπ⟩, f_of_ge h⟩
  · rintro (⟨⟨hx₀, hx⟩, rfl⟩ | ⟨⟨hx, hxπ⟩, rfl⟩)
    · exact ⟨⟨hx₀, by linarith⟩, (f_of_le hx).symm⟩
    · exact ⟨⟨by linarith, hxπ⟩, (f_of_ge hx).symm⟩

/-- sin x は 0 ≤ x ≤ π/2 で増加する。 -/
theorem strictMonoOn_sin_left : StrictMonoOn sin (Icc 0 (π / 2)) :=
  strictMonoOn_sin.mono (Icc_subset_Icc (by linarith [pi_pos]) le_rfl)

/-- sin x は π/2 ≤ x ≤ π で減少する（sin x = cos(x - π/2) で，cos は 0 ≤ x ≤ π で減少）。 -/
theorem strictAntiOn_sin_right : StrictAntiOn sin (Icc (π / 2) π) := by
  intro x hx y hy hxy
  rw [← cos_sub_pi_div_two, ← cos_sub_pi_div_two]
  have hπ := pi_pos
  exact strictAntiOn_cos ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)

/-- 0 < x < π/2，π/2 < x < π では C₂ が C₁ より上にある：f(x) < sin x。0 < x < π/2 では
sin x > (2/π)x，π/2 < x < π では対称性からそれに帰着する。 -/
theorem f_lt_sin {x : ℝ} (hx : x ∈ Ioo 0 (π / 2) ∪ Ioo (π / 2) π) : f x < sin x := by
  rcases hx with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [f_of_le h₁.le]
    exact mul_lt_sin h₀ h₁
  · have h := mul_lt_sin (x := π - x) (by linarith) (by linarith)
    rw [← f_of_le (by linarith), f_pi_sub, sin_pi_sub] at h
    exact h

/-- x = 0，π/2，π では f(x) = sin x。 -/
theorem f_eq_sin_of_mem {x : ℝ} (hx : x = 0 ∨ x = π / 2 ∨ x = π) : f x = sin x := by
  have hπ := pi_pos
  rcases hx with rfl | rfl | rfl
  · rw [f_of_le (by linarith), sin_zero]
    ring
  · rw [f_of_le le_rfl, sin_pi_div_two]
    field_simp
  · rw [f_of_ge (by linarith), sin_pi]
    field_simp
    ring

/-- 0 ≤ x ≤ π では f(x) ≤ sin x。 -/
theorem f_le_sin {x : ℝ} (hx : x ∈ Icc 0 π) : f x ≤ sin x := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact (f_eq_sin_of_mem (Or.inl h.symm)).le
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · exact (f_eq_sin_of_mem (Or.inr (Or.inr h'))).le
  rcases lt_trichotomy x (π / 2) with h'' | h'' | h''
  · exact (f_lt_sin (Or.inl ⟨h, h''⟩)).le
  · exact (f_eq_sin_of_mem (Or.inr (Or.inl h''))).le
  · exact (f_lt_sin (Or.inr ⟨h'', h'⟩)).le

/-- C₁ と C₂ の共有点は (0, 0)，(π/2, 1)，(π, 0) の3点。 -/
theorem C₁_inter_C₂ : C₁ ∩ C₂ = {(0, 0), (π / 2, 1), (π, 0)} := by
  have hπ := pi_pos
  ext ⟨x, y⟩
  simp only [C₁, C₂, mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, rfl⟩, -, he⟩
    -- f(x) = sin x となるのは x = 0，π/2，π のときだけ
    have hx' : x = 0 ∨ x = π / 2 ∨ x = π := by
      by_contra hne
      push Not at hne
      have : x ∈ Ioo 0 (π / 2) ∪ Ioo (π / 2) π := by
        rcases lt_or_gt_of_ne hne.2.1 with h | h
        · exact Or.inl ⟨lt_of_le_of_ne hx.1 (Ne.symm hne.1), h⟩
        · exact Or.inr ⟨h, lt_of_le_of_ne hx.2 hne.2.2⟩
      exact (f_lt_sin this).ne he
    rw [he]
    rcases hx' with rfl | rfl | rfl
    · simp
    · simp
    · simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨⟨le_rfl, hπ.le⟩, by rw [f_eq_sin_of_mem (Or.inl rfl), sin_zero]⟩,
        ⟨le_rfl, hπ.le⟩, sin_zero.symm⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, by rw [f_eq_sin_of_mem (Or.inr (Or.inl rfl)),
        sin_pi_div_two]⟩, ⟨by linarith, by linarith⟩, sin_pi_div_two.symm⟩
    · exact ⟨⟨⟨hπ.le, le_rfl⟩, by rw [f_eq_sin_of_mem (Or.inr (Or.inr rfl)), sin_pi]⟩,
        ⟨hπ.le, le_rfl⟩, sin_pi.symm⟩

/-- (1) C₁ は (0, 0)，(π/2, 1)，(π, 0) を順に結ぶ折れ線である。C₂ は直線 x = π/2 に関して対称で，
0 ≤ x ≤ π/2 で増加，π/2 ≤ x ≤ π で減少し，上に凸である。C₁ と C₂ の共有点は (0, 0)，(π/2, 1)，
(π, 0) の3点で，その間（0 < x < π/2，π/2 < x < π）では C₂ が C₁ より上にある。 -/
theorem part1 :
    C₁ = segment ℝ (0, 0) (π / 2, 1) ∪ segment ℝ (π / 2, 1) (π, 0) ∧
      (∀ x ∈ Icc 0 π, sin (π - x) = sin x) ∧
      StrictMonoOn sin (Icc 0 (π / 2)) ∧ StrictAntiOn sin (Icc (π / 2) π) ∧
      StrictConcaveOn ℝ (Icc 0 π) sin ∧
      C₁ ∩ C₂ = {(0, 0), (π / 2, 1), (π, 0)} ∧
      ∀ x ∈ Ioo 0 (π / 2) ∪ Ioo (π / 2) π, f x < sin x :=
  ⟨C₁_eq, fun x _ ↦ sin_pi_sub x, strictMonoOn_sin_left, strictAntiOn_sin_right,
    strictConcaveOn_sin_Icc, C₁_inter_C₂, fun _ hx ↦ f_lt_sin hx⟩

/-! ### (2) 囲まれた部分の面積 -/

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- C₁ ∪ C₂ 上の点 (x, y) は 0 ≤ x ≤ π で，y = f(x) または y = sin x。 -/
theorem mem_C₁_union_C₂ {q : ℝ × ℝ} :
    q ∈ C₁ ∪ C₂ ↔ q.1 ∈ Icc 0 π ∧ (q.2 = f q.1 ∨ q.2 = sin q.1) := by
  simp only [C₁, C₂, mem_union, mem_ofPred_eq]
  tauto

/-- C₁ と C₂ で囲まれた部分（境界を含む）は 0 ≤ x ≤ π，f(x) ≤ y ≤ sin x の表す図形。0 < x < π で
C₁ と C₂ が共有点をもつのは x = π/2 だけで，その両側で C₂ が C₁ より上にある。 -/
theorem region_eq : region = {p | p.1 ∈ Icc 0 π ∧ p.2 ∈ Icc (f p.1) (sin p.1)} := by
  have hfin : {x | x ∈ Ioo 0 π ∧ f x = sin x}.Finite :=
    (finite_singleton (π / 2)).subset fun x ⟨hx, he⟩ ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne (mem_singleton_iff.not.1 hne) with h | h
      · exact (f_lt_sin (Or.inl ⟨hx.1, h⟩)).ne he
      · exact (f_lt_sin (Or.inr ⟨h, hx.2⟩)).ne he
  rw [region, NyushiMath.closure_enclosed_arcs_uIcc continuous_f.continuousOn
    continuous_sin.continuousOn (fun _ ↦ mem_C₁_union_C₂) pi_pos (f_eq_sin_of_mem (Or.inl rfl))
    (f_eq_sin_of_mem (Or.inr (Or.inr rfl))) hfin]
  ext p
  exact and_congr_right fun hx ↦ by rw [uIcc_of_le (f_le_sin hx)]

/-- 面積は対称性から 0 ≤ x ≤ π/2 の部分の2倍：∫_0^π (sin x - f(x)) dx = 2∫_0^{π/2} (sin x - (2/π)x) dx。 -/
theorem integral_eq_two_mul :
    ∫ x in 0..π, (sin x - f x) = 2 * ∫ x in 0..π / 2, (sin x - 2 / π * x) := by
  have hc : Continuous fun x ↦ sin x - f x := continuous_sin.sub continuous_f
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  -- π/2 ≤ x ≤ π の部分は x ↦ π - x で 0 ≤ x ≤ π/2 の部分に移る
  have hsymm : ∫ x in π / 2..π, (sin x - f x) = ∫ x in 0..π / 2, (sin x - f x) := by
    have h := intervalIntegral.integral_comp_sub_left (fun x ↦ sin x - f x) π
      (a := 0) (b := π / 2)
    simp only [sin_pi_sub, f_pi_sub, sub_zero, show π - π / 2 = π / 2 by ring] at h
    exact h.symm
  have hl : ∫ x in 0..π / 2, (sin x - f x) = ∫ x in 0..π / 2, (sin x - 2 / π * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at hx
    simp only [f_of_le hx.2]
  rw [hsymm, hl]
  ring

/-- ∫_0^{π/2} (sin x - (2/π)x) dx = 1 - π/4。 -/
theorem integral_sin_sub : ∫ x in 0..π / 2, (sin x - 2 / π * x) = 1 - π / 4 := by
  have hπ := pi_pos
  rw [intervalIntegral.integral_sub (continuous_sin.intervalIntegrable _ _)
    ((show Continuous fun x : ℝ ↦ 2 / π * x by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sin, integral_id, cos_zero, cos_pi_div_two]
  field_simp
  ring

/-- (2) C₁ と C₂ で囲まれた部分の面積は 2 - π/2。 -/
theorem part2 : (volume region).toReal = 2 - π / 2 := by
  rw [region_eq, NyushiMath.area_between continuous_f.measurable continuous_sin.measurable
    pi_pos.le continuous_f.integrableOn_Icc continuous_sin.integrableOn_Icc
    fun x hx ↦ f_le_sin hx, integral_eq_two_mul, integral_sin_sub]
  ring

/-! ### (3) 回転体の体積 -/

/-- C₁，C₂ を x 方向に -π/2 だけ平行移動すると，0 ≤ x ≤ π/2 で y = 1 - (2/π)x，y = cos x になる：
f(π/2 + x) = 1 - (2/π)x（0 ≤ x）。 -/
theorem f_pi_div_two_add {x : ℝ} (hx : 0 ≤ x) : f (π / 2 + x) = 1 - 2 / π * x := by
  have hπ := pi_pos
  rw [f_of_ge (by linarith)]
  field_simp
  ring

/-- 平行移動した立体：立体を x 方向に -π/2 だけ平行移動したものは，y 軸からの距離
r = √(x² + z²) が 0 ≤ r ≤ π/2 で，1 - (2/π)r ≤ y ≤ cos r である点 (x, y, z) 全体
（0 ≤ x ≤ π/2 で y = 1 - (2/π)x と y = cos x に挟まれた部分を y 軸の周りに1回転した立体）。 -/
theorem solid_eq : solid = (fun q ↦ ((-(π / 2), 0, 0) : ℝ × ℝ × ℝ) + q) ⁻¹'
    {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc 0 (π / 2) ∧
      q.2.1 ∈ Icc (1 - 2 / π * √(q.1 ^ 2 + q.2.2 ^ 2)) (cos √(q.1 ^ 2 + q.2.2 ^ 2))} := by
  have hπ := pi_pos
  ext ⟨X, Y, Z⟩
  simp only [solid, region_eq, mem_preimage, mem_ofPred_eq, Prod.mk_add_mk, mem_Icc, zero_add]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨hx₀, hxπ⟩, hy₁, hy₂⟩, θ, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    -- 軸からの距離は |x - π/2|
    have hr : √((-(π / 2) + (π / 2 + (x - π / 2) * cos θ)) ^ 2 + ((x - π / 2) * sin θ) ^ 2) =
        |x - π / 2| := by
      rw [← sqrt_sq_eq_abs]
      congr 1
      linear_combination (x - π / 2) ^ 2 * sin_sq_add_cos_sq θ
    rw [hr]
    have hf : f x = 1 - 2 / π * |x - π / 2| := by rw [f, abs_sub_comm]
    have hs : cos |x - π / 2| = sin x := by rw [cos_abs, cos_sub_pi_div_two]
    refine ⟨⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · rw [← hf]
      exact hy₁
    · rw [hs]
      exact hy₂
  · rintro ⟨⟨hr₀, hr₁⟩, hy₁, hy₂⟩
    set r := √((-(π / 2) + X) ^ 2 + Z ^ 2) with hr
    -- 点 (X - π/2, Z) を極形式で (r cos θ, r sin θ) と表す
    obtain ⟨θ, hX, hZ⟩ := NyushiMath.exists_polar (x := -(π / 2) + X) (y := Z) (t := r)
      (by rw [hr, sq_sqrt (by positivity)])
    refine ⟨(π / 2 + r, Y), ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, θ, ?_⟩
    · rw [f_pi_div_two_add hr₀]
      exact hy₁
    · rw [add_comm, sin_add_pi_div_two]
      exact hy₂
    · simp only [add_sub_cancel_left, Prod.mk.injEq]
      exact ⟨by linarith, trivial, hZ⟩

/-- 部分積分：∫_0^{π/2} x cos x dx = [x sin x + cos x]_0^{π/2} = π/2 - 1。 -/
theorem integral_mul_cos : ∫ x in 0..π / 2, x * cos x = π / 2 - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ x * sin x + cos x)
    (fun x _ ↦ by
      have := ((hasDerivAt_id' x).mul (hasDerivAt_sin x)).add (hasDerivAt_cos x)
      convert this using 1
      ring)
    ((show Continuous fun x : ℝ ↦ x * cos x by fun_prop).intervalIntegrable _ _)]
  simp only [sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero]
  ring

/-- 0 ≤ x ≤ π/2 では 1 - (2/π)x ≤ cos x（(1) の f(x) ≤ sin x を平行移動したもの）。 -/
theorem one_sub_le_cos {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) : 1 - 2 / π * x ≤ cos x := by
  have h := f_le_sin (x := π / 2 + x) ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  rwa [f_pi_div_two_add hx.1, add_comm, sin_add_pi_div_two] at h

/-- 立体の高さ y での断面（y 軸を軸とする円環）：平行移動した立体の点 (X, Y, Z) について，
y 軸からの距離 r = √(X² + Z²) が 0 ≤ r ≤ π/2 で 1 - (2/π)r ≤ Y ≤ cos r であることは，0 ≤ Y ≤ 1 で
((1 - Y)π/2)² ≤ X² + Z² ≤ (arccos Y)² であること（y = 1 - (2/π)x と y = cos x を x について解く）。 -/
theorem mem_iff_washer {X Y Z : ℝ} :
    (√(X ^ 2 + Z ^ 2) ∈ Icc 0 (π / 2) ∧
      Y ∈ Icc (1 - 2 / π * √(X ^ 2 + Z ^ 2)) (cos √(X ^ 2 + Z ^ 2))) ↔
      (Y ∈ Icc 0 1 ∧ ((1 - Y) * (π / 2)) ^ 2 ≤ X ^ 2 + Z ^ 2 ∧ X ^ 2 + Z ^ 2 ≤ arccos Y ^ 2) := by
  have hπ := pi_pos
  have hs : 0 ≤ X ^ 2 + Z ^ 2 := by positivity
  set r := √(X ^ 2 + Z ^ 2) with hr
  have hr₀ : 0 ≤ r := sqrt_nonneg _
  have hr2 : X ^ 2 + Z ^ 2 = r ^ 2 := (sq_sqrt hs).symm
  rw [hr2]
  constructor
  · rintro ⟨⟨-, hr₁⟩, hy₁, hy₂⟩
    -- 1 - (2/π)r ≤ Y は (1 - Y)π/2 ≤ r と同じ
    have h₁ : (1 - Y) * (π / 2) ≤ r := by
      have : 1 - Y ≤ 2 / π * r := by linarith
      calc (1 - Y) * (π / 2) ≤ 2 / π * r * (π / 2) := by gcongr
        _ = r := by field_simp
    have hY₀ : 0 ≤ Y := by
      have : 2 / π * r ≤ 2 / π * (π / 2) := by gcongr
      rw [show 2 / π * (π / 2) = 1 by field_simp] at this
      linarith
    have hY₁ : Y ≤ 1 := hy₂.trans (cos_le_one _)
    -- Y ≤ cos r で 0 ≤ r ≤ π だから r = arccos(cos r) ≤ arccos Y
    have h₂ : r ≤ arccos Y := by
      have := arccos_le_arccos hy₂
      rwa [arccos_cos hr₀ (by linarith)] at this
    exact ⟨⟨hY₀, hY₁⟩, pow_le_pow_left₀ (by nlinarith) h₁ 2, pow_le_pow_left₀ hr₀ h₂ 2⟩
  · rintro ⟨⟨hY₀, hY₁⟩, h₁, h₂⟩
    have h₁' : (1 - Y) * (π / 2) ≤ r :=
      (pow_le_pow_iff_left₀ (by nlinarith) hr₀ two_ne_zero).1 h₁
    have h₂' : r ≤ arccos Y := (pow_le_pow_iff_left₀ hr₀ (arccos_nonneg Y) two_ne_zero).1 h₂
    have hA : arccos Y ≤ π / 2 := arccos_le_pi_div_two.2 hY₀
    refine ⟨⟨hr₀, h₂'.trans hA⟩, ?_, ?_⟩
    · have : 1 - Y ≤ 2 / π * r := by
        calc 1 - Y = (1 - Y) * (π / 2) * (2 / π) := by field_simp
          _ ≤ r * (2 / π) := by gcongr
          _ = 2 / π * r := by ring
      linarith
    · -- cos は 0 ≤ x ≤ π で減少するから cos r ≥ cos(arccos Y) = Y
      have := strictAntiOn_cos.antitoneOn ⟨hr₀, by linarith⟩
        ⟨arccos_nonneg Y, by linarith⟩ h₂'
      rwa [cos_arccos (by linarith) hY₁] at this

/-- 高さ y での断面（内半径 (1 - y)π/2，外半径 arccos y の円環）の面積を積分して，
V = π∫_0^1 (arccos y)² dy - π∫_0^1 ((1 - y)π/2)² dy（y = cos x（0 ≤ x ≤ π/2）と y 軸で囲まれた部分を
y 軸の周りに回転した立体の体積 V₁ から，円錐の体積 V₂ を引いたもの）。 -/
theorem volume_solid_eq :
    (volume solid).toReal =
      π * (∫ y in (0 : ℝ)..1, arccos y ^ 2) - π * ∫ y in (0 : ℝ)..1, ((1 - y) * (π / 2)) ^ 2 := by
  have hf : Continuous fun y : ℝ ↦ arccos y := continuous_arccos
  have hg : Continuous fun y : ℝ ↦ (1 - y) * (π / 2) := by fun_prop
  have hpre : solid = (fun q : ℝ × ℝ × ℝ ↦ ((-(π / 2), 0, 0) : ℝ × ℝ × ℝ) + q) ⁻¹'
      {q | q.2.1 ∈ Icc 0 1 ∧ ((1 - q.2.1) * (π / 2)) ^ 2 ≤ q.1 ^ 2 + q.2.2 ^ 2 ∧
        q.1 ^ 2 + q.2.2 ^ 2 ≤ arccos q.2.1 ^ 2} := by
    rw [solid_eq]
    congr 1
    ext ⟨X, Y, Z⟩
    exact mem_iff_washer
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ))
  rw [hpre, measure_preimage_add,
    NyushiMath.volume_solid_of_revolution_y hf hg zero_le_one
      (fun y hy ↦ mul_nonneg (by linarith [hy.2]) (by linarith [pi_pos]))
      (fun y hy ↦ ?_),
    intervalIntegral.integral_sub
      ((show Continuous fun y : ℝ ↦ arccos y ^ 2 by fun_prop).intervalIntegrable _ _)
      ((show Continuous fun y : ℝ ↦ ((1 - y) * (π / 2)) ^ 2 by fun_prop).intervalIntegrable _ _)]
  · ring
  · -- 0 ≤ y ≤ 1 で (1 - y)π/2 ≤ arccos y（x = arccos y として 1 - (2/π)x ≤ cos x = y）
    have hπ := pi_pos
    have h := one_sub_le_cos ⟨arccos_nonneg y, arccos_le_pi_div_two.2 hy.1⟩
    rw [cos_arccos (by linarith [hy.1]) hy.2] at h
    calc (1 - y) * (π / 2) ≤ 2 / π * arccos y * (π / 2) := by gcongr; linarith
      _ = arccos y := by field_simp

/-- 置換 y = cos x（dy = -sin x dx）：∫_0^1 (arccos y)² dy = ∫_0^{π/2} x² sin x dx。 -/
theorem integral_arccos_sq : ∫ y in (0 : ℝ)..1, arccos y ^ 2 = ∫ x in 0..π / 2, x ^ 2 * sin x := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := π / 2) (b := 0) (f := cos)
    (f' := fun x ↦ -sin x) (g := fun y ↦ arccos y ^ 2) (fun x _ ↦ hasDerivAt_cos x)
    (by fun_prop) (by fun_prop)
  rw [cos_pi_div_two, cos_zero] at h
  rw [← h, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by linarith [pi_pos])] at hx
  simp only [Function.comp_apply, arccos_cos hx.1 (by linarith [hx.2, pi_pos])]
  ring

/-- 部分積分：∫_0^{π/2} x² sin x dx = [-x² cos x]_0^{π/2} + 2∫_0^{π/2} x cos x dx = π - 2。 -/
theorem integral_sq_mul_sin : ∫ x in 0..π / 2, x ^ 2 * sin x = π - 2 := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π / 2)
    (u := fun x ↦ x ^ 2) (u' := fun x ↦ 2 * x) (v := fun x ↦ -cos x) (v' := sin)
    (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x _ ↦ by convert (hasDerivAt_cos x).neg using 1; simp)
    ((show Continuous fun x : ℝ ↦ 2 * x by fun_prop).intervalIntegrable _ _)
    (continuous_sin.intervalIntegrable _ _)
  rw [h]
  have h' : ∫ x in 0..π / 2, 2 * x * -cos x = -2 * ∫ x in 0..π / 2, x * cos x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  rw [h', integral_mul_cos, cos_pi_div_two, cos_zero]
  ring

/-- 円錐の体積：π∫_0^1 ((1 - y)π/2)² dy = π³/12（1/3公式）。 -/
theorem volume_cone_eq : π * ∫ y in (0 : ℝ)..1, ((1 - y) * (π / 2)) ^ 2 = π ^ 3 / 12 := by
  have h : (fun y : ℝ ↦ ((1 - y) * (π / 2)) ^ 2) = fun y ↦ (π / 2) ^ 2 * (y - 1) ^ 2 := by
    funext y
    ring
  rw [h, intervalIntegral.integral_const_mul, NyushiMath.integral_sub_right_sq]
  ring

/-- (3) C₁ と C₂ で囲まれた部分を直線 x = π/2 の周りに1回転してできる立体の体積は
π² - 2π - π³/12。 -/
theorem part3 : (volume solid).toReal = π ^ 2 - 2 * π - π ^ 3 / 12 := by
  rw [volume_solid_eq, integral_arccos_sq, integral_sq_mul_sin, volume_cone_eq]
  ring

namespace Alt.Shell

/-- バウムクーヘン積分の計算：2π∫_0^{π/2} x(cos x - (1 - (2/π)x)) dx = π² - 2π - π³/12。 -/
theorem integral_shell :
    2 * π * ∫ x in 0..π / 2, x * (cos x - (1 - 2 / π * x)) = π ^ 2 - 2 * π - π ^ 3 / 12 := by
  have hπ := pi_pos
  have h : (fun x ↦ x * (cos x - (1 - 2 / π * x))) = fun x ↦ x * cos x - (x - 2 / π * x ^ 2) := by
    funext x
    ring
  rw [h, intervalIntegral.integral_sub
      ((show Continuous fun x : ℝ ↦ x * cos x by fun_prop).intervalIntegrable _ _)
      ((show Continuous fun x : ℝ ↦ x - 2 / π * x ^ 2 by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub
      ((show Continuous fun x : ℝ ↦ x by fun_prop).intervalIntegrable _ _)
      ((show Continuous fun x : ℝ ↦ 2 / π * x ^ 2 by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_mul_cos, integral_id, integral_pow]
  field_simp
  ring

/-- (3) 別解（バウムクーヘン積分）：C₁ と C₂ で囲まれた部分を直線 x = π/2 の周りに1回転してできる
立体の体積は π² - 2π - π³/12。 -/
theorem part3 : (volume solid).toReal = π ^ 2 - 2 * π - π ^ 3 / 12 := by
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ))
  rw [solid_eq, measure_preimage_add, ← integral_shell]
  exact NyushiMath.volume_shell (f := cos) (g := fun x ↦ 1 - 2 / π * x) continuous_cos
    (by fun_prop) le_rfl (by linarith [pi_pos]) fun x hx ↦ one_sub_le_cos hx

end Alt.Shell

end NyushiMath.Kobe.Y2026.LateScience.Problem04
