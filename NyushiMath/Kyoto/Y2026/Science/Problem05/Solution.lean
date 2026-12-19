module

public import Mathlib
import NyushiMath.Lib.Volume

/-!
# 京都大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem05

open MeasureTheory Set Real

/-- 領域 D_a：-π/2 ≤ x ≤ π/2 で，2曲線 y = sin(x + a)，y = sin(x - a) の間にある点全体。 -/
def D (a : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-(π / 2)) (π / 2) ∧ p.2 ∈ uIcc (sin (p.1 + a)) (sin (p.1 - a))}

/-- D_a を x 軸のまわりに1回転してできる立体：D_a の点 (x, y) を x 軸のまわりに角 θ だけ
回転した点 (x, y cos θ, y sin θ) 全体。 -/
def solid (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D a, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-! ### 立体の断面 -/

/-- 0 ≤ a ≤ π，-π/2 ≤ x ≤ π/2 のとき，sin(x + a) - sin(x - a) = 2 sin a cos x ≥ 0 より
sin(x - a) ≤ sin(x + a)。 -/
theorem sin_sub_le_sin_add {a x : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ π)
    (hx : x ∈ Icc (-(π / 2)) (π / 2)) : sin (x - a) ≤ sin (x + a) := by
  have h : sin (x + a) - sin (x - a) = 2 * sin a * cos x := by
    rw [sin_add, sin_sub]
    ring
  have := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ha₀ ha₁) (cos_nonneg_of_mem_Icc hx)
  linarith

/-- 立体の点 (x, y, z) は，-π/2 ≤ x ≤ π/2 かつ D_a の x における断面の線分上のある t について
y² + z² = t² となる点である（x 軸からの距離が |t|）。 -/
theorem mem_solid_iff (a : ℝ) (q : ℝ × ℝ × ℝ) :
    q ∈ solid a ↔ q.1 ∈ Icc (-(π / 2)) (π / 2) ∧
      ∃ t ∈ uIcc (sin (q.1 + a)) (sin (q.1 - a)), q.2.1 ^ 2 + q.2.2 ^ 2 = t ^ 2 := by
  rw [solid, NyushiMath.mem_solid_of_revolution_iff]
  simp only [D, mem_ofPred_eq, and_assoc]
  exact ⟨fun ⟨t, hx, ht, hs⟩ ↦ ⟨hx, t, ht, hs⟩, fun ⟨hx, t, ht, hs⟩ ↦ ⟨t, hx, ht, hs⟩⟩

/-- 0 < a < π のとき，立体は -π/2 ≤ x ≤ π/2 で，x 軸からの距離が
内半径 max(0, sin(x - a), -sin(x + a)) 以上，外半径 max(sin(x + a), -sin(x - a)) 以下の点全体。 -/
theorem solid_eq {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < π) :
    solid a = {q | q.1 ∈ Icc (-(π / 2)) (π / 2) ∧
      max 0 (max (sin (q.1 - a)) (-sin (q.1 + a))) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
      q.2.1 ^ 2 + q.2.2 ^ 2 ≤ max (sin (q.1 + a)) (-sin (q.1 - a)) ^ 2} := by
  refine (NyushiMath.solid_of_revolution_uIcc_eq (fun x ↦ sin (x + a)) (fun x ↦ sin (x - a))
    _ _).trans ?_
  ext q
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  have huv := sin_sub_le_sin_add ha₀.le ha₁.le hx
  rw [min_eq_right huv, max_eq_left huv]

/-! ### 体積 = 断面積の積分 -/

/-- 0 < a < π のとき，立体の体積は断面積 π(外半径² - 内半径²) の -π/2 から π/2 までの積分
（回転体の体積の公式）。 -/
theorem volume_solid_eq_integral {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < π) :
    (volume (solid a)).toReal = ∫ x in -(π / 2)..π / 2, π *
      (max (sin (x + a)) (-sin (x - a)) ^ 2 - max 0 (max (sin (x - a)) (-sin (x + a))) ^ 2) := by
  rw [solid_eq ha₀ ha₁, NyushiMath.volume_solid_of_revolution
      (f := fun x ↦ max (sin (x + a)) (-sin (x - a)))
      (g := fun x ↦ max 0 (max (sin (x - a)) (-sin (x + a)))) (by fun_prop) (by fun_prop)
      (by linarith [pi_pos])
      (fun x hx ↦ (NyushiMath.radius_le_of_le (sin_sub_le_sin_add ha₀.le ha₁.le hx)).1)
      (fun x hx ↦ (NyushiMath.radius_le_of_le (sin_sub_le_sin_add ha₀.le ha₁.le hx)).2),
    intervalIntegral.integral_const_mul]

/-! ### 積分の計算 -/

/-- 断面積は x について偶関数（2曲線は原点に関して対称）。 -/
theorem crossSection_neg (a x : ℝ) :
    π * (max (sin (-x + a)) (-sin (-x - a)) ^ 2 - max 0 (max (sin (-x - a)) (-sin (-x + a))) ^ 2) =
      π * (max (sin (x + a)) (-sin (x - a)) ^ 2 -
        max 0 (max (sin (x - a)) (-sin (x + a))) ^ 2) := by
  have h₁ : sin (-x + a) = -sin (x - a) := by rw [← sin_neg]; ring_nf
  have h₂ : sin (-x - a) = -sin (x + a) := by rw [← sin_neg]; ring_nf
  rw [h₁, h₂, neg_neg, neg_neg, max_comm (-sin (x - a)), max_comm (-sin (x + a))]

/-- 0 < a ≤ π/2，0 ≤ x ≤ π/2 のとき，sin(x + a) + sin(x - a) = 2 sin x cos a ≥ 0 より
外半径は sin(x + a)。 -/
theorem outer_eq {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) (hx : x ∈ Icc 0 (π / 2)) :
    max (sin (x + a)) (-sin (x - a)) = sin (x + a) := by
  have h : sin (x + a) + sin (x - a) = 2 * sin x * cos a := by
    rw [sin_add, sin_sub]
    ring
  have := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos]))
    (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], ha₁⟩)
  exact max_eq_left (by linarith)

/-- 0 < a ≤ π/2，0 ≤ x ≤ a のとき，sin(x - a) ≤ 0 ≤ sin(x + a) より内半径は 0（断面は円板）。 -/
theorem inner_eq_zero {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) (hx : x ∈ Icc 0 a) :
    max 0 (max (sin (x - a)) (-sin (x + a))) = 0 := by
  have h₁ : sin (x - a) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith [hx.1, pi_pos])
  have h₂ : 0 ≤ sin (x + a) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
  exact max_eq_left (max_le h₁ (by linarith))

/-- 0 < a ≤ π/2，a ≤ x ≤ π/2 のとき，0 ≤ sin(x - a) より内半径は sin(x - a)（断面は円環）。 -/
theorem inner_eq {a x : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) (hx : x ∈ Icc a (π / 2)) :
    max 0 (max (sin (x - a)) (-sin (x + a))) = sin (x - a) := by
  have h₁ : 0 ≤ sin (x - a) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
  have h₂ : -sin (x - a) ≤ sin (x + a) := by
    have := outer_eq ha₀ ha₁ ⟨by linarith [hx.1], hx.2⟩
    rw [max_eq_left_iff] at this
    exact this
  rw [max_eq_left (by linarith : -sin (x + a) ≤ sin (x - a)), max_eq_right h₁]

/-- ∫_0^{π/2} sin²(x + a) dx = π/4 + (sin 2a)/2。 -/
theorem integral_sin_add_sq (a : ℝ) :
    ∫ x in (0 : ℝ)..π / 2, sin (x + a) ^ 2 = π / 4 + sin (2 * a) / 2 := by
  rw [intervalIntegral.integral_comp_add_right (fun x ↦ sin x ^ 2), integral_sin_sq,
    zero_add, add_comm (π / 2) a, sin_add_pi_div_two, cos_add_pi_div_two, sin_two_mul]
  ring

/-- ∫_a^{π/2} sin²(x - a) dx = π/4 - a/2 - (sin 2a)/4。 -/
theorem integral_sin_sub_sq (a : ℝ) :
    ∫ x in a..π / 2, sin (x - a) ^ 2 = π / 4 - a / 2 - sin (2 * a) / 4 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ sin x ^ 2), integral_sin_sq, sub_self,
    sin_zero, zero_mul, sin_pi_div_two_sub, cos_pi_div_two_sub, sin_two_mul]
  ring

/-- 0 < a ≤ π/2 のとき，V/2 = π∫_0^{π/2} sin²(x + a) dx - π∫_a^{π/2} sin²(x - a) dx
= π(a/2 + (3/4) sin 2a)。 -/
theorem integral_half {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) :
    ∫ x in (0 : ℝ)..π / 2,
      π * (max (sin (x + a)) (-sin (x - a)) ^ 2 - max 0 (max (sin (x - a)) (-sin (x + a))) ^ 2) =
      π * (a / 2 + 3 / 4 * sin (2 * a)) := by
  have hc₁ : Continuous fun x ↦ π * sin (x + a) ^ 2 := by fun_prop
  have hc₂ : Continuous fun x ↦ π * sin (x - a) ^ 2 := by fun_prop
  have hc (u v : ℝ) := hc₁.intervalIntegrable (μ := volume) u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e₁ : ∫ x in (0 : ℝ)..a,
      π * (max (sin (x + a)) (-sin (x - a)) ^ 2 - max 0 (max (sin (x - a)) (-sin (x + a))) ^ 2) =
      ∫ x in (0 : ℝ)..a, π * sin (x + a) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha₀.le] at hx
    rw [outer_eq ha₀ ha₁ ⟨hx.1, hx.2.trans ha₁⟩, inner_eq_zero ha₀ ha₁ hx]
    ring
  have e₂ : ∫ x in a..π / 2,
      π * (max (sin (x + a)) (-sin (x - a)) ^ 2 - max 0 (max (sin (x - a)) (-sin (x + a))) ^ 2) =
      ∫ x in a..π / 2, (π * sin (x + a) ^ 2 - π * sin (x - a) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha₁] at hx
    rw [outer_eq ha₀ ha₁ ⟨ha₀.le.trans hx.1, hx.2⟩, inner_eq ha₀ ha₁ hx]
    ring
  rw [e₁, e₂, intervalIntegral.integral_sub (hc _ _) (hc₂.intervalIntegrable _ _),
    ← add_sub_assoc, intervalIntegral.integral_add_adjacent_intervals (hc _ _) (hc _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_add_sq, integral_sin_sub_sq]
  ring

/-- 0 < a ≤ π/2 のとき，体積は π(a + (3/2) sin 2a)。 -/
theorem volume_of_le {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) :
    (volume (solid a)).toReal = π * a + 3 * π / 2 * sin (2 * a) := by
  have ha₂ : a < π := by linarith [pi_pos]
  set f : ℝ → ℝ := fun x ↦
    π * (max (sin (x + a)) (-sin (x - a)) ^ 2 - max 0 (max (sin (x - a)) (-sin (x + a))) ^ 2)
  have hf : Continuous f := by fun_prop
  have heven : ∫ x in -(π / 2)..0, f x = ∫ x in (0 : ℝ)..π / 2, f x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π / 2) f
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact crossSection_neg a x
  rw [volume_solid_eq_integral ha₀ ha₂,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), heven, integral_half ha₀ ha₁]
  ring

/-- sin(x + (π - a)) = -sin(x - a)，sin(x - (π - a)) = -sin(x + a) より D_{π-a} は D_a を
x 軸に関して折り返したものなので，回転体は同じ：V(π - a) = V(a)。 -/
theorem solid_pi_sub (a : ℝ) : solid (π - a) = solid a := by
  ext q
  rw [mem_solid_iff, mem_solid_iff]
  refine and_congr_right fun _ ↦ ?_
  have h₁ : sin (q.1 + (π - a)) = -sin (q.1 - a) := by
    rw [show q.1 + (π - a) = (q.1 - a) + π by ring, sin_add_pi]
  have h₂ : sin (q.1 - (π - a)) = -sin (q.1 + a) := by
    rw [show q.1 - (π - a) = (q.1 + a) - π by ring, sin_sub_pi]
  rw [h₁, h₂]
  -- t ↦ -t で2つの区間は移り合う（両向きとも同じ議論）
  constructor <;>
  · rintro ⟨t, ht, hs⟩
    refine ⟨-t, ?_, by rw [hs, neg_sq]⟩
    rw [mem_uIcc] at ht ⊢
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- 立体の体積は，0 < a ≤ π/2 のとき πa + (3π/2) sin 2a，π/2 < a < π のとき
π(π - a) - (3π/2) sin 2a。 -/
theorem main (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < π) :
    (volume (solid a)).toReal =
      if a ≤ π / 2 then π * a + 3 * π / 2 * sin (2 * a)
      else π * (π - a) - 3 * π / 2 * sin (2 * a) := by
  split_ifs with h
  · exact volume_of_le ha₀ h
  · rw [← solid_pi_sub a, volume_of_le (by linarith) (by linarith),
      show 2 * (π - a) = -(2 * a) + 2 * π by ring, sin_add_two_pi, sin_neg]
    ring

end NyushiMath.Kyoto.Y2026.Science.Problem05
