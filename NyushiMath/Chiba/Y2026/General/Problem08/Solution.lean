module

public import Mathlib
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 千葉大学 2026年度入試 文理共通 第8問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem08/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem08

open MeasureTheory Set Real

/-- 曲線 y = sin x（0 ≤ x ≤ π/2）。 -/
def curve : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 (π / 2) ∧ p.2 = sin p.1}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 直線 y = 1。 -/
def line : Set (ℝ × ℝ) := {p | p.2 = 1}

/-- 図形 D：曲線 y = sin x（0 ≤ x ≤ π/2），y 軸，直線 y = 1 のいずれの上にもない点のうち，
これらを横切らずに行ける範囲（3つの和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた図形は境界を含む）。 -/
def D : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ yAxis ∪ line ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ yAxis ∪ line)ᶜ p)}

/-- D を直線 x = t のまわりに1回転させてできる立体：座標平面を座標空間の平面 z = 0 とみなし，
D の点 (x, y) を直線 x = t（z = 0）のまわりに角 θ だけ回転した点
(t + (x - t) cos θ, y, (x - t) sin θ) 全体。 -/
def solid (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (t + (p.1 - t) * cos θ, p.2, (p.1 - t) * sin θ)}

/-- 立体の体積 V。 -/
noncomputable def V (t : ℝ) : ℝ := (volume (solid t)).toReal

/-- 0 < x < π/2 のとき sin x < 1。 -/
theorem sin_lt_one {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : sin x < 1 := by
  rw [← sin_pi_div_two]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, pi_pos]) le_rfl hx.2

/-- D は 0 ≤ x ≤ π/2，sin x ≤ y ≤ 1 の表す図形。 -/
theorem D_eq : D = {p | p.1 ∈ Icc 0 (π / 2) ∧ p.2 ∈ Icc (sin p.1) 1} := by
  refine NyushiMath.closure_enclosed_eq_between continuous_sin continuous_const
    (by positivity) (fun x hx ↦ sin_lt_one hx) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ ((h | h) | h)
    · exact absurd h.2 h₁.ne'
    · exact absurd h hx.1.ne'
    · exact absurd h h₂.ne
  · rintro ⟨x, y⟩ ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hq
    have hc : y ≠ sin x := fun h ↦ hq (Or.inl (Or.inl ⟨⟨hx₁, hx₂⟩, h⟩))
    have ha : x ≠ 0 := fun h ↦ hq (Or.inl (Or.inr h))
    have hl : y ≠ 1 := fun h ↦ hq (Or.inr h)
    dsimp only at hx₁ hx₂ hy₁ hy₂
    refine ⟨⟨lt_of_le_of_ne hx₁ ha.symm, lt_of_le_of_ne hx₂ ?_⟩, lt_of_le_of_ne hy₁ hc.symm,
      lt_of_le_of_ne hy₂ hl⟩
    rintro rfl
    rw [sin_pi_div_two] at hy₁
    exact hl (le_antisymm hy₂ hy₁)
  · rintro ⟨x, y⟩ hpS hR
    have hc : ¬ (x ∈ Icc 0 (π / 2) ∧ y = sin x) := fun h ↦ hpS (Or.inl (Or.inl h))
    have ha : x ≠ 0 := fun h ↦ hpS (Or.inl (Or.inr h))
    have hl : y ≠ 1 := fun h ↦ hpS (Or.inr h)
    rcases lt_or_gt_of_ne ha with ha | ha
    · -- y 軸より左：左向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp)
        (fun s hs hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with (hq | hq) | hq
      · have := hq.1.1
        dsimp only at this
        linarith
      · change x + -s = 0 at hq
        linarith
      · exact hl hq
    rcases lt_or_gt_of_ne hl with hl | hl
    · -- y 軸より右，直線 y = 1 より下で，曲線より下または x > π/2：下向きの半直線
      have hlow : π / 2 < x ∨ y < sin x := by
        by_contra h
        push Not at h
        obtain ⟨h₁, h₂⟩ := h
        have hne : y ≠ sin x := fun h ↦ hc ⟨⟨ha.le, h₁⟩, h⟩
        refine hR ⟨⟨ha, lt_of_le_of_ne h₁ ?_⟩, lt_of_le_of_ne h₂ hne.symm, hl⟩
        rintro rfl
        rw [sin_pi_div_two] at h₂
        linarith
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun s hs hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with (hq | hq) | hq
      · obtain ⟨⟨-, h₁⟩, h₂⟩ := hq
        dsimp only at h₁ h₂
        rcases hlow with h | h <;> linarith
      · exact ha.ne' hq
      · change y + -s = 1 at hq
        linarith
    · -- 直線 y = 1 より上：上向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun s hs hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with (hq | hq) | hq
      · have := hq.2
        dsimp only at this
        linarith [sin_le_one x]
      · exact ha.ne' hq
      · change y + s = 1 at hq
        linarith


/-- 高さ y での D の切り口は 0 ≤ x ≤ arcsin y（0 ≤ y ≤ 1）：点 (x, y) が D に属するのは，
0 ≤ y ≤ 1 かつ 0 ≤ x ≤ arcsin y のとき。 -/
theorem mem_D_iff {x y : ℝ} : (x, y) ∈ D ↔ y ∈ Icc 0 1 ∧ x ∈ Icc 0 (arcsin y) := by
  rw [D_eq]
  constructor
  · rintro ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩
    dsimp only at hx₀ hx₁ hy₀ hy₁
    refine ⟨⟨(sin_nonneg_of_nonneg_of_le_pi hx₀ (by linarith [pi_pos])).trans hy₀, hy₁⟩, hx₀, ?_⟩
    rw [← arcsin_sin (by linarith [pi_pos]) hx₁]
    exact monotone_arcsin hy₀
  · rintro ⟨⟨hy₀, hy₁⟩, hx₀, hx₁⟩
    refine ⟨⟨hx₀, hx₁.trans (arcsin_le_pi_div_two y)⟩, ?_, hy₁⟩
    dsimp only
    rw [← sin_arcsin (by linarith) hy₁]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (arcsin_le_pi_div_two y) hx₁

/-- 0 ≤ t のとき，立体は，0 ≤ y ≤ 1 で直線 x = t（z = 0）からの距離 r = √((x - t)² + z²) が
max(0, t - arcsin y) ≤ r ≤ max(t, arcsin y - t) である点 (x, y, z) 全体
（高さ y での断面は，D の切り口 0 ≤ x ≤ arcsin y を回転させた円環または円板）。 -/
theorem solid_eq {t : ℝ} (ht : 0 ≤ t) : solid t = {q : ℝ × ℝ × ℝ | q.2.1 ∈ Icc 0 1 ∧
    max 0 (t - arcsin q.2.1) ^ 2 ≤ (q.1 - t) ^ 2 + q.2.2 ^ 2 ∧
    (q.1 - t) ^ 2 + q.2.2 ^ 2 ≤ max t (arcsin q.2.1 - t) ^ 2} := by
  ext ⟨x, y, z⟩
  simp only [solid, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x₀, y₀⟩, hp, θ, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hy, hx₀, hx₁⟩ := mem_D_iff.1 hp
    have hsq : (t + (x₀ - t) * cos θ - t) ^ 2 + ((x₀ - t) * sin θ) ^ 2 = (x₀ - t) ^ 2 := by
      linear_combination (x₀ - t) ^ 2 * sin_sq_add_cos_sq θ
    refine ⟨hy, ?_, ?_⟩
    · rw [hsq, ← sq_abs (x₀ - t)]
      exact pow_le_pow_left₀ (le_max_left _ _)
        (max_le (abs_nonneg _) (by linarith [neg_abs_le (x₀ - t)])) 2
    · rw [hsq]
      exact sq_le_sq' (by linarith [le_max_left t (arcsin y - t)])
        (by linarith [le_max_right t (arcsin y - t)])
  · rintro ⟨hy, h₁, h₂⟩
    -- ρ = √((x - t)² + z²) とおき，(x - t, z) = (ρ cos θ, ρ sin θ) と表す
    set ρ := √((x - t) ^ 2 + z ^ 2) with hρ
    have hρ2 : (x - t) ^ 2 + z ^ 2 = ρ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    obtain ⟨θ, hθ₁, hθ₂⟩ := NyushiMath.exists_polar hρ2
    rw [hρ2] at h₁ h₂
    have h₁' : t - arcsin y ≤ ρ := (le_max_right _ _).trans (le_of_sq_le_sq h₁ hρ0)
    have h₂' : ρ ≤ max t (arcsin y - t) :=
      le_of_sq_le_sq h₂ (ht.trans (le_max_left _ _))
    rcases le_or_gt ρ t with h | h
    · -- ρ ≤ t のときは，軸の左側の点 (t - ρ, y) を回転させる
      refine ⟨(t - ρ, y), mem_D_iff.2 ⟨hy, by linarith, by linarith⟩, θ + π, ?_⟩
      rw [cos_add_pi, sin_add_pi, hθ₂]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · dsimp only
        linarith
      · dsimp only
        ring
    · -- ρ > t のときは，軸の右側の点 (t + ρ, y) を回転させる
      have h₃ : ρ ≤ arcsin y - t := (le_max_iff.1 h₂').resolve_left (not_le.2 h)
      refine ⟨(t + ρ, y), mem_D_iff.2 ⟨hy, by linarith, by linarith⟩, θ, ?_⟩
      rw [hθ₂]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · dsimp only
        linarith
      · dsimp only
        ring

/-- 座標 (x, y, z) を (y, x, z) に入れ替えても体積は変わらない。 -/
theorem volume_preserving_swap_xy :
    MeasurePreserving (fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2)) volume volume :=
  ((volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).prod
      (MeasurePreserving.id (volume : Measure ℝ)))).comp
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm

/-- 0 ≤ t のとき，高さ y での断面（外半径 max(t, arcsin y - t)，内半径 max(0, t - arcsin y) の
円環）の面積を積分して，V = π∫_0^1 (max(t, arcsin y - t)² - max(0, t - arcsin y)²) dy。 -/
theorem V_eq_integral {t : ℝ} (ht : 0 ≤ t) : V t = π * ∫ y in (0 : ℝ)..1,
    (max t (arcsin y - t) ^ 2 - max 0 (t - arcsin y) ^ 2) := by
  have hf : Continuous fun y : ℝ ↦ max t (arcsin y - t) :=
    continuous_const.max (continuous_arcsin.sub continuous_const)
  have hg : Continuous fun y : ℝ ↦ max 0 (t - arcsin y) :=
    continuous_const.max (continuous_const.sub continuous_arcsin)
  set L : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc 0 1 ∧
    max 0 (t - arcsin q.1) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧
    q.2.1 ^ 2 + q.2.2 ^ 2 ≤ max t (arcsin q.1 - t) ^ 2} with hL
  have hs : Continuous fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hLc : IsClosed L :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le ((hg.comp continuous_fst).pow 2) hs).inter
        (isClosed_le hs ((hf.comp continuous_fst).pow 2)))
  have hpre : solid t = (fun q : ℝ × ℝ × ℝ ↦ ((-t, 0, 0) : ℝ × ℝ × ℝ) + q) ⁻¹'
      ((fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2)) ⁻¹' L) := by
    rw [solid_eq ht]
    ext ⟨x, y, z⟩
    simp [hL, sub_eq_neg_add]
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ × ℝ)))
  rw [V, hpre, measure_preimage_add,
    volume_preserving_swap_xy.measure_preimage hLc.measurableSet.nullMeasurableSet, hL]
  exact NyushiMath.volume_solid_of_revolution hf hg zero_le_one (fun y _ ↦ le_max_left _ _)
    (fun y hy ↦ max_le (ht.trans (le_max_left _ _))
      ((le_max_left _ _).trans' (by linarith [arcsin_nonneg.2 hy.1])))

/-- 置換 y = sin x（dy = cos x dx）：0 ≤ t のとき，
V = π∫_0^{π/2} (max(t, x - t)² - max(0, t - x)²) cos x dx。 -/
theorem V_eq_integral_cos {t : ℝ} (ht : 0 ≤ t) : V t = π * ∫ x in (0 : ℝ)..π / 2,
    (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x := by
  have h := intervalIntegral.integral_comp_mul_deriv (f := sin) (f' := cos)
    (g := fun y ↦ max t (arcsin y - t) ^ 2 - max 0 (t - arcsin y) ^ 2) (a := 0) (b := π / 2)
    (fun x _ ↦ hasDerivAt_sin x) continuous_cos.continuousOn
    (((continuous_const.max (continuous_arcsin.sub continuous_const)).pow 2).sub
      ((continuous_const.max (continuous_const.sub continuous_arcsin)).pow 2))
  rw [sin_zero, sin_pi_div_two] at h
  rw [V_eq_integral ht, ← h]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by positivity)] at hx
  simp only [Function.comp_apply]
  rw [arcsin_sin (by linarith [hx.1, pi_pos]) hx.2]

/-- ∫_0^t (t² - (t - x)²) cos x dx = [(2tx - x² + 2) sin x + 2(t - x) cos x]_0^t
= (t² + 2) sin t - 2t。 -/
theorem integral_inner (t : ℝ) :
    ∫ x in (0 : ℝ)..t, (t ^ 2 - (t - x) ^ 2) * cos x = (t ^ 2 + 2) * sin t - 2 * t := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ (2 * t * x - x ^ 2 + 2) * sin x + 2 * (t - x) * cos x)
      ((t ^ 2 - (t - x) ^ 2) * cos x) x := by
    have h := ((((hasDerivAt_id x).const_mul (2 * t)).sub ((hasDerivAt_id x).pow 2)).add_const
      2).mul (hasDerivAt_sin x) |>.add
        ((((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul 2).mul (hasDerivAt_cos x))
    exact h.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sin_zero, cos_zero]
  ring

/-- ∫_a^b (x - t)² cos x dx = [((x - t)² - 2) sin x + 2(x - t) cos x]_a^b。 -/
theorem integral_outer (t a b : ℝ) :
    ∫ x in a..b, (x - t) ^ 2 * cos x =
      ((b - t) ^ 2 - 2) * sin b + 2 * (b - t) * cos b -
        (((a - t) ^ 2 - 2) * sin a + 2 * (a - t) * cos a) := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ ((x - t) ^ 2 - 2) * sin x + 2 * (x - t) * cos x)
      ((x - t) ^ 2 * cos x) x := by
    have h := (((((hasDerivAt_id x).sub_const t).pow 2).sub_const 2).mul (hasDerivAt_sin x)).add
        ((((hasDerivAt_id x).sub_const t).const_mul 2).mul (hasDerivAt_cos x))
    exact h.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]

/-- 0 ≤ t ≤ π/4 のとき，断面は 0 ≤ x ≤ t で円環（外半径 t，内半径 t - x），t ≤ x ≤ 2t で
半径 t の円板，2t ≤ x ≤ π/2 で半径 x - t の円板（x = arcsin y）で，
V = π{∫_0^t (t² - (t - x)²) cos x dx + ∫_t^{2t} t² cos x dx + ∫_{2t}^{π/2} (x - t)² cos x dx}
= π{2 sin t + 2 sin 2t - 2t cos 2t - 2t + (π/2 - t)² - 2}。 -/
theorem V_of_le {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) :
    V t = π * (2 * sin t + 2 * sin (2 * t) - 2 * t * cos (2 * t) - 2 * t +
      (π / 2 - t) ^ 2 - 2) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hc : Continuous fun x : ℝ ↦ (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x := by
    fun_prop
  have h₁ : ∫ x in (0 : ℝ)..t, (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x =
      ∫ x in (0 : ℝ)..t, (t ^ 2 - (t - x) ^ 2) * cos x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ht₀] at hx
    rw [max_eq_left (by linarith [hx.2]), max_eq_right (by linarith [hx.2])]
  have h₂ : ∫ x in t..2 * t, (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x =
      ∫ x in t..2 * t, t ^ 2 * cos x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [max_eq_left (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
    ring
  have h₃ : ∫ x in 2 * t..π / 2, (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x =
      ∫ x in 2 * t..π / 2, (x - t) ^ 2 * cos x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [max_eq_right (by linarith [hx.1]), max_eq_left (by linarith [hx.1])]
    ring
  rw [V_eq_integral_cos ht₀, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (2 * t)) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable _ _), h₁, h₂, h₃, integral_inner,
    intervalIntegral.integral_const_mul, integral_cos, integral_outer, sin_pi_div_two,
    cos_pi_div_two]
  ring

/-- π/4 ≤ t ≤ π/2 のとき，断面は 0 ≤ x ≤ t で円環（外半径 t，内半径 t - x），t ≤ x ≤ π/2 で
半径 t の円板（x = arcsin y）で，
V = π{∫_0^t (t² - (t - x)²) cos x dx + ∫_t^{π/2} t² cos x dx} = π(t² - 2t + 2 sin t)。 -/
theorem V_of_ge {t : ℝ} (ht : t ∈ Icc (π / 4) (π / 2)) :
    V t = π * (t ^ 2 - 2 * t + 2 * sin t) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have ht' : 0 ≤ t := by linarith [pi_pos]
  have hc : Continuous fun x : ℝ ↦ (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x := by
    fun_prop
  have h₁ : ∫ x in (0 : ℝ)..t, (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x =
      ∫ x in (0 : ℝ)..t, (t ^ 2 - (t - x) ^ 2) * cos x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ht'] at hx
    rw [max_eq_left (by linarith [hx.2]), max_eq_right (by linarith [hx.2])]
  have h₂ : ∫ x in t..π / 2, (max t (x - t) ^ 2 - max 0 (t - x) ^ 2) * cos x =
      ∫ x in t..π / 2, t ^ 2 * cos x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ht₁] at hx
    rw [max_eq_left (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
    ring
  rw [V_eq_integral_cos ht', ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable _ _), h₁, h₂, integral_inner,
    intervalIntegral.integral_const_mul, integral_cos, sin_pi_div_two]
  ring

/-- (1) 0 ≤ t ≤ π/2 のとき，V = 2π(t²/2 - t + sin t + π²/8 - πt/2 - 1 - t cos 2t + sin 2t)
（0 ≤ t ≤ π/4），V = 2π(t²/2 - t + sin t)（π/4 < t ≤ π/2）。 -/
theorem part1 (t : ℝ) (ht : t ∈ Icc 0 (π / 2)) :
    V t = 2 * π *
      (if t ≤ π / 4 then
        t ^ 2 / 2 - t + sin t + π ^ 2 / 8 - π * t / 2 - 1 - t * cos (2 * t) + sin (2 * t)
      else t ^ 2 / 2 - t + sin t) := by
  split_ifs with h
  · rw [V_of_le ⟨ht.1, h⟩]
    ring
  · rw [V_of_ge ⟨(not_le.1 h).le, ht.2⟩]
    ring

/-- d/dt cos 2t = -2 sin 2t。 -/
theorem hasDerivAt_cos_two_mul (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cos (2 * t)) (-(2 * sin (2 * t))) t :=
  ((hasDerivAt_id t).const_mul 2).cos.congr_deriv (by simp; ring)

/-- d/dt sin 2t = 2 cos 2t。 -/
theorem hasDerivAt_sin_two_mul (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ sin (2 * t)) (2 * cos (2 * t)) t :=
  ((hasDerivAt_id t).const_mul 2).sin.congr_deriv (by simp; ring)

/-- 0 ≤ t ≤ π/4 での V/π の式 f(t) = 2 sin t + 2 sin 2t - 2t cos 2t - 2t + (π/2 - t)² - 2 の
導関数は f'(t) = 2 cos t + 2 cos 2t + 4t sin 2t + 2t - π - 2。 -/
theorem hasDerivAt_low (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * sin t + 2 * sin (2 * t) - 2 * t * cos (2 * t) - 2 * t +
        (π / 2 - t) ^ 2 - 2)
      (2 * cos t + 2 * cos (2 * t) + 4 * t * sin (2 * t) + 2 * t - π - 2) t := by
  have h := ((((((hasDerivAt_sin t).const_mul 2).add ((hasDerivAt_sin_two_mul t).const_mul 2)).sub
    (((hasDerivAt_id t).const_mul 2).mul (hasDerivAt_cos_two_mul t))).sub
    ((hasDerivAt_id t).const_mul 2)).add (((hasDerivAt_id t).const_sub (π / 2)).pow 2)).sub_const 2
  exact h.congr_deriv (by simp; ring)

/-- f'(t) = 2 cos t + 2 cos 2t + 4t sin 2t + 2t - π - 2 の導関数は
f''(t) = -2 sin t + 8t cos 2t + 2。 -/
theorem hasDerivAt_low' (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * cos t + 2 * cos (2 * t) + 4 * t * sin (2 * t) + 2 * t - π - 2)
      (-2 * sin t + 8 * t * cos (2 * t) + 2) t := by
  have h := ((((((hasDerivAt_cos t).const_mul 2).add ((hasDerivAt_cos_two_mul t).const_mul 2)).add
    (((hasDerivAt_id t).const_mul 4).mul (hasDerivAt_sin_two_mul t))).add
    ((hasDerivAt_id t).const_mul 2)).sub_const π).sub_const 2
  exact h.congr_deriv (by simp; ring)

/-- 0 < t < π/4 で f''(t) = 2(1 - sin t) + 8t cos 2t > 0 だから，f' は 0 ≤ t ≤ π/4 で
単調に増加する。 -/
theorem strictMonoOn_low' : StrictMonoOn
    (fun t : ℝ ↦ 2 * cos t + 2 * cos (2 * t) + 4 * t * sin (2 * t) + 2 * t - π - 2)
    (Icc 0 (π / 4)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by fun_prop)
    (fun t _ ↦ (hasDerivAt_low' t).hasDerivWithinAt) (fun t ht ↦ ?_)
  rw [interior_Icc] at ht
  have h₁ : sin t < 1 := sin_lt_one ⟨ht.1, by linarith [ht.2, pi_pos]⟩
  have h₂ : 0 ≤ cos (2 * t) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
  nlinarith [mul_nonneg ht.1.le h₂]

/-- √2 + π/2 - 2 > 0。 -/
theorem sqrt_two_add_pos : 0 < √2 + π / 2 - 2 := by
  linarith [one_lt_sqrt_two, pi_gt_three]

/-- f'(0) = 2 - π < 0，f'(π/4) = √2 + π/2 - 2 > 0 で，f' は単調に増加するから，
f'(α) = 0 となる α が 0 < α < π/4 にあり，f' は 0 ≤ t < α で負，α < t ≤ π/4 で正。 -/
theorem exists_low'_eq_zero : ∃ α ∈ Ioo 0 (π / 4),
    (∀ t ∈ Ico 0 α, 2 * cos t + 2 * cos (2 * t) + 4 * t * sin (2 * t) + 2 * t - π - 2 < 0) ∧
    ∀ t ∈ Ioc α (π / 4),
      0 < 2 * cos t + 2 * cos (2 * t) + 4 * t * sin (2 * t) + 2 * t - π - 2 := by
  have hc : Continuous fun t : ℝ ↦
      2 * cos t + 2 * cos (2 * t) + 4 * t * sin (2 * t) + 2 * t - π - 2 := by fun_prop
  have h₀ : 2 * cos 0 + 2 * cos (2 * 0) + 4 * 0 * sin (2 * 0) + 2 * 0 - π - 2 < 0 := by
    simp only [mul_zero, cos_zero, zero_mul]
    linarith [pi_gt_three]
  have h₁ : 0 < 2 * cos (π / 4) + 2 * cos (2 * (π / 4)) + 4 * (π / 4) * sin (2 * (π / 4)) +
      2 * (π / 4) - π - 2 := by
    rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_four, cos_pi_div_two, sin_pi_div_two]
    linarith [sqrt_two_add_pos]
  obtain ⟨α, hα, hα₀⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ π / 4)
    hc.continuousOn ⟨h₀, h₁⟩
  have hα' : α ∈ Icc 0 (π / 4) := Ioo_subset_Icc_self hα
  refine ⟨α, hα, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have := strictMonoOn_low' ⟨ht.1, ht.2.le.trans hα.2.le⟩ hα' ht.2
    dsimp only at this hα₀
    linarith
  · have := strictMonoOn_low' hα' ⟨hα.1.le.trans ht.1.le, ht.2⟩ ht.1
    dsimp only at this hα₀
    linarith

/-- π/4 ≤ t ≤ π/2 での V/π の式 g(t) = t² - 2t + 2 sin t の導関数は g'(t) = 2t - 2 + 2 cos t。 -/
theorem hasDerivAt_high (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 * t + 2 * sin t) (2 * t - 2 + 2 * cos t) t := by
  have h := (((hasDerivAt_id t).pow 2).sub ((hasDerivAt_id t).const_mul 2)).add
    ((hasDerivAt_sin t).const_mul 2)
  exact h.congr_deriv (by simp)

/-- g'(t) = 2t - 2 + 2 cos t の導関数は g''(t) = 2(1 - sin t)。 -/
theorem hasDerivAt_high' (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * t - 2 + 2 * cos t) (2 * (1 - sin t)) t := by
  have h := (((hasDerivAt_id t).const_mul 2).sub_const 2).add ((hasDerivAt_cos t).const_mul 2)
  exact h.congr_deriv (by simp; ring)

/-- g''(t) = 2(1 - sin t) ≥ 0 より g' は単調に増加し，g'(π/4) = π/2 - 2 + √2 > 0 だから，
π/4 ≤ t のとき g'(t) > 0。 -/
theorem high'_pos {t : ℝ} (ht : π / 4 ≤ t) : 0 < 2 * t - 2 + 2 * cos t := by
  have hm : Monotone fun t : ℝ ↦ 2 * t - 2 + 2 * cos t :=
    monotone_of_hasDerivAt_nonneg hasDerivAt_high' fun t ↦ by
      change (0 : ℝ) ≤ 2 * (1 - sin t)
      linarith [sin_le_one t]
  have h := hm ht
  dsimp only at h
  rw [cos_pi_div_four] at h
  linarith [sqrt_two_add_pos]

/-- V は π/4 ≤ t ≤ π/2 で単調に増加する。 -/
theorem strictMonoOn_V_high : StrictMonoOn V (Icc (π / 4) (π / 2)) := by
  have h : StrictMonoOn (fun t : ℝ ↦ π * (t ^ 2 - 2 * t + 2 * sin t)) (Icc (π / 4) (π / 2)) :=
    (strictMono_mul_left_of_pos pi_pos).comp_strictMonoOn
      (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by fun_prop)
        (fun t _ ↦ (hasDerivAt_high t).hasDerivWithinAt) (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact high'_pos ht.1.le))
  exact h.congr fun t ht ↦ (V_of_ge ht).symm

/-- f'(α) = 0 となる α（0 < α < π/4）があり，V は 0 ≤ t ≤ α で単調に減少し，α ≤ t ≤ π/4 で
単調に増加する。 -/
theorem exists_strictAntiOn_strictMonoOn_V : ∃ α ∈ Ioo 0 (π / 4),
    StrictAntiOn V (Icc 0 α) ∧ StrictMonoOn V (Icc α (π / 4)) := by
  obtain ⟨α, hα, hneg, hpos⟩ := exists_low'_eq_zero
  have hc : Continuous fun t : ℝ ↦ 2 * sin t + 2 * sin (2 * t) - 2 * t * cos (2 * t) - 2 * t +
      (π / 2 - t) ^ 2 - 2 := by fun_prop
  have h₁ : StrictAntiOn (fun t : ℝ ↦ π * (2 * sin t + 2 * sin (2 * t) - 2 * t * cos (2 * t) -
      2 * t + (π / 2 - t) ^ 2 - 2)) (Icc 0 α) :=
    (strictMono_mul_left_of_pos pi_pos).comp_strictAntiOn
      (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hc.continuousOn
        (fun t _ ↦ (hasDerivAt_low t).hasDerivWithinAt) (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact hneg t ⟨ht.1.le, ht.2⟩))
  have h₂ : StrictMonoOn (fun t : ℝ ↦ π * (2 * sin t + 2 * sin (2 * t) - 2 * t * cos (2 * t) -
      2 * t + (π / 2 - t) ^ 2 - 2)) (Icc α (π / 4)) :=
    (strictMono_mul_left_of_pos pi_pos).comp_strictMonoOn
      (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc.continuousOn
        (fun t _ ↦ (hasDerivAt_low t).hasDerivWithinAt) (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact hpos t ⟨ht.1, ht.2.le⟩))
  exact ⟨α, hα, h₁.congr fun t ht ↦ (V_of_le ⟨ht.1, ht.2.trans hα.2.le⟩).symm,
    h₂.congr fun t ht ↦ (V_of_le ⟨hα.1.le.trans ht.1, ht.2⟩).symm⟩

/-- (2) t が 0 ≤ t ≤ π/2 の範囲を動くとき，V が最小となる t の値はただ1つである。 -/
theorem part2 : ∃! t, t ∈ Icc 0 (π / 2) ∧ ∀ s ∈ Icc 0 (π / 2), V t ≤ V s := by
  obtain ⟨α, hα, hanti, hmono⟩ := exists_strictAntiOn_strictMonoOn_V
  have hαmem : α ∈ Icc 0 (π / 2) := ⟨hα.1.le, by linarith [hα.2, pi_pos]⟩
  have hπ : π / 4 ∈ Icc (π / 4) (π / 2) := ⟨le_rfl, by linarith [pi_pos]⟩
  -- t ≠ α ならば V(α) < V(t)
  have key : ∀ s ∈ Icc 0 (π / 2), s ≠ α → V α < V s := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hanti ⟨hs.1, h.le⟩ ⟨hα.1.le, le_rfl⟩ h
    · rcases le_or_gt s (π / 4) with h' | h'
      · exact hmono ⟨le_rfl, hα.2.le⟩ ⟨h.le, h'⟩ h
      · exact (hmono ⟨le_rfl, hα.2.le⟩ ⟨hα.2.le, le_rfl⟩ hα.2).trans
          (strictMonoOn_V_high hπ ⟨h'.le, hs.2⟩ h')
  refine ⟨α, ⟨hαmem, fun s hs ↦ ?_⟩, fun t ⟨ht, hmin⟩ ↦ ?_⟩
  · rcases eq_or_ne s α with rfl | hne
    · exact le_rfl
    · exact (key s hs hne).le
  · by_contra hne
    exact absurd (hmin α hαmem) (not_le.2 (key t ht hne))

namespace Alt.Shell

/-- 0 ≤ t ≤ π/2 のとき，直線 x = t（z = 0）からの距離を r = √((x - t)² + z²) とすると，
点 (x, y, z) が立体に属するのは，0 ≤ r ≤ t かつ sin(t - r) ≤ y ≤ 1，または t ≤ r ≤ π/2 - t かつ
sin(t + r) ≤ y ≤ 1 のとき（軸からの距離が r の円筒面と立体の共通部分は，D の縦線 x = t - r，
x = t + r のうち長いほうを回転させたもの）。 -/
theorem mem_solid_iff {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) (x y z : ℝ) :
    (x, y, z) ∈ solid t ↔
      (√((x - t) ^ 2 + z ^ 2) ∈ Icc 0 t ∧
        y ∈ Icc (sin (t - √((x - t) ^ 2 + z ^ 2))) 1) ∨
      (√((x - t) ^ 2 + z ^ 2) ∈ Icc t (π / 2 - t) ∧
        y ∈ Icc (sin (t + √((x - t) ^ 2 + z ^ 2))) 1) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  simp only [solid, mem_ofPred_eq, D_eq]
  constructor
  · rintro ⟨⟨x₀, y₀⟩, ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩, θ, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    dsimp only at hx₀ hx₁ hy₀ hy₁
    have hsq : (t + (x₀ - t) * cos θ - t) ^ 2 + ((x₀ - t) * sin θ) ^ 2 = (x₀ - t) ^ 2 := by
      linear_combination (x₀ - t) ^ 2 * sin_sq_add_cos_sq θ
    rw [hsq, sqrt_sq_eq_abs]
    rcases le_total x₀ t with h | h
    · -- 軸の左側の点：r = t - x₀
      rw [abs_of_nonpos (by linarith)]
      refine Or.inl ⟨⟨by linarith, by linarith⟩, ?_, hy₁⟩
      rw [show t - -(x₀ - t) = x₀ by ring]
      exact hy₀
    · -- 軸の右側の点：r = x₀ - t
      rw [abs_of_nonneg (by linarith)]
      rcases le_total (x₀ - t) t with h' | h'
      · -- r ≤ t のときは，左側の縦線 x = t - r のほうが長い
        refine Or.inl ⟨⟨by linarith, h'⟩, ?_, hy₁⟩
        exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx₁
          (by linarith)).trans hy₀
      · refine Or.inr ⟨⟨h', by linarith⟩, ?_, hy₁⟩
        rw [show t + (x₀ - t) = x₀ by ring]
        exact hy₀
  · -- ρ = √((x - t)² + z²) とおき，(x - t, z) = (ρ cos θ, ρ sin θ) と表す
    set ρ := √((x - t) ^ 2 + z ^ 2) with hρ
    have hρ2 : (x - t) ^ 2 + z ^ 2 = ρ ^ 2 := (Real.sq_sqrt (by positivity)).symm
    obtain ⟨θ, hθ₁, hθ₂⟩ := NyushiMath.exists_polar hρ2
    rintro (⟨⟨h₀, h₁⟩, hy₀, hy₁⟩ | ⟨⟨h₀, h₁⟩, hy₀, hy₁⟩)
    · refine ⟨(t - ρ, y), ⟨⟨by linarith, by linarith⟩, hy₀, hy₁⟩, θ + π, ?_⟩
      rw [cos_add_pi, sin_add_pi, hθ₂]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · dsimp only
        linarith
      · dsimp only
        ring
    · refine ⟨(t + ρ, y), ⟨⟨by linarith, by linarith⟩, hy₀, hy₁⟩, θ, ?_⟩
      rw [hθ₂]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · dsimp only
        linarith
      · dsimp only
        ring

/-- y 軸からの距離が b 以下で -1 ≤ y ≤ 1 の部分（円柱）は有界。 -/
theorem isBounded_cylinder (b : ℝ) : Bornology.IsBounded
    {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ≤ b ∧ q.2.1 ∈ Icc (-1) 1} := by
  refine ((Metric.isBounded_Icc (-b) b).prod
    ((Metric.isBounded_Icc (-1 : ℝ) 1).prod (Metric.isBounded_Icc (-b) b))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hr, hy⟩
  have hx : |x| ≤ b := (abs_le_sqrt (by nlinarith [sq_nonneg z])).trans hr
  have hz : |z| ≤ b := (abs_le_sqrt (by nlinarith [sq_nonneg x])).trans hr
  exact ⟨abs_le.1 hx, hy, abs_le.1 hz⟩

/-- 0 ≤ t ≤ π/2 のとき，立体を軸からの距離 r が 0 ≤ r ≤ t の部分と t ≤ r ≤ π/2 - t の部分に分ける
（軸を y 軸に平行移動して表す）。2つの部分の重なりは円筒面 r = t 上にあって体積 0 だから，
V は2つの部分の体積の和。 -/
theorem V_eq_add {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    V t = (volume {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc 0 t ∧
        q.2.1 ∈ Icc (sin (t - √(q.1 ^ 2 + q.2.2 ^ 2))) 1}).toReal +
      (volume {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc t (π / 2 - t) ∧
        q.2.1 ∈ Icc (sin (t + √(q.1 ^ 2 + q.2.2 ^ 2))) 1}).toReal := by
  set A : Set (ℝ × ℝ × ℝ) := {q | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc 0 t ∧
    q.2.1 ∈ Icc (sin (t - √(q.1 ^ 2 + q.2.2 ^ 2))) 1} with hA
  set B : Set (ℝ × ℝ × ℝ) := {q | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc t (π / 2 - t) ∧
    q.2.1 ∈ Icc (sin (t + √(q.1 ^ 2 + q.2.2 ^ 2))) 1} with hB
  have hpre : solid t = (fun q : ℝ × ℝ × ℝ ↦ ((-t, 0, 0) : ℝ × ℝ × ℝ) + q) ⁻¹' (A ∪ B) := by
    ext ⟨x, y, z⟩
    rw [mem_solid_iff ht]
    simp [hA, hB, sub_eq_neg_add]
  have hfinA : volume A ≠ ⊤ :=
    ((isBounded_cylinder t).subset fun q (hq : q ∈ A) ↦
      ⟨hq.1.2, (neg_one_le_sin _).trans hq.2.1, hq.2.2⟩).measure_lt_top.ne
  have hfinB : volume B ≠ ⊤ :=
    ((isBounded_cylinder (π / 2 - t)).subset fun q (hq : q ∈ B) ↦
      ⟨hq.1.2, (neg_one_le_sin _).trans hq.2.1, hq.2.2⟩).measure_lt_top.ne
  have hr : Continuous fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
  have hBc : IsClosed B :=
    (isClosed_Icc.preimage hr).inter
      ((isClosed_le (continuous_sin.comp (continuous_const.add hr)) continuous_snd.fst).inter
        (isClosed_le continuous_snd.fst continuous_const))
  -- 重なりは円筒面 r = t 上にあり，体積 0
  have hAB : volume (A ∩ B) = 0 := by
    have hsub : A ∩ B ⊆ {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc t t ∧
        q.2.1 ∈ Icc (sin (t + √(q.1 ^ 2 + q.2.2 ^ 2))) 1} :=
      fun q ⟨(hqA : q ∈ A), (hqB : q ∈ B)⟩ ↦ ⟨⟨hqB.1.1, hqA.1.2⟩, hqB.2⟩
    have h0 := NyushiMath.volume_shell (f := fun _ ↦ 1) (g := fun r ↦ sin (t + r))
      continuous_const (by fun_prop) ht.1 le_rfl (fun r _ ↦ sin_le_one _)
    rw [intervalIntegral.integral_same, mul_zero] at h0
    have hfin : volume {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc t t ∧
        q.2.1 ∈ Icc (sin (t + √(q.1 ^ 2 + q.2.2 ^ 2))) 1} ≠ ⊤ :=
      ((isBounded_cylinder t).subset fun q hq ↦
        ⟨hq.1.2, (neg_one_le_sin _).trans hq.2.1, hq.2.2⟩ :
        Bornology.IsBounded {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc t t ∧
          q.2.1 ∈ Icc (sin (t + √(q.1 ^ 2 + q.2.2 ^ 2))) 1}).measure_lt_top.ne
    exact measure_mono_null hsub (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right hfin)
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ × ℝ)))
  rw [V, hpre, measure_preimage_add, measure_union₀ hBc.measurableSet.nullMeasurableSet hAB,
    ENNReal.toReal_add hfinA hfinB]

/-- ∫_0^t x(1 - sin(t - x)) dx = [x²/2 - x cos(t - x) - sin(t - x)]_0^t = t²/2 - t + sin t。 -/
theorem integral_left (t : ℝ) :
    ∫ x in (0 : ℝ)..t, x * (1 - sin (t - x)) = t ^ 2 / 2 - t + sin t := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ x ^ 2 / 2 - x * cos (t - x) - sin (t - x))
      (x * (1 - sin (t - x))) x := by
    have h := ((((hasDerivAt_id x).pow 2).div_const 2).sub
      ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub t).cos)).sub
        ((hasDerivAt_id x).const_sub t).sin
    exact h.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, cos_zero, sin_zero, sub_zero]
  ring

/-- ∫_t^{π/2 - t} x(1 - sin(t + x)) dx = [x²/2 + x cos(t + x) - sin(t + x)]_t^{π/2 - t}
= π²/8 - πt/2 - 1 - t cos 2t + sin 2t。 -/
theorem integral_right (t : ℝ) :
    ∫ x in t..π / 2 - t, x * (1 - sin (t + x)) =
      π ^ 2 / 8 - π * t / 2 - 1 - t * cos (2 * t) + sin (2 * t) := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ x ^ 2 / 2 + x * cos (t + x) - sin (t + x))
      (x * (1 - sin (t + x))) x := by
    have h := ((((hasDerivAt_id x).pow 2).div_const 2).add
      ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_add t).cos)).sub
        ((hasDerivAt_id x).const_add t).sin
    exact h.congr_deriv (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [add_sub_cancel, cos_pi_div_two, sin_pi_div_two, ← two_mul]
  ring

/-- (1) 別解（円筒分割）：0 ≤ t ≤ π/2 のとき，
V = 2π(t²/2 - t + sin t + π²/8 - πt/2 - 1 - t cos 2t + sin 2t)（0 ≤ t ≤ π/4），
V = 2π(t²/2 - t + sin t)（π/4 < t ≤ π/2）。 -/
theorem part1 (t : ℝ) (ht : t ∈ Icc 0 (π / 2)) :
    V t = 2 * π *
      (if t ≤ π / 4 then
        t ^ 2 / 2 - t + sin t + π ^ 2 / 8 - π * t / 2 - 1 - t * cos (2 * t) + sin (2 * t)
      else t ^ 2 / 2 - t + sin t) := by
  -- 0 ≤ r ≤ t の部分：高さ 1 - sin(t - r) の円筒を集めて 2π∫_0^t r(1 - sin(t - r)) dr
  have hA := NyushiMath.volume_shell (f := fun _ ↦ 1) (g := fun r ↦ sin (t - r))
    continuous_const (by fun_prop) le_rfl ht.1 (fun r _ ↦ sin_le_one _)
  rw [V_eq_add ht, hA, integral_left]
  split_ifs with h
  · -- t ≤ r ≤ π/2 - t の部分：高さ 1 - sin(t + r) の円筒を集めて 2π∫_t^{π/2 - t} r(1 - sin(t + r)) dr
    have hB := NyushiMath.volume_shell (f := fun _ ↦ 1) (g := fun r ↦ sin (t + r))
      continuous_const (by fun_prop) ht.1 (by linarith : t ≤ π / 2 - t)
      (fun r _ ↦ sin_le_one _)
    rw [hB, integral_right]
    ring
  · -- t > π/4 のときは，t ≤ r ≤ π/2 - t の部分はない
    have hB : {q : ℝ × ℝ × ℝ | √(q.1 ^ 2 + q.2.2 ^ 2) ∈ Icc t (π / 2 - t) ∧
        q.2.1 ∈ Icc (sin (t + √(q.1 ^ 2 + q.2.2 ^ 2))) 1} = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq ↦ ?_
      have := hq.1.1.trans hq.1.2
      linarith
    rw [hB, measure_empty, ENNReal.toReal_zero]
    ring

end Alt.Shell

end NyushiMath.Chiba.Y2026.General.Problem08
