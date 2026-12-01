module

public import Mathlib

/-!
# 2026年度入試 文科 第1問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Humanities.Problem01

/-- 放物線 C: y = k(x - α)(β - x)。 -/
def parabola (k α β x : ℝ) : ℝ := k * (x - α) * (β - x)

/-- 条件：k > 0，α < β，C の頂点は (-3, 1)（頂点の x 座標は2根の中点），C は y 軸と
-2 ≤ y ≤ 0 の範囲で交わる。 -/
def Admissible (k α β : ℝ) : Prop :=
  0 < k ∧ α < β ∧ (α + β) / 2 = -3 ∧ parabola k α β (-3) = 1 ∧
    parabola k α β 0 ∈ Set.Icc (-2) 0

/-- 両根の間では放物線が x 軸の上側にあるので、定積分が面積を与える。 -/
noncomputable def area (k α β : ℝ) : ℝ := ∫ x in α..β, parabola k α β x

/-- 放物線と x 軸で囲まれた面積の公式 k(β - α)³/6。 -/
theorem area_eq (k α β : ℝ) : area k α β = k * (β - α) ^ 3 / 6 := by
  let F := fun x : ℝ ↦ k * ((β - α) * (x - α) ^ 2 / 2 - (x - α) ^ 3 / 3)
  have hd (x : ℝ) : HasDerivAt F (parabola k α β x) x := by
    have h := (hasDerivAt_id x).sub_const α
    convert ((((h.pow 2).const_mul (β - α)).div_const 2).sub
      ((h.pow 3).div_const 3) |>.const_mul k) using 1 <;> dsimp [F, parabola]
    ring
  have hc : Continuous (parabola k α β) := by unfold parabola; fun_prop
  unfold area
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hc.intervalIntegrable _ _)]
  dsimp [F]
  ring

/-- 半幅 r で表すと、頂点の高さから k = 1/r² となる。 -/
theorem centered (r : ℝ) (hr : 0 < r) :
    Admissible (1 / r ^ 2) (-3 - r) (-3 + r) ↔ 3 ≤ r ^ 2 ∧ r ^ 2 ≤ 9 := by
  have hpos : 0 < r ^ 2 := by positivity
  have hy (x : ℝ) : parabola (1 / r ^ 2) (-3 - r) (-3 + r) x =
      (r ^ 2 - (x + 3) ^ 2) / r ^ 2 := by unfold parabola; ring
  simp only [Admissible, hy, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos,
    div_eq_iff hpos.ne']
  constructor
  · rintro ⟨_, _, _, _, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨by positivity, by linarith, by ring, by ring, ?_, ?_⟩ <;> linarith

/-- 半幅 r のときの面積は 4r/3。 -/
theorem centered_area (r : ℝ) (hr : 0 < r) :
    area (1 / r ^ 2) (-3 - r) (-3 + r) = 4 * r / 3 := by
  rw [area_eq]
  field_simp
  ring

/-- 面積のとりうる値は閉区間 [4√3/3, 4] 全体である。 -/
theorem main (S : ℝ) :
    (∃ k α β, Admissible k α β ∧ area k α β = S) ↔
      S ∈ Set.Icc (4 * Real.sqrt 3 / 3) 4 := by
  have hsqrt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hnonneg := Real.sqrt_nonneg (3 : ℝ)
  constructor
  · rintro ⟨k, α, β, hadm, rfl⟩
    have ⟨_, hab, hmid, htop, _⟩ := hadm
    let r := (β - α) / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have ha : α = -3 - r := by dsimp [r]; linarith
    have hb : β = -3 + r := by dsimp [r]; linarith
    rw [ha, hb] at htop hadm ⊢
    have hk : k = 1 / r ^ 2 := by
      apply (eq_div_iff (pow_ne_zero 2 hr.ne')).2
      unfold parabola at htop
      linarith only [htop]
    rw [hk] at hadm ⊢
    obtain ⟨hl, hu⟩ := (centered r hr).1 hadm
    rw [centered_area r hr]
    constructor <;> nlinarith
  · rintro ⟨hl, hu⟩
    let r := 3 * S / 4
    have hr₁ : Real.sqrt 3 ≤ r := by dsimp [r]; linarith
    have hr₂ : r ≤ 3 := by dsimp [r]; linarith
    have hr : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.2 (by norm_num)) hr₁
    refine ⟨1 / r ^ 2, -3 - r, -3 + r, (centered r hr).2 ⟨?_, ?_⟩, ?_⟩
    · nlinarith [sq_le_sq' (by linarith : -r ≤ Real.sqrt 3) hr₁]
    · nlinarith [sq_le_sq' (by linarith : -(3 : ℝ) ≤ r) hr₂]
    · rw [centered_area r hr]
      dsimp [r]
      ring

end TodaiMath.Y2026.Humanities.Problem01
