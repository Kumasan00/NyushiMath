module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 九州大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem04

open MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 放物線 C: y = 2x² - x - 2。 -/
def C : Set Plane := {p | p 1 = 2 * p 0 ^ 2 - p 0 - 2}

/-- 直線 l: y = x - 2。 -/
def l : Set Plane := {p | p 1 = p 0 - 2}

/-- 放物線 C と直線 l で囲まれた領域：C 上にも l 上にもない点のうち，C と l を横切らずに
行ける範囲（C と l の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた領域は境界を含む）。 -/
def region : Set Plane :=
  closure {p | p ∉ C ∪ l ∧ Bornology.IsBounded (connectedComponentIn (C ∪ l)ᶜ p)}

/-- C 上の点 P(k, 2k² - k - 2)。 -/
noncomputable def P (k : ℝ) : Plane := !₂[k, 2 * k ^ 2 - k - 2]

/-- 点 Q(0, -2)。 -/
noncomputable def Q : Plane := !₂[0, -2]

/-- H は点 X から直線 l へ引いた垂線と l の交点：H は l 上にあり，XH ⊥ l
（l 上のどの点 Y についても XH→ · HY→ = 0）。 -/
def IsFoot (X H : Plane) : Prop := H ∈ l ∧ ∀ Y ∈ l, inner ℝ (X - H) (Y - H) = 0

/-- 座標平面を座標空間の xy 平面とみなす埋め込み (x, y) ↦ (x, y, 0)。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- 領域を直線 l のまわりに一回転させてできる立体：領域の点 p から l へ引いた垂線と l の交点を
H とし，p を l のまわりに角 θ だけ回転した点 H + cos θ · HP→ + sin θ · |HP| (0, 0, 1)
（(0, 0, 1) は平面に垂直な単位ベクトル）全体。 -/
def solid : Set Space :=
  {q | ∃ p ∈ region, ∃ H, IsFoot p H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed p - embed H) + (sin θ * dist p H) • !₂[0, 0, 1]}

/-- 点 X から直線 l へ引いた垂線と l の交点は H(h, h - 2)（h = (X₀ + X₁ + 2)/2）。 -/
theorem isFoot_iff (X H : Plane) :
    IsFoot X H ↔ H = !₂[(X 0 + X 1 + 2) / 2, (X 0 + X 1 + 2) / 2 - 2] := by
  constructor
  · rintro ⟨hH, h⟩
    have hH' : H 1 = H 0 - 2 := hH
    -- l 上の点 H + (1, 1) をとると，(X - H)·(1, 1) = 0
    have hY : H + !₂[1, 1] ∈ l := by
      change (H + !₂[1, 1] : Plane) 1 = (H + !₂[1, 1] : Plane) 0 - 2
      simp [hH']
      ring
    have h₁ := h _ hY
    simp [PiLp.inner_apply, Fin.sum_univ_two] at h₁
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨by change _ = _; simp, fun Y hY ↦ ?_⟩
    have hY' : Y 1 = Y 0 - 2 := hY
    simp [PiLp.inner_apply, Fin.sum_univ_two, hY']
    ring

/-- 平面のどの点 X からも，直線 l へ垂線を引くことができる（交点 H が存在する）。 -/
theorem exists_isFoot (X : Plane) : ∃ H, IsFoot X H := by
  exact ⟨_, (isFoot_iff X _).2 rfl⟩

/-- 放物線 C と直線 l の交点の x 座標は 0，1 で，0 < x < 1 では C は l より下にある：
(x - 2) - (2x² - x - 2) = -2x(x - 1) > 0。 -/
theorem parabola_lt_line {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 2 * x ^ 2 - x - 2 < x - 2 := by
  nlinarith [hx.1, hx.2]

/-- 平面の点 (x, y) を `ℝ × ℝ` の元とみなすと，C 上または l 上にあることは
y = 2x² - x - 2 または y = x - 2。 -/
theorem mem_boundary_iff (q : ℝ × ℝ) :
    q ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' (C ∪ l) ↔
      q.2 = 2 * q.1 ^ 2 - q.1 - 2 ∨ q.2 = q.1 - 2 := by
  simp [C, l]

/-- 領域（平面の点 (x, y) を `ℝ × ℝ` の元とみなす）は 0 ≤ x ≤ 1 で 2x² - x - 2 ≤ y ≤ x - 2 の
部分。 -/
theorem region_eq : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region =
    {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc (2 * p.1 ^ 2 - p.1 - 2) (p.1 - 2)} := by
  rw [region, NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  refine NyushiMath.closure_enclosed_eq_between (u := fun x ↦ 2 * x ^ 2 - x - 2)
    (v := fun x ↦ x - 2) (by fun_prop) (by fun_prop) zero_lt_one
    (fun x hx ↦ parabola_lt_line hx) ?_ ?_ ?_
  · -- 領域は C とも l とも交わらない
    rintro ⟨x, y⟩ ⟨-, h₁, h₂⟩ hq
    rcases (mem_boundary_iff _).1 hq with hq | hq
    · exact h₁.ne' hq
    · exact h₂.ne hq
  · -- 境界を含めた部分のうち，C 上にも l 上にもない点は領域に入る（x = 0，1 では C と l は交わる）
    rintro ⟨x, y⟩ ⟨hx₀, hx₁⟩ ⟨h₁, h₂⟩ hq
    rw [Set.mem_compl_iff, mem_boundary_iff, not_or] at hq
    obtain ⟨hC, hl⟩ := hq
    dsimp only at hx₀ hx₁ h₁ h₂ hC hl
    have h₁' : 2 * x ^ 2 - x - 2 < y := lt_of_le_of_ne h₁ (Ne.symm hC)
    have h₂' : y < x - 2 := lt_of_le_of_ne h₂ hl
    refine ⟨⟨lt_of_le_of_ne hx₀ ?_, lt_of_le_of_ne hx₁ ?_⟩, h₁', h₂'⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  · -- 領域の外の点を含む連結成分は有界でない
    rintro ⟨x, y⟩ hpS hR
    rw [mem_boundary_iff, not_or] at hpS
    obtain ⟨hC, hl⟩ := hpS
    dsimp only at hC hl
    rcases lt_or_gt_of_ne hC with hC | hC <;> rcases lt_or_gt_of_ne hl with hl | hl
    · -- C より下かつ l より下：下向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun t ht hq ↦ ?_)
      rcases (mem_boundary_iff _).1 hq with hq | hq
      · dsimp only at hq
        linarith
      · dsimp only at hq
        linarith
    · -- C より下で l より上：x < 0 または 1 < x で，l に平行な半直線
      have hx : x < 0 ∨ 1 < x := by
        by_contra h
        push Not at h
        nlinarith [h.1, h.2]
      rcases hx with hx | hx
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, -1)) (by simp)
          (fun t ht hq ↦ ?_)
        rcases (mem_boundary_iff _).1 hq with hq | hq
        · dsimp only at hq
          nlinarith [mul_nonneg ht (by linarith : 0 ≤ t - 2 * x + 1)]
        · dsimp only at hq
          linarith
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 1)) (by simp)
          (fun t ht hq ↦ ?_)
        rcases (mem_boundary_iff _).1 hq with hq | hq
        · dsimp only at hq
          nlinarith [mul_nonneg ht (by linarith : 0 ≤ t + 2 * x - 1)]
        · dsimp only at hq
          linarith
    · -- C より上で l より下：0 < x < 1 で，領域に入る
      exact absurd ⟨⟨by nlinarith, by nlinarith⟩, hC, hl⟩ hR
    · -- C より上かつ l より上：上向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun t ht hq ↦ ?_)
      rcases (mem_boundary_iff _).1 hq with hq | hq
      · dsimp only at hq
        linarith
      · dsimp only at hq
        linarith

/-- (1) 放物線 C と直線 l で囲まれた領域の面積は 1/3。 -/
theorem part1 : (volume region).toReal = 1 / 3 := by
  rw [← NyushiMath.volume_preimage_toLp_fin_two, region_eq,
    NyushiMath.area_between (f := fun x ↦ 2 * x ^ 2 - x - 2) (g := fun x ↦ x - 2) (by fun_prop)
      (by fun_prop) zero_le_one (by fun_prop : Continuous _).integrableOn_Icc
      (by fun_prop : Continuous _).integrableOn_Icc fun x hx ↦ by nlinarith [hx.1, hx.2]]
  -- ∫_0^1 {(x - 2) - (2x² - x - 2)} dx = -2∫_0^1 (x - 0)(x - 1) dx（1/6公式）
  have h : (fun x : ℝ ↦ x - 2 - (2 * x ^ 2 - x - 2)) = fun x ↦ -2 * ((x - 0) * (x - 1)) := by
    funext x
    ring
  rw [h, intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub]
  norm_num

/-- 直線 l: x - y - 2 = 0。 -/
theorem l_eq : l = {X : Plane | 1 * X 0 + (-1) * X 1 + (-2) = 0} := by
  ext X
  simp only [l, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- 垂線の長さは点と直線の距離：H が点 X から l へ引いた垂線と l の交点なら，XH は X と l の距離
（l 上の点 Y について XY² = XH² + HY² ≥ XH²）。 -/
theorem dist_eq_infDist {X H : Plane} (hH : IsFoot X H) : dist X H = Metric.infDist X l := by
  refine le_antisymm ((Metric.le_infDist ⟨H, hH.1⟩).2 fun Y hY ↦ ?_)
    (Metric.infDist_le_dist_of_mem hH.1)
  have h : dist X Y ^ 2 = dist X H ^ 2 + dist H Y ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show X - Y = (X - H) - (Y - H) by abel,
      norm_sub_sq_real, hH.2 Y hY, ← norm_neg (H - Y), neg_sub]
    ring
  nlinarith [dist_nonneg (x := X) (y := Y), dist_nonneg (x := X) (y := H), sq_nonneg (dist H Y)]

/-- QH は QX→ の l 方向（単位ベクトル (1/√2, 1/√2)）への正射影の長さ：H が点 X から l へ引いた
垂線と l の交点なら，QH = |QX→·(1/√2, 1/√2)|。 -/
theorem dist_Q_foot {X H : Plane} (hH : IsFoot X H) :
    dist Q H = |inner ℝ (X - Q) (!₂[1 / √2, 1 / √2] : Plane)| := by
  rw [isFoot_iff] at hH
  subst hH
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs₀ : 0 < √2 := by positivity
  set h := (X 0 + X 1 + 2) / 2
  -- QH = √(h² + h²) = √2|h|，QX→·(1/√2, 1/√2) = (X₀ + X₁ + 2)/√2 = √2h
  have h₁ : dist Q !₂[h, h - 2] = √(2 * h ^ 2) := by
    rw [EuclideanSpace.dist_eq]
    congr 1
    simp [Q, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    ring
  have h₂ : inner ℝ (X - Q) (!₂[1 / √2, 1 / √2] : Plane) = √2 * h := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, Q]
    field_simp
    linear_combination (-h) * hs
  rw [h₁, h₂, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hs₀]

/-- (2) 0 ≤ k ≤ 1 のとき，PH = √2 k(1 - k)，QH = √2 k²。 -/
theorem part2 (k : ℝ) (hk : k ∈ Set.Icc 0 1) (H : Plane) (hH : IsFoot (P k) H) :
    dist (P k) H = √2 * k * (1 - k) ∧ dist Q H = √2 * k ^ 2 := by
  obtain ⟨hk₀, hk₁⟩ := hk
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs₀ : 0 < √2 := by positivity
  constructor
  · -- 点と直線の距離の公式：PH = |k - (2k² - k - 2) - 2|/√2 = 2k(1 - k)/√2
    rw [dist_eq_infDist hH, l_eq, NyushiMath.infDist_line _ (Or.inl one_ne_zero),
      show 1 * P k 0 + -1 * P k 1 + -2 = 2 * (k * (1 - k)) by simp [P]; ring,
      abs_of_nonneg (by nlinarith), show (1 : ℝ) ^ 2 + (-1) ^ 2 = 2 by norm_num]
    field_simp
    linear_combination (-(k * (1 - k))) * hs
  · -- QP→ の l 方向への正射影：QP→·(1/√2, 1/√2) = (k + 2k² - k)/√2 = √2k² ≥ 0
    rw [dist_Q_foot hH, show inner ℝ (P k - Q) (!₂[1 / √2, 1 / √2] : Plane) = √2 * k ^ 2 by
      simp [PiLp.inner_apply, Fin.sum_univ_two, P, Q]
      field_simp
      linear_combination (-k ^ 2) * hs, abs_of_nonneg (by positivity)]

/-- 直線 l の向きの単位ベクトル (1/√2, 1/√2, 0)。 -/
local notation "𝐮" => (!₂[1 / √2, 1 / √2, 0] : Space)

/-- 直線 l の向きの単位ベクトル (1/√2, 1/√2, 0) の大きさは 1。 -/
theorem norm_dir : ‖𝐮‖ = 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [hs]
  norm_num

/-- 座標空間の点 q から l へ下ろした垂線の足の，Q を原点とする l 上の座標は (q₀ + q₁ + 2)/√2。 -/
theorem inner_dir (q : Space) : inner ℝ 𝐮 (q - embed Q) = (q 0 + q 1 + 2) / √2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, embed, Q]
  ring

/-- 座標空間の点 q と，Q を原点とする l 上の座標が t の点との距離の2乗。 -/
theorem dist_axis_sq (q : Space) (t : ℝ) :
    dist q (embed Q + t • 𝐮) ^ 2 =
      (q 0 - t / √2) ^ 2 + (q 1 + 2 - t / √2) ^ 2 + q 2 ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [embed, Q, Real.dist_eq, sq_abs]
  ring

/-- 領域は 0 ≤ x ≤ 1 で 2x² - x - 2 ≤ y ≤ x - 2 の部分（`region_eq` を平面の点で書いたもの）。 -/
theorem mem_region_iff (p : Plane) :
    p ∈ region ↔ (0 ≤ p 0 ∧ p 0 ≤ 1) ∧ 2 * p 0 ^ 2 - p 0 - 2 ≤ p 1 ∧ p 1 ≤ p 0 - 2 := by
  have h : (p 0, p 1) ∈ (fun q : ℝ × ℝ ↦ (!₂[q.1, q.2] : Plane)) ⁻¹' region ↔
      (p 0, p 1) ∈ {q : ℝ × ℝ | q.1 ∈ Set.Icc 0 1 ∧
        q.2 ∈ Set.Icc (2 * q.1 ^ 2 - q.1 - 2) (q.1 - 2)} := by
    rw [region_eq]
  have hp : (!₂[p 0, p 1] : Plane) = p := by
    ext i
    fin_cases i <;> rfl
  simp only [Set.mem_preimage, hp] at h
  rw [h]
  rfl

/-- 回転体の点は，Q を原点とする l 上の座標が QH = √2k²，l からの距離が PH = √2k(1 - k) 以下
（0 ≤ k ≤ 1）の点：領域の点 p を l のまわりに回転した点の l 上の座標と l からの距離は，p から l へ
下ろした垂線の足 H の座標 QH と距離 pH に等しい。H を垂線の足にもつ C 上の点を P(k) とすると
QH = √2k² で，pH ≤ PH = √2k(1 - k)。 -/
theorem solid_subset :
    solid ⊆ {q : Space | ∃ x ∈ Set.Icc (0 : ℝ) 1, inner ℝ 𝐮 (q - embed Q) = √2 * x ^ 2 ∧
          dist q (embed Q + inner ℝ 𝐮 (q - embed Q) • 𝐮) ≤ √2 * x * (1 - x)} := by
  rintro q ⟨p, hp, H, hH, θ, hq⟩
  rw [mem_region_iff] at hp
  obtain ⟨⟨hp₀, hp₁⟩, hC, hl⟩ := hp
  rw [isFoot_iff] at hH
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs₀ : 0 < √2 := by positivity
  -- H = (h, h - 2)，pH = √2 v とおく（h = (p₀ + p₁ + 2)/2，v = (p₀ - p₁ - 2)/2）
  set h := (p 0 + p 1 + 2) / 2 with hh
  set v := (p 0 - p 1 - 2) / 2 with hv
  have hv₀ : 0 ≤ v := by linarith
  -- p は C 上か C より上にあるので p₀² ≤ h
  have hph : p 0 ^ 2 ≤ h := by linarith
  have hh₀ : 0 ≤ h := by nlinarith
  have hpH : dist p H = √2 * v := by
    refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [hH, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs, mul_pow, hs]
    ring
  rw [hpH, hH] at hq
  -- 回転した点 q の座標は (h + v cos θ, h - 2 - v cos θ, √2 v sin θ)
  have hq₀ : q 0 = h + v * cos θ := by
    rw [hq]
    simp [embed]
    ring
  have hq₁ : q 1 = h - 2 - v * cos θ := by
    rw [hq]
    simp [embed]
    ring
  have hq₂ : q 2 = √2 * v * sin θ := by
    rw [hq]
    simp [embed]
    ring
  -- q の l 上の座標は √2 h
  have ht : inner ℝ 𝐮 (q - embed Q) = √2 * h := by
    rw [inner_dir, hq₀, hq₁]
    field_simp
    linear_combination (-h) * hs
  -- q と l の距離は √2 v
  have hd : dist q (embed Q + (√2 * h) • 𝐮) = √2 * v := by
    refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [dist_axis_sq, hq₀, hq₁, hq₂, show √2 * h / √2 = h by field_simp]
    linear_combination (v ^ 2 * (sin θ ^ 2 - 1)) * hs + 2 * v ^ 2 * sin_sq_add_cos_sq θ
  refine ⟨√h, ⟨Real.sqrt_nonneg h, Real.sqrt_le_one.2 (by linarith)⟩, ?_, ?_⟩
  · rw [ht, Real.sq_sqrt hh₀]
  · -- p₀ = h + v ≤ √h より v ≤ √h - h = √h(1 - √h)
    rw [ht, hd]
    have hk : p 0 ≤ √h := Real.le_sqrt_of_sq_le hph
    have hv' : v ≤ √h * (1 - √h) := by
      have := Real.sq_sqrt hh₀
      nlinarith
    calc √2 * v ≤ √2 * (√h * (1 - √h)) := mul_le_mul_of_nonneg_left hv' hs₀.le
      _ = √2 * √h * (1 - √h) := by ring

/-- l 上の座標が QH = √2k²，l からの距離が PH = √2k(1 - k) 以下（0 ≤ k ≤ 1）の点は，
回転体の点。 -/
theorem subset_solid :
    {q : Space | ∃ x ∈ Set.Icc (0 : ℝ) 1, inner ℝ 𝐮 (q - embed Q) = √2 * x ^ 2 ∧
        dist q (embed Q + inner ℝ 𝐮 (q - embed Q) • 𝐮) ≤ √2 * x * (1 - x)} ⊆ solid := by
  rintro q ⟨x, ⟨hx₀, hx₁⟩, ht, hd⟩
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs₀ : 0 < √2 := by positivity
  set t := inner ℝ 𝐮 (q - embed Q) with ht_def
  set d := dist q (embed Q + t • 𝐮) with hd_def
  have hd₀ : 0 ≤ d := dist_nonneg
  -- q₀ + q₁ + 2 = 2x²，q と l の距離 d について d² = 2(q₀ - x²)² + q₂²
  have hsum : q 0 + q 1 + 2 = 2 * x ^ 2 := by
    rw [ht_def, inner_dir] at ht
    field_simp at ht
    linear_combination ht + x ^ 2 * hs
  have hd2 : d ^ 2 = (√2 * (q 0 - x ^ 2)) ^ 2 + q 2 ^ 2 := by
    rw [hd_def, dist_axis_sq, ht, show √2 * x ^ 2 / √2 = x ^ 2 by field_simp]
    linear_combination (-(q 0 - x ^ 2) ^ 2) * hs + (q 1 + 2 - q 0) * hsum
  -- (√2(q₀ - x²), q₂) = (d cos θ, d sin θ) となる θ をとる
  obtain ⟨θ, hθ₁, hθ₂⟩ := NyushiMath.exists_polar hd2.symm
  -- 回転する前の点 p = (x² + d/√2, x² - 2 - d/√2)，垂線の足 H = (x², x² - 2)
  set w := d / √2 with hw
  have hw₀ : 0 ≤ w := by positivity
  have hdw : d = √2 * w := by
    rw [hw]
    field_simp
  have hwx : w ≤ x * (1 - x) := by
    rw [hdw, mul_assoc] at hd
    exact le_of_mul_le_mul_left hd hs₀
  have hxw : x ^ 2 + w ≤ x := by linarith
  refine ⟨!₂[x ^ 2 + w, x ^ 2 - 2 - w], ?_, !₂[x ^ 2, x ^ 2 - 2], ?_, θ, ?_⟩
  · rw [mem_region_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨⟨by positivity, by linarith⟩, ?_, by linarith⟩
    nlinarith [pow_le_pow_left₀ (by positivity) hxw 2]
  · rw [isFoot_iff]
    ext i
    fin_cases i <;> simp <;> ring
  · have hpH : dist (!₂[x ^ 2 + w, x ^ 2 - 2 - w] : Plane) !₂[x ^ 2, x ^ 2 - 2] = d := by
      refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, hdw]
      simp [sq_abs, mul_pow, hs]
      ring
    rw [hpH]
    have h₁ : q 0 - x ^ 2 = cos θ * w :=
      mul_left_cancel₀ hs₀.ne' (by rw [hθ₁, hdw]; ring)
    ext i
    fin_cases i
    · simp [embed]
      linarith
    · simp [embed]
      linarith
    · simp only [embed, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, Matrix.cons_val, mul_one]
      rw [hθ₂]
      ring

/-- QH = √2k² は 0 ≤ k ≤ 1 で狭義単調増加。 -/
theorem strictMonoOn_QH : StrictMonoOn (fun x : ℝ ↦ √2 * x ^ 2) (Set.Icc 0 1) :=
  fun _ ha _ _ hab ↦ mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha.1 two_ne_zero) (by positivity)

/-- 斜回転体の公式：Q を原点とする l 上の座標が QH = √2k²，l からの距離が PH = √2k(1 - k) 以下
（0 ≤ k ≤ 1）の点全体の体積は π∫_0^1 PH² (dQH/dk) dk = π∫_0^1 {√2k(1 - k)}² · 2√2k dk = √2π/15。 -/
theorem volume_param :
    (volume {q : Space | ∃ x ∈ Set.Icc (0 : ℝ) 1, inner ℝ 𝐮 (q - embed Q) = √2 * x ^ 2 ∧
          dist q (embed Q + inner ℝ 𝐮 (q - embed Q) • 𝐮) ≤ √2 * x * (1 - x)}).toReal =
      √2 * π / 15 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs₀ : 0 < √2 := by positivity
  have h := NyushiMath.volume_solid_of_revolution_axis_param (O := embed Q) norm_dir
    (φ := fun x ↦ √2 * x ^ 2) (φ' := fun x ↦ √2 * (2 * x)) (r := fun x ↦ √2 * x * (1 - x))
    zero_le_one (by fun_prop) (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).const_mul √2)
    (by fun_prop) strictMonoOn_QH
    (by fun_prop) (fun x hx ↦ mul_nonneg (mul_nonneg hs₀.le hx.1) (by linarith [hx.2]))
  beta_reduce at h
  rw [h]
  -- {√2k(1 - k)}² · 2√2k = 4√2 · k³(1 - k)²（ベータ積分の公式）
  have he : (fun x : ℝ ↦ (√2 * x * (1 - x)) ^ 2 * (√2 * (2 * x))) =
      fun x ↦ 4 * √2 * ((x - 0) ^ 3 * (1 - x) ^ 2) := by
    funext x
    rw [mul_pow, mul_pow, hs]
    ring
  rw [he, intervalIntegral.integral_const_mul, NyushiMath.integral_sub_pow_mul_sub_pow]
  norm_num [Nat.factorial]
  ring

/-- (3) 放物線 C と直線 l で囲まれた領域を l のまわりに一回転させてできる立体の体積は
√2 π / 15。 -/
theorem part3 : (volume solid).toReal = √2 * π / 15 := by
  rw [solid_subset.antisymm subset_solid, volume_param]

namespace Alt.FootCoordinates

/-- 放物線 C 上の点 P(k, 2k² - k - 2) から l へ引いた垂線と l の交点は H(k², k² - 2)。 -/
theorem foot_P {k : ℝ} {H : Plane} (hH : IsFoot (P k) H) : H = !₂[k ^ 2, k ^ 2 - 2] := by
  rw [isFoot_iff] at hH
  rw [hH]
  ext i
  fin_cases i <;> simp [P] <;> ring

/-- (2) 別解（垂線の足の座標）：0 ≤ k ≤ 1 のとき，PH = √2 k(1 - k)，QH = √2 k²。 -/
theorem part2 (k : ℝ) (hk : k ∈ Set.Icc 0 1) (H : Plane) (hH : IsFoot (P k) H) :
    dist (P k) H = √2 * k * (1 - k) ∧ dist Q H = √2 * k ^ 2 := by
  obtain ⟨hk₀, hk₁⟩ := hk
  rw [foot_P hH]
  constructor
  · -- PH² = (k - k²)² + (k - k²)² = 2{k(1 - k)}²
    have h : dist (P k) !₂[k ^ 2, k ^ 2 - 2] = √(2 * (k * (1 - k)) ^ 2) := by
      rw [EuclideanSpace.dist_eq]
      congr 1
      simp [P, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      ring
    rw [h, Real.sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg hk₀ (by linarith))]
    ring
  · -- QH² = (k²)² + (k²)² = 2(k²)²
    have h : dist Q !₂[k ^ 2, k ^ 2 - 2] = √(2 * (k ^ 2) ^ 2) := by
      rw [EuclideanSpace.dist_eq]
      congr 1
      simp [Q, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      ring
    rw [h, Real.sqrt_mul zero_le_two, Real.sqrt_sq (sq_nonneg k)]

end Alt.FootCoordinates

end NyushiMath.Kyushu.Y2026.LateScience.Problem04
