module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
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
    simp [NyushiMath.inner_eq_fin_two] at h₁
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨by change _ = _; simp, fun Y hY ↦ ?_⟩
    have hY' : Y 1 = Y 0 - 2 := hY
    simp [NyushiMath.inner_eq_fin_two, hY']
    ring

/-- 平面のどの点 X からも，直線 l へ垂線を引くことができる（交点 H が存在する）。 -/
theorem exists_isFoot (X : Plane) : ∃ H, IsFoot X H := by
  exact ⟨_, (isFoot_iff X _).2 rfl⟩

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
  -- l と C の差は (x - 2) - (2x² - x - 2) = 2x(1 - x)
  exact NyushiMath.closure_enclosed_graph_union_graph_of_quadratic
    (u := fun x ↦ 2 * x ^ 2 - x - 2) (v := fun x ↦ x - 2) (by fun_prop) (by fun_prop)
    mem_boundary_iff two_pos zero_lt_one fun x ↦ by ring

/-- (1) 放物線 C と直線 l で囲まれた領域の面積は 1/3。 -/
theorem part1 : (volume region).toReal = 1 / 3 := by
  -- l と C の差は (x - 2) - (2x² - x - 2) = 2(x - 0)(1 - x) なので，1/6公式より 2 · 1³/6
  rw [← NyushiMath.volume_preimage_toLp_fin_two, region_eq,
    NyushiMath.area_between_sub_mul_sub (u := fun x ↦ 2 * x ^ 2 - x - 2) (v := fun x ↦ x - 2)
      zero_le_two zero_le_one (by fun_prop) (by fun_prop) fun x _ ↦ by ring]
  norm_num

/-- 直線 l: x - y - 2 = 0。 -/
theorem l_eq : l = {X : Plane | 1 * X 0 + (-1) * X 1 + (-2) = 0} := by
  ext X
  simp only [l, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- 垂線の長さは点と直線の距離：H が点 X から l へ引いた垂線と l の交点なら，XH は X と l の距離。 -/
theorem dist_eq_infDist {X H : Plane} (hH : IsFoot X H) : dist X H = Metric.infDist X l :=
  (NyushiMath.infDist_eq_dist_of_inner_eq_zero hH.1 hH.2).symm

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
    rw [Q, NyushiMath.vec_dist_fin_two]
    congr 1
    ring
  have h₂ : inner ℝ (X - Q) (!₂[1 / √2, 1 / √2] : Plane) = √2 * h := by
    simp [NyushiMath.inner_eq_fin_two, Q]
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
      simp [NyushiMath.inner_eq_fin_two, P, Q]
      field_simp
      linear_combination (-k ^ 2) * hs, abs_of_nonneg (by positivity)]

/-- 直線 l の向きの単位ベクトル (1/√2, 1/√2, 0)。 -/
local notation "𝐮" => (!₂[1 / √2, 1 / √2, 0] : Space)

/-- 直線 l の向きの単位ベクトル (1/√2, 1/√2, 0) の大きさは 1。 -/
theorem norm_dir : ‖𝐮‖ = 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [NyushiMath.norm_eq_fin_three]
  simp [hs]
  norm_num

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

/-- 回転体は，Q を原点とする l 上の座標が QH = √2k²，l からの距離が PH = √2k(1 - k) 以下
（0 ≤ k ≤ 1）の点全体：領域の点 p を l のまわりに回転した点の l 上の座標と l からの距離は，p から l へ
下ろした垂線の足 H の座標 QH と距離 pH に等しい。H を垂線の足にもつ C 上の点を P(k) とすると
QH = √2k² で，pH ≤ PH = √2k(1 - k)。 -/
theorem solid_eq :
    solid = {q : Space | ∃ x ∈ Set.Icc (0 : ℝ) 1, inner ℝ 𝐮 (q - embed Q) = √2 * x ^ 2 ∧
      dist q (embed Q + inner ℝ 𝐮 (q - embed Q) • 𝐮) ≤ √2 * x * (1 - x)} := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs₀ : 0 < √2 := by positivity
  refine (NyushiMath.rotate_plane_eq (O := Q) (a := 1 / √2) (b := 1 / √2)
    (by rw [div_pow, hs]; norm_num) (fun Y ↦ ?_) _).trans (Set.ext fun q ↦ ?_)
  · change Y 1 = Y 0 - 2 ↔ _
    rw [mul_right_inj' (by positivity)]
    simp only [Q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> intro h <;> linarith
  change (∃ w : ℝ, !₂[Q 0 + inner ℝ 𝐮 (q - embed Q) * (1 / √2) - w * (1 / √2),
      Q 1 + inner ℝ 𝐮 (q - embed Q) * (1 / √2) + w * (1 / √2)] ∈ region ∧
    dist q (embed Q + inner ℝ 𝐮 (q - embed Q) • 𝐮) = |w|) ↔
    ∃ x ∈ Set.Icc (0 : ℝ) 1, inner ℝ 𝐮 (q - embed Q) = √2 * x ^ 2 ∧
      dist q (embed Q + inner ℝ 𝐮 (q - embed Q) • 𝐮) ≤ √2 * x * (1 - x)
  set t := inner ℝ 𝐮 (q - embed Q)
  set d := dist q (embed Q + t • 𝐮)
  -- l 上の座標が t = √2 h，l からの符号つきの距離が w = -√2 v の点は (h + v, h - 2 - v)
  have hmem (h v : ℝ) (ht : t = √2 * h) :
      !₂[Q 0 + t * (1 / √2) - -(√2 * v) * (1 / √2), Q 1 + t * (1 / √2) + -(√2 * v) * (1 / √2)] ∈
        region ↔ (0 ≤ h + v ∧ h + v ≤ 1) ∧ (h + v) ^ 2 ≤ h ∧ 0 ≤ v := by
    have h₀ : Q 0 + t * (1 / √2) - -(√2 * v) * (1 / √2) = h + v := by
      simp only [Q, ht, Matrix.cons_val_zero]
      field_simp
      ring
    have h₁ : Q 1 + t * (1 / √2) + -(√2 * v) * (1 / √2) = h - 2 - v := by
      simp only [Q, ht, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    rw [h₀, h₁, mem_region_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨w, hw, hd⟩
    obtain ⟨h, ht⟩ : ∃ h, t = √2 * h := ⟨t / √2, by field_simp⟩
    obtain ⟨v, rfl⟩ : ∃ v, w = -(√2 * v) := ⟨-w / √2, by field_simp⟩
    obtain ⟨⟨hp₀, hp₁⟩, hph, hv₀⟩ := (hmem h v ht).1 hw
    have hh₀ : 0 ≤ h := (sq_nonneg _).trans hph
    refine ⟨√h, ⟨Real.sqrt_nonneg h, Real.sqrt_le_one.2 (by linarith)⟩, ?_, ?_⟩
    · rw [ht, Real.sq_sqrt hh₀]
    · -- h + v ≤ √h より v ≤ √h - h = √h(1 - √h)
      rw [hd, abs_neg, abs_of_nonneg (by positivity)]
      have hv : v ≤ √h * (1 - √h) := by
        linarith [Real.le_sqrt_of_sq_le hph, Real.mul_self_sqrt hh₀]
      calc √2 * v ≤ √2 * (√h * (1 - √h)) := mul_le_mul_of_nonneg_left hv hs₀.le
        _ = √2 * √h * (1 - √h) := by ring
  · rintro ⟨x, ⟨hx₀, hx₁⟩, ht, hd⟩
    -- 回転する前の点は (x² + v, x² - 2 - v)（v = d/√2 ≤ x(1 - x)）
    obtain ⟨v, hdv⟩ : ∃ v, d = √2 * v := ⟨d / √2, by field_simp⟩
    have hd₀ : 0 ≤ d := dist_nonneg
    have hv₀ : 0 ≤ v := nonneg_of_mul_nonneg_right (hdv ▸ hd₀) hs₀
    have hvx : v ≤ x * (1 - x) := by
      rw [hdv, mul_assoc] at hd
      exact le_of_mul_le_mul_left hd hs₀
    have hxv : x ^ 2 + v ≤ x := by linarith
    refine ⟨-(√2 * v), (hmem _ v ht).2 ⟨⟨by positivity, by linarith⟩, ?_, hv₀⟩, ?_⟩
    · exact pow_le_pow_left₀ (by positivity) hxv 2
    · rw [abs_neg, ← hdv, abs_of_nonneg hd₀]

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
  rw [solid_eq, volume_param]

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
      rw [P, NyushiMath.vec_dist_fin_two]
      congr 1
      ring
    rw [h, Real.sqrt_mul zero_le_two, Real.sqrt_sq (mul_nonneg hk₀ (by linarith))]
    ring
  · -- QH² = (k²)² + (k²)² = 2(k²)²
    have h : dist Q !₂[k ^ 2, k ^ 2 - 2] = √(2 * (k ^ 2) ^ 2) := by
      rw [Q, NyushiMath.vec_dist_fin_two]
      congr 1
      ring
    rw [h, Real.sqrt_mul zero_le_two, Real.sqrt_sq (sq_nonneg k)]

end Alt.FootCoordinates

namespace Alt.Umbrella

/-- 傘型分割の公式（傾き 45° の軸）：0 ≤ x ≤ 1 での縦の差 L(x) が L(0) = L(1) = 0 をみたすとき，
PH = L/√2，QH = √2x - L/√2 とおくと，π∫PH² d(QH) = π cos 45° ∫_0^1 L² dx。
d(QH) = (√2 - L'/√2)dx のうち L' の項は，∫L²L' dx = [L³/3] = 0 となって消える。 -/
theorem integral_umbrella {L L' : ℝ → ℝ} (hL : ∀ x, HasDerivAt L (L' x) x) (hL' : Continuous L')
    (h₀ : L 0 = 0) (h₁ : L 1 = 0) :
    π * ∫ x in 0..1, (L x / √2) ^ 2 * (√2 - L' x / √2) =
      π * (1 / √2) * ∫ x in 0..1, L x ^ 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hc : Continuous L := continuous_iff_continuousAt.2 fun x ↦ (hL x).continuousAt
  have hzero : ∫ x in 0..1, L x ^ 2 * L' x = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun x ↦ L x ^ 3 / 3) (f' := fun x ↦ L x ^ 2 * L' x)
      (fun x _ ↦ (((hL x).fun_pow 3).div_const 3).congr_deriv (by norm_num; ring))
      ((by fun_prop : Continuous fun x ↦ L x ^ 2 * L' x).intervalIntegrable _ _)
    rw [h, h₀, h₁]
    ring
  have he (x : ℝ) : (L x / √2) ^ 2 * (√2 - L' x / √2) =
      1 / √2 * L x ^ 2 - 1 / (2 * √2) * (L x ^ 2 * L' x) := by
    rw [div_pow, hs]
    field_simp
    linear_combination L x ^ 2 * hs
  simp only [he]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x ↦ 1 / √2 * L x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦
        1 / (2 * √2) * (L x ^ 2 * L' x)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hzero]
  ring

/-- 回転体の体積は，縦の差 L(x) = (x - 2) - (2x² - x - 2) = 2x(1 - x) を用いて
π cos 45° ∫_0^1 L(x)² dx と表せる。 -/
theorem volume_eq_integral :
    (volume solid).toReal = π * (1 / √2) * ∫ x in 0..1, (2 * x * (1 - x)) ^ 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs₀ : 0 < √2 := by positivity
  -- PH = L/√2，QH = √2x - L/√2
  have hφ (x : ℝ) : √2 * x ^ 2 = √2 * x - 2 * x * (1 - x) / √2 := by
    field_simp
    linear_combination (x ^ 2 - x) * hs
  have hr (x : ℝ) : √2 * x * (1 - x) = 2 * x * (1 - x) / √2 := by
    field_simp
    linear_combination (x * (1 - x)) * hs
  have hL (x : ℝ) : HasDerivAt (fun x : ℝ ↦ 2 * x * (1 - x)) (2 - 4 * x) x :=
    (((hasDerivAt_id' x).const_mul 2).fun_mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv
      (by ring)
  have h := NyushiMath.volume_solid_of_revolution_axis_param (O := embed Q) norm_dir
    (φ := fun x ↦ √2 * x ^ 2) (φ' := fun x ↦ √2 - (2 - 4 * x) / √2)
    (r := fun x ↦ √2 * x * (1 - x)) zero_le_one (by fun_prop)
    (fun x _ ↦ by
      simp only [hφ]
      exact (((hasDerivAt_id' x).const_mul √2).fun_sub ((hL x).div_const √2)).congr_deriv
        (by ring))
    (by fun_prop) strictMonoOn_QH
    (by fun_prop) (fun x hx ↦ mul_nonneg (mul_nonneg hs₀.le hx.1) (by linarith [hx.2]))
  beta_reduce at h
  rw [solid_eq, h, ← integral_umbrella hL (by fun_prop) (by norm_num) (by norm_num)]
  simp only [hr]

/-- (3) 別解（傘型分割）：放物線 C と直線 l で囲まれた領域を l のまわりに一回転させてできる立体の
体積は √2 π / 15。 -/
theorem part3 : (volume solid).toReal = √2 * π / 15 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  -- ∫_0^1 {2x(1 - x)}² dx = 4∫_0^1 x²(1 - x)² dx = 4/30（ベータ積分の公式）
  have he : (fun x : ℝ ↦ (2 * x * (1 - x)) ^ 2) = fun x ↦ 4 * ((x - 0) ^ 2 * (1 - x) ^ 2) := by
    funext x
    ring
  rw [volume_eq_integral, he, intervalIntegral.integral_const_mul,
    NyushiMath.integral_sub_pow_mul_sub_pow]
  norm_num [Nat.factorial]
  field_simp
  linear_combination (-1) * hs

end Alt.Umbrella

end NyushiMath.Kyushu.Y2026.LateScience.Problem04
