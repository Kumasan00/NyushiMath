module

public import Mathlib
import NyushiMath.Lib.InverseFunction
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Volume

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem04

open MeasureTheory Set Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ベクトル v を反時計回りに角 φ だけ回転したベクトル（φ < 0 なら時計回りに |φ| だけ回転）。 -/
noncomputable def rotate (φ : ℝ) (v : Plane) : Plane :=
  !₂[v 0 * cos φ - v 1 * sin φ, v 0 * sin φ + v 1 * cos φ]

/-- D が最初の位置から角 θ だけ回転したときの中心 C(θ, 1)（最初は (0, 1)）。 -/
def C (θ : ℝ) : Plane := !₂[θ, 1]

/-- 最初に X の位置にある D 上の点の，D が角 θ だけ回転したときの位置：D は x 軸の上側を正の方向へ
転がるので時計回りに回転し，中心からその点へのベクトルは，最初のベクトルを時計回りに角 θ だけ
（反時計回りに -θ だけ）回転したものになる。 -/
noncomputable def roll (θ : ℝ) (X : Plane) : Plane := C θ + rotate (-θ) (X - C 0)

/-- D が角 θ だけ回転したときの定点 P の位置。P は最初 (0, 1 - a) にある。 -/
noncomputable def P (a θ : ℝ) : Plane := roll θ !₂[0, 1 - a]

/-- 曲線 F：D が1回転する（0 ≤ θ ≤ 2π）間に P が描く曲線。 -/
noncomputable def F (a : ℝ) : Set Plane := P a '' Icc 0 (2 * π)

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- 直線 x = c。 -/
def vertical (c : ℝ) : Set Plane := {X | X 0 = c}

/-- (3) の境界：曲線 F，x 軸，直線 x = 0，直線 x = 2π の和集合。 -/
noncomputable def boundary (a : ℝ) : Set Plane := F a ∪ xAxis ∪ vertical 0 ∪ vertical (2 * π)

/-- F と x 軸，直線 x = 0，x = 2π で囲まれる図形：境界（F，x 軸，2直線）上にない点のうち，境界を
横切らずに行ける範囲（境界の補集合の連結成分）が有界であるもの全体の閉包（囲まれる図形は境界を
含む）。 -/
def region (a : ℝ) : Set Plane :=
  closure {X | X ∉ boundary a ∧ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ X)}

/-- 囲まれる図形を x 軸の周りに1回転させてできる立体：図形の点 (x, y) を x 軸の周りに角 φ だけ
回転した点 (x, y cos φ, y sin φ) 全体。 -/
def solid (a : ℝ) : Set Space :=
  {q | ∃ X ∈ region a, ∃ φ : ℝ, q = !₂[X 0, X 1 * cos φ, X 1 * sin φ]}

/-- `roll` は滑らない回転になっている：D の周上で最初の接点 (0, 0) から反時計回りに弧の長さ θ だけ
進んだ点 (sin θ, 1 - cos θ) は，D が角 θ だけ回転したとき x 軸との接点 (θ, 0) に来る
（転がった弧の長さと接点の進んだ距離が等しい）。 -/
theorem roll_contact (θ : ℝ) : roll θ !₂[sin θ, 1 - cos θ] = !₂[θ, 0] := by
  ext i
  fin_cases i
  · simp [roll, rotate, C]
    ring
  · simp [roll, rotate, C]
    linear_combination -sin_sq_add_cos_sq θ

/-- (1) D が最初の位置から角 θ だけ回転したときの点 P の座標 (x, y) は
x = θ - a sin θ，y = 1 - a cos θ。 -/
theorem part1 {a θ : ℝ} (_ha₀ : 0 < a) (_ha₁ : a < 1) (_hθ : θ ∈ Icc 0 (2 * π)) :
    P a θ = !₂[θ - a * sin θ, 1 - a * cos θ] := by
  ext i
  fin_cases i
  · simp [P, roll, rotate, C]
    ring
  · simp [P, roll, rotate, C]
    ring

/-- a cos θ < 1（0 < a < 1）。よって dx/dθ = 1 - a cos θ > 0，y = 1 - a cos θ > 0。 -/
theorem one_sub_pos {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (θ : ℝ) : 0 < 1 - a * cos θ := by
  nlinarith [cos_le_one θ]

/-- x = θ - a sin θ の微分：dx/dθ = 1 - a cos θ。 -/
theorem hasDerivAt_x (a θ : ℝ) : HasDerivAt (fun θ ↦ θ - a * sin θ) (1 - a * cos θ) θ :=
  (hasDerivAt_id' θ).sub ((hasDerivAt_sin θ).const_mul a)

/-- dx/dθ > 0 だから，x = θ - a sin θ は θ の狭義単調増加な関数。 -/
theorem strictMono_x {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) : StrictMono fun θ ↦ θ - a * sin θ :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_x a) (one_sub_pos ha₀ ha₁)

/-- x = θ - a sin θ はすべての実数値をとる（連続で，x ≥ θ - a，x ≤ θ + a）。 -/
theorem surjective_x {a : ℝ} (ha₀ : 0 < a) : Function.Surjective fun θ ↦ θ - a * sin θ := by
  refine Continuous.surjective (by fun_prop) ?_ ?_
  · refine Filter.tendsto_atTop_mono (fun θ ↦ ?_)
      (Filter.tendsto_atTop_add_const_right _ (-a) Filter.tendsto_id)
    dsimp only [id]
    nlinarith [sin_le_one θ]
  · refine Filter.tendsto_atBot_mono (fun θ ↦ ?_)
      (Filter.tendsto_atBot_add_const_right _ a Filter.tendsto_id)
    dsimp only [id]
    nlinarith [neg_one_le_sin θ]

/-- θ を x の関数とみた θ = g(x)（x = θ - a sin θ の逆関数）があり，g は狭義単調増加で，
g'(x) = 1/(1 - a cos g(x))。 -/
theorem exists_inverse_x {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∃ g : ℝ → ℝ, (∀ θ, g (θ - a * sin θ) = θ) ∧ (∀ x, g x - a * sin (g x) = x) ∧
      StrictMono g ∧ ∀ x, HasDerivAt g (1 - a * cos (g x))⁻¹ x := by
  have hmono := strictMono_x ha₀ ha₁
  obtain ⟨g, hg⟩ := (surjective_x ha₀).hasRightInverse
  have hg' (θ : ℝ) : g (θ - a * sin θ) = θ := hmono.injective (hg _)
  refine ⟨g, hg', hg, fun x y hxy ↦ hmono.lt_iff_lt.1 ?_, fun x ↦ ?_⟩
  · exact (hg x).trans_lt (hxy.trans_eq (hg y).symm)
  · refine NyushiMath.hasDerivAt_inverse ordConnected_univ
      (fun θ _ ↦ (hasDerivAt_x a θ).continuousAt.continuousWithinAt)
      (.inl (hmono.strictMonoOn _)) (fun θ _ ↦ hg' θ) ?_ (hasDerivAt_x a (g x))
      (one_sub_pos ha₀ ha₁ _).ne'
    rw [image_univ, (surjective_x ha₀).range_eq]
    exact Filter.univ_mem

/-- (2) F は 0 ≤ x ≤ 2π で定義された連続関数 y = f(x) のグラフで，(0, 1 - a) から (π, 1 + a) まで
増加し，そこから (2π, 1 - a) まで減少する。直線 x = π に関して対称で，両端 x = 0，2π と最高点
x = π で接線は水平（微分係数が 0。両端では片側の微分係数）である。 -/
theorem part2 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∃ f : ℝ → ℝ, F a = {X | X 0 ∈ Icc 0 (2 * π) ∧ X 1 = f (X 0)} ∧
      ContinuousOn f (Icc 0 (2 * π)) ∧
      f 0 = 1 - a ∧ f π = 1 + a ∧ f (2 * π) = 1 - a ∧
      StrictMonoOn f (Icc 0 π) ∧ StrictAntiOn f (Icc π (2 * π)) ∧
      (∀ x ∈ Icc 0 (2 * π), f (2 * π - x) = f x) ∧
      HasDerivWithinAt f 0 (Icc 0 (2 * π)) 0 ∧ HasDerivAt f 0 π ∧
      HasDerivWithinAt f 0 (Icc 0 (2 * π)) (2 * π) := by
  obtain ⟨g, hgx, hxg, hmono, hg'⟩ := exists_inverse_x ha₀ ha₁
  have h0 : g 0 = 0 := by simpa using hgx 0
  have hπ : g π = π := by simpa using hgx π
  have h2π : g (2 * π) = 2 * π := by simpa using hgx (2 * π)
  -- dy/dx = (dy/dθ)/(dx/dθ) = a sin θ/(1 - a cos θ)
  have hd (x : ℝ) : HasDerivAt (fun x ↦ 1 - a * cos (g x))
      (a * sin (g x) * (1 - a * cos (g x))⁻¹) x :=
    (((hg' x).cos.const_mul a).const_sub 1).congr_deriv (by ring)
  have hd₀ {x : ℝ} (hx : sin (g x) = 0) : HasDerivAt (fun x ↦ 1 - a * cos (g x)) 0 x :=
    (hd x).congr_deriv (by rw [hx, mul_zero, zero_mul])
  -- 直線 x = π に関する対称性：θ を 2π - θ に替えると x は 2π - x に替わる
  have hsymm (x : ℝ) : g (2 * π - x) = 2 * π - g x := by
    rw [← hgx (2 * π - g x), sin_two_pi_sub]
    congr 1
    linarith [hxg x]
  have hinc : StrictMonoOn (fun x ↦ 1 - a * cos (g x)) (Icc 0 π) := by
    intro x hx y hy hxy
    have hx₀ : 0 ≤ g x := h0 ▸ hmono.monotone hx.1
    have hy₀ : g y ≤ π := hπ ▸ hmono.monotone hy.2
    have := mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi hx₀ hy₀ (hmono hxy)) ha₀
    dsimp only
    linarith
  refine ⟨fun x ↦ 1 - a * cos (g x), ?_, fun x _ ↦ (hd x).continuousAt.continuousWithinAt,
    by simp [h0], by simp [hπ], by simp [h2π], hinc, ?_, fun x _ ↦ by simp [hsymm],
    (hd₀ (by simp [h0])).hasDerivWithinAt, hd₀ (by simp [hπ]),
    (hd₀ (by simp [h2π])).hasDerivWithinAt⟩
  · ext X
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hx := (strictMono_x ha₀ ha₁).monotone
      rw [part1 ha₀ ha₁ hθ]
      refine ⟨⟨by simpa using hx hθ.1, by simpa using hx hθ.2⟩, ?_⟩
      simp [hgx]
    · rintro ⟨hx, hy⟩
      have hθ : g (X 0) ∈ Icc 0 (2 * π) :=
        ⟨h0 ▸ hmono.monotone hx.1, h2π ▸ hmono.monotone hx.2⟩
      refine ⟨g (X 0), hθ, ?_⟩
      rw [part1 ha₀ ha₁ hθ, hxg]
      ext i
      fin_cases i
      · rfl
      · exact hy.symm
  · intro x hx y hy hxy
    have := hinc (a := 2 * π - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (b := 2 * π - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
    simpa [hsymm] using this

/-- F が 0 ≤ x ≤ 2π で連続な関数 y = f(x)（f(x) > 0）のグラフであるとき，F と x 軸，直線 x = 0，
x = 2π で囲まれる図形は，0 ≤ x ≤ 2π，0 ≤ y ≤ f(x) の表す図形。 -/
theorem preimage_region {a : ℝ} {f : ℝ → ℝ}
    (hF : F a = {X | X 0 ∈ Icc 0 (2 * π) ∧ X 1 = f (X 0)}) (hf : ContinuousOn f (Icc 0 (2 * π)))
    (hpos : ∀ x ∈ Icc 0 (2 * π), 0 < f x) :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region a =
      {p | p.1 ∈ Icc 0 (2 * π) ∧ p.2 ∈ Icc 0 (f p.1)} := by
  rw [region, NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  set S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' boundary a with hS
  have hmem (p : ℝ × ℝ) : p ∈ S ↔
      (((p.1 ∈ Icc 0 (2 * π) ∧ p.2 = f p.1) ∨ p.2 = 0) ∨ p.1 = 0) ∨ p.1 = 2 * π := by
    simp [hS, boundary, hF, xAxis, vertical]
  refine NyushiMath.closure_enclosed_eq_between (u := fun _ ↦ 0) (v := f) continuousOn_const hf
    two_pi_pos (fun x hx ↦ hpos x (Ioo_subset_Icc_self hx)) ?_ ?_ ?_
  · rintro p ⟨hx, hy⟩ hp
    rcases (hmem p).1 hp with ((⟨-, h⟩ | h) | h) | h
    · exact hy.2.ne h
    · exact hy.1.ne' h
    · exact hx.1.ne' h
    · exact hx.2.ne h
  · intro q hx hy hq
    simp only [mem_compl_iff, hmem, not_or] at hq
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hq
    exact ⟨⟨hx.1.lt_of_ne' h₃, hx.2.lt_of_ne h₄⟩, hy.1.lt_of_ne' h₂,
      hy.2.lt_of_ne fun h ↦ h₁ ⟨hx, h⟩⟩
  · -- 図形の外の点からは，境界と交わらない半直線が出る
    intro p hp hpR
    have hp' := hp
    simp only [hmem, not_or] at hp'
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hp'
    rcases lt_or_gt_of_ne h₃ with hx | hx
    · -- x < 0：左向き
      refine NyushiMath.not_isBounded_connectedComponentIn_of_left fun q hq hqp ↦ ?_
      rcases (hmem q).1 hq with ((⟨h, -⟩ | h) | h) | h
      · exact hx.trans_le h.1
      · exact absurd (hqp ▸ h) h₂
      · rwa [h]
      · rw [h]
        exact hx.trans two_pi_pos
    rcases lt_or_gt_of_ne h₄ with hx' | hx'
    swap
    · -- x > 2π：右向き
      refine NyushiMath.not_isBounded_connectedComponentIn_of_right fun q hq hqp ↦ ?_
      rcases (hmem q).1 hq with ((⟨h, -⟩ | h) | h) | h
      · exact h.2.trans_lt hx'
      · exact absurd (hqp ▸ h) h₂
      · rwa [h]
      · rwa [h]
    have hxI : p.1 ∈ Icc 0 (2 * π) := ⟨hx.le, hx'.le⟩
    rcases lt_or_gt_of_ne h₂ with hy | hy
    · -- 0 < x < 2π，y < 0：下向き
      refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq hqp ↦ ?_
      rcases (hmem q).1 hq with ((⟨-, h⟩ | h) | h) | h
      · rw [h, hqp]
        exact hy.trans (hpos _ hxI)
      · rwa [h]
      · exact absurd (hqp ▸ h) h₃
      · exact absurd (hqp ▸ h) h₄
    · -- 0 < x < 2π，y > f(x)：上向き
      have hfy : f p.1 < p.2 :=
        (not_lt.1 fun h ↦ hpR ⟨⟨hx, hx'⟩, hy, h⟩).lt_of_ne' fun h ↦ h₁ ⟨hxI, h⟩
      refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦ ?_
      rcases (hmem q).1 hq with ((⟨-, h⟩ | h) | h) | h
      · rwa [h, hqp]
      · rwa [h]
      · exact absurd (hqp ▸ h) h₃
      · exact absurd (hqp ▸ h) h₄

/-- 回転体の体積：F が 0 ≤ x ≤ 2π で連続な関数 y = f(x)（f(x) > 0）のグラフであるとき，
V = π∫_0^{2π} y² dx。 -/
theorem volume_solid_eq {a : ℝ} {f : ℝ → ℝ}
    (hF : F a = {X | X 0 ∈ Icc 0 (2 * π) ∧ X 1 = f (X 0)}) (hf : ContinuousOn f (Icc 0 (2 * π)))
    (hpos : ∀ x ∈ Icc 0 (2 * π), 0 < f x) :
    (volume (solid a)).toReal = π * ∫ x in 0..2 * π, f x ^ 2 := by
  have hR := preimage_region hF hf hpos
  have hs : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : Space)) ⁻¹' solid a =
      {q : ℝ × ℝ × ℝ | ∃ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 (2 * π) ∧ p.2 ∈ uIcc 0 (f p.1)},
        ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)} := by
    have hD : {p : ℝ × ℝ | p.1 ∈ Icc 0 (2 * π) ∧ p.2 ∈ uIcc 0 (f p.1)} =
        (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region a := by
      rw [hR]
      ext p
      exact and_congr_right fun hx ↦ by rw [uIcc_of_le (hpos _ hx).le]
    rw [hD]
    ext ⟨x, y, z⟩
    constructor
    · rintro ⟨X, hX, φ, h⟩
      refine ⟨(X 0, X 1), ?_, φ, ?_⟩
      · have : (!₂[X 0, X 1] : Plane) = X := by
          ext i
          fin_cases i <;> rfl
        rwa [mem_preimage, this]
      · have h₀ := congrArg (· 0) h
        have h₁ := congrArg (· 1) h
        have h₂ := congrArg (· 2) h
        simp at h₀ h₁ h₂
        simp [h₀, h₁, h₂]
    · rintro ⟨p, hp, φ, h⟩
      refine ⟨_, hp, φ, ?_⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp
  rw [← NyushiMath.volume_preimage_toLp_fin_three, hs, NyushiMath.solid_of_revolution_uIcc_zero_eq,
    NyushiMath.volume_solid_of_revolution (f := fun x ↦ |f x|) (g := fun _ ↦ 0) hf.abs
      continuousOn_const two_pi_pos.le (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _)]
  simp

/-- 置換積分：x = θ - a sin θ とおくと，∫_0^{2π} y² dx = ∫_0^{2π} (1 - a cos θ)³ dθ。 -/
theorem integral_sq_eq {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (2 * π)))
    (ha₀ : 0 < a) (ha₁ : a < 1)
    (hfx : ∀ θ ∈ Icc 0 (2 * π), f (θ - a * sin θ) = 1 - a * cos θ) :
    ∫ x in 0..2 * π, f x ^ 2 = ∫ θ in 0..2 * π, (1 - a * cos θ) ^ 3 := by
  have hx := (strictMono_x ha₀ ha₁).monotone
  have h := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := 2 * π)
    (f := fun θ ↦ θ - a * sin θ) (f' := fun θ ↦ 1 - a * cos θ) (g := fun x ↦ f x ^ 2)
    (by fun_prop) (fun θ _ ↦ (hasDerivAt_x a θ).hasDerivWithinAt) (by fun_prop) ?_
  · simp only [sin_zero, sin_two_pi, mul_zero, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le two_pi_pos.le] at hθ
    simp only [Function.comp_apply, hfx θ hθ]
    ring
  · refine (hf.pow 2).mono ?_
    rw [uIcc_of_le two_pi_pos.le]
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨by simpa using hx hθ.1, by simpa using hx hθ.2⟩

/-- ∫_0^{2π} (1 - a cos θ)³ dθ = 2π + 3πa²（展開して，cos θ，cos² θ，cos³ θ の積分は 0，π，0）。 -/
theorem integral_cube (a : ℝ) :
    ∫ θ in 0..2 * π, (1 - a * cos θ) ^ 3 = 2 * π + 3 * a ^ 2 * π := by
  have h₂ : ∫ θ in 0..2 * π, cos θ ^ 2 = π := by
    rw [integral_cos_sq]
    simp
  have h₃ : ∫ θ in 0..2 * π, cos θ ^ 3 = 0 := by
    rw [integral_cos_pow_three]
    simp
  have he (θ : ℝ) : (1 - a * cos θ) ^ 3 =
      1 - 3 * a * cos θ + 3 * a ^ 2 * cos θ ^ 2 - a ^ 3 * cos θ ^ 3 := by ring
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 (2 * π) :=
    hg.intervalIntegrable _ _
  simp only [he]
  rw [intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, h₂, h₃, integral_cos]
  simp

/-- (3) F と x 軸，直線 x = 0，x = 2π で囲まれる図形を x 軸の周りに1回転させてできる立体の体積は
π²(2 + 3a²)。 -/
theorem part3 {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    (volume (solid a)).toReal = π ^ 2 * (2 + 3 * a ^ 2) := by
  obtain ⟨f, hF, hf, -⟩ := part2 ha₀ ha₁
  -- 曲線 F 上の点の座標から，f(θ - a sin θ) = 1 - a cos θ
  have hfx (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) : f (θ - a * sin θ) = 1 - a * cos θ := by
    have h : P a θ ∈ F a := mem_image_of_mem _ hθ
    rw [hF, part1 ha₀ ha₁ hθ] at h
    exact h.2.symm
  have hpos (x : ℝ) (hx : x ∈ Icc 0 (2 * π)) : 0 < f x := by
    have h : (!₂[x, f x] : Plane) ∈ F a := by
      rw [hF]
      exact ⟨hx, rfl⟩
    obtain ⟨θ, hθ, h⟩ := h
    rw [part1 ha₀ ha₁ hθ] at h
    have h₁ : 1 - a * cos θ = f x := congrArg (· 1) h
    exact h₁ ▸ one_sub_pos ha₀ ha₁ θ
  rw [volume_solid_eq hF hf hpos, integral_sq_eq hf ha₀ ha₁ hfx, integral_cube]
  ring

end NyushiMath.OMPU.Y2026.Medicine.Problem04
