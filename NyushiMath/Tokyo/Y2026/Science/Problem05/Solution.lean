module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Triangle

/-!
# 東京大学 2026年度入試 理科 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Science.Problem05

/-- P(z) が単位円 C 上を動くときの Q(w)，w = (z - α)³ の軌跡 D。 -/
def D (α : ℂ) : Set ℂ := {w | ∃ z : ℂ, ‖z‖ = 1 ∧ w = (z - α) ^ 3}

/-! ### (1)

偏角の分岐を避けるため `sin (arg w) = Im w / |w|` を使う。u = z + 3，σ = Im u / |u|
（u の偏角の正弦）とおくと sin θ = 3σ - 4σ³ であり，σ は [-1/3, 1/3] 全体を動く。 -/

/-- 3倍角の公式：sin(arg u³) = 3σ - 4σ³（σ = Im u / |u|）。 -/
theorem sin_arg_cube {u : ℂ} (hu : u ≠ 0) :
    Real.sin (Complex.arg (u ^ 3)) = 3 * (u.im / ‖u‖) - 4 * (u.im / ‖u‖) ^ 3 := by
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hr2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have him : (u ^ 3).im = 3 * u.re ^ 2 * u.im - u.im ^ 3 := by
    simp [pow_succ]
    ring
  rw [Complex.sin_arg, Complex.norm_pow, him,
    show 3 * (u.im / ‖u‖) - 4 * (u.im / ‖u‖) ^ 3 = (3 * u.im * ‖u‖ ^ 2 - 4 * u.im ^ 3) / ‖u‖ ^ 3 by
      field_simp, hr2]
  ring

/-- |z| = 1 なら σ = Im(z + 3)/|z + 3| は |σ| ≤ 1/3 を満たす。 -/
theorem abs_sigma_le {z : ℂ} (hz : ‖z‖ = 1) : |(z + 3).im / ‖z + 3‖| ≤ 1 / 3 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    linear_combination -h
  have hpos : 0 < ‖z + 3‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
    nlinarith
  have hn2 : ‖z + 3‖ ^ 2 = (z.re + 3) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have him : (z + 3).im = z.im := by simp
  rw [him, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  -- 9 Im² ≤ |z + 3|² ⟺ (3 Re z + 1)² ≥ 0
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.elim (fun h₁ h₂ ↦ abs_le.2 ⟨h₁, h₂⟩)
  nlinarith [sq_nonneg (3 * z.re + 1)]

/-- |σ| ≤ 1/3 なら |3σ - 4σ³| ≤ 23/27。 -/
theorem abs_triple_le {σ : ℝ} (h : |σ| ≤ 1 / 3) : |3 * σ - 4 * σ ^ 3| ≤ 23 / 27 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₁),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₂)) (sub_nonneg.2 h₁),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₁)) (sub_nonneg.2 h₂)]

/-- |σ| ≤ 1/3 なる σ に対し，|z| = 1 で Im(z + 3)/|z + 3| = σ となる z がある。 -/
theorem exists_sigma {σ : ℝ} (h : |σ| ≤ 1 / 3) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z + 3 ≠ 0 ∧ (z + 3).im / ‖z + 3‖ = σ := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  -- z + 3 = ρ (c + σ i)，c = √(1 - σ²)，ρ = 3c + √(1 - 9σ²)
  set c := √(1 - σ ^ 2)
  have hc : c ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  set e := √(1 - 9 * σ ^ 2)
  have he : e ^ 2 = 1 - 9 * σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set ρ := 3 * c + e
  have hρ : 0 < ρ := by positivity
  set u : ℂ := ⟨ρ * c, ρ * σ⟩
  have hu : ‖u‖ = ρ := by
    rw [← abs_of_pos hρ, ← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [u]
    linear_combination ρ ^ 2 * hc
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu ▸ hρ.ne')
  refine ⟨u - 3, ?_, by simpa using hu0, by simp [hu, u, hρ.ne']⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  simp only [u, Complex.sub_re, Complex.sub_im]
  norm_num
  -- |ρ(c + σi) - 3|² = ρ²(c² + σ²) - 6ρc + 9 = e² - 9c² + 9 = 1
  linear_combination (ρ ^ 2 - 9) * hc + he

/-- (1) α = -3 のとき，sin θ（θ は w の偏角）のとりうる値の範囲は [-23/27, 23/27]。 -/
theorem part1 (s : ℝ) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ Real.sin (Complex.arg ((z - (-3)) ^ 3)) = s) ↔
      s ∈ Set.Icc (-23 / 27) (23 / 27) := by
  simp only [sub_neg_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 : z + 3 ≠ 0 := by
      intro h
      have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left h)
      simp [hz] at this
    have h := abs_le.1 (abs_triple_le (abs_sigma_le hz))
    rw [sin_arg_cube h0, Set.mem_Icc]
    constructor <;> linarith [h.1, h.2]
  · intro hs
    -- 中間値の定理で 3σ - 4σ³ = s となる σ ∈ [-1/3, 1/3] をとる
    have hcont : ContinuousOn (fun σ : ℝ ↦ 3 * σ - 4 * σ ^ 3) (Set.Icc (-1 / 3) (1 / 3)) := by
      fun_prop
    have hs' : s ∈ Set.Icc ((fun σ : ℝ ↦ 3 * σ - 4 * σ ^ 3) (-1 / 3))
        ((fun σ : ℝ ↦ 3 * σ - 4 * σ ^ 3) (1 / 3)) := by
      rw [Set.mem_Icc] at hs ⊢
      norm_num
      constructor <;> linarith [hs.1, hs.2]
    obtain ⟨σ, hσ, hσs⟩ := intermediate_value_Icc (by norm_num) hcont hs'
    obtain ⟨z, hz, h0, hσz⟩ := exists_sigma (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩)
    exact ⟨z, hz, by rw [sin_arg_cube h0, hσz, ← hσs]⟩

/-- 条件：D は実軸の正の部分および負の部分の両方と共有点を持つ。 -/
def Cond (α : ℂ) : Prop :=
  (∃ w ∈ D α, w.im = 0 ∧ 0 < w.re) ∧ (∃ w ∈ D α, w.im = 0 ∧ w.re < 0)

/-! ### (2) 六芒星の面積

R(α) の動く範囲は，2つの正三角形
`T₊ = {y ≥ -1, √3|x| + y ≤ 2}` と `T₋ = {y ≤ 1, √3|x| - y ≤ 2}` の和集合（六芒星）である。
六芒星を，原点 O，内側の正六角形の隣り合う2頂点 H_k, H_{k+1}，先端 H_k + H_{k+1} を頂点とする
ひし形 6 個に分ける（各ひし形は高さ 1，一辺 2/√3 の正三角形 2 個からなる）。
ひし形どうしの重なりは原点を通る直線に含まれるので面積 0 で，
面積は 6 × 2/√3 = 4√3（平行四辺形の面積公式 `NyushiMath.area_parallelogram_origin`）。 -/

open MeasureTheory Set

/-- 六芒星 T₊ ∪ T₋（xy 座標）。 -/
def Star : Set (ℝ × ℝ) :=
  {p | -1 ≤ p.2 ∧ √3 * |p.1| + p.2 ≤ 2} ∪ {p | p.2 ≤ 1 ∧ √3 * |p.1| - p.2 ≤ 2}

/-- 六芒星は閉集合。 -/
theorem isClosed_star : IsClosed Star := by
  apply IsClosed.union
  · simp only [Set.ofPred_and]
    exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (by fun_prop) continuous_const)
  · simp only [Set.ofPred_and]
    exact (isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)

/-- 内側の正六角形の頂点 H₀, …, H₅：原点から偏角 0°, 60°, …, 300° の向きに距離 2/√3 の点。
H_k + H_{k+1} は六芒星の先端になる。 -/
noncomputable def H : Fin 6 → ℝ × ℝ :=
  ![(2 * √3 / 3, 0), (√3 / 3, 1), (-(√3 / 3), 1), (-(2 * √3 / 3), 0), (-(√3 / 3), -1),
    (√3 / 3, -1)]

/-- 1次式 (x, y) ↦ ax + by。 -/
def lin (a b : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

/-- `lin a b` の値。 -/
@[simp] theorem lin_apply (a b : ℝ) (p : ℝ × ℝ) : lin a b p = a * p.1 + b * p.2 := rfl

/-- 直線 OH_k 上で 0，H_{k+1} で 1 になる1次式 L_k。
p = -L_{k+1}(p) H_k + L_k(p) H_{k+1} と表したときの係数になる（`rep`）。 -/
noncomputable def L : Fin 6 → ℝ × ℝ →ₗ[ℝ] ℝ :=
  ![lin 0 1, lin (-(√3 / 2)) (1 / 2), lin (-(√3 / 2)) (-(1 / 2)), lin 0 (-1),
    lin (√3 / 2) (-(1 / 2)), lin (√3 / 2) (1 / 2)]

/-- L_k(H_k) = 0。 -/
theorem L_H_self (k : Fin 6) : L k (H k) = 0 := by
  have hs : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  fin_cases k <;> simp [L, H] <;> linarith

/-- L_k(H_{k+1}) = 1。 -/
theorem L_H_succ (k : Fin 6) : L k (H (k + 1)) = 1 := by
  have hs : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  fin_cases k <;> simp [L, H] <;> linarith

/-- L_{k+1}(H_k) = -1。 -/
theorem L_succ_H (k : Fin 6) : L (k + 1) (H k) = -1 := by
  have hs : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  fin_cases k <;> simp [L, H] <;> linarith

/-- 平面の点 p は p = -L_{k+1}(p) H_k + L_k(p) H_{k+1} と表せる。 -/
theorem rep (k : Fin 6) (p : ℝ × ℝ) : (-L (k + 1)) p • H k + L k p • H (k + 1) = p := by
  have hs : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases k <;> ext <;> simp [L, H] <;> ring_nf <;> simp only [hs] <;> ring

/-- 0 ≤ a ≤ 1，0 ≤ b ≤ 1 なら aP + bQ は平行四辺形 O, P, P + Q, Q（4頂点の凸包）に属する。 -/
theorem mem_parallelogram {P Q : ℝ × ℝ} {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    a • P + b • Q ∈ convexHull ℝ {0, P, P + Q, Q} := by
  have hc := convex_convexHull ℝ ({0, P, P + Q, Q} : Set (ℝ × ℝ))
  have hv : ∀ v ∈ ({0, P, P + Q, Q} : Set (ℝ × ℝ)), v ∈ convexHull ℝ {0, P, P + Q, Q} :=
    fun v hv ↦ subset_convexHull ℝ _ hv
  -- aP は辺 OP 上，aP + Q は辺 Q(P + Q) 上にあり，aP + bQ はその2点を b : 1 - b に内分する。
  have h1 : a • P ∈ convexHull ℝ {0, P, P + Q, Q} := by
    simpa using hc (hv 0 (by simp)) (hv P (by simp)) (sub_nonneg.2 ha.2) ha.1 (by ring)
  have h2 : a • P + Q ∈ convexHull ℝ {0, P, P + Q, Q} := by
    convert hc (hv Q (by simp)) (hv (P + Q) (by simp)) (sub_nonneg.2 ha.2) ha.1 (by ring) using 1
    module
  convert hc h1 h2 (sub_nonneg.2 hb.2) hb.1 (by ring) using 1
  module

/-- 1次式 f, g が p = f(p) P + g(p) Q を与えるとき，平行四辺形 O, P, P + Q, Q は
0 ≤ f ≤ 1，0 ≤ g ≤ 1 の部分。 -/
theorem convexHull_parallelogram {P Q : ℝ × ℝ} (f g : ℝ × ℝ →ₗ[ℝ] ℝ) (hfP : f P = 1)
    (hfQ : f Q = 0) (hgP : g P = 0) (hgQ : g Q = 1) (hrep : ∀ p, f p • P + g p • Q = p) :
    convexHull ℝ {0, P, P + Q, Q} = f ⁻¹' Icc 0 1 ∩ g ⁻¹' Icc 0 1 := by
  apply Subset.antisymm
  · refine convexHull_min ?_
      (((convex_Icc 0 1).linear_preimage f).inter ((convex_Icc 0 1).linear_preimage g))
    rintro p (rfl | rfl | rfl | rfl) <;> simp [hfP, hfQ, hgP, hgQ]
  · rintro p ⟨hf, hg⟩
    rw [← hrep p]
    exact mem_parallelogram hf hg

/-- ひし形 O, H_k, H_k + H_{k+1}, H_{k+1}（4頂点の凸包）。一辺 2/√3 で，高さ 1 の正三角形
O H_k H_{k+1} と H_k (H_k + H_{k+1}) H_{k+1} を合わせたもの。 -/
noncomputable def rhombus (k : Fin 6) : Set (ℝ × ℝ) :=
  convexHull ℝ {0, H k, H k + H (k + 1), H (k + 1)}

/-- ひし形 k は 0 ≤ -L_{k+1} ≤ 1，0 ≤ L_k ≤ 1 の部分。 -/
theorem rhombus_eq (k : Fin 6) : rhombus k = (-L (k + 1)) ⁻¹' Icc 0 1 ∩ L k ⁻¹' Icc 0 1 :=
  convexHull_parallelogram _ _ (by simp [L_succ_H]) (by simp [L_H_self]) (L_H_self k)
    (L_H_succ k) (rep k)

/-- 六芒星は6個のひし形の和集合。y，√3x - y，√3x + y の符号で p の入る 60° の扇形を決め，
その扇形のひし形に入ることを確かめる。 -/
theorem star_eq_iUnion : Star = ⋃ k, rhombus k := by
  have hs0 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  ext p
  have habs : √3 * |p.1| = |√3 * p.1| := by rw [abs_mul, abs_of_pos hs0]
  simp only [Star, mem_union, mem_ofPred_eq, mem_iUnion, rhombus_eq, mem_inter_iff, mem_preimage,
    mem_Icc, habs]
  constructor
  · intro hS
    have h1 := le_abs_self (√3 * p.1)
    have h2 := neg_abs_le (√3 * p.1)
    rcases le_total 0 p.2 with hy | hy
    · rcases le_total 0 (√3 * p.1 - p.2) with ha | ha
      -- 0° から 60° まで
      · refine ⟨0, ?_⟩
        simp only [L, one_div, Fin.isValue, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero,
          LinearMap.neg_apply, lin_apply, neg_mul, neg_add_rev, neg_neg, le_neg_add_iff_add_le,
          add_zero, neg_add_le_iff_le_add, zero_mul, one_mul]
        rcases hS with h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
      · rcases le_total 0 (√3 * p.1 + p.2) with hb | hb
        -- 60° から 120° まで
        · refine ⟨1, ?_⟩
          simp only [L, one_div, Fin.isValue, Fin.reduceAdd, Matrix.cons_val, LinearMap.neg_apply,
            lin_apply, neg_mul, neg_add_rev, neg_neg, Matrix.cons_val_one, Matrix.cons_val_zero,
            le_neg_add_iff_add_le, add_zero, neg_add_le_iff_le_add]
          rcases hS with h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
        -- 120° から 180° まで
        · refine ⟨2, ?_⟩
          simp only [L, one_div, Fin.isValue, Fin.reduceAdd, Matrix.cons_val, LinearMap.neg_apply,
            lin_apply, zero_mul, neg_mul, one_mul, zero_add, neg_neg, le_add_neg_iff_add_le,
            add_neg_le_iff_le_add]
          rcases hS with h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
    · rcases le_total (√3 * p.1 - p.2) 0 with ha | ha
      -- 180° から 240° まで
      · refine ⟨3, ?_⟩
        simp only [L, one_div, Fin.isValue, Fin.reduceAdd, Matrix.cons_val, LinearMap.neg_apply,
          lin_apply, neg_mul, neg_add_rev, neg_neg, le_add_neg_iff_add_le, zero_add,
          add_neg_le_iff_le_add, zero_mul, one_mul, Left.nonneg_neg_iff]
        rcases hS with h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
      · rcases le_total (√3 * p.1 + p.2) 0 with hb | hb
        -- 240° から 300° まで
        · refine ⟨4, ?_⟩
          simp only [L, one_div, Fin.isValue, Fin.reduceAdd, Matrix.cons_val, LinearMap.neg_apply,
            lin_apply, neg_add_rev, le_add_neg_iff_add_le, zero_add, add_neg_le_iff_le_add,
            neg_mul]
          rcases hS with h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
        -- 300° から 360° まで
        · refine ⟨5, ?_⟩
          simp only [L, one_div, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero,
            LinearMap.neg_apply, lin_apply, zero_mul, one_mul, zero_add, Left.nonneg_neg_iff,
            Matrix.cons_val]
          rcases hS with h | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2]
  -- 先端が上・左下・右下のひし形は T₊，下・左上・右上のひし形は T₋ に入る。
  · rintro ⟨k, ⟨h1, h2⟩, h3, h4⟩
    rcases abs_choice (√3 * p.1) with h | h <;> rw [h] <;>
      fin_cases k <;> simp [L] at h1 h2 h3 h4 <;>
      first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)

/-- 異なる2つのひし形の共通部分は，原点を通る直線 L_k = 0 のどれかに含まれる
（隣り合うひし形は辺を，そうでないひし形は原点だけを共有する）。 -/
theorem inter_rhombus_subset {i j : Fin 6} (hij : i ≠ j) :
    rhombus i ∩ rhombus j ⊆ ⋃ k, (LinearMap.ker (L k) : Set (ℝ × ℝ)) := by
  rintro p ⟨hi, hj⟩
  rw [rhombus_eq] at hi hj
  obtain ⟨⟨hi1, hi2⟩, hi3, hi4⟩ := hi
  obtain ⟨⟨hj1, hj2⟩, hj3, hj4⟩ := hj
  simp only [mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker]
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
    simp [L] at hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4 <;>
    first
    | exact ⟨0, by simp [L]; linarith⟩
    | exact ⟨1, by simp [L]; linarith⟩
    | exact ⟨2, by simp [L]; linarith⟩

/-- 直線 L_k = 0 の面積は 0（L_k ≠ 0 なので核は平面全体でない部分空間）。 -/
theorem volume_ker_L (k : Fin 6) : volume (LinearMap.ker (L k) : Set (ℝ × ℝ)) = 0 := by
  refine Measure.addHaar_submodule _ _ fun h ↦ ?_
  have := h ▸ Submodule.mem_top (x := H (k + 1))
  rw [LinearMap.mem_ker, L_H_succ] at this
  exact one_ne_zero this

/-- ひし形 k の面積は 2/√3 = 2√3/3（平行四辺形の面積公式）。 -/
theorem area_rhombus (k : Fin 6) : (volume (rhombus k)).toReal = 2 * √3 / 3 := by
  have hc : (H k).1 * (H (k + 1)).2 - (H (k + 1)).1 * (H k).2 = 2 * √3 / 3 := by
    fin_cases k <;> simp [H] <;> ring
  rw [rhombus, NyushiMath.area_parallelogram_origin, hc, abs_of_pos (by positivity)]

/-- 六芒星の面積は 4√3。一辺 2/√3 のひし形 6 個に分け（重なりは面積 0），6 × 2/√3 とする。 -/
theorem volume_star : (volume Star).toReal = 4 * √3 := by
  have hcpt (k : Fin 6) : IsCompact (rhombus k) := (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hdisj : Pairwise fun i j ↦ AEDisjoint volume (rhombus i) (rhombus j) := fun i j hij ↦
    measure_mono_null (inter_rhombus_subset hij) (measure_iUnion_null fun k ↦ volume_ker_L k)
  rw [star_eq_iUnion,
    measure_iUnion₀ hdisj fun k ↦ (hcpt k).isClosed.measurableSet.nullMeasurableSet,
    tsum_fintype, ENNReal.toReal_sum fun k _ ↦ (hcpt k).measure_lt_top.ne]
  simp only [area_rhombus, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### (2) 条件の言い換え

w = v³（v = z - α）が正の実数 ⟺ v は 1, ω, ω̄ の正の実数倍（ω = (-1 + √3 i)/2）。
よって条件は「円 |z| = 1 が α から出る3本の半直線 α + r·{1, ω, ω̄}（r > 0）のどれかと交わり，
かつ α - r·{1, ω, ω̄} のどれかとも交わる」となる。半直線 α + rω' と円が交わる条件は
`NearRay`（α が単位円の内部にあるか，-α が半直線 rω' から距離 1 以内の帯にある）。
xy 座標 (x, y) = (√3 u, y) で書くと各条件は u, y の1次不等式になり，六芒星と一致する。 -/

/-- 1 の虚立方根 ω = (-1 + √3 i)/2。 -/
noncomputable def ω : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- ω の実部は -1/2。 -/
@[simp] theorem ω_re : ω.re = -1 / 2 := rfl

/-- ω の虚部は √3/2。 -/
@[simp] theorem ω_im : ω.im = √3 / 2 := rfl

/-- √3 · √3 = 3。 -/
theorem sqrt_three_mul_self : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- v³ の実部と虚部。 -/
theorem cube_re_im (v : ℂ) :
    (v ^ 3).re = v.re ^ 3 - 3 * v.re * v.im ^ 2 ∧ (v ^ 3).im = 3 * v.re ^ 2 * v.im - v.im ^ 3 := by
  constructor <;> simp [pow_succ] <;> ring

/-- Im v = ±√3 Re v のとき Re v³ = -8 (Re v)³ なので，Re v³ > 0 なら Re v < 0。 -/
theorem re_neg_of_im_sq {v : ℂ} (him : v.im ^ 2 = 3 * v.re ^ 2)
    (h : 0 < v.re ^ 3 - 3 * v.re * v.im ^ 2) : v.re < 0 := by
  rw [him] at h
  by_contra hc
  push Not at hc
  nlinarith [pow_nonneg hc 3]

/-- v³ が正の実数なら v は 1, ω, ω̄ のいずれかの正の実数倍。
Im v³ = Im v · (√3 Re v - Im v)(√3 Re v + Im v) = 0 で場合分けする。 -/
theorem cube_pos_imp {v : ℂ} (h : (v ^ 3).im = 0 ∧ 0 < (v ^ 3).re) :
    ∃ r : ℝ, 0 < r ∧ (v = r ∨ v = r * ω ∨ v = r * (starRingEnd ℂ) ω) := by
  have hs := sqrt_three_mul_self
  obtain ⟨hre, him⟩ := cube_re_im v
  rw [hre, him] at h
  obtain ⟨h1, h2⟩ := h
  have h : v.im * ((√3 * v.re - v.im) * (√3 * v.re + v.im)) = 0 := by
    linear_combination h1 + v.im * v.re ^ 2 * hs
  rcases mul_eq_zero.1 h with h | h
  · refine ⟨v.re, ?_, Or.inl (Complex.ext (by simp) (by simp [h]))⟩
    rw [h] at h2
    nlinarith [sq_nonneg v.re]
  rcases mul_eq_zero.1 h with h | h
  · have him' : v.im = √3 * v.re := by linarith
    have hr := re_neg_of_im_sq (by rw [him']; linear_combination v.re ^ 2 * hs) h2
    refine ⟨-2 * v.re, by linarith, Or.inr (Or.inr (Complex.ext ?_ ?_))⟩ <;> simp [ω, him'] <;>
      ring
  · have him' : v.im = -(√3 * v.re) := by linarith
    have hr := re_neg_of_im_sq (by rw [him']; linear_combination v.re ^ 2 * hs) h2
    refine ⟨-2 * v.re, by linarith, Or.inr (Or.inl (Complex.ext ?_ ?_))⟩ <;> simp [ω, him'] <;>
      ring

/-- 1, ω, ω̄ の正の実数倍の3乗は正の実数（ω³ = 1）。 -/
theorem cube_pos_of {v : ℂ} (h : ∃ r : ℝ, 0 < r ∧ (v = r ∨ v = r * ω ∨ v = r * (starRingEnd ℂ) ω)) :
    (v ^ 3).im = 0 ∧ 0 < (v ^ 3).re := by
  have hs := sqrt_three_mul_self
  obtain ⟨r, hr, rfl | rfl | rfl⟩ := h <;> rw [(cube_re_im _).1, (cube_re_im _).2]
  · simp only [Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> nlinarith [pow_pos hr 3]
  · simp only [ω, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · linear_combination (-(r ^ 3 * √3) / 8) * hs
    · nlinarith [pow_pos hr 3]
  · simp only [ω, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    constructor
    · linear_combination (r ^ 3 * √3 / 8) * hs
    · nlinarith [pow_pos hr 3]

/-- v³ が正の実数 ⟺ v は 1, ω, ω̄ のいずれかの正の実数倍。 -/
theorem cube_pos_iff (v : ℂ) :
    ((v ^ 3).im = 0 ∧ 0 < (v ^ 3).re) ↔
      ∃ r : ℝ, 0 < r ∧ (v = r ∨ v = r * ω ∨ v = r * (starRingEnd ℂ) ω) :=
  ⟨cube_pos_imp, cube_pos_of⟩

/-- 半直線 α + rω'（r > 0）と単位円が交わる条件（座標 (x, y) = α，(a, b) = ω'）。 -/
def NearRay (x y a b : ℝ) : Prop :=
  x ^ 2 + y ^ 2 < 1 ∨ (x * a + y * b < 0 ∧ -1 ≤ x * b - y * a ∧ x * b - y * a ≤ 1)

/-- |z| = 1 ⟺ (Re z)² + (Im z)² = 1。 -/
theorem norm_eq_one_iff (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> linarith

/-- a² + b² = 1 のとき，r の2次方程式 x² + y² + 2rB + r² = 1（B = xa + yb）が正の解をもつ
⟺ `NearRay`。B² + C² = x² + y²（C = xb - ya）を使う。正の解は r = -B + √(B² + 1 - x² - y²)。 -/
theorem exists_pos_root_iff {x y a b : ℝ} (hω : a ^ 2 + b ^ 2 = 1) :
    (∃ r : ℝ, 0 < r ∧ x ^ 2 + y ^ 2 + 2 * r * (x * a + y * b) + r ^ 2 = 1) ↔
      NearRay x y a b := by
  have hBC : (x * a + y * b) ^ 2 + (x * b - y * a) ^ 2 = x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * hω
  rw [NearRay]
  set B := x * a + y * b
  set C := x * b - y * a
  constructor
  · rintro ⟨r, hr, h⟩
    by_cases hN : x ^ 2 + y ^ 2 < 1
    · exact Or.inl hN
    · push Not at hN
      have hB : B < 0 := by nlinarith
      have hC : C ^ 2 ≤ 1 := by nlinarith [sq_nonneg (r + B)]
      exact Or.inr ⟨hB, by nlinarith, by nlinarith⟩
  · intro h
    have hD : 0 ≤ B ^ 2 + 1 - (x ^ 2 + y ^ 2) := by
      rcases h with h | ⟨_, h1, h2⟩
      · nlinarith [sq_nonneg B]
      · nlinarith
    set e := √(B ^ 2 + 1 - (x ^ 2 + y ^ 2))
    have he : e ^ 2 = B ^ 2 + 1 - (x ^ 2 + y ^ 2) := Real.sq_sqrt hD
    have he0 : 0 ≤ e := Real.sqrt_nonneg _
    refine ⟨-B + e, ?_, by linear_combination he⟩
    rcases h with h | ⟨h, -, -⟩
    · nlinarith
    · linarith

/-- |ω'| = 1 のとき，半直線 α + rω'（r > 0）が単位円と交わる ⟺ `NearRay`。
|α + rω'|² = |α|² + 2r⟨α, ω'⟩ + r² による。 -/
theorem exists_ray_iff (α ω' : ℂ) (hω : ω'.re ^ 2 + ω'.im ^ 2 = 1) :
    (∃ r : ℝ, 0 < r ∧ ‖α + r * ω'‖ = 1) ↔ NearRay α.re α.im ω'.re ω'.im := by
  have hn (r : ℝ) : ‖α + r * ω'‖ = 1 ↔
      α.re ^ 2 + α.im ^ 2 + 2 * r * (α.re * ω'.re + α.im * ω'.im) + r ^ 2 = 1 := by
    rw [norm_eq_one_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    constructor
    · intro h; linear_combination h - r ^ 2 * hω
    · intro h; linear_combination h + r ^ 2 * hω
  simp only [hn]
  exact exists_pos_root_iff hω

/-- 帯の条件：B < 0 かつ |C| ≤ 1。 -/
def Band (B C : ℝ) : Prop := B < 0 ∧ -1 ≤ C ∧ C ≤ 1

/-- `NearRay` を正の定数倍して書き換える。 -/
theorem nearRay_iff_of {x y a b k B C : ℝ} (hk : 0 < k) (hB : x * a + y * b = k * B)
    (hC : x * b - y * a = C) : NearRay x y a b ↔ x ^ 2 + y ^ 2 < 1 ∨ Band B C := by
  have hkB : k * B < 0 ↔ B < 0 := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [NearRay, Band, hB, hC, hkB]

/-! 以下 x = √3 u とおいた (u, y) 座標で考える。 -/

/-- 実軸の正の部分と交わるための3本の帯（-α が半直線 r, rω, rω̄ の近くにある）。 -/
def PosBands (u y : ℝ) : Prop :=
  Band u (-y) ∨ Band (y - u) ((3 * u + y) / 2) ∨ Band (-u - y) ((-3 * u + y) / 2)

/-- 実軸の負の部分と交わるための3本の帯（-α が半直線 -r, -rω, -rω̄ の近くにある）。 -/
def NegBands (u y : ℝ) : Prop :=
  Band (-u) y ∨ Band (u - y) ((-3 * u - y) / 2) ∨ Band (u + y) ((3 * u - y) / 2)

/-- (u, y) 座標での六芒星。 -/
def StarUY (u y : ℝ) : Prop := (-1 ≤ y ∧ 3 * |u| + y ≤ 2) ∨ (y ≤ 1 ∧ 3 * |u| - y ≤ 2)

/-- 円板 3u² + y² < 1 は六芒星に含まれる。 -/
theorem disk_star {u y : ℝ} (h : 3 * u ^ 2 + y ^ 2 < 1) : StarUY u y := by
  refine Or.inl ⟨by nlinarith [sq_nonneg u], ?_⟩
  nlinarith [sq_nonneg (|u| - y), sq_abs u, abs_nonneg u]

/-- 正の側の帯と負の側の帯の共通部分は六芒星に含まれる（9通りの組合せはすべて1次不等式）。 -/
theorem bands_star {u y : ℝ} (hP : PosBands u y) (hN : NegBands u y) : StarUY u y := by
  unfold PosBands NegBands Band at *
  unfold StarUY
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    rcases hP with hP | hP | hP <;> rcases hN with hN | hN | hN <;>
      first
      | (exfalso; linarith [hP.1, hN.1])
      | (left; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])
      | (right; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])
  · rw [abs_of_nonpos hu]
    rcases hP with hP | hP | hP <;> rcases hN with hN | hN | hN <;>
      first
      | (exfalso; linarith [hP.1, hN.1])
      | (left; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])
      | (right; constructor <;> linarith [hP.1, hP.2.1, hP.2.2, hN.1, hN.2.1, hN.2.2])

/-- 単位円板の外にある六芒星の点は正の側の帯のどれかに入る（y = 0, y = ±3u で区切った扇形ごと）。 -/
theorem star_posBands {u y : ℝ} (hD : 1 ≤ 3 * u ^ 2 + y ^ 2) (hS : StarUY u y) :
    PosBands u y := by
  unfold StarUY at hS
  unfold PosBands Band
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at hS
    rcases le_total 0 y with hy | hy
    · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
    · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
  · rw [abs_of_nonpos hu] at hS
    rcases le_total (-3 * u) y with h1 | h1
    · rcases le_total 0 y with h2 | h2
      · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
      · exact Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩
    · rcases le_total y (3 * u) with h2 | h2
      · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
      · exact Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩

/-- 単位円板の外にある六芒星の点は負の側の帯のどれかに入る。 -/
theorem star_negBands {u y : ℝ} (hD : 1 ≤ 3 * u ^ 2 + y ^ 2) (hS : StarUY u y) :
    NegBands u y := by
  unfold StarUY at hS
  unfold NegBands Band
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at hS
    rcases le_total y (3 * u) with h1 | h1
    · rcases le_total (-3 * u) y with h2 | h2
      · exact Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩
      · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
          by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
    · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
  · rw [abs_of_nonpos hu] at hS
    rcases le_total 0 y with hy | hy
    · exact Or.inr (Or.inl ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)
    · exact Or.inr (Or.inr ⟨by nlinarith, by rcases hS with h | h <;> linarith [h.1, h.2],
        by rcases hS with h | h <;> linarith [h.1, h.2]⟩)

/-- (u, y) 座標での主張：(円板 ∨ 正の側の帯) ∧ (円板 ∨ 負の側の帯) ⟺ 六芒星。 -/
theorem star_iff_bands (u y : ℝ) :
    (3 * u ^ 2 + y ^ 2 < 1 ∨ PosBands u y) ∧ (3 * u ^ 2 + y ^ 2 < 1 ∨ NegBands u y) ↔
      StarUY u y := by
  by_cases hD : 3 * u ^ 2 + y ^ 2 < 1
  · simp only [hD, true_or, and_self, true_iff]
    exact disk_star hD
  simp only [hD, false_or]
  push Not at hD
  exact ⟨fun h ↦ bands_star h.1 h.2, fun h ↦ ⟨star_posBands hD h, star_negBands hD h⟩⟩

/-- 選言の整理：(D ∨ A) ∨ (D ∨ B) ∨ (D ∨ C) ⟺ D ∨ (A ∨ B ∨ C)。 -/
theorem or_three (D A B C : Prop) : (D ∨ A) ∨ (D ∨ B) ∨ (D ∨ C) ↔ D ∨ (A ∨ B ∨ C) := by
  tauto

/-- D が実軸の正の部分と共有点をもつ ⟺ 半直線 α + r·{1, ω, ω̄}（r > 0）のどれかが単位円と交わる。 -/
theorem pos_iff (α : ℂ) :
    (∃ w ∈ D α, w.im = 0 ∧ 0 < w.re) ↔
      (∃ r : ℝ, 0 < r ∧ ‖α + r * 1‖ = 1) ∨ (∃ r : ℝ, 0 < r ∧ ‖α + r * ω‖ = 1) ∨
        (∃ r : ℝ, 0 < r ∧ ‖α + r * (starRingEnd ℂ) ω‖ = 1) := by
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, h1, h2⟩
    obtain ⟨r, hr, hv | hv | hv⟩ := (cube_pos_iff (z - α)).1 ⟨h1, h2⟩
    · exact Or.inl ⟨r, hr, by rw [mul_one, ← hv, add_sub_cancel]; exact hz⟩
    · exact Or.inr (Or.inl ⟨r, hr, by rw [← hv, add_sub_cancel]; exact hz⟩)
    · exact Or.inr (Or.inr ⟨r, hr, by rw [← hv, add_sub_cancel]; exact hz⟩)
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩) <;> refine ⟨_, ⟨_, h, rfl⟩, ?_⟩ <;>
      rw [add_sub_cancel_left] <;> exact (cube_pos_iff _).2 ⟨r, hr, by simp⟩

/-- D が実軸の負の部分と共有点をもつ ⟺ 半直線 α - r·{1, ω, ω̄}（r > 0）のどれかが単位円と交わる。 -/
theorem neg_iff (α : ℂ) :
    (∃ w ∈ D α, w.im = 0 ∧ w.re < 0) ↔
      (∃ r : ℝ, 0 < r ∧ ‖α + r * (-1)‖ = 1) ∨ (∃ r : ℝ, 0 < r ∧ ‖α + r * (-ω)‖ = 1) ∨
        (∃ r : ℝ, 0 < r ∧ ‖α + r * (-(starRingEnd ℂ) ω)‖ = 1) := by
  -- (α - z)³ = -(z - α)³ が正の実数となる条件に帰着
  have hneg (z : ℂ) : (α - z) ^ 3 = -(z - α) ^ 3 := by ring
  constructor
  · rintro ⟨w, ⟨z, hz, rfl⟩, h1, h2⟩
    have hc : ((α - z) ^ 3).im = 0 ∧ 0 < ((α - z) ^ 3).re := by
      rw [hneg]; simp only [Complex.neg_im, Complex.neg_re]; constructor <;> linarith
    obtain ⟨r, hr, hv | hv | hv⟩ := (cube_pos_iff (α - z)).1 hc
    · exact Or.inl ⟨r, hr, by rw [show α + r * -1 = z by rw [mul_neg_one, ← hv]; ring]; exact hz⟩
    · exact Or.inr (Or.inl ⟨r, hr, by
        rw [show α + r * -ω = z by rw [mul_neg, ← hv]; ring]; exact hz⟩)
    · exact Or.inr (Or.inr ⟨r, hr, by
        rw [show α + r * -(starRingEnd ℂ) ω = z by rw [mul_neg, ← hv]; ring]; exact hz⟩)
  · have key (z : ℂ) (hc : ((α - z) ^ 3).im = 0 ∧ 0 < ((α - z) ^ 3).re) :
        ((z - α) ^ 3).im = 0 ∧ ((z - α) ^ 3).re < 0 := by
      rw [hneg] at hc
      simp only [Complex.neg_im, Complex.neg_re] at hc
      constructor <;> linarith [hc.1, hc.2]
    rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨_, ⟨_, h, rfl⟩, key _ ((cube_pos_iff _).2 ⟨r, hr, Or.inl (by ring)⟩)⟩
    · exact ⟨_, ⟨_, h, rfl⟩, key _ ((cube_pos_iff _).2 ⟨r, hr, Or.inr (Or.inl (by ring))⟩)⟩
    · exact ⟨_, ⟨_, h, rfl⟩, key _ ((cube_pos_iff _).2 ⟨r, hr, Or.inr (Or.inr (by ring))⟩)⟩

/-- 条件 ⟺ R(α) は六芒星に属する。 -/
theorem cond_iff_star (α : ℂ) : Cond α ↔ (α.re, α.im) ∈ Star := by
  have hs := sqrt_three_mul_self
  have hs0 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hω₁ : (-1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 := by linear_combination hs / 4
  rw [Cond, pos_iff, neg_iff, exists_ray_iff _ _ (by simp), exists_ray_iff _ _ (by simpa using hω₁),
    exists_ray_iff _ _ (by simpa using hω₁), exists_ray_iff _ _ (by simp),
    exists_ray_iff _ _ (by simpa using hω₁), exists_ray_iff _ _ (by simpa using hω₁)]
  simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im, ω_re, ω_im]
  -- x = √3 u とおく
  set u := α.re / √3
  set y := α.im
  have hx : α.re = √3 * u := by simp only [u]; field_simp
  have hd : (√3 * u) ^ 2 + y ^ 2 = 3 * u ^ 2 + y ^ 2 := by linear_combination u ^ 2 * hs
  rw [hx, nearRay_iff_of (k := √3) (B := u) (C := -y) hs0 (by ring) (by ring),
    nearRay_iff_of (k := √3 / 2) (B := y - u) (C := (3 * u + y) / 2) (by positivity) (by ring)
      (by linear_combination u / 2 * hs),
    nearRay_iff_of (k := √3 / 2) (B := -u - y) (C := (-3 * u + y) / 2) (by positivity) (by ring)
      (by linear_combination -u / 2 * hs),
    nearRay_iff_of (k := √3) (B := -u) (C := y) hs0 (by ring) (by ring),
    nearRay_iff_of (k := √3 / 2) (B := u - y) (C := (-3 * u - y) / 2) (by positivity) (by ring)
      (by linear_combination -u / 2 * hs),
    nearRay_iff_of (k := √3 / 2) (B := u + y) (C := (3 * u - y) / 2) (by positivity) (by ring)
      (by linear_combination u / 2 * hs), hd, or_three, or_three]
  refine (star_iff_bands u y).trans ?_
  have h3 : √3 * |√3 * u| = 3 * |u| := by rw [abs_mul, abs_of_pos hs0, ← mul_assoc, hs]
  simp only [StarUY, Star, Set.mem_union, Set.mem_ofPred_eq, h3]

/-- (2) R(α) が動きうる範囲の面積は 4√3。 -/
theorem part2 : (MeasureTheory.volume {α | Cond α}).toReal = 4 * √3 := by
  have hset : {α | Cond α} = Complex.measurableEquivRealProd ⁻¹' Star := by
    ext α
    exact cond_iff_star α
  rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage
    isClosed_star.measurableSet.nullMeasurableSet, volume_star]

/-! ### (2) 別解：y についての積分

六芒星の面積を y で積分して求める：高さ y での切り口は `{x | √3|x| ≤ h(y)}` なので，
右端 h(y)/√3 と左端 -h(y)/√3 の差を積分する（`NyushiMath.area_between_y`）。
条件の言い換え（`cond_iff_star`）は主証明と共有する。 -/

namespace Alt.Integral

/-- 高さ y での切り口の半幅の √3 倍：|y| ≤ 1 なら 2 + |y|，そうでなければ 2 - |y|。 -/
noncomputable def h (y : ℝ) : ℝ := if |y| ≤ 1 then 2 + |y| else 2 - |y|

/-- 高さ y での切り口は区間 [-h(y)/√3, h(y)/√3]。 -/
theorem slice_star (y : ℝ) :
    (fun x ↦ (x, y)) ⁻¹' Star = Icc (-(h y / √3)) (h y / √3) := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  ext x
  simp only [Star, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
  rw [← abs_le, le_div_iff₀ hs, mul_comm |x|, h]
  split_ifs with hy
  · rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
      · intro h; exact Or.inr ⟨hy, by linarith⟩
    · rw [abs_of_nonpos h0] at hy ⊢
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> linarith
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
  · rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy ⊢
      constructor
      · rintro (⟨_, h⟩ | ⟨h1, _⟩)
        · linarith
        · exact absurd h1 hy
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos h0] at hy ⊢
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h⟩)
        · exact absurd h1 (by linarith)
        · linarith
      · intro h; exact Or.inr ⟨by linarith, by linarith⟩

/-- ∫ₐᵇ (c + d y) dy = c(b - a) + d(b² - a²)/2。 -/
theorem integral_affine (a b c d : ℝ) :
    ∫ y in a..b, (c + d * y) = c * (b - a) + d * (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_id]
  · simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- 六芒星は -2 ≤ y ≤ 2 で -h(y)/√3 ≤ x ≤ h(y)/√3 の部分。 -/
theorem star_eq :
    Star = {p : ℝ × ℝ | p.2 ∈ Icc (-2) 2 ∧ p.1 ∈ Icc (-(h p.2 / √3)) (h p.2 / √3)} := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  ext ⟨x, y⟩
  have hx := Set.ext_iff.1 (slice_star y) x
  rw [mem_preimage] at hx
  rw [hx]
  change x ∈ Icc _ _ ↔ y ∈ Icc (-2) 2 ∧ x ∈ Icc _ _
  refine ⟨fun hx ↦ ⟨?_, hx⟩, fun hx ↦ hx.2⟩
  -- 切り口が空でなければ h(y) ≥ 0 なので |y| ≤ 2
  have h0 : 0 ≤ h y := by
    have : 0 ≤ h y / √3 := by linarith [hx.1.trans hx.2]
    simpa [hs.ne'] using mul_nonneg this hs.le
  simp only [h] at h0
  split_ifs at h0 with h1
  · exact ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  · exact abs_le.1 (by linarith)

/-- h は可測。 -/
theorem measurable_h : Measurable h :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

/-- h は [-2, 2] 上で積分可能（有界で可測）。 -/
theorem integrableOn_h : IntegrableOn h (Icc (-2) 2) := by
  refine Measure.integrableOn_of_bounded (M := 4) (by simp) measurable_h.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ ?_)
  have hy' : |y| ≤ 2 := abs_le.2 hy
  rw [Real.norm_eq_abs, abs_le, h]
  split_ifs <;> constructor <;> linarith [abs_nonneg y]

/-- ∫_{-2}^2 h(y) dy = 6（4つの区間で h は1次式）。 -/
theorem integral_h : ∫ y in (-2 : ℝ)..2, h y = 6 := by
  have hii {a b : ℝ} (ha : a ∈ Icc (-2 : ℝ) 2) (hb : b ∈ Icc (-2 : ℝ) 2) :
      IntervalIntegrable h volume a b :=
    (integrableOn_h.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable
  -- 端点 y = ±1 で h は不連続なので，両端の区間では開区間上で一致することを使う
  have e₁ : ∫ y in (-2 : ℝ)..(-1), h y = ∫ y in (-2 : ℝ)..(-1), (2 + 1 * y) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    have hy0 : y < 0 := by linarith [hy.2]
    simp only [h, abs_of_neg hy0, ite_eq_right (show ¬ -y ≤ 1 by linarith [hy.2])]
    ring
  have e₂ : ∫ y in (-1 : ℝ)..0, h y = ∫ y in (-1 : ℝ)..0, (2 + (-1) * y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [h, abs_of_nonpos hy.2, ite_eq_left (show -y ≤ 1 by linarith [hy.1])]
    ring
  have e₃ : ∫ y in (0 : ℝ)..1, h y = ∫ y in (0 : ℝ)..1, (2 + 1 * y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hy
    simp only [h, abs_of_nonneg hy.1, ite_eq_left hy.2]
    ring
  have e₄ : ∫ y in (1 : ℝ)..2, h y = ∫ y in (1 : ℝ)..2, (2 + (-1) * y) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hy0 : 0 < y := by linarith [hy.1]
    simp only [h, abs_of_pos hy0, ite_eq_right (show ¬ y ≤ 1 by linarith [hy.1])]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hii (by norm_num) (by norm_num))
      (hii (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hii (by norm_num) (by norm_num))
      (hii (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := -1) (hii (by norm_num) (by norm_num))
      (hii (by norm_num) (by norm_num)),
    e₁, e₂, e₃, e₄, integral_affine, integral_affine, integral_affine, integral_affine]
  norm_num

/-- 六芒星の面積は 4√3。y で積分する（右端 h(y)/√3，左端 -h(y)/√3）。 -/
theorem volume_star : (volume Star).toReal = 4 * √3 := by
  have hs : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hle : ∀ y ∈ Icc (-2 : ℝ) 2, -(h y / √3) ≤ h y / √3 := fun y hy ↦ by
    have hy' : |y| ≤ 2 := abs_le.2 hy
    have : 0 ≤ h y := by simp only [h]; split_ifs <;> linarith [abs_nonneg y]
    linarith [div_nonneg this hs.le]
  rw [star_eq, NyushiMath.area_between_y (f := fun y ↦ -(h y / √3)) (g := fun y ↦ h y / √3)
    (measurable_h.div_const _).neg
    (measurable_h.div_const _) (by norm_num) (integrableOn_h.div_const _).neg
    (integrableOn_h.div_const _) hle,
    show (fun y ↦ h y / √3 - -(h y / √3)) = fun y ↦ 2 / √3 * h y by funext y; ring,
    intervalIntegral.integral_const_mul, integral_h]
  field_simp
  linarith

/-- (2) 別解（y についての積分）：R(α) が動きうる範囲の面積は 4√3。 -/
theorem part2 : (MeasureTheory.volume {α | Cond α}).toReal = 4 * √3 := by
  have hset : {α | Cond α} = Complex.measurableEquivRealProd ⁻¹' Star := by
    ext α
    exact cond_iff_star α
  rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage
    isClosed_star.measurableSet.nullMeasurableSet, Alt.Integral.volume_star]

end Alt.Integral

end NyushiMath.Tokyo.Y2026.Science.Problem05
