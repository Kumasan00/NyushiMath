module

public import Mathlib

/-!
# 三角関数の合成と極形式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 極形式：x² + y² = t² ならば (x, y) = (t cos θ, t sin θ) と書ける。θ は長さ 2π の区間
  [α, α + 2π)・(α, α + 2π] にとれる。平面で中心 O，半径 r の円周上の点 X は
  X - O = r(cos θ, sin θ)。単位円周上で y ≥ 0（x ≥ 0）のときは，x（y）の範囲から
  θ を [α, β] ⊆ [0, π]（[-π/2, π/2]）にとれる（arccos・arcsin）。
- 偏角の一意性：cos θ = cos θ'，sin θ = sin θ' ⟺ θ' = θ + 2kπ（k は整数）。とくに θ, θ' が
  長さ 2π の区間 [α, α + 2π) にあれば θ = θ'。
  Mathlib には `Real.Angle` での等式 `Real.Angle.cos_sin_inj` までしかなく，実数の範囲の中で
  ずれが 0 であることを示す部分はない。
- 三角関数の合成：(a, b) ≠ (0, 0) のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²) となる α で
  a sin θ + b cos θ = √(a² + b²) sin(θ + α)。
  Mathlib には加法定理 `Real.sin_add` はあるが，合成の形はない。
- 2π/3 の三角関数の値：cos(2π/3) = -1/2，sin(2π/3) = √3/2。
  Mathlib には π/3 の値 `Real.cos_pi_div_three`・`Real.sin_pi_div_three` はあるが，2π/3 の値はない。
-/

@[expose] public section

namespace NyushiMath

open Real

/-- 三角関数の合成：a ≠ 0 または b ≠ 0 のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²)，
-π < α ≤ π となる α があり，すべての θ で a sin θ + b cos θ = √(a² + b²) sin(θ + α)。 -/
theorem exists_sin_add (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ α, -π < α ∧ α ≤ π ∧ cos α = a / √(a ^ 2 + b ^ 2) ∧ sin α = b / √(a ^ 2 + b ^ 2) ∧
      ∀ θ, a * sin θ + b * cos θ = √(a ^ 2 + b ^ 2) * sin (θ + α) := by
  -- α は複素数 a + bi の偏角。
  set z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := by
    intro h
    rcases hab with ha | hb
    · exact ha (congrArg Complex.re h)
    · exact hb (congrArg Complex.im h)
  have hnorm : ‖z‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [z]
    ring
  have hr : √(a ^ 2 + b ^ 2) ≠ 0 := hnorm ▸ norm_ne_zero_iff.mpr hz
  have hc : cos (Complex.arg z) = a / √(a ^ 2 + b ^ 2) := by
    rw [Complex.cos_arg hz, hnorm]
  have hs : sin (Complex.arg z) = b / √(a ^ 2 + b ^ 2) := by
    rw [Complex.sin_arg, hnorm]
  refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, hc, hs, fun θ ↦ ?_⟩
  rw [sin_add, hc, hs]
  field_simp

/-- 極形式：x² + y² = t² ならば，ある θ で (x, y) = (t cos θ, t sin θ) と書ける。 -/
theorem exists_polar {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) :
    ∃ θ : ℝ, x = t * cos θ ∧ y = t * sin θ := by
  set w : ℂ := ⟨x, y⟩
  have hw : ‖w‖ = |t| := by
    have h1 : ‖w‖ ^ 2 = |t| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk, sq_abs, ← h]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  have hc := Complex.norm_mul_cos_arg w
  have hs := Complex.norm_mul_sin_arg w
  rw [hw] at hc hs
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hc hs
    exact ⟨Complex.arg w, hc.symm, hs.symm⟩
  · rw [abs_of_neg ht] at hc hs
    refine ⟨Complex.arg w + π, ?_, ?_⟩
    · rw [cos_add_pi]
      simpa [w] using hc.symm
    · rw [sin_add_pi]
      simpa [w] using hs.symm

/-- 2π/3 の余弦：cos(2π/3) = -1/2（2π/3 = π - π/3 より cos(2π/3) = -cos(π/3)）。 -/
theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

/-- 2π/3 の正弦：sin(2π/3) = √3/2（2π/3 = π - π/3 より sin(2π/3) = sin(π/3)）。 -/
theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-! ### 偏角の範囲と一意性 -/

section

open Set

/-- 偏角の一意性（整数倍のずれ）：cos θ = cos θ'，sin θ = sin θ' となるのは，θ' = θ + 2kπ
（k は整数）のとき。 -/
theorem cos_eq_cos_and_sin_eq_sin_iff {θ θ' : ℝ} :
    cos θ = cos θ' ∧ sin θ = sin θ' ↔ ∃ k : ℤ, θ' = θ + 2 * k * π := by
  constructor
  · rintro ⟨hc, hs⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    have h : θ + 2 * k * π = θ + k * (2 * π) := by ring
    rw [h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

/-- 偏角の一意性：|θ - θ'| < 2π で cos θ = cos θ'，sin θ = sin θ' ならば θ = θ'
（ずれ 2kπ が 2π 未満なので k = 0）。 -/
theorem eq_of_cos_eq_of_sin_eq {θ θ' : ℝ} (h : |θ - θ'| < 2 * π) (hc : cos θ = cos θ')
    (hs : sin θ = sin θ') : θ = θ' := by
  obtain ⟨k, hk⟩ := cos_eq_cos_and_sin_eq_sin_iff.1 ⟨hc, hs⟩
  rw [hk, show θ - (θ + 2 * k * π) = -(k * (2 * π)) by ring, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  -- |k|·2π < 2π より k = 0
  have hk1 : |(k : ℝ)| < 1 := by
    have := pi_pos
    nlinarith [abs_nonneg (k : ℝ)]
  have : k = 0 := by
    rw [← Int.cast_abs] at hk1
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.1 this
  simp [hk, this]

/-- 偏角の一意性（範囲つき）：α ≤ θ, θ' < α + 2π で cos θ = cos θ'，sin θ = sin θ' ならば θ = θ'。
`eq_of_cos_eq_of_sin_eq` で θ, θ' が長さ 2π の区間 [α, α + 2π) にある場合。 -/
theorem eq_of_cos_eq_of_sin_eq_Ico {α θ θ' : ℝ} (hθ : θ ∈ Ico α (α + 2 * π))
    (hθ' : θ' ∈ Ico α (α + 2 * π)) (hc : cos θ = cos θ') (hs : sin θ = sin θ') : θ = θ' :=
  eq_of_cos_eq_of_sin_eq
    (abs_sub_lt_iff.2 ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩) hc hs

/-- 偏角の一意性（範囲つき）：0 ≤ θ, θ' < 2π で cos θ = cos θ'，sin θ = sin θ' ならば θ = θ'。
`eq_of_cos_eq_of_sin_eq_Ico` で α = 0 の場合。 -/
theorem eq_of_cos_eq_of_sin_eq_Ico_zero {θ θ' : ℝ} (hθ : θ ∈ Ico 0 (2 * π))
    (hθ' : θ' ∈ Ico 0 (2 * π)) (hc : cos θ = cos θ') (hs : sin θ = sin θ') : θ = θ' :=
  eq_of_cos_eq_of_sin_eq_Ico (α := 0) (by rwa [zero_add]) (by rwa [zero_add]) hc hs

/-- 範囲つきの極形式：x² + y² = t² ならば，α ≤ θ < α + 2π を満たす θ で
(x, y) = (t cos θ, t sin θ) と書ける（`exists_polar` の θ を 2π の整数倍ずらしてとり直す）。 -/
theorem exists_polar_Ico {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) (α : ℝ) :
    ∃ θ ∈ Ico α (α + 2 * π), x = t * cos θ ∧ y = t * sin θ := by
  obtain ⟨θ, hx, hy⟩ := exists_polar h
  refine ⟨toIcoMod two_pi_pos α θ, toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [toIcoMod, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  exact ⟨hx, hy⟩

/-- 範囲つきの極形式：x² + y² = t² ならば，α < θ ≤ α + 2π を満たす θ で
(x, y) = (t cos θ, t sin θ) と書ける。`exists_polar_Ico` の区間の端を入れ替えた形。 -/
theorem exists_polar_Ioc {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) (α : ℝ) :
    ∃ θ ∈ Ioc α (α + 2 * π), x = t * cos θ ∧ y = t * sin θ := by
  obtain ⟨θ, hx, hy⟩ := exists_polar h
  refine ⟨toIocMod two_pi_pos α θ, toIocMod_mem_Ioc _ _ _, ?_⟩
  rw [toIocMod, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  exact ⟨hx, hy⟩

/-- 単位円周上の点の極形式：x² + y² = 1 ならば，α ≤ θ < α + 2π を満たす θ で
(x, y) = (cos θ, sin θ) と書ける。`exists_polar_Ico` で t = 1 の場合。 -/
theorem exists_cos_sin_Ico {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (α : ℝ) :
    ∃ θ ∈ Ico α (α + 2 * π), x = cos θ ∧ y = sin θ := by
  simpa using exists_polar_Ico (t := 1) (by rw [h, one_pow]) α

/-- 円周上の点の極形式：平面で中心 O，半径 r の円周上の点 X は，α ≤ θ < α + 2π を満たす θ で
X - O = r(cos θ, sin θ) と書ける。 -/
theorem exists_sub_eq_polar_fin_two {O X : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : dist X O = r)
    (α : ℝ) : ∃ θ ∈ Ico α (α + 2 * π), X - O = r • !₂[cos θ, sin θ] := by
  have h2 : (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 = r ^ 2 := by
    rw [← h, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs]
  obtain ⟨θ, hθ, hx, hy⟩ := exists_polar_Ico h2 α
  refine ⟨θ, hθ, ?_⟩
  ext i
  fin_cases i
  · simpa using hx
  · simpa using hy

/-- 単位円周上の点の極形式：平面で原点を中心とする半径 1 の円周上の点 X は，α ≤ θ < α + 2π を
満たす θ で X = (cos θ, sin θ) と書ける。`exists_sub_eq_polar_fin_two` で O = 0，r = 1 の場合。 -/
theorem exists_eq_cos_sin_fin_two {X : EuclideanSpace ℝ (Fin 2)} (h : dist X 0 = 1) (α : ℝ) :
    ∃ θ ∈ Ico α (α + 2 * π), X = !₂[cos θ, sin θ] := by
  simpa using exists_sub_eq_polar_fin_two h α

/-- 単位円周上の点の偏角の範囲（y ≥ 0 の側）：x² + y² = 1，y ≥ 0 で，0 ≤ α ≤ β ≤ π，
cos β ≤ x ≤ cos α ならば，α ≤ θ ≤ β を満たす θ で (x, y) = (cos θ, sin θ) と書ける（θ = arccos x）。 -/
theorem exists_cos_sin_mem_Icc {x y α β : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hy : 0 ≤ y) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ π) (h₁ : cos β ≤ x) (h₂ : x ≤ cos α) :
    ∃ θ ∈ Icc α β, x = cos θ ∧ y = sin θ := by
  have hx₁ : -1 ≤ x := (neg_one_le_cos β).trans h₁
  have hx₂ : x ≤ 1 := h₂.trans (cos_le_one α)
  refine ⟨arccos x, ⟨?_, ?_⟩, (cos_arccos hx₁ hx₂).symm, ?_⟩
  · calc α = arccos (cos α) := (arccos_cos hα (hαβ.trans hβ)).symm
      _ ≤ arccos x := arccos_le_arccos h₂
  · calc arccos x ≤ arccos (cos β) := arccos_le_arccos h₁
      _ = β := arccos_cos (hα.trans hαβ) hβ
  · rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, sqrt_sq hy]

/-- 単位円周上の点の偏角の範囲（x ≥ 0 の側）：x² + y² = 1，x ≥ 0 で，-π/2 ≤ α ≤ β ≤ π/2，
sin α ≤ y ≤ sin β ならば，α ≤ θ ≤ β を満たす θ で (x, y) = (cos θ, sin θ) と書ける（θ = arcsin y）。 -/
theorem exists_cos_sin_mem_Icc_of_cos_nonneg {x y α β : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hx : 0 ≤ x)
    (hα : -(π / 2) ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π / 2) (h₁ : sin α ≤ y) (h₂ : y ≤ sin β) :
    ∃ θ ∈ Icc α β, x = cos θ ∧ y = sin θ := by
  have hy₁ : -1 ≤ y := (neg_one_le_sin α).trans h₁
  have hy₂ : y ≤ 1 := h₂.trans (sin_le_one β)
  refine ⟨arcsin y, ⟨?_, ?_⟩, ?_, (sin_arcsin hy₁ hy₂).symm⟩
  · calc α = arcsin (sin α) := (arcsin_sin hα (hαβ.trans hβ)).symm
      _ ≤ arcsin y := arcsin_le_arcsin h₁
  · calc arcsin y ≤ arcsin (sin β) := arcsin_le_arcsin h₂
      _ = β := arcsin_sin (hα.trans hαβ) hβ
  · rw [cos_arcsin, show 1 - y ^ 2 = x ^ 2 by linarith, sqrt_sq hx]

end

end NyushiMath
