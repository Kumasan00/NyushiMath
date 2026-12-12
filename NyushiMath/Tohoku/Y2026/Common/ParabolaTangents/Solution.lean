module

public import Mathlib

/-!
# 放物線の接線と接点の垂直二等分線（東北大学 2026年度入試 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/ParabolaTangents/README.md)

C の接線は接点の x 座標で表す（x = t における接線 `tangent t`）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.ParabolaTangents

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C: y = x²。 -/
def C (x : ℝ) : ℝ := x ^ 2

/-- C の x = t における接線：点 (t, t²) を通り，傾きが微分係数の直線。 -/
noncomputable def tangent (t : ℝ) : Set Plane := {X | X 1 = deriv C t * (X 0 - t) + C t}

/-- 点 (u, u - 1)。 -/
noncomputable def A (u : ℝ) : Plane := !₂[u, u - 1]

/-- (2) の条件：ℓ₁ = (x = t₁ における接線)，ℓ₂ = (x = t₂ における接線) は相異なり，ともに
点 (u, u - 1) を通り，P₁, P₂ はそれぞれ C と ℓ₁, ℓ₂ の接点。 -/
def Cond (u : ℝ) (P₁ P₂ : Plane) : Prop :=
  ∃ t₁ t₂, tangent t₁ ≠ tangent t₂ ∧ A u ∈ tangent t₁ ∧ A u ∈ tangent t₂ ∧
    P₁ = !₂[t₁, C t₁] ∧ P₂ = !₂[t₂, C t₂]

/-- 線分 P₁P₂ の垂直二等分線 m。 -/
noncomputable def m (P₁ P₂ : Plane) : Set Plane := AffineSubspace.perpBisector P₁ P₂

/-- y 軸。 -/
def yAxis : Set Plane := {X | X 0 = 0}

/-- 直線 m と y 軸の交点の y 座標が q：u に対する (2) の P₁, P₂ について，m と y 軸の交点で
y 座標が q のものがある。 -/
def IsQ (u q : ℝ) : Prop := ∃ P₁ P₂, Cond u P₁ P₂ ∧ ∃ X ∈ m P₁ P₂ ∩ yAxis, X 1 = q

/-- (2) の対象：u が正の実数全体を動くときの q(u) の値全体。 -/
def qValues : Set ℝ := {q | ∃ u, 0 < u ∧ IsQ u q}

/-- (2) の対象：q(u) の最小値を与える u。 -/
def IsMinimizer (u : ℝ) : Prop := 0 < u ∧ ∃ q, IsQ u q ∧ IsLeast qValues q

/-- C の x = t における微分係数は 2t。 -/
theorem deriv_C (t : ℝ) : deriv C t = 2 * t := by
  have : C = fun x ↦ x ^ 2 := rfl
  rw [this]
  simp

/-- x = t における接線は y = 2tx - t²。 -/
theorem mem_tangent_iff {t : ℝ} {X : Plane} : X ∈ tangent t ↔ X 1 = 2 * t * X 0 - t ^ 2 := by
  simp only [tangent, Set.mem_ofPred_eq, deriv_C, C]
  constructor <;> intro h <;> linarith

/-- 接点の x 座標が違えば接線も違う（接点と接線は 1 対 1 に対応する）。 -/
theorem tangent_injective : Function.Injective tangent := by
  intro s t h
  have ht : (!₂[t, t ^ 2] : Plane) ∈ tangent t := by
    rw [mem_tangent_iff]
    simp
    ring
  rw [← h, mem_tangent_iff] at ht
  simp at ht
  nlinarith [sq_nonneg (s - t)]

/-- x = t における接線が点 (u, u - 1) を通る条件は t² - 2ut + (u - 1) = 0（①）。 -/
theorem A_mem_tangent_iff {u t : ℝ} : A u ∈ tangent t ↔ t ^ 2 - 2 * u * t + (u - 1) = 0 := by
  rw [mem_tangent_iff]
  simp only [Fin.isValue, A, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
  constructor <;> intro h <;> linarith

/-- ① の判別式 D/4 = u² - (u - 1) は正。 -/
theorem discrim_pos (u : ℝ) : 0 < u ^ 2 - (u - 1) := by
  nlinarith [sq_nonneg (u - 1 / 2)]

/-- ① の解は t = u ± √(u² - (u - 1))。 -/
theorem eq_root_iff (u t : ℝ) :
    t ^ 2 - 2 * u * t + (u - 1) = 0 ↔
      t = u + √(u ^ 2 - (u - 1)) ∨ t = u - √(u ^ 2 - (u - 1)) := by
  have hs := Real.mul_self_sqrt (discrim_pos u).le
  have h := quadratic_eq_zero_iff (a := (1 : ℝ)) (b := -2 * u) (c := u - 1) one_ne_zero
    (s := 2 * √(u ^ 2 - (u - 1))) (by rw [discrim]; linear_combination (-4) * hs) t
  convert h using 2
  · ring
  · constructor <;> intro h' <;> linarith
  · constructor <;> intro h' <;> linarith

/-- (1) u > 0 のとき，C の接線で点 (u, u - 1) を通るものはちょうど 2 本ある。 -/
theorem part1 (u : ℝ) (_hu : 0 < u) :
    {ℓ : Set Plane | (∃ t, ℓ = tangent t) ∧ A u ∈ ℓ}.encard = 2 := by
  have hs : 0 < √(u ^ 2 - (u - 1)) := Real.sqrt_pos.2 (discrim_pos u)
  have : {ℓ : Set Plane | (∃ t, ℓ = tangent t) ∧ A u ∈ ℓ} =
      tangent '' {u + √(u ^ 2 - (u - 1)), u - √(u ^ 2 - (u - 1))} := by
    ext ℓ
    constructor
    · rintro ⟨⟨t, rfl⟩, h⟩
      exact ⟨t, (eq_root_iff u t).1 (A_mem_tangent_iff.1 h), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, A_mem_tangent_iff.2 ((eq_root_iff u t).2 ht)⟩
  rw [this, tangent_injective.encard_image, Set.encard_pair (by linarith)]

/-- 解と係数の関係：① の相異なる 2 解 t₁, t₂ について t₁ + t₂ = 2u，t₁t₂ = u - 1。 -/
theorem add_eq_and_mul_eq {u t₁ t₂ : ℝ} (hne : t₁ ≠ t₂)
    (h₁ : t₁ ^ 2 - 2 * u * t₁ + (u - 1) = 0) (h₂ : t₂ ^ 2 - 2 * u * t₂ + (u - 1) = 0) :
    t₁ + t₂ = 2 * u ∧ t₁ * t₂ = u - 1 := by
  have hsum : t₁ + t₂ = 2 * u := by
    have : (t₁ - t₂) * (t₁ + t₂ - 2 * u) = 0 := by linear_combination h₁ - h₂
    have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
    linarith
  exact ⟨hsum, by linear_combination -h₁ + t₁ * hsum⟩

/-- 線分 P₁P₂ の中点は (u, 2u² - u + 1)。 -/
theorem midpoint_eq {u t₁ t₂ : ℝ} (hsum : t₁ + t₂ = 2 * u) (hmul : t₁ * t₂ = u - 1) :
    midpoint ℝ (!₂[t₁, C t₁] : Plane) !₂[t₂, C t₂] = !₂[u, 2 * u ^ 2 - u + 1] := by
  ext i
  fin_cases i
  · simp [midpoint_eq_smul_add]
    linarith
  · simp [midpoint_eq_smul_add, C]
    linear_combination (1 / 2 : ℝ) * (t₁ + t₂ + 2 * u) * hsum - hmul

/-- 直線 P₁P₂ の傾きは t₁ + t₂ = 2u：P₂ - P₁ = (t₂ - t₁)(1, 2u)。 -/
theorem vsub_eq {u t₁ t₂ : ℝ} (hsum : t₁ + t₂ = 2 * u) :
    (!₂[t₂, C t₂] : Plane) -ᵥ !₂[t₁, C t₁] = (t₂ - t₁) • !₂[1, 2 * u] := by
  ext i
  fin_cases i
  · simp
  · simp [C]
    linear_combination (t₂ - t₁) * hsum

/-- m は中点 (u, 2u² - u + 1) を通り，P₁P₂ の方向 (1, 2u) に垂直な直線：
(x - u) + 2u(y - (2u² - u + 1)) = 0。 -/
theorem mem_m_iff {u t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) (hsum : t₁ + t₂ = 2 * u)
    (hmul : t₁ * t₂ = u - 1) (X : Plane) :
    X ∈ m !₂[t₁, C t₁] !₂[t₂, C t₂] ↔ (X 0 - u) + 2 * u * (X 1 - (2 * u ^ 2 - u + 1)) = 0 := by
  have hne' : t₂ - t₁ ≠ 0 := sub_ne_zero.2 hne.symm
  rw [m, SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_inner_eq_zero, midpoint_eq hsum hmul,
    vsub_eq hsum, inner_smul_right, mul_eq_zero, or_iff_right hne']
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
    Matrix.vecTail]

/-- m と y 軸の交点は (0, 2u² - u + 3/2) のただ 1 点（u ≠ 0 より m は y 軸に平行でない）。 -/
theorem m_inter_yAxis {u t₁ t₂ : ℝ} (hu : 0 < u) (hne : t₁ ≠ t₂) (hsum : t₁ + t₂ = 2 * u)
    (hmul : t₁ * t₂ = u - 1) :
    m !₂[t₁, C t₁] !₂[t₂, C t₂] ∩ yAxis = {!₂[0, 2 * u ^ 2 - u + 3 / 2]} := by
  ext X
  rw [Set.mem_inter_iff, mem_m_iff hne hsum hmul, Set.mem_singleton_iff, yAxis, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, h₀⟩
    rw [h₀] at h
    have h₁ : X 1 = 2 * u ^ 2 - u + 3 / 2 := by
      have : u * (2 * (X 1 - (2 * u ^ 2 - u + 3 / 2))) = 0 := by linear_combination h
      have := (mul_eq_zero.1 this).resolve_left hu.ne'
      linarith
    ext i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  · rintro rfl
    simp
    ring

/-- (2) の条件のもとで，m と y 軸の交点は (0, 2u² - u + 3/2) のただ 1 点。 -/
theorem inter_yAxis_of_cond {u : ℝ} (hu : 0 < u) {P₁ P₂ : Plane} (h : Cond u P₁ P₂) :
    m P₁ P₂ ∩ yAxis = {!₂[0, 2 * u ^ 2 - u + 3 / 2]} := by
  obtain ⟨t₁, t₂, hne, h₁, h₂, rfl, rfl⟩ := h
  have hne' : t₁ ≠ t₂ := fun h ↦ hne (h ▸ rfl)
  obtain ⟨hsum, hmul⟩ :=
    add_eq_and_mul_eq hne' (A_mem_tangent_iff.1 h₁) (A_mem_tangent_iff.1 h₂)
  exact m_inter_yAxis hu hne' hsum hmul

/-- ① の 2 解 u ± √(u² - (u - 1)) を接点とすれば (2) の P₁, P₂ がとれる。 -/
theorem exists_cond (u : ℝ) : ∃ P₁ P₂, Cond u P₁ P₂ := by
  have hs : 0 < √(u ^ 2 - (u - 1)) := Real.sqrt_pos.2 (discrim_pos u)
  refine ⟨_, _, u + √(u ^ 2 - (u - 1)), u - √(u ^ 2 - (u - 1)), ?_,
    A_mem_tangent_iff.2 ((eq_root_iff u _).2 (Or.inl rfl)),
    A_mem_tangent_iff.2 ((eq_root_iff u _).2 (Or.inr rfl)), rfl, rfl⟩
  exact tangent_injective.ne (by linarith)

/-- m と y 軸の交点が (0, 2u² - u + 3/2) のただ 1 点ならば，q(u) = 2u² - u + 3/2。 -/
theorem isQ_iff_of_inter
    (hinter : ∀ u, 0 < u → ∀ P₁ P₂, Cond u P₁ P₂ →
      m P₁ P₂ ∩ yAxis = {!₂[0, 2 * u ^ 2 - u + 3 / 2]})
    (u : ℝ) (hu : 0 < u) (q : ℝ) : IsQ u q ↔ q = 2 * u ^ 2 - u + 3 / 2 := by
  constructor
  · rintro ⟨P₁, P₂, hc, X, hX, rfl⟩
    rw [hinter u hu P₁ P₂ hc, Set.mem_singleton_iff] at hX
    simp [hX]
  · rintro rfl
    obtain ⟨P₁, P₂, hc⟩ := exists_cond u
    exact ⟨P₁, P₂, hc, _, by rw [hinter u hu P₁ P₂ hc]; rfl, by simp⟩

/-- 平方完成：2u² - u + 3/2 = 2(u - 1/4)² + 11/8。 -/
theorem q_eq (u : ℝ) : 2 * u ^ 2 - u + 3 / 2 = 2 * (u - 1 / 4) ^ 2 + 11 / 8 := by ring

/-- q(u) = 2u² - u + 3/2 ならば，q(u) の最小値は 11/8（u = 1/4 のとき）。 -/
theorem isLeast_qValues (hq : ∀ u, 0 < u → ∀ q, IsQ u q ↔ q = 2 * u ^ 2 - u + 3 / 2) :
    IsLeast qValues (11 / 8) := by
  refine ⟨⟨1 / 4, by norm_num, (hq (1 / 4) (by norm_num) _).2 (by norm_num)⟩, ?_⟩
  rintro q ⟨u, hu, hu'⟩
  rw [(hq u hu q).1 hu', q_eq]
  nlinarith [sq_nonneg (u - 1 / 4)]

/-- q(u) = 2u² - u + 3/2 ならば，q(u) の最小値を与える u は 1/4 だけ。 -/
theorem isMinimizer_iff (hq : ∀ u, 0 < u → ∀ q, IsQ u q ↔ q = 2 * u ^ 2 - u + 3 / 2) (u : ℝ) :
    IsMinimizer u ↔ u = 1 / 4 := by
  constructor
  · rintro ⟨hu, q, hu', hl⟩
    rw [hl.unique (isLeast_qValues hq), hq u hu, q_eq] at hu'
    have : (u - 1 / 4) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]
  · rintro rfl
    exact ⟨by norm_num, 11 / 8, (hq (1 / 4) (by norm_num) _).2 (by norm_num), isLeast_qValues hq⟩

/-- (2) m は y 軸とただ 1 点で交わり，q(u) の最小値は 11/8，それを与える u の値は 1/4。 -/
theorem part2 :
    (∀ u, 0 < u → ∀ P₁ P₂, Cond u P₁ P₂ → ∃ X, m P₁ P₂ ∩ yAxis = {X}) ∧
      IsLeast qValues (11 / 8) ∧ ∀ u, IsMinimizer u ↔ u = 1 / 4 := by
  -- m と y 軸の交点は (0, 2u² - u + 3/2) のただ 1 点なので，q(u) = 2u² - u + 3/2
  have hq := isQ_iff_of_inter fun _ hu _ _ ↦ inter_yAxis_of_cond hu
  exact ⟨fun _ hu _ _ hc ↦ ⟨_, inter_yAxis_of_cond hu hc⟩, isLeast_qValues hq, isMinimizer_iff hq⟩

namespace Alt.Distance

/-- y 軸上の点 Q(0, y) が m 上にあるのは QP₁² = QP₂²，すなわち
t₁² + (t₁² - y)² = t₂² + (t₂² - y)² のとき。 -/
theorem mem_m_iff_sq_dist {t₁ t₂ y : ℝ} :
    (!₂[0, y] : Plane) ∈ m !₂[t₁, C t₁] !₂[t₂, C t₂] ↔
      t₁ ^ 2 + (t₁ ^ 2 - y) ^ 2 = t₂ ^ 2 + (t₂ ^ 2 - y) ^ 2 := by
  rw [m, SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  simp only [C, Real.dist_eq, sq_abs, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, zero_sub,
    even_two, Even.neg_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> intro h <;> linarith

/-- t₁ ≠ t₂，t₁ + t₂ = 2u ≠ 0 より t₁² ≠ t₂²。 -/
theorem sq_sub_sq_ne_zero {u t₁ t₂ : ℝ} (hu : 0 < u) (hne : t₁ ≠ t₂) (hsum : t₁ + t₂ = 2 * u) :
    t₁ ^ 2 - t₂ ^ 2 ≠ 0 := by
  rw [show t₁ ^ 2 - t₂ ^ 2 = (t₁ - t₂) * (2 * u) by linear_combination (t₁ - t₂) * hsum]
  exact mul_ne_zero (sub_ne_zero.2 hne) (by positivity)

/-- QP₁² = QP₂² を因数分解すると (t₁² - t₂²)(1 + t₁² + t₂² - 2y) = 0 で，t₁² ≠ t₂² より
y = (1 + t₁² + t₂²)/2 = 2u² - u + 3/2 がただ 1 つ定まる。 -/
theorem m_inter_yAxis {u t₁ t₂ : ℝ} (hu : 0 < u) (hne : t₁ ≠ t₂) (hsum : t₁ + t₂ = 2 * u)
    (hmul : t₁ * t₂ = u - 1) :
    m !₂[t₁, C t₁] !₂[t₂, C t₂] ∩ yAxis = {!₂[0, 2 * u ^ 2 - u + 3 / 2]} := by
  ext X
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, h₀ : X 0 = 0⟩
    have hX : X = !₂[0, X 1] := by
      ext i
      fin_cases i
      · simpa using h₀
      · simp
    rw [hX, mem_m_iff_sq_dist] at h
    have : (t₁ ^ 2 - t₂ ^ 2) * (1 + t₁ ^ 2 + t₂ ^ 2 - 2 * X 1) = 0 := by linear_combination h
    have h' := (mul_eq_zero.1 this).resolve_left (sq_sub_sq_ne_zero hu hne hsum)
    have h₁ : X 1 = 2 * u ^ 2 - u + 3 / 2 := by
      linear_combination (-1 / 2 : ℝ) * h' + (1 / 2 : ℝ) * ((t₁ + t₂ + 2 * u) * hsum - 2 * hmul)
    rw [hX, h₁]
  · rintro rfl
    refine ⟨mem_m_iff_sq_dist.2 ?_, show (!₂[0, _] : Plane) 0 = 0 by simp⟩
    linear_combination (t₁ ^ 2 - t₂ ^ 2) * ((t₁ + t₂ + 2 * u) * hsum - 2 * hmul)

/-- (2) の条件のもとで，m と y 軸の交点は (0, 2u² - u + 3/2) のただ 1 点。 -/
theorem inter_yAxis_of_cond {u : ℝ} (hu : 0 < u) {P₁ P₂ : Plane} (h : Cond u P₁ P₂) :
    m P₁ P₂ ∩ yAxis = {!₂[0, 2 * u ^ 2 - u + 3 / 2]} := by
  obtain ⟨t₁, t₂, hne, h₁, h₂, rfl, rfl⟩ := h
  have hne' : t₁ ≠ t₂ := fun h ↦ hne (h ▸ rfl)
  obtain ⟨hsum, hmul⟩ :=
    add_eq_and_mul_eq hne' (A_mem_tangent_iff.1 h₁) (A_mem_tangent_iff.1 h₂)
  exact m_inter_yAxis hu hne' hsum hmul

/-- (2) 別解（2 点から等距離）：m は y 軸とただ 1 点で交わり，q(u) の最小値は 11/8，
それを与える u の値は 1/4。 -/
theorem part2 :
    (∀ u, 0 < u → ∀ P₁ P₂, Cond u P₁ P₂ → ∃ X, m P₁ P₂ ∩ yAxis = {X}) ∧
      IsLeast qValues (11 / 8) ∧ ∀ u, IsMinimizer u ↔ u = 1 / 4 := by
  -- m と y 軸の交点は (0, 2u² - u + 3/2) のただ 1 点（2 点から等距離で求めた）なので，
  -- q(u) = 2u² - u + 3/2
  have hq := isQ_iff_of_inter fun _ hu _ _ ↦ inter_yAxis_of_cond hu
  exact ⟨fun _ hu _ _ hc ↦ ⟨_, inter_yAxis_of_cond hu hc⟩, isLeast_qValues hq, isMinimizer_iff hq⟩

end Alt.Distance

end NyushiMath.Tohoku.Y2026.Common.ParabolaTangents
