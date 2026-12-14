module

public import Mathlib

/-!
# 東京大学 2025年度入試 文科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Humanities/Problem02/README.md)

点は A を原点，AB→, AC→ を基底とする斜交座標 (x, y) で表す（`pt`）。
AB = AC = 1, cos∠BAC = cos θ なので，2点間の距離の2乗は
二次形式 Q(x, y) = x² + y² + 2 cos θ · xy で計算できる。
σ = sin²(θ/2) とおくと cos θ = 1 - 2σ で，Q(x, y) = (x + y)² - 4σxy となる。
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Humanities.Problem02

open EuclideanGeometry Metric Real Set

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- AB = AC = 1, ∠BAC = θ の二等辺三角形 ABC。 -/
def IsoTriangle (A B C : Plane) (θ : ℝ) : Prop := dist A B = 1 ∧ dist A C = 1 ∧ ∠ B A C = θ

/-- A, B, C を中心とする半径 r の円（周と内部）3つを合わせた領域 D_r。 -/
noncomputable def D (A B C : Plane) (r : ℝ) : Set Plane :=
  closedBall A r ∪ closedBall B r ∪ closedBall C r

/-- 辺 AB, AC, BC がすべて D_r に含まれる。 -/
def SidesCovered (A B C : Plane) (r : ℝ) : Prop :=
  segment ℝ A B ⊆ D A B C r ∧ segment ℝ A C ⊆ D A B C r ∧ segment ℝ B C ⊆ D A B C r

/-- 三角形 ABC（周と内部）が D_r に含まれる。 -/
def TriangleCovered (A B C : Plane) (r : ℝ) : Prop := convexHull ℝ {A, B, C} ⊆ D A B C r

/-- 0 ≤ θ ≤ π ならば，AB = AC = 1，∠BAC = θ の二等辺三角形 ABC が存在する：A(0, 0)，B(1, 0)，
C(cos θ, sin θ)。 -/
theorem exists_isoTriangle {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ π) :
    ∃ A B C : Plane, IsoTriangle A B C θ := by
  have hC : ‖!₂[cos θ, sin θ]‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine ⟨0, !₂[1, 0], !₂[cos θ, sin θ], ?_, ?_, ?_⟩
  · simp [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  · rw [dist_comm, dist_zero_right, hC]
  · rw [EuclideanGeometry.angle, InnerProductGeometry.angle]
    simp only [vsub_eq_sub, sub_zero, hC]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct,
      EuclideanSpace.norm_eq, arccos_cos h₀ h₁]

/-! ### 斜交座標 -/

/-- 斜交座標 (x, y) の点 A + x AB→ + y AC→。 -/
def pt (A B C : Plane) (x y : ℝ) : Plane := A + x • (B - A) + y • (C - A)

/-- 斜交座標で成分 (x, y) のベクトルの長さの2乗 x² + y² + 2 cos θ · xy。 -/
noncomputable def Q (θ x y : ℝ) : ℝ := x ^ 2 + y ^ 2 + 2 * cos θ * x * y

variable {A B C : Plane} {θ : ℝ}

/-- |AB→| = |AC→| = 1 かつ AB→ · AC→ = cos θ。 -/
theorem basis_data (h : IsoTriangle A B C θ) :
    ‖B - A‖ = 1 ∧ ‖C - A‖ = 1 ∧ inner ℝ (B - A) (C - A) = cos θ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hu : ‖B - A‖ = 1 := by rw [← dist_eq_norm, dist_comm, h₁]
  have hv : ‖C - A‖ = 1 := by rw [← dist_eq_norm, dist_comm, h₂]
  refine ⟨hu, hv, ?_⟩
  rw [← h₃, EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
    hu, hv, mul_one, div_one]

/-- 斜交座標での2点間の距離の2乗は Q で表される。 -/
theorem dist_pt (h : IsoTriangle A B C θ) (x y x' y' : ℝ) :
    dist (pt A B C x y) (pt A B C x' y') ^ 2 = Q θ (x - x') (y - y') := by
  obtain ⟨hu, hv, huv⟩ := basis_data h
  have e : pt A B C x y - pt A B C x' y' = (x - x') • (B - A) + (y - y') • (C - A) := by
    simp only [pt]
    module
  rw [dist_eq_norm, e, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, hu, hv, huv, Real.norm_eq_abs, Real.norm_eq_abs, Q]
  simp only [mul_one, sq_abs]
  ring

theorem pt_A : pt A B C 0 0 = A := by simp [pt]

theorem pt_B : pt A B C 1 0 = B := by simp [pt]

theorem pt_C : pt A B C 0 1 = C := by simp [pt]

/-- (x, y) から A までの距離の2乗は Q(x, y)。 -/
theorem dist_sq_A (h : IsoTriangle A B C θ) (x y : ℝ) : dist (pt A B C x y) A ^ 2 = Q θ x y := by
  simpa [pt_A] using dist_pt h x y 0 0

/-- (x, y) から B までの距離の2乗は Q(x - 1, y)。 -/
theorem dist_sq_B (h : IsoTriangle A B C θ) (x y : ℝ) :
    dist (pt A B C x y) B ^ 2 = Q θ (x - 1) y := by
  simpa [pt_B] using dist_pt h x y 1 0

/-- (x, y) から C までの距離の2乗は Q(x, y - 1)。 -/
theorem dist_sq_C (h : IsoTriangle A B C θ) (x y : ℝ) :
    dist (pt A B C x y) C ^ 2 = Q θ x (y - 1) := by
  simpa [pt_C] using dist_pt h x y 0 1

/-- 点 (x, y) が D_r に含まれる ⇔ A, B, C のいずれかとの距離の2乗が r² 以下。 -/
theorem mem_D_iff (h : IsoTriangle A B C θ) {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    pt A B C x y ∈ D A B C r ↔
      Q θ x y ≤ r ^ 2 ∨ Q θ (x - 1) y ≤ r ^ 2 ∨ Q θ x (y - 1) ≤ r ^ 2 := by
  simp only [D, mem_union, mem_closedBall, or_assoc]
  rw [← sq_le_sq₀ dist_nonneg hr, ← sq_le_sq₀ dist_nonneg hr, ← sq_le_sq₀ dist_nonneg hr,
    dist_sq_A h, dist_sq_B h, dist_sq_C h]

/-- 辺 AB 上の点は (l, 0)（0 ≤ l ≤ 1）。 -/
theorem mem_segment_AB {P : Plane} :
    P ∈ segment ℝ A B ↔ ∃ l ∈ Icc (0 : ℝ) 1, pt A B C l 0 = P := by
  rw [segment_eq_image', mem_image]
  simp [pt]

/-- 辺 AC 上の点は (0, l)（0 ≤ l ≤ 1）。 -/
theorem mem_segment_AC {P : Plane} :
    P ∈ segment ℝ A C ↔ ∃ l ∈ Icc (0 : ℝ) 1, pt A B C 0 l = P := by
  rw [segment_eq_image', mem_image]
  simp [pt]

/-- 辺 BC 上の点は (1 - μ, μ)（0 ≤ μ ≤ 1）。 -/
theorem mem_segment_BC {P : Plane} :
    P ∈ segment ℝ B C ↔ ∃ μ ∈ Icc (0 : ℝ) 1, pt A B C (1 - μ) μ = P := by
  rw [segment_eq_image', mem_image]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [show pt A B C (1 - μ) μ = B + μ • (C - B) by simp only [pt]; module]

/-- 三角形 ABC の点は (x, y)（x, y ≥ 0, x + y ≤ 1）。 -/
theorem exists_of_mem_convexHull {P : Plane} (hP : P ∈ convexHull ℝ {A, B, C}) :
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ pt A B C x y = P := by
  rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at hP
  obtain ⟨a, ha, b, hb, hP⟩ := hP
  rw [mem_singleton_iff] at ha
  subst ha
  obtain ⟨μ, hμ, rfl⟩ := (mem_segment_BC (A := a)).1 hb
  rw [segment_eq_image', mem_image] at hP
  obtain ⟨t, ht, rfl⟩ := hP
  refine ⟨t * (1 - μ), t * μ, mul_nonneg ht.1 (by linarith [hμ.2]), mul_nonneg ht.1 hμ.1,
    by nlinarith [ht.2], ?_⟩
  simp only [pt]
  module

/-- 0 ≤ 2β ≤ 1 のとき，点 (β, β) は三角形 ABC に含まれる。 -/
theorem pt_diag_mem_convexHull {β : ℝ} (h₀ : 0 ≤ β) (h₁ : 2 * β ≤ 1) :
    pt A B C β β ∈ convexHull ℝ {A, B, C} := by
  rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin]
  refine ⟨A, rfl, pt A B C (1 - 1 / 2) (1 / 2), mem_segment_BC.2 ⟨1 / 2, by norm_num, rfl⟩, ?_⟩
  rw [segment_eq_image', mem_image]
  refine ⟨2 * β, ⟨by linarith, h₁⟩, ?_⟩
  simp only [pt]
  module

/-! ### 三角関数 -/

/-- cos θ = 1 - 2 sin²(θ/2)。 -/
theorem cos_eq (θ : ℝ) : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
  have h₁ := cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h₁
  linarith [sin_sq_add_cos_sq (θ / 2)]

/-- σ = sin²(θ/2) のもとで Q(x, y) = (x + y)² - 4σxy。 -/
theorem Q_eq (θ x y : ℝ) : Q θ x y = (x + y) ^ 2 - 4 * sin (θ / 2) ^ 2 * x * y := by
  rw [Q, cos_eq]
  ring

/-- 0 < θ ≤ α ≤ π のとき sin(θ/2) ≤ sin(α/2)。 -/
theorem sin_half_le {α : ℝ} (hθ : 0 < θ) (h : θ ≤ α) (hα : α ≤ π) : sin (θ / 2) ≤ sin (α / 2) :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

/-! ### s について -/

/-- r ≥ 1/2 で，辺 BC の各点が D_r に含まれれば，3辺とも D_r に含まれる
（辺 AB, AC 上の点は A, B または A, C のいずれかとの距離が 1/2 以下）。 -/
theorem sidesCovered_of (h : IsoTriangle A B C θ) {r : ℝ} (hr : 1 / 2 ≤ r)
    (hBC : ∀ μ ∈ Icc (0 : ℝ) 1, Q θ (1 - μ) μ ≤ r ^ 2 ∨ Q θ (1 - μ - 1) μ ≤ r ^ 2 ∨
      Q θ (1 - μ) (μ - 1) ≤ r ^ 2) :
    SidesCovered A B C r := by
  have hr0 : 0 ≤ r := by linarith
  have hr2 : 1 / 4 ≤ r ^ 2 := by nlinarith
  refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨l, hl, rfl⟩ := (mem_segment_AB (C := C)).1 hP
    rw [mem_D_iff h hr0]
    rcases le_total l (1 / 2) with hl' | hl'
    · left; simp only [Q]; nlinarith [hl.1]
    · right; left; simp only [Q]; nlinarith [hl.2]
  · obtain ⟨l, hl, rfl⟩ := (mem_segment_AC (B := B)).1 hP
    rw [mem_D_iff h hr0]
    rcases le_total l (1 / 2) with hl' | hl'
    · left; simp only [Q]; nlinarith [hl.1]
    · right; right; simp only [Q]; nlinarith [hl.2]
  · obtain ⟨μ, hμ, rfl⟩ := (mem_segment_BC (A := A)).1 hP
    exact (mem_D_iff h hr0 _ _).2 (hBC μ hμ)

/-- σ ≤ r² ならば，辺 BC の各点は B または C との距離が r 以下（BC の中点までの距離は sin(θ/2)）。 -/
theorem BC_covered_of_le {r : ℝ} (hσ : sin (θ / 2) ^ 2 ≤ r ^ 2) (μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    Q θ (1 - μ) μ ≤ r ^ 2 ∨ Q θ (1 - μ - 1) μ ≤ r ^ 2 ∨ Q θ (1 - μ) (μ - 1) ≤ r ^ 2 := by
  simp only [Q_eq]
  have := sq_nonneg (sin (θ / 2))
  rcases le_total μ (1 / 2) with h | h
  · right; left
    nlinarith [hμ.1, mul_le_mul_of_nonneg_left (by nlinarith [hμ.1] : μ ^ 2 ≤ 1 / 4) this]
  · right; right
    nlinarith [hμ.2, mul_le_mul_of_nonneg_left (by nlinarith [hμ.2] : (1 - μ) ^ 2 ≤ 1 / 4) this]

/-- σ ≥ 1/2，μ₀ = 1/(4σ) のとき，辺 BC の各点は A, B, C のいずれかとの距離の2乗が μ₀ 以下：
BH ≤ μ₀ の部分は B，CH' の部分は C，間の HH' の部分は A でおおわれる。 -/
theorem BC_covered_obtuse (hσ : 1 / 2 ≤ sin (θ / 2) ^ 2) (μ : ℝ) (hμ : μ ∈ Icc (0 : ℝ) 1) :
    Q θ (1 - μ) μ ≤ 1 / (4 * sin (θ / 2) ^ 2) ∨ Q θ (1 - μ - 1) μ ≤ 1 / (4 * sin (θ / 2) ^ 2) ∨
      Q θ (1 - μ) (μ - 1) ≤ 1 / (4 * sin (θ / 2) ^ 2) := by
  simp only [Q_eq]
  set σ := sin (θ / 2) ^ 2
  set μ₀ := 1 / (4 * σ) with hμ₀
  have hσ0 : 0 < σ := by linarith
  have h4 : 4 * σ * μ₀ = 1 := by rw [hμ₀]; field_simp
  have hμ₀2 : μ₀ ≤ 1 / 2 := by rw [hμ₀, div_le_iff₀ (by positivity)]; linarith
  have hμ₀0 : 0 < μ₀ := by positivity
  rcases le_total μ μ₀ with h₁ | h₁
  · right; left
    nlinarith [hμ.1, mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₁ hμ.1 hμ₀0.le) hσ0.le]
  rcases le_total (1 - μ₀) μ with h₂ | h₂
  · right; right
    have : 1 - μ ≤ μ₀ := by linarith
    nlinarith [hμ.2, mul_le_mul_of_nonneg_left (mul_le_mul this this (by linarith [hμ.2])
      hμ₀0.le) hσ0.le]
  · left
    -- μ(1 - μ) ≥ μ₀(1 - μ₀) から 1 - 4σμ(1 - μ) ≤ 1 - 4σμ₀(1 - μ₀) = μ₀
    have : μ₀ * (1 - μ₀) ≤ μ * (1 - μ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hσ0.le]

/-- 辺 AB の中点 E は A, B, C のいずれからも距離 1/2 以上なので，s ≥ 1/2。 -/
theorem quarter_le_of_sidesCovered (h : IsoTriangle A B C θ) {r : ℝ} (hr : 0 ≤ r)
    (hc : SidesCovered A B C r) : 1 / 4 ≤ r ^ 2 := by
  have hE := hc.1 ((mem_segment_AB (C := C)).2 ⟨1 / 2, by norm_num, rfl⟩)
  rw [mem_D_iff h hr] at hE
  simp only [Q_eq] at hE
  have := sq_nonneg (sin (θ / 2))
  rcases hE with hE | hE | hE <;> nlinarith

/-- σ ≤ 1/2 のとき，辺 BC の中点 F は B, C から距離 sin(θ/2)，A から距離 cos(θ/2) ≥ sin(θ/2)
なので，s ≥ sin(θ/2)。 -/
theorem sin_sq_le_of_sidesCovered (h : IsoTriangle A B C θ) (hσ : sin (θ / 2) ^ 2 ≤ 1 / 2)
    {r : ℝ} (hr : 0 ≤ r) (hc : SidesCovered A B C r) : sin (θ / 2) ^ 2 ≤ r ^ 2 := by
  have hF := hc.2.2 ((mem_segment_BC (A := A)).2 ⟨1 / 2, by norm_num, rfl⟩)
  rw [mem_D_iff h hr] at hF
  simp only [Q_eq] at hF
  rcases hF with hF | hF | hF <;> nlinarith

/-- σ ≥ 1/2 のとき，辺 BC 上の AH = BH となる点 H（BH = 1/(2 sin(θ/2))）は
A, B, C のいずれからも距離 1/(2 sin(θ/2)) 以上なので，s ≥ 1/(2 sin(θ/2))。 -/
theorem le_of_sidesCovered_obtuse (h : IsoTriangle A B C θ) (hσ : 1 / 2 ≤ sin (θ / 2) ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (hc : SidesCovered A B C r) : 1 / (4 * sin (θ / 2) ^ 2) ≤ r ^ 2 := by
  set σ := sin (θ / 2) ^ 2 with hσdef
  set μ₀ := 1 / (4 * σ) with hμ₀
  have hσ0 : 0 < σ := by linarith
  have h4 : 4 * σ * μ₀ = 1 := by rw [hμ₀]; field_simp
  have hμ₀2 : μ₀ ≤ 1 / 2 := by rw [hμ₀, div_le_iff₀ (by positivity)]; linarith
  have hμ₀0 : 0 < μ₀ := by positivity
  have hH := hc.2.2 ((mem_segment_BC (A := A)).2 ⟨μ₀, ⟨hμ₀0.le, by linarith⟩, rfl⟩)
  rw [mem_D_iff h hr] at hH
  simp only [Q_eq, ← hσdef] at hH
  rcases hH with hH | hH | hH
  · nlinarith
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : μ₀ ≤ 1 - μ₀)
      (by linarith : μ₀ ≤ 1 - μ₀) hμ₀0.le (by linarith)) hσ0.le]

/-! ### t について -/

/-- 点 P = (x, y) について，重み (1 - x - y, x, y) による距離の2乗の重みつき平均は
(1 - x - y)·AP² + x·BP² + y·CP² = x + y - AP²。 -/
theorem weighted_identity (θ x y : ℝ) :
    (1 - x - y) * Q θ x y + x * Q θ (x - 1) y + y * Q θ x (y - 1) = x + y - Q θ x y := by
  simp only [Q]
  ring

/-- Q は半正定値：Q(a, b) = cos²(θ/2)(a + b)² + sin²(θ/2)(a - b)² ≥ 0。 -/
theorem Q_nonneg (θ a b : ℝ) : 0 ≤ Q θ a b := by
  have h : Q θ a b = cos (θ / 2) ^ 2 * (a + b) ^ 2 + sin (θ / 2) ^ 2 * (a - b) ^ 2 := by
    rw [Q_eq]
    linear_combination (a + b) ^ 2 * (cos_sq_add_sin_sq (θ / 2)).symm
  rw [h]
  positivity

/-- 三角形の各点 P は A, B, C のいずれかとの距離の2乗が R² = 1/(4cos²(θ/2)) 以下
（R は外接円の半径）：外心 O = (R², R²) を用いると，重みつき平均は x + y - AP² = R² - OP² ≤ R²。 -/
theorem triangle_covered_acute (θ x y : ℝ) (hc : 0 < cos (θ / 2)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    Q θ x y ≤ 1 / (4 * cos (θ / 2) ^ 2) ∨ Q θ (x - 1) y ≤ 1 / (4 * cos (θ / 2) ^ 2) ∨
      Q θ x (y - 1) ≤ 1 / (4 * cos (θ / 2) ^ 2) := by
  set β := 1 / (4 * cos (θ / 2) ^ 2) with hβ
  have hβc : 4 * β * cos (θ / 2) ^ 2 = 1 := by rw [hβ]; field_simp
  -- x + y - Q(x, y) = β - Q(x - β, y - β) ≤ β
  have key : x + y - Q θ x y = β - Q θ (x - β) (y - β) := by
    simp only [Q, cos_eq]
    linear_combination (β - x - y) * hβc + 4 * β * (x + y - β) * sin_sq_add_cos_sq (θ / 2)
  have hw := weighted_identity θ x y
  have hO := Q_nonneg θ (x - β) (y - β)
  by_contra hcon
  push Not at hcon
  obtain ⟨h₁, h₂, h₃⟩ := hcon
  rcases (show 0 < 1 - x - y ∨ 0 < x ∨ 0 < y by
    by_contra h'; push Not at h'; linarith) with hp | hp | hp
  · nlinarith [mul_pos hp (sub_pos.2 h₁), mul_nonneg hx (sub_pos.2 h₂).le,
      mul_nonneg hy (sub_pos.2 h₃).le]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x - y) (sub_pos.2 h₁).le,
      mul_pos hp (sub_pos.2 h₂), mul_nonneg hy (sub_pos.2 h₃).le]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x - y) (sub_pos.2 h₁).le,
      mul_nonneg hx (sub_pos.2 h₂).le, mul_pos hp (sub_pos.2 h₃)]

/-- σ ≤ 1/2 のとき，外心 O = (β, β) は三角形に含まれ，A, B, C から等距離 R なので，t ≥ R。 -/
theorem le_of_triangleCovered_acute (h : IsoTriangle A B C θ) (hc : 0 < cos (θ / 2))
    (hσ : sin (θ / 2) ^ 2 ≤ 1 / 2) {r : ℝ} (hr : 0 ≤ r) (hcov : TriangleCovered A B C r) :
    1 / (4 * cos (θ / 2) ^ 2) ≤ r ^ 2 := by
  set β := 1 / (4 * cos (θ / 2) ^ 2) with hβ
  have hβc : 4 * β * cos (θ / 2) ^ 2 = 1 := by rw [hβ]; field_simp
  have hsc := sin_sq_add_cos_sq (θ / 2)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : 2 * β ≤ 1 := by
    rw [hβ, ← sub_nonneg]
    have : 1 - 2 * (1 / (4 * cos (θ / 2) ^ 2)) = (2 * cos (θ / 2) ^ 2 - 1) /
      (2 * cos (θ / 2) ^ 2) := by field_simp; ring
    rw [this]
    apply div_nonneg <;> nlinarith
  have hO := hcov (pt_diag_mem_convexHull hβ0 hβ1)
  rw [mem_D_iff h hr] at hO
  simp only [Q_eq] at hO
  have hβ' : 4 * β ^ 2 * (1 - sin (θ / 2) ^ 2) = β := by
    linear_combination β * hβc - 4 * β ^ 2 * hsc
  rcases hO with hO | hO | hO <;> nlinarith

/-- 三角形 ABH（H = (1 - μ₀, μ₀)，AH = BH = √μ₀）内の点は A または B との距離の2乗が μ₀ 以下：
重みつき平均の恒等式を H を基準に用いる。 -/
theorem triangle_ABH {σ μ₀ x y : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (h4 : 4 * σ * μ₀ = 1)
    (hμ₀ : 0 < μ₀) (hy : 0 ≤ y) (hxy : x + y ≤ 1) (hreg : y * (1 - μ₀) ≤ μ₀ * x) :
    (x + y) ^ 2 - 4 * σ * x * y ≤ μ₀ ∨ (x - 1 + y) ^ 2 - 4 * σ * (x - 1) * y ≤ μ₀ := by
  set qA := (x + y) ^ 2 - 4 * σ * x * y
  set qB := (x - 1 + y) ^ 2 - 4 * σ * (x - 1) * y
  set qH := (x - (1 - μ₀) + (y - μ₀)) ^ 2 - 4 * σ * (x - (1 - μ₀)) * (y - μ₀)
  have hqH : 0 ≤ qH := by
    have e : qH = (1 - σ) * (x - (1 - μ₀) + (y - μ₀)) ^ 2 + σ * (x - (1 - μ₀) - (y - μ₀)) ^ 2 := by
      ring
    rw [e]
    have : 0 ≤ 1 - σ := by linarith
    positivity
  -- μ₀(1 - x - y)(AP² - μ₀) + (μ₀x - (1 - μ₀)y)(BP² - μ₀) + (y + μ₀)·HP² = 0
  have key : μ₀ * (1 - x - y) * (qA - μ₀) + (μ₀ * x - (1 - μ₀) * y) * (qB - μ₀) +
      (y + μ₀) * qH = 0 := by
    have hσ' : σ = 1 / (4 * μ₀) := by field_simp; linarith
    simp only [qA, qB, qH, hσ']
    field_simp
    ring
  by_contra hcon
  push Not at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  have t₁ : 0 ≤ μ₀ * (1 - x - y) * (qA - μ₀) :=
    mul_nonneg (mul_nonneg hμ₀.le (by linarith)) (by linarith)
  have t₂ : 0 ≤ (μ₀ * x - (1 - μ₀) * y) * (qB - μ₀) := mul_nonneg (by linarith) (by linarith)
  have t₃ : 0 ≤ (y + μ₀) * qH := mul_nonneg (by linarith) hqH
  -- 各項は 0。1 - x - y > 0 または μ₀x > (1 - μ₀)y なら矛盾，そうでなければ P = H
  rcases (lt_or_eq_of_le (by linarith : 0 ≤ 1 - x - y)) with ha | ha
  · nlinarith [mul_pos (mul_pos hμ₀ ha) (sub_pos.2 h₁)]
  rcases (lt_or_eq_of_le (by linarith : 0 ≤ μ₀ * x - (1 - μ₀) * y)) with hb | hb
  · nlinarith [mul_pos hb (sub_pos.2 h₂)]
  have hx'' : x = 1 - y := by linarith
  rw [hx''] at hb
  have hy' : y = μ₀ := by linarith
  have hx' : x = 1 - μ₀ := by linarith
  simp only [qA, hx', hy'] at h₁
  nlinarith

/-- σ ≥ 1/2 のとき，三角形の各点は A, B, C のいずれかとの距離の2乗が μ₀ = 1/(4σ) 以下：
三角形を ABH, AHH', AH'C に分けると，それぞれ {A, B}, {A}, {A, C} でおおわれる。 -/
theorem triangle_covered_obtuse (θ x y : ℝ) (hσ : 1 / 2 ≤ sin (θ / 2) ^ 2) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    Q θ x y ≤ 1 / (4 * sin (θ / 2) ^ 2) ∨ Q θ (x - 1) y ≤ 1 / (4 * sin (θ / 2) ^ 2) ∨
      Q θ x (y - 1) ≤ 1 / (4 * sin (θ / 2) ^ 2) := by
  simp only [Q_eq]
  set σ := sin (θ / 2) ^ 2
  set μ₀ := 1 / (4 * σ) with hμ₀
  have hσ0 : 0 < σ := by linarith
  have h4 : 4 * σ * μ₀ = 1 := by rw [hμ₀]; field_simp
  have hμ₀2 : μ₀ ≤ 1 / 2 := by rw [hμ₀, div_le_iff₀ (by positivity)]; linarith
  have hμ₀0 : 0 < μ₀ := by positivity
  by_cases h₁ : y * (1 - μ₀) ≤ μ₀ * x
  · -- 三角形 ABH
    rcases triangle_ABH hσ0 (sin_sq_le_one _) h4 hμ₀0 hy hxy h₁ with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_cases h₂ : x * (1 - μ₀) ≤ μ₀ * y
  · -- 三角形 AH'C（x, y を入れかえて ABH の場合に帰着）
    rcases triangle_ABH hσ0 (sin_sq_le_one _) h4 hμ₀0 hx (by linarith) h₂ with h | h
    · left; linarith
    · right; right; linarith
  · -- 三角形 AHH'：xy ≥ μ₀(1 - μ₀)(x + y)² より AP² ≤ μ₀(x + y)² ≤ μ₀
    push Not at h₁ h₂
    left
    have hxy' : μ₀ * (1 - μ₀) * (x + y) ^ 2 ≤ x * y := by
      nlinarith [mul_pos (sub_pos.2 h₁) (sub_pos.2 h₂)]
    have h1 : (x + y) ^ 2 ≤ 1 := by nlinarith
    have e : 4 * σ * (μ₀ * (1 - μ₀) * (x + y) ^ 2) = (1 - μ₀) * (x + y) ^ 2 := by
      linear_combination ((1 - μ₀) * (x + y) ^ 2) * h4
    nlinarith [mul_le_mul_of_nonneg_left hxy' hσ0.le, mul_le_mul_of_nonneg_left h1 hμ₀0.le]

/-! ### 主定理 -/

/-- 一般の θ に対する s と t（模範解答 (3) の [i]〜[iii]）。
θ ≤ π/3 で s = 1/2，π/3 ≤ θ ≤ π/2 で s = sin(θ/2)，π/2 ≤ θ で s = 1/(2 sin(θ/2))。
θ ≤ π/2 で t = 1/(2 cos(θ/2))，π/2 ≤ θ で t = 1/(2 sin(θ/2))。 -/
theorem isLeast_s_t (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < π) (A B C : Plane) (h : IsoTriangle A B C θ) :
    IsLeast {r | 0 < r ∧ SidesCovered A B C r}
        (if θ ≤ π / 3 then 1 / 2
          else if θ ≤ π / 2 then sin (θ / 2) else 1 / (2 * sin (θ / 2))) ∧
      IsLeast {r | 0 < r ∧ TriangleCovered A B C r}
        (if θ ≤ π / 2 then 1 / (2 * cos (θ / 2)) else 1 / (2 * sin (θ / 2))) := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsc := sin_sq_add_cos_sq (θ / 2)
  have hs1 : sin (θ / 2) ≤ 1 := sin_le_one _
  -- θ と π/3, π/2 の大小を σ = sin²(θ/2) と 1/4, 1/2 の大小に言いかえる
  have h6 : sin (π / 3 / 2) = 1 / 2 := by rw [show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]
  have h4 : sin (π / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have hpos2 : 0 < sin (π / 2 / 2) := by
    rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]; positivity
  have hle (α : ℝ) (hα : α ≤ π) (hθα : θ ≤ α) := sin_half_le hθ₀ hθα hα
  have hge (α : ℝ) (hα : 0 < α) (hθα : α ≤ θ) := sin_half_le (θ := α) hα hθα hθ₁.le
  -- 1/(2 sin(θ/2))² = 1/(4σ)，1/(2 cos(θ/2))² = 1/(4 cos²(θ/2))
  have es : (1 / (2 * sin (θ / 2))) ^ 2 = 1 / (4 * sin (θ / 2) ^ 2) := by field_simp; ring
  have ec : (1 / (2 * cos (θ / 2))) ^ 2 = 1 / (4 * cos (θ / 2) ^ 2) := by field_simp; ring
  have hs' : 1 / 2 ≤ 1 / (2 * sin (θ / 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  -- s が最小であることは，r < s のとき D_r に含まれない点があることから従う
  have least {m : ℝ} {Cov : ℝ → Prop} (hm : 0 < m) (hmem : Cov m)
      (hlow : ∀ r, 0 ≤ r → Cov r → m ^ 2 ≤ r ^ 2) : IsLeast {r | 0 < r ∧ Cov r} m :=
    ⟨⟨hm, hmem⟩, fun r ⟨hr, hcov⟩ ↦ (sq_le_sq₀ hm.le hr.le).1 (hlow r hr.le hcov)⟩
  constructor
  · split_ifs with h₁ h₂
    · -- [i] 0 < θ ≤ π/3：s = 1/2
      have : sin (θ / 2) ≤ 1 / 2 := h6 ▸ hle _ (by linarith [pi_pos]) h₁
      refine least (by norm_num) (sidesCovered_of h le_rfl (BC_covered_of_le (by nlinarith)))
        fun r hr hcov ↦ by nlinarith [quarter_le_of_sidesCovered h hr hcov]
    · -- [ii] π/3 ≤ θ ≤ π/2：s = sin(θ/2)
      have : 1 / 2 ≤ sin (θ / 2) := h6 ▸ hge _ (by linarith [pi_pos]) (by linarith)
      have : sin (θ / 2) ^ 2 ≤ 1 / 2 := h4 ▸ pow_le_pow_left₀ hs.le (hle _ (by linarith) h₂) 2
      exact least hs (sidesCovered_of h (by linarith) (BC_covered_of_le le_rfl))
        fun r hr hcov ↦ sin_sq_le_of_sidesCovered h this hr hcov
    · -- [iii] π/2 ≤ θ < π：s = 1/(2 sin(θ/2))
      have hσ : 1 / 2 ≤ sin (θ / 2) ^ 2 :=
        h4 ▸ pow_le_pow_left₀ hpos2.le (hge _ (by linarith [pi_pos]) (by linarith)) 2
      refine least (by positivity) (sidesCovered_of h hs' ?_) fun r hr hcov ↦ ?_
      · rw [es]; exact BC_covered_obtuse hσ
      · rw [es]; exact le_of_sidesCovered_obtuse h hσ hr hcov
  · split_ifs with h₂
    · -- θ ≤ π/2：t = R = 1/(2 cos(θ/2))
      have hσ : sin (θ / 2) ^ 2 ≤ 1 / 2 := h4 ▸ pow_le_pow_left₀ hs.le (hle _ (by linarith) h₂) 2
      refine least (by positivity) (fun P hP ↦ ?_) fun r hr hcov ↦ ?_
      · obtain ⟨x, y, hx, hy, hxy, rfl⟩ := exists_of_mem_convexHull hP
        rw [mem_D_iff h (by positivity), ec]
        exact triangle_covered_acute θ x y hc hx hy hxy
      · rw [ec]; exact le_of_triangleCovered_acute h hc hσ hr hcov
    · -- θ ≥ π/2：t = s = 1/(2 sin(θ/2))（辺が含まれることは三角形が含まれるための必要条件）
      have hσ : 1 / 2 ≤ sin (θ / 2) ^ 2 :=
        h4 ▸ pow_le_pow_left₀ hpos2.le (hge _ (by linarith [pi_pos]) (by linarith)) 2
      refine least (by positivity) (fun P hP ↦ ?_) fun r hr hcov ↦ ?_
      · obtain ⟨x, y, hx, hy, hxy, rfl⟩ := exists_of_mem_convexHull hP
        rw [mem_D_iff h (by positivity), es]
        exact triangle_covered_obtuse θ x y hσ hx hy hxy
      · have hsides : SidesCovered A B C r := by
          have hA : A ∈ ({A, B, C} : Set Plane) := by simp
          have hB : B ∈ ({A, B, C} : Set Plane) := by simp
          have hC : C ∈ ({A, B, C} : Set Plane) := by simp
          exact ⟨(segment_subset_convexHull hA hB).trans hcov,
            (segment_subset_convexHull hA hC).trans hcov,
            (segment_subset_convexHull hB hC).trans hcov⟩
        rw [es]; exact le_of_sidesCovered_obtuse h hσ hr hsides

/-- (1) ∠BAC = π/3 のとき s = 1/2, t = √3/3。 -/
theorem part1 (A B C : Plane) (h : IsoTriangle A B C (π / 3)) :
    IsLeast {r | 0 < r ∧ SidesCovered A B C r} (1 / 2) ∧
      IsLeast {r | 0 < r ∧ TriangleCovered A B C r} (√3 / 3) := by
  have := isLeast_s_t (π / 3) (by positivity) (by linarith [pi_pos]) A B C h
  rw [ite_eq_left le_rfl, ite_eq_left (by linarith [pi_pos]), show π / 3 / 2 = π / 6 by ring,
    cos_pi_div_six] at this
  convert this using 2
  field_simp
  rw [sq_sqrt (by norm_num)]

/-- (2) ∠BAC = 2π/3 のとき s = t = √3/3。 -/
theorem part2 (A B C : Plane) (h : IsoTriangle A B C (2 * π / 3)) :
    IsLeast {r | 0 < r ∧ SidesCovered A B C r} (√3 / 3) ∧
      IsLeast {r | 0 < r ∧ TriangleCovered A B C r} (√3 / 3) := by
  have := isLeast_s_t (2 * π / 3) (by positivity) (by linarith [pi_pos]) A B C h
  rw [ite_eq_right (by linarith [pi_pos]), ite_eq_right (by linarith [pi_pos]),
    ite_eq_right (by linarith [pi_pos]),
    show 2 * π / 3 / 2 = π / 3 by ring, sin_pi_div_three] at this
  have e : 1 / (2 * (√3 / 2)) = √3 / 3 := by
    field_simp
    rw [sq_sqrt (by norm_num)]
  rwa [e] at this

/-- (3) 一般の θ に対する s と t。
θ ≤ π/3 で s = 1/2，π/3 ≤ θ ≤ π/2 で s = sin(θ/2)，π/2 ≤ θ で s = 1/(2 sin(θ/2))。
θ ≤ π/2 で t = 1/(2 cos(θ/2))，π/2 ≤ θ で t = 1/(2 sin(θ/2))。 -/
theorem part3 (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < π) (A B C : Plane) (h : IsoTriangle A B C θ) :
    IsLeast {r | 0 < r ∧ SidesCovered A B C r}
        (if θ ≤ π / 3 then 1 / 2
          else if θ ≤ π / 2 then sin (θ / 2) else 1 / (2 * sin (θ / 2))) ∧
      IsLeast {r | 0 < r ∧ TriangleCovered A B C r}
        (if θ ≤ π / 2 then 1 / (2 * cos (θ / 2)) else 1 / (2 * sin (θ / 2))) :=
  isLeast_s_t θ hθ₀ hθ₁ A B C h

end NyushiMath.Tokyo.Y2025.Humanities.Problem02
