module

public import Mathlib
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 慶應義塾大学 2025年度入試 経済学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem05

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Space := !₂[0, 0, 0]

/-- 点 M(4, 0, 0)。 -/
noncomputable def M : Space := !₂[4, 0, 0]

/-- 球面 C：中心 O，半径 1。 -/
noncomputable def C : Set Space := Metric.sphere O 1

/-- 球面 D：中心 M，半径 2。 -/
noncomputable def D : Set Space := Metric.sphere M 2

/-- xy 平面：z 座標が 0 の点全体。 -/
def xyPlane : Set Space := {X | X 2 = 0}

/-- zx 平面：y 座標が 0 の点全体。 -/
def zxPlane : Set Space := {X | X 1 = 0}

/-- (1) の直線：xy 平面上の直線 y = px + q。 -/
def lineXY (p q : ℝ) : Set Space := {X | X ∈ xyPlane ∧ X 1 = p * X 0 + q}

/-- (2) の直線：zx 平面上の直線 z = rx + s。 -/
def lineZX (r s : ℝ) : Set Space := {X | X ∈ zxPlane ∧ X 2 = r * X 0 + s}

/-- (1) の条件：直線 y = px + q は，C と xy 平面が交わってできる円と点 A₁ で接し（共有点は A₁
だけ），D と xy 平面が交わってできる円と点 A₂ で接し，0 < p < 1。 -/
def IsTangentXY (p q : ℝ) (A₁ A₂ : Space) : Prop :=
  lineXY p q ∩ (C ∩ xyPlane) = {A₁} ∧ lineXY p q ∩ (D ∩ xyPlane) = {A₂} ∧ 0 < p ∧ p < 1

/-- (2) の条件：直線 z = rx + s は，C と zx 平面が交わってできる円と点 B₁ で接し（共有点は B₁
だけ），D と zx 平面が交わってできる円と点 B₂ で接し，r < -1。 -/
def IsTangentZX (r s : ℝ) (B₁ B₂ : Space) : Prop :=
  lineZX r s ∩ (C ∩ zxPlane) = {B₁} ∧ lineZX r s ∩ (D ∩ zxPlane) = {B₂} ∧ r < -1

/-- 3点 A₁，A₂，E を通る平面 α。 -/
noncomputable def α (A₁ A₂ E : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A₁, A₂, E}

/-- 3点 B₁，B₂，F を通る平面 β。 -/
noncomputable def β (B₁ B₂ F : Space) : AffineSubspace ℝ Space := affineSpan ℝ {B₁, B₂, F}

/-- α と β が交わってできる直線 ℓ。 -/
noncomputable def ℓ (A₁ A₂ E B₁ B₂ F : Space) : Set Space := α A₁ A₂ E ∩ β B₁ B₂ F

/-- (3)(4) の設定：A₁，A₂ は (1) の接点，B₁，B₂ は (2) の接点，A₁E→ = (0, 0, 1)，
B₁F→ = (0, 1, 0)，G は ℓ と xy 平面の交点，H は ℓ と zx 平面の交点。 -/
def Setting (A₁ A₂ E B₁ B₂ F G H : Space) : Prop :=
  (∃ p q, IsTangentXY p q A₁ A₂) ∧ (∃ r s, IsTangentZX r s B₁ B₂) ∧
    E - A₁ = !₂[0, 0, 1] ∧ F - B₁ = !₂[0, 1, 0] ∧
    G ∈ ℓ A₁ A₂ E B₁ B₂ F ∧ G ∈ xyPlane ∧
    H ∈ ℓ A₁ A₂ E B₁ B₂ F ∧ H ∈ zxPlane

/-- (4) の点 T：OT→ = OG→ + t GH→ を満たす点。 -/
noncomputable def T (G H : Space) (t : ℝ) : Space := O + ((G - O) + t • (H - G))

/-- (4) の △OMT の面積：3頂点の凸包の面積（2次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def area (G H : Space) (t : ℝ) : ℝ :=
  (μHE[2] (convexHull ℝ {O, M, T G H t})).toReal

/-- xy 平面上の直線 y = px + q と，中心 (x₀, 0, 0)，半径 r の球面が xy 平面と交わってできる円の共有点が
A だけであることは，座標平面の直線 y = px + q と円 (x - x₀)² + y² = r² の共有点が1点 Q だけで，
A がその点であること。 -/
theorem tangentXY_iff (p q x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) (A : Space) :
    lineXY p q ∩ (Metric.sphere !₂[x₀, 0, 0] r ∩ xyPlane) = {A} ↔
      ∃ Q : ℝ × ℝ, {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - 0) ^ 2 = r ^ 2} = {Q} ∧ A = !₂[Q.1, Q.2, 0] := by
  have hinj : Function.Injective (fun Z : ℝ × ℝ ↦ (!₂[Z.1, Z.2, 0] : Space)) := fun Z W h ↦ by
    obtain ⟨h₁, h₂, _⟩ := NyushiMath.vec_eq_iff_fin_three.1 h
    exact Prod.ext h₁ h₂
  have himg : lineXY p q ∩ (Metric.sphere !₂[x₀, 0, 0] r ∩ xyPlane) =
      (fun Z : ℝ × ℝ ↦ (!₂[Z.1, Z.2, 0] : Space)) '' ({Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - 0) ^ 2 = r ^ 2}) := by
    ext X
    simp only [lineXY, xyPlane, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image,
      Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, NyushiMath.dist_sq_eq_fin_three]
    constructor
    · rintro ⟨⟨h₂, h₁⟩, h, _⟩
      exact ⟨(X 0, X 1), ⟨h₁, by simpa [h₂] using h⟩,
        (NyushiMath.eq_vec_iff_fin_three.2 ⟨rfl, rfl, h₂⟩).symm⟩
    · rintro ⟨Z, ⟨h₁, h⟩, rfl⟩
      exact ⟨⟨by simp, by simpa using h₁⟩, by simpa using h, by simp⟩
  rw [himg]
  constructor
  · intro h
    obtain ⟨Q, -, hQ⟩ : A ∈ _ '' _ := h.symm ▸ Set.mem_singleton A
    refine ⟨Q, hinj.image_injective ?_, hQ.symm⟩
    rw [h, ← hQ, Set.image_singleton]
  · rintro ⟨Q, h, rfl⟩
    rw [h, Set.image_singleton]

/-- zx 平面上の直線 z = px + q と，中心 (x₀, 0, 0)，半径 r の球面が zx 平面と交わってできる円の共有点が
A だけであることは，座標平面の直線 y = px + q と円 (x - x₀)² + y² = r² の共有点が1点 Q だけで，
A がその点であること。 -/
theorem tangentZX_iff (p q x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) (A : Space) :
    lineZX p q ∩ (Metric.sphere !₂[x₀, 0, 0] r ∩ zxPlane) = {A} ↔
      ∃ Q : ℝ × ℝ, {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - 0) ^ 2 = r ^ 2} = {Q} ∧ A = !₂[Q.1, 0, Q.2] := by
  have hinj : Function.Injective (fun Z : ℝ × ℝ ↦ (!₂[Z.1, 0, Z.2] : Space)) := fun Z W h ↦ by
    obtain ⟨h₁, _, h₂⟩ := NyushiMath.vec_eq_iff_fin_three.1 h
    exact Prod.ext h₁ h₂
  have himg : lineZX p q ∩ (Metric.sphere !₂[x₀, 0, 0] r ∩ zxPlane) =
      (fun Z : ℝ × ℝ ↦ (!₂[Z.1, 0, Z.2] : Space)) '' ({Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - 0) ^ 2 = r ^ 2}) := by
    ext X
    simp only [lineZX, zxPlane, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image,
      Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, NyushiMath.dist_sq_eq_fin_three]
    constructor
    · rintro ⟨⟨h₂, h₁⟩, h, _⟩
      exact ⟨(X 0, X 2), ⟨h₁, by simpa [h₂] using h⟩,
        (NyushiMath.eq_vec_iff_fin_three.2 ⟨rfl, h₂, rfl⟩).symm⟩
    · rintro ⟨Z, ⟨h₁, h⟩, rfl⟩
      exact ⟨⟨by simp, by simpa using h₁⟩, by simpa using h, by simp⟩
  rw [himg]
  constructor
  · intro h
    obtain ⟨Q, -, hQ⟩ : A ∈ _ '' _ := h.symm ▸ Set.mem_singleton A
    refine ⟨Q, hinj.image_injective ?_, hQ.symm⟩
    rw [h, ← hQ, Set.image_singleton]
  · rintro ⟨Q, h, rfl⟩
    rw [h, Set.image_singleton]

/-- 直線 y = px + q が2円 x² + y² = 1，(x - 4)² + y² = 4 に接する条件（中心と直線の距離 = 半径）を
解くと，q = 4p，p² = 1/15 または q = -4p/3，p² = 9/7。 -/
theorem common_tangent_iff (p q : ℝ) :
    (|p * 0 - 0 + q| / √(p ^ 2 + 1) = 1 ∧ |p * 4 - 0 + q| / √(p ^ 2 + 1) = 2) ↔
      (q = 4 * p ∧ p ^ 2 = 1 / 15) ∨ (q = -4 / 3 * p ∧ p ^ 2 = 9 / 7) := by
  have hs : 0 < √(p ^ 2 + 1) := by positivity
  have hsq : √(p ^ 2 + 1) ^ 2 = p ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [div_eq_iff hs.ne', div_eq_iff hs.ne', one_mul, ← sq_eq_sq₀ (abs_nonneg (p * 0 - 0 + q)) hs.le,
    ← sq_eq_sq₀ (abs_nonneg (p * 4 - 0 + q)) (by positivity), mul_pow, sq_abs, sq_abs, hsq]
  constructor
  · rintro ⟨h₁, h₂⟩
    -- √(p² + 1) を消去すると |4p + q| = 2|q|
    have h : (q - 4 * p) * (q - -4 / 3 * p) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · have hq : q = 4 * p := by linarith
      subst hq
      exact .inl ⟨rfl, by linarith⟩
    · have hq : q = -4 / 3 * p := by linarith
      subst hq
      exact .inr ⟨rfl, by linarith⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> constructor <;> linarith

/-- (1) の接線の条件は，距離の条件から得た q = 4p，p² = 1/15 または q = -4p/3，p² = 9/7 と
0 < p < 1。 -/
theorem exists_isTangentXY_iff (p q : ℝ) :
    (∃ A₁ A₂, IsTangentXY p q A₁ A₂) ↔
      ((q = 4 * p ∧ p ^ 2 = 1 / 15) ∨ (q = -4 / 3 * p ∧ p ^ 2 = 9 / 7)) ∧ 0 < p ∧ p < 1 := by
  rw [← common_tangent_iff]
  unfold IsTangentXY C D O M
  simp only [tangentXY_iff p q _ zero_le_one, tangentXY_iff p q _ zero_le_two,
    NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_one,
    NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_two]
  constructor
  · rintro ⟨_, _, ⟨_, ⟨h₁, _⟩, _⟩, ⟨_, ⟨h₂, _⟩, _⟩, hp⟩
    exact ⟨⟨h₁, h₂⟩, hp⟩
  · rintro ⟨⟨h₁, h₂⟩, hp⟩
    exact ⟨_, _, ⟨_, ⟨h₁, rfl⟩, rfl⟩, ⟨_, ⟨h₂, rfl⟩, rfl⟩, hp⟩

/-- (2) の接線の条件は，(1) と同様に，s = 4r，r² = 1/15 または s = -4r/3，r² = 9/7 と r < -1。 -/
theorem exists_isTangentZX_iff (r s : ℝ) :
    (∃ B₁ B₂, IsTangentZX r s B₁ B₂) ↔
      ((s = 4 * r ∧ r ^ 2 = 1 / 15) ∨ (s = -4 / 3 * r ∧ r ^ 2 = 9 / 7)) ∧ r < -1 := by
  rw [← common_tangent_iff]
  unfold IsTangentZX C D O M
  simp only [tangentZX_iff r s _ zero_le_one, tangentZX_iff r s _ zero_le_two,
    NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_one,
    NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_two]
  constructor
  · rintro ⟨_, _, ⟨_, ⟨h₁, _⟩, _⟩, ⟨_, ⟨h₂, _⟩, _⟩, hr⟩
    exact ⟨⟨h₁, h₂⟩, hr⟩
  · rintro ⟨⟨h₁, h₂⟩, hr⟩
    exact ⟨_, _, ⟨_, ⟨h₁, rfl⟩, rfl⟩, ⟨_, ⟨h₂, rfl⟩, rfl⟩, hr⟩

/-- p = 1/√15，q = 4/√15 の直線は (1) の条件を満たす。 -/
theorem exists_isTangentXY : ∃ A₁ A₂, IsTangentXY (1 / √15) (4 / √15) A₁ A₂ := by
  refine (exists_isTangentXY_iff _ _).2 ⟨.inl ⟨by ring, ?_⟩, by positivity, ?_⟩
  · rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
  · rw [div_lt_one (by positivity), Real.lt_sqrt zero_le_one]
    norm_num

/-- r = -3/√7，s = 4/√7 の直線は (2) の条件を満たす。 -/
theorem exists_isTangentZX : ∃ B₁ B₂, IsTangentZX (-3 / √7) (4 / √7) B₁ B₂ := by
  refine (exists_isTangentZX_iff _ _).2 ⟨.inr ⟨by ring, ?_⟩, ?_⟩
  · rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [div_lt_iff₀ (by positivity)]
    have : √7 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith

/-- 傾きが正で p² = 1/15 なら p = 1/√15。 -/
theorem eq_of_sq_eq {p : ℝ} (hp : 0 < p) (h : p ^ 2 = 1 / 15) : p = 1 / √15 := by
  rw [← Real.sqrt_sq hp.le, h, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- 傾きが負で r² = 9/7 なら r = -3/√7。 -/
theorem eq_neg_of_sq_eq {r : ℝ} (hr : r < 0) (h : r ^ 2 = 9 / 7) : r = -3 / √7 := by
  have h' : -r = 3 / √7 := by
    rw [← Real.sqrt_sq (neg_nonneg.2 hr.le), neg_sq, h, Real.sqrt_div (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [neg_div, ← h', neg_neg]

/-- 平面 α は，直線 A₁A₂ を含み xy 平面に垂直な平面 y = px + q。 -/
theorem mem_α_iff {p q : ℝ} {A₁ A₂ E : Space} (h : IsTangentXY p q A₁ A₂)
    (hE : E - A₁ = !₂[0, 0, 1]) (X : Space) : X ∈ α A₁ A₂ E ↔ X 1 = p * X 0 + q := by
  have hN : p ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨h₁, h₂, _⟩ := h
  obtain ⟨Q₁, hQ₁, rfl⟩ := (tangentXY_iff p q 0 zero_le_one A₁).1 h₁
  obtain ⟨Q₂, hQ₂, rfl⟩ := (tangentXY_iff p q 4 zero_le_two A₂).1 h₂
  have hl₁ : Q₁.2 = p * Q₁.1 + q := (Set.singleton_subset_iff.1 hQ₁.symm.subset).1
  have hl₂ : Q₂.2 = p * Q₂.1 + q := (Set.singleton_subset_iff.1 hQ₂.symm.subset).1
  -- 接点の x 座標の差は 4/(p² + 1) ≠ 0
  have hne : Q₂.1 - Q₁.1 ≠ 0 := by
    rw [((NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_one _).1 hQ₁).2,
      ((NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_two _).1 hQ₂).2]
    have : 4 - p * (p * 4 - 0 + q) / (p ^ 2 + 1) - (0 - p * (p * 0 - 0 + q) / (p ^ 2 + 1)) =
        4 / (p ^ 2 + 1) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [α, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  simp only [vsub_eq_sub, hE, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.eq_vec_iff_fin_three, PiLp.sub_apply]
  simp only [Matrix.cons_val]
  constructor
  · rintro ⟨u, v, h₀, h₁, _⟩
    linear_combination h₁ - p * h₀ + (1 - u) * hl₁ + u * hl₂
  · intro hX
    refine ⟨(X 0 - Q₁.1) / (Q₂.1 - Q₁.1), X 2, ?_, ?_, ?_⟩
    · field_simp
      ring
    · rw [hX, hl₁, hl₂]
      field_simp
      ring
    · ring

/-- 平面 β は，直線 B₁B₂ を含み zx 平面に垂直な平面 z = rx + s。 -/
theorem mem_β_iff {r s : ℝ} {B₁ B₂ F : Space} (h : IsTangentZX r s B₁ B₂)
    (hF : F - B₁ = !₂[0, 1, 0]) (X : Space) : X ∈ β B₁ B₂ F ↔ X 2 = r * X 0 + s := by
  have hN : r ^ 2 + 1 ≠ 0 := by positivity
  obtain ⟨h₁, h₂, _⟩ := h
  obtain ⟨Q₁, hQ₁, rfl⟩ := (tangentZX_iff r s 0 zero_le_one B₁).1 h₁
  obtain ⟨Q₂, hQ₂, rfl⟩ := (tangentZX_iff r s 4 zero_le_two B₂).1 h₂
  have hl₁ : Q₁.2 = r * Q₁.1 + s := (Set.singleton_subset_iff.1 hQ₁.symm.subset).1
  have hl₂ : Q₂.2 = r * Q₂.1 + s := (Set.singleton_subset_iff.1 hQ₂.symm.subset).1
  -- 接点の x 座標の差は 4/(r² + 1) ≠ 0
  have hne : Q₂.1 - Q₁.1 ≠ 0 := by
    rw [((NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_one _).1 hQ₁).2,
      ((NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ zero_le_two _).1 hQ₂).2]
    have : 4 - r * (r * 4 - 0 + s) / (r ^ 2 + 1) - (0 - r * (r * 0 - 0 + s) / (r ^ 2 + 1)) =
        4 / (r ^ 2 + 1) := by
      field_simp
      ring
    rw [this]
    positivity
  rw [β, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  simp only [vsub_eq_sub, hF, NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.eq_vec_iff_fin_three, PiLp.sub_apply]
  simp only [Matrix.cons_val]
  constructor
  · rintro ⟨u, v, h₀, _, h₁⟩
    linear_combination h₁ - r * h₀ + (1 - u) * hl₁ + u * hl₂
  · intro hX
    refine ⟨(X 0 - Q₁.1) / (Q₂.1 - Q₁.1), X 1, ?_, ?_, ?_⟩
    · field_simp
      ring
    · ring
    · rw [hX, hl₁, hl₂]
      field_simp
      ring

/-- (1)(2) から，ℓ の方程式は y = x/√15 + 4/√15，z = -3x/√7 + 4/√7。 -/
theorem mem_ℓ_iff {A₁ A₂ E B₁ B₂ F : Space} (h₁ : IsTangentXY (1 / √15) (4 / √15) A₁ A₂)
    (h₂ : IsTangentZX (-3 / √7) (4 / √7) B₁ B₂) (hE : E - A₁ = !₂[0, 0, 1])
    (hF : F - B₁ = !₂[0, 1, 0]) (X : Space) :
    X ∈ ℓ A₁ A₂ E B₁ B₂ F ↔
      X 1 = 1 / √15 * X 0 + 4 / √15 ∧ X 2 = -3 / √7 * X 0 + 4 / √7 := by
  rw [ℓ, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, mem_α_iff h₁ hE, mem_β_iff h₂ hF]

/-- 設定を満たす点の組が存在する。 -/
theorem exists_setting : ∃ A₁ A₂ E B₁ B₂ F G H : Space, Setting A₁ A₂ E B₁ B₂ F G H := by
  obtain ⟨A₁, A₂, hA⟩ := exists_isTangentXY
  obtain ⟨B₁, B₂, hB⟩ := exists_isTangentZX
  have hE : A₁ + !₂[0, 0, 1] - A₁ = !₂[0, 0, 1] := add_sub_cancel_left _ _
  have hF : B₁ + !₂[0, 1, 0] - B₁ = !₂[0, 1, 0] := add_sub_cancel_left _ _
  refine ⟨A₁, A₂, _, B₁, B₂, _, !₂[4 / 3, 16 / (3 * √15), 0], !₂[-4, 0, 16 / √7],
    ⟨_, _, hA⟩, ⟨_, _, hB⟩, hE, hF, (mem_ℓ_iff hA hB hE hF _).2 ⟨?_, ?_⟩, ?_,
    (mem_ℓ_iff hA hB hE hF _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals simp only [xyPlane, zxPlane, Set.mem_ofPred_eq, Matrix.cons_val]
  all_goals
    field_simp
    ring

/-- (1) 条件を満たす p，q の値は p = 1/√15，q = 4/√15。 -/
theorem part1 (p q : ℝ) :
    (∃ A₁ A₂, IsTangentXY p q A₁ A₂) ↔ p = 1 / √15 ∧ q = 4 / √15 := by
  constructor
  · intro h
    obtain ⟨⟨hq, hp⟩ | ⟨_, hp⟩, h₀, h₁⟩ := (exists_isTangentXY_iff p q).1 h
    · have := eq_of_sq_eq h₀ hp
      exact ⟨this, by rw [hq, this]; ring⟩
    · -- 0 < p < 1 より p² < 1
      nlinarith
  · rintro ⟨rfl, rfl⟩
    exact exists_isTangentXY

/-- (2) 条件を満たす r，s の値は r = -3/√7，s = 4/√7。 -/
theorem part2 (r s : ℝ) :
    (∃ B₁ B₂, IsTangentZX r s B₁ B₂) ↔ r = -3 / √7 ∧ s = 4 / √7 := by
  constructor
  · intro h
    obtain ⟨⟨_, hr⟩ | ⟨hs, hr⟩, h₁⟩ := (exists_isTangentZX_iff r s).1 h
    · -- r < -1 より r² > 1
      nlinarith
    · have := eq_neg_of_sq_eq (by linarith) hr
      exact ⟨this, by rw [hs, this]; ring⟩
  · rintro ⟨rfl, rfl⟩
    exact exists_isTangentZX

/-- 設定の ℓ は，(1)(2) の値による直線 y = x/√15 + 4/√15，z = -3x/√7 + 4/√7。 -/
theorem Setting.mem_ℓ_iff {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H)
    (X : Space) : X ∈ ℓ A₁ A₂ E B₁ B₂ F ↔
      X 1 = 1 / √15 * X 0 + 4 / √15 ∧ X 2 = -3 / √7 * X 0 + 4 / √7 := by
  obtain ⟨⟨p, q, hA⟩, ⟨r, s, hB⟩, hE, hF, _⟩ := h
  obtain ⟨rfl, rfl⟩ := (part1 p q).1 ⟨_, _, hA⟩
  obtain ⟨rfl, rfl⟩ := (part2 r s).1 ⟨_, _, hB⟩
  exact Problem05.mem_ℓ_iff hA hB hE hF X

/-- (3) G の座標は (4/3, 16/(3√15), 0)。 -/
theorem part3 {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) :
    G = !₂[4 / 3, 16 / (3 * √15), 0] := by
  obtain ⟨h₁, h₂⟩ := (h.mem_ℓ_iff G).1 h.2.2.2.2.1
  have hG : G 2 = 0 := h.2.2.2.2.2.1
  -- z = 0 を代入して x = 4/3
  have h₀ : G 0 = 4 / 3 := by
    rw [hG] at h₂
    field_simp at h₂
    linarith
  refine NyushiMath.eq_vec_iff_fin_three.2 ⟨h₀, ?_, hG⟩
  rw [h₁, h₀]
  field_simp
  ring

/-- H の座標は (-4, 0, 16/√7)（ℓ の方程式に y = 0 を代入）。 -/
theorem eq_H {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) :
    H = !₂[-4, 0, 16 / √7] := by
  obtain ⟨h₁, h₂⟩ := (h.mem_ℓ_iff H).1 h.2.2.2.2.2.2.1
  have hH : H 1 = 0 := h.2.2.2.2.2.2.2
  have h₀ : H 0 = -4 := by
    rw [hH] at h₁
    field_simp at h₁
    linarith
  refine NyushiMath.eq_vec_iff_fin_three.2 ⟨h₀, hH, ?_⟩
  rw [h₂, h₀]
  ring

/-- T の座標は ((4 - 16t)/3, 16(1 - t)/(3√15), 16t/√7)。 -/
theorem T_eq {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) (t : ℝ) :
    T G H t = !₂[(4 - 16 * t) / 3, 16 * (1 - t) / (3 * √15), 16 * t / √7] := by
  rw [T, part3 h, eq_H h, O]
  simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
  refine ⟨by ring, ?_, by ring⟩
  field_simp
  ring

/-- T から x 軸に下ろした垂線の足を U とすると，△OMT の面積は ½ OM · TU = 2TU。 -/
theorem area_eq (G H : Space) (t : ℝ) :
    area G H t = 2 * dist (T G H t) !₂[T G H t 0, 0, 0] := by
  have hU : (!₂[T G H t 0, 0, 0] : Space) ∈ line[ℝ, O, M] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨T G H t 0 / 4, ?_⟩
    rw [AffineMap.lineMap_apply_module', O, M]
    simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨by ring, by ring, by ring⟩
  have hperp : inner ℝ (T G H t - !₂[T G H t 0, 0, 0]) (M - O) = 0 := by
    simp [NyushiMath.inner_eq_fin_three, M, O]
  have hOM : dist O M = 4 := by
    rw [O, M, NyushiMath.vec_dist_fin_three, show (0 - 4 : ℝ) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 =
      4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hset : ({O, M, T G H t} : Set Space) = {T G H t, O, M} := by
    rw [Set.pair_comm M, Set.insert_comm]
  rw [area, hset, NyushiMath.area_triangle_infDist_hausdorff,
    NyushiMath.infDist_line_eq_dist hU hperp, hOM]
  ring

/-- TU² を t で平方完成すると (256/945){142(t - 7/142)² + 945/142}。 -/
theorem dist_sq_eq {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) (t : ℝ) :
    dist (T G H t) !₂[T G H t 0, 0, 0] ^ 2 =
      256 / 945 * (142 * (t - 7 / 142) ^ 2 + 945 / 142) := by
  have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [T_eq h, NyushiMath.dist_sq_eq_fin_three]
  simp only [Matrix.cons_val, sub_zero, sub_self, div_pow, mul_pow, h15, h7]
  ring

/-- (4) △OMT の面積が最小となる t の値は t = 7/142。 -/
theorem part4 {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) (t : ℝ) :
    (∀ u, area G H t ≤ area G H u) ↔ t = 7 / 142 := by
  -- 面積の大小は TU² の大小，つまり |t - 7/142| の大小と同じ。
  have hle (u v : ℝ) : area G H u ≤ area G H v ↔ (u - 7 / 142) ^ 2 ≤ (v - 7 / 142) ^ 2 := by
    rw [area_eq, area_eq, mul_le_mul_iff_right₀ two_pos, ← sq_le_sq₀ dist_nonneg dist_nonneg,
      dist_sq_eq h, dist_sq_eq h]
    constructor <;> intro _ <;> linarith
  simp only [hle]
  constructor
  · intro ht
    have := ht (7 / 142)
    rw [sub_self, zero_pow two_ne_zero] at this
    linarith [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))]
  · rintro rfl u
    rw [sub_self, zero_pow two_ne_zero]
    positivity

/-- 接点の性質：座標平面で，直線 y = px + q が中心 (x₀, 0)，半径 r の円と点 Q だけを共有するとき，
Q は直線上と円上にあり，中心と Q を結ぶ半径は直線の方向 (1, p) と垂直。 -/
theorem Alt.contact {p q x₀ r : ℝ} (hr : 0 ≤ r) {Q : ℝ × ℝ}
    (h : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - 0) ^ 2 = r ^ 2} = {Q}) :
    Q.2 = p * Q.1 + q ∧ (Q.1 - x₀) ^ 2 + Q.2 ^ 2 = r ^ 2 ∧ (Q.1 - x₀) + p * Q.2 = 0 := by
  obtain ⟨h₁, h₂⟩ := Set.singleton_subset_iff.1 h.symm.subset
  refine ⟨h₁, by simpa using h₂, ?_⟩
  rw [((NyushiMath.inter_circle_eq_singleton_iff_slope _ _ _ _ hr _).1 h).2]
  ring

namespace Alt.TangentPoint

/-- 円 x² + y² = 1 上の接点を (a, b) とすると，接線 y = px + q は ax + by = 1，つまり b ≠ 0，
p = -a/b，q = 1/b。 -/
theorem slope_eq {p q : ℝ} {Q : ℝ × ℝ}
    (h : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 0) ^ 2 + (Z.2 - 0) ^ 2 = 1 ^ 2} = {Q}) :
    Q.1 ^ 2 + Q.2 ^ 2 = 1 ∧ Q.2 ≠ 0 ∧ p = -Q.1 / Q.2 ∧ q = 1 / Q.2 := by
  obtain ⟨h₁, h₂, h₃⟩ := Alt.contact zero_le_one h
  rw [sub_zero] at h₂ h₃
  have hb : Q.2 ≠ 0 := fun hb ↦ by
    rw [hb] at h₂ h₃
    have ha : Q.1 = 0 := by linarith
    norm_num [ha] at h₂
  refine ⟨by linarith, hb, ?_, ?_⟩
  · rw [eq_div_iff hb]
    linarith
  · rw [eq_div_iff hb]
    linear_combination h₂ - Q.2 * h₁ - Q.1 * h₃

/-- 接線 ax + by = 1 が円 (x - 4)² + y² = 4 にも接するとき，|4a - 1| = 2 より a = -1/4 または
a = 3/4。 -/
theorem fst_eq {p q : ℝ} {Q₁ Q₂ : ℝ × ℝ}
    (h₁ : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 0) ^ 2 + (Z.2 - 0) ^ 2 = 1 ^ 2} = {Q₁})
    (h₂ : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 4) ^ 2 + (Z.2 - 0) ^ 2 = 2 ^ 2} = {Q₂}) :
    Q₁.1 = -1 / 4 ∨ Q₁.1 = 3 / 4 := by
  obtain ⟨hc, hb, hp, hq⟩ := slope_eq h₁
  have hline : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} =
      {Z : ℝ × ℝ | Q₁.1 * Z.1 + Q₁.2 * Z.2 + -1 = 0} := by
    ext Z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hp, hq]
    field_simp
    constructor <;> intro _ <;> linarith
  rw [hline, NyushiMath.inter_circle_eq_singleton_iff (.inr hb) _ _ _ zero_le_two, hc,
    Real.sqrt_one, div_one] at h₂
  rcases (abs_eq zero_le_two).1 h₂.1 with h | h
  · right; linarith
  · left; linarith

/-- (1) 別解（接点の座標）：A₁(a, b, 0) での C の接線 ax + by = 1 が D にも接する条件から，
p = 1/√15，q = 4/√15。 -/
theorem part1 (p q : ℝ) :
    (∃ A₁ A₂, IsTangentXY p q A₁ A₂) ↔ p = 1 / √15 ∧ q = 4 / √15 := by
  constructor
  · rintro ⟨A₁, A₂, h₁, h₂, hp₀, hp₁⟩
    obtain ⟨Q₁, hQ₁, -⟩ := (tangentXY_iff p q 0 zero_le_one A₁).1 h₁
    obtain ⟨Q₂, hQ₂, -⟩ := (tangentXY_iff p q 4 zero_le_two A₂).1 h₂
    obtain ⟨hc, hb, hp, hq⟩ := slope_eq hQ₁
    have hpb : p * Q₁.2 = -Q₁.1 := by rw [hp]; field_simp
    rcases fst_eq hQ₁ hQ₂ with ha | ha <;> rw [ha] at hc hp hpb
    · -- 傾き 1/(4b) が正なので b = √15/4
      have hb₀ : 0 < Q₁.2 := pos_of_mul_pos_right (by rw [hpb]; norm_num) hp₀.le
      have hb₁ : Q₁.2 = √15 / 4 := by
        rw [eq_div_iff (by norm_num), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num)
          (by positivity)]
        linarith
      rw [hp, hq, hb₁]
      constructor <;> field_simp
    · -- b² = 7/16 で p² = 9/7 となり，p < 1 に反する
      have : p ^ 2 * Q₁.2 ^ 2 = 9 / 16 := by rw [← mul_pow, hpb]; norm_num
      nlinarith
  · rintro ⟨rfl, rfl⟩
    exact exists_isTangentXY

/-- (2) 別解（接点の座標）：B₁(a, 0, b) での C の接線 ax + bz = 1 が D にも接する条件から，
r = -3/√7，s = 4/√7。 -/
theorem part2 (r s : ℝ) :
    (∃ B₁ B₂, IsTangentZX r s B₁ B₂) ↔ r = -3 / √7 ∧ s = 4 / √7 := by
  constructor
  · rintro ⟨B₁, B₂, h₁, h₂, hr₁⟩
    obtain ⟨Q₁, hQ₁, -⟩ := (tangentZX_iff r s 0 zero_le_one B₁).1 h₁
    obtain ⟨Q₂, hQ₂, -⟩ := (tangentZX_iff r s 4 zero_le_two B₂).1 h₂
    obtain ⟨hc, hb, hr, hs⟩ := slope_eq hQ₁
    have hrb : r * Q₁.2 = -Q₁.1 := by rw [hr]; field_simp
    rcases fst_eq hQ₁ hQ₂ with ha | ha <;> rw [ha] at hc hr hrb
    · -- b² = 15/16 で r² = 1/15 となり，r < -1 に反する
      have : r ^ 2 * Q₁.2 ^ 2 = 1 / 16 := by rw [← mul_pow, hrb]; norm_num
      nlinarith
    · -- 傾き -3/(4b) が負なので b = √7/4
      have hb₀ : 0 < Q₁.2 := by
        by_contra! hb'
        nlinarith
      have hb₁ : Q₁.2 = √7 / 4 := by
        rw [eq_div_iff (by norm_num), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num)
          (by positivity)]
        linarith
      rw [hr, hs, hb₁]
      constructor <;> field_simp
  · rintro ⟨rfl, rfl⟩
    exact exists_isTangentZX

end Alt.TangentPoint

namespace Alt.Similarity

/-- 2円の中心から接点に引いた半径はどちらも接線に垂直で，長さは 1，2 だから，
MQ₂→ = 2 OQ₁→ または MQ₂→ = -2 OQ₁→。 -/
theorem radius_parallel {p q : ℝ} {Q₁ Q₂ : ℝ × ℝ}
    (h₁ : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 0) ^ 2 + (Z.2 - 0) ^ 2 = 1 ^ 2} = {Q₁})
    (h₂ : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 4) ^ 2 + (Z.2 - 0) ^ 2 = 2 ^ 2} = {Q₂}) :
    (Q₂.1 - 4 = 2 * Q₁.1 ∧ Q₂.2 = 2 * Q₁.2) ∨ (Q₂.1 - 4 = -2 * Q₁.1 ∧ Q₂.2 = -2 * Q₁.2) := by
  obtain ⟨-, hc₁, hn₁⟩ := Alt.contact zero_le_one h₁
  obtain ⟨-, hc₂, hn₂⟩ := Alt.contact zero_le_two h₂
  have hx₁ : Q₁.1 = -p * Q₁.2 := by linarith
  have hx₂ : Q₂.1 - 4 = -p * Q₂.2 := by linarith
  rw [sub_zero, hx₁] at hc₁
  rw [hx₂] at hc₂
  have h : (p ^ 2 + 1) * ((Q₂.2 - 2 * Q₁.2) * (Q₂.2 + 2 * Q₁.2)) = 0 := by
    linear_combination hc₂ - 4 * hc₁
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by positivity)) with h | h
  · left
    have : Q₂.2 = 2 * Q₁.2 := by linarith
    exact ⟨by rw [hx₂, hx₁, this]; ring, this⟩
  · right
    have : Q₂.2 = -2 * Q₁.2 := by linarith
    exact ⟨by rw [hx₂, hx₁, this]; ring, this⟩

/-- 相似比 1 : 2 から，共通接線と x 軸の交点 P は，(-4, 0)（共通外接線）か (4/3, 0)（共通内接線）。 -/
theorem inter_xAxis {p q : ℝ} {Q₁ Q₂ : ℝ × ℝ}
    (h₁ : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 0) ^ 2 + (Z.2 - 0) ^ 2 = 1 ^ 2} = {Q₁})
    (h₂ : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 4) ^ 2 + (Z.2 - 0) ^ 2 = 2 ^ 2} = {Q₂}) :
    0 = p * (-4) + q ∨ 0 = p * (4 / 3) + q := by
  have hl₁ := (Alt.contact zero_le_one h₁).1
  have hl₂ := (Alt.contact zero_le_two h₂).1
  rcases radius_parallel h₁ h₂ with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    linear_combination 2 * hl₁ - hl₂ + hy - p * hx
  · right
    linear_combination (2 * hl₁ + hl₂ - hy + p * hx) / 3

/-- 接線と x 軸の交点を P(k, 0)，接点を Q とすると，直角三角形 OPQ で OQ = 1，PQ² = k² - 1 だから，
傾きの2乗 tan² ∠OPQ は 1/(k² - 1)。 -/
theorem slope_sq {p q k : ℝ} {Q : ℝ × ℝ}
    (h : {Z : ℝ × ℝ | Z.2 = p * Z.1 + q} ∩
      {Z : ℝ × ℝ | (Z.1 - 0) ^ 2 + (Z.2 - 0) ^ 2 = 1 ^ 2} = {Q})
    (hk : 0 = p * k + q) : p ^ 2 * (k ^ 2 - 1) = 1 := by
  obtain ⟨hl, hc, hn⟩ := Alt.contact zero_le_one h
  have hy : Q.2 = p * (Q.1 - k) := by linarith
  have hx : Q.1 = -p * Q.2 := by linarith
  -- (p² + 1)y = -pk，(p² + 1)y² = 1
  have h₁ : (p ^ 2 + 1) * Q.2 = -p * k := by linear_combination hy + p * hx
  have h₂ : (p ^ 2 + 1) * Q.2 ^ 2 = 1 := by
    rw [sub_zero, hx] at hc
    linarith
  linear_combination (p ^ 2 + 1) * h₂ - ((p ^ 2 + 1) * Q.2 - p * k) * h₁

/-- (1) 別解（相似）：共通接線と x 軸の交点は (-4, 0) か (4/3, 0) で，0 < p < 1 より前者。直角三角形の
辺の比から p = 1/√15，q = 4/√15。 -/
theorem part1 (p q : ℝ) :
    (∃ A₁ A₂, IsTangentXY p q A₁ A₂) ↔ p = 1 / √15 ∧ q = 4 / √15 := by
  constructor
  · rintro ⟨A₁, A₂, h₁, h₂, hp₀, hp₁⟩
    obtain ⟨Q₁, hQ₁, -⟩ := (tangentXY_iff p q 0 zero_le_one A₁).1 h₁
    obtain ⟨Q₂, hQ₂, -⟩ := (tangentXY_iff p q 4 zero_le_two A₂).1 h₂
    rcases inter_xAxis hQ₁ hQ₂ with hk | hk
    · have hp := eq_of_sq_eq hp₀ (by linarith [slope_sq hQ₁ hk])
      exact ⟨hp, by rw [show q = 4 * p by linarith, hp]; ring⟩
    · -- p² = 9/7 となり，p < 1 に反する
      nlinarith [slope_sq hQ₁ hk]
  · rintro ⟨rfl, rfl⟩
    exact exists_isTangentXY

/-- (2) 別解（相似）：共通接線と x 軸の交点は (-4, 0, 0) か (4/3, 0, 0) で，r < -1 より後者。直角三角形の
辺の比から r = -3/√7，s = 4/√7。 -/
theorem part2 (r s : ℝ) :
    (∃ B₁ B₂, IsTangentZX r s B₁ B₂) ↔ r = -3 / √7 ∧ s = 4 / √7 := by
  constructor
  · rintro ⟨B₁, B₂, h₁, h₂, hr₁⟩
    obtain ⟨Q₁, hQ₁, -⟩ := (tangentZX_iff r s 0 zero_le_one B₁).1 h₁
    obtain ⟨Q₂, hQ₂, -⟩ := (tangentZX_iff r s 4 zero_le_two B₂).1 h₂
    rcases inter_xAxis hQ₁ hQ₂ with hk | hk
    · -- r² = 1/15 となり，r < -1 に反する
      nlinarith [slope_sq hQ₁ hk]
    · have hr := eq_neg_of_sq_eq (r := r) (by linarith) (by linarith [slope_sq hQ₁ hk])
      exact ⟨hr, by rw [show s = -4 / 3 * r by linarith, hr]; ring⟩
  · rintro ⟨rfl, rfl⟩
    exact exists_isTangentZX

end Alt.Similarity

namespace Alt.CommonPerpendicular

/-- t = 7/142 のとき，T から x 軸に下ろした垂線 TU は，x 軸だけでなく ℓ（方向 GH→）とも垂直，つまり
ℓ と x 軸の共通垂線になる。 -/
theorem inner_eq_zero {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) :
    inner ℝ (T G H (7 / 142) - !₂[T G H (7 / 142) 0, 0, 0]) (H - G) = 0 := by
  have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  rw [T_eq h, part3 h, eq_H h, NyushiMath.vec_sub_fin_three, NyushiMath.inner_eq_fin_three]
  simp only [NyushiMath.vec_sub_fin_three, Matrix.cons_val]
  field_simp
  rw [h15, h7]
  norm_num

/-- 共通垂線と平行な成分と垂直な成分に分けると（三平方の定理），x 軸上の点 U から T までの距離は，
TU が共通垂線になる t = 7/142 のとき最小で，ほかの t では真に大きい。 -/
theorem dist_lt {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) {t : ℝ}
    (ht : t ≠ 7 / 142) :
    dist (T G H (7 / 142)) !₂[T G H (7 / 142) 0, 0, 0] <
      dist (T G H t) !₂[T G H t 0, 0, 0] := by
  set n := T G H (7 / 142) - !₂[T G H (7 / 142) 0, 0, 0] with hn
  set w := (t - 7 / 142) • (H - G) - !₂[(t - 7 / 142) * (H 0 - G 0), 0, 0] with hw
  have hadd : T G H t - !₂[T G H t 0, 0, 0] = n + w := by
    ext i
    fin_cases i <;> simp [hn, hw, T] <;> ring
  -- w は ℓ の方向と x 軸の方向の1次結合なので，共通垂線の方向 n と垂直
  have horth : inner ℝ n w = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, hn, inner_eq_zero h]
    simp [NyushiMath.inner_eq_fin_three]
  -- ℓ は x 軸と平行でないので w ≠ 0
  have hw₀ : w ≠ 0 := fun h₀ ↦ by
    have h₂ := congrArg (fun v : Space ↦ v 2) h₀
    rw [hw, part3 h, eq_H h] at h₂
    simp [sub_eq_zero, ht] at h₂
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, hadd, norm_add_sq_real,
    horth]
  have := norm_pos_iff.2 hw₀
  nlinarith

/-- (4) 別解（共通垂線）：△OMT の面積は T と x 軸の距離の2倍で，それが最小になるのは，T から x 軸に
下ろした垂線が ℓ とも垂直になるとき，つまり t = 7/142。 -/
theorem part4 {A₁ A₂ E B₁ B₂ F G H : Space} (h : Setting A₁ A₂ E B₁ B₂ F G H) (t : ℝ) :
    (∀ u, area G H t ≤ area G H u) ↔ t = 7 / 142 := by
  simp only [area_eq, mul_le_mul_iff_right₀ (two_pos : (0 : ℝ) < 2)]
  constructor
  · intro ht
    by_contra hne
    exact (ht (7 / 142)).not_gt (dist_lt h hne)
  · rintro rfl u
    rcases eq_or_ne u (7 / 142) with rfl | hu
    · exact le_rfl
    · exact (dist_lt h hu).le

end Alt.CommonPerpendicular

end NyushiMath.Keio.Y2025.Economics.Problem05
