module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem03

open EuclideanGeometry Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 点 A(a, 0)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[a, 0]

/-- 点 B(0, b)。 -/
noncomputable def B (b : ℝ) : Plane := !₂[0, b]

/-- C は AB の中点。 -/
noncomputable def C (a b : ℝ) : Plane := midpoint ℝ (A a) (B b)

/-- P は AC の中点。 -/
noncomputable def P (a b : ℝ) : Plane := midpoint ℝ (A a) (C a b)

/-- Q は △BCO の外心：B, C, O から等距離な点。 -/
def IsCircumcenter (a b : ℝ) (Q : Plane) : Prop :=
  dist Q (B b) = dist Q (C a b) ∧ dist Q (C a b) = dist Q O

/-- (2) の条件：R は 2 点 O, A を通る直線上にあり，∠PRQ = π/2。 -/
def Cond2 (a b : ℝ) (Q R : Plane) : Prop :=
  R ∈ line[ℝ, O, A a] ∧ ∠ (P a b) R Q = π / 2

/-- (3) の条件：△PQR∽△ABO（P↔A, Q↔B, R↔O）と △QPR∽△ABO（Q↔A, P↔B, R↔O）の
少なくとも一方が成り立つ。 -/
def Cond3 (a b : ℝ) (Q R : Plane) : Prop :=
  Similar ![P a b, Q, R] ![A a, B b, O] ∨ Similar ![Q, P a b, R] ![A a, B b, O]

/-- 座標平面の 2 点間の距離の 2 乗は，座標の差の 2 乗の和。 -/
theorem dist_sq_eq (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- 点 X が (u, v) であることは，X の x 座標が u，y 座標が v であること。 -/
theorem eq_iff_coord (X : Plane) (u v : ℝ) : X = !₂[u, v] ↔ X 0 = u ∧ X 1 = v := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- C(a/2, b/2)。 -/
theorem C_eq (a b : ℝ) : C a b = !₂[a / 2, b / 2] := by
  rw [eq_iff_coord]
  simp [C, A, B, midpoint_eq_smul_add]
  constructor <;> ring

/-- P(3a/4, b/4)。 -/
theorem P_eq (a b : ℝ) : P a b = !₂[3 * a / 4, b / 4] := by
  rw [eq_iff_coord]
  simp [P, C_eq, A, midpoint_eq_smul_add]
  constructor <;> ring

/-- Q(x, y) が B, C, O から等距離であることを座標で書くと，
x² + (y - b)² = (x - a/2)² + (y - b/2)² = x² + y²。 -/
theorem isCircumcenter_iff_coord (a b : ℝ) (Q : Plane) :
    IsCircumcenter a b Q ↔
      Q 0 ^ 2 + (Q 1 - b) ^ 2 = (Q 0 - a / 2) ^ 2 + (Q 1 - b / 2) ^ 2 ∧
        (Q 0 - a / 2) ^ 2 + (Q 1 - b / 2) ^ 2 = Q 0 ^ 2 + Q 1 ^ 2 := by
  rw [IsCircumcenter, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, dist_sq_eq, C_eq]
  simp [B, O]

/-- (1) P(3a/4, b/4) であり，△BCO の外心はただ 1 つで Q((a² - b²)/(4a), b/2)。 -/
theorem part1 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    P a b = !₂[3 * a / 4, b / 4] ∧
      ∀ Q, IsCircumcenter a b Q ↔ Q = !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] := by
  refine ⟨P_eq a b, fun Q ↦ ?_⟩
  rw [isCircumcenter_iff_coord, eq_iff_coord]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hy : Q 1 = b / 2 := by
      have : b * (2 * Q 1 - b) = 0 := by linear_combination -(h₁ + h₂)
      have := (mul_eq_zero.1 this).resolve_left hb.ne'
      linarith
    refine ⟨?_, hy⟩
    rw [hy] at h₂
    field_simp
    linear_combination -4 * h₂
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    constructor <;> field_simp <;> ring

/-- a ≠ 0 のとき，点 R が直線 OA 上にあることは，R の y 座標が 0 であること。 -/
theorem mem_line_OA_iff {a : ℝ} (ha : a ≠ 0) (R : Plane) :
    R ∈ line[ℝ, O, A a] ↔ R 1 = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply, O, A]
  · intro h
    refine ⟨R 0 / a, ?_⟩
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply, O, A, h, ha]

/-- R(r, 0) のとき，∠PRQ = π/2 は内積 PR⃗ · QR⃗ = 0，すなわち
(3a/4 - r)((a² - b²)/(4a) - r) + (b/4)(b/2) = 0 と同値。 -/
theorem angle_PRQ_iff (a b : ℝ) (R : Plane) (hR : R 1 = 0) :
    ∠ (P a b) R !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] = π / 2 ↔
      (3 * a / 4 - R 0) * ((a ^ 2 - b ^ 2) / (4 * a) - R 0) + b / 4 * (b / 2) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    P_eq]
  simp [PiLp.inner_apply, Fin.sum_univ_two, hR]
  ring_nf

/-- a ≠ 0 のとき，(3a/4 - r)((a² - b²)/(4a) - r) + (b/4)(b/2) = 0 を整理すると
(r - a/4)(r - (3a² - b²)/(4a)) = 0。 -/
theorem inner_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b r : ℝ) :
    (3 * a / 4 - r) * ((a ^ 2 - b ^ 2) / (4 * a) - r) + b / 4 * (b / 2) = 0 ↔
      (r - a / 4) * (r - (3 * a ^ 2 - b ^ 2) / (4 * a)) = 0 := by
  have : (3 * a / 4 - r) * ((a ^ 2 - b ^ 2) / (4 * a) - r) + b / 4 * (b / 2) =
      (r - a / 4) * (r - (3 * a ^ 2 - b ^ 2) / (4 * a)) := by
    field_simp
    ring
  rw [this]

/-- (2) 直線 OA 上の点 R で ∠PRQ = π/2 をみたすものは (a/4, 0) と ((3a² - b²)/(4a), 0)。 -/
theorem part2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (Q : Plane) (hQ : IsCircumcenter a b Q) :
    {R | Cond2 a b Q R} = {!₂[a / 4, 0], !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0]} := by
  obtain rfl := ((part1 a b ha hb).2 Q).1 hQ
  ext R
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Cond2,
    mem_line_OA_iff ha.ne', eq_iff_coord]
  constructor
  · rintro ⟨h1, h⟩
    rw [angle_PRQ_iff a b R h1, inner_eq_zero_iff ha.ne'] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl ⟨by linarith, h1⟩
    · exact Or.inr ⟨by linarith, h1⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;>
      refine ⟨h1, ?_⟩ <;> rw [angle_PRQ_iff a b R h1, inner_eq_zero_iff ha.ne', h0] <;> simp

/-- 2 つの三角形の対応する辺の長さの 2 乗の比がすべて k (> 0) ならば，2 つの三角形は相似。 -/
theorem similar_of_dist_sq (v₁ v₂ : Fin 3 → Plane) {k : ℝ} (hk : 0 < k)
    (h : ∀ i j, dist (v₁ i) (v₁ j) ^ 2 = k * dist (v₂ i) (v₂ j) ^ 2) : Similar v₁ v₂ := by
  rw [similar_iff_exists_pos_dist_eq]
  refine ⟨√k, Real.sqrt_pos.2 hk, fun i j ↦ ?_⟩
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt hk.le, h]

/-- R(a/4, 0) のとき，△PQR∽△ABO（P↔A, Q↔B, R↔O）が成り立つ（相似比 √(4a² + b²)/(4a)）。 -/
theorem similar_R1 {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Similar ![P a b, !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2], !₂[a / 4, 0]] ![A a, B b, O] := by
  refine similar_of_dist_sq _ _ (k := (4 * a ^ 2 + b ^ 2) / (16 * a ^ 2)) (by positivity) ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dist_sq_eq, P_eq, A, B, O] <;> field_simp <;> ring

/-- R((3a² - b²)/(4a), 0) のとき PR² = b²(a² + b²)/(16a²)。 -/
theorem dist_P_R2_sq {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    dist (P a b) !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] ^ 2 =
      b ^ 2 * (a ^ 2 + b ^ 2) / (16 * a ^ 2) := by
  simp [dist_sq_eq, P_eq]
  field_simp
  ring

/-- R((3a² - b²)/(4a), 0) のとき QR² = (a² + b²)/4。 -/
theorem dist_Q_R2_sq {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    dist !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] ^ 2 =
      (a ^ 2 + b ^ 2) / 4 := by
  simp [dist_sq_eq]
  field_simp
  ring

/-- AO² = a²。 -/
theorem dist_A_O_sq (a : ℝ) : dist (A a) O ^ 2 = a ^ 2 := by
  simp [dist_sq_eq, A, O]

/-- BO² = b²。 -/
theorem dist_B_O_sq (b : ℝ) : dist (B b) O ^ 2 = b ^ 2 := by
  simp [dist_sq_eq, B, O]

/-- R((3a² - b²)/(4a), 0) で △PQR∽△ABO または △QPR∽△ABO が成り立つならば b² = 2a²。
△PQR∽△ABO なら PR : QR = AO : BO = a : b から b⁴ = 4a⁴，
△QPR∽△ABO なら QR : PR = a : b から (a² + b²)b²/4 = b²(a² + b²)/16 となり矛盾。 -/
theorem cond3_R2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Cond3 a b !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0]) :
    b ^ 2 = 2 * a ^ 2 := by
  have hPR := dist_P_R2_sq ha.ne' b
  have hQR := dist_Q_R2_sq ha.ne' b
  rcases h with h | h <;> obtain ⟨r, -, hd⟩ := similar_iff_exists_pos_dist_eq.1 h
  · have h02 : dist (P a b) !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] = r * dist (A a) O := hd 0 2
    have h12 : dist !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] =
        r * dist (B b) O := hd 1 2
    have key : dist (P a b) !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] ^ 2 * dist (B b) O ^ 2 =
        dist !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] ^ 2 *
          dist (A a) O ^ 2 := by
      rw [h02, h12]
      ring
    rw [hPR, hQR, dist_A_O_sq, dist_B_O_sq] at key
    field_simp at key
    have : (b ^ 2 + 2 * a ^ 2) * (b ^ 2 - 2 * a ^ 2) = 0 := by linear_combination key / 4
    have hpos : b ^ 2 + 2 * a ^ 2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 this).resolve_left hpos]
  · have h02 : dist !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] =
        r * dist (A a) O := hd 0 2
    have h12 : dist (P a b) !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] = r * dist (B b) O := hd 1 2
    have key : dist !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] ^ 2 *
        dist (B b) O ^ 2 =
          dist (P a b) !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0] ^ 2 * dist (A a) O ^ 2 := by
      rw [h02, h12]
      ring
    have e : b ^ 2 * (a ^ 2 + b ^ 2) / (16 * a ^ 2) * a ^ 2 = b ^ 2 * (a ^ 2 + b ^ 2) / 16 := by
      field_simp
    rw [hPR, hQR, dist_A_O_sq, dist_B_O_sq, e] at key
    have hp : 0 < b ^ 2 * (a ^ 2 + b ^ 2) := by positivity
    nlinarith

/-- (3) (2) の条件をみたす点 R で △PQR∽△ABO，△QPR∽△ABO の少なくとも一方が成り立つものは
R(a/4, 0) のみ。 -/
theorem part3 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (Q : Plane) (hQ : IsCircumcenter a b Q) :
    {R | Cond2 a b Q R ∧ Cond3 a b Q R} = {!₂[a / 4, 0]} := by
  have h2 := part2 a b ha hb Q hQ
  obtain rfl := ((part1 a b ha hb).2 Q).1 hQ
  ext R
  have hR : Cond2 a b _ R ↔ _ := Set.ext_iff.1 h2 R
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hR ⊢
  constructor
  · rintro ⟨h2, h3⟩
    rcases hR.1 h2 with rfl | rfl
    · rfl
    · have hb2 := cond3_R2 ha hb h3
      rw [eq_iff_coord]
      refine ⟨?_, by simp⟩
      simp only [Matrix.cons_val_zero]
      rw [hb2]
      field_simp
      ring
  · rintro rfl
    exact ⟨hR.2 (Or.inl rfl), Or.inl (similar_R1 ha b)⟩

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem03
