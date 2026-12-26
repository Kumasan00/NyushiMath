module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Volume

/-!
# 横浜国立大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem05

open MeasureTheory Real EuclideanGeometry

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O(0, 0, 0)。 -/
def O : Space := 0

/-- 点 A(0, 0, 2)。 -/
def A : Space := !₂[0, 0, 2]

/-- 点 B₁(2, -2, 0)。 -/
def B₁ : Space := !₂[2, -2, 0]

/-- 点 B₂(2, 2, 0)。 -/
def B₂ : Space := !₂[2, 2, 0]

/-- 点 B₃(-2, 2, 0)。 -/
def B₃ : Space := !₂[-2, 2, 0]

/-- 点 B₄(-2, -2, 0)。 -/
def B₄ : Space := !₂[-2, -2, 0]

/-- 四角錐 A-B₁B₂B₃B₄：5 点 A，B₁，B₂，B₃，B₄ の凸包。 -/
def pyramid : Set Space := convexHull ℝ {A, B₁, B₂, B₃, B₄}

/-- 四角錐 A-B₁B₂B₃B₄ の側面：4 つの三角形 AB₁B₂，AB₂B₃，AB₃B₄，AB₄B₁（それぞれ 3 頂点の凸包）の
和集合。 -/
def pyramidSide : Set Space :=
  convexHull ℝ {A, B₁, B₂} ∪ convexHull ℝ {A, B₂, B₃} ∪ convexHull ℝ {A, B₃, B₄} ∪
    convexHull ℝ {A, B₄, B₁}

/-- 円 C：xy 平面上の点で，原点からの距離が 1 であるもの全体。 -/
def C : Set Space := {X | X 2 = 0 ∧ dist X O = 1}

/-- 円 C を周とする円板（D の底面）：xy 平面上の点で，原点からの距離が 1 以下であるもの全体。 -/
def baseDisk : Set Space := {X | X 2 = 0 ∧ dist X O ≤ 1}

/-- 直円柱 D：底面の点 X と，X を z 軸の正の向きに 2 だけ平行移動した点（底面に垂直に高さ 2。
もう 1 つの底面は平面 z = 2 上にあり，A を含む）を結ぶ線分（母線）の和集合。 -/
def D : Set Space := {P | ∃ X ∈ baseDisk, P ∈ segment ℝ X (X + !₂[0, 0, 2])}

/-- D の側面：円 C 上の点 X と，X を z 軸の正の向きに 2 だけ平行移動した点を結ぶ線分（母線）の
和集合。 -/
def cylinderSide : Set Space := {P | ∃ X ∈ C, P ∈ segment ℝ X (X + !₂[0, 0, 2])}

/-- 四角錐 A-B₁B₂B₃B₄ と直円柱 D の共通部分 E。 -/
def E : Set Space := pyramid ∩ D

/-- 平面 z = t。 -/
def plane (t : ℝ) : Set Space := {X | X 2 = t}

/-- (1) の対象：平面 z = t において，四角錐の側面と D の側面がちょうど 8 個の共有点をもつような t
全体。 -/
def eightPoints : Set ℝ := {t | (plane t ∩ pyramidSide ∩ cylinderSide).encard = 8}

/-- 点 P：平面 z = t において四角錐の側面と D の側面が共有する点のうち，△AB₁B₂ 上にあり，y 座標が
正であるもの。 -/
def IsP (t : ℝ) (P : Space) : Prop :=
  P ∈ plane t ∩ pyramidSide ∩ cylinderSide ∧ P ∈ convexHull ℝ {A, B₁, B₂} ∧ 0 < P 1

/-- 点 Q：平面 z = t において四角錐の側面と D の側面が共有する点のうち，△AB₁B₂ 上にあり，y 座標が
負であるもの。 -/
def IsQ (t : ℝ) (Q : Space) : Prop :=
  Q ∈ plane t ∩ pyramidSide ∩ cylinderSide ∧ Q ∈ convexHull ℝ {A, B₁, B₂} ∧ Q 1 < 0

/-- 点 R(0, 0, t)。 -/
def R (t : ℝ) : Space := !₂[0, 0, t]

/-- 座標空間の点は成分で X = (X₀, X₁, X₂) と書ける。 -/
theorem eq_vec (X : Space) : X = !₂[X 0, X 1, X 2] := by
  ext i
  fin_cases i <;> rfl

/-- D の側面の点は，x² + y² = 1，0 ≤ z ≤ 2 を満たす点。 -/
theorem mem_cylinderSide_iff {P : Space} :
    P ∈ cylinderSide ↔ P 0 ^ 2 + P 1 ^ 2 = 1 ∧ 0 ≤ P 2 ∧ P 2 ≤ 2 := by
  rw [show P ∈ cylinderSide ↔ _ from
    NyushiMath.mem_cylinderSide_iff_fin_three (C := O) zero_le_one two_pos P]
  simp [O]

/-- 直円柱 D の点は，x² + y² ≤ 1，0 ≤ z ≤ 2 を満たす点。 -/
theorem mem_D_iff {P : Space} :
    P ∈ D ↔ P 0 ^ 2 + P 1 ^ 2 ≤ 1 ∧ 0 ≤ P 2 ∧ P 2 ≤ 2 := by
  rw [show P ∈ D ↔ _ from NyushiMath.mem_cylinder_iff_fin_three (C := O) zero_le_one two_pos P]
  simp [O]

/-- 三角形 AB₁B₂ の点は，x = 2 - z，|y| ≤ 2 - z，0 ≤ z を満たす点。 -/
theorem mem_AB₁B₂_iff {X : Space} :
    X ∈ convexHull ℝ {A, B₁, B₂} ↔ X 0 = 2 - X 2 ∧ |X 1| ≤ 2 - X 2 ∧ 0 ≤ X 2 := by
  rw [NyushiMath.mem_convexHull_triangle_iff]
  constructor
  · rintro ⟨s, u, hs, hu, hsu, rfl⟩
    simp only [Fin.isValue, A, B₁, B₂, PiLp.add_apply, Matrix.cons_val_zero, PiLp.smul_apply,
      PiLp.sub_apply, sub_zero, smul_eq_mul, zero_add, Matrix.cons_val, zero_sub, mul_neg,
      Matrix.cons_val_one, abs_le, neg_sub, le_neg_add_iff_add_le, neg_add_le_iff_le_add,
      le_add_neg_iff_add_le]
    refine ⟨by ring, ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h1
    refine ⟨(X 0 - X 1) / 4, (X 0 + X 1) / 4, by linarith, by linarith, by linarith, ?_⟩
    ext i
    fin_cases i <;> simp [A, B₁, B₂] <;> linarith

/-- 三角形 AB₂B₃ の点は，y = 2 - z，|x| ≤ 2 - z，0 ≤ z を満たす点。 -/
theorem mem_AB₂B₃_iff {X : Space} :
    X ∈ convexHull ℝ {A, B₂, B₃} ↔ X 1 = 2 - X 2 ∧ |X 0| ≤ 2 - X 2 ∧ 0 ≤ X 2 := by
  rw [NyushiMath.mem_convexHull_triangle_iff]
  constructor
  · rintro ⟨s, u, hs, hu, hsu, rfl⟩
    simp only [Fin.isValue, A, B₂, B₃, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.smul_apply, PiLp.sub_apply, sub_zero, smul_eq_mul, zero_add, Matrix.cons_val, zero_sub,
      mul_neg, abs_le, neg_sub, le_add_neg_iff_add_le, add_neg_le_iff_le_add]
    refine ⟨by ring, ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h1
    refine ⟨(X 1 + X 0) / 4, (X 1 - X 0) / 4, by linarith, by linarith, by linarith, ?_⟩
    ext i
    fin_cases i <;> simp [A, B₂, B₃] <;> linarith

/-- 三角形 AB₃B₄ の点は，x = -(2 - z)，|y| ≤ 2 - z，0 ≤ z を満たす点。 -/
theorem mem_AB₃B₄_iff {X : Space} :
    X ∈ convexHull ℝ {A, B₃, B₄} ↔ X 0 = -(2 - X 2) ∧ |X 1| ≤ 2 - X 2 ∧ 0 ≤ X 2 := by
  rw [NyushiMath.mem_convexHull_triangle_iff]
  constructor
  · rintro ⟨s, u, hs, hu, hsu, rfl⟩
    simp only [Fin.isValue, A, B₃, B₄, PiLp.add_apply, Matrix.cons_val_zero, PiLp.smul_apply,
      PiLp.sub_apply, sub_zero, smul_eq_mul, mul_neg, zero_add, Matrix.cons_val, zero_sub, neg_sub,
      Matrix.cons_val_one, abs_le, le_add_neg_iff_add_le, add_neg_le_iff_le_add]
    refine ⟨by ring, ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h1
    refine ⟨(X 1 - X 0) / 4, (-X 0 - X 1) / 4, by linarith, by linarith, by linarith, ?_⟩
    ext i
    fin_cases i <;> simp [A, B₃, B₄] <;> linarith

/-- 三角形 AB₄B₁ の点は，y = -(2 - z)，|x| ≤ 2 - z，0 ≤ z を満たす点。 -/
theorem mem_AB₄B₁_iff {X : Space} :
    X ∈ convexHull ℝ {A, B₄, B₁} ↔ X 1 = -(2 - X 2) ∧ |X 0| ≤ 2 - X 2 ∧ 0 ≤ X 2 := by
  rw [NyushiMath.mem_convexHull_triangle_iff]
  constructor
  · rintro ⟨s, u, hs, hu, hsu, rfl⟩
    simp only [Fin.isValue, A, B₄, B₁, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.smul_apply, PiLp.sub_apply, sub_zero, smul_eq_mul, mul_neg, zero_add, Matrix.cons_val,
      zero_sub, neg_sub, abs_le, le_neg_add_iff_add_le, neg_add_le_iff_le_add,
      le_add_neg_iff_add_le]
    refine ⟨by ring, ⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    rw [abs_le] at h1
    refine ⟨(-X 1 - X 0) / 4, (X 0 - X 1) / 4, by linarith, by linarith, by linarith, ?_⟩
    ext i
    fin_cases i <;> simp [A, B₄, B₁] <;> linarith

/-- 四角錐の側面の点は，0 ≤ z で，|x|，|y| の大きいほうが 2 - z に等しい点（平面 z = t による切り口は
1辺 2(2 - t) の正方形の周）。 -/
theorem mem_pyramidSide_iff {X : Space} :
    X ∈ pyramidSide ↔ 0 ≤ X 2 ∧
      ((|X 0| = 2 - X 2 ∧ |X 1| ≤ 2 - X 2) ∨ (|X 1| = 2 - X 2 ∧ |X 0| ≤ 2 - X 2)) := by
  simp only [pyramidSide, Set.mem_union, mem_AB₁B₂_iff, mem_AB₂B₃_iff, mem_AB₃B₄_iff,
    mem_AB₄B₁_iff]
  constructor
  · rintro (((⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩)
    · have : 0 ≤ 2 - X 2 := (abs_nonneg _).trans h1
      exact ⟨h2, Or.inl ⟨by rw [h0, abs_of_nonneg this], h1⟩⟩
    · have : 0 ≤ 2 - X 2 := (abs_nonneg _).trans h1
      exact ⟨h2, Or.inr ⟨by rw [h0, abs_of_nonneg this], h1⟩⟩
    · have : 0 ≤ 2 - X 2 := (abs_nonneg _).trans h1
      exact ⟨h2, Or.inl ⟨by rw [h0, abs_neg, abs_of_nonneg this], h1⟩⟩
    · have : 0 ≤ 2 - X 2 := (abs_nonneg _).trans h1
      exact ⟨h2, Or.inr ⟨by rw [h0, abs_neg, abs_of_nonneg this], h1⟩⟩
  · rintro ⟨h2, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · rcases (abs_eq ((abs_nonneg _).trans h1)).1 h0 with h | h
      · exact Or.inl (Or.inl (Or.inl ⟨h, h1, h2⟩))
      · exact Or.inl (Or.inr ⟨h, h1, h2⟩)
    · rcases (abs_eq ((abs_nonneg _).trans h1)).1 h0 with h | h
      · exact Or.inl (Or.inl (Or.inr ⟨h, h1, h2⟩))
      · exact Or.inr ⟨h, h1, h2⟩

/-- 四角錐 A-B₁B₂B₃B₄ の点は，0 ≤ z，|x| ≤ 2 - z，|y| ≤ 2 - z を満たす点。 -/
theorem mem_pyramid_iff {X : Space} :
    X ∈ pyramid ↔ 0 ≤ X 2 ∧ |X 0| ≤ 2 - X 2 ∧ |X 1| ≤ 2 - X 2 := by
  constructor
  -- 右辺は 5 頂点を含む凸集合。
  · intro hX
    refine convexHull_min (t := {X : Space | 0 ≤ X 2 ∧ |X 0| ≤ 2 - X 2 ∧ |X 1| ≤ 2 - X 2})
      ?_ ?_ hX
    · rintro Y (rfl | rfl | rfl | rfl | rfl) <;> norm_num [A, B₁, B₂, B₃, B₄]
    · rintro Y ⟨hY2, hY0, hY1⟩ Z ⟨hZ2, hZ0, hZ1⟩ a b ha hb hab
      rw [abs_le] at hY0 hY1 hZ0 hZ1
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, abs_le]
      refine ⟨by positivity, ⟨?_, ?_⟩, ?_, ?_⟩
      · nlinarith [mul_nonneg ha (by linarith : 0 ≤ Y 0 + (2 - Y 2)),
          mul_nonneg hb (by linarith : 0 ≤ Z 0 + (2 - Z 2))]
      · nlinarith [mul_nonneg ha (by linarith : 0 ≤ (2 - Y 2) - Y 0),
          mul_nonneg hb (by linarith : 0 ≤ (2 - Z 2) - Z 0)]
      · nlinarith [mul_nonneg ha (by linarith : 0 ≤ Y 1 + (2 - Y 2)),
          mul_nonneg hb (by linarith : 0 ≤ Z 1 + (2 - Z 2))]
      · nlinarith [mul_nonneg ha (by linarith : 0 ≤ (2 - Y 2) - Y 1),
          mul_nonneg hb (by linarith : 0 ≤ (2 - Z 2) - Z 1)]
  -- 平面 x + y = 0 で 2 つの四面体 AB₁B₂B₃，AB₃B₄B₁ に分けると，X はそのどちらかに含まれる。
  · rintro ⟨h2, h0, h1⟩
    rw [abs_le] at h0 h1
    rcases le_total 0 (X 0 + X 1) with h | h
    · have hsub : convexHull ℝ {A, B₁, B₂, B₃} ⊆ pyramid :=
        convexHull_mono (by simp [Set.insert_subset_iff])
      refine hsub (NyushiMath.mem_convexHull_tetrahedron_iff.2
        ⟨(2 - X 2 - X 1) / 4, (X 0 + X 1) / 4, (2 - X 2 - X 0) / 4, by linarith, by linarith,
          by linarith, by linarith, ?_⟩)
      ext i
      fin_cases i <;> simp [A, B₁, B₂, B₃] <;> linarith
    · have hsub : convexHull ℝ {A, B₃, B₄, B₁} ⊆ pyramid :=
        convexHull_mono (by simp [Set.insert_subset_iff])
      refine hsub (NyushiMath.mem_convexHull_tetrahedron_iff.2
        ⟨(2 - X 2 + X 1) / 4, -(X 0 + X 1) / 4, (2 - X 2 + X 0) / 4, by linarith, by linarith,
          by linarith, by linarith, ?_⟩)
      ext i
      fin_cases i <;> simp [A, B₃, B₄, B₁] <;> linarith

/-- E の点は，0 ≤ z，|x| ≤ 2 - z，|y| ≤ 2 - z，x² + y² ≤ 1 を満たす点。 -/
theorem mem_E_iff {X : Space} :
    X ∈ E ↔ 0 ≤ X 2 ∧ |X 0| ≤ 2 - X 2 ∧ |X 1| ≤ 2 - X 2 ∧ X 0 ^ 2 + X 1 ^ 2 ≤ 1 := by
  simp only [E, Set.mem_inter_iff, mem_pyramid_iff, mem_D_iff]
  constructor
  · rintro ⟨⟨h2, h0, h1⟩, h, -, -⟩
    exact ⟨h2, h0, h1, h⟩
  · rintro ⟨h2, h0, h1, h⟩
    exact ⟨⟨h2, h0, h1⟩, h, h2, by linarith [abs_nonneg (X 0)]⟩

/-- 平面 z = t において四角錐の側面と D の側面が共有する点は，0 ≤ t で，|x|，|y| の大きいほうが
2 - t に等しく，x² + y² = 1 を満たす点。 -/
theorem mem_section_iff {t : ℝ} {X : Space} :
    X ∈ plane t ∩ pyramidSide ∩ cylinderSide ↔ X 2 = t ∧ 0 ≤ t ∧
      ((|X 0| = 2 - t ∧ |X 1| ≤ 2 - t) ∨ (|X 1| = 2 - t ∧ |X 0| ≤ 2 - t)) ∧
      X 0 ^ 2 + X 1 ^ 2 = 1 := by
  simp only [plane, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_pyramidSide_iff,
    mem_cylinderSide_iff]
  constructor
  · rintro ⟨⟨rfl, h2, h⟩, h', -, -⟩
    exact ⟨rfl, h2, h, h'⟩
  · rintro ⟨rfl, h2, h, h'⟩
    refine ⟨⟨rfl, h2, h⟩, h', h2, ?_⟩
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith [abs_nonneg (X 0), abs_nonneg (X 1)]

/-- 1 < t < 2 - √2/2 のとき，0 < √(1 - (2 - t)²) < 2 - t（√2/2 < 2 - t < 1 による）。 -/
theorem sqrt_pos_lt {t : ℝ} (ht : t ∈ Set.Ioo 1 (2 - √2 / 2)) :
    0 < √(1 - (2 - t) ^ 2) ∧ √(1 - (2 - t) ^ 2) < 2 - t := by
  obtain ⟨h1, h2⟩ := ht
  have hs : √2 / 2 < 2 - t := by linarith
  have h22 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < 2 - t + √2 / 2 := by linarith [Real.sqrt_nonneg 2]
  have hs2 : 1 / 2 < (2 - t) ^ 2 := by nlinarith [mul_pos (sub_pos.2 hs) hs0]
  have hs1 : 2 - t < 1 := by linarith
  have hs3 : 0 < 2 - t := by linarith [Real.sqrt_nonneg 2]
  constructor
  · exact Real.sqrt_pos.2 (by nlinarith)
  · rw [Real.sqrt_lt' (by linarith)]
    nlinarith

/-- 1 < t < 2 - √2/2 のとき，平面 z = t において四角錐の側面と D の側面が共有する点は，
s = 2 - t，r = √(1 - s²) として (±s, ±r, t)，(±r, ±s, t) の 8 点。 -/
theorem section_eq {t : ℝ} (ht : t ∈ Set.Ioo 1 (2 - √2 / 2)) :
    plane t ∩ pyramidSide ∩ cylinderSide =
      {!₂[2 - t, √(1 - (2 - t) ^ 2), t], !₂[2 - t, -√(1 - (2 - t) ^ 2), t],
        !₂[-(2 - t), √(1 - (2 - t) ^ 2), t], !₂[-(2 - t), -√(1 - (2 - t) ^ 2), t],
        !₂[√(1 - (2 - t) ^ 2), 2 - t, t], !₂[-√(1 - (2 - t) ^ 2), 2 - t, t],
        !₂[√(1 - (2 - t) ^ 2), -(2 - t), t], !₂[-√(1 - (2 - t) ^ 2), -(2 - t), t]} := by
  obtain ⟨hr0, hrs⟩ := sqrt_pos_lt ht
  have ht1 := ht.1
  set s := 2 - t with hs
  set r := √(1 - s ^ 2) with hr
  have hs1 : s < 1 := by linarith
  have hr2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  ext X
  rw [mem_section_iff]
  constructor
  · rintro ⟨h2, -, h, h'⟩
    rw [eq_vec X, h2]
    rcases h with ⟨h0, -⟩ | ⟨h1, -⟩
    · have hx : X 0 = s ∨ X 0 = -s := (abs_eq (by linarith)).1 h0
      have hy : X 1 = r ∨ X 1 = -r := by
        apply sq_eq_sq_iff_eq_or_eq_neg.1
        rcases hx with hx | hx <;> rw [hx] at h' <;> linarith
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
    · have hy : X 1 = s ∨ X 1 = -s := (abs_eq (by linarith)).1 h1
      have hx : X 0 = r ∨ X 0 = -r := by
        apply sq_eq_sq_iff_eq_or_eq_neg.1
        rcases hy with hy | hy <;> rw [hy] at h' <;> linarith
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
  · have hsa : |s| = s := abs_of_pos (by linarith)
    have hra : |r| = r := abs_of_pos hr0
    intro hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg,
        hsa, hra, even_two, Even.neg_pow, true_and]
    all_goals
      refine ⟨by linarith, ?_, by linarith⟩
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩

/-- 1 < t < 2 - √2/2 のとき，平面 z = t において四角錐の側面と D の側面はちょうど 8 個の共有点を
もつ。 -/
theorem encard_section {t : ℝ} (ht : t ∈ Set.Ioo 1 (2 - √2 / 2)) :
    (plane t ∩ pyramidSide ∩ cylinderSide).encard = 8 := by
  obtain ⟨hr0, hrs⟩ := sqrt_pos_lt ht
  rw [section_eq ht]
  set s := 2 - t with hs
  set r := √(1 - s ^ 2) with hr
  rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem,
    Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem,
    Set.encard_insert_of_notMem, Set.encard_singleton]
  · rfl
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    repeat' apply And.intro
    all_goals
      intro h
      have h0 := congrArg (fun X : Space ↦ X 0) h
      have h1 := congrArg (fun X : Space ↦ X 1) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      linarith

/-- 4 点からなる集合の元の個数は 4 以下。 -/
theorem encard_four_le (a b c d : Space) : ({a, b, c, d} : Set Space).encard ≤ 4 := by
  classical
  have : ({a, b, c, d} : Set Space) = ↑({a, b, c, d} : Finset Space) := by simp
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_le_four

/-- t ≤ 1 または 2 - √2/2 ≤ t のとき，平面 z = t において四角錐の側面と D の側面の共有点は 4 個以下
（t ≤ 1 なら (±1, 0, t)，(0, ±1, t) のどれか，2 - √2/2 ≤ t なら s = 2 - t として (±s, ±s, t) の
どれか）。 -/
theorem encard_section_le_four {t : ℝ} (ht : t ∉ Set.Ioo 1 (2 - √2 / 2)) :
    (plane t ∩ pyramidSide ∩ cylinderSide).encard ≤ 4 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  -- t ≤ 1：|x| = 2 - t ≥ 1 なら x² ≥ 1 なので y = 0，x = ±1（|y| = 2 - t も同様）。
  · refine (Set.encard_le_encard (t := {!₂[1, 0, t], !₂[-1, 0, t], !₂[0, 1, t], !₂[0, -1, t]})
      ?_).trans (encard_four_le _ _ _ _)
    intro X hX
    obtain ⟨h2, -, h, h'⟩ := mem_section_iff.1 hX
    rw [eq_vec X, h2]
    rcases h with ⟨h0, -⟩ | ⟨h1, -⟩
    · have hx2 : 1 ≤ X 0 ^ 2 := by rw [← sq_abs, h0]; nlinarith
      have hy : X 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (X 1)])
      have hx : X 0 = 1 ∨ X 0 = -1 :=
        sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hy] at h'; linarith)
      rcases hx with hx | hx <;> simp [hx, hy]
    · have hy2 : 1 ≤ X 1 ^ 2 := by rw [← sq_abs, h1]; nlinarith
      have hx : X 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (X 0)])
      have hy : X 1 = 1 ∨ X 1 = -1 :=
        sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hx] at h'; linarith)
      rcases hy with hy | hy <;> simp [hx, hy]
  -- 2 - √2/2 ≤ t：s = 2 - t とおくと s² ≤ 1/2 なので，x² = s²，y² ≤ s²，x² + y² = 1 から y² = s²。
  · refine (Set.encard_le_encard (t := {!₂[2 - t, 2 - t, t], !₂[2 - t, -(2 - t), t],
      !₂[-(2 - t), 2 - t, t], !₂[-(2 - t), -(2 - t), t]}) ?_).trans (encard_four_le _ _ _ _)
    intro X hX
    obtain ⟨h2, -, h, h'⟩ := mem_section_iff.1 hX
    rw [eq_vec X, h2]
    have h22 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    set s := 2 - t with hs
    have hsle : s ≤ √2 / 2 := by linarith
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have hs0 : 0 ≤ s := h0 ▸ abs_nonneg _
      have hss : s ^ 2 ≤ 1 / 2 := by nlinarith
      have hx2 : X 0 ^ 2 = s ^ 2 := by rw [← sq_abs, h0]
      have hy2 : X 1 ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hx : X 0 = s ∨ X 0 = -s := sq_eq_sq_iff_eq_or_eq_neg.1 hx2
      have hy : X 1 = s ∨ X 1 = -s := sq_eq_sq_iff_eq_or_eq_neg.1 (by nlinarith)
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
    · have hs0 : 0 ≤ s := h1 ▸ abs_nonneg _
      have hss : s ^ 2 ≤ 1 / 2 := by nlinarith
      have hy2 : X 1 ^ 2 = s ^ 2 := by rw [← sq_abs, h1]
      have hx2 : X 0 ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hy : X 1 = s ∨ X 1 = -s := sq_eq_sq_iff_eq_or_eq_neg.1 hy2
      have hx : X 0 = s ∨ X 0 = -s := sq_eq_sq_iff_eq_or_eq_neg.1 (by nlinarith)
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

/-- 平面 z = t において四角錐の側面と D の側面がちょうど 8 個の共有点をもつのは，
1 < t < 2 - √2/2 のときに限る。 -/
theorem mem_eightPoints_iff {t : ℝ} : t ∈ eightPoints ↔ t ∈ Set.Ioo 1 (2 - √2 / 2) := by
  constructor
  · intro h
    by_contra hn
    have h4 := encard_section_le_four hn
    rw [show (plane t ∩ pyramidSide ∩ cylinderSide).encard = 8 from h] at h4
    exact absurd h4 (by decide)
  · exact encard_section

/-- t が (1) の範囲にあるとき，点 P，Q が存在する。 -/
theorem exists_isP_isQ {t : ℝ} (ht : t ∈ eightPoints) : ∃ P Q, IsP t P ∧ IsQ t Q := by
  rw [mem_eightPoints_iff] at ht
  obtain ⟨hr0, hrs⟩ := sqrt_pos_lt ht
  have ht1 := ht.1
  -- P = (2 - t, √(1 - (2 - t)²), t)，Q = (2 - t, -√(1 - (2 - t)²), t)。
  refine ⟨!₂[2 - t, √(1 - (2 - t) ^ 2), t], !₂[2 - t, -√(1 - (2 - t) ^ 2), t],
    ⟨?_, ?_, by simpa using hr0⟩, ⟨?_, ?_, by simpa using hr0⟩⟩
  · rw [section_eq ht]
    simp
  · rw [mem_AB₁B₂_iff]
    simp [abs_of_pos hr0]
    constructor <;> linarith
  · rw [section_eq ht]
    simp
  · rw [mem_AB₁B₂_iff]
    simp [abs_of_pos hr0]
    constructor <;> linarith

/-- (1) 平面 z = t において四角錐の側面と D の側面がちょうど 8 個の共有点をもつような t の範囲は
1 < t < 2 - √2/2。 -/
theorem part1 : eightPoints = Set.Ioo 1 (2 - √2 / 2) :=
  Set.ext fun _ ↦ mem_eightPoints_iff

/-- 点 P は P = (2 - t, p, t)（0 < p，(2 - t)² + p² = 1，0 ≤ 2 - t）と表される。 -/
theorem isP_coord {t : ℝ} {P : Space} (hP : IsP t P) :
    P = !₂[2 - t, P 1, t] ∧ 0 < P 1 ∧ (2 - t) ^ 2 + P 1 ^ 2 = 1 ∧ 0 ≤ 2 - t := by
  obtain ⟨hPs, hPf, hP1⟩ := hP
  obtain ⟨h2, -, -, h'⟩ := mem_section_iff.1 hPs
  obtain ⟨h0, h1, -⟩ := mem_AB₁B₂_iff.1 hPf
  rw [h2] at h0 h1
  refine ⟨?_, hP1, by rw [← h0]; exact h', (abs_nonneg _).trans h1⟩
  conv_lhs => rw [eq_vec P]
  rw [h0, h2]

/-- 点 Q は Q = (2 - t, q, t)（q < 0，(2 - t)² + q² = 1）と表される。 -/
theorem isQ_coord {t : ℝ} {Q : Space} (hQ : IsQ t Q) :
    Q = !₂[2 - t, Q 1, t] ∧ Q 1 < 0 ∧ (2 - t) ^ 2 + Q 1 ^ 2 = 1 := by
  obtain ⟨hQs, hQf, hQ1⟩ := hQ
  obtain ⟨h2, -, -, h'⟩ := mem_section_iff.1 hQs
  obtain ⟨h0, -, -⟩ := mem_AB₁B₂_iff.1 hQf
  rw [h2] at h0
  refine ⟨?_, hQ1, by rw [← h0]; exact h'⟩
  conv_lhs => rw [eq_vec Q]
  rw [h0, h2]

/-- cos∠PRQ = 2(2 - t)² - 1：RP→ = (2 - t, p, 0)，RQ→ = (2 - t, -p, 0)（p² = 1 - (2 - t)²）は
大きさ 1 で，内積は (2 - t)² - p²。 -/
theorem cos_angle_PRQ {t : ℝ} {P Q : Space} (hP : IsP t P) (hQ : IsQ t Q) :
    cos (∠ P (R t) Q) = 2 * (2 - t) ^ 2 - 1 := by
  obtain ⟨hPe, hP1, hP', -⟩ := isP_coord hP
  obtain ⟨hQe, hQ1, hQ'⟩ := isQ_coord hQ
  -- Q の y 座標は -p。
  have hq : Q 1 = -P 1 := by
    have : (-Q 1) ^ 2 = P 1 ^ 2 := by rw [neg_sq]; linarith
    linarith [(sq_eq_sq₀ (by linarith) hP1.le).1 this]
  have hu : P -ᵥ R t = !₂[2 - t, P 1, 0] := by
    rw [vsub_eq_sub, hPe, R, NyushiMath.vec_sub_fin_three]
    simp
  have hv : Q -ᵥ R t = !₂[2 - t, -P 1, 0] := by
    rw [vsub_eq_sub, hQe, R, NyushiMath.vec_sub_fin_three, hq]
    simp
  have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖(!₂[a, b, 0] : Space)‖ = 1 := by
    intro a b hab
    simp [NyushiMath.norm_eq_fin_three, hab]
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, hu, hv, hnorm _ _ hP',
    hnorm _ _ (by rw [neg_sq]; exact hP'), NyushiMath.vec_inner_fin_three]
  linarith

/-- (2)(i) t が (1) の範囲にあり，∠PRQ = 2θ のとき，t = 2 - cos θ。 -/
theorem part2_1 {t : ℝ} (_ht : t ∈ eightPoints) {P Q : Space} (hP : IsP t P) (hQ : IsQ t Q)
    {θ : ℝ} (hθ : ∠ P (R t) Q = 2 * θ) : t = 2 - cos θ := by
  have hs := (isP_coord hP).2.2.2
  -- 0 ≤ 2θ ≤ π より 0 ≤ θ ≤ π/2 なので cos θ ≥ 0。
  have h0 : 0 ≤ θ := by linarith [EuclideanGeometry.angle_nonneg P (R t) Q]
  have h1 : θ ≤ π / 2 := by linarith [EuclideanGeometry.angle_le_pi P (R t) Q]
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  -- cos 2θ = 2cos²θ - 1 = 2(2 - t)² - 1 より cos θ = 2 - t。
  have h := cos_angle_PRQ hP hQ
  rw [hθ, cos_two_mul] at h
  have : cos θ = 2 - t := (sq_eq_sq₀ hc hs).1 (by linarith)
  linarith

/-- 切り口の面積：0 ≤ θ ≤ π/4 のとき，|x| ≤ cos θ，|y| ≤ cos θ，x² + y² ≤ 1 の表す図形の面積は
π - 4θ + 2 sin 2θ。図形は2曲線 y = ±min(cos θ, √(1 - x²))（-cos θ ≤ x ≤ cos θ）の間の部分で，
|x| ≤ sin θ では min = cos θ，sin θ ≤ |x| では min = √(1 - x²)。 -/
theorem volume_slice {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 4)) :
    volume {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} =
      ENNReal.ofReal (π - 4 * θ + 2 * sin (2 * θ)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  set c := cos θ with hc
  set r := sin θ with hr
  have hpi := pi_pos
  have hc0 : 0 ≤ c := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hr0 : 0 ≤ r := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hrc : r ≤ c := by
    rw [hr, hc, ← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) (by linarith)
  have hcr : r ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hc1 : c ≤ 1 := cos_le_one θ
  set g : ℝ → ℝ := fun x ↦ min c √(1 - x ^ 2) with hg
  have hgc : Continuous g := continuous_const.min (by fun_prop)
  -- 図形は2曲線 y = -g(x)，y = g(x)（-c ≤ x ≤ c）の間の部分。
  have hset : {w : ℝ × ℝ | |w.1| ≤ c ∧ |w.2| ≤ c ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (-c) c ∧ p.2 ∈ Set.Icc (-g p.1) (g p.1)} := by
    ext ⟨x, y⟩
    change |x| ≤ c ∧ |y| ≤ c ∧ x ^ 2 + y ^ 2 ≤ 1 ↔
      (-c ≤ x ∧ x ≤ c) ∧ (-min c √(1 - x ^ 2) ≤ y ∧ y ≤ min c √(1 - x ^ 2))
    rw [← abs_le, ← abs_le, le_min_iff]
    constructor
    · rintro ⟨hx, hy, h⟩
      exact ⟨hx, hy, Real.abs_le_sqrt (by linarith)⟩
    · rintro ⟨hx, hy, h⟩
      refine ⟨hx, hy, ?_⟩
      have hx1 : x ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg x]
      have := (Real.le_sqrt (abs_nonneg y) (by linarith)).1 h
      rw [sq_abs] at this
      linarith
  have hfin : volume {w : ℝ × ℝ | |w.1| ≤ c ∧ |w.2| ≤ c ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Set.Icc (-c) c ×ˢ Set.Icc (-c) c)) ?_
      (measure_mono fun w hw ↦ ⟨abs_le.1 hw.1, abs_le.1 hw.2.1⟩)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  rw [← ENNReal.ofReal_toReal hfin, hset, NyushiMath.area_between (f := fun x ↦ -g x) (g := g)
    (by linarith) hgc.neg.integrableOn_Icc hgc.integrableOn_Icc
    (fun x _ ↦ by have : 0 ≤ g x := le_min hc0 (Real.sqrt_nonneg _); linarith)]
  congr 1
  -- |x| ≤ r では g(x) = c，r ≤ |x| ≤ c では g(x) = √(1 - x²)。
  have hin : ∀ x ∈ Set.uIcc (-r) r, g x - -g x = 2 * c := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : c ≤ √(1 - x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [hx.1, hx.2])
    simp only [hg, min_eq_left this]
    ring
  have hout : ∀ x, r ^ 2 ≤ x ^ 2 → g x - -g x = 2 * √(1 - x ^ 2) := by
    intro x hx
    have : √(1 - x ^ 2) ≤ c := by
      rw [Real.sqrt_le_left hc0]
      linarith
    simp only [hg, min_eq_right this]
    ring
  have hl : ∀ x ∈ Set.uIcc (-c) (-r), g x - -g x = 2 * √(1 - x ^ 2) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact hout x (by nlinarith [hx.1, hx.2])
  have hrt : ∀ x ∈ Set.uIcc r c, g x - -g x = 2 * √(1 - x ^ 2) := by
    intro x hx
    rw [Set.uIcc_of_le hrc] at hx
    exact hout x (by nlinarith [hx.1, hx.2])
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ g x - -g x) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun x ↦ g x - -g x).intervalIntegrable a b
  have hj : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ 2 * √(1 - x ^ 2)) volume a b :=
    fun a b ↦ (by fun_prop : Continuous fun x ↦ 2 * √(1 - x ^ 2)).intervalIntegrable a b
  -- ∫_{-c}^{c} = ∫_{-c}^{-r} + ∫_{-r}^{r} + ∫_{r}^{c}。
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-c) (-r)) (hi (-r) r)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (-c) r) (hi r c)
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hj (-c) (-r)) (hj (-r) r)
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hj (-c) r) (hj r c)
  rw [intervalIntegral.integral_congr hl, intervalIntegral.integral_congr hin] at h1
  rw [intervalIntegral.integral_congr hrt] at h2
  -- ∫_{-c}^{c} √(1 - x²) dx = π/2 - θ + sin θ cos θ（c = sin(π/2 - θ)），
  -- ∫_{-r}^{r} √(1 - x²) dx = θ + sin θ cos θ。
  have hC := NyushiMath.integral_sqrt_sq_sub_sq zero_le_one
    (θ := π / 2 - θ) ⟨by linarith, by linarith⟩
  have hR := NyushiMath.integral_sqrt_sq_sub_sq zero_le_one (θ := θ) ⟨hθ0, by linarith⟩
  rw [sin_pi_div_two_sub, cos_pi_div_two_sub] at hC
  simp only [one_mul, one_pow] at hC hR
  rw [← hc, ← hr] at hC hR
  have e1 : ∫ x in -r..r, 2 * √(1 - x ^ 2) = 2 * (θ + r * c) := by
    rw [intervalIntegral.integral_const_mul, hR]
  have e2 : ∫ x in -c..c, 2 * √(1 - x ^ 2) = 2 * (π / 2 - θ + c * r) := by
    rw [intervalIntegral.integral_const_mul, hC]
  rw [e1] at h3
  rw [e2] at h4
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← h2, ← h1, sin_two_mul, ← hr, ← hc]
  linarith

/-- 0 ≤ θ ≤ π/4 のとき π - 4θ + 2 sin 2θ ≥ 0。 -/
theorem area_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 4)) : 0 ≤ π - 4 * θ + 2 * sin (2 * θ) := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * θ) (by linarith [hθ.1])
    (by linarith [hθ.2, pi_pos])
  linarith [hθ.2]

/-- 平面 z = t（0 ≤ t）による E の切り口：(x, y, t) ∈ E ⟺ |x| ≤ 2 - t，|y| ≤ 2 - t，x² + y² ≤ 1。 -/
theorem slice_E {t : ℝ} (ht : 0 ≤ t) :
    {w : ℝ × ℝ | (!₂[w.1, w.2, t] : Space) ∈ E} =
      {w : ℝ × ℝ | |w.1| ≤ 2 - t ∧ |w.2| ≤ 2 - t ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} := by
  ext w
  simp only [Set.mem_ofPred_eq, mem_E_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩

/-- t が (1) の範囲にあり，∠PRQ = 2θ のとき，0 ≤ θ ≤ π/4 で cos θ = 2 - t。 -/
theorem theta_mem {t : ℝ} (ht : t ∈ eightPoints) {P Q : Space} (hP : IsP t P) (hQ : IsQ t Q)
    {θ : ℝ} (hθ : ∠ P (R t) Q = 2 * θ) : θ ∈ Set.Icc 0 (π / 4) ∧ cos θ = 2 - t := by
  have hc : cos θ = 2 - t := by linarith [part2_1 ht hP hQ hθ]
  have ht' := mem_eightPoints_iff.1 ht
  have h0 : 0 ≤ θ := by linarith [EuclideanGeometry.angle_nonneg P (R t) Q]
  have h1 : θ ≤ π := by linarith [EuclideanGeometry.angle_le_pi P (R t) Q, pi_pos]
  refine ⟨⟨h0, ?_⟩, hc⟩
  rw [← arccos_cos h0 h1, hc, arccos_le_pi_div_four]
  linarith [ht'.2]

/-- t が (1) の範囲にあり，∠PRQ = 2θ のとき，平面 z = t による E の切り口の面積は，
|x| ≤ cos θ，|y| ≤ cos θ，x² + y² ≤ 1 の表す図形の面積：切り口は平面 z = t 上で R を原点，
e₁ = (1, 0, 0)，e₂ = (0, 1, 0) を基本ベクトルとする直交座標 (x, y) でこう表される。 -/
theorem area_section_eq {t : ℝ} (ht : t ∈ eightPoints) {P Q : Space} (hP : IsP t P)
    (hQ : IsQ t Q) {θ : ℝ} (hθ : ∠ P (R t) Q = 2 * θ) :
    μHE[2] (plane t ∩ E) =
      volume {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} := by
  have hc := (theta_mem ht hP hQ hθ).2
  have ht0 : 0 ≤ t := by linarith [(mem_eightPoints_iff.1 ht).1]
  set e₁ : Space := !₂[1, 0, 0] with he₁
  set e₂ : Space := !₂[0, 1, 0] with he₂
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, he₁, he₂,
        NyushiMath.vec_inner_fin_three] <;> norm_num
  -- 切り口は R を通り e₁ = (1, 0, 0)，e₂ = (0, 1, 0) の張る平面 z = t 上にある。
  have hK : plane t ∩ E ⊆ (AffineSubspace.mk' (R t) (Submodule.span ℝ {e₁, e₂}) : Set Space) := by
    rintro X ⟨hX, -⟩
    have hX2 : X 2 = t := hX
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    have : X - R t = X 0 • e₁ + X 1 • e₂ := by
      ext i
      fin_cases i <;> simp [R, he₁, he₂, hX2]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hpt : ∀ w : ℝ × ℝ, R t + w.1 • e₁ + w.2 • e₂ = !₂[w.1, w.2, t] := by
    intro w
    ext i
    fin_cases i <;> simp [R, he₁, he₂]
  have hset : {w : ℝ × ℝ | R t + w.1 • e₁ + w.2 • e₂ ∈ plane t ∩ E} =
      {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} := by
    rw [hc, ← slice_E ht0]
    ext w
    simp only [hpt, Set.mem_ofPred_eq, Set.mem_inter_iff, plane]
    simp
  rw [NyushiMath.euclideanHausdorffMeasure_two_eq_volume_coord hon hK, hset]

/-- (2)(ii) t が (1) の範囲にあり，∠PRQ = 2θ のとき，平面 z = t による E の切り口の面積
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は S = π - 4θ + 2 sin 2θ。 -/
theorem part2_2 {t : ℝ} (ht : t ∈ eightPoints) {P Q : Space} (hP : IsP t P) (hQ : IsQ t Q)
    {θ : ℝ} (hθ : ∠ P (R t) Q = 2 * θ) :
    (μHE[2] (plane t ∩ E)).toReal = π - 4 * θ + 2 * sin (2 * θ) := by
  have hθ' := (theta_mem ht hP hQ hθ).1
  rw [area_section_eq ht hP hQ hθ, volume_slice hθ', ENNReal.toReal_ofReal (area_nonneg hθ')]

/-- 0 ≤ t ≤ 1 のとき，平面 z = t による E の切り口（単位円板）の面積は π。 -/
theorem area_slice_of_le_one {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : Space) ∈ E}).toReal = π := by
  have hs : {w : ℝ × ℝ | |w.1| ≤ 2 - t ∧ |w.2| ≤ 2 - t ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} =
      {w : ℝ × ℝ | |w.1| ≤ cos 0 ∧ |w.2| ≤ cos 0 ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} := by
    ext w
    simp only [Set.mem_ofPred_eq, cos_zero]
    constructor
    · rintro ⟨-, -, h⟩
      exact ⟨(sq_le_one_iff_abs_le_one _).1 (by nlinarith), (sq_le_one_iff_abs_le_one _).1
        (by nlinarith), h⟩
    · rintro ⟨h0, h1, h⟩
      exact ⟨by linarith [ht.2], by linarith [ht.2], h⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (π / 4) := ⟨le_rfl, by positivity⟩
  rw [slice_E ht.1, hs, volume_slice h0, ENNReal.toReal_ofReal (area_nonneg h0)]
  simp

/-- 1 ≤ t ≤ 2 - √2/2 のとき，平面 z = t による E の切り口の面積は，θ = arccos(2 - t)
（cos θ = 2 - t，0 ≤ θ ≤ π/4）として π - 4θ + 2 sin 2θ。 -/
theorem area_slice_mid {t : ℝ} (ht : t ∈ Set.Icc 1 (2 - √2 / 2)) :
    (volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : Space) ∈ E}).toReal =
      π - 4 * arccos (2 - t) + 2 * sin (2 * arccos (2 - t)) := by
  have hθ : arccos (2 - t) ∈ Set.Icc 0 (π / 4) :=
    ⟨arccos_nonneg _, arccos_le_pi_div_four.2 (by linarith [ht.2])⟩
  have hs : {w : ℝ × ℝ | |w.1| ≤ 2 - t ∧ |w.2| ≤ 2 - t ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} =
      {w : ℝ × ℝ | |w.1| ≤ cos (arccos (2 - t)) ∧ |w.2| ≤ cos (arccos (2 - t)) ∧
        w.1 ^ 2 + w.2 ^ 2 ≤ 1} := by
    rw [cos_arccos (by linarith [ht.2, Real.sqrt_nonneg 2]) (by linarith [ht.1])]
  rw [slice_E (by linarith [ht.1]), hs, volume_slice hθ, ENNReal.toReal_ofReal (area_nonneg hθ)]

/-- 2 - √2/2 ≤ t ≤ 2 のとき，平面 z = t による E の切り口（1辺 2(2 - t) の正方形）の面積は
4(2 - t)²。 -/
theorem area_slice_of_ge {t : ℝ} (ht : t ∈ Set.Icc (2 - √2 / 2) 2) :
    (volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : Space) ∈ E}).toReal = 4 * (2 - t) ^ 2 := by
  have h22 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : 0 ≤ 2 - t := by linarith [ht.2]
  have hs1 : (2 - t) ^ 2 ≤ 1 / 2 := by
    rw [← h22]
    exact pow_le_pow_left₀ hs0 (by linarith [ht.1]) 2
  have hs : {w : ℝ × ℝ | |w.1| ≤ 2 - t ∧ |w.2| ≤ 2 - t ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} =
      Set.Icc (-(2 - t)) (2 - t) ×ˢ Set.Icc (-(2 - t)) (2 - t) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, ← abs_le]
    constructor
    · rintro ⟨h0, h1, -⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨h0, h1, ?_⟩
      have := pow_le_pow_left₀ (abs_nonneg _) h0 2
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at *
      linarith
  have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [slice_E (by linarith [ht.1]), hs, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- 1 ≤ t ≤ 2 - √2/2 の部分の体積：t = 2 - cos θ と置換して
∫_1^{2-√2/2} S dt = ∫_0^{π/4} (π - 4θ + 2 sin 2θ) sin θ dθ = π - 5√2/3。 -/
theorem integral_area_mid :
    ∫ t in (1 : ℝ)..2 - √2 / 2, (π - 4 * arccos (2 - t) + 2 * sin (2 * arccos (2 - t))) =
      π - 5 * √2 / 3 := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 4)
    (f := fun θ ↦ 2 - cos θ) (f' := sin)
    (g := fun t ↦ π - 4 * arccos (2 - t) + 2 * sin (2 * arccos (2 - t)))
    (fun θ _ ↦ by simpa using (hasDerivAt_cos θ).const_sub 2) continuous_sin.continuousOn
    (by fun_prop)
  simp only [cos_zero, cos_pi_div_four] at h
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  rw [← h]
  -- 0 ≤ θ ≤ π/4 では arccos(cos θ) = θ。
  have hc : ∀ θ ∈ Set.uIcc 0 (π / 4),
      ((fun t ↦ π - 4 * arccos (2 - t) + 2 * sin (2 * arccos (2 - t))) ∘
        fun θ ↦ 2 - cos θ) θ * sin θ = (π - 4 * θ + 2 * sin (2 * θ)) * sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    simp only [Function.comp_apply, sub_sub_cancel, arccos_cos hθ.1 (by linarith [hθ.2, pi_pos])]
  rw [intervalIntegral.integral_congr hc]
  -- 原始関数 -π cos θ + 4θ cos θ - 4 sin θ + (4/3) sin³θ。
  have hd : ∀ θ ∈ Set.uIcc 0 (π / 4), HasDerivAt
      (fun θ ↦ -π * cos θ + 4 * θ * cos θ - 4 * sin θ + 4 / 3 * sin θ ^ 3)
      ((π - 4 * θ + 2 * sin (2 * θ)) * sin θ) θ := by
    intro θ _
    have := ((((hasDerivAt_cos θ).const_mul (-π)).add
      (((hasDerivAt_id θ).const_mul 4).mul (hasDerivAt_cos θ))).sub
      ((hasDerivAt_sin θ).const_mul 4)).add (((hasDerivAt_sin θ).pow 3).const_mul (4 / 3))
    convert this using 1
    · funext x
      simp
    · simp only [id, sin_two_mul]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun θ ↦ (π - 4 * θ + 2 * sin (2 * θ)) * sin θ).intervalIntegrable
      _ _)]
  simp only [cos_pi_div_four, sin_pi_div_four, cos_zero, sin_zero]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  ring_nf
  rw [h3]
  ring

/-- (3) E の体積は V = 2π - 4√2/3。 -/
theorem part3 : (volume E).toReal = 2 * π - 4 * √2 / 3 := by
  have hE : E = {X : Space | 0 ≤ X 2 ∧ |X 0| ≤ 2 - X 2 ∧ |X 1| ≤ 2 - X 2 ∧
      X 0 ^ 2 + X 1 ^ 2 ≤ 1} := Set.ext fun X ↦ mem_E_iff
  have hEm : MeasurableSet E := by
    rw [hE]
    have h0 : Continuous fun X : Space ↦ X 0 := by fun_prop
    have h1 : Continuous fun X : Space ↦ X 1 := by fun_prop
    have h2 : Continuous fun X : Space ↦ X 2 := by fun_prop
    exact ((isClosed_le continuous_const h2).inter
      ((isClosed_le h0.abs (continuous_const.sub h2)).inter
      ((isClosed_le h1.abs (continuous_const.sub h2)).inter
        (isClosed_le ((h0.pow 2).add (h1.pow 2)) continuous_const)))).measurableSet
  have hEb : Bornology.IsBounded E :=
    ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isBounded.subset Set.inter_subset_left
  have hEz : ∀ q ∈ E, q 2 ∈ Set.Icc 0 2 := fun q hq ↦ by
    obtain ⟨h2, h0, -⟩ := mem_E_iff.1 hq
    exact ⟨h2, by linarith [abs_nonneg (q 0)]⟩
  rw [NyushiMath.volume_eq_integral_slice_z_fin_three hEm hEb zero_le_two hEz]
  have hc1 : (1 : ℝ) ≤ 2 - √2 / 2 := by
    have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hc2 : 2 - √2 / 2 ≤ 2 := by linarith [Real.sqrt_nonneg 2]
  -- V = ∫_0^1 π dt + ∫_1^{2-√2/2} S dt + ∫_{2-√2/2}^2 4(2 - t)² dt。
  have e1 : Set.EqOn (fun t ↦ (volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : Space) ∈ E}).toReal)
      (fun _ ↦ π) (Set.uIcc 0 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact area_slice_of_le_one ht
  have e2 : Set.EqOn (fun t ↦ (volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : Space) ∈ E}).toReal)
      (fun t ↦ π - 4 * arccos (2 - t) + 2 * sin (2 * arccos (2 - t))) (Set.uIcc 1 (2 - √2 / 2)) :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le hc1] at ht
      exact area_slice_mid ht
  have e3 : Set.EqOn (fun t ↦ (volume {w : ℝ × ℝ | (!₂[w.1, w.2, t] : Space) ∈ E}).toReal)
      (fun t ↦ 4 * (2 - t) ^ 2) (Set.uIcc (2 - √2 / 2) 2) := fun t ht ↦ by
    rw [Set.uIcc_of_le hc2] at ht
    exact area_slice_of_ge ht
  have i1 := (continuousOn_const.congr e1).intervalIntegrable (μ := volume)
  have i2 := ((by fun_prop : Continuous fun t : ℝ ↦
    π - 4 * arccos (2 - t) + 2 * sin (2 * arccos (2 - t))).continuousOn.congr e2).intervalIntegrable
    (μ := volume)
  have i3 := ((by fun_prop : Continuous fun t : ℝ ↦ 4 * (2 - t) ^ 2).continuousOn.congr
    e3).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, intervalIntegral.integral_congr e1,
    intervalIntegral.integral_congr e2, intervalIntegral.integral_congr e3, integral_area_mid]
  -- ∫_{2-√2/2}^2 4(2 - t)² dt = 4 (√2/2)³/3 = √2/3。
  have h3 := intervalIntegral.integral_comp_sub_left (a := 2 - √2 / 2) (b := 2)
    (fun x ↦ 4 * x ^ 2) 2
  rw [h3, intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3' : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  ring_nf
  rw [h3']
  ring

namespace Alt.Sector

/-- (2)(ii) の別解で使う：図形 |x| ≤ c，|y| ≤ c，x² + y² ≤ 1 は凸。 -/
theorem convex_slice (c : ℝ) :
    Convex ℝ {w : ℝ × ℝ | |w.1| ≤ c ∧ |w.2| ≤ c ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} := by
  rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂, hp⟩ ⟨q₁, q₂⟩ ⟨hq₁, hq₂, hq⟩ a b ha hb hab
  -- |a p + b q| ≤ a |p| + b |q| ≤ (a + b) c = c。
  have habs : ∀ u v : ℝ, |u| ≤ c → |v| ≤ c → |a * u + b * v| ≤ c := fun u v hu hv ↦ by
    calc |a * u + b * v| ≤ a * |u| + b * |v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * c + b * c := by gcongr
      _ = c := by rw [← add_mul, hab, one_mul]
  refine ⟨habs _ _ hp₁ hq₁, habs _ _ hp₂ hq₂, ?_⟩
  change (a * p₁ + b * q₁) ^ 2 + (a * p₂ + b * q₂) ^ 2 ≤ 1
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₁ - q₁)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p₂ - q₂))]

/-- (2)(ii) の別解で使う：|cos ψ| ≤ c，|sin ψ| ≤ c ならば，ψ を π/2 の自然数倍だけずらしても
|cos|，|sin| は c 以下（π/2 ずらすごとに |cos| と |sin| が入れかわる）。 -/
theorem abs_cos_sin_add_nat_mul_le {ψ c : ℝ} (hc : |cos ψ| ≤ c) (hs : |sin ψ| ≤ c) (n : ℕ) :
    |cos (ψ + n * (π / 2))| ≤ c ∧ |sin (ψ + n * (π / 2))| ≤ c := by
  induction n with
  | zero => simpa using ⟨hc, hs⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc, cos_add_pi_div_two, sin_add_pi_div_two, abs_neg]
    exact ⟨ih.2, ih.1⟩

/-- (2)(ii) の別解で使う：α < β ≤ α + π のとき，x² + y² ≤ 1 で，点 (x, y) が偏角 α の半直線の
左側かつ偏角 β の半直線の右側にあれば，(x, y) は半径 1，偏角 α から β までの扇形の点。
`NyushiMath.sector_eq_disk_inter_halfPlanes`（中心が原点，半径 1）の ⊇ 向き。 -/
theorem mem_sector_of {α β x y : ℝ} (hαβ : α < β) (hβ : β ≤ α + π) (h1 : x ^ 2 + y ^ 2 ≤ 1)
    (hcα : 0 ≤ cos α * y - sin α * x) (hcβ : 0 ≤ sin β * x - cos β * y) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ φ ∈ Set.Icc α β, (x, y) = (ρ * cos φ, ρ * sin φ) := by
  have h : (x, y) ∈ _ := (NyushiMath.sector_eq_disk_inter_halfPlanes 0 zero_le_one hαβ hβ).ge
    ⟨by simpa using h1, by simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]; linarith,
      by simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]; linarith⟩
  simpa only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, zero_add] using h

/-- (2)(ii) の別解で使う：0 < c，0 ≤ s のとき，0 ≤ x ≤ c，c|y| ≤ s x を満たす点 (x, y) は，
a，b ≥ 0，a + b ≤ 1 として a(c, -s) + b(c, s) と表せる（三角形の点）。 -/
theorem exists_coeff_triangle {c s x y : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hx0 : 0 ≤ x) (hx : x ≤ c)
    (hy : c * |y| ≤ s * x) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x = c * (a + b) ∧ y = s * (b - a) := by
  have hya := abs_nonneg y
  rcases hs.eq_or_lt with h0 | hpos
  · -- s = 0 のとき y = 0。
    subst h0
    have hy0 : y = 0 := abs_eq_zero.1 (by nlinarith)
    refine ⟨x / (2 * c), x / (2 * c), by positivity, by positivity, ?_, ?_, by rw [hy0]; ring⟩
    · rw [← add_div, div_le_one (by positivity)]
      linarith
    · field_simp
      ring
  · have h1 := le_abs_self y
    have h2 := neg_abs_le y
    refine ⟨(x / c - y / s) / 2, (x / c + y / s) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_nonneg_iff]
      left
      refine ⟨?_, by norm_num⟩
      rw [sub_nonneg, div_le_div_iff₀ hpos hc]
      nlinarith
    · rw [div_nonneg_iff]
      left
      refine ⟨?_, by norm_num⟩
      have : -(y / s) ≤ x / c := by
        rw [← neg_div, div_le_div_iff₀ hpos hc]
        nlinarith
      linarith
    · have : x / c ≤ 1 := by rw [div_le_one hc]; exact hx
      linarith
    · field_simp
      ring
    · field_simp
      ring

/-- (2)(ii) の別解で使う：点 (x, y) が三角形 0PQ の点なら，π/2 回転した点 (-y, x) は，P，Q を π/2
回転した点と原点を頂点とする三角形の点。 -/
theorem rotate_mem_triangle {x y : ℝ} {P Q : ℝ × ℝ} (h : (x, y) ∈ convexHull ℝ {0, P, Q}) :
    (-y, x) ∈ convexHull ℝ {0, (-P.2, P.1), (-Q.2, Q.1)} := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := NyushiMath.mem_convexHull_triangle_zero_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  refine NyushiMath.mem_convexHull_triangle_zero_iff.2 ⟨a, b, ha, hb, hab, ?_⟩
  simp only [Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq, and_true]
  ring

/-- (2)(ii) の別解で使う：偏角 α + kπ/2 から β + kπ/2 まで（k = 0, 1, 2, 3）の 4 つの扇形の和集合は，
π/2 の回転 (x, y) ↦ (-y, x) で自身に移る（番号 k の扇形は k + 1 に，k = 3 の扇形は k = 0 に移る）。 -/
theorem rotate_mem_sectors {α β x y : ℝ}
    (h : (x, y) ∈ ⋃ k : Fin 4, {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1,
      ∃ φ ∈ Set.Icc (α + (k : ℕ) * (π / 2)) (β + (k : ℕ) * (π / 2)),
        p = (ρ * cos φ, ρ * sin φ)}) :
    (-y, x) ∈ ⋃ k : Fin 4, {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1,
      ∃ φ ∈ Set.Icc (α + (k : ℕ) * (π / 2)) (β + (k : ℕ) * (π / 2)),
        p = (ρ * cos φ, ρ * sin φ)} := by
  obtain ⟨k, ρ, hρ, φ, ⟨hφ1, hφ2⟩, h⟩ := Set.mem_iUnion.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rw [Set.mem_iUnion]
  by_cases hk : (k : ℕ) = 3
  · rw [hk] at hφ1 hφ2
    push_cast at hφ1 hφ2
    refine ⟨0, ρ, hρ, φ + π / 2 - 2 * π, ⟨?_, ?_⟩, ?_⟩
    · simp only [Fin.val_zero, Nat.cast_zero]
      linarith
    · simp only [Fin.val_zero, Nat.cast_zero]
      linarith
    · rw [cos_sub_two_pi, sin_sub_two_pi, cos_add_pi_div_two, sin_add_pi_div_two, mul_neg]
  · refine ⟨⟨k + 1, by omega⟩, ρ, hρ, φ + π / 2, ⟨?_, ?_⟩, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · rw [cos_add_pi_div_two, sin_add_pi_div_two, mul_neg]

/-- (2)(ii) の別解で使う：集合 U が π/2 の回転 (x, y) ↦ (-y, x) で自身に移るとき，図形 |x| ≤ c，
|y| ≤ c，x² + y² ≤ 1 が U に含まれることは，x ≥ 0，y ≥ 0 の部分だけで確かめればよい。 -/
theorem subset_of_rotate {U : Set (ℝ × ℝ)} {c : ℝ} (hU : ∀ x y, (x, y) ∈ U → (-y, x) ∈ U)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → x ≤ c → y ≤ c → x ^ 2 + y ^ 2 ≤ 1 → (x, y) ∈ U) :
    {w : ℝ × ℝ | |w.1| ≤ c ∧ |w.2| ≤ c ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} ⊆ U := by
  rintro ⟨x, y⟩ ⟨hx, hy, h1⟩
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  change x ^ 2 + y ^ 2 ≤ 1 at h1
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
  · exact h x y hx0 hy0 hx2 hy2 h1
  · -- (-y, x) を 3 回回転すると (x, y)。
    simpa using hU _ _ (hU _ _ (hU _ _
      (h (-y) x (by linarith) hx0 (by linarith) hx2 (by linarith [neg_sq y]))))
  · -- (y, -x) を 1 回回転すると (x, y)。
    simpa using hU _ _ (h y (-x) hy0 (by linarith) hy2 (by linarith) (by linarith [neg_sq x]))
  · -- (-x, -y) を 2 回回転すると (x, y)。
    simpa using hU _ _ (hU _ _ (h (-x) (-y) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith [neg_sq x, neg_sq y])))

/-- (2)(ii) の別解で使う：0 ≤ θ ≤ π/4 のとき，|x| ≤ cos θ，|y| ≤ cos θ，x² + y² ≤ 1 の表す図形は，
原点を中心とする半径 1，中心角 π/2 - 2θ の 4 つの扇形（偏角 θ + kπ/2 から π/2 - θ + kπ/2 まで，
k = 0, 1, 2, 3）と，原点と正方形の各辺上で円と交わる 2 点を頂点とする 4 つの三角形の和集合。 -/
theorem slice_eq_union {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 4)) :
    {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} =
      (⋃ k : Fin 4, {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1,
        ∃ φ ∈ Set.Icc (θ + (k : ℕ) * (π / 2)) (π / 2 - θ + (k : ℕ) * (π / 2)),
          p = (ρ * cos φ, ρ * sin φ)}) ∪
      (convexHull ℝ {0, (cos θ, -sin θ), (cos θ, sin θ)} ∪
        convexHull ℝ {0, (sin θ, cos θ), (-sin θ, cos θ)} ∪
        convexHull ℝ {0, (-cos θ, sin θ), (-cos θ, -sin θ)} ∪
        convexHull ℝ {0, (-sin θ, -cos θ), (sin θ, -cos θ)}) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hpi := pi_pos
  have hc0 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hsc : sin θ ≤ cos θ := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) (by linarith)
  have hcs : sin θ ^ 2 + cos θ ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hcβ : cos (π / 2 - θ) = sin θ := cos_pi_div_two_sub θ
  have hsβ : sin (π / 2 - θ) = cos θ := sin_pi_div_two_sub θ
  have hθ4 : θ = π / 4 → sin θ = cos θ := fun h ↦ by rw [h, sin_pi_div_four, cos_pi_div_four]
  apply Set.Subset.antisymm
  · refine subset_of_rotate ?_ fun x y hx0 hy0 hxc hyc h1 ↦ ?_
    · -- π/2 の回転で，扇形どうし・三角形どうしが順に移りあう。
      rintro x y (h | ((h | h) | h) | h)
      · exact .inl (rotate_mem_sectors h)
      · exact .inr (.inl (.inl (.inr (by simpa using rotate_mem_triangle h))))
      · exact .inr (.inl (.inr (by simpa using rotate_mem_triangle h)))
      · exact .inr (.inr (by simpa using rotate_mem_triangle h))
      · exact .inr (.inl (.inl (.inl (by simpa using rotate_mem_triangle h))))
    · -- x ≥ 0，y ≥ 0 の点は，原点からみた方向により2つの三角形か k = 0 の扇形に入る。
      by_cases hA : cos θ * y ≤ sin θ * x
      · obtain ⟨a, b, ha, hb, hab, rfl, rfl⟩ :=
          exists_coeff_triangle hc0 hs0 hx0 hxc (by rwa [abs_of_nonneg hy0])
        refine .inr (.inl (.inl (.inl (NyushiMath.mem_convexHull_triangle_zero_iff.2
          ⟨a, b, ha, hb, hab, ?_⟩))))
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> ring
      by_cases hB : cos θ * x ≤ sin θ * y
      · obtain ⟨a, b, ha, hb, hab, rfl, rfl⟩ :=
          exists_coeff_triangle hc0 hs0 hy0 hyc (by rwa [abs_of_nonneg hx0])
        refine .inr (.inl (.inl (.inr (NyushiMath.mem_convexHull_triangle_zero_iff.2
          ⟨b, a, hb, ha, by linarith, ?_⟩))))
        simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
        constructor <;> ring
      refine .inl (Set.mem_iUnion.2 ⟨0, ?_⟩)
      change ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ φ ∈ Set.Icc (θ + ((0 : ℕ) : ℝ) * (π / 2))
        (π / 2 - θ + ((0 : ℕ) : ℝ) * (π / 2)), (x, y) = (ρ * cos φ, ρ * sin φ)
      -- θ = π/4 なら sin θ = cos θ で，¬hA，¬hB が矛盾するので θ < π/4（扇形の中心角が正）。
      have hlt : θ < π / 4 := hθ1.lt_of_ne fun h ↦ by rw [hθ4 h] at hA hB; linarith
      refine mem_sector_of (by linarith) (by linarith) h1 ?_ ?_ <;>
        simp only [Nat.cast_zero, zero_mul, add_zero, hcβ, hsβ] <;> linarith
  · -- 各扇形・三角形は図形に含まれる。
    have hmem : ∀ a b : ℝ, |a| ≤ cos θ → |b| ≤ cos θ → a ^ 2 + b ^ 2 ≤ 1 →
        (a, b) ∈ {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} :=
      fun a b ha hb h ↦ ⟨ha, hb, h⟩
    have hc : |cos θ| ≤ cos θ := (abs_of_pos hc0).le
    have hc' : |-cos θ| ≤ cos θ := by rw [abs_neg]; exact hc
    have hs : |sin θ| ≤ cos θ := by rw [abs_of_nonneg hs0]; exact hsc
    have hs' : |-sin θ| ≤ cos θ := by rw [abs_neg]; exact hs
    have h0 : (0 : ℝ × ℝ) ∈
        {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} :=
      hmem 0 0 (by simpa using hc0.le) (by simpa using hc0.le) (by norm_num)
    have hT : ∀ P Q : ℝ × ℝ,
        P ∈ {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} →
        Q ∈ {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} →
        convexHull ℝ {0, P, Q} ⊆
          {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} :=
      fun P Q hP hQ ↦ convexHull_min (by
        rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨h0, hP, hQ⟩) (convex_slice _)
    refine Set.union_subset (Set.iUnion_subset fun k ↦ ?_) (Set.union_subset (Set.union_subset
      (Set.union_subset (hT _ _ (hmem _ _ hc hs' (by linarith))
        (hmem _ _ hc hs (by linarith)))
      (hT _ _ (hmem _ _ hs hc (by linarith)) (hmem _ _ hs' hc (by linarith))))
      (hT _ _ (hmem _ _ hc' hs (by linarith)) (hmem _ _ hc' hs' (by linarith))))
      (hT _ _ (hmem _ _ hs' hc' (by linarith)) (hmem _ _ hs hc' (by linarith))))
    -- 扇形の点 (ρ cos φ, ρ sin φ) は，ψ = φ - kπ/2（θ ≤ ψ ≤ π/2 - θ）として
    -- |cos φ|，|sin φ| ≤ cos θ を満たす。
    rintro _ ⟨ρ, ⟨hρ0, hρ1⟩, φ, ⟨hφ1, hφ2⟩, rfl⟩
    have hψc : |cos (φ - (k : ℕ) * (π / 2))| ≤ cos θ := by
      rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
      exact cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) (by linarith)
    have hψs : |sin (φ - (k : ℕ) * (π / 2))| ≤ cos θ := by
      rw [← cos_pi_div_two_sub, abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
      exact cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) (by linarith)
    obtain ⟨h1, h2⟩ := abs_cos_sin_add_nat_mul_le hψc hψs k
    rw [sub_add_cancel] at h1 h2
    have hρ : (ρ * cos φ) ^ 2 + (ρ * sin φ) ^ 2 = ρ ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    refine hmem _ _ ?_ ?_ (by rw [hρ]; exact pow_le_one₀ hρ0 hρ1)
    · rw [abs_mul, abs_of_nonneg hρ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ1).trans h1
    · rw [abs_mul, abs_of_nonneg hρ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hρ1).trans h2

/-- (2)(ii) の別解で使う：原点を中心とする，偏角 a から b までと c から d までの角の範囲
（b ≤ c，d ≤ a + 2π）は，偏角 a，c の半直線を含む直線上でしか重ならない。 -/
theorem mem_line_of_mem_angles {a b c d ρ φ ρ' φ' : ℝ} (hbc : b ≤ c) (hd : d ≤ a + 2 * π)
    (hρ : 0 ≤ ρ) (hφ : φ ∈ Set.Icc a b) (hρ' : 0 ≤ ρ') (hφ' : φ' ∈ Set.Icc c d)
    (hx : ρ * cos φ = ρ' * cos φ') (hy : ρ * sin φ = ρ' * sin φ') :
    sin a * (ρ * cos φ) - cos a * (ρ * sin φ) = 0 ∨
      sin c * (ρ * cos φ) - cos c * (ρ * sin φ) = 0 := by
  obtain ⟨h1, h2⟩ := hφ
  obtain ⟨h3, h4⟩ := hφ'
  rcases hρ.eq_or_lt with rfl | hpos
  · simp
  -- 原点以外の点では，原点からの距離が等しいから ρ = ρ'
  have hsq : ρ ^ 2 = ρ' ^ 2 := by
    linear_combination (ρ * cos φ + ρ' * cos φ') * hx + (ρ * sin φ + ρ' * sin φ') * hy -
      ρ ^ 2 * sin_sq_add_cos_sq φ + ρ' ^ 2 * sin_sq_add_cos_sq φ'
  obtain rfl : ρ = ρ' := (sq_eq_sq₀ hρ hρ').1 hsq
  have hcos := mul_left_cancel₀ hpos.ne' hx
  have hsin := mul_left_cancel₀ hpos.ne' hy
  -- 0 ≤ φ' - φ ≤ 2π で cos(φ' - φ) = 1 だから，φ' = φ（= c）か φ' = φ + 2π（φ = a）
  have h1' : cos (φ' - φ) = 1 := by
    rw [cos_sub, ← hcos, ← hsin]
    linear_combination sin_sq_add_cos_sq φ
  rcases (show φ' - φ ≤ 2 * π by linarith).eq_or_lt with h | h
  · obtain rfl : φ = a := by linarith
    left
    ring
  · have h0 := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h).1 h1'
    obtain rfl : φ = c := by linarith
    right
    ring

/-- (2)(ii) の別解で使う：偏角 α から β まで（α ≤ β < α + π）の，原点を中心とする半径 1 の扇形は，
原点と弧の両端を頂点とする三角形を含む。 -/
theorem triangle_subset_sector {α β : ℝ} (hαβ : α ≤ β) (hβ : β < α + π) :
    convexHull ℝ {(0 : ℝ × ℝ), (cos α, sin α), (cos β, sin β)} ⊆
      {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ φ ∈ Set.Icc α β, p = (ρ * cos φ, ρ * sin φ)} := by
  intro p hp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := NyushiMath.mem_convexHull_triangle_zero_iff.1 hp
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  rcases hαβ.eq_or_lt with rfl | hlt
  · -- α = β のとき，三角形は線分につぶれている
    exact ⟨a + b, ⟨by linarith, hab⟩, α, ⟨le_rfl, le_rfl⟩, by rw [add_mul, add_mul]⟩
  have hs : 0 ≤ sin (β - α) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [sin_sub] at hs
  refine mem_sector_of hlt hβ.le ?_ ?_ ?_
  · -- 2 つの単位ベクトルの内積は 1 以下なので，|aP + bQ|² ≤ (a + b)² ≤ 1
    have hc := cos_le_one (β - α)
    rw [cos_sub] at hc
    have h : (a * cos α + b * cos β) ^ 2 + (a * sin α + b * sin β) ^ 2 =
        a ^ 2 + b ^ 2 + 2 * (a * b) * (cos β * cos α + sin β * sin α) := by
      linear_combination a ^ 2 * sin_sq_add_cos_sq α + b ^ 2 * sin_sq_add_cos_sq β
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)]
  · linarith [mul_nonneg hb hs]
  · linarith [mul_nonneg ha hs]

/-- (2)(ii) の別解で使う：扇形はコンパクト。 -/
theorem isCompact_sector (α β : ℝ) :
    IsCompact {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1, ∃ φ ∈ Set.Icc α β,
      p = (ρ * cos φ, ρ * sin φ)} := by
  convert (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc α β)).image
    (f := fun q : ℝ × ℝ ↦ (q.1 * cos q.2, q.1 * sin q.2)) (by fun_prop) using 1
  ext p
  constructor
  · rintro ⟨ρ, hρ, φ, hφ, rfl⟩
    exact ⟨(ρ, φ), ⟨hρ, hφ⟩, rfl⟩
  · rintro ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩
    exact ⟨ρ, hρ, φ, hφ, rfl⟩

/-- (2)(ii) の別解で使う：`slice_eq_union` の 8 つの部分は，境界の線分（原点からの半直線上）でしか
重ならないので，和集合の面積は各部分の面積の和。 -/
theorem volume_union_eq_sum {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 4)) :
    volume ((⋃ k : Fin 4, {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1,
        ∃ φ ∈ Set.Icc (θ + (k : ℕ) * (π / 2)) (π / 2 - θ + (k : ℕ) * (π / 2)),
          p = (ρ * cos φ, ρ * sin φ)}) ∪
      (convexHull ℝ {0, (cos θ, -sin θ), (cos θ, sin θ)} ∪
        convexHull ℝ {0, (sin θ, cos θ), (-sin θ, cos θ)} ∪
        convexHull ℝ {0, (-cos θ, sin θ), (-cos θ, -sin θ)} ∪
        convexHull ℝ {0, (-sin θ, -cos θ), (sin θ, -cos θ)})) =
      (∑ k : Fin 4, volume {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1,
        ∃ φ ∈ Set.Icc (θ + (k : ℕ) * (π / 2)) (π / 2 - θ + (k : ℕ) * (π / 2)),
          p = (ρ * cos φ, ρ * sin φ)}) +
      (volume (convexHull ℝ {0, (cos θ, -sin θ), (cos θ, sin θ)}) +
        volume (convexHull ℝ {0, (sin θ, cos θ), (-sin θ, cos θ)}) +
        volume (convexHull ℝ {0, (-cos θ, sin θ), (-cos θ, -sin θ)}) +
        volume (convexHull ℝ {0, (-sin θ, -cos θ), (sin θ, -cos θ)})) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hpi := pi_pos
  -- 番号 k の扇形・三角形は，偏角 lo から hi までの範囲にある
  let lo : Fin 4 ⊕ Fin 4 → ℝ :=
    Sum.elim (fun k ↦ θ + (k : ℕ) * (π / 2)) fun k ↦ (k : ℕ) * (π / 2) - θ
  let hi : Fin 4 ⊕ Fin 4 → ℝ :=
    Sum.elim (fun k ↦ π / 2 - θ + (k : ℕ) * (π / 2)) fun k ↦ (k : ℕ) * (π / 2) + θ
  let sector : ℝ → ℝ → Set (ℝ × ℝ) := fun α β ↦
    {p | ∃ ρ ∈ Set.Icc 0 1, ∃ φ ∈ Set.Icc α β, p = (ρ * cos φ, ρ * sin φ)}
  let S : Fin 4 ⊕ Fin 4 → Set (ℝ × ℝ) := Sum.elim (fun k ↦ sector (lo (.inl k)) (hi (.inl k)))
    fun k ↦ convexHull ℝ {0, (cos (lo (.inr k)), sin (lo (.inr k))),
      (cos (hi (.inr k)), sin (hi (.inr k)))}
  have hsub : ∀ i, S i ⊆ sector (lo i) (hi i) := by
    rintro (k | k)
    · exact subset_rfl
    · exact triangle_subset_sector (by simp only [lo, hi, Sum.elim_inr]; linarith)
        (by simp only [lo, hi, Sum.elim_inr]; linarith)
  have hcpt : ∀ i, IsCompact (S i) := by
    rintro (k | k)
    · exact isCompact_sector _ _
    · exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  -- 8 つの角の範囲は，1 周の中で互いに重ならない
  have hangle : ∀ i j, i ≠ j →
      (hi i ≤ lo j ∧ hi j ≤ lo i + 2 * π) ∨ (hi j ≤ lo i ∧ hi i ≤ lo j + 2 * π) := by
    have hlt : ∀ k l : Fin 4, k < l → ((k : ℕ) : ℝ) * (π / 2) + π / 2 ≤ (l : ℕ) * (π / 2) := by
      intro k l h
      have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
      nlinarith
    have hle : ∀ k l : Fin 4, ((k : ℕ) : ℝ) * (π / 2) ≤ (l : ℕ) * (π / 2) + 3 * (π / 2) := by
      intro k l
      have : ((k : ℕ) : ℝ) ≤ (l : ℕ) + 3 := by exact_mod_cast (by omega : (k : ℕ) ≤ l + 3)
      nlinarith
    rintro (k | k) (l | l) hkl <;> simp only [lo, hi, Sum.elim_inl, Sum.elim_inr] <;>
      rcases lt_trichotomy k l with h | h | h
    all_goals first
      | exact absurd (congrArg _ h) hkl
      | (left; constructor <;> linarith [hlt _ _ h, hle k l, hle l k])
      | (right; constructor <;> linarith [hlt _ _ h, hle k l, hle l k])
      | (subst h; left; constructor <;> linarith)
      | (subst h; right; constructor <;> linarith)
  -- 重なりは，原点を通る偏角 lo k の直線の上にある
  let f : Fin 4 ⊕ Fin 4 → ℝ × ℝ →ₗ[ℝ] ℝ := fun k ↦
    sin (lo k) • LinearMap.fst ℝ ℝ ℝ - cos (lo k) • LinearMap.snd ℝ ℝ ℝ
  have hf : ∀ k, f k ≠ 0 := fun k h ↦ by
    have h1 : sin (lo k) = 0 := by simpa [f] using LinearMap.congr_fun h (1, 0)
    have h2 : cos (lo k) = 0 := by simpa [f] using LinearMap.congr_fun h (0, 1)
    simpa [h1, h2] using sin_sq_add_cos_sq (lo k)
  have hline : Pairwise fun i j ↦ S i ∩ S j ⊆ ⋃ k, {x | f k x = 0} := by
    rintro i j hij p ⟨hpi, hpj⟩
    obtain ⟨ρ, hρ, φ, hφ, rfl⟩ := hsub i hpi
    obtain ⟨ρ', hρ', φ', hφ', h⟩ := hsub j hpj
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    rw [Set.mem_iUnion]
    rcases hangle i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases mem_line_of_mem_angles h1 h2 hρ.1 hφ hρ'.1 hφ' hx hy with h | h
      · exact ⟨i, by simpa [f] using h⟩
      · exact ⟨j, by simpa [f] using h⟩
    · rcases mem_line_of_mem_angles h1 h2 hρ'.1 hφ' hρ.1 hφ hx.symm hy.symm with h | h
      · exact ⟨j, by simpa [f, hx, hy] using h⟩
      · exact ⟨i, by simpa [f, hx, hy] using h⟩
  have key := NyushiMath.volume_iUnion_of_inter_subset_hyperplanes volume hcpt hf 0 hline
  rw [← ENNReal.toReal_sum fun i _ ↦ (hcpt i).measure_lt_top.ne,
    ENNReal.toReal_eq_toReal_iff' (isCompact_iUnion hcpt).measure_lt_top.ne
      (ENNReal.sum_ne_top.2 fun i _ ↦ (hcpt i).measure_lt_top.ne),
    Set.iUnion_sum, Fintype.sum_sum_type] at key
  -- 三角形の頂点を θ の三角関数で表す
  have e2 : (2 : ℝ) * (π / 2) = π := by ring
  have e3 : (3 : ℝ) * (π / 2) = π + π / 2 := by ring
  have hT0 : S (.inr 0) = convexHull ℝ {0, (cos θ, -sin θ), (cos θ, sin θ)} := by
    simp [S, lo, hi]
  have hT1 : S (.inr 1) = convexHull ℝ {0, (sin θ, cos θ), (-sin θ, cos θ)} := by
    simp [S, lo, hi, cos_pi_div_two_sub, sin_pi_div_two_sub, add_comm (π / 2) θ,
      cos_add_pi_div_two, sin_add_pi_div_two]
  have hT2 : S (.inr 2) = convexHull ℝ {0, (-cos θ, sin θ), (-cos θ, -sin θ)} := by
    simp [S, lo, hi, e2, cos_pi_sub, sin_pi_sub, add_comm π θ, cos_add_pi, sin_add_pi]
  have hT3 : S (.inr 3) = convexHull ℝ {0, (-sin θ, -cos θ), (sin θ, -cos θ)} := by
    simp [S, lo, hi, e3, cos_sub, sin_sub, cos_add, sin_add]
  have hU : ⋃ k : Fin 4, S (.inr k) = S (.inr 0) ∪ S (.inr 1) ∪ S (.inr 2) ∪ S (.inr 3) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ, or_assoc]
    simp
  rw [hU, Fin.sum_univ_four (fun k ↦ volume (S (.inr k))), hT0, hT1, hT2, hT3] at key
  exact key

/-- (2)(ii) の別解で使う：原点と 2 点 P(x₁, y₁)，Q(x₂, y₂) を頂点とする三角形の面積が
c（c = ½|x₁y₂ - x₂y₁|）のとき，その面積（`volume`）は c。 -/
theorem volume_triangle_origin_eq {P Q : ℝ × ℝ} {c : ℝ} (hc : |P.1 * Q.2 - Q.1 * P.2| / 2 = c) :
    volume (convexHull ℝ {0, P, Q}) = ENNReal.ofReal c := by
  have hfin : volume (convexHull ℝ {(0 : ℝ × ℝ), P, Q}) ≠ ⊤ :=
    ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, NyushiMath.area_triangle_origin, hc]

/-- (2)(ii) の別解で使う：切り口の面積は，中心角 π/2 - 2θ の扇形 4 つと，
2 辺の長さ 1，間の角 2θ の三角形（△RPQ と合同）4 つの面積の和
π · (2π - 8θ)/(2π) + 4 · ½ · 1 · 1 · sin 2θ = π - 4θ + 2 sin 2θ。 -/
theorem volume_slice {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 4)) :
    volume {w : ℝ × ℝ | |w.1| ≤ cos θ ∧ |w.2| ≤ cos θ ∧ w.1 ^ 2 + w.2 ^ 2 ≤ 1} =
      ENNReal.ofReal (π - 4 * θ + 2 * sin (2 * θ)) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hpi := pi_pos
  have hcr : 0 ≤ cos θ * sin θ :=
    mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith))
  -- 扇形の面積は ½ · 1² · (π/2 - 2θ)。
  have hS : ∀ k : Fin 4, volume {p : ℝ × ℝ | ∃ ρ ∈ Set.Icc 0 1,
      ∃ φ ∈ Set.Icc (θ + (k : ℕ) * (π / 2)) (π / 2 - θ + (k : ℕ) * (π / 2)),
        p = (ρ * cos φ, ρ * sin φ)} = ENNReal.ofReal ((π / 2 - 2 * θ) / 2) := by
    intro k
    rw [NyushiMath.volume_sector zero_le_one (by linarith) (by linarith)]
    congr 1
    ring
  -- 三角形の面積は ½ · |2 cos θ sin θ| = cos θ sin θ。
  have hT : ∀ P Q : ℝ × ℝ, |P.1 * Q.2 - Q.1 * P.2| / 2 = cos θ * sin θ →
      volume (convexHull ℝ {0, P, Q}) = ENNReal.ofReal (cos θ * sin θ) :=
    fun P Q h ↦ volume_triangle_origin_eq h
  have key : ∀ x : ℝ, x = 2 * (cos θ * sin θ) → |x| / 2 = cos θ * sin θ := by
    rintro x rfl
    rw [abs_of_nonneg (by positivity)]
    ring
  rw [slice_eq_union ⟨hθ0, hθ1⟩, volume_union_eq_sum ⟨hθ0, hθ1⟩, Fin.sum_univ_four, hS, hS, hS, hS,
    hT _ _ (key _ (by ring)), hT _ _ (key _ (by ring)), hT _ _ (key _ (by ring)),
    hT _ _ (key _ (by ring))]
  set a := (π / 2 - 2 * θ) / 2 with ha
  set b := cos θ * sin θ with hb
  have ha0 : 0 ≤ a := by linarith
  have h : π - 4 * θ + 2 * sin (2 * θ) = a + a + a + a + (b + b + b + b) := by
    rw [sin_two_mul, ha, hb]
    ring
  rw [h, ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_add (by linarith) ha0,
    ENNReal.ofReal_add (by linarith) ha0, ENNReal.ofReal_add ha0 ha0,
    ENNReal.ofReal_add (by linarith) hcr, ENNReal.ofReal_add (by linarith) hcr,
    ENNReal.ofReal_add hcr hcr]

/-- (2)(ii) 別解（扇形と三角形への分割）：t が (1) の範囲にあり，∠PRQ = 2θ のとき，平面 z = t による
E の切り口の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は S = π - 4θ + 2 sin 2θ。 -/
theorem part2_2 {t : ℝ} (ht : t ∈ eightPoints) {P Q : Space} (hP : IsP t P) (hQ : IsQ t Q)
    {θ : ℝ} (hθ : ∠ P (R t) Q = 2 * θ) :
    (μHE[2] (plane t ∩ E)).toReal = π - 4 * θ + 2 * sin (2 * θ) := by
  have hθ' := (theta_mem ht hP hQ hθ).1
  rw [area_section_eq ht hP hQ hθ, volume_slice hθ', ENNReal.toReal_ofReal (area_nonneg hθ')]

end Alt.Sector

namespace Alt.VerticalSlice

/-- E のうち |y| ≤ |x| の部分：高さは 0 ≤ z ≤ 2 - |x|。 -/
def part : Set (ℝ × ℝ × ℝ) :=
  {q | |q.2.1| ≤ |q.1| ∧ q.1 ^ 2 + q.2.1 ^ 2 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 2 - |q.1|}

/-- |y| ≤ |x| の部分は閉集合。 -/
theorem isClosed_part : IsClosed part :=
  IsClosed.inter (isClosed_le (f := fun q : ℝ × ℝ × ℝ ↦ |q.2.1|) (g := fun q ↦ |q.1|)
      (by fun_prop) (by fun_prop)) <|
    IsClosed.inter (isClosed_le (f := fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) (g := fun _ ↦ 1)
      (by fun_prop) (by fun_prop)) <|
    IsClosed.inter (isClosed_le (f := fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) (g := fun q ↦ q.2.2)
      (by fun_prop) (by fun_prop)) <|
    isClosed_le (f := fun q : ℝ × ℝ × ℝ ↦ q.2.2) (g := fun q ↦ 2 - |q.1|)
      (by fun_prop) (by fun_prop)

/-- |y| ≤ |x| の部分の点は |x| ≤ 1，|y| ≤ 1，0 ≤ z ≤ 2 を満たす。 -/
theorem part_subset : part ⊆ Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 ×ˢ Set.Icc 0 2 := by
  rintro ⟨x, y, z⟩ ⟨-, h₂, h₃, h₄⟩
  dsimp only at h₂ h₃ h₄
  exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)),
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)), h₃, by linarith [abs_nonneg x]⟩

/-- E は，|y| ≤ |x| の部分と，それを平面 x = y に関して折り返した |x| ≤ |y| の部分の和集合。 -/
theorem preimage_E :
    (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : Space)) ⁻¹' E =
      part ∪ (fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2)) ⁻¹' part := by
  ext ⟨x, y, z⟩
  simp only [Set.mem_preimage, mem_E_iff, Set.mem_union, part, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨hz, hx, hy, h⟩
    rcases le_total |y| |x| with hxy | hxy
    · exact Or.inl ⟨hxy, h, hz, by linarith⟩
    · exact Or.inr ⟨hxy, by linarith, hz, by linarith⟩
  · rintro (⟨hxy, h, hz, hx⟩ | ⟨hxy, h, hz, hy⟩)
    · exact ⟨hz, by linarith, by linarith, h⟩
    · exact ⟨hz, by linarith, by linarith, by linarith⟩

/-- 2 平面 y = x，y = -x の体積は 0。 -/
theorem volume_abs_eq : volume {q : ℝ × ℝ × ℝ | |q.1| = |q.2.1|} = 0 := by
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let f : ℝ → ℝ × ℝ × ℝ →ₗ[ℝ] ℝ := fun c ↦
    LinearMap.fst ℝ ℝ (ℝ × ℝ) - c • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf : ∀ c, f c ≠ 0 := fun c h ↦ by
    have := LinearMap.congr_fun h (1, 0, 0)
    simp [f] at this
  have h : ∀ c, volume {q | f c q = 0} = 0 := fun c ↦
    NyushiMath.addHaar_setOf_linear_eq volume (hf c) 0
  refine measure_mono_null (t := {q | f 1 q = 0} ∪ {q | f (-1) q = 0}) ?_
    (measure_union_null (h 1) (h (-1)))
  intro q hq
  rcases abs_eq_abs.1 hq with hq | hq
  · left
    simp [f, hq]
  · right
    simp [f, hq]

/-- 対称性より，E の体積は |y| ≤ |x| の部分の体積の 2 倍。 -/
theorem volume_E_eq : (volume E).toReal = 2 * (volume part).toReal := by
  have hs := NyushiMath.volume_preserving_swap_xy
  have hfin : volume part ≠ ⊤ :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).isBounded.subset
      part_subset).measure_lt_top.ne
  have hd : AEDisjoint volume part ((fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.1, q.2.2)) ⁻¹' part) :=
    measure_mono_null (fun q hq ↦ le_antisymm hq.2.1 hq.1.1) volume_abs_eq
  have hm := isClosed_part.measurableSet.nullMeasurableSet (μ := volume)
  rw [← NyushiMath.volume_preimage_toLp_fin_three, preimage_E,
    measure_union₀ (hm.preimage hs.quasiMeasurePreserving) hd, hs.measure_preimage hm,
    ENNReal.toReal_add hfin hfin, two_mul]

/-- |y| ≤ |x| の部分の，平面 x = u（-1 ≤ u ≤ 1）による切り口は，|y| ≤ min(|u|, √(1 - u²))，
0 ≤ z ≤ 2 - |u| の長方形で，面積は 2 min(|u|, √(1 - u²))・(2 - |u|)。 -/
theorem area_slice {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    (volume {w : ℝ × ℝ | (u, w) ∈ part}).toReal = 2 * min |u| √(1 - u ^ 2) * (2 - |u|) := by
  have hu₁ : |u| ≤ 1 := abs_le.2 hu
  have hu₂ : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h : {w : ℝ × ℝ | (u, w) ∈ part} =
      Set.Icc (-min |u| √(1 - u ^ 2)) (min |u| √(1 - u ^ 2)) ×ˢ Set.Icc 0 (2 - |u|) := by
    ext ⟨y, z⟩
    have hy : u ^ 2 + y ^ 2 ≤ 1 ↔ |y| ≤ √(1 - u ^ 2) := by
      rw [Real.le_sqrt (abs_nonneg y) hu₂, sq_abs, le_sub_iff_add_le']
    simp only [part, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
    rw [← abs_le, le_min_iff, ← hy, le_sub_iff_add_le', and_assoc]
  have hm : 0 ≤ min |u| √(1 - u ^ 2) := le_min (abs_nonneg u) (Real.sqrt_nonneg _)
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- 0 ≤ x ≤ √2/2 では min(x, √(1 - x²)) = x で，
∫_0^{√2/2} 2x(2 - x) dx = 1 - √2/6。 -/
theorem integral_left :
    ∫ u in (0 : ℝ)..√2 / 2, 2 * min |u| √(1 - u ^ 2) * (2 - |u|) = 1 - √2 / 6 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : Set.EqOn (fun u ↦ 2 * min |u| √(1 - u ^ 2) * (2 - |u|)) (fun u ↦ 4 * u - 2 * u ^ 2)
      (Set.uIcc 0 (√2 / 2)) := by
    intro u hu
    rw [Set.uIcc_of_le (by positivity)] at hu
    have hu2 : u ^ 2 ≤ 1 / 2 := by nlinarith [hu.1, hu.2]
    simp only [abs_of_nonneg hu.1,
      min_eq_left (Real.le_sqrt_of_sq_le (by linarith : u ^ 2 ≤ 1 - u ^ 2))]
    ring
  have hc₁ : Continuous fun u : ℝ ↦ 4 * u := by fun_prop
  have hc₂ : Continuous fun u : ℝ ↦ 2 * u ^ 2 := by fun_prop
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_sub
    (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  linear_combination (1 / 2 - √2 / 12) * h2

/-- ∫_{√2/2}^1 2x√(1 - x²) dx = ∫_0^{1/2} √s ds = √2/6（s = 1 - x²）。 -/
theorem integral_mul_sqrt : ∫ u in √2 / 2..1, 2 * u * √(1 - u ^ 2) = √2 / 6 := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := √2 / 2) (b := 1)
    (f := fun u : ℝ ↦ 1 - u ^ 2) (f' := fun u ↦ -(2 * u)) (g := fun s ↦ √s)
    (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).const_sub 1) (by fun_prop) (by fun_prop)
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2' : √(1 / 2) = √2 / 2 := by
    rw [← h2, Real.sqrt_sq (by positivity)]
  have e : ∀ u : ℝ, 2 * u * √(1 - u ^ 2) =
      -(((fun s ↦ √s) ∘ fun u : ℝ ↦ 1 - u ^ 2) u * -(2 * u)) := fun u ↦ by
    simp only [Function.comp]
    ring
  rw [intervalIntegral.integral_congr fun u _ ↦ e u, intervalIntegral.integral_neg, h]
  simp only [h2]
  rw [NyushiMath.integral_sqrt (by norm_num) (by norm_num),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h2']
  norm_num
  ring

/-- √2/2 ≤ x ≤ 1 では min(x, √(1 - x²)) = √(1 - x²) で，∫_{√2/2}^1 2√(1 - x²)(2 - x) dx は，
2 の部分（弓形の面積の 2 倍）が 2(π/4 - 1/2)，x の部分が √2/6 なので，π/2 - 1 - √2/6。 -/
theorem integral_right :
    ∫ u in √2 / 2..1, 2 * min |u| √(1 - u ^ 2) * (2 - |u|) = π / 2 - 1 - √2 / 6 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h1 : √2 / 2 ≤ 1 := by nlinarith
  have h : Set.EqOn (fun u ↦ 2 * min |u| √(1 - u ^ 2) * (2 - |u|))
      (fun u ↦ 2 * (2 * √(1 - u ^ 2)) - 2 * u * √(1 - u ^ 2)) (Set.uIcc (√2 / 2) 1) := by
    intro u hu
    rw [Set.uIcc_of_le h1] at hu
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hu2 : 1 / 2 ≤ u ^ 2 := by nlinarith [hu.1]
    simp only [abs_of_nonneg hu0,
      min_eq_right (Real.sqrt_le_iff.2 ⟨hu0, (by linarith : 1 - u ^ 2 ≤ u ^ 2)⟩)]
    ring
  have hφ := NyushiMath.integral_sqrt_one_sub_sq_cos (φ := π / 4)
    ⟨by positivity, by linarith [pi_pos]⟩
  rw [cos_pi_div_four, sin_pi_div_four] at hφ
  have hc₁ : Continuous fun u : ℝ ↦ 2 * (2 * √(1 - u ^ 2)) := by fun_prop
  have hc₂ : Continuous fun u : ℝ ↦ 2 * u * √(1 - u ^ 2) := by fun_prop
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_sub
    (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    hφ, integral_mul_sqrt]
  linear_combination (-1 / 2 : ℝ) * h2

/-- |y| ≤ |x| の部分の体積は，x ≥ 0 の部分の 2 倍で，
2{(1 - √2/6) + (π/2 - 1 - √2/6)} = π - 2√2/3。 -/
theorem volume_part : (volume part).toReal = π - 2 * √2 / 3 := by
  have hb : Bornology.IsBounded part :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).isBounded.subset part_subset
  have hc : Continuous fun u : ℝ ↦ 2 * min |u| √(1 - u ^ 2) * (2 - |u|) := by fun_prop
  have hi := fun a b ↦ hc.intervalIntegrable (μ := volume) a b
  have hsymm : ∫ u in (-1 : ℝ)..0, 2 * min |u| √(1 - u ^ 2) * (2 - |u|) =
      ∫ u in (0 : ℝ)..1, 2 * min |u| √(1 - u ^ 2) * (2 - |u|) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      fun u : ℝ ↦ 2 * min |u| √(1 - u ^ 2) * (2 - |u|)
    simpa only [abs_neg, neg_sq, neg_zero] using h.symm
  rw [NyushiMath.volume_eq_integral_slice isClosed_part.measurableSet hb (by norm_num)
      (fun q hq ↦ (part_subset hq).1),
    intervalIntegral.integral_congr fun u hu ↦ area_slice (by
      rwa [Set.uIcc_of_le (by norm_num)] at hu),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1), hsymm,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (√2 / 2)) (hi (√2 / 2) 1),
    integral_left, integral_right]
  ring

/-- (3) 別解（x 軸に垂直な平面で切る）：E の体積は V = 2π - 4√2/3。 -/
theorem part3 : (volume E).toReal = 2 * π - 4 * √2 / 3 := by
  rw [volume_E_eq, volume_part]
  ring

end Alt.VerticalSlice

end NyushiMath.YNU.Y2025.LateScience.Problem05
