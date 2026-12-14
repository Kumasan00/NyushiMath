module

public import Mathlib
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 東北大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Humanities.Problem03

open MeasureTheory

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四面体 OABC：4点 O, A, B, C は同一平面上にない。 -/
def IsTetrahedron (O A B C : Space) : Prop := ¬ Coplanar ℝ ({O, A, B, C} : Set Space)

/-- 点 D は AD→ = 3AB→ + 2AC→ を満たす。 -/
def IsD (A B C D : Space) : Prop := D -ᵥ A = (3 : ℝ) • (B -ᵥ A) + (2 : ℝ) • (C -ᵥ A)

/-- 問題の設定：四面体 OABC と点 D。 -/
def Setting (O A B C D : Space) : Prop := IsTetrahedron O A B C ∧ IsD A B C D

/-- 四面体 OABC の体積 V：4点 O, A, B, C の凸包の体積。 -/
noncomputable def tetraVolume (O A B C : Space) : ℝ :=
  (volume (convexHull ℝ ({O, A, B, C} : Set Space))).toReal

/-- 四角錐 OABDC の体積：5点 O, A, B, D, C の凸包の体積。 -/
noncomputable def pyramidVolume (O A B D C : Space) : ℝ :=
  (volume (convexHull ℝ ({O, A, B, D, C} : Set Space))).toReal

/-- P は線分 AD と線分 BC の交点。 -/
def IsP (A B C D P : Space) : Prop := P ∈ segment ℝ A D ∧ P ∈ segment ℝ B C

/-- 四面体 OABC は1辺の長さが1の正四面体（6辺の長さがすべて1）。 -/
def IsRegularTetrahedron (O A B C : Space) : Prop :=
  dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧ dist A B = 1 ∧ dist A C = 1 ∧ dist B C = 1

/-- 点 D の位置ベクトル：AD→ = 3AB→ + 2AC→ より D = -4A + 3B + 2C。 -/
theorem D_eq {A B C D : Space} (hD : IsD A B C D) :
    D = (-4 : ℝ) • A + (3 : ℝ) • B + (2 : ℝ) • C := by
  unfold IsD at hD
  simp only [vsub_eq_sub] at hD
  linear_combination (norm := module) hD

/-- 1辺の長さが1の正四面体 OABC と点 D で，問題の設定をみたすものが存在する：a = √2/2 として
O(0, 0, 0)，A(a, a, 0)，B(a, 0, a)，C(0, a, a)，D = -4A + 3B + 2C。 -/
theorem exists_setting :
    ∃ O A B C D : Space, Setting O A B C D ∧ IsRegularTetrahedron O A B C := by
  set a := √2 / 2 with ha_def
  have h2 : a ^ 2 = 1 / 2 := by rw [ha_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ha : a ≠ 0 := by positivity
  set A : Space := !₂[a, a, 0]
  set B : Space := !₂[a, 0, a]
  set C : Space := !₂[0, a, a]
  refine ⟨0, A, B, C, (-4 : ℝ) • A + (3 : ℝ) • B + (2 : ℝ) • C, ⟨?_, ?_⟩, ?_⟩
  · -- AB→，AC→ は1次独立で，OA→ は AB→，AC→ の1次結合で書けないので，同一平面上にない。
    intro hc
    have hi : LinearIndependent ℝ ![A -ᵥ 0, B -ᵥ 0] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have e₀ := congrArg (fun p : Space ↦ p.ofLp 1) hst
      have e₂ := congrArg (fun p : Space ↦ p.ofLp 2) hst
      simp [A, B] at e₀ e₂
      exact ⟨e₀.resolve_right ha, e₂.resolve_right ha⟩
    obtain ⟨s, u, hsu⟩ := NyushiMath.exists_eq_add_of_coplanar hc hi
    have e₀ := congrArg (fun p : Space ↦ p.ofLp 0) hsu
    have e₁ := congrArg (fun p : Space ↦ p.ofLp 1) hsu
    have e₂ := congrArg (fun p : Space ↦ p.ofLp 2) hsu
    simp only [Fin.isValue, vsub_eq_sub, sub_zero, Matrix.cons_val_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val,
      zero_add, C, A, B] at e₀ e₁ e₂
    have hs : s = 1 := mul_right_cancel₀ ha (by linarith)
    have hu : u = 1 := mul_right_cancel₀ ha (by linarith)
    rw [hs, hu] at e₀
    exact ha (by linarith)
  · unfold IsD
    simp only [vsub_eq_sub]
    module
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [A, B, C, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs,
        PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
      rw [Real.sqrt_eq_one] <;> linear_combination 2 * h2

/-- 線分 AD と線分 BC は交わる（(3) の交点 P が存在する）：P = (3/5)B + (2/5)C。 -/
theorem exists_isP {O A B C D : Space} (h : Setting O A B C D) : ∃ P, IsP A B C D P := by
  have hD := D_eq h.2
  refine ⟨(3 / 5 : ℝ) • B + (2 / 5 : ℝ) • C, ⟨4 / 5, 1 / 5, by norm_num, by norm_num, by norm_num,
    ?_⟩, ⟨3 / 5, 2 / 5, by norm_num, by norm_num, by norm_num, rfl⟩⟩
  rw [hD]
  module

/-- 4点の凸包の点は，和が 1 の非負の重みによる4点の重み付き和で書ける。 -/
theorem exists_of_mem_convexHull_four {P₀ P₁ P₂ P₃ x : Space}
    (hx : x ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set Space)) :
    ∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
      x = w₀ • P₀ + w₁ • P₁ + w₂ • P₂ + w₃ • P₃ := by
  rw [convexHull_insert (by simp), convexHull_insert (by simp), convexHull_pair,
    mem_convexJoin] at hx
  obtain ⟨p, hp, y, hy, a₀, b₀, ha₀, hb₀, hab₀, rfl⟩ := hx
  rw [Set.mem_singleton_iff] at hp
  subst hp
  rw [mem_convexJoin] at hy
  obtain ⟨q, hq, z, hz, a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hy
  rw [Set.mem_singleton_iff] at hq
  subst hq
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ := hz
  refine ⟨a₀, b₀ * a₁, b₀ * b₁ * a₂, b₀ * b₁ * b₂, ha₀, by positivity, by positivity,
    by positivity, by linear_combination hab₀ + b₀ * hab₁ + b₀ * b₁ * hab₂, by module⟩

/-- 和が 1 の非負の重みによる4点の重み付き和は，4点の凸包に属する。 -/
theorem mem_convexHull_four {P₀ P₁ P₂ P₃ : Space} {w₀ w₁ w₂ w₃ : ℝ} (h₀ : 0 ≤ w₀)
    (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (hw : w₀ + w₁ + w₂ + w₃ = 1) :
    w₀ • P₀ + w₁ • P₁ + w₂ • P₂ + w₃ • P₃ ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set Space) := by
  have := (convex_convexHull ℝ ({P₀, P₁, P₂, P₃} : Set Space)).sum_mem (t := Finset.univ)
    (w := ![w₀, w₁, w₂, w₃]) (z := ![P₀, P₁, P₂, P₃])
    (fun i _ ↦ by fin_cases i <;> simpa) (by simpa [Fin.sum_univ_four] using hw)
    (fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simpa [Fin.sum_univ_four, add_assoc] using this

/-- 5点の凸包の点は，和が 1 の非負の重みによる5点の重み付き和で書ける。 -/
theorem exists_of_mem_convexHull_five {P₀ P₁ P₂ P₃ P₄ x : Space}
    (hx : x ∈ convexHull ℝ ({P₀, P₁, P₂, P₃, P₄} : Set Space)) :
    ∃ w₀ w₁ w₂ w₃ w₄ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ 0 ≤ w₄ ∧
      w₀ + w₁ + w₂ + w₃ + w₄ = 1 ∧ x = w₀ • P₀ + w₁ • P₁ + w₂ • P₂ + w₃ • P₃ + w₄ • P₄ := by
  rw [convexHull_insert (by simp), mem_convexJoin] at hx
  obtain ⟨p, hp, y, hy, a, b, ha, hb, hab, rfl⟩ := hx
  rw [Set.mem_singleton_iff] at hp
  subst hp
  obtain ⟨w₁, w₂, w₃, w₄, h₁, h₂, h₃, h₄, hw, rfl⟩ := exists_of_mem_convexHull_four hy
  refine ⟨a, b * w₁, b * w₂, b * w₃, b * w₄, ha, by positivity, by positivity, by positivity,
    by positivity, by linear_combination hab + b * hw, by module⟩

/-- 四角錐 OABDC は，底面を対角線 AD で分けた2つの四面体 OABD と OADC を合わせたもの。 -/
theorem convexHull_eq_union {O A B C D : Space} (hD : IsD A B C D) :
    convexHull ℝ ({O, A, B, D, C} : Set Space) =
      convexHull ℝ {O, A, B, D} ∪ convexHull ℝ {O, A, D, C} := by
  have hD' := D_eq hD
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w₀, w₁, w₂, w₃, w₄, h₀, h₁, h₂, h₃, h₄, hw, rfl⟩ := exists_of_mem_convexHull_five hx
    rcases le_total (3 * w₄) (2 * w₂) with h | h
    -- 3w_C ≤ 2w_B のとき，w_B B + w_C C = (w_B - 3w_C/2)B + (5w_C/2)P と P = (4A + D)/5 から
    -- 四面体 OABD に入る。
    · left
      convert mem_convexHull_four (P₀ := O) (P₁ := A) (P₂ := B) (P₃ := D)
        (w₁ := w₁ + 2 * w₄) (w₂ := w₂ - 3 / 2 * w₄) (w₃ := w₃ + w₄ / 2) h₀ (by positivity)
        (by linarith) (by positivity) (by linarith) using 1
      rw [hD']
      module
    -- 2w_B ≤ 3w_C のときは同様に四面体 OADC に入る。
    · right
      convert mem_convexHull_four (P₀ := O) (P₁ := A) (P₂ := D) (P₃ := C)
        (w₁ := w₁ + 4 / 3 * w₂) (w₂ := w₃ + w₂ / 3) (w₃ := w₄ - 2 / 3 * w₂) h₀ (by positivity)
        (by positivity) (by linarith) (by linarith) using 1
      rw [hD']
      module
  · apply Set.union_subset <;> apply convexHull_mono <;> intro p hp <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢ <;> tauto

/-- 2つの四面体 OABD と OADC の共通部分は平面 OAD 上にある。 -/
theorem inter_subset_planeOAD {O A B C D : Space} (h : Setting O A B C D) :
    convexHull ℝ ({O, A, B, D} : Set Space) ∩ convexHull ℝ {O, A, D, C} ⊆
      affineSpan ℝ {O, A, D} := by
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨w₀, w₁, w₂, w₃, h₀, h₁, h₂, h₃, hw, hx⟩ := exists_of_mem_convexHull_four hx₁
  obtain ⟨v₀, v₁, v₂, v₃, g₀, g₁, g₂, g₃, hv, hx'⟩ := exists_of_mem_convexHull_four hx₂
  obtain ⟨hT, hD⟩ := h
  have hD' := D_eq hD
  obtain rfl : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
  obtain rfl : v₀ = 1 - v₁ - v₂ - v₃ := by linarith
  -- OX→ を a→, b→, c→ で表して係数比較すると，w_B = -(3/2)v_C より w_B = 0。
  obtain ⟨-, hb, hc⟩ := NyushiMath.coeff_eq_of_not_coplanar hT
    (x := w₁ - 4 * w₃) (y := w₂ + 3 * w₃) (z := 2 * w₃)
    (x' := v₁ - 4 * v₂) (y' := 3 * v₂) (z' := 2 * v₂ + v₃) (by
      rw [hD'] at hx hx'
      simp only [vsub_eq_sub]
      linear_combination (norm := module) hx' - hx)
  have hw₂ : w₂ = 0 := by linarith
  subst hw₂
  refine NyushiMath.mem_affineSpan_of_vsub_eq (O := O) (a := 1 - w₁ - 0 - w₃) (b := w₁) (c := w₃)
    (by ring) ?_
  rw [hx]
  simp only [vsub_eq_sub]
  module

/-- 3点 O, A, D を通る平面は空間全体ではない。 -/
theorem planeOAD_ne_top (O A D : Space) : affineSpan ℝ ({O, A, D} : Set Space) ≠ ⊤ := by
  intro htop
  have h2 := coplanar_iff_finrank_le_two.1 (coplanar_triple (k := ℝ) O A D)
  have h3 := congrArg (fun s : AffineSubspace ℝ Space ↦ Module.finrank ℝ s.direction) htop
  rw [direction_affineSpan, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at h3
  omega

/-- 2つの四面体 OABD と OADC の共通部分の体積は 0。 -/
theorem volume_inter_eq_zero {O A B C D : Space} (h : Setting O A B C D) :
    volume (convexHull ℝ ({O, A, B, D} : Set Space) ∩ convexHull ℝ {O, A, D, C}) = 0 :=
  measure_mono_null (inter_subset_planeOAD h)
    (Measure.addHaar_affineSubspace volume _ (planeOAD_ne_top O A D))

/-- 平面 ABC 上の3点 X, Y, Z を，AB→, AC→ を基準とする座標 p, q, r で表す
（AX→ = p₁AB→ + p₂AC→ など）と，四面体 OXYZ の体積は 2V × (座標平面上の三角形 pqr の面積)。
行列式で det(OX→, OY→, OZ→) = det(a→, b→, c→) × (三角形 pqr の面積の2倍) となる。 -/
theorem tetraVolume_eq_mul_area {O A B C X Y Z : Space} {p q r : ℝ × ℝ}
    (hX : X -ᵥ A = p.1 • (B -ᵥ A) + p.2 • (C -ᵥ A))
    (hY : Y -ᵥ A = q.1 • (B -ᵥ A) + q.2 • (C -ᵥ A))
    (hZ : Z -ᵥ A = r.1 • (B -ᵥ A) + r.2 • (C -ᵥ A)) :
    tetraVolume O X Y Z = 2 * tetraVolume O A B C * (volume (convexHull ℝ {p, q, r})).toReal := by
  have coord {W : Space} {s : ℝ × ℝ} (hW : W -ᵥ A = s.1 • (B -ᵥ A) + s.2 • (C -ᵥ A))
      (i : Fin 3) : W i = A i + s.1 * (B i - A i) + s.2 * (C i - A i) := by
    have := congrArg (· i) hW
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  rw [tetraVolume, tetraVolume, NyushiMath.volume_tetrahedron, NyushiMath.volume_tetrahedron,
    NyushiMath.area_triangle]
  have hdet : Matrix.det !![X 0 - O 0, X 1 - O 1, X 2 - O 2; Y 0 - O 0, Y 1 - O 1, Y 2 - O 2;
      Z 0 - O 0, Z 1 - O 1, Z 2 - O 2] = Matrix.det !![A 0 - O 0, A 1 - O 1, A 2 - O 2;
      B 0 - O 0, B 1 - O 1, B 2 - O 2; C 0 - O 0, C 1 - O 1, C 2 - O 2] *
      ((q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons, coord hX, coord hY, coord hZ]
    ring
  rw [hdet, abs_mul]
  ring

/-- 頂点 O が共通で，底面が同一平面 ABC 上にある2つの四面体 OXYZ, OX'Y'Z' の体積の比は
底面積の比に等しい（高さが共通）。底面積は AB→, AC→ を基準とする座標で測る（平面上の面積は
この座標での面積に比例するので，比は変わらない）。 -/
theorem tetraVolume_mul_area_eq {O A B C X Y Z X' Y' Z' : Space} {p q r p' q' r' : ℝ × ℝ}
    (hX : X -ᵥ A = p.1 • (B -ᵥ A) + p.2 • (C -ᵥ A))
    (hY : Y -ᵥ A = q.1 • (B -ᵥ A) + q.2 • (C -ᵥ A))
    (hZ : Z -ᵥ A = r.1 • (B -ᵥ A) + r.2 • (C -ᵥ A))
    (hX' : X' -ᵥ A = p'.1 • (B -ᵥ A) + p'.2 • (C -ᵥ A))
    (hY' : Y' -ᵥ A = q'.1 • (B -ᵥ A) + q'.2 • (C -ᵥ A))
    (hZ' : Z' -ᵥ A = r'.1 • (B -ᵥ A) + r'.2 • (C -ᵥ A)) :
    tetraVolume O X Y Z * (volume (convexHull ℝ {p', q', r'})).toReal =
      tetraVolume O X' Y' Z' * (volume (convexHull ℝ {p, q, r})).toReal := by
  rw [tetraVolume_eq_mul_area (O := O) hX hY hZ, tetraVolume_eq_mul_area (O := O) hX' hY' hZ']
  ring

/-- 四面体 OABD の体積は 2V：AB→, AC→ を基準とする座標で A(0, 0)，B(1, 0)，C(0, 1)，D(3, 2)
なので，△ABD = 1 = 2△ABC。 -/
theorem tetraVolume_OABD {O A B C D : Space} (hD : IsD A B C D) :
    tetraVolume O A B D = 2 * tetraVolume O A B C := by
  have h := tetraVolume_mul_area_eq (O := O) (X := A) (Y := B) (Z := D) (X' := A) (Y' := B)
    (Z' := C) (p := (0, 0)) (q := (1, 0)) (r := (3, 2))
    (p' := (0, 0)) (q' := (1, 0)) (r' := (0, 1)) (by simp) (by simp) hD (by simp) (by simp)
    (by simp)
  rw [NyushiMath.area_triangle, NyushiMath.area_triangle] at h
  norm_num at h
  linarith

/-- 四面体 OADC の体積は 3V：AB→, AC→ を基準とする座標で A(0, 0)，B(1, 0)，C(0, 1)，D(3, 2)
なので，△ADC = 3/2 = 3△ABC。 -/
theorem tetraVolume_OADC {O A B C D : Space} (hD : IsD A B C D) :
    tetraVolume O A D C = 3 * tetraVolume O A B C := by
  have h := tetraVolume_mul_area_eq (O := O) (X := A) (Y := D) (Z := C) (X' := A) (Y' := B)
    (Z' := C) (p := (0, 0)) (q := (3, 2)) (r := (0, 1))
    (p' := (0, 0)) (q' := (1, 0)) (r' := (0, 1)) (by simp) hD (by simp) (by simp) (by simp)
    (by simp)
  rw [NyushiMath.area_triangle, NyushiMath.area_triangle] at h
  norm_num at h
  linarith

/-- (1) 四面体 OABC の体積を V とすると，四角錐 OABDC の体積は 5V。 -/
theorem part1 {O A B C D : Space} (h : Setting O A B C D) :
    pyramidVolume O A B D C = 5 * tetraVolume O A B C := by
  have hc₁ := (Set.toFinite ({O, A, B, D} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  have hc₂ := (Set.toFinite ({O, A, D, C} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  -- 底面 ABDC を対角線 AD で分ける。四面体 OABD と OADC は体積 0 の部分でしか重ならないので，
  -- 体積は和になる。
  rw [pyramidVolume, convexHull_eq_union h.2,
    measure_union₀ hc₂.isClosed.measurableSet.nullMeasurableSet (volume_inter_eq_zero h),
    ENNReal.toReal_add hc₁.measure_lt_top.ne hc₂.measure_lt_top.ne]
  change tetraVolume O A B D + tetraVolume O A D C = _
  -- 高さが共通なので体積比は底面積比：△ABD = 2△ABC，△ADC = 3△ABC。
  rw [tetraVolume_OABD h.2, tetraVolume_OADC h.2]
  ring

namespace Alt.Determinant

/-- 四面体 OABD の体積は 2V：△ABD = 2△ABC（行列式で det(a→, b→, OD→) = 2 det(a→, b→, c→)）。 -/
theorem tetraVolume_OABD {O A B C D : Space} (hD : IsD A B C D) :
    tetraVolume O A B D = 2 * tetraVolume O A B C := by
  have hi : ∀ i, D i = -4 * A i + 3 * B i + 2 * C i := fun i ↦ by rw [D_eq hD]; simp
  rw [tetraVolume, tetraVolume, NyushiMath.volume_tetrahedron, NyushiMath.volume_tetrahedron]
  have hdet : Matrix.det !![A 0 - O 0, A 1 - O 1, A 2 - O 2; B 0 - O 0, B 1 - O 1, B 2 - O 2;
      D 0 - O 0, D 1 - O 1, D 2 - O 2] = 2 * Matrix.det !![A 0 - O 0, A 1 - O 1, A 2 - O 2;
      B 0 - O 0, B 1 - O 1, B 2 - O 2; C 0 - O 0, C 1 - O 1, C 2 - O 2] := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons, hi]
    ring
  rw [hdet, abs_mul, abs_two]
  ring

/-- 四面体 OADC の体積は 3V：△ADC = 3△ABC（行列式で det(a→, OD→, c→) = 3 det(a→, b→, c→)）。 -/
theorem tetraVolume_OADC {O A B C D : Space} (hD : IsD A B C D) :
    tetraVolume O A D C = 3 * tetraVolume O A B C := by
  have hi : ∀ i, D i = -4 * A i + 3 * B i + 2 * C i := fun i ↦ by rw [D_eq hD]; simp
  rw [tetraVolume, tetraVolume, NyushiMath.volume_tetrahedron, NyushiMath.volume_tetrahedron]
  have hdet : Matrix.det !![A 0 - O 0, A 1 - O 1, A 2 - O 2; D 0 - O 0, D 1 - O 1, D 2 - O 2;
      C 0 - O 0, C 1 - O 1, C 2 - O 2] = 3 * Matrix.det !![A 0 - O 0, A 1 - O 1, A 2 - O 2;
      B 0 - O 0, B 1 - O 1, B 2 - O 2; C 0 - O 0, C 1 - O 1, C 2 - O 2] := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.head_fin_const, Matrix.tail_cons, hi]
    ring
  rw [hdet, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  ring

/-- (1) 別解（行列式）：四面体 OABC の体積を V とすると，四角錐 OABDC の体積は 5V。 -/
theorem part1 {O A B C D : Space} (h : Setting O A B C D) :
    pyramidVolume O A B D C = 5 * tetraVolume O A B C := by
  have hc₁ := (Set.toFinite ({O, A, B, D} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  have hc₂ := (Set.toFinite ({O, A, D, C} : Set Space)).isCompact_convexHull (𝕜 := ℝ)
  rw [pyramidVolume, convexHull_eq_union h.2,
    measure_union₀ hc₂.isClosed.measurableSet.nullMeasurableSet (volume_inter_eq_zero h),
    ENNReal.toReal_add hc₁.measure_lt_top.ne hc₂.measure_lt_top.ne]
  change tetraVolume O A B D + tetraVolume O A D C = _
  rw [tetraVolume_OABD h.2, tetraVolume_OADC h.2]
  ring

end Alt.Determinant

/-- (2) OD→ = -4a→ + 3b→ + 2c→。 -/
theorem part2 {O A B C D : Space} (h : Setting O A B C D) :
    D -ᵥ O = (-4 : ℝ) • (A -ᵥ O) + (3 : ℝ) • (B -ᵥ O) + (2 : ℝ) • (C -ᵥ O) := by
  rw [D_eq h.2]
  simp only [vsub_eq_sub]
  module

/-- P が線分 AD 上にあれば，AP→ = k AD→ として AP→ = 3k AB→ + 2k AC→。 -/
theorem vsub_of_mem_AD {A B C D P : Space} (hD : IsD A B C D) (hP : P ∈ segment ℝ A D) :
    ∃ k : ℝ, P -ᵥ A = (3 * k) • (B -ᵥ A) + (2 * k) • (C -ᵥ A) := by
  obtain ⟨k₁, k, -, -, hk, rfl⟩ := hP
  refine ⟨k, ?_⟩
  obtain rfl : k₁ = 1 - k := by linarith
  unfold IsD at hD
  simp only [vsub_eq_sub] at hD ⊢
  linear_combination (norm := module) k • hD

/-- P が線分 BC 上にあれば，BP→ = l BC→ として AP→ = (1 - l)AB→ + l AC→。 -/
theorem vsub_of_mem_BC {A B C P : Space} (hP : P ∈ segment ℝ B C) :
    ∃ l : ℝ, P -ᵥ A = (1 - l) • (B -ᵥ A) + l • (C -ᵥ A) := by
  obtain ⟨l₁, l, -, -, hl, rfl⟩ := hP
  refine ⟨l, ?_⟩
  obtain rfl : l₁ = 1 - l := by linarith
  simp only [vsub_eq_sub]
  module

/-- (3) 線分 AD と線分 BC の交点 P について，OP→ = (3/5)b→ + (2/5)c→。 -/
theorem part3 {O A B C D P : Space} (h : Setting O A B C D) (hP : IsP A B C D P) :
    P -ᵥ O = (3 / 5 : ℝ) • (B -ᵥ O) + (2 / 5 : ℝ) • (C -ᵥ O) := by
  obtain ⟨k, hk⟩ := vsub_of_mem_AD h.2 hP.1
  obtain ⟨l, hl⟩ := vsub_of_mem_BC (A := A) hP.2
  have hT : ¬ Coplanar ℝ ({A, B, C, O} : Set Space) := by
    have : ({A, B, C, O} : Set Space) = {O, A, B, C} := by
      ext
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [this]
    exact h.1
  -- AB→, AC→（と AO→）は1次独立なので，係数を比較して 3k = 1 - l，2k = l。
  obtain ⟨h₁, h₂, -⟩ := NyushiMath.coeff_eq_of_not_coplanar hT (z := 0)
    (x' := 1 - l) (y' := l) (z' := 0) (by simp only [zero_smul, add_zero]; rw [← hk, hl])
  have hk' : k = 1 / 5 := by linarith
  -- OP→ = OA→ + AP→ = a→ + (3/5)(b→ - a→) + (2/5)(c→ - a→)。
  rw [← vsub_add_vsub_cancel P A O, hk, hk']
  simp only [vsub_eq_sub]
  module

/-- 正四面体の2辺のなす内積：|OX→ - OY→|² = |OX→|² - 2OX→·OY→ + |OY→|² より OX→·OY→ = 1/2。 -/
theorem inner_vsub_eq_half {O X Y : Space} (hX : dist O X = 1) (hY : dist O Y = 1)
    (hXY : dist X Y = 1) : inner ℝ (X -ᵥ O) (Y -ᵥ O) = 1 / 2 := by
  have hX' : ‖X -ᵥ O‖ = 1 := by rw [← dist_eq_norm_vsub, dist_comm, hX]
  have hY' : ‖Y -ᵥ O‖ = 1 := by rw [← dist_eq_norm_vsub, dist_comm, hY]
  have hXY' : ‖(X -ᵥ O) - (Y -ᵥ O)‖ = 1 := by
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, hXY]
  have := norm_sub_sq_real (X -ᵥ O) (Y -ᵥ O)
  rw [hX', hY', hXY'] at this
  linarith

/-- |OX→| = 1 のとき OX→·OX→ = 1。 -/
theorem inner_self_vsub_eq_one {O X : Space} (hX : dist O X = 1) :
    inner ℝ (X -ᵥ O) (X -ᵥ O) = 1 := by
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm_vsub, dist_comm, hX]
  norm_num

/-- 正四面体のとき |OD→|² = |-4a→ + 3b→ + 2c→|² = 16 + 9 + 4 + 2(-6 - 4 + 3) = 15。 -/
theorem norm_sq_OD {O A B C D : Space} (h : Setting O A B C D) (hr : IsRegularTetrahedron O A B C) :
    ‖D -ᵥ O‖ ^ 2 = 15 := by
  obtain ⟨hA, hB, hC, hAB, hAC, hBC⟩ := hr
  have haa := inner_self_vsub_eq_one hA
  have hbb := inner_self_vsub_eq_one hB
  have hcc := inner_self_vsub_eq_one hC
  have hab := inner_vsub_eq_half hA hB hAB
  have hac := inner_vsub_eq_half hA hC hAC
  have hbc := inner_vsub_eq_half hB hC hBC
  have hba := (real_inner_comm (A -ᵥ O) (B -ᵥ O)).trans hab
  have hca := (real_inner_comm (A -ᵥ O) (C -ᵥ O)).trans hac
  have hcb := (real_inner_comm (B -ᵥ O) (C -ᵥ O)).trans hbc
  rw [part2 h, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, haa,
    hbb, hcc, hab, hac, hbc, hba, hca, hcb]
  norm_num

/-- (4) 四面体 OABC が1辺の長さ1の正四面体のとき，OD = √15。 -/
theorem part4 {O A B C D : Space} (h : Setting O A B C D) (hr : IsRegularTetrahedron O A B C) :
    dist O D = √15 := by
  rw [← norm_sq_OD h hr, Real.sqrt_sq (norm_nonneg _), dist_comm, dist_eq_norm_vsub]

end NyushiMath.Tohoku.Y2025.Humanities.Problem03
