module

public import Mathlib
public import NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint.Solution
import NyushiMath.Lib.Vector
import NyushiMath.Lib.VolumeRatio

/-!
# 京都大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem04/README.md)

(1) の前半は文系 第5問と共通。設定と証明は `NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem04

open NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint MeasureTheory

/-- 4点 P, Q, R, S を頂点とする四面体の体積。 -/
noncomputable def tetraVolume (P Q R S : Space) : ℝ :=
  (volume (convexHull ℝ ({P, Q, R, S} : Set Space))).toReal

/-- 点 X が平面 LMN 上にあれば，OX = x OA + y OB + z OC と表せて x/s + y/t + z/u = 1
（模範解答の ① の必要性）。 -/
theorem exists_coeff_of_mem_affineSpan {O A B C L M N X : Space} {s t u : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hL : L -ᵥ O = s • (A -ᵥ O))
    (hM : M -ᵥ O = t • (B -ᵥ O)) (hN : N -ᵥ O = u • (C -ᵥ O))
    (hX : X ∈ affineSpan ℝ {L, M, N}) :
    ∃ x y z : ℝ, X -ᵥ O = x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) ∧
      x / s + y / t + z / u = 1 := by
  have hr : Set.range ![L, M, N] = {L, M, N} := by
    ext
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  rw [← hr] at hX
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hX
  refine ⟨w 0 * s, w 1 * t, w 2 * u, ?_, ?_⟩
  · rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw O, vadd_vsub,
      Finset.weightedVSubOfPoint_apply]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hL, hM, hN, smul_smul]
  · rw [Fin.sum_univ_three] at hw
    field_simp
    linarith

/-- 平面 LMN がつねに P を通るならば，(s, t, u) = (1, 1, 3), (2, 1, 2), (1, 2, 3/2) の
3組を考えて，OP = (1/4)OA + (1/2)OB + (3/4)OC。 -/
theorem vsub_eq_of_isFixedPoint {O A B C P : Space}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) (hP : IsFixedPoint O A B C P) :
    P -ᵥ O = (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O) := by
  have key : ∀ s t u : ℝ, Cond s t u → ∃ x y z : ℝ,
      P -ᵥ O = x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) ∧ x / s + y / t + z / u = 1 :=
    fun s t u hc ↦ exists_coeff_of_mem_affineSpan hc.1 hc.2.1 hc.2.2.1 (vadd_vsub _ _)
      (vadd_vsub _ _) (vadd_vsub _ _)
      (hP s t u hc _ _ _ (vadd_vsub _ _) (vadd_vsub _ _) (vadd_vsub _ _))
  obtain ⟨x, y, z, hx, h₁⟩ := key 1 1 3 (by norm_num [Cond])
  obtain ⟨x', y', z', hx', h₂⟩ := key 2 1 2 (by norm_num [Cond])
  obtain ⟨x'', y'', z'', hx'', h₃⟩ := key 1 2 (3 / 2) (by norm_num [Cond])
  obtain ⟨rfl, rfl, rfl⟩ := NyushiMath.coeff_eq_of_not_coplanar h (hx.symm.trans hx')
  obtain ⟨rfl, rfl, rfl⟩ := NyushiMath.coeff_eq_of_not_coplanar h (hx.symm.trans hx'')
  norm_num at h₁ h₂ h₃
  rw [hx, show x = 1 / 4 by linarith, show y = 1 / 2 by linarith, show z = 3 / 4 by linarith]

/-- (1) 後半：平面 LMN がつねに通る点はただ一つ。 -/
theorem isFixedPoint_unique {O A B C : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    {P Q : Space} (hP : IsFixedPoint O A B C P) (hQ : IsFixedPoint O A B C Q) : P = Q :=
  vsub_left_cancel ((vsub_eq_of_isFixedPoint h hP).trans (vsub_eq_of_isFixedPoint h hQ).symm)

/-- (1) 平面 LMN は s, t, u の値に無関係な一定の点 P を通り，そのような P はただ一つ。 -/
theorem part1 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) :
    ∃! P, IsFixedPoint O A B C P := by
  obtain ⟨P, hP⟩ := Common.PlaneFixedPoint.part1 O A B C h
  exact ⟨P, hP, fun Q hQ ↦ isFixedPoint_unique h hQ hP⟩

/-- OP = (1/4)OA + (1/2)OB + (3/4)OC のとき，OQ = (2/3)OP の点 Q について
OQ = (1/6)OA + (1/3)OB + (1/2)OC で，係数の和は 1 なので，Q は平面 ABC 上にある。 -/
theorem mem_affineSpan_of_vsub_eq_smul {O A B C P Q : Space}
    (hP : P -ᵥ O = (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O))
    (hQ : Q -ᵥ O = (2 / 3 : ℝ) • (P -ᵥ O)) : Q ∈ affineSpan ℝ {A, B, C} :=
  NyushiMath.mem_affineSpan_of_vsub_eq (O := O) (a := 1 / 6) (b := 1 / 3) (c := 1 / 2)
    (by norm_num) (by rw [hQ, hP]; module)

/-- OQ = (2/3)OP ならば QP→ = -(1/2) QO→。 -/
theorem sub_eq_neg_half_smul {O P Q : Space} (hQ : Q -ᵥ O = (2 / 3 : ℝ) • (P -ᵥ O)) :
    P - Q = (-1 / 2 : ℝ) • (O - Q) := by
  rw [vsub_eq_sub, vsub_eq_sub] at hQ
  rw [show Q = (2 / 3 : ℝ) • (P - O) + O by rw [← hQ, sub_add_cancel]]
  module

/-- (2) 四面体 OABC の体積を V とすると，四面体 PABC の体積は V/2。 -/
theorem part2 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (P : Space) (hP : IsFixedPoint O A B C P) :
    tetraVolume P A B C = tetraVolume O A B C / 2 := by
  -- 直線 OP と平面 ABC の交点 Q で QP : QO = 1 : 2 なので，高さの比は 1 : 2
  have hQ : ((2 / 3 : ℝ) • (P -ᵥ O) +ᵥ O) -ᵥ O = (2 / 3 : ℝ) • (P -ᵥ O) := vadd_vsub _ _
  rw [tetraVolume, tetraVolume, NyushiMath.volume_tetrahedron_of_sub_eq_smul
    (mem_affineSpan_of_vsub_eq_smul (vsub_eq_of_isFixedPoint h hP) hQ) (sub_eq_neg_half_smul hQ),
    abs_of_neg (by norm_num)]
  ring

namespace Alt.Line

/-- OX = x OA + y OB + z OC の点 X が平面 LMN 上にあれば x/s + y/t + z/u = 1
（平面 LMN の方程式）。 -/
theorem div_add_div_add_div_eq_one {O A B C L M N X : Space} {s t u x y z : ℝ}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hL : L -ᵥ O = s • (A -ᵥ O)) (hM : M -ᵥ O = t • (B -ᵥ O)) (hN : N -ᵥ O = u • (C -ᵥ O))
    (hX : X ∈ affineSpan ℝ {L, M, N})
    (hx : X -ᵥ O = x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O)) :
    x / s + y / t + z / u = 1 := by
  obtain ⟨x', y', z', hx', h₁⟩ := exists_coeff_of_mem_affineSpan hs ht hu hL hM hN hX
  obtain ⟨rfl, rfl, rfl⟩ := NyushiMath.coeff_eq_of_not_coplanar h (hx.symm.trans hx')
  exact h₁

/-- 一直線上にない3点 X, P, Q がすべて平面 LMN 上にあれば，平面 LMN は平面 XPQ に一致する。 -/
theorem affineSpan_eq_of_affineIndependent {X P Q L M N : Space}
    (hi : AffineIndependent ℝ ![X, P, Q]) (hX : X ∈ affineSpan ℝ {L, M, N})
    (hP : P ∈ affineSpan ℝ {L, M, N}) (hQ : Q ∈ affineSpan ℝ {L, M, N}) :
    affineSpan ℝ {X, P, Q} = affineSpan ℝ {L, M, N} := by
  have hr : ∀ D E F : Space, Set.range ![D, E, F] = {D, E, F} := fun D E F ↦ by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
  have hle : affineSpan ℝ {X, P, Q} ≤ affineSpan ℝ {L, M, N} :=
    affineSpan_le.2 (Set.insert_subset hX (Set.insert_subset hP (Set.singleton_subset_iff.2 hQ)))
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ((affineSpan_nonempty ℝ).2 (Set.insert_nonempty _ _)) hle
  refine Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) ?_
  rw [direction_affineSpan, direction_affineSpan, ← hr L M N, ← hr X P Q,
    hi.finrank_vectorSpan (n := 2) (by simp)]
  exact finrank_vectorSpan_range_le ℝ ![L, M, N] (by simp)

/-- 異なる2つの平面 LMN，L'M'N' がともに X, P, Q を通り，P ≠ Q ならば，X は直線 PQ 上にある
（異なる2平面の共通部分は直線）。 -/
theorem mem_line_of_ne {X P Q L M N L' M' N' : Space}
    (hne : affineSpan ℝ {L, M, N} ≠ affineSpan ℝ {L', M', N'}) (hPQ : P ≠ Q)
    (hX : X ∈ affineSpan ℝ {L, M, N}) (hP : P ∈ affineSpan ℝ {L, M, N})
    (hQ : Q ∈ affineSpan ℝ {L, M, N}) (hX' : X ∈ affineSpan ℝ {L', M', N'})
    (hP' : P ∈ affineSpan ℝ {L', M', N'}) (hQ' : Q ∈ affineSpan ℝ {L', M', N'}) :
    X ∈ line[ℝ, P, Q] := by
  by_contra hX₀
  have hi : AffineIndependent ℝ ![X, P, Q] := by
    rw [affineIndependent_iff_not_collinear_set]
    exact fun hc ↦ hX₀ (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hPQ)
  exact hne ((affineSpan_eq_of_affineIndependent hi hX hP hQ).symm.trans
    (affineSpan_eq_of_affineIndependent hi hX' hP' hQ'))

/-- (1) 後半：平面 LMN がつねに通る点が2つ P ≠ Q あるとすると，L = A となる2つの平面
（(s, t, u) = (1, 1, 3), (1, 4/3, 2)）は M が違うので異なり，ともに A, P, Q を通るので，
A は直線 PQ 上にある。B, C も同様で，A, B, C が一直線上に並び，O, A, B, C が同一平面上にない
ことに反する。 -/
theorem isFixedPoint_unique {O A B C : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    {P Q : Space} (hP : IsFixedPoint O A B C P) (hQ : IsFixedPoint O A B C Q) : P = Q := by
  by_contra hPQ
  set a := A -ᵥ O
  set b := B -ᵥ O
  set c := C -ᵥ O
  -- X が平面上にないことは，平面の方程式が成り立たないことで示す
  have hnot : ∀ {s t u x y z : ℝ} {X : Space}, Cond s t u →
      X -ᵥ O = x • a + y • b + z • c → x / s + y / t + z / u ≠ 1 →
      X ∉ affineSpan ℝ {(s • a) +ᵥ O, (t • b) +ᵥ O, (u • c) +ᵥ O} :=
    fun hc hx h₁ hX ↦ h₁ (div_add_div_add_div_eq_one h hc.1 hc.2.1 hc.2.2.1 (vadd_vsub _ _)
      (vadd_vsub _ _) (vadd_vsub _ _) hX hx)
  have hfix : ∀ {R : Space}, IsFixedPoint O A B C R → ∀ {s t u : ℝ}, Cond s t u →
      R ∈ affineSpan ℝ {(s • a) +ᵥ O, (t • b) +ᵥ O, (u • c) +ᵥ O} :=
    fun hR _ _ _ hc ↦ hR _ _ _ hc _ _ _ (vadd_vsub _ _) (vadd_vsub _ _) (vadd_vsub _ _)
  have hv : ∀ {D E F : Space}, D ∈ affineSpan ℝ {D, E, F} ∧ E ∈ affineSpan ℝ {D, E, F} ∧
      F ∈ affineSpan ℝ {D, E, F} :=
    ⟨mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp), mem_affineSpan ℝ (by simp)⟩
  have hA : (1 : ℝ) • a +ᵥ O = A := by rw [one_smul, vsub_vadd]
  have hB : (1 : ℝ) • b +ᵥ O = B := by rw [one_smul, vsub_vadd]
  have hC : (1 : ℝ) • c +ᵥ O = C := by rw [one_smul, vsub_vadd]
  have ea : A -ᵥ O = (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c := by simp [a]
  have eb : B -ᵥ O = (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c := by simp [b]
  have ec : C -ᵥ O = (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c := by simp [c]
  -- A：(s, t, u) = (1, 1, 3), (1, 4/3, 2)。B は前者の平面にあり後者の平面にない
  have h₁ : Cond 1 1 3 := by norm_num [Cond]
  have h₂ : Cond 1 (4 / 3) 2 := by norm_num [Cond]
  have hA' : A ∈ line[ℝ, P, Q] := by
    have := mem_line_of_ne (X := (1 : ℝ) • a +ᵥ O)
      (fun he ↦ hnot h₂ eb (by norm_num) (he ▸ hB ▸ hv.2.1)) hPQ hv.1 (hfix hP h₁) (hfix hQ h₁)
      hv.1 (hfix hP h₂) (hfix hQ h₂)
    rwa [hA] at this
  -- B：(s, t, u) = (1, 1, 3), (2, 1, 2)。A は前者の平面にあり後者の平面にない
  have h₃ : Cond 2 1 2 := by norm_num [Cond]
  have hB' : B ∈ line[ℝ, P, Q] := by
    have := mem_line_of_ne (X := (1 : ℝ) • b +ᵥ O)
      (fun he ↦ hnot h₃ ea (by norm_num) (he ▸ hA ▸ hv.1)) hPQ hv.2.1 (hfix hP h₁) (hfix hQ h₁)
      hv.2.1 (hfix hP h₃) (hfix hQ h₃)
    rwa [hB] at this
  -- C：(s, t, u) = (2, 4, 1), (3, 3, 1)。M = 4OB の点は前者の平面にあり後者の平面にない
  have h₄ : Cond 2 4 1 := by norm_num [Cond]
  have h₅ : Cond 3 3 1 := by norm_num [Cond]
  have hC' : C ∈ line[ℝ, P, Q] := by
    have e4 : ((4 : ℝ) • b +ᵥ O) -ᵥ O = (0 : ℝ) • a + (4 : ℝ) • b + (0 : ℝ) • c := by simp
    have := mem_line_of_ne (X := (1 : ℝ) • c +ᵥ O)
      (fun he ↦ hnot h₅ e4 (by norm_num) (he ▸ hv.2.1)) hPQ hv.2.2 (hfix hP h₄) (hfix hQ h₄)
      hv.2.2 (hfix hP h₅) (hfix hQ h₅)
    rwa [hC] at this
  exact h ((collinear_triple_of_mem_affineSpan_pair hA' hB' hC').coplanar_insert O)

/-- (1) 別解（直線 PQ）：平面 LMN は s, t, u の値に無関係な一定の点 P を通り，そのような P は
ただ一つ。 -/
theorem part1 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) :
    ∃! P, IsFixedPoint O A B C P := by
  obtain ⟨P, hP⟩ := Common.PlaneFixedPoint.part1 O A B C h
  exact ⟨P, hP, fun Q hQ ↦ isFixedPoint_unique h hQ hP⟩

end Alt.Line

namespace Alt.Determinant

/-- OP = (1/4)OA + (1/2)OB + (3/4)OC のとき，OA, OB, OC をそれぞれ PA, PB, PC に移す
線形写像があり，その行列式の絶対値は 1/2。 -/
theorem exists_linearMap_det {O A B C P : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (hP : P -ᵥ O = (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O)) :
    ∃ g : Space →ₗ[ℝ] Space, |LinearMap.det g| = 1 / 2 ∧ g (A -ᵥ O) = A -ᵥ P ∧
      g (B -ᵥ O) = B -ᵥ P ∧ g (C -ᵥ O) = C -ᵥ P := by
  have hli : LinearIndependent ℝ ![A -ᵥ O, B -ᵥ O, C -ᵥ O] := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    rw [Fin.sum_univ_three] at hw
    obtain ⟨h₀, h₁, h₂⟩ := NyushiMath.eq_zero_of_not_coplanar h hw
    intro i
    fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb₀ : b 0 = A -ᵥ O := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb₁ : b 1 = B -ᵥ O := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb₂ : b 2 = C -ᵥ O := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  let e := b.equivFun.symm
  let Mat : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 4, -1 / 4, -1 / 4; -1 / 2, 1 / 2, -1 / 2;
    -3 / 4, -3 / 4, 1 / 4]
  let g := (e : (Fin 3 → ℝ) →ₗ[ℝ] Space) ∘ₗ Matrix.toLin' Mat ∘ₗ (e.symm : Space →ₗ[ℝ] _)
  have hg : ∀ i, g (b i) = ∑ j, Mat j i • b j := fun i ↦ by
    simp [g, e, Finsupp.coe_single, Module.Basis.equivFun_symm_apply]
  -- Mat の各列は OX → PX = OX - OP（X = A, B, C）を OA, OB, OC で表した係数
  have hcol : ∀ i, g (b i) = b i - (P -ᵥ O) := fun i ↦ by
    rw [hg, Fin.sum_univ_three, hb₀, hb₁, hb₂, hP]
    fin_cases i <;> norm_num [Mat, hb₀, hb₁, hb₂] <;> module
  have hPA : ∀ X : Space, X -ᵥ P = (X -ᵥ O) - (P -ᵥ O) := fun X ↦
    (vsub_sub_vsub_cancel_right X P O).symm
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.det_conj, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_fin_three]
    norm_num [Mat]
  · rw [hPA, ← hb₀, hcol]
  · rw [hPA, ← hb₁, hcol]
  · rw [hPA, ← hb₂, hcol]

/-- OP = (1/4)OA + (1/2)OB + (3/4)OC のとき，四面体 PABC は四面体 OABC の行列式の絶対値が
1/2 のアフィン写像による像なので，体積は 1/2 倍。 -/
theorem volume_convexHull_eq {O A B C P : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (hP : P -ᵥ O = (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O)) :
    volume (convexHull ℝ ({P, A, B, C} : Set Space)) =
      ENNReal.ofReal (1 / 2) * volume (convexHull ℝ ({O, A, B, C} : Set Space)) := by
  -- ℝ × ℝ × ℝ の体積は Haar 測度（インスタンス探索が届かないので明示する）
  have : (volume : Measure Space).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨g, hdet, hA, hB, hC⟩ := exists_linearMap_det h hP
  set c := P - g O
  have hf : ∀ S : Set Space, (fun x ↦ x + c) '' (g '' S) =
      (g.toAffineMap + AffineMap.const ℝ Space c) '' S := fun S ↦ by
    rw [Set.image_image]
    rfl
  have hset : convexHull ℝ ({P, A, B, C} : Set Space) =
      (fun x ↦ x + c) '' (g '' convexHull ℝ {O, A, B, C}) := by
    have e : ∀ x, (g.toAffineMap + AffineMap.const ℝ Space c) x = g x + c := fun _ ↦ rfl
    simp only [vsub_eq_sub, map_sub] at hA hB hC
    have eO : g O + c = P := by simp only [c]; abel
    have eA : g A + c = A := by simp only [c]; linear_combination (norm := module) hA
    have eB : g B + c = B := by simp only [c]; linear_combination (norm := module) hB
    have eC : g C + c = C := by simp only [c]; linear_combination (norm := module) hC
    rw [hf, AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, e, eO, eA, eB, eC]
  rw [hset, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap, hdet]

/-- (2) 別解（行列式）：四面体 OABC の体積を V とすると，四面体 PABC の体積は V/2。 -/
theorem part2 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (P : Space) (hP : IsFixedPoint O A B C P) :
    tetraVolume P A B C = tetraVolume O A B C / 2 := by
  rw [tetraVolume, tetraVolume, volume_convexHull_eq h (vsub_eq_of_isFixedPoint h hP),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  ring

end Alt.Determinant

end NyushiMath.Kyoto.Y2025.Science.Problem04
