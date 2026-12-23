module

public import Mathlib
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector
import NyushiMath.Lib.Volume

/-!
# 電気通信大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem03/README.md)

a→ = AD→，b→ = BC→，c→ = EF→ はそれぞれ `D - A`，`C - B`，`F - E` で表す。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem03

open MeasureTheory RealInnerProductSpace Affine

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 設定：ABCD は四面体（4点 A，B，C，D は同一平面上にない）で，辺 AD，BC 上にそれぞれ点 E，F が
あって，線分 EF は辺 AD，BC の両方と垂直である。 -/
def Setting (A B C D E F : Space) : Prop :=
  AffineIndependent ℝ ![A, B, C, D] ∧ E ∈ segment ℝ A D ∧ F ∈ segment ℝ B C ∧
    ⟪F - E, D - A⟫ = 0 ∧ ⟪F - E, C - B⟫ = 0

/-- (2) 以降の条件：|a→| = |c→| = 5，|b→| = 6，|a→ - b→| = 7。 -/
def Norms (A B C D E F : Space) : Prop :=
  ‖D - A‖ = 5 ∧ ‖F - E‖ = 5 ∧ ‖C - B‖ = 6 ∧ ‖(D - A) - (C - B)‖ = 7

/-- (3) の点：R は辺 AB を t : 1 - t に内分する点，S，T はそれぞれ辺 BD，AC 上の点で
RS ∥ AD，RT ∥ BC。 -/
def IsRST (t : ℝ) (A B C D R S T : Space) : Prop :=
  R = AffineMap.lineMap A B t ∧ S ∈ segment ℝ B D ∧ T ∈ segment ℝ A C ∧
    line[ℝ, R, S] ∥ line[ℝ, A, D] ∧ line[ℝ, R, T] ∥ line[ℝ, B, C]

/-- (3) の切り口：四面体 ABCD（4点の凸包）と，3点 R，S，T を通る平面の共通部分。 -/
noncomputable def cut (A B C D R S T : Space) : Set Space :=
  (affineSpan ℝ {R, S, T} : Set Space) ∩ convexHull ℝ {A, B, C, D}

/-! ### 1次独立と線分上の点 -/

/-- 四面体の条件の言い換え：4点 A，B，C，D がアフィン独立 ⟺ AB→，AC→，AD→ が1次独立
（x AB→ + y AC→ + z AD→ = 0 ならば x = y = z = 0）。 -/
theorem affineIndependent_iff {A B C D : Space} :
    AffineIndependent ℝ ![A, B, C, D] ↔ ∀ x y z : ℝ,
      x • (B - A) + y • (C - A) + z • (D - A) = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4)), Fintype.linearIndependent_iff]
  have e : ∀ i : Fin 3, ((finSuccAboveEquiv (0 : Fin 4)) i : Fin 4) = i.succ := fun _ ↦ rfl
  constructor
  · intro h x y z hxyz
    have := h ![x, y, z] (by simpa [Fin.sum_univ_three, e] using hxyz)
    exact ⟨this 0, this 1, this 2⟩
  · intro h g hg
    obtain ⟨h₀, h₁, h₂⟩ := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three, e] using hg)
    intro i
    fin_cases i <;> assumption

/-- 線分上の点：X が線分 PQ 上にあれば PX→ = k PQ→（0 ≤ k ≤ 1）。 -/
theorem exists_eq_of_mem_segment {P Q X : Space} (h : X ∈ segment ℝ P Q) :
    ∃ k ∈ Set.Icc (0 : ℝ) 1, X = P + k • (Q - P) := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

/-- 線分上の点：PX→ = k PQ→（0 ≤ k ≤ 1）となる X は線分 PQ 上にある。 -/
theorem mem_segment_of_eq {P Q : Space} {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) 1) :
    P + k • (Q - P) ∈ segment ℝ P Q := by
  rw [segment_eq_image_lineMap]
  exact ⟨k, hk, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

/-- 平行な2直線：直線 PQ と直線 XY が平行なら PQ→ = k XY→ となる実数 k がある。 -/
theorem exists_smul_of_parallel {P Q X Y : Space} (h : line[ℝ, P, Q] ∥ line[ℝ, X, Y]) :
    ∃ k : ℝ, Q - P = k • (Y - X) := by
  have hd := h.direction_eq
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev] at hd
  have hm : Q -ᵥ P ∈ ℝ ∙ (Q -ᵥ P) := Submodule.mem_span_singleton_self _
  rw [hd, Submodule.mem_span_singleton] at hm
  obtain ⟨k, hk⟩ := hm
  exact ⟨k, hk.symm⟩

/-! ### 設定から導く事実 -/

/-- 設定の点 E，F の位置：AE→ = e AD→，BF→ = f BC→（0 ≤ e, f ≤ 1）。 -/
theorem exists_E_F {A B C D E F : Space} (h : Setting A B C D E F) :
    ∃ e ∈ Set.Icc (0 : ℝ) 1, ∃ f ∈ Set.Icc (0 : ℝ) 1,
      E = A + e • (D - A) ∧ F = B + f • (C - B) := by
  obtain ⟨e, he, hE⟩ := exists_eq_of_mem_segment h.2.1
  obtain ⟨f, hf, hF⟩ := exists_eq_of_mem_segment h.2.2.1
  exact ⟨e, he, f, hf, hE, hF⟩

/-- c→ ≠ 0：E = F なら辺 AD と辺 BC が共有点をもち，4点 A，B，C，D が同一平面上にある。 -/
theorem F_sub_E_ne_zero {A B C D E F : Space} (h : Setting A B C D E F) : F - E ≠ 0 := by
  obtain ⟨e, -, f, -, hE, hF⟩ := exists_E_F h
  intro hc
  have := (affineIndependent_iff.1 h.1) (1 - f) f (-e) (by
    rw [hE, hF] at hc
    linear_combination (norm := module) hc)
  linarith [this.1, this.2.1]

/-- c→ と AB→ の内積：AB→ = AE→ + EF→ + FB→ で，c→ ⊥ a→，c→ ⊥ b→ より c→ · AB→ = |c→|²。 -/
theorem inner_B {A B C D E F : Space} (h : Setting A B C D E F) :
    ⟪F - E, B - A⟫ = ‖F - E‖ ^ 2 := by
  obtain ⟨e, -, f, -, hE, hF⟩ := exists_E_F h
  have hBA : B - A = (F - E) + e • (D - A) - f • (C - B) := by
    rw [hE, hF]; module
  rw [hBA, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, h.2.2.2.1,
    h.2.2.2.2, real_inner_self_eq_norm_sq]
  ring

/-- 四面体の点の c→ 方向の成分：AX→ = s AB→ + t AC→ + u AD→ のとき c→ · AX→ = (s + t)|c→|²。 -/
theorem inner_sub_A {A B C D E F X : Space} (h : Setting A B C D E F) {s t u : ℝ}
    (hX : X = A + s • (B - A) + t • (C - A) + u • (D - A)) :
    ⟪F - E, X - A⟫ = (s + t) * ‖F - E‖ ^ 2 := by
  have hXA : X - A = (s + t) • (B - A) + t • (C - B) + u • (D - A) := by
    rw [hX]; module
  rw [hXA, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_B h, h.2.2.2.1, h.2.2.2.2]
  ring

/-- (3) の点 R：AR→ = t AB→。 -/
theorem R_eq {t : ℝ} {A B C D R S T : Space} (hRST : IsRST t A B C D R S T) :
    R = A + t • (B - A) := by
  rw [hRST.1, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- (3) の平面上の点の c→ 方向の成分：平面 RST 上の点 X について c→ · AX→ = t|c→|²
（RS→ ∥ a→，RT→ ∥ b→ はともに c→ と垂直で，AR→ = t AB→）。 -/
theorem inner_of_mem_affineSpan {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    {R S T : Space} (hRST : IsRST t A B C D R S T) {X : Space}
    (hX : X ∈ affineSpan ℝ {R, S, T}) : ⟪F - E, X - A⟫ = t * ‖F - E‖ ^ 2 := by
  have hR' := R_eq hRST
  obtain ⟨-, -, -, hRS, hRT⟩ := hRST
  obtain ⟨k, hk⟩ := exists_smul_of_parallel hRS
  obtain ⟨l, hl⟩ := exists_smul_of_parallel hRT
  obtain ⟨p, q, hpq⟩ := NyushiMath.mem_affineSpan_iff_exists_vsub_eq.1 hX
  rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, hk, hl] at hpq
  have hXA : X - A = t • (B - A) + (p * k) • (D - A) + (q * l) • (C - B) := by
    rw [show X - A = (X - R) + (R - A) by abel, hpq, hR']; module
  rw [hXA, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_B h, h.2.2.2.1, h.2.2.2.2]
  ring

/-- (3) の点 S，T の位置：RS→ = (1 - t) a→，RT→ = t b→。S = B + σ BD→ とおくと，c→ · AS→ を
2通りに表して σ = 1 - t（T も同様）。 -/
theorem sub_eq_of_isRST {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    {R S T : Space} (hRST : IsRST t A B C D R S T) :
    S - R = (1 - t) • (D - A) ∧ T - R = t • (C - B) := by
  have hR := R_eq hRST
  have hc : ‖F - E‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (F_sub_E_ne_zero h))
  obtain ⟨σ, -, hS⟩ := exists_eq_of_mem_segment hRST.2.1
  obtain ⟨τ, -, hT⟩ := exists_eq_of_mem_segment hRST.2.2.1
  have hS₁ := inner_of_mem_affineSpan h hRST (X := S) (mem_affineSpan ℝ (by simp))
  have hS₂ := inner_sub_A h (s := 1 - σ) (t := 0) (u := σ) (X := S) (by rw [hS]; module)
  have hT₁ := inner_of_mem_affineSpan h hRST (X := T) (mem_affineSpan ℝ (by simp))
  have hT₂ := inner_sub_A h (s := 0) (t := τ) (u := 0) (X := T) (by rw [hT]; module)
  have hσ : σ = 1 - t := by
    have := mul_right_cancel₀ hc (hS₁.symm.trans hS₂)
    linarith
  have hτ : τ = t := by
    have := mul_right_cancel₀ hc (hT₁.symm.trans hT₂)
    linarith
  subst hσ hτ
  constructor
  · rw [hS, hR]; module
  · rw [hT, hR]; module

/-- 平面 RST の点の表示：RX→ = α RS→ + β RT→ となる点 X は平面 RST 上にある。 -/
theorem mem_affineSpan_of_eq {R S T : Space} (α β : ℝ) :
    R + α • (S - R) + β • (T - R) ∈ affineSpan ℝ {R, S, T} :=
  NyushiMath.mem_affineSpan_iff_exists_vsub_eq.2 ⟨α, β, by simp only [vsub_eq_sub]; abel⟩

/-- (3) 平面 RST 上の点で四面体に含まれるもの：四面体の点 X が c→ · AX→ = t|c→|² を満たせば，
RX→ = α RS→ + β RT→（0 ≤ α, β ≤ 1）と表せる。 -/
theorem exists_of_inner_eq {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) {X : Space}
    (hX : X ∈ convexHull ℝ {A, B, C, D}) (hXc : ⟪F - E, X - A⟫ = t * ‖F - E‖ ^ 2) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ β ∈ Set.Icc (0 : ℝ) 1, X = R + α • (S - R) + β • (T - R) := by
  obtain ⟨s, t', u, hs, ht', hu, hsum, hX⟩ := NyushiMath.mem_convexHull_tetrahedron_iff.1 hX
  have hc : ‖F - E‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (F_sub_E_ne_zero h))
  have hst : s + t' = t := mul_right_cancel₀ hc ((inner_sub_A h hX).symm.trans hXc)
  obtain ⟨hS, hT⟩ := sub_eq_of_isRST h hRST
  have hR := R_eq hRST
  have h1t : (0 : ℝ) < 1 - t := by linarith [ht.2]
  refine ⟨u / (1 - t), ⟨div_nonneg hu h1t.le, by rw [div_le_one h1t]; linarith⟩,
    t' / t, ⟨div_nonneg ht' ht.1.le, by rw [div_le_one ht.1]; linarith⟩, ?_⟩
  rw [hS, hT, hR, hX, smul_smul, smul_smul, div_mul_cancel₀ _ h1t.ne', div_mul_cancel₀ _ ht.1.ne']
  obtain rfl : s = t - t' := by linarith
  module

/-- (3) RX→ = α RS→ + β RT→（0 ≤ α, β ≤ 1）の点 X は四面体に含まれる：
AX→ = (t - βt) AB→ + βt AC→ + α(1 - t) AD→ で，係数は 0 以上，和は t + α(1 - t) ≤ 1。 -/
theorem mem_convexHull_of_eq {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    R + α • (S - R) + β • (T - R) ∈ convexHull ℝ {A, B, C, D} := by
  obtain ⟨hS, hT⟩ := sub_eq_of_isRST h hRST
  have hR := R_eq hRST
  obtain ⟨ht0, ht1⟩ := ht
  refine NyushiMath.mem_convexHull_tetrahedron_iff.2
    ⟨t - β * t, β * t, α * (1 - t), by nlinarith [hβ.2], by nlinarith [hβ.1],
      by nlinarith [hα.1], by nlinarith [hα.2], ?_⟩
  rw [hS, hT, hR]
  module

/-- (3) 切り口の点（c→ 方向の成分による表示）：切り口の点は，四面体の点 X で
c→ · AX→ = t|c→|² を満たすもの。 -/
theorem mem_cut_iff_inner {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) {X : Space} :
    X ∈ cut A B C D R S T ↔
      X ∈ convexHull ℝ {A, B, C, D} ∧ ⟪F - E, X - A⟫ = t * ‖F - E‖ ^ 2 := by
  rw [cut, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hX, hXh⟩
    exact ⟨hXh, inner_of_mem_affineSpan h hRST hX⟩
  · rintro ⟨hXh, hXc⟩
    obtain ⟨α, -, β, -, rfl⟩ := exists_of_inner_eq h ht hRST hXh hXc
    exact ⟨mem_affineSpan_of_eq α β, hXh⟩

/-- (3) 切り口の点：切り口の点は，RX→ = α RS→ + β RT→（0 ≤ α, β ≤ 1）と表される点 X。 -/
theorem mem_cut_iff {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) {X : Space} :
    X ∈ cut A B C D R S T ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ β ∈ Set.Icc (0 : ℝ) 1, X = R + α • (S - R) + β • (T - R) := by
  rw [cut, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hX, hXh⟩
    exact exists_of_inner_eq h ht hRST hXh (inner_of_mem_affineSpan h hRST hX)
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact ⟨mem_affineSpan_of_eq α β, mem_convexHull_of_eq h ht hRST hα hβ⟩

/-- 条件（(2) 以降の条件も含む）を満たす四面体 ABCD と点 E，F が存在する：E(0, 0, 0)，F(0, 0, 5)，
A(-5/2, 0, 0)，D(5/2, 0, 0)，B(-3/5, -6√6/5, 5)，C(3/5, 6√6/5, 5)。 -/
theorem exists_setting : ∃ A B C D E F : Space, Setting A B C D E F ∧ Norms A B C D E F := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6p : 0 < √6 := by positivity
  refine ⟨!₂[-5 / 2, 0, 0], !₂[-3 / 5, -6 * √6 / 5, 5], !₂[3 / 5, 6 * √6 / 5, 5], !₂[5 / 2, 0, 0],
    !₂[0, 0, 0], !₂[0, 0, 5], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff]
    intro x y z hxyz
    simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three] at hxyz
    have h0 := congrArg (fun v : Space ↦ v 0) hxyz
    have h1 := congrArg (fun v : Space ↦ v 1) hxyz
    have h2 := congrArg (fun v : Space ↦ v 2) hxyz
    simp only [Fin.isValue, neg_mul, sub_zero, sub_self, mul_zero, add_zero,
      Matrix.cons_val_zero, PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hxy : (y - x) * √6 = 0 := by linarith
    have hxy' : y - x = 0 := (mul_eq_zero.1 hxy).resolve_right h6p.ne'
    refine ⟨by linarith, by linarith, by linarith⟩
  · have := mem_segment_of_eq (P := !₂[-5 / 2, 0, 0]) (Q := !₂[5 / 2, 0, 0]) (k := 1 / 2)
      ⟨by norm_num, by norm_num⟩
    convert this using 1
    simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    norm_num
  · have := mem_segment_of_eq (P := !₂[-3 / 5, -6 * √6 / 5, 5]) (Q := !₂[3 / 5, 6 * √6 / 5, 5])
      (k := 1 / 2) ⟨by norm_num, by norm_num⟩
    convert this using 1
    simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨by ring, by ring, by ring⟩
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · rw [← dist_eq_norm, NyushiMath.vec_dist_fin_three]
    rw [show (5 / 2 - -5 / 2 : ℝ) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [← dist_eq_norm, NyushiMath.vec_dist_fin_three]
    rw [show (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (5 - 0) ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [← dist_eq_norm, NyushiMath.vec_dist_fin_three]
    rw [show (3 / 5 - -3 / 5 : ℝ) ^ 2 + (6 * √6 / 5 - -6 * √6 / 5) ^ 2 + (5 - 5) ^ 2 = 6 ^ 2 by
      linear_combination (144 / 25 : ℝ) * h6]
    exact Real.sqrt_sq (by norm_num)
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, ← dist_eq_norm,
      NyushiMath.vec_dist_fin_three]
    rw [show (5 / 2 - -5 / 2 - (3 / 5 - -3 / 5) : ℝ) ^ 2 +
        (0 - 0 - (6 * √6 / 5 - -6 * √6 / 5)) ^ 2 + (0 - 0 - (5 - 5)) ^ 2 = 7 ^ 2 by
        linear_combination (144 / 25 : ℝ) * h6]
    exact Real.sqrt_sq (by norm_num)

/-- 0 < t < 1 のとき，(3) の点 R，S，T が存在する。 -/
theorem exists_isRST {A B C D E F : Space} (_h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) : ∃ R S T, IsRST t A B C D R S T := by
  obtain ⟨ht0, ht1⟩ := ht
  refine ⟨AffineMap.lineMap A B t, D + t • (B - D), A + t • (C - A), rfl, ?_,
    mem_segment_of_eq ⟨ht0.le, ht1.le⟩, ?_, ?_⟩
  · rw [segment_symm]
    exact mem_segment_of_eq ⟨ht0.le, ht1.le⟩
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev,
      vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub,
      show D + t • (B - D) - AffineMap.lineMap A B t = (1 - t) • (D - A) by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (sub_ne_zero.2 ht1.ne'))]
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev,
      vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub,
      show A + t • (C - A) - AffineMap.lineMap A B t = t • (C - B) by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht0.ne')]

/-- (4) の点 G（(3) の切り口と線分 EF の交点）が存在する。 -/
theorem exists_G {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    ∃ G, G ∈ cut A B C D R S T ∧ G ∈ segment ℝ E F := by
  obtain ⟨e, he, f, hf, hE, hF⟩ := exists_E_F h
  obtain ⟨hS, hT⟩ := sub_eq_of_isRST h hRST
  have hR := R_eq hRST
  refine ⟨E + t • (F - E), (mem_cut_iff h ht hRST).2 ⟨e, he, f, hf, ?_⟩,
    mem_segment_of_eq ⟨ht.1.le, ht.2.le⟩⟩
  rw [hS, hT, hR, hE, hF]
  module

/-- (1) |PQ→|² = |-r a→ + s b→|² + |c→|²：c→ は a→，b→ と垂直。 -/
theorem norm_sq_add {A B C D E F : Space} (h : Setting A B C D E F) (r s : ℝ) :
    ‖-r • (D - A) + s • (C - B) + (F - E)‖ ^ 2 =
      ‖-r • (D - A) + s • (C - B)‖ ^ 2 + ‖F - E‖ ^ 2 := by
  have ha : ⟪D - A, F - E⟫ = 0 := by rw [real_inner_comm]; exact h.2.2.2.1
  have hb : ⟪C - B, F - E⟫ = 0 := by rw [real_inner_comm]; exact h.2.2.2.2
  rw [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha, hb]
  ring

/-- (1) a→，b→ は1次独立：x a→ + y b→ = 0 ならば x = y = 0（a→ ∥ b→ なら A，B，C，D が
同一平面上にある）。 -/
theorem eq_zero_of_smul_add_smul {A B C D E F : Space} (h : Setting A B C D E F) {x y : ℝ}
    (hxy : x • (D - A) + y • (C - B) = 0) : x = 0 ∧ y = 0 := by
  have := (affineIndependent_iff.1 h.1) (-y) y x (by linear_combination (norm := module) hxy)
  exact ⟨this.2.2, this.2.1⟩

/-- (1) 辺 AD，BC 上の点 P，Q が EP→ = r a→，FQ→ = s b→ を満たすとき PQ→ = -r a→ + s b→ + c→。
さらに，辺 AD，BC 上の点 P，Q について，線分 PQ の長さは P = E，Q = F のときに最小となり，
最小となるのはそのときに限る。 -/
theorem part1 {A B C D E F : Space} (h : Setting A B C D E F) :
    (∀ (P Q : Space) (r s : ℝ), P ∈ segment ℝ A D → Q ∈ segment ℝ B C →
      P - E = r • (D - A) → Q - F = s • (C - B) →
        Q - P = -r • (D - A) + s • (C - B) + (F - E)) ∧
      ∀ P ∈ segment ℝ A D, ∀ Q ∈ segment ℝ B C,
        dist E F ≤ dist P Q ∧ (dist P Q = dist E F → P = E ∧ Q = F) := by
  refine ⟨fun P Q r s _ _ hP hQ ↦ by linear_combination (norm := module) hQ - hP, ?_⟩
  intro P hP Q hQ
  obtain ⟨e, -, f, -, hE, hF⟩ := exists_E_F h
  obtain ⟨p, -, hP'⟩ := exists_eq_of_mem_segment hP
  obtain ⟨q, -, hQ'⟩ := exists_eq_of_mem_segment hQ
  -- EP→ = (p - e) a→，FQ→ = (q - f) b→ で，前半の式から |PQ→|² = |-r a→ + s b→|² + |c→|²。
  have hPQ : Q - P = -(p - e) • (D - A) + (q - f) • (C - B) + (F - E) := by
    rw [hP', hQ', hE, hF]; module
  have hsq : dist P Q ^ 2 = ‖-(p - e) • (D - A) + (q - f) • (C - B)‖ ^ 2 + dist E F ^ 2 := by
    rw [dist_eq_norm, norm_sub_rev, hPQ, norm_sq_add h, dist_eq_norm, norm_sub_rev]
  refine ⟨(pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by rw [hsq]; exact le_add_of_nonneg_left (sq_nonneg _)), fun heq ↦ ?_⟩
  -- 等号は -r a→ + s b→ = 0，つまり r = s = 0 のとき。
  rw [heq] at hsq
  have h0 : ‖-(p - e) • (D - A) + (q - f) • (C - B)‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  obtain ⟨hr, hs⟩ := eq_zero_of_smul_add_smul h (norm_eq_zero.1 h0)
  obtain rfl : p = e := by linarith
  obtain rfl : q = f := by linarith
  exact ⟨by rw [hP', hE], by rw [hQ', hF]⟩

/-- (2) a→ · b→ = 6。 -/
theorem part2 {A B C D E F : Space} (_h : Setting A B C D E F) (hn : Norms A B C D E F) :
    ⟪D - A, C - B⟫ = 6 := by
  obtain ⟨ha, -, hb, hab⟩ := hn
  have := norm_sub_sq_real (D - A) (C - B)
  rw [hab, ha, hb] at this
  linarith

/-- (3) 切り口は平行四辺形 RSUT（U は RU→ = RS→ + RT→ の点）。 -/
theorem cut_eq_convexHull {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    cut A B C D R S T = convexHull ℝ {S, S + (T - R), T, R} := by
  ext X
  rw [mem_cut_iff h ht hRST,
    NyushiMath.mem_convexHull_parallelogram_iff (by abel : S + (T - R) - S = T - R)]
  constructor
  · rintro ⟨α, hα, β, hβ, rfl⟩
    exact ⟨β, hβ, 1 - α, ⟨by linarith [hα.2], by linarith [hα.1]⟩, by module⟩
  · rintro ⟨β, hβ, γ, hγ, rfl⟩
    exact ⟨1 - γ, ⟨by linarith [hγ.2], by linarith [hγ.1]⟩, β, hβ, by module⟩

/-- (3) 平行四辺形 RSUT は対角線 ST で2つの三角形 SUT，STR に分かれる。 -/
theorem cut_eq_union {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    cut A B C D R S T = convexHull ℝ {S, S + (T - R), T} ∪ convexHull ℝ {S, T, R} := by
  rw [cut_eq_convexHull h ht hRST]
  refine NyushiMath.convexHull_quadrilateral_eq_union
    ⟨S + (1 / 2 : ℝ) • (T - S), mem_segment_of_eq ⟨by norm_num, by norm_num⟩, ?_⟩
  have := mem_segment_of_eq (P := S + (T - R)) (Q := R) (k := 1 / 2) ⟨by norm_num, by norm_num⟩
  convert this using 1
  module

/-- (3) 2つの三角形 SUT，STR の共通部分は対角線 ST に含まれる（a→，b→ が1次独立なので，
係数を比べる）。 -/
theorem inter_subset_segment {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    convexHull ℝ {S, S + (T - R), T} ∩ convexHull ℝ {S, T, R} ⊆ segment ℝ S T := by
  obtain ⟨hS, hT⟩ := sub_eq_of_isRST h hRST
  rintro X ⟨hX₁, hX₂⟩
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hX₁
  obtain ⟨p', q', hp', hq', -, he⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hX₂
  have hU : S + (T - R) - S = t • (C - B) := by rw [← hT]; abel
  have hTS : T - S = t • (C - B) - (1 - t) • (D - A) := by rw [← hS, ← hT]; abel
  have hRS : R - S = -((1 - t) • (D - A)) := by rw [← hS]; abel
  rw [hU, hTS, hRS] at he
  obtain ⟨h₁, h₂⟩ := eq_zero_of_smul_add_smul h (x := (1 - t) * (p' + q' - q))
    (y := t * (p + q - p')) (by linear_combination (norm := module) he)
  have h₁' := (mul_eq_zero.1 h₁).resolve_left (sub_ne_zero.2 ht.2.ne')
  have h₂' := (mul_eq_zero.1 h₂).resolve_left ht.1.ne'
  obtain rfl : p = 0 := by linarith
  rw [hU, hTS, zero_smul, add_zero, ← hTS]
  exact mem_segment_of_eq ⟨hq, by linarith⟩

/-- (3) 面積の和：共通部分が線分に含まれる2つの閉集合の和集合の面積は，それぞれの面積の和
（線分の面積は 0）。 -/
theorem area_union {P Q : Set Space} (hQ : IsClosed Q) {X Y : Space}
    (hPQ : P ∩ Q ⊆ segment ℝ X Y) (hP : μHE[2] P ≠ ⊤) (hQ' : μHE[2] Q ≠ ⊤) :
    (μHE[2] (P ∪ Q)).toReal = (μHE[2] P).toReal + (μHE[2] Q).toReal := by
  -- 線分の Hausdorff 次元は 1 以下なので，面積 0。
  have hseg : μHE[2] (segment ℝ X Y) = 0 := by
    rw [← convexHull_pair]
    have hdim : dimH (convexHull ℝ {X, Y} : Set Space) < (2 : NNReal) := by
      rw [Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ℝ _)
          ⟨X, subset_convexHull ℝ _ (by simp)⟩,
        ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      have h1 := collinear_iff_finrank_le_one.mp (collinear_pair ℝ X Y)
      exact_mod_cast (show Module.finrank ℝ (vectorSpan ℝ ({X, Y} : Set Space)) < 2 by omega)
    have h0 : (μH[(2 : ℕ)] : Measure Space) (convexHull ℝ {X, Y}) = 0 := by
      exact_mod_cast hausdorffMeasure_of_dimH_lt hdim
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, h0, smul_zero]
  have h0 : μHE[2] (P ∩ Q) = 0 := measure_mono_null hPQ hseg
  have := measure_union_add_inter P hQ.measurableSet (μ := μHE[2])
  rw [h0, add_zero] at this
  rw [this, ENNReal.toReal_add hP hQ']

/-- (3) |RS→|² = 25(1 - t)²，|RT→|² = 36t²，RS→ · RT→ = 6t(1 - t)（RS→ = (1 - t) a→，RT→ = t b→）。 -/
theorem norm_sq_RS_RT {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F)
    {t : ℝ} {R S T : Space} (hRST : IsRST t A B C D R S T) :
    ‖S - R‖ ^ 2 = 25 * (1 - t) ^ 2 ∧ ‖T - R‖ ^ 2 = 36 * t ^ 2 ∧
      ⟪S - R, T - R⟫ = 6 * t * (1 - t) := by
  obtain ⟨hS, hT⟩ := sub_eq_of_isRST h hRST
  rw [hS, hT, norm_smul, norm_smul, mul_pow, mul_pow, hn.1, hn.2.2.1, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, part2 h hn]
  exact ⟨by ring, by ring, by ring⟩

/-- (3) 三角形の面積の計算：½√(25(1 - t)² · 36t² - (6t(1 - t))²) = 6√6 t(1 - t)。 -/
theorem sqrt_div_two_eq {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    √(25 * (1 - t) ^ 2 * (36 * t ^ 2) - (6 * t * (1 - t)) ^ 2) / 2 = 6 * √6 * t * (1 - t) := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [show 25 * (1 - t) ^ 2 * (36 * t ^ 2) - (6 * t * (1 - t)) ^ 2 =
      (12 * √6 * t * (1 - t)) ^ 2 by linear_combination (-144 * t ^ 2 * (1 - t) ^ 2) * h6,
    Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) ht.1.le) (by linarith [ht.2]))]
  ring

/-- (3) 三角形 STR の面積は ½√(|RS→|²|RT→|² - (RS→ · RT→)²) = 6√6 t(1 - t)。 -/
theorem area_STR {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    (μHE[2] (convexHull ℝ {S, T, R})).toReal = 6 * √6 * t * (1 - t) := by
  obtain ⟨h₁, h₂, h₃⟩ := norm_sq_RS_RT h hn hRST
  rw [show ({S, T, R} : Set Space) = {R, S, T} by ext; simp; tauto,
    NyushiMath.area_triangle_inner_hausdorff, h₁, h₂, h₃, sqrt_div_two_eq ht]

/-- (3) 三角形 SUT の面積も 6√6 t(1 - t)（US→ = -RT→，UT→ = -RS→）。 -/
theorem area_SUT {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    (μHE[2] (convexHull ℝ {S, S + (T - R), T})).toReal = 6 * √6 * t * (1 - t) := by
  obtain ⟨h₁, h₂, h₃⟩ := norm_sq_RS_RT h hn hRST
  rw [show ({S, S + (T - R), T} : Set Space) = {S + (T - R), S, T} by ext; simp; tauto,
    NyushiMath.area_triangle_inner_hausdorff, show S - (S + (T - R)) = -(T - R) by abel,
    show T - (S + (T - R)) = -(S - R) by abel, norm_neg, norm_neg, inner_neg_neg,
    real_inner_comm (S - R) (T - R), h₁, h₂, h₃, mul_comm (36 * t ^ 2), sqrt_div_two_eq ht]

/-- 面積が正なら有限：`toReal` が正の値なら測度は ∞ でない。 -/
theorem ne_top_of_toReal_pos {K : Set Space} (hK : 0 < (μHE[2] K).toReal) : μHE[2] K ≠ ⊤ :=
  fun htop ↦ by rw [htop, ENNReal.toReal_top] at hK; exact lt_irrefl _ hK

/-- (3) 切り口（平行四辺形）の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は
u(t) = 12√6 t(1 - t)。 -/
theorem part3 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) :
    (μHE[2] (cut A B C D R S T)).toReal = 12 * √6 * t * (1 - t) := by
  have hpos : 0 < 6 * √6 * t * (1 - t) :=
    mul_pos (mul_pos (by positivity) ht.1) (by linarith [ht.2])
  have h₁ := area_SUT h hn ht hRST
  have h₂ := area_STR h hn ht hRST
  rw [cut_eq_union h ht hRST,
    area_union ((Set.toFinite _).isClosed_convexHull ℝ) (inter_subset_segment h ht hRST)
      (ne_top_of_toReal_pos (h₁ ▸ hpos)) (ne_top_of_toReal_pos (h₂ ▸ hpos)), h₁, h₂]
  ring

/-- c→ · AE→ = 0（AE→ = e a→）。 -/
theorem inner_E_sub_A {A B C D E F : Space} (h : Setting A B C D E F) : ⟪F - E, E - A⟫ = 0 := by
  obtain ⟨e, -, f, -, hE, -⟩ := exists_E_F h
  rw [show E - A = e • (D - A) by rw [hE]; abel, inner_smul_right, h.2.2.2.1, mul_zero]

/-- (4) ① EF ⊥ 平面 RSUT：平面 RST 上の2点 X，Y について c→ · XY→ = 0
（EF ⊥ RS，EF ⊥ RT による）。 -/
theorem inner_sub_eq_zero_of_mem_affineSpan {A B C D E F : Space} (h : Setting A B C D E F)
    {t : ℝ} {R S T : Space} (hRST : IsRST t A B C D R S T) {X Y : Space}
    (hX : X ∈ affineSpan ℝ {R, S, T}) (hY : Y ∈ affineSpan ℝ {R, S, T}) :
    ⟪F - E, X - Y⟫ = 0 := by
  rw [show X - Y = (X - A) - (Y - A) by abel, inner_sub_right,
    inner_of_mem_affineSpan h hRST hX, inner_of_mem_affineSpan h hRST hY, sub_self]

/-- (4) 線分 AF と線分 RT の交点 F'：AF' : F'F = AR : RB = t : (1 - t) となる点
F' = A + t AF→ は，RF'→ = t BF→（RF' ∥ BF）で BF→ ∥ b→ ∥ RT→ なので，直線 RT 上にあり，
平面 RST 上にある。 -/
theorem mem_affineSpan_F' {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    {R S T : Space} (hRST : IsRST t A B C D R S T) :
    A + t • (F - A) ∈ affineSpan ℝ {R, S, T} := by
  obtain ⟨-, -, f, -, -, hF⟩ := exists_E_F h
  obtain ⟨-, hT⟩ := sub_eq_of_isRST h hRST
  have hR := R_eq hRST
  have hF' : A + t • (F - A) = R + (0 : ℝ) • (S - R) + f • (T - R) := by
    rw [hT, hR, hF]; module
  rw [hF']
  exact mem_affineSpan_of_eq 0 f

/-- (4) F'G ∥ AE：G = E + k EF→ が平面 RST 上にあれば，F'G→ は平面 AEF 上のベクトル
(1 - t) AE→ + (k - t) c→ で，① より c→ ⊥ F'G→，また c→ ⊥ AE→ なので k = t となり，
F'G→ = (1 - t) AE→。 -/
theorem G_sub_F'_eq {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    {R S T : Space} (hRST : IsRST t A B C D R S T) {G : Space} {k : ℝ}
    (hG : G ∈ affineSpan ℝ {R, S, T}) (hk : G = E + k • (F - E)) :
    G - (A + t • (F - A)) = (1 - t) • (E - A) := by
  have hc : ‖F - E‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (F_sub_E_ne_zero h))
  have hGF' : G - (A + t • (F - A)) = (1 - t) • (E - A) + (k - t) • (F - E) := by
    rw [hk]; module
  have h0 := inner_sub_eq_zero_of_mem_affineSpan h hRST hG (mem_affineSpan_F' h hRST)
  rw [hGF', inner_add_right, inner_smul_right, inner_smul_right, inner_E_sub_A h,
    real_inner_self_eq_norm_sq, mul_zero, zero_add] at h0
  have hkt : k - t = 0 := (mul_eq_zero.1 h0).resolve_right hc
  rw [hGF', hkt, zero_smul, add_zero]

/-- (4) EG→ = t EF→：F'G ∥ AE より EG : GF = AF' : F'F = t : (1 - t)。 -/
theorem G_sub_E_eq {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    {R S T : Space} (hRST : IsRST t A B C D R S T) {G : Space}
    (hG : G ∈ cut A B C D R S T) (hGEF : G ∈ segment ℝ E F) : G - E = t • (F - E) := by
  obtain ⟨k, -, hk⟩ := exists_eq_of_mem_segment hGEF
  have hGE : G - E = (G - (A + t • (F - A))) - (1 - t) • (E - A) + t • (F - E) := by module
  rw [hGE, G_sub_F'_eq h hRST hG.1 hk, sub_self, zero_add]

/-- (4) 切り口と線分 EF の交点 G について，EG = ℓ(t) = 5t。 -/
theorem part4 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) {G : Space}
    (hG : G ∈ cut A B C D R S T) (hGEF : G ∈ segment ℝ E F) :
    dist E G = 5 * t := by
  rw [dist_eq_norm, norm_sub_rev, G_sub_E_eq h hRST hG hGEF, norm_smul, hn.2.1,
    Real.norm_of_nonneg ht.1.le]
  ring

/-- (5) 四面体の点 X の EF 方向の座標：u = c→/5（EF→ の向きの単位ベクトル）として，
0 ≤ u · EX→ ≤ 5（AX→ = s AB→ + t AC→ + u AD→ なら u · EX→ = 5(s + t)）。 -/
theorem inner_mem_Icc {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F)
    {X : Space} (hX : X ∈ convexHull ℝ {A, B, C, D}) :
    ⟪(1 / 5 : ℝ) • (F - E), X - E⟫ ∈ Set.Icc (0 : ℝ) 5 := by
  obtain ⟨s, t, u, hs, ht, hu, hsum, hX⟩ := NyushiMath.mem_convexHull_tetrahedron_iff.1 hX
  rw [real_inner_smul_left, show X - E = (X - A) - (E - A) by abel, inner_sub_right,
    inner_sub_A h hX, inner_E_sub_A h, hn.2.1]
  constructor <;> nlinarith

/-- (5) EF に垂直な平面による切り口：0 < x < 5 のとき，点 E + x u（u = c→/5）を通り EF に垂直な
平面で四面体を切った切り口は，t = x/5 のときの (3) の切り口（EG = 5t なので）。 -/
theorem slice_eq_cut {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 5) {R S T : Space} (hRST : IsRST (x / 5) A B C D R S T) :
    convexHull ℝ {A, B, C, D} ∩
        AffineSubspace.mk' (E + x • ((1 / 5 : ℝ) • (F - E))) (ℝ ∙ ((1 / 5 : ℝ) • (F - E)))ᗮ =
      cut A B C D R S T := by
  have ht : x / 5 ∈ Set.Ioo 0 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  ext X
  rw [mem_cut_iff_inner h ht hRST, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine and_congr_right fun _ ↦ ?_
  rw [show X - (E + x • ((1 / 5 : ℝ) • (F - E))) = (X - A) - (E - A) - x • ((1 / 5 : ℝ) • (F - E))
      by abel, inner_sub_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_smul_left, real_inner_smul_left, inner_E_sub_A h, norm_smul, hn.2.1]
  norm_num
  constructor <;> intro h' <;> linarith

/-- (5) 断面積の積分：∫₀⁵ u(x/5) dx = ∫₀⁵ (12√6/25) x(5 - x) dx = 10√6。 -/
theorem integral_eq :
    ∫ x in (0 : ℝ)..5, 12 * √6 * (x / 5) * (1 - x / 5) = 10 * √6 := by
  have hf : (fun x : ℝ ↦ 12 * √6 * (x / 5) * (1 - x / 5)) =
      fun x ↦ 12 * √6 / 5 * x - 12 * √6 / 25 * x ^ 2 := by
    funext x; ring
  rw [hf, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x : ℝ ↦ 12 * √6 / 5 * x).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ ↦ 12 * √6 / 25 * x ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow]
  ring

/-- (5) 四面体 ABCD（4点の凸包）の体積は 10√6。 -/
theorem part5 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) :
    (volume (convexHull ℝ ({A, B, C, D} : Set Space))).toReal = 10 * √6 := by
  set u : Space := (1 / 5 : ℝ) • (F - E) with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_smul, hn.2.1]; norm_num
  have hK : IsCompact (convexHull ℝ ({A, B, C, D} : Set Space)) :=
    (Set.toFinite _).isCompact_convexHull ℝ
  -- 体積は，EF に垂直な平面による切り口の面積を EF 方向に積分したもの（0 ≤ EG ≤ 5）。
  rw [NyushiMath.volume_eq_integral_slice_axis (O := E) hu hK.isClosed.measurableSet hK.isBounded
    (by norm_num : (0 : ℝ) ≤ 5) fun q hq ↦ inner_mem_Icc h hn hq]
  -- EG = x（0 < x < 5）での切り口は t = x/5 の (3) の切り口で，面積は u(x/5)。
  have hint : Set.EqOn
      (fun x ↦
        (μHE[2] (convexHull ℝ {A, B, C, D} ∩ AffineSubspace.mk' (E + x • u) (ℝ ∙ u)ᗮ)).toReal)
      (fun x ↦ 12 * √6 * (x / 5) * (1 - x / 5)) (Set.Ioo 0 5) := by
    intro x hx
    have ht : x / 5 ∈ Set.Ioo 0 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨R, S, T, hRST⟩ := exists_isRST h ht
    simp only
    rw [hu_def, slice_eq_cut h hn hx hRST, part3 h hn ht hRST]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hint, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num), integral_eq]

namespace Alt.Height

/-- (4) 別解（EF 方向の成分）の1ステップ：EG→ = t EF→。G = E + k EF→ とおくと，
平面 RST 上の点なので c→ · AG→ = t|c→|² で，c→ · AG→ = c→ · AE→ + k|c→|² = k|c→|² から k = t。 -/
theorem G_sub_E_eq {A B C D E F : Space} (h : Setting A B C D E F) {t : ℝ}
    {R S T : Space} (hRST : IsRST t A B C D R S T) {G : Space}
    (hG : G ∈ cut A B C D R S T) (hGEF : G ∈ segment ℝ E F) : G - E = t • (F - E) := by
  obtain ⟨k, -, hk⟩ := exists_eq_of_mem_segment hGEF
  have hc : ‖F - E‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (F_sub_E_ne_zero h))
  have h₁ := inner_of_mem_affineSpan h hRST hG.1
  have h₂ : ⟪F - E, G - A⟫ = k * ‖F - E‖ ^ 2 := by
    rw [show G - A = (E - A) + k • (F - E) by rw [hk]; abel, inner_add_right, inner_E_sub_A h,
      inner_smul_right, real_inner_self_eq_norm_sq, zero_add]
  have hkt : k = t := mul_right_cancel₀ hc (h₂.symm.trans h₁)
  rw [hk, hkt]
  abel

/-- (4) 別解（EF 方向の成分）：切り口と線分 EF の交点 G について，EG = ℓ(t) = 5t。
平面 RST 上の点の c→ 方向の成分が t|c→|² であることから EG→ = t EF→ を出す。 -/
theorem part4 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) {R S T : Space} (hRST : IsRST t A B C D R S T) {G : Space}
    (hG : G ∈ cut A B C D R S T) (hGEF : G ∈ segment ℝ E F) :
    dist E G = 5 * t := by
  rw [dist_eq_norm, norm_sub_rev, G_sub_E_eq h hRST hG hGEF, norm_smul, hn.2.1,
    Real.norm_of_nonneg ht.1.le]
  ring

end Alt.Height

namespace Alt.Determinant

/-- (5) 別解（行列式）の1ステップ：AB→，AC→，AD→ を並べた行列式の2乗は a→，b→，c→ の
グラム行列式 |a→|²|b→|²|c→|² + 2(a→·b→)(b→·c→)(c→·a→) - |a→|²(b→·c→)² - |b→|²(c→·a→)²
- |c→|²(a→·b→)² に等しい（AB→ = c→ + e a→ - f b→，AC→ = AB→ + b→，AD→ = a→ で，
行列式は det(c→, b→, a→) になる）。 -/
theorem det_sq_eq {A B C D E F : Space} (h : Setting A B C D E F) :
    Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2; C 0 - A 0, C 1 - A 1, C 2 - A 2;
        D 0 - A 0, D 1 - A 1, D 2 - A 2] ^ 2 =
      ‖D - A‖ ^ 2 * ‖C - B‖ ^ 2 * ‖F - E‖ ^ 2 +
        2 * ⟪D - A, C - B⟫ * ⟪C - B, F - E⟫ * ⟪F - E, D - A⟫ -
        ‖D - A‖ ^ 2 * ⟪C - B, F - E⟫ ^ 2 - ‖C - B‖ ^ 2 * ⟪F - E, D - A⟫ ^ 2 -
        ‖F - E‖ ^ 2 * ⟪D - A, C - B⟫ ^ 2 := by
  obtain ⟨e, -, f, -, hE, hF⟩ := exists_E_F h
  have hE' (i : Fin 3) : E i = A i + e * (D i - A i) := by rw [hE]; simp
  have hF' (i : Fin 3) : F i = B i + f * (C i - B i) := by rw [hF]; simp
  rw [Matrix.det_fin_three]
  simp only [NyushiMath.norm_sq_eq_fin_three, NyushiMath.inner_eq_fin_three, PiLp.sub_apply,
    hE', hF']
  simp
  ring

/-- (5) 別解（行列式）：四面体 ABCD の体積は (1/6)|det(AB→, AC→, AD→)| で，行列式の2乗は
グラム行列式 |c→|²(|a→|²|b→|² - (a→·b→)²) = 25(25 · 36 - 6²) = (60√6)²。 -/
theorem part5 {A B C D E F : Space} (h : Setting A B C D E F) (hn : Norms A B C D E F) :
    (volume (convexHull ℝ ({A, B, C, D} : Set Space))).toReal = 10 * √6 := by
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hd := det_sq_eq h
  rw [hn.1, hn.2.1, hn.2.2.1, part2 h hn, real_inner_comm, h.2.2.2.2, h.2.2.2.1] at hd
  rw [NyushiMath.volume_tetrahedron]
  have habs : |Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2; C 0 - A 0, C 1 - A 1, C 2 - A 2;
      D 0 - A 0, D 1 - A 1, D 2 - A 2]| = 60 * √6 := by
    rw [← pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero, sq_abs, hd]
    linear_combination (-3600 : ℝ) * h6
  rw [habs]
  ring

end Alt.Determinant

end NyushiMath.UEC.Y2025.LateScience.Problem03
