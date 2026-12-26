module

public import Mathlib
import NyushiMath.Lib.Cevian
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 東北大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Humanities.Problem03

open RealInnerProductSpace

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 平面上の三角形 OAB で，a→ = OA→，b→ = OB→ について |a→| = √2，|b→| = √5，a→ · b→ = 1。 -/
def Triangle (O A B : Plane) : Prop :=
  AffineIndependent ℝ ![O, A, B] ∧ ‖A - O‖ = √2 ∧ ‖B - O‖ = √5 ∧ ⟪A - O, B - O⟫ = 1

/-- 0 < s < 1，0 < t < 1 で，D は辺 OA を s : (1 - s) に内分する点，E は辺 OB を t : (1 - t) に
内分する点。 -/
def IsDE (s t : ℝ) (O A B D E : Plane) : Prop :=
  s ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧ D = AffineMap.lineMap O A s ∧ E = AffineMap.lineMap O B t

/-- F は線分 AE と線分 BD の交点で，2つの線分は F において直交している。 -/
def IsF (A B D E F : Plane) : Prop :=
  F ∈ segment ℝ A E ∧ F ∈ segment ℝ B D ∧ ⟪E - A, D - B⟫ = 0

/-- 問題の設定：点 D，E，F。 -/
def Setting (s t : ℝ) (O A B D E F : Plane) : Prop := IsDE s t O A B D E ∧ IsF A B D E F

/-- (3) の対象：平面上の点 P で |OP→|² + 2 FP→ · AB→ = 4 を満たすもの全体。 -/
def locus (O A B F : Plane) : Set Plane := {P | ‖P - O‖ ^ 2 + 2 * ⟪P - F, B - A⟫ = 4}

/-- 問題の条件をみたす三角形 OAB が存在する：O(0, 0)，A(1, 1)，B(2, -1)。 -/
theorem exists_triangle : ∃ O A B : Plane, Triangle O A B := by
  refine ⟨0, !₂[1, 1], !₂[2, -1], ?_, ?_, ?_, ?_⟩
  · -- OA→ × OB→ = 1 · (-1) - 1 · 2 ≠ 0。
    rw [NyushiMath.affineIndependent_origin_iff_cross_ne_zero_fin_two]
    norm_num
  · simp [NyushiMath.norm_eq_fin_two]
    norm_num
  · simp [NyushiMath.norm_eq_fin_two]
    norm_num
  · simp [NyushiMath.inner_eq_fin_two]
    norm_num

/-- 三角形の条件から a→ · a→ = 2，b→ · b→ = 5，a→ · b→ = 1。 -/
theorem inner_values {O A B : Plane} (h : Triangle O A B) :
    ⟪A - O, A - O⟫ = 2 ∧ ⟪B - O, B - O⟫ = 5 ∧ ⟪A - O, B - O⟫ = 1 := by
  obtain ⟨-, ha, hb, hab⟩ := h
  refine ⟨?_, ?_, hab⟩ <;> rw [real_inner_self_eq_norm_sq]
  · rw [ha, Real.sq_sqrt (by norm_num)]
  · rw [hb, Real.sq_sqrt (by norm_num)]

/-- OD→ = s a→，OE→ = t b→。 -/
theorem sub_eq_smul {s t : ℝ} {O A B D E : Plane} (h : IsDE s t O A B D E) :
    D - O = s • (A - O) ∧ E - O = t • (B - O) := by
  obtain ⟨-, -, rfl, rfl⟩ := h
  exact ⟨by rw [← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub],
    by rw [← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub]⟩

/-- AE→ · BD→ = (t b→ - a→) · (s a→ - b→) = ts - 5t - 2s + 1。 -/
theorem inner_AE_BD {s t : ℝ} {O A B D E : Plane} (h : Triangle O A B)
    (hde : IsDE s t O A B D E) : ⟪E - A, D - B⟫ = t * s - 5 * t - 2 * s + 1 := by
  obtain ⟨haa, hbb, hab⟩ := inner_values h
  obtain ⟨hD, hE⟩ := sub_eq_smul hde
  have h₁ : E - A = t • (B - O) - (A - O) := by rw [← hE]; abel
  have h₂ : D - B = s • (A - O) - (B - O) := by rw [← hD]; abel
  rw [h₁, h₂]
  generalize A - O = a at haa hab ⊢
  generalize B - O = b at hbb hab ⊢
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_comm a b, haa, hbb, hab, RCLike.conj_to_real]
  ring

/-- 直交条件 ts - 5t - 2s + 1 = 0 を t について解くと t = (1 - 2s)/(5 - s)
（s < 1 より 5 - s ≠ 0）。 -/
theorem t_eq {s t : ℝ} (hs : s < 1) (h : t * s - 5 * t - 2 * s + 1 = 0) :
    t = (1 - 2 * s) / (5 - s) := by
  rw [eq_div_iff (by linarith)]
  linarith

/-- 0 < s < 1 のとき，0 < (1 - 2s)/(5 - s) < 1 となるのは s < 1/2 のとき。 -/
theorem t_mem_iff {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    (1 - 2 * s) / (5 - s) ∈ Set.Ioo 0 1 ↔ s < 1 / 2 := by
  have h₅ : 0 < 5 - s := by linarith [hs.2]
  rw [Set.mem_Ioo, lt_div_iff₀ h₅, div_lt_iff₀ h₅]
  constructor
  · rintro ⟨h₁, -⟩
    linarith
  · intro h₁
    constructor <;> linarith [hs.1]

/-- 0 < s < 1，0 < t < 1 のとき，線分 AE と線分 BD は交わる（E は辺 OB 上，D は辺 OA 上にあり，
三角形 OAB の2本のチェバ線 AE，BD は交わる）。 -/
theorem exists_F {s t : ℝ} {O A B D E : Plane} (hde : IsDE s t O A B D E) :
    ∃ F, F ∈ segment ℝ A E ∧ F ∈ segment ℝ B D := by
  obtain ⟨⟨hs₀, hs₁⟩, ⟨ht₀, ht₁⟩, hD, hE⟩ := hde
  exact NyushiMath.exists_mem_segment_inter_segment (C := O)
    (by rw [segment_symm, segment_eq_image_lineMap, hE]; exact ⟨t, ⟨ht₀.le, ht₁.le⟩, rfl⟩)
    (by rw [segment_symm, segment_eq_image_lineMap, hD]; exact ⟨s, ⟨hs₀.le, hs₁.le⟩, rfl⟩)

/-- F が線分 AE 上にあれば，AF : FE = λ : (1 - λ) とおいて OF→ = (1 - λ)a→ + λt b→。 -/
theorem exists_of_mem_AE {t : ℝ} {O A B E F : Plane} (hE : E - O = t • (B - O))
    (hF : F ∈ segment ℝ A E) : ∃ l : ℝ, F - O = (1 - l) • (A - O) + (l * t) • (B - O) := by
  obtain ⟨x, y, -, -, hxy, rfl⟩ := hF
  obtain rfl : x = 1 - y := by linarith
  obtain rfl : E = O + t • (B - O) := by rw [← hE]; abel
  exact ⟨y, by module⟩

/-- F が線分 BD 上にあれば，BF : FD = μ : (1 - μ) とおいて OF→ = μs a→ + (1 - μ)b→。 -/
theorem exists_of_mem_BD {s : ℝ} {O A B D F : Plane} (hD : D - O = s • (A - O))
    (hF : F ∈ segment ℝ B D) : ∃ m : ℝ, F - O = (m * s) • (A - O) + (1 - m) • (B - O) := by
  obtain ⟨x, y, -, -, hxy, rfl⟩ := hF
  obtain rfl : x = 1 - y := by linarith
  obtain rfl : D = O + s • (A - O) := by rw [← hD]; abel
  exact ⟨y, by module⟩

/-- 2通りの表し方の係数を比較して λ を求めると OF→ = {s(1 - t)a→ + t(1 - s)b→}/(1 - st)。 -/
theorem F_sub_eq {O A B : Plane} (h : Triangle O A B) {s t : ℝ} {D E F : Plane}
    (hs : Setting s t O A B D E F) :
    F - O = (s * (1 - t) / (1 - s * t)) • (A - O) + (t * (1 - s) / (1 - s * t)) • (B - O) := by
  obtain ⟨hde, hAE, hBD, -⟩ := hs
  obtain ⟨hD, hE⟩ := sub_eq_smul hde
  obtain ⟨⟨hs₀, hs₁⟩, ⟨ht₀, ht₁⟩, -, -⟩ := hde
  obtain ⟨l, hl⟩ := exists_of_mem_AE hE hAE
  obtain ⟨m, hm⟩ := exists_of_mem_BD hD hBD
  -- a→，b→ は1次独立なので係数を比較できる
  obtain ⟨h₁, h₂⟩ := NyushiMath.coeff_eq_of_affineIndependent h.1 (hl.symm.trans hm)
  have hpos : 0 < 1 - s * t := by nlinarith
  have hl' : l * (1 - s * t) = 1 - s := by linear_combination -h₁ - s * h₂
  rw [hl]
  congr 2
  · rw [eq_div_iff hpos.ne']
    linear_combination -hl'
  · rw [eq_div_iff hpos.ne']
    linear_combination t * hl'

/-- (1) t = (1 - 2s)/(5 - s) であり，s のとりうる値の範囲は 0 < s < 1/2。 -/
theorem part1 {O A B : Plane} (h : Triangle O A B) :
    (∀ s t D E F, Setting s t O A B D E F → t = (1 - 2 * s) / (5 - s)) ∧
      ∀ s, (∃ t D E F, Setting s t O A B D E F) ↔ s ∈ Set.Ioo 0 (1 / 2) := by
  refine ⟨fun s t D E F ⟨hde, hF⟩ ↦ t_eq hde.1.2 ((inner_AE_BD h hde).symm.trans hF.2.2),
    fun s ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, D, E, F, hde, hF⟩
    have ht := t_eq hde.1.2 ((inner_AE_BD h hde).symm.trans hF.2.2)
    have hs := hde.1
    exact ⟨hs.1, (t_mem_iff hs).1 (ht ▸ hde.2.1)⟩
  · rintro ⟨hs₀, hs₁⟩
    have hs : s ∈ Set.Ioo 0 1 := ⟨hs₀, by linarith⟩
    set t := (1 - 2 * s) / (5 - s) with ht
    have hde : IsDE s t O A B (AffineMap.lineMap O A s) (AffineMap.lineMap O B t) :=
      ⟨hs, (t_mem_iff hs).2 hs₁, rfl, rfl⟩
    obtain ⟨F, hAE, hBD⟩ := exists_F hde
    have ht' : t * (5 - s) = 1 - 2 * s := div_mul_cancel₀ _ (by linarith)
    refine ⟨t, _, _, F, hde, hAE, hBD, ?_⟩
    rw [inner_AE_BD h hde]
    linear_combination -ht'

/-- (2) OF→ = {s(s + 4)a→ + (1 - s)(1 - 2s)b→}/(2s² - 2s + 5)。 -/
theorem part2 {O A B : Plane} (h : Triangle O A B) {s t : ℝ} {D E F : Plane}
    (hs : Setting s t O A B D E F) :
    F - O = (s * (s + 4) / (2 * s ^ 2 - 2 * s + 5)) • (A - O) +
      ((1 - s) * (1 - 2 * s) / (2 * s ^ 2 - 2 * s + 5)) • (B - O) := by
  have ht := (part1 h).1 s t D E F hs
  rw [F_sub_eq h hs]
  obtain ⟨⟨⟨hs₀, hs₁⟩, ⟨ht₀, ht₁⟩, -⟩, -⟩ := hs
  have ht' : t * (5 - s) = 1 - 2 * s := by rw [ht]; exact div_mul_cancel₀ _ (by linarith)
  have hpos : 0 < 1 - s * t := by nlinarith
  have hden : 0 < 2 * s ^ 2 - 2 * s + 5 := by nlinarith
  congr 2
  · rw [div_eq_div_iff hpos.ne' hden.ne']
    linear_combination s * (s - 1) * ht'
  · rw [div_eq_div_iff hpos.ne' hden.ne']
    linear_combination (1 - s) * ht'

/-- |AB→|² = |b→ - a→|² = 5。 -/
theorem norm_AB_sq {O A B : Plane} (h : Triangle O A B) : ‖(B - O) - (A - O)‖ ^ 2 = 5 := by
  obtain ⟨haa, hbb, hab⟩ := inner_values h
  rw [← real_inner_self_eq_norm_sq]
  generalize A - O = a at haa hab ⊢
  generalize B - O = b at hbb hab ⊢
  simp only [inner_sub_left, inner_sub_right, real_inner_comm a b, haa, hbb, hab]
  norm_num

/-- 平方完成：OC→ = a→ - b→ となる点 C をとると，P が条件式を満たすことは
|CP→|² = 9 + 2 OF→ · AB→ と同値。 -/
theorem mem_locus_iff {O A B F : Plane} (h : Triangle O A B) (P : Plane) :
    P ∈ locus O A B F ↔
      ‖P - (O + (A - O) - (B - O))‖ ^ 2 = 9 + 2 * ⟪F - O, (B - O) - (A - O)⟫ := by
  have e₁ : P - (O + (A - O) - (B - O)) = (P - O) + ((B - O) - (A - O)) := by abel
  have e₂ : P - F = (P - O) - (F - O) := by abel
  have e₃ : B - A = (B - O) - (A - O) := by abel
  rw [locus, Set.mem_ofPred_eq, e₁, e₂, e₃, norm_add_sq_real, norm_AB_sq h, inner_sub_left]
  constructor <;> intro <;> linarith

/-- 9 + 2 OF→ · AB→ ≥ 0 のとき，P の全体は中心 C，半径 √(9 + 2 OF→ · AB→) の円。 -/
theorem locus_eq_sphere {O A B F : Plane} (h : Triangle O A B)
    (hk : 0 ≤ 9 + 2 * ⟪F - O, (B - O) - (A - O)⟫) :
    locus O A B F =
      Metric.sphere (O + (A - O) - (B - O)) √(9 + 2 * ⟪F - O, (B - O) - (A - O)⟫) := by
  ext P
  rw [mem_locus_iff h, mem_sphere_iff_norm]
  constructor
  · intro hP
    rw [← hP, Real.sqrt_sq (norm_nonneg _)]
  · intro hP
    rw [hP, Real.sq_sqrt hk]

/-- P の全体が半径 3 の円をなす ⟺ 9 + 2 OF→ · AB→ = 9（半径の2乗を比べる）。 -/
theorem exists_sphere_iff {O A B F : Plane} (h : Triangle O A B) :
    (∃ c, locus O A B F = Metric.sphere c 3) ↔ ⟪F - O, (B - O) - (A - O)⟫ = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases hk : 0 ≤ 9 + 2 * ⟪F - O, (B - O) - (A - O)⟫
    · -- 円の半径は図形から決まるので，√(9 + 2 OF→ · AB→) = 3
      have h₃ := ((NyushiMath.sphere_eq_sphere_iff (Real.sqrt_nonneg _)).1
        ((locus_eq_sphere h hk).symm.trans hc)).2
      have := Real.sq_sqrt hk
      rw [h₃] at this
      linarith
    · obtain ⟨P, hP⟩ := (NormedSpace.sphere_nonempty (x := c) (r := (3 : ℝ))).2 (by norm_num)
      rw [← hc, mem_locus_iff h] at hP
      nlinarith [sq_nonneg ‖P - (O + (A - O) - (B - O))‖]
  · intro hk
    refine ⟨O + (A - O) - (B - O), ?_⟩
    rw [locus_eq_sphere h (by rw [hk]; norm_num), hk, show (9 : ℝ) + 2 * 0 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- (2) を代入すると OF→ · (b→ - a→) = (7s² - 16s + 4)/(2s² - 2s + 5)。 -/
theorem inner_OF_AB {O A B : Plane} (h : Triangle O A B) {s t : ℝ} {D E F : Plane}
    (hs : Setting s t O A B D E F) :
    ⟪F - O, (B - O) - (A - O)⟫ = (7 * s ^ 2 - 16 * s + 4) / (2 * s ^ 2 - 2 * s + 5) := by
  obtain ⟨haa, hbb, hab⟩ := inner_values h
  have hden : 0 < 2 * s ^ 2 - 2 * s + 5 := by nlinarith
  rw [part2 h hs]
  generalize A - O = a at haa hab ⊢
  generalize B - O = b at hbb hab ⊢
  simp only [inner_add_left, inner_smul_left, inner_sub_right, real_inner_comm a b, haa, hbb, hab,
    RCLike.conj_to_real]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, ← add_div, ← sub_div]
  congr 1
  ring

/-- 7s² - 16s + 4 = (7s - 2)(s - 2) = 0 かつ s < 1/2 ならば s = 2/7。 -/
theorem s_eq {s : ℝ} (hs : s < 1 / 2) (h : 7 * s ^ 2 - 16 * s + 4 = 0) : s = 2 / 7 := by
  have : (7 * s - 2) * (s - 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h₁ | h₁
  · linarith
  · linarith

/-- (3) P の全体が半径 3 の円をなすための必要十分条件は OF→ · (b→ - a→) = 0 であり，
このとき s = 2/7。 -/
theorem part3 {O A B : Plane} (h : Triangle O A B) :
    (∀ s t D E F, Setting s t O A B D E F →
        ((∃ c, locus O A B F = Metric.sphere c 3) ↔ ⟪F - O, (B - O) - (A - O)⟫ = 0)) ∧
      ∀ s, (∃ t D E F, Setting s t O A B D E F ∧ ⟪F - O, (B - O) - (A - O)⟫ = 0) ↔ s = 2 / 7 := by
  refine ⟨fun s t D E F _ ↦ exists_sphere_iff h, fun s ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, D, E, F, hs, hk⟩
    have hs' := ((part1 h).2 s).1 ⟨t, D, E, F, hs⟩
    have hden : 0 < 2 * s ^ 2 - 2 * s + 5 := by nlinarith
    rw [inner_OF_AB h hs, div_eq_zero_iff, or_iff_left hden.ne'] at hk
    exact s_eq hs'.2 hk
  · rintro rfl
    obtain ⟨t, D, E, F, hs⟩ := ((part1 h).2 (2 / 7)).2 ⟨by norm_num, by norm_num⟩
    refine ⟨t, D, E, F, hs, ?_⟩
    rw [inner_OF_AB h hs]
    norm_num

namespace Alt.Menelaus

/-- メネラウスの定理：三角形 PQR の直線 PQ，QR，RP 上の点 X = (1 - x)P + xQ，
Y = (1 - y)Q + yR，Z = (1 - z)R + zP が一直線上にあれば xyz + (1 - x)(1 - y)(1 - z) = 0。
これは (PX/XQ)·(QY/YR)·(RZ/ZP) = -1（向きをこめた比。長さの比では 1）を分母を払って書いたもの。 -/
theorem menelaus {P Q R X Y Z : Plane} (h : AffineIndependent ℝ ![P, Q, R]) {x y z : ℝ}
    (hX : X = AffineMap.lineMap P Q x) (hY : Y = AffineMap.lineMap Q R y)
    (hZ : Z = AffineMap.lineMap R P z) (hc : Collinear ℝ {X, Y, Z}) :
    x * y * z + (1 - x) * (1 - y) * (1 - z) = 0 := by
  by_contra hD
  rw [collinear_iff_not_affineIndependent_set,
    NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub] at hc
  refine hc (LinearIndependent.pair_iff.2 fun r q hrq ↦ ?_)
  have e : (r * (1 - x - y) - q * x) • (Q - P) + (r * y + q * (1 - z)) • (R - P) = 0 := by
    rw [← hrq, hX, hY, hZ]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  obtain ⟨h₁, h₂⟩ := NyushiMath.eq_zero_of_affineIndependent h e
  have hr : (x * y * z + (1 - x) * (1 - y) * (1 - z)) * r = 0 := by
    linear_combination (1 - z) * h₁ + x * h₂
  have hq : (x * y * z + (1 - x) * (1 - y) * (1 - z)) * q = 0 := by
    linear_combination (1 - x - y) * h₂ - y * h₁
  exact ⟨(mul_eq_zero.1 hr).resolve_left hD, (mul_eq_zero.1 hq).resolve_left hD⟩

/-- E は辺 OB 上の O と異なる点なので，O，A，E も三角形をなす。 -/
theorem affineIndependent_OAE {O A B E : Plane} (h : Triangle O A B) {t : ℝ} (ht : t ≠ 0)
    (hE : E - O = t • (B - O)) : AffineIndependent ℝ ![O, A, E] := by
  rw [NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub, LinearIndependent.pair_iff]
  intro p q hpq
  rw [vsub_eq_sub, vsub_eq_sub, hE, smul_smul] at hpq
  have := NyushiMath.eq_zero_of_affineIndependent h.1 hpq
  exact ⟨this.1, (mul_eq_zero.1 this.2).resolve_right ht⟩

/-- B は直線 EO 上の点で B = (1 - z)E + zO，z = (t - 1)/t（EB : BO = (1 - t) : 1 で，
B は線分 OE の E の側への延長上にある）。 -/
theorem B_eq_lineMap {O B E : Plane} {t : ℝ} (ht : t ≠ 0) (hE : E - O = t • (B - O)) :
    B = AffineMap.lineMap E O ((t - 1) / t) := by
  have hz : (t - 1) / t * t = t - 1 := div_mul_cancel₀ _ ht
  obtain rfl : E = O + t • (B - O) := by rw [← hE]; abel
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  linear_combination (norm := module) hz • (B - O)

/-- △OAE と直線 BD にメネラウスの定理を使う：(OD/DA)·(AF/FE)·(EB/BO) = 1 より，
F = (1 - λ)A + λE とおくと s(1 - t)λ = (1 - s)(1 - λ)，すなわち AF : FE = (1 - s) : s(1 - t)。 -/
theorem AF_FE {O A B : Plane} (h : Triangle O A B) {s t : ℝ} {D E F : Plane}
    (hs : Setting s t O A B D E F) {l : ℝ} (hl : F = AffineMap.lineMap A E l) :
    s * (1 - t) * l = (1 - s) * (1 - l) := by
  obtain ⟨hde, -, hBD, -⟩ := hs
  obtain ⟨-, hE⟩ := sub_eq_smul hde
  obtain ⟨-, ⟨ht₀, -⟩, hD, -⟩ := hde
  have ht : t ≠ 0 := ht₀.ne'
  have hc : Collinear ℝ {D, F, B} := by
    rw [Set.insert_comm, Set.pair_comm]
    exact collinear_insert_of_mem_affineSpan_pair (mem_segment_iff_wbtw.1 hBD).mem_affineSpan
  have hm := menelaus (affineIndependent_OAE h ht hE) hD hl (B_eq_lineMap ht hE) hc
  have hz : (t - 1) / t * t = t - 1 := div_mul_cancel₀ _ ht
  linear_combination -t * hm + (s * l - (1 - s) * (1 - l)) * hz

/-- (1) の t = (1 - 2s)/(5 - s) を代入すると AF : FE = (5 - s)(1 - s) : s(4 + s) なので，
λ = (5 - s)(1 - s)/(2s² - 2s + 5)。 -/
theorem l_eq {s t l : ℝ} (hs : s < 1) (ht : t = (1 - 2 * s) / (5 - s))
    (h : s * (1 - t) * l = (1 - s) * (1 - l)) :
    l = (5 - s) * (1 - s) / (2 * s ^ 2 - 2 * s + 5) := by
  have ht' : t * (5 - s) = 1 - 2 * s := by rw [ht]; exact div_mul_cancel₀ _ (by linarith)
  have hden : 0 < 2 * s ^ 2 - 2 * s + 5 := by nlinarith
  rw [eq_div_iff hden.ne']
  linear_combination (5 - s) * h + s * l * ht'

/-- (2) 別解（メネラウスの定理）：OF→ = {s(s + 4)a→ + (1 - s)(1 - 2s)b→}/(2s² - 2s + 5)。 -/
theorem part2 {O A B : Plane} (h : Triangle O A B) {s t : ℝ} {D E F : Plane}
    (hs : Setting s t O A B D E F) :
    F - O = (s * (s + 4) / (2 * s ^ 2 - 2 * s + 5)) • (A - O) +
      ((1 - s) * (1 - 2 * s) / (2 * s ^ 2 - 2 * s + 5)) • (B - O) := by
  have ht := (part1 h).1 s t D E F hs
  obtain ⟨l, -, hl⟩ : ∃ l ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap A E l = F := by
    rw [← Set.mem_image, ← segment_eq_image_lineMap]
    exact hs.2.1
  have hl' := l_eq hs.1.1.2 ht (AF_FE h hs hl.symm)
  obtain ⟨-, hE⟩ := sub_eq_smul hs.1
  have h₅ : 5 - s ≠ 0 := by linarith [hs.1.1.2]
  have hden : 2 * s ^ 2 - 2 * s + 5 ≠ 0 := by nlinarith
  -- F は線分 AE を λ : (1 - λ) に内分するので OF→ = (1 - λ)a→ + λ OE→
  have hF : F - O = (1 - l) • (A - O) + l • (E - O) := by
    rw [← hl, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [hF, hE, smul_smul, hl', ht]
  congr 2
  · rw [one_sub_div hden]
    congr 1
    ring
  · rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden h₅) hden]
    ring

end Alt.Menelaus

namespace Alt.Projection

/-! ### (2) 別解（垂線の足） -/

/-- AE ⊥ BD で F は線分 AE 上にあるので，AF→ · BD→ = 0（F は A から直線 BD に下ろした垂線の足）。 -/
theorem inner_AF_BD {A B D E F : Plane} (hF : IsF A B D E F) : ⟪F - A, D - B⟫ = 0 := by
  obtain ⟨⟨x, y, -, -, hxy, rfl⟩, -, hperp⟩ := hF
  obtain rfl : x = 1 - y := by linarith
  rw [show (1 - y) • A + y • E - A = y • (E - A) by module, real_inner_smul_left, hperp, mul_zero]

/-- F が線分 BD 上（B ≠ D）にあり AF→ · BD→ = 0 ならば，BF→ は BA→ の直線 BD 上への正射影で，
BF→ = (BA→ · BD→/|BD→|²) BD→。 -/
theorem foot_eq {A B D F : Plane} (hBD : D - B ≠ 0) (hF : F ∈ segment ℝ B D)
    (hperp : ⟪F - A, D - B⟫ = 0) :
    F - B = (⟪A - B, D - B⟫ / ⟪D - B, D - B⟫) • (D - B) := by
  obtain ⟨x, y, -, -, hxy, rfl⟩ := hF
  obtain rfl : x = 1 - y := by linarith
  have hF : (1 - y) • B + y • D - B = y • (D - B) := by module
  rw [← sub_sub_sub_cancel_right _ A B, hF, inner_sub_left, real_inner_smul_left] at hperp
  rw [hF, ← sub_eq_zero.1 hperp, mul_div_cancel_right₀ _ (inner_self_ne_zero.2 hBD)]

/-- BA→ = a→ - b→，BD→ = s a→ - b→ より，BA→ · BD→ = s + 4，|BD→|² = 2s² - 2s + 5。 -/
theorem inner_BA_BD {O A B D : Plane} (h : Triangle O A B) {s : ℝ} (hD : D - O = s • (A - O)) :
    ⟪A - B, D - B⟫ = s + 4 ∧ ⟪D - B, D - B⟫ = 2 * s ^ 2 - 2 * s + 5 := by
  obtain ⟨haa, hbb, hab⟩ := inner_values h
  rw [← sub_sub_sub_cancel_right D B O, ← sub_sub_sub_cancel_right A B O, hD]
  generalize A - O = a at haa hab ⊢
  generalize B - O = b at hbb hab ⊢
  constructor <;>
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b, haa, hbb, hab] <;> ring

/-- (2) 別解（垂線の足）：OF→ = b→ + (s + 4)/(2s² - 2s + 5) (s a→ - b→)
= {s(s + 4)a→ + (1 - s)(1 - 2s)b→}/(2s² - 2s + 5)。 -/
theorem part2 {O A B : Plane} (h : Triangle O A B) {s t : ℝ} {D E F : Plane}
    (hs : Setting s t O A B D E F) :
    F - O = (s * (s + 4) / (2 * s ^ 2 - 2 * s + 5)) • (A - O) +
      ((1 - s) * (1 - 2 * s) / (2 * s ^ 2 - 2 * s + 5)) • (B - O) := by
  obtain ⟨hde, hF⟩ := hs
  have hD := (sub_eq_smul hde).1
  obtain ⟨h₁, h₂⟩ := inner_BA_BD h hD
  have hden : 2 * s ^ 2 - 2 * s + 5 ≠ 0 := by nlinarith [sq_nonneg (s - 1)]
  have hBD : D - B ≠ 0 := inner_self_ne_zero (𝕜 := ℝ).1 (by rw [h₂]; exact hden)
  have hBF := foot_eq hBD hF.2.1 (inner_AF_BD hF)
  rw [h₁, h₂, ← sub_sub_sub_cancel_right D B O, hD] at hBF
  -- b→ の係数：1 - (s + 4)/(2s² - 2s + 5) = (1 - s)(1 - 2s)/(2s² - 2s + 5)
  have hb : (1 - s) * (1 - 2 * s) / (2 * s ^ 2 - 2 * s + 5) =
      1 - (s + 4) / (2 * s ^ 2 - 2 * s + 5) := by
    rw [one_sub_div hden]
    congr 1
    ring
  rw [hb, mul_div_assoc, ← sub_add_sub_cancel F B O, hBF]
  module

end Alt.Projection

end NyushiMath.Tohoku.Y2026.Humanities.Problem03
