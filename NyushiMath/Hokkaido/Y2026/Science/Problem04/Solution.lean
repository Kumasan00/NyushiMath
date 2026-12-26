module

public import Mathlib
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Vector
import NyushiMath.Lib.VolumeRatio

/-!
# 北海道大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem04

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := ℝ × ℝ × ℝ

/-- 原点 O。 -/
def O : Space := (0, 0, 0)

/-- 点 P(1, 0, 3)。 -/
def P : Space := (1, 0, 3)

/-- 点 Q(0, 2, 3)。 -/
def Q : Space := (0, 2, 3)

/-- 点 C(0, 0, h)。 -/
def C (h : ℝ) : Space := (0, 0, h)

/-- 3 点 C，P，Q を通る平面 α。 -/
noncomputable def α (h : ℝ) : AffineSubspace ℝ Space := affineSpan ℝ {C h, P, Q}
/-- A は α と x 軸との交点：A は α 上にあり，x 軸上（y 座標と z 座標が 0）にある。 -/
def IsA (h : ℝ) (A : Space) : Prop := A ∈ α h ∧ A.2.1 = 0 ∧ A.2.2 = 0

/-- B は α と y 軸との交点：B は α 上にあり，y 軸上（x 座標と z 座標が 0）にある。 -/
def IsB (h : ℝ) (B : Space) : Prop := B ∈ α h ∧ B.1 = 0 ∧ B.2.2 = 0

/-- 四面体 OABC（4 点 O，A，B，C の凸包）の体積 V。 -/
noncomputable def V (h : ℝ) (A B : Space) : ℝ :=
  (volume (convexHull ℝ ({O, A, B, C h} : Set Space))).toReal

/-- 平面 α 上の点：X が α 上にあることは，実数 s，t を用いて OX→ = OC→ + s CP→ + t CQ→ と
表せることと同値。 -/
theorem mem_α_iff {h : ℝ} {X : Space} :
    X ∈ α h ↔ ∃ s t : ℝ, X = C h + s • (P - C h) + t • (Q - C h) := by
  rw [α, NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  refine exists₂_congr fun s t ↦ ?_
  rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, sub_eq_iff_eq_add', add_assoc]

/-- ①：α 上の点 X は，実数 s，t を用いて X = (s, 2t, h + s(3 - h) + t(3 - h)) と表せる
（CP→ = (1, 0, 3 - h)，CQ→ = (0, 2, 3 - h)。逆にこの形の点は α 上にある）。 -/
theorem mem_α_iff_coord {h : ℝ} {X : Space} :
    X ∈ α h ↔ ∃ s t : ℝ, X = (s, 2 * t, h + s * (3 - h) + t * (3 - h)) := by
  have key (s t : ℝ) : C h + s • (P - C h) + t • (Q - C h) =
      (s, 2 * t, h + s * (3 - h) + t * (3 - h)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [C, P, Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
  simp only [mem_α_iff, key]

/-- A は (h/(h - 3), 0, 0)：①で y 座標 2t = 0，z 座標 h + s(3 - h) + t(3 - h) = 0 より，
t = 0，s = h/(h - 3)（h - 3 > 0）。 -/
theorem isA_iff {h : ℝ} (hh : 3 < h) {A : Space} : IsA h A ↔ A = (h / (h - 3), 0, 0) := by
  have h3 : h - 3 ≠ 0 := (sub_pos.2 hh).ne'
  constructor
  · rintro ⟨hα, hy, hz⟩
    obtain ⟨s, t, rfl⟩ := mem_α_iff_coord.1 hα
    simp only at hy hz
    have ht : t = 0 := by linarith
    subst ht
    have hs : s = h / (h - 3) := by
      rw [eq_div_iff h3]
      linarith
    exact Prod.ext hs (Prod.ext (by simp) hz)
  · rintro rfl
    refine ⟨mem_α_iff_coord.2 ⟨h / (h - 3), 0, ?_⟩, rfl, rfl⟩
    have : h / (h - 3) * (3 - h) = -h := by
      rw [div_mul_eq_mul_div, div_eq_iff h3]
      ring
    simp only [mul_zero, Prod.mk.injEq, true_and]
    linarith

/-- B は (0, 2h/(h - 3), 0)：①で x 座標 s = 0，z 座標 h + s(3 - h) + t(3 - h) = 0 より，
s = 0，t = h/(h - 3)（h - 3 > 0）。 -/
theorem isB_iff {h : ℝ} (hh : 3 < h) {B : Space} : IsB h B ↔ B = (0, 2 * h / (h - 3), 0) := by
  have h3 : h - 3 ≠ 0 := (sub_pos.2 hh).ne'
  constructor
  · rintro ⟨hα, hx, hz⟩
    obtain ⟨s, t, rfl⟩ := mem_α_iff_coord.1 hα
    simp only at hx hz
    subst hx
    have ht : t = h / (h - 3) := by
      rw [eq_div_iff h3]
      linarith
    exact Prod.ext rfl (Prod.ext (by rw [ht, mul_div_assoc]) hz)
  · rintro rfl
    refine ⟨mem_α_iff_coord.2 ⟨0, h / (h - 3), ?_⟩, rfl, rfl⟩
    have : h / (h - 3) * (3 - h) = -h := by
      rw [div_mul_eq_mul_div, div_eq_iff h3]
      ring
    simp only [zero_mul, add_zero, Prod.mk.injEq, true_and]
    constructor
    · rw [mul_div_assoc]
    · linarith

/-- h > 3 のとき，α と x 軸との交点 A が存在する。 -/
theorem exists_isA {h : ℝ} (hh : 3 < h) : ∃ A, IsA h A :=
  ⟨_, (isA_iff hh).2 rfl⟩

/-- h > 3 のとき，α と y 軸との交点 B が存在する。 -/
theorem exists_isB {h : ℝ} (hh : 3 < h) : ∃ B, IsB h B :=
  ⟨_, (isB_iff hh).2 rfl⟩

/-- (1) A の x 座標は h/(h - 3)。 -/
theorem part1 {h : ℝ} (hh : 3 < h) {A : Space} (hA : IsA h A) : A.1 = h / (h - 3) := by
  rw [(isA_iff hh).1 hA]

/-- (2) V = h³/(3(h - 3)²)。 -/
theorem part2 {h : ℝ} (hh : 3 < h) {A B : Space} (hA : IsA h A) (hB : IsB h B) :
    V h A B = h ^ 3 / (3 * (h - 3) ^ 2) := by
  have h3 : 0 < h - 3 := sub_pos.2 hh
  have h3' : h - 3 ≠ 0 := h3.ne'
  have h0 : 0 < h := by linarith
  -- 四面体 OABC は座標平面と平面 ABC で切り取られる四面体
  rw [V, (isA_iff hh).1 hA, (isB_iff hh).1 hB, C, show O = 0 from rfl,
    NyushiMath.convexHull_tetrahedron_axes (by positivity) (by positivity) h0,
    NyushiMath.volume_tetrahedron_axes (by positivity) (by positivity) h0]
  field_simp
  ring

/-- V(h) = h³/(3(h - 3)²) の導関数は h²(h - 9)/(3(h - 3)³)（h ≠ 3）。 -/
theorem hasDerivAt_V {h : ℝ} (hh : h ≠ 3) :
    HasDerivAt (fun h : ℝ ↦ h ^ 3 / (3 * (h - 3) ^ 2)) (h ^ 2 * (h - 9) / (3 * (h - 3) ^ 3)) h := by
  have h3 : h - 3 ≠ 0 := sub_ne_zero.2 hh
  have h₁ : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * h ^ 2) h := by
    simpa using hasDerivAt_pow 3 h
  have h₂ : HasDerivAt (fun x : ℝ ↦ 3 * (x - 3) ^ 2) (3 * (2 * (h - 3))) h := by
    simpa using (((hasDerivAt_id h).sub_const 3).pow 2).const_mul 3
  convert h₁.div h₂ (mul_ne_zero three_ne_zero (pow_ne_zero 2 h3)) using 1
  field_simp
  ring

/-- V は h > 3 で連続。 -/
theorem continuousOn_V {s : Set ℝ} (hs : s ⊆ Set.Ioi 3) :
    ContinuousOn (fun h : ℝ ↦ h ^ 3 / (3 * (h - 3) ^ 2)) s := fun _ hh ↦
  (hasDerivAt_V (hs hh).ne').continuousAt.continuousWithinAt

/-- 3 < h < 9 で V' < 0 だから，V は 3 < h ≤ 9 で減少する。 -/
theorem strictAntiOn_V : StrictAntiOn (fun h : ℝ ↦ h ^ 3 / (3 * (h - 3) ^ 2)) (Set.Ioc 3 9) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 3 9) (continuousOn_V fun _ hh ↦ hh.1)
  intro h hh
  rw [interior_Ioc, Set.mem_Ioo] at hh
  rw [(hasDerivAt_V hh.1.ne').deriv]
  have h3 : 0 < h - 3 := sub_pos.2 hh.1
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (by linarith) 2) (by linarith))
    (by positivity)

/-- h > 9 で V' > 0 だから，V は h ≥ 9 で増加する。 -/
theorem strictMonoOn_V : StrictMonoOn (fun h : ℝ ↦ h ^ 3 / (3 * (h - 3) ^ 2)) (Set.Ici 9) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 9)
    (continuousOn_V fun _ (hh : 9 ≤ _) ↦ Set.mem_Ioi.2 (by linarith))
  intro h hh
  rw [interior_Ici, Set.mem_Ioi] at hh
  rw [(hasDerivAt_V (by linarith : h ≠ 3)).deriv]
  have h3 : 0 < h - 3 := by linarith
  exact div_pos (mul_pos (pow_pos (by linarith) 2) (by linarith)) (by positivity)

/-- 増減表より，h > 3 で V(h) ≥ V(9) = 27/4。 -/
theorem le_V {h : ℝ} (hh : 3 < h) : 27 / 4 ≤ h ^ 3 / (3 * (h - 3) ^ 2) := by
  have h9 : (27 / 4 : ℝ) = 9 ^ 3 / (3 * (9 - 3) ^ 2) := by norm_num
  rw [h9]
  rcases le_total h 9 with h' | h'
  · exact strictAntiOn_V.antitoneOn ⟨hh, h'⟩ ⟨by norm_num, le_rfl⟩ h'
  · exact strictMonoOn_V.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'

/-- (3) h が h > 3 を満たす実数全体を動くとき，V の最小値は 27/4。 -/
theorem part3 :
    IsLeast {v | ∃ h, 3 < h ∧ ∃ A B, IsA h A ∧ IsB h B ∧ V h A B = v} (27 / 4) := by
  constructor
  · -- h = 9 のとき V = 27/4
    obtain ⟨A, hA⟩ := exists_isA (by norm_num : (3 : ℝ) < 9)
    obtain ⟨B, hB⟩ := exists_isB (by norm_num : (3 : ℝ) < 9)
    refine ⟨9, by norm_num, A, B, hA, hB, ?_⟩
    rw [part2 (by norm_num) hA hB]
    norm_num
  · rintro v ⟨h, hh, A, B, hA, hB, rfl⟩
    rw [part2 hh hA hB]
    exact le_V hh

namespace Alt.PlaneEquation

/-- 法線ベクトル n = (2(h - 3), h - 3, 2) は CP→ = (1, 0, 3 - h) に垂直：n · CP→ = 0。 -/
theorem normal_CP (h : ℝ) :
    2 * (h - 3) * (P - C h).1 + (h - 3) * (P - C h).2.1 + 2 * (P - C h).2.2 = 0 := by
  simp only [P, C, Prod.fst_sub, Prod.snd_sub]
  ring

/-- 法線ベクトル n = (2(h - 3), h - 3, 2) は CQ→ = (0, 2, 3 - h) に垂直：n · CQ→ = 0。 -/
theorem normal_CQ (h : ℝ) :
    2 * (h - 3) * (Q - C h).1 + (h - 3) * (Q - C h).2.1 + 2 * (Q - C h).2.2 = 0 := by
  simp only [Q, C, Prod.fst_sub, Prod.snd_sub]
  ring

/-- α の方程式：n は α の法線ベクトルだから，α 上の点 X は n · CX→ = 0，すなわち
2(h - 3)x + (h - 3)y + 2z = 2h を満たす。 -/
theorem plane_eq {h : ℝ} {X : Space} (hX : X ∈ α h) :
    2 * (h - 3) * X.1 + (h - 3) * X.2.1 + 2 * X.2.2 = 2 * h := by
  obtain ⟨s, t, rfl⟩ := mem_α_iff.1 hX
  have h₁ := normal_CP h
  have h₂ := normal_CQ h
  have h₀ : 2 * (h - 3) * (C h).1 + (h - 3) * (C h).2.1 + 2 * (C h).2.2 = 2 * h := by
    simp [C]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢
  linear_combination s * h₁ + t * h₂ + h₀

/-- (1) 別解（平面の方程式）：A の x 座標は h/(h - 3)。 -/
theorem part1 {h : ℝ} (hh : 3 < h) {A : Space} (hA : IsA h A) : A.1 = h / (h - 3) := by
  obtain ⟨hα, hy, hz⟩ := hA
  have he := plane_eq hα
  rw [hy, hz] at he
  rw [eq_div_iff (sub_pos.2 hh).ne']
  linarith

end Alt.PlaneEquation

namespace Alt.Factorization

/-- 最小値の候補 27/4 との差を因数分解すると，V - 27/4 = (h - 9)²(4h - 9)/(12(h - 3)²)。 -/
theorem V_sub {h : ℝ} (hh : 3 < h) :
    h ^ 3 / (3 * (h - 3) ^ 2) - 27 / 4 = (h - 9) ^ 2 * (4 * h - 9) / (12 * (h - 3) ^ 2) := by
  have h3 : h - 3 ≠ 0 := (sub_pos.2 hh).ne'
  field_simp
  ring

/-- h > 3 で (h - 9)² ≥ 0，4h - 9 > 0，12(h - 3)² > 0 だから V ≥ 27/4。 -/
theorem le_V {h : ℝ} (hh : 3 < h) : 27 / 4 ≤ h ^ 3 / (3 * (h - 3) ^ 2) := by
  have h3 : 0 < h - 3 := sub_pos.2 hh
  have := V_sub hh
  have : 0 ≤ (h - 9) ^ 2 * (4 * h - 9) / (12 * (h - 3) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  linarith

/-- (3) 別解（差の因数分解）：h が h > 3 を満たす実数全体を動くとき，V の最小値は 27/4。 -/
theorem part3 :
    IsLeast {v | ∃ h, 3 < h ∧ ∃ A B, IsA h A ∧ IsB h B ∧ V h A B = v} (27 / 4) := by
  constructor
  · -- h = 9 のとき V = 27/4
    obtain ⟨A, hA⟩ := exists_isA (by norm_num : (3 : ℝ) < 9)
    obtain ⟨B, hB⟩ := exists_isB (by norm_num : (3 : ℝ) < 9)
    refine ⟨9, by norm_num, A, B, hA, hB, ?_⟩
    rw [part2 (by norm_num) hA hB]
    norm_num
  · rintro v ⟨h, hh, A, B, hA, hB, rfl⟩
    rw [part2 hh hA hB]
    exact Alt.Factorization.le_V hh

end Alt.Factorization

namespace Alt.AMGM

/-- h = (h - 3)/2 + (h - 3)/2 + 3 に相加平均と相乗平均の関係を使うと，
(h/3)³ ≥ ((h - 3)/2)² · 3，すなわち h³ ≥ 81(h - 3)²/4 で，V ≥ 27/4。 -/
theorem le_V {h : ℝ} (hh : 3 < h) : 27 / 4 ≤ h ^ 3 / (3 * (h - 3) ^ 2) := by
  have h3 : 0 < h - 3 := sub_pos.2 hh
  have hm := NyushiMath.mul_mul_le_add_add_div_three_pow (x := (h - 3) / 2) (y := (h - 3) / 2)
    (z := 3) (by positivity) (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have : (h - 3) / 2 + (h - 3) / 2 + 3 = h := by ring
  rw [this] at hm
  nlinarith

/-- (3) 別解（相加平均と相乗平均の関係）：h が h > 3 を満たす実数全体を動くとき，V の最小値は
27/4。 -/
theorem part3 :
    IsLeast {v | ∃ h, 3 < h ∧ ∃ A B, IsA h A ∧ IsB h B ∧ V h A B = v} (27 / 4) := by
  constructor
  · -- 等号は (h - 3)/2 = 3，すなわち h = 9 のとき
    obtain ⟨A, hA⟩ := exists_isA (by norm_num : (3 : ℝ) < 9)
    obtain ⟨B, hB⟩ := exists_isB (by norm_num : (3 : ℝ) < 9)
    refine ⟨9, by norm_num, A, B, hA, hB, ?_⟩
    rw [part2 (by norm_num) hA hB]
    norm_num
  · rintro v ⟨h, hh, A, B, hA, hB, rfl⟩
    rw [part2 hh hA hB]
    exact Alt.AMGM.le_V hh

end Alt.AMGM

namespace Alt.Similarity

/-- 点 H(0, 0, 3)（P，Q から z 軸に下ろした垂線の足）。 -/
def H : Space := (0, 0, 3)

/-- C，P は xz 平面（y = 0）上にあり，Q はないので，α と xz 平面の交線は直線 CP。
A は xz 平面上にあるから，直線 CP 上にある。 -/
theorem isA_mem_line {h : ℝ} {A : Space} (hA : IsA h A) : A ∈ line[ℝ, C h, P] := by
  obtain ⟨hα, hy, -⟩ := hA
  obtain ⟨s, t, rfl⟩ := mem_α_iff.1 hα
  have ht : t = 0 := by simpa [C, P, Q] using hy
  exact NyushiMath.mem_line_iff_exists_eq_add_smul.2 ⟨s, by rw [ht, zero_smul, add_zero]⟩

/-- C，Q は yz 平面（x = 0）上にあり，P はないので，α と yz 平面の交線は直線 CQ。
B は yz 平面上にあるから，直線 CQ 上にある。 -/
theorem isB_mem_line {h : ℝ} {B : Space} (hB : IsB h B) : B ∈ line[ℝ, C h, Q] := by
  obtain ⟨hα, hx, -⟩ := hB
  obtain ⟨s, t, rfl⟩ := mem_α_iff.1 hα
  have hs : s = 0 := by simpa [C, P, Q] using hx
  exact NyushiMath.mem_line_iff_exists_eq_add_smul.2 ⟨t, by rw [hs, zero_smul, add_zero]⟩

/-- CO→ = h/(h - 3) CH→（OC : HC = h : (h - 3)）。 -/
theorem O_sub_C {h : ℝ} (hh : 3 < h) : O - C h = (h / (h - 3)) • (H - C h) := by
  have h3 : h - 3 ≠ 0 := (sub_pos.2 hh).ne'
  simp only [O, C, H, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, sub_zero, mul_zero, Prod.mk.injEq,
    true_and]
  field_simp
  ring

/-- z 座標が 3 の点 X（X = P，Q）と C を通る直線が，平面 z = 0 と点 Y で交わるとき，
HX ∥ OY より △CHX ∽ △COY で，相似比は CH : CO = (h - 3) : h だから CY→ = h/(h - 3) CX→。 -/
theorem sub_C_of_mem_line {h : ℝ} (hh : 3 < h) {X Y : Space} (hX : X.2.2 = 3)
    (hY : Y ∈ line[ℝ, C h, X]) (hz : Y.2.2 = 0) : Y - C h = (h / (h - 3)) • (X - C h) := by
  obtain ⟨k, rfl⟩ := NyushiMath.mem_line_iff_exists_eq_add_smul.1 hY
  have hk : k = h / (h - 3) := by
    rw [eq_div_iff (sub_pos.2 hh).ne']
    simp only [C, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, hX, smul_eq_mul] at hz
    linarith
  rw [hk, add_sub_cancel_left]

/-- (1) 別解（相似）：A の x 座標は h/(h - 3)。 -/
theorem part1 {h : ℝ} (hh : 3 < h) {A : Space} (hA : IsA h A) : A.1 = h / (h - 3) := by
  -- △CHP ∽ △COA より OA = h/(h - 3) HP で，HP = 1
  have := congrArg Prod.fst (sub_C_of_mem_line hh rfl (isA_mem_line hA) hA.2.2)
  simpa [C, P] using this

/-- 四面体 CHPQ は，底面が直角三角形 HPQ（HP = 1，HQ = 2），高さが h - 3 で，体積は (h - 3)/3。 -/
theorem volume_CHPQ {h : ℝ} (hh : 3 < h) :
    (volume (convexHull ℝ ({C h, H, P, Q} : Set Space))).toReal = (h - 3) / 3 := by
  rw [NyushiMath.volume_tetrahedron_prod, Matrix.det_fin_three]
  simp only [C, H, P, Q, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
  rw [abs_of_nonpos (by linarith)]
  ring

/-- (2) 別解（相似）：V = h³/(3(h - 3)²)。 -/
theorem part2 {h : ℝ} (hh : 3 < h) {A B : Space} (hA : IsA h A) (hB : IsB h B) :
    V h A B = h ^ 3 / (3 * (h - 3) ^ 2) := by
  have h3 : 0 < h - 3 := sub_pos.2 hh
  have h0 : 0 < h := by linarith
  -- ℝ × ℝ × ℝ の体積は Haar 測度（インスタンス探索が届かないので明示する）
  have : (volume : Measure Space).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- 四面体 COAB は四面体 CHPQ と相似で，相似比は h/(h - 3)，体積比はその3乗
  have hr := NyushiMath.addHaar_convexHull_insert_of_forall_sub_eq_smul volume (n := 3)
    (by simp) (C h) (A := ![H, P, Q]) (M := ![O, A, B]) (s := fun _ ↦ h / (h - 3)) (by
      intro i
      fin_cases i
      · exact O_sub_C hh
      · exact sub_C_of_mem_line hh rfl (isA_mem_line hA) hA.2.2
      · exact sub_C_of_mem_line hh rfl (isB_mem_line hB) hB.2.2)
  have hrange (X Y Z : Space) : insert (C h) (Set.range ![X, Y, Z]) = {C h, X, Y, Z} := by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
  rw [hrange, hrange, Fin.prod_const, abs_of_nonneg (by positivity)] at hr
  have hset : ({O, A, B, C h} : Set Space) = {C h, O, A, B} := by
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [V, hset, hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), volume_CHPQ hh]
  field_simp

end Alt.Similarity

end NyushiMath.Hokkaido.Y2026.Science.Problem04
