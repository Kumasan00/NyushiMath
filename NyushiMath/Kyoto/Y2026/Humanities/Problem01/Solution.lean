module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 京都大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem01

open MeasureTheory

/-- 円 C: x² + y² = 1。 -/
def C : Set (ℝ × ℝ) := {X | X.1 ^ 2 + X.2 ^ 2 = 1}

/-- 点 P の条件：C 上で，y 座標が t であり，第1象限にある。 -/
def IsP (t : ℝ) (P : ℝ × ℝ) : Prop := P ∈ C ∧ P.2 = t ∧ 0 < P.1 ∧ 0 < P.2

/-- 直線 l が点 P における C の接線である：l は P を通る直線で，C との共有点が P だけ。 -/
def IsTangent (P : ℝ × ℝ) (l : AffineSubspace ℝ (ℝ × ℝ)) : Prop :=
  Module.finrank ℝ l.direction = 1 ∧ P ∈ l ∧ (l : Set (ℝ × ℝ)) ∩ C = {P}

/-- 放物線 y = 2 - x²。 -/
def parabola (x : ℝ) : ℝ := 2 - x ^ 2

/-- 放物線 y = 2 - x²（点集合）。 -/
def curve : Set (ℝ × ℝ) := {X | X.2 = parabola X.1}

/-- 放物線と直線 l で囲まれる図形：放物線上にも l 上にもない点のうち，放物線と l を横切らずに
行ける範囲（放物線と l の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた
部分は境界を含む）。 -/
def region (l : AffineSubspace ℝ (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {X | X ∉ curve ∪ l ∧ Bornology.IsBounded (connectedComponentIn (curve ∪ l)ᶜ X)}

/-- 図形の面積 S。 -/
noncomputable def area (l : AffineSubspace ℝ (ℝ × ℝ)) : ℝ := (volume (region l)).toReal

/-- P を通る直線 l の点は，方向ベクトル v ≠ 0 を用いて P + c v と表せる（逆も成り立つ）。 -/
theorem exists_direction {P : ℝ × ℝ} {l : AffineSubspace ℝ (ℝ × ℝ)}
    (hd : Module.finrank ℝ l.direction = 1) (hP : P ∈ l) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ ∀ X, X ∈ l ↔ ∃ c : ℝ, X = P + c • v := by
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hd
  refine ⟨v, fun h ↦ hv0 (Subtype.ext h), fun X ↦ ?_⟩
  rw [← AffineSubspace.mk'_eq hP, AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · intro hX
    obtain ⟨c, hc⟩ := hspan ⟨X - P, hX⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul] at this
    rw [this]
    abel
  · rintro ⟨c, rfl⟩
    simpa using l.direction.smul_mem c hv

/-- P = (s, t) が条件を満たし，l が P における C の接線ならば，l の方程式は s x + t y = 1：
l の方向ベクトル v が OP→ に垂直でなければ，P + k v（k = -2 OP→·v/|v|²）が P 以外の共有点になる。 -/
theorem mem_tangent_iff {t : ℝ} {P : ℝ × ℝ} {l : AffineSubspace ℝ (ℝ × ℝ)} (hP : IsP t P)
    (hl : IsTangent P l) (X : ℝ × ℝ) : X ∈ l ↔ P.1 * X.1 + t * X.2 = 1 := by
  obtain ⟨hC, rfl, hs, -⟩ := hP
  simp only [C, Set.mem_ofPred_eq] at hC
  obtain ⟨hd, hPl, hlC⟩ := hl
  obtain ⟨v, hv, hmem⟩ := exists_direction hd hPl
  have hv2 : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra h
    push Not at h
    have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext h₁ h₂)
  -- 方向ベクトル v は OP→ に垂直
  have hperp : P.1 * v.1 + P.2 * v.2 = 0 := by
    by_contra hne
    set k := -2 * (P.1 * v.1 + P.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2) with hk_def
    have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hne) hv2.ne'
    have hkv : k * (v.1 ^ 2 + v.2 ^ 2) = -2 * (P.1 * v.1 + P.2 * v.2) :=
      div_mul_cancel₀ _ hv2.ne'
    have hX : P + k • v ∈ (l : Set (ℝ × ℝ)) ∩ C := by
      refine ⟨(hmem _).2 ⟨k, rfl⟩, ?_⟩
      simp only [C, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      linear_combination hC + k * hkv
    rw [hlC, Set.mem_singleton_iff, add_eq_left] at hX
    rcases smul_eq_zero.1 hX with h | h
    · exact hk h
    · exact hv h
  rw [hmem]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination hC + c * hperp
  · intro h
    have hw : P.1 * (X.1 - P.1) + P.2 * (X.2 - P.2) = 0 := by linear_combination h - hC
    -- X - P も v も OP→ に垂直なので平行
    have hcross : (X.1 - P.1) * v.2 - (X.2 - P.2) * v.1 = 0 := by
      have : P.1 * ((X.1 - P.1) * v.2 - (X.2 - P.2) * v.1) = 0 := by
        linear_combination v.2 * hw - (X.2 - P.2) * hperp
      exact (mul_eq_zero.1 this).resolve_left hs.ne'
    refine ⟨((X.1 - P.1) * v.1 + (X.2 - P.2) * v.2) / (v.1 ^ 2 + v.2 ^ 2), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      linear_combination v.2 * hcross
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linear_combination -v.1 * hcross

/-- P = (s, t) が条件を満たすとき，P を通り方向ベクトルが (-t, s) の直線は P における C の接線：
その上の点 P + c(-t, s) は |P + c(-t, s)|² = 1 + c² なので，C 上にあるのは c = 0 のときだけ。 -/
theorem isTangent_mk' {t : ℝ} {P : ℝ × ℝ} (hP : IsP t P) :
    IsTangent P (AffineSubspace.mk' P (ℝ ∙ ((-P.2, P.1) : ℝ × ℝ))) := by
  obtain ⟨hC, -, hs, -⟩ := hP
  simp only [C, Set.mem_ofPred_eq] at hC
  have hv : ((-P.2, P.1) : ℝ × ℝ) ≠ 0 := fun h ↦ hs.ne' (congrArg Prod.snd h)
  refine ⟨by rw [AffineSubspace.direction_mk', finrank_span_singleton hv],
    AffineSubspace.self_mem_mk' _ _, ?_⟩
  ext X
  simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton, Set.mem_singleton_iff, C, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨c, hc⟩, hX⟩
    have h₁ : X.1 = P.1 - c * P.2 := by
      have := congrArg Prod.fst hc
      simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_sub] at this
      linarith
    have h₂ : X.2 = P.2 + c * P.1 := by
      have := congrArg Prod.snd hc
      simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at this
      linarith
    rw [h₁, h₂] at hX
    have hc0 : c = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      (by linear_combination hX - hC - c ^ 2 * hC)
    rw [hc0] at h₁ h₂
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    exact ⟨⟨0, by simp⟩, hC⟩

/-- 判別式 D = 7t² - 4t + 1 = 7(t - 2/7)² + 3/7 は正。 -/
theorem discr_pos (t : ℝ) : 0 < 7 * t ^ 2 - 4 * t + 1 := by
  nlinarith [sq_nonneg (t - 2 / 7)]

/-- l と放物線の交点の x 座標は t x² - s x + (1 - 2t) = 0 の2解 α < β で，
β - α = √D / t（D = s² - 4t(1 - 2t) = 7t² - 4t + 1）。 -/
theorem exists_roots {t : ℝ} {P : ℝ × ℝ} (hP : IsP t P) :
    ∃ α β, α < β ∧ (∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) ∧
      β - α = Real.sqrt (7 * t ^ 2 - 4 * t + 1) / t := by
  obtain ⟨hC, rfl, -, ht⟩ := hP
  simp only [C, Set.mem_ofPred_eq] at hC
  have hD := discr_pos P.2
  have hsq := Real.sq_sqrt hD.le
  have hs0 := Real.sqrt_pos.2 hD
  refine ⟨(P.1 - Real.sqrt (7 * P.2 ^ 2 - 4 * P.2 + 1)) / (2 * P.2),
    (P.1 + Real.sqrt (7 * P.2 ^ 2 - 4 * P.2 + 1)) / (2 * P.2), ?_, fun x ↦ ?_, ?_⟩
  · gcongr
    linarith
  · unfold parabola
    generalize Real.sqrt (7 * P.2 ^ 2 - 4 * P.2 + 1) = r at hsq ⊢
    field_simp
    linear_combination hC - hsq
  · field_simp
    ring

/-- (β - α)² = D/t² = 7 - 4/t + 1/t² = (1/t - 2)² + 3。 -/
theorem sub_sq_eq {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (7 * t ^ 2 - 4 * t + 1) / t) ^ 2 = (1 / t - 2) ^ 2 + 3 := by
  rw [div_pow, Real.sq_sqrt (discr_pos t).le]
  field_simp
  ring

/-- 図形は α ≤ x ≤ β で (1 - s x)/t ≤ y ≤ 2 - x² の部分。 -/
theorem region_eq {t α β : ℝ} {P : ℝ × ℝ} {l : AffineSubspace ℝ (ℝ × ℝ)} (hP : IsP t P)
    (hl : IsTangent P l) (hab : α < β)
    (hαβ : ∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) :
    region l =
      {X | X.1 ∈ Set.Icc α β ∧ X.2 ∈ Set.Icc ((1 - P.1 * X.1) / t) (parabola X.1)} := by
  have ht : 0 < t := hP.2.1 ▸ hP.2.2.2
  have hs : 0 < P.1 := hP.2.2.1
  -- l 上の点は y = (1 - s x)/t
  have hT (X : ℝ × ℝ) : X ∈ (l : Set (ℝ × ℝ)) ↔ X.2 = (1 - P.1 * X.1) / t := by
    rw [SetLike.mem_coe, mem_tangent_iff hP hl, eq_div_iff ht.ne']
    constructor <;> intro h <;> linarith
  -- 放物線は l より -(x - α)(x - β) だけ上
  have hv (x : ℝ) : parabola x = (1 - P.1 * x) / t - (x - α) * (x - β) := by
    linarith [hαβ x]
  have hu : Continuous fun x : ℝ ↦ (1 - P.1 * x) / t := by fun_prop
  have hc : Continuous parabola := by unfold parabola; fun_prop
  have hRS : regionBetween (fun x ↦ (1 - P.1 * x) / t) parabola (Set.Ioo α β) ⊆
      (curve ∪ l)ᶜ := by
    rintro ⟨x, y⟩ ⟨_, h₁, h₂⟩ (h | h)
    · change y = parabola x at h
      exact absurd h h₂.ne
    · exact absurd ((hT _).1 h) h₁.ne'
  refine NyushiMath.closure_enclosed_eq_between hu hc hab ?_ hRS ?_ ?_
  · -- α < x < β で放物線は l より上
    rintro x ⟨hx₁, hx₂⟩
    show (1 - P.1 * x) / t < parabola x
    rw [hv]
    nlinarith [mul_pos (sub_pos.2 hx₁) (sub_pos.2 hx₂)]
  · -- 境界のうち放物線上にも l 上にもない点は図形に入る（x = α，β では放物線は l 上）
    rintro ⟨x, y⟩ ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hq
    change (1 - P.1 * x) / t ≤ y at hy₁
    change y ≤ parabola x at hy₂
    have hC : y ≠ parabola x := fun h ↦ hq (Or.inl h)
    have hl : y ≠ (1 - P.1 * x) / t := fun h ↦ hq (Or.inr ((hT _).2 h))
    have hy₁' : (1 - P.1 * x) / t < y := lt_of_le_of_ne hy₁ hl.symm
    have hy₂' : y < parabola x := lt_of_le_of_ne hy₂ hC
    refine ⟨⟨lt_of_le_of_ne hx₁ ?_, lt_of_le_of_ne hx₂ ?_⟩, hy₁', hy₂'⟩
    · rintro rfl
      rw [hv, sub_self, zero_mul, sub_zero] at hy₂'
      linarith
    · rintro rfl
      rw [hv, sub_self, mul_zero, sub_zero] at hy₂'
      linarith
  rintro ⟨x, y⟩ hpS hR
  have hC : y ≠ parabola x := fun h ↦ hpS (Or.inl h)
  have hl : y ≠ (1 - P.1 * x) / t := fun h ↦ hpS (Or.inr ((hT _).2 h))
  rcases lt_or_gt_of_ne hC with hC | hC
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- 放物線より下かつ l より下：下向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
        (fun τ hτ hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y + -τ = parabola x at hq
        linarith
      · have := (hT _).1 hq
        dsimp only at this
        linarith
    · -- (1 - s x)/t < y < 2 - x² ならば α < x < β で，図形に入る
      exfalso
      have key : (x - α) * (x - β) < 0 := by linarith [hv x]
      refine hR ⟨⟨?_, ?_⟩, hl, hC⟩
      · by_contra h
        push Not at h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ β - x)]
      · by_contra h
        push Not at h
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ x - α)]
  · rcases lt_or_gt_of_ne hl with hl | hl
    · -- 放物線より上で l より下：x < α または x > β で，l に平行に外へ向かう半直線
      have hx : x < α ∨ β < x := by
        by_contra hx
        push Not at hx
        nlinarith [hv x, mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]
      rcases hx with hx | hx
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, P.1 / t))
          (by simp) (fun τ hτ hq ↦ ?_)
        simp only [mul_neg, mul_one] at hq
        have e : (1 - P.1 * (x + -τ)) / t = (1 - P.1 * x) / t + τ * (P.1 / t) := by ring
        rcases hq with hq | hq
        · change y + τ * (P.1 / t) = parabola (x + -τ) at hq
          rw [hv, e] at hq
          nlinarith [hv x, mul_nonneg hτ (by linarith : 0 ≤ τ + α + β - 2 * x)]
        · have := (hT _).1 hq
          dsimp only at this
          rw [e] at this
          linarith
      · refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, -(P.1 / t)))
          (by simp) (fun τ hτ hq ↦ ?_)
        simp only [mul_neg, mul_one] at hq
        have e : (1 - P.1 * (x + τ)) / t = (1 - P.1 * x) / t + -(τ * (P.1 / t)) := by ring
        rcases hq with hq | hq
        · change y + -(τ * (P.1 / t)) = parabola (x + τ) at hq
          rw [hv, e] at hq
          nlinarith [hv x, mul_nonneg hτ (by linarith : 0 ≤ τ + 2 * x - α - β)]
        · have := (hT _).1 hq
          dsimp only at this
          rw [e] at this
          linarith
    · -- 放物線より上かつ l より上：上向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
        (fun τ hτ hq ↦ ?_)
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + τ = parabola x at hq
        linarith
      · have := (hT _).1 hq
        dsimp only at this
        linarith

/-- 面積は S = ∫_α^β {-(x - α)(x - β)} dx = (β - α)³/6。 -/
theorem area_eq {t α β : ℝ} {P : ℝ × ℝ} {l : AffineSubspace ℝ (ℝ × ℝ)} (hP : IsP t P)
    (hl : IsTangent P l) (hab : α < β)
    (hαβ : ∀ x, parabola x - (1 - P.1 * x) / t = -((x - α) * (x - β))) :
    area l = (β - α) ^ 3 / 6 := by
  have hf : Continuous fun x : ℝ ↦ (1 - P.1 * x) / t := by fun_prop
  have hg : Continuous parabola := by unfold parabola; fun_prop
  rw [area, region_eq hP hl hab hαβ, NyushiMath.area_between hf.measurable hg.measurable hab.le
    hf.integrableOn_Icc hg.integrableOn_Icc ?_]
  · simp only [hαβ, intervalIntegral.integral_neg, NyushiMath.integral_sub_mul_sub]
    ring
  · intro x hx
    have := hαβ x
    nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]

/-- β - α ≥ 0，(β - α)² ≥ 3 ならば (β - α)³/6 ≥ (√3)³/6 = √3/2。 -/
theorem le_cube_div_six {d : ℝ} (hd : 0 ≤ d) (h : 3 ≤ d ^ 2) :
    Real.sqrt 3 / 2 ≤ d ^ 3 / 6 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have hle : Real.sqrt 3 ≤ d := by nlinarith
  have := pow_le_pow_left₀ h0 hle 3
  nlinarith

/-- S の最小値は √3/2。 -/
theorem main :
    IsLeast {S | ∃ t : ℝ, t ∈ Set.Ioo 0 1 ∧ ∃ P, IsP t P ∧ ∃ l, IsTangent P l ∧ area l = S}
      (Real.sqrt 3 / 2) := by
  constructor
  · -- t = 1/2，P = (√3/2, 1/2) のとき β - α = √3 で S = √3/2。
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hP : IsP (1 / 2) (Real.sqrt 3 / 2, 1 / 2) := by
      refine ⟨?_, rfl, by positivity, by norm_num⟩
      simp only [C, Set.mem_ofPred_eq]
      nlinarith
    refine ⟨1 / 2, by norm_num, _, hP, _, isTangent_mk' hP, ?_⟩
    obtain ⟨α, β, hab, hαβ, hd⟩ := exists_roots hP
    have hsq := sub_sq_eq (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← hd] at hsq
    norm_num at hsq
    rw [area_eq hP (isTangent_mk' hP) hab hαβ]
    have hd' : β - α = Real.sqrt 3 := by
      rw [← hsq, Real.sqrt_sq (sub_nonneg.2 hab.le)]
    rw [hd']
    nlinarith
  · rintro S ⟨t, ht, P, hP, l, hl, rfl⟩
    obtain ⟨α, β, hab, hαβ, hd⟩ := exists_roots hP
    rw [area_eq hP hl hab hαβ]
    apply le_cube_div_six (sub_nonneg.2 hab.le)
    rw [hd, sub_sq_eq ht.1]
    nlinarith [sq_nonneg (1 / t - 2)]

end NyushiMath.Kyoto.Y2026.Humanities.Problem01
