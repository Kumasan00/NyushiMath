module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 早稲田大学 2025年度入試 教育学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem03

open MeasureTheory Real

/-- 点 H(0, 2√2)。 -/
noncomputable def H : ℝ × ℝ := (0, 2 * √2)

/-- 楕円 C: x² + 2y² = 8。 -/
def C : Set (ℝ × ℝ) := {p | p.1 ^ 2 + 2 * p.2 ^ 2 = 8}

/-- 直線 L は点 H から楕円 C へ引いた接線で，C との共有点が P：L は H を通る直線で，C との共有点が
P だけ。 -/
def IsTangentFromH (L : AffineSubspace ℝ (ℝ × ℝ)) (P : ℝ × ℝ) : Prop :=
  Module.finrank ℝ L.direction = 1 ∧ H ∈ L ∧ (L : Set (ℝ × ℝ)) ∩ C = {P}

/-- 問題の設定：L₁，L₂ は H から C へ引いた2つの（相異なる）接線で，C との共有点がそれぞれ P₁，P₂。
P₁ の x 座標は正。 -/
def Setting (L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)) (P₁ P₂ : ℝ × ℝ) : Prop :=
  IsTangentFromH L₁ P₁ ∧ IsTangentFromH L₂ P₂ ∧ L₁ ≠ L₂ ∧ 0 < P₁.1

/-- 直線 L の傾きが m：L はある実数 c について直線 y = mx + c。 -/
def HasSlope (L : AffineSubspace ℝ (ℝ × ℝ)) (m : ℝ) : Prop :=
  ∃ c, (L : Set (ℝ × ℝ)) = {p | p.2 = m * p.1 + c}

/-- 点 p は直線 L の上側にある：p の真下（x 座標が同じで y 座標が小さいところ）に L 上の点がある。 -/
def IsAbove (L : AffineSubspace ℝ (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∃ q ∈ L, q.1 = p.1 ∧ q.2 < p.2

/-- 直線 L と楕円 C で囲まれた部分のうち L の上側にある方：L 上にも C 上にもない点のうち，L と C を
横切らずに行ける範囲（L と C の和集合の補集合の連結成分）が有界で，L の上側にあるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def upperRegion (L : AffineSubspace ℝ (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ (L : Set (ℝ × ℝ)) ∪ C ∧
    Bornology.IsBounded (connectedComponentIn ((L : Set (ℝ × ℝ)) ∪ C)ᶜ p) ∧ IsAbove L p}

/-- 接線の方程式：H から引いた接線 L と C の共有点が P = (p, q) なら，L 上の点は px + 2qy = 8 を
満たす（L 上の別の点 X について，P + t(X - P) が C 上にあるのは t = 0 のときだけだから）。 -/
theorem tangent_eq {L : AffineSubspace ℝ (ℝ × ℝ)} {P X : ℝ × ℝ} (h : IsTangentFromH L P)
    (hX : X ∈ L) : P.1 * X.1 + 2 * P.2 * X.2 = 8 := by
  obtain ⟨-, -, h⟩ := h
  have hP : P ∈ (L : Set (ℝ × ℝ)) ∩ C := h ▸ rfl
  have hPC : P.1 ^ 2 + 2 * P.2 ^ 2 = 8 := hP.2
  obtain ⟨p, q⟩ := P
  obtain ⟨x, y⟩ := X
  dsimp only at *
  set k := p * (x - p) + 2 * q * (y - q) with hk
  suffices k = 0 by linarith
  by_cases hN : (x - p) ^ 2 + 2 * (y - q) ^ 2 = 0
  · have h₁ : x - p = 0 := by nlinarith [sq_nonneg (x - p), sq_nonneg (y - q)]
    have h₂ : y - q = 0 := by nlinarith [sq_nonneg (x - p), sq_nonneg (y - q)]
    rw [hk, h₁, h₂]
    ring
  -- P + t(X - P) は t = -2k/N（N = (x - p)² + 2(y - q)²）のときも C 上にある。
  set N := (x - p) ^ 2 + 2 * (y - q) ^ 2 with hNdef
  set t := -2 * k / N with ht
  have htN : t * N = -2 * k := div_mul_cancel₀ _ hN
  have hmem : (p + t * (x - p), q + t * (y - q)) ∈ (L : Set (ℝ × ℝ)) ∩ C := by
    refine ⟨?_, ?_⟩
    · have he : (p + t * (x - p), q + t * (y - q)) = AffineMap.lineMap (p, q) (x, y) t := by
        ext <;> simp [AffineMap.lineMap_apply, add_comm]
      exact he ▸ AffineMap.lineMap_mem t hP.1 hX
    · change (p + t * (x - p)) ^ 2 + 2 * (q + t * (y - q)) ^ 2 = 8
      linear_combination hPC + 2 * t * hk.symm + t * htN + t ^ 2 * hNdef.symm
  rw [h, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have h₁ : t * (x - p) = 0 := by linarith [hmem.1]
  have h₂ : t * (y - q) = 0 := by linarith [hmem.2]
  have : t * N = 0 := by
    linear_combination (x - p) * h₁ + 2 * (y - q) * h₂ + t * hNdef
  linarith

/-- 接線が H(0, 2√2) を通るので，共有点は (2, √2) か (-2, √2)。 -/
theorem tangent_point {L : AffineSubspace ℝ (ℝ × ℝ)} {P : ℝ × ℝ} (h : IsTangentFromH L P) :
    P = (2, √2) ∨ P = (-2, √2) := by
  have h₀ := tangent_eq h h.2.1
  have hP : P ∈ (L : Set (ℝ × ℝ)) ∩ C := h.2.2 ▸ rfl
  have hPC : P.1 ^ 2 + 2 * P.2 ^ 2 = 8 := hP.2
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  simp only [H, mul_zero, zero_add] at h₀
  have hq : P.2 = √2 := by linear_combination √2 / 8 * h₀ - P.2 / 2 * h2
  have hp : (P.1 - 2) * (P.1 + 2) = 0 := by
    rw [hq, h2] at hPC
    linarith
  rcases mul_eq_zero.1 hp with hp | hp
  · exact .inl (Prod.ext (by dsimp only; linarith) hq)
  · exact .inr (Prod.ext (by dsimp only; linarith) hq)

/-- p ≠ 0 のとき，H と点 (p, √2) を通る直線 L の点がすべて px + 2√2y = 8 を満たすなら，L は
直線 px + 2√2y = 8。 -/
theorem line_eq {L : AffineSubspace ℝ (ℝ × ℝ)} {p : ℝ} (hp : p ≠ 0) (hH : H ∈ L)
    (hP : (p, √2) ∈ L) (hL : ∀ X ∈ L, p * X.1 + 2 * √2 * X.2 = 8) :
    (L : Set (ℝ × ℝ)) = {X | p * X.1 + 2 * √2 * X.2 = 8} := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  refine Set.Subset.antisymm hL fun X (hX : p * X.1 + 2 * √2 * X.2 = 8) ↦ ?_
  have hPL := hL _ hP
  dsimp only at hPL
  have hs : X.1 / p * p = X.1 := div_mul_cancel₀ _ hp
  suffices he : X = AffineMap.lineMap H (p, √2) (X.1 / p) from
    he ▸ AffineMap.lineMap_mem (X.1 / p) hH hP
  ext
  · simp [AffineMap.lineMap_apply, H, hs]
  · simp only [AffineMap.lineMap_apply, H, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub, smul_eq_mul]
    have hX' : X.1 / p * p ^ 2 + 2 * √2 * X.2 = 8 := by linear_combination hX + p * hs
    linear_combination √2 / 4 * hX' - √2 / 4 * (X.1 / p) * hPL -
      (X.2 / 2 - √2 / 2 * (X.1 / p)) * h2

/-- 2つの接線の共有点は P₁(2, √2)，P₂(-2, √2)。 -/
theorem points_eq {L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)} {P₁ P₂ : ℝ × ℝ} (h : Setting L₁ L₂ P₁ P₂) :
    P₁ = (2, √2) ∧ P₂ = (-2, √2) := by
  obtain ⟨h₁, h₂, hne, hpos⟩ := h
  have hP₁ : P₁ = (2, √2) := (tangent_point h₁).resolve_right fun h ↦ by norm_num [h] at hpos
  refine ⟨hP₁, (tangent_point h₂).resolve_left fun hP₂ ↦ hne ?_⟩
  subst hP₁ hP₂
  have m₁ : ((2, √2) : ℝ × ℝ) ∈ (L₁ : Set (ℝ × ℝ)) ∩ C := h₁.2.2 ▸ rfl
  have m₂ : ((2, √2) : ℝ × ℝ) ∈ (L₂ : Set (ℝ × ℝ)) ∩ C := h₂.2.2 ▸ rfl
  exact SetLike.coe_injective <|
    (line_eq two_ne_zero h₁.2.1 m₁.1 fun _ ↦ tangent_eq h₁).trans
      (line_eq two_ne_zero h₂.2.1 m₂.1 fun _ ↦ tangent_eq h₂).symm

/-- p² = 4 のとき，H と点 (p, √2) を通る直線は C と点 (p, √2) だけを共有する
（2つの式から (x - p)² + 2(y - √2)² = 0）。 -/
theorem isTangentFromH_line {p : ℝ} (hp : p ^ 2 = 4) :
    IsTangentFromH line[ℝ, H, (p, √2)] (p, √2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have hp0 : p ≠ 0 := by rintro rfl; norm_num at hp
  have hne : H ≠ (p, √2) := fun h ↦ hp0 (congrArg Prod.fst h).symm
  refine ⟨?_, left_mem_affineSpan_pair .., Set.Subset.antisymm ?_ ?_⟩
  · rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (sub_ne_zero.2 hne)
  · rintro X ⟨hX, hXC : X.1 ^ 2 + 2 * X.2 ^ 2 = 8⟩
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hX
    simp only [AffineMap.lineMap_apply, H, vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.fst_sub] at hXC
    have ht : (t - 1) ^ 2 = 0 := by
      linear_combination hXC / 8 - t ^ 2 / 8 * hp - (2 - t) ^ 2 / 4 * h2
    have : t = 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 ht]
    simp [this]
  · rintro _ rfl
    refine ⟨right_mem_affineSpan_pair .., ?_⟩
    change p ^ 2 + 2 * √2 ^ 2 = 8
    rw [hp, h2]
    norm_num

/-- 設定を満たす2つの接線と共有点は存在する。 -/
theorem exists_setting : ∃ L₁ L₂ P₁ P₂, Setting L₁ L₂ P₁ P₂ := by
  have h₁ := isTangentFromH_line (p := 2) (by norm_num)
  have h₂ := isTangentFromH_line (p := -2) (by norm_num)
  refine ⟨_, _, _, _, h₁, h₂, fun h ↦ ?_, two_pos⟩
  have := h₁.2.2.symm.trans (h ▸ h₂.2.2)
  have := congrArg Prod.fst (Set.singleton_injective this)
  norm_num at this

/-- (1) L₁ の傾きは -1/√2，L₂ の傾きは 1/√2。 -/
theorem part1 {L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)} {P₁ P₂ : ℝ × ℝ} (h : Setting L₁ L₂ P₁ P₂) :
    HasSlope L₁ (-(1 / √2)) ∧ HasSlope L₂ (1 / √2) := by
  obtain ⟨rfl, rfl⟩ := points_eq h
  obtain ⟨h₁, h₂, -, -⟩ := h
  have m₁ : ((2, √2) : ℝ × ℝ) ∈ (L₁ : Set (ℝ × ℝ)) ∩ C := h₁.2.2 ▸ rfl
  have m₂ : ((-2, √2) : ℝ × ℝ) ∈ (L₂ : Set (ℝ × ℝ)) ∩ C := h₂.2.2 ▸ rfl
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : √2 ≠ 0 := by positivity
  have hi : √2 * (1 / √2) = 1 := mul_one_div_cancel h0
  refine ⟨⟨2 * √2, ?_⟩, ⟨2 * √2, ?_⟩⟩
  · rw [line_eq two_ne_zero h₁.2.1 m₁.1 fun _ ↦ tangent_eq h₁]
    ext X
    refine ⟨fun hX : 2 * X.1 + 2 * √2 * X.2 = 8 ↦ ?_,
      fun hX : X.2 = -(1 / √2) * X.1 + 2 * √2 ↦ ?_⟩
    · refine mul_left_cancel₀ h0 (?_ : √2 * X.2 = √2 * (-(1 / √2) * X.1 + 2 * √2))
      linear_combination hX / 2 + X.1 * hi - 2 * h2
    · change 2 * X.1 + 2 * √2 * X.2 = 8
      linear_combination 2 * √2 * hX - 2 * X.1 * hi + 4 * h2
  · rw [line_eq (by norm_num : (-2 : ℝ) ≠ 0) h₂.2.1 m₂.1 fun _ ↦ tangent_eq h₂]
    ext X
    refine ⟨fun hX : -2 * X.1 + 2 * √2 * X.2 = 8 ↦ ?_,
      fun hX : X.2 = 1 / √2 * X.1 + 2 * √2 ↦ ?_⟩
    · refine mul_left_cancel₀ h0 (?_ : √2 * X.2 = √2 * (1 / √2 * X.1 + 2 * √2))
      linear_combination hX / 2 - X.1 * hi - 2 * h2
    · change -2 * X.1 + 2 * √2 * X.2 = 8
      linear_combination 2 * √2 * hX + 2 * X.1 * hi + 4 * h2

/-- 直線 L₃ の方程式は y = √2。 -/
theorem mem_line_iff (X : ℝ × ℝ) : X ∈ line[ℝ, ((2, √2) : ℝ × ℝ), (-2, √2)] ↔ X.2 = √2 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply]
  · intro h
    refine ⟨(2 - X.1) / 4, Prod.ext ?_ ?_⟩
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sub, smul_eq_mul]
      ring
    · simp [AffineMap.lineMap_apply, h]

/-- 楕円 C の上半分 y = √(8 - x²)/√2 について，y > 0，x² ≤ 8 のとき y がこれより小さい（以下である）
ことは x² + 2y² < 8（≤ 8）と同値。 -/
theorem lt_arc_iff {x y : ℝ} (hy : 0 < y) :
    (y < √(8 - x ^ 2) / √2 ↔ x ^ 2 + 2 * y ^ 2 < 8) ∧
      (y ≤ √(8 - x ^ 2) / √2 ↔ x ^ 2 + 2 * y ^ 2 ≤ 8) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  rw [lt_div_iff₀ h0, le_div_iff₀ h0, lt_sqrt (by positivity), le_sqrt' (by positivity),
    mul_pow, h2]
  constructor <;> constructor <;> intro h <;> linarith

/-- L₃ と C で囲まれた部分のうち L₃ の上側にある方は，-2 ≤ x ≤ 2，√2 ≤ y ≤ √(8 - x²)/√2 の表す
図形。 -/
theorem upperRegion_eq : upperRegion line[ℝ, ((2, √2) : ℝ × ℝ), (-2, √2)] =
    {p | p.1 ∈ Set.Icc (-2) 2 ∧ p.2 ∈ Set.Icc √2 (√(8 - p.1 ^ 2) / √2)} := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  have hu : ContinuousOn (fun _ : ℝ ↦ √2) (Set.Icc (-2) 2) := continuousOn_const
  have hv : ContinuousOn (fun x : ℝ ↦ √(8 - x ^ 2) / √2) (Set.Icc (-2) 2) := by fun_prop
  have huv : ∀ x ∈ Set.Ioo (-2 : ℝ) 2, √2 < √(8 - x ^ 2) / √2 := fun x hx ↦ by
    rw [(lt_arc_iff h0).1, h2]
    nlinarith [hx.1, hx.2]
  rw [← NyushiMath.closure_regionBetween hu hv (by norm_num) huv, upperRegion]
  congr 1
  set S := (line[ℝ, ((2, √2) : ℝ × ℝ), (-2, √2)] : Set (ℝ × ℝ)) ∪ C with hSdef
  have hS (q : ℝ × ℝ) : q ∈ S ↔ q.2 = √2 ∨ q.1 ^ 2 + 2 * q.2 ^ 2 = 8 :=
    or_congr (mem_line_iff q) Iff.rfl
  -- 2曲線の間の点は，y > √2 かつ x² + 2y² < 8 の点。
  have hR (q : ℝ × ℝ) : q ∈ regionBetween (fun _ ↦ √2) (fun x ↦ √(8 - x ^ 2) / √2)
      (Set.Ioo (-2) 2) ↔ √2 < q.2 ∧ q.1 ^ 2 + 2 * q.2 ^ 2 < 8 := by
    constructor
    · rintro ⟨-, h₁, h₂⟩
      exact ⟨h₁, (lt_arc_iff (h0.trans h₁)).1.1 h₂⟩
    · rintro ⟨h₁, h₂⟩
      have : 2 < q.2 ^ 2 := by nlinarith
      exact ⟨abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith) zero_le_two), h₁,
        (lt_arc_iff (h0.trans h₁)).1.2 h₂⟩
  ext p
  rw [hR]
  constructor
  · rintro ⟨hpS, hb, q, hq, hq₁, hq₂⟩
    rw [mem_line_iff] at hq
    rw [hq] at hq₂
    refine ⟨hq₂, lt_of_not_ge fun hge ↦ ?_⟩
    -- 楕円の外にあれば，真上へいくらでも遠くへ行ける。
    have hgt : 8 < p.1 ^ 2 + 2 * p.2 ^ 2 :=
      lt_of_le_of_ne hge fun h ↦ hpS ((hS p).2 (.inr h.symm))
    refine NyushiMath.not_isBounded_connectedComponentIn_of_above (fun r hr hr₁ ↦ ?_) hb
    rcases (hS r).1 hr with hr | hr
    · rwa [hr]
    · rw [hr₁] at hr
      exact lt_of_pow_lt_pow_left₀ 2 (h0.trans hq₂).le (by linarith)
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun h ↦ ((hS p).1 h).elim h₁.ne' h₂.ne, ?_, (p.1, √2), (mem_line_iff _).2 rfl, rfl, h₁⟩
    rw [NyushiMath.connectedComponentIn_eq_regionBetween hu hv huv ?_ ?_ ((hR p).2 ⟨h₁, h₂⟩)]
    · exact NyushiMath.isBounded_regionBetween hu hv
    · intro q hq hqS
      obtain ⟨h₁, h₂⟩ := (hR q).1 hq
      exact ((hS q).1 hqS).elim h₁.ne' h₂.ne
    · intro q _ hq₂ hqS
      have hq0 : 0 < q.2 := h0.trans_le hq₂.1
      exact (hR q).2 ⟨lt_of_le_of_ne hq₂.1 fun h ↦ hqS ((hS q).2 (.inl h.symm)),
        lt_of_le_of_ne ((lt_arc_iff hq0).2.1 hq₂.2) fun h ↦ hqS ((hS q).2 (.inr h))⟩

/-- ∫_{-2}^{2} √(8 - x²) dx = 2π + 4（x = 2√2 sin θ と置換する）。 -/
theorem integral_arc : ∫ x in (-2 : ℝ)..2, √(8 - x ^ 2) = 2 * π + 4 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h := NyushiMath.integral_sqrt_sq_sub_sq (r := 2 * √2) (θ := π / 4) (by positivity)
    ⟨by positivity, by linarith [pi_pos]⟩
  have hr : (2 * √2) ^ 2 = 8 := by linear_combination 4 * h2
  have he : 2 * √2 * (√2 / 2) = 2 := by linear_combination h2
  rw [sin_pi_div_four, cos_pi_div_four, hr, he] at h
  rw [h]
  linear_combination 2 * h2

/-- (2) 2点 P₁，P₂ を通る直線 L₃ と楕円 C で囲まれた2つの部分のうち，L₃ の上側にある方の面積は
√2π - 2√2。 -/
theorem part2 {L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)} {P₁ P₂ : ℝ × ℝ} (h : Setting L₁ L₂ P₁ P₂) :
    (volume (upperRegion line[ℝ, P₁, P₂])).toReal = √2 * π - 2 * √2 := by
  obtain ⟨rfl, rfl⟩ := points_eq h
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  have hc : Continuous fun x : ℝ ↦ √(8 - x ^ 2) / √2 := by fun_prop
  rw [upperRegion_eq, NyushiMath.area_between (f := fun _ ↦ √2)
    (g := fun x ↦ √(8 - x ^ 2) / √2) (by norm_num) continuous_const.integrableOn_Icc
    hc.integrableOn_Icc fun x hx ↦ ?_]
  · rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (by simp),
      intervalIntegral.integral_div, integral_arc, intervalIntegral.integral_const, smul_eq_mul]
    have hd : (2 * π + 4) / √2 = √2 * π + 2 * √2 := by
      rw [div_eq_iff h0.ne']
      linear_combination -(π + 2) * h2
    rw [hd]
    ring
  · rw [(lt_arc_iff h0).2, h2]
    nlinarith [hx.1, hx.2]

/-! ### (1) の別解（判別式） -/

namespace Alt.Discriminant

/-- H から引いた接線は，ある傾き m の直線 y = mx + 2√2（y 軸は C と2点を共有するので接線でない）。 -/
theorem exists_slope {L : AffineSubspace ℝ (ℝ × ℝ)} {P : ℝ × ℝ} (h : IsTangentFromH L P) :
    ∃ m, (L : Set (ℝ × ℝ)) = {p | p.2 = m * p.1 + 2 * √2} := by
  obtain ⟨hdim, hH, h⟩ := h
  have hP : P ∈ (L : Set (ℝ × ℝ)) ∩ C := h ▸ rfl
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : √2 ≠ 0 := by positivity
  have hv : P - H ∈ L.direction := AffineSubspace.vsub_mem_direction hP.1 hH
  have hPC : P.1 ^ 2 + 2 * P.2 ^ 2 = 8 := hP.2
  have hne : P - H ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    simp only [H] at hPC
    nlinarith
  -- L の点は H + c(P - H) と表せる。
  have hL (X : ℝ × ℝ) : X ∈ L ↔ ∃ c : ℝ, c • (P - H) = X - H := by
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hH]
    refine ⟨fun hX ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨P - H, hv⟩ : L.direction)
        (by simpa [Subtype.ext_iff] using hne)).1 hdim ⟨X - H, hX⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · rw [vsub_eq_sub, ← hc]
      exact L.direction.smul_mem c hv
  have hx : P.1 ≠ 0 := by
    intro hx
    have hy : P.2 - 2 * √2 ≠ 0 := fun hy ↦ hne (Prod.ext (by simp [H, hx]) (by simpa [H] using hy))
    have key (y : ℝ) (hy' : y ^ 2 = 4) : ((0, y) : ℝ × ℝ) = P := by
      have : ((0, y) : ℝ × ℝ) ∈ (L : Set (ℝ × ℝ)) ∩ C := by
        refine ⟨(hL _).2 ⟨(y - 2 * √2) / (P.2 - 2 * √2), Prod.ext (by simp [H, hx]) ?_⟩, ?_⟩
        · simpa [H] using div_mul_cancel₀ _ hy
        · change (0 : ℝ) ^ 2 + 2 * y ^ 2 = 8
          linarith
      rwa [h] at this
    have := congrArg Prod.snd ((key 2 (by norm_num)).trans (key (-2) (by norm_num)).symm)
    norm_num at this
  have hm := div_mul_cancel₀ (P.2 - 2 * √2) hx
  refine ⟨(P.2 - 2 * √2) / P.1, Set.ext fun X ↦ (hL X).trans ⟨?_, fun hX ↦ ?_⟩⟩
  · rintro ⟨c, hc⟩
    have e₁ : c * P.1 = X.1 := by simpa [H] using congrArg Prod.fst hc
    have e₂ : c * (P.2 - 2 * √2) = X.2 - 2 * √2 := by simpa [H] using congrArg Prod.snd hc
    change X.2 = _
    linear_combination -e₂ + (P.2 - 2 * √2) / P.1 * e₁ - c * hm
  · change X.2 = (P.2 - 2 * √2) / P.1 * X.1 + 2 * √2 at hX
    have hs := div_mul_cancel₀ X.1 hx
    refine ⟨X.1 / P.1, Prod.ext (by simpa [H] using hs) ?_⟩
    simp only [H, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    linear_combination -hX + (P.2 - 2 * √2) / P.1 * hs - X.1 / P.1 * hm

/-- 直線 y = mx + 2√2 が C と1点 P だけを共有するとき，x の2次方程式
(1 + 2m²)x² + 8√2mx + 8 = 0 の判別式が 0 なので m² = 1/2。重解は x = -2√2m。 -/
theorem slope_sq {L : AffineSubspace ℝ (ℝ × ℝ)} {P : ℝ × ℝ} {m : ℝ} (h : IsTangentFromH L P)
    (hm : (L : Set (ℝ × ℝ)) = {p | p.2 = m * p.1 + 2 * √2}) :
    2 * m ^ 2 = 1 ∧ P.1 = -2 * √2 * m := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have hroot (x : ℝ) : (1 + 2 * m ^ 2) * (x * x) + 8 * √2 * m * x + 8 = 0 ↔ x = P.1 := by
    have hiff : (1 + 2 * m ^ 2) * (x * x) + 8 * √2 * m * x + 8 = 0 ↔
        (x, m * x + 2 * √2) ∈ (L : Set (ℝ × ℝ)) ∩ C := by
      rw [hm]
      refine ⟨fun hx ↦ ⟨rfl, ?_⟩, fun ⟨_, hx⟩ ↦ ?_⟩
      · change x ^ 2 + 2 * (m * x + 2 * √2) ^ 2 = 8
        linear_combination hx + 8 * h2
      · change x ^ 2 + 2 * (m * x + 2 * √2) ^ 2 = 8 at hx
        linear_combination hx - 8 * h2
    have hP : P ∈ (L : Set (ℝ × ℝ)) ∩ C := h.2.2 ▸ rfl
    rw [hm] at hP
    have hP₂ : P.2 = m * P.1 + 2 * √2 := hP.1
    rw [hiff, h.2.2, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ congrArg Prod.fst hx, fun hx ↦ Prod.ext hx (by rw [hP₂, hx])⟩
  have hd := discrim_eq_zero_of_existsUnique (by positivity)
    ⟨P.1, (hroot P.1).2 rfl, fun x hx ↦ (hroot x).1 hx⟩
  have hm2 : 2 * m ^ 2 = 1 := by
    rw [discrim] at hd
    linear_combination hd / 32 - 2 * m ^ 2 * h2
  have hP := (hroot P.1).2 rfl
  rw [hm2] at hP
  have : (P.1 + 2 * √2 * m) ^ 2 = 0 := by
    linear_combination hP / 2 + 4 * m ^ 2 * h2 + 4 * hm2
  exact ⟨hm2, by linarith [pow_eq_zero_iff two_ne_zero |>.1 this]⟩

/-- (1) 別解（判別式）：L₁ の傾きは -1/√2，L₂ の傾きは 1/√2。 -/
theorem part1 {L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)} {P₁ P₂ : ℝ × ℝ} (h : Setting L₁ L₂ P₁ P₂) :
    HasSlope L₁ (-(1 / √2)) ∧ HasSlope L₂ (1 / √2) := by
  obtain ⟨h₁, h₂, hne, hpos⟩ := h
  obtain ⟨m₁, hL₁⟩ := exists_slope h₁
  obtain ⟨m₂, hL₂⟩ := exists_slope h₂
  obtain ⟨hm₁, hx₁⟩ := slope_sq h₁ hL₁
  obtain ⟨hm₂, -⟩ := slope_sq h₂ hL₂
  have h0 : 0 < √2 := by positivity
  have hi : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, sq_sqrt zero_le_two]
  have hi0 : 0 < 1 / √2 := by positivity
  -- P₁ の x 座標 -2√2m₁ が正なので m₁ < 0。
  have hneg : m₁ < 0 := by
    rw [hx₁] at hpos
    by_contra! hge
    nlinarith [mul_nonneg h0.le hge]
  have e₁ : m₁ = -(1 / √2) :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : m₁ ^ 2 = (1 / √2) ^ 2)).resolve_left
      fun h ↦ by linarith
  have e₂ : m₂ = 1 / √2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : m₂ ^ 2 = (1 / √2) ^ 2)).resolve_right
      fun h ↦ hne (SetLike.coe_injective (by rw [hL₁, hL₂, e₁, h]))
  exact ⟨⟨_, e₁ ▸ hL₁⟩, ⟨_, e₂ ▸ hL₂⟩⟩

end Alt.Discriminant

/-! ### (2) の別解（円への拡大） -/

namespace Alt.Scaling

/-- 円 x² + y² = 8 の y ≥ 2 の部分（弓形）。 -/
def segment : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 8 ∧ 2 ≤ p.2}

/-- 図形を y 軸方向に √2 倍すると，L₃ と C で囲まれた部分のうち L₃ の上側にある方は，
円 x² + y² = 8 と直線 y = 2 で囲まれた弓形に移る。 -/
theorem upperRegion_eq_preimage : upperRegion line[ℝ, ((2, √2) : ℝ × ℝ), (-2, √2)] =
    LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (√2 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ⁻¹' segment := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  rw [upperRegion_eq]
  ext p
  have e₁ : √2 ≤ p.2 ↔ 2 ≤ √2 * p.2 := by
    rw [← mul_le_mul_iff_right₀ h0, ← sq, h2]
  change (_ ∧ √2 ≤ p.2 ∧ _) ↔ p.1 ^ 2 + (√2 * p.2) ^ 2 ≤ 8 ∧ 2 ≤ √2 * p.2
  rw [← e₁, mul_pow, h2]
  constructor
  · rintro ⟨-, h₁, h₂⟩
    exact ⟨(lt_arc_iff (h0.trans_le h₁)).2.1 h₂, h₁⟩
  · rintro ⟨h₂, h₁⟩
    have : 2 ≤ p.2 ^ 2 := by nlinarith
    exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by linarith) zero_le_two), h₁,
      (lt_arc_iff (h0.trans_le h₁)).2.2 h₂⟩

/-- 弓形の面積は，中心角 π/2 の扇形の面積 2π から，O，(2, 2)，(-2, 2) を頂点とする直角二等辺三角形
（|x| ≤ y ≤ 2）の面積 4 を引いて 2π - 4。 -/
theorem volume_segment : (volume segment).toReal = 2 * π - 4 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  set T : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 2 ∧ p.1 ∈ Set.Icc (-p.2) p.2} with hTdef
  have hT : (volume T).toReal = 4 := by
    rw [NyushiMath.area_between_y (f := fun y ↦ -y) (g := fun y ↦ y) zero_le_two
      continuous_neg.integrableOn_Icc continuous_id.integrableOn_Icc
      fun y hy ↦ by linarith [hy.1]]
    simp only [sub_neg_eq_add, ← two_mul]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hbd {A : Set (ℝ × ℝ)} (hA : ∀ p ∈ A, p.1 ^ 2 + p.2 ^ 2 ≤ 8) : Bornology.IsBounded A := by
    refine (Metric.isBounded_Icc ((-3, -3) : ℝ × ℝ) (3, 3)).subset fun p hp ↦ ?_
    have := hA p hp
    exact ⟨⟨by dsimp only; nlinarith [sq_nonneg p.2], by dsimp only; nlinarith [sq_nonneg p.1]⟩,
      ⟨by dsimp only; nlinarith [sq_nonneg p.2], by dsimp only; nlinarith [sq_nonneg p.1]⟩⟩
  have hTC : IsCompact T := Metric.isCompact_of_isClosed_isBounded
    (by
      simp only [hTdef, Set.mem_Icc, Set.ofPred_and]
      exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))))
    (hbd fun p ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ by nlinarith)
  have hKC : IsCompact segment := Metric.isCompact_of_isClosed_isBounded
    (by
      simp only [segment, Set.ofPred_and]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
    (hbd fun p hp ↦ hp.1)
  -- 弓形と三角形を合わせると扇形になる。
  have hsec := NyushiMath.volume_disk_inter_halfPlanes (0, 0) (r := 2 * √2) (α := π / 4)
    (β := 3 * π / 4) (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
  have hun : segment ∪ T = {p : ℝ × ℝ | (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 ≤ (2 * √2) ^ 2 ∧
      0 ≤ (p.2 - 0) * cos (π / 4) - (p.1 - 0) * sin (π / 4) ∧
      0 ≤ (p.1 - 0) * sin (3 * π / 4) - (p.2 - 0) * cos (3 * π / 4)} := by
    have hang : 3 * π / 4 = π - π / 4 := by ring
    ext ⟨x, y⟩
    rw [hang, sin_pi_sub, cos_pi_sub, sin_pi_div_four, cos_pi_div_four]
    have e₁ : 0 ≤ y * (√2 / 2) - x * (√2 / 2) ↔ x ≤ y := by
      rw [show y * (√2 / 2) - x * (√2 / 2) = (√2 / 2) * (y - x) by ring,
        mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
    have e₂ : 0 ≤ x * (√2 / 2) - y * -(√2 / 2) ↔ -y ≤ x := by
      rw [show x * (√2 / 2) - y * -(√2 / 2) = (√2 / 2) * (x - -y) by ring,
        mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
    have e₃ : (2 * √2) ^ 2 = 8 := by linear_combination 4 * h2
    simp only [segment, hTdef, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, sub_zero, e₁, e₂, e₃]
    constructor
    · rintro (⟨h₁, h₂⟩ | ⟨⟨h₁, h₂⟩, h₃, h₄⟩)
      · have := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith : x ^ 2 ≤ 2 ^ 2) zero_le_two)
        exact ⟨h₁, by linarith, by linarith⟩
      · exact ⟨by nlinarith, h₄, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      rcases le_total 2 y with hy | hy
      · exact .inl ⟨h₁, hy⟩
      · exact .inr ⟨⟨by linarith, hy⟩, h₃, h₂⟩
  have hadd := NyushiMath.volume_union_of_inter_subset_graph hKC hTC (g := fun _ ↦ 2)
    measurable_const MeasurableSet.univ
    fun p hp ↦ ⟨Set.mem_univ _, le_antisymm hp.2.1.2 hp.1.2⟩
  rw [hT, hun, hsec, ENNReal.toReal_ofReal (by nlinarith [pi_pos])] at hadd
  linear_combination -hadd + π * h2

/-- (2) 別解（円への拡大）：2点 P₁，P₂ を通る直線 L₃ と楕円 C で囲まれた2つの部分のうち，L₃ の
上側にある方の面積は √2π - 2√2。 -/
theorem part2 {L₁ L₂ : AffineSubspace ℝ (ℝ × ℝ)} {P₁ P₂ : ℝ × ℝ} (h : Setting L₁ L₂ P₁ P₂) :
    (volume (upperRegion line[ℝ, P₁, P₂])).toReal = √2 * π - 2 * √2 := by
  obtain ⟨rfl, rfl⟩ := points_eq h
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have h0 : 0 < √2 := by positivity
  have hdet : LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (√2 • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) = √2 := by
    simp [LinearMap.det_prodMap]
  -- もとの図形の面積は弓形の面積の 1/√2 倍。
  rw [upperRegion_eq_preimage, Measure.addHaar_preimage_linearMap _ (by rw [hdet]; exact h0.ne'),
    hdet, ENNReal.toReal_mul, volume_segment, abs_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div, div_eq_iff h0.ne']
  linear_combination -(π - 2) * h2

end Alt.Scaling

end NyushiMath.Waseda.Y2025.Education.Problem03
