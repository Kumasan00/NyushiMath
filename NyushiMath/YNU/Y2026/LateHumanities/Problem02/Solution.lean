module

public import Mathlib
public import NyushiMath.YNU.Y2026.Common.OctahedronVectors.Solution
import NyushiMath.Lib.Vector

/-!
# 横浜国立大学 2026年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem02/README.md)

(2) は後期 理系 第3問 (1) と共通。設定と証明は `NyushiMath.YNU.Y2026.Common.OctahedronVectors` にある。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem02

open NyushiMath.YNU.Y2026.Common.OctahedronVectors

/-- 点 P は辺 BC を p : (1 - p) に内分する点。 -/
noncomputable def P (B C : Space) (p : ℝ) : Space := AffineMap.lineMap B C p

/-- 点 Q は辺 AD を 1 : 2 に内分する点。 -/
noncomputable def Q (A D : Space) : Space := AffineMap.lineMap A D (1 / 3 : ℝ)

/-- 点 O，P，Q を通る平面 α。 -/
noncomputable def alpha (O A B C D : Space) (p : ℝ) : AffineSubspace ℝ Space :=
  affineSpan ℝ {O, P B C p, Q A D}

/-- R は平面 α と辺 AE の交点。 -/
def IsR (O A B C D E : Space) (p : ℝ) (R : Space) : Prop :=
  R ∈ alpha O A B C D p ∧ R ∈ segment ℝ A E

/-- S は平面 α と辺 BE の交点。 -/
def IsS (O A B C D E : Space) (p : ℝ) (S : Space) : Prop :=
  S ∈ alpha O A B C D p ∧ S ∈ segment ℝ B E

/-- (5) の対象：正八面体を固定して p が 0 < p < 2/3 を動くときの |ES→| - |ER→| の値全体
（(3) の答えを代入）。 -/
def values (O A B C D E : Space) : Set ℝ :=
  {x | ∃ p ∈ Set.Ioo (0 : ℝ) (2 / 3), ∃ R S, IsR O A B C D E p R ∧ IsS O A B C D E p S ∧
    ‖S - E‖ - ‖R - E‖ = x}

/-- (5) の対象：正八面体を固定したとき，0 < p < 2/3 で，p のときの |ES→| - |ER→| が最小となる
（(3) の答えを代入）。 -/
def IsMinimizer (O A B C D E : Space) (p : ℝ) : Prop :=
  p ∈ Set.Ioo 0 (2 / 3) ∧ ∃ R S, IsR O A B C D E p R ∧ IsS O A B C D E p S ∧
    IsLeast (values O A B C D E) (‖S - E‖ - ‖R - E‖)

/-! ### 平面 α 上の点の表し方 -/

/-- OP→ = (1 - p)b→ + p c→（P は辺 BC を p : (1 - p) に内分する）。 -/
theorem vec_OP (O B C : Space) (p : ℝ) :
    P B C p - O = (1 - p) • (B - O) + p • (C - O) := by
  rw [P, AffineMap.lineMap_apply_module]
  module

/-- OQ→ = (2/3)a→ + (1/3)OD→ = a→ - (1/3)b→ + (1/3)c→（Q は辺 AD を 1 : 2 に内分する）。 -/
theorem vec_OQ {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    Q A D - O = (A - O) - (1 / 3 : ℝ) • (B - O) + (1 / 3 : ℝ) • (C - O) := by
  have hD := vec_OD h
  rw [Q, AffineMap.lineMap_apply_module]
  linear_combination (norm := module) (1 / 3 : ℝ) • hD

/-- 点 X が平面 α 上にあるのは，OX→ = λ OP→ + μ OQ→ と表されるとき。 -/
theorem mem_alpha_iff {O A B C D X : Space} {p : ℝ} :
    X ∈ alpha O A B C D p ↔ ∃ l m : ℝ, X - O = l • (P B C p - O) + m • (Q A D - O) := by
  constructor
  · intro hX
    rw [alpha, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (mem_affineSpan ℝ (by simp : O ∈ ({O, P B C p, Q A D} : Set Space))),
      direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (p := O) (by simp),
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, vsub_self,
      Submodule.span_insert_zero, Submodule.mem_span_pair] at hX
    simp only [vsub_eq_sub] at hX
    obtain ⟨l, m, hlm⟩ := hX
    exact ⟨l, m, hlm.symm⟩
  · rintro ⟨l, m, hlm⟩
    refine NyushiMath.mem_affineSpan_of_vsub_eq (O := O) (a := 1 - l - m) (b := l) (c := m)
      (by ring) ?_
    simp only [vsub_eq_sub, sub_self, smul_zero, zero_add]
    exact hlm

/-- R が辺 AE 上にあれば，AE→ = OC→ より OR→ = a→ + k c→ と表される。 -/
theorem vec_OR_of_mem_segment {O A B C D E R : Space} (h : IsRegularOctahedron O A B C D E)
    (hR : R ∈ segment ℝ A E) : ∃ k : ℝ, R - O = (A - O) + k • (C - O) := by
  rw [segment_eq_image_lineMap] at hR
  obtain ⟨k, -, rfl⟩ := hR
  have hAE := vec_AE h
  refine ⟨k, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  linear_combination (norm := module) k • hAE

/-- S が辺 BE 上にあれば，BE→ = OE→ - OB→ = a→ - b→ + c→ より OS→ = b→ + l(a→ - b→ + c→) と
表される。 -/
theorem vec_OS_of_mem_segment {O A B C D E S : Space} (h : IsRegularOctahedron O A B C D E)
    (hS : S ∈ segment ℝ B E) :
    ∃ l : ℝ, S - O = (B - O) + l • ((A - O) - (B - O) + (C - O)) := by
  rw [segment_eq_image_lineMap] at hS
  obtain ⟨l, -, rfl⟩ := hS
  have hE := vec_OE h
  refine ⟨l, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  linear_combination (norm := module) l • hE

/-- 0 < p < 1 のとき，3 点 O，P，Q は同一直線上になく，α は平面である。 -/
theorem affineIndependent_OPQ {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E)
    {p : ℝ} (_hp : p ∈ Set.Ioo 0 1) : AffineIndependent ℝ ![O, P B C p, Q A D] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw O,
    Finset.weightedVSubOfPoint_apply] at hs
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, vsub_eq_sub, sub_self, smul_zero,
    zero_add] at hs hw
  rw [vec_OP, vec_OQ h] at hs
  -- s OP→ + t OQ→ = 0 の a→，b→，c→ の係数を比べる
  obtain ⟨h₁, h₂, h₃⟩ := coeff_eq_zero h (u := w 2) (v := w 1 * (1 - p) - w 2 / 3)
    (w := w 1 * p + w 2 / 3) (by linear_combination (norm := module) hs)
  have hw1 : w 1 = 0 := by linear_combination h₂ + h₃
  fin_cases i
  · simp only [Fin.zero_eta]
    linear_combination hw - hw1 - h₁
  · exact hw1
  · exact h₁

/-- 0 < p < 2/3 のとき，平面 α は辺 AE，BE と交わる（交点 R，S が存在する）。 -/
theorem exists_isR_isS {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 (2 / 3)) :
    (∃ R, IsR O A B C D E p R) ∧ ∃ S, IsS O A B C D E p S := by
  obtain ⟨hp0, hp1⟩ := hp
  have h3p : 1 < 3 * (1 - p) := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 / (3 * (1 - p)) := ⟨_, rfl⟩
  have hk1 : k * (1 - p) = 1 / 3 := by
    rw [hk]
    field_simp
  have hk2 : k * p + 1 / 3 = k := by linear_combination -hk1
  have hAE := vec_AE h
  have hE := vec_OE h
  refine ⟨⟨AffineMap.lineMap A E k, ?_, ?_⟩, ⟨AffineMap.lineMap B E (3 * p / 2), ?_, ?_⟩⟩
  · -- OR→ = a→ + k c→ = k OP→ + OQ→
    rw [mem_alpha_iff]
    refine ⟨k, 1, ?_⟩
    rw [AffineMap.lineMap_apply_module, vec_OP, vec_OQ h]
    linear_combination (norm := module) k • hAE - hk1 • (B - O) - hk2 • (C - O)
  · -- 0 < k < 1
    rw [segment_eq_image_lineMap]
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rw [hk]
      exact (div_pos one_pos (by linarith)).le
    · rw [hk, div_le_one (by linarith)]
      linarith
  · -- OS→ = (3p/2)a→ + (1 - 3p/2)b→ + (3p/2)c→ = OP→ + (3p/2)OQ→
    rw [mem_alpha_iff]
    refine ⟨1, 3 * p / 2, ?_⟩
    rw [AffineMap.lineMap_apply_module, vec_OP, vec_OQ h]
    linear_combination (norm := module) (3 * p / 2) • hE
  · -- 0 < 3p/2 < 1
    rw [segment_eq_image_lineMap]
    exact ⟨3 * p / 2, ⟨by linarith, by linarith⟩, rfl⟩

/-- (1) OD→ = a→ - b→ + c→（a→ = OA→，b→ = OB→，c→ = OC→）。 -/
theorem part1 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    D - O = (A - O) - (B - O) + (C - O) :=
  vec_OD h

/-- (2) OE→ = u a→ + v b→ + w c→ と表すとき，(u, v, w) = (1, 0, 1)。 -/
theorem part2 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) (u v w : ℝ) :
    E - O = u • (A - O) + v • (B - O) + w • (C - O) ↔ (u, v, w) = (1, 0, 1) :=
  Common.OctahedronVectors.part1 h u v w

/-- (3) 0 < p < 1 のとき，平面 α が E を通るのは p = 2/3 のとき。 -/
theorem part3 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (_hp : p ∈ Set.Ioo 0 1) : E ∈ alpha O A B C D p ↔ p = 2 / 3 := by
  rw [mem_alpha_iff]
  constructor
  · -- OE→ = a→ + c→ = λ OP→ + μ OQ→ の係数を比べる
    rintro ⟨l, m, hE⟩
    rw [vec_OE h, vec_OP, vec_OQ h] at hE
    obtain ⟨h₁, h₂, h₃⟩ := coeff_eq h (u := 1) (v := 0) (w := 1) (u' := m)
      (v' := l * (1 - p) - m / 3) (w' := l * p + m / 3)
      (by linear_combination (norm := module) hE)
    -- μ = 1，λ(1 - p) - 1/3 = 0，λp + 1/3 = 1 より λ = 1，p = 2/3
    have hl : l = 1 := by linear_combination -h₂ - h₃
    linear_combination -h₃ + h₁ / 3 - p * hl
  · -- p = 2/3 のとき OE→ = OP→ + OQ→
    rintro rfl
    refine ⟨1, 1, ?_⟩
    rw [vec_OE h, vec_OP, vec_OQ h]
    module

/-- (4) の OR→：OR→ = a→ + k c→ = λ OP→ + μ OQ→ の係数を比べて μ = 1，λ(1 - p) = 1/3，
k = λp + 1/3 = 1/(3(1 - p))。 -/
theorem vec_OR {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ} (hp : p < 1)
    {R : Space} (hR : IsR O A B C D E p R) :
    R - O = (A - O) + (1 / (3 * (1 - p))) • (C - O) := by
  obtain ⟨hRα, hRAE⟩ := hR
  obtain ⟨k, hk⟩ := vec_OR_of_mem_segment h hRAE
  obtain ⟨l, m, hlm⟩ := mem_alpha_iff.1 hRα
  rw [hk, vec_OP, vec_OQ h] at hlm
  obtain ⟨h₁, h₂, h₃⟩ := coeff_eq h (u := 1) (v := 0) (w := k) (u' := m)
    (v' := l * (1 - p) - m / 3) (w' := l * p + m / 3)
    (by linear_combination (norm := module) hlm)
  have h1p : 3 * (1 - p) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have hk' : k = 1 / (3 * (1 - p)) := by
    rw [eq_div_iff h1p]
    linear_combination 3 * (1 - p) * h₃ - 3 * p * h₂ - h₁
  rw [hk, hk']

/-- (4) の OS→：OS→ = b→ + l(a→ - b→ + c→) = λ OP→ + μ OQ→ の係数を比べて μ = l，
λ(1 - p) - l/3 = 1 - l，λp + l/3 = l。辺々加えて λ = 1，よって l = 3p/2。 -/
theorem vec_OS {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    {S : Space} (hS : IsS O A B C D E p S) :
    S - O = (3 * p / 2) • (A - O) + (1 - 3 * p / 2) • (B - O) + (3 * p / 2) • (C - O) := by
  obtain ⟨hSα, hSBE⟩ := hS
  obtain ⟨t, ht⟩ := vec_OS_of_mem_segment h hSBE
  obtain ⟨l, m, hlm⟩ := mem_alpha_iff.1 hSα
  rw [ht, vec_OP, vec_OQ h] at hlm
  obtain ⟨h₁, h₂, h₃⟩ := coeff_eq h (u := t) (v := 1 - t) (w := t) (u' := m)
    (v' := l * (1 - p) - m / 3) (w' := l * p + m / 3)
    (by linear_combination (norm := module) hlm)
  have hl : l = 1 := by linear_combination -h₂ - h₃
  have ht' : t = 3 * p / 2 := by linear_combination (3 / 2) * h₃ - (1 / 2) * h₁ + (3 / 2) * p * hl
  rw [ht, ht']
  module

/-- (4) 0 < p < 2/3 のとき（(3) の答えを代入），OS→ = (3p/2)a→ + (1 - 3p/2)b→ + (3p/2)c→，
OR→ = a→ + (1/(3(1 - p)))c→。 -/
theorem part4 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 (2 / 3)) {R S : Space} (hR : IsR O A B C D E p R)
    (hS : IsS O A B C D E p S) :
    S - O = (3 * p / 2) • (A - O) + (1 - 3 * p / 2) • (B - O) + (3 * p / 2) • (C - O) ∧
      R - O = (A - O) + (1 / (3 * (1 - p))) • (C - O) :=
  ⟨vec_OS h hS, vec_OR h (by linarith [hp.2]) hR⟩

/-! ### (5) の準備 -/

/-- ES→ = OS→ - OE→ = (3p/2 - 1)(a→ - b→ + c→) = (3p/2 - 1)OD→。 -/
theorem vec_ES {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    {S : Space} (hS : IsS O A B C D E p S) : S - E = (3 * p / 2 - 1) • (D - O) := by
  have hSO := vec_OS h hS
  have hE := vec_OE h
  have hD := vec_OD h
  linear_combination (norm := module) hSO - hE - (3 * p / 2 - 1) • hD

/-- p < 2/3 のとき |ES→| = (1 - 3p/2)|OD→| = 1 - 3p/2。 -/
theorem norm_ES {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p < 2 / 3) {S : Space} (hS : IsS O A B C D E p S) : ‖S - E‖ = 1 - 3 * p / 2 := by
  rw [vec_ES h hS, norm_smul, norm_OD h, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

/-- ER→ = OR→ - OE→ = (1/(3(1 - p)) - 1)c→。 -/
theorem vec_ER {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ} (hp : p < 1)
    {R : Space} (hR : IsR O A B C D E p R) : R - E = (1 / (3 * (1 - p)) - 1) • (C - O) := by
  have hRO := vec_OR h hp hR
  have hE := vec_OE h
  linear_combination (norm := module) hRO - hE

/-- p < 2/3 のとき 3(1 - p) > 1 なので |ER→| = (1 - 1/(3(1 - p)))|c→| = 1 - 1/(3(1 - p))。 -/
theorem norm_ER {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {p : ℝ}
    (hp : p < 2 / 3) {R : Space} (hR : IsR O A B C D E p R) :
    ‖R - E‖ = 1 - 1 / (3 * (1 - p)) := by
  have hk : 1 / (3 * (1 - p)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  rw [vec_ER h (by linarith) hR, norm_smul, norm_OC h, Real.norm_eq_abs,
    abs_of_neg (by linarith)]
  ring

/-- (5) の前半：0 < p < 2/3 のとき |ES→| - |ER→| = 1/(3(1 - p)) - 3p/2。 -/
theorem norm_ES_sub_norm_ER {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (2 / 3)) {R S : Space} (hR : IsR O A B C D E p R)
    (hS : IsS O A B C D E p S) : ‖S - E‖ - ‖R - E‖ = 1 / (3 * (1 - p)) - 3 * p / 2 := by
  rw [norm_ES h hp.2 hS, norm_ER h hp.2 hR]
  ring

/-- 相加平均・相乗平均の関係（等号の条件つき）：x > 0 のとき
3x/2 + 1/(3x) = √2 + (3x - √2)²/(6x)。 -/
theorem am_gm {x : ℝ} (hx : 0 < x) :
    3 * x / 2 + 1 / (3 * x) = √2 + (3 * x - √2) ^ 2 / (6 * x) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  field_simp
  linear_combination (-6 : ℝ) * h2

/-- 1 - p = x とおくと 1/(3(1 - p)) - 3p/2 = 3x/2 + 1/(3x) - 3/2 ≧ √2 - 3/2。 -/
theorem le_value {p : ℝ} (hp : p < 1) : √2 - 3 / 2 ≤ 1 / (3 * (1 - p)) - 3 * p / 2 := by
  have hx : 0 < 1 - p := by linarith
  have := am_gm hx
  have : 0 ≤ (3 * (1 - p) - √2) ^ 2 / (6 * (1 - p)) := by positivity
  linarith

/-- 等号は 3x/2 = 1/(3x)，すなわち x = √2/3（p = 1 - √2/3）のときに成り立つ。 -/
theorem value_eq_iff {p : ℝ} (hp : p < 1) :
    1 / (3 * (1 - p)) - 3 * p / 2 = √2 - 3 / 2 ↔ p = 1 - √2 / 3 := by
  have hx : 0 < 1 - p := by linarith
  have hx6 : 6 * (1 - p) ≠ 0 := by positivity
  have := am_gm hx
  rw [show 1 / (3 * (1 - p)) - 3 * p / 2 = 3 * (1 - p) / 2 + 1 / (3 * (1 - p)) - 3 / 2 by ring,
    this]
  constructor
  · intro heq
    have h0 : (3 * (1 - p) - √2) ^ 2 / (6 * (1 - p)) = 0 := by linarith
    rw [div_eq_zero_iff, or_iff_left hx6, pow_eq_zero_iff two_ne_zero] at h0
    linarith
  · rintro rfl
    ring_nf

/-- (5) 0 < p < 2/3 のとき |ES→| - |ER→| = 1/(3(1 - p)) - 3p/2 で，その最小値は √2 - 3/2，
そのときの p の値は 1 - √2/3。 -/
theorem part5 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    (∀ p ∈ Set.Ioo (0 : ℝ) (2 / 3), ∀ R S, IsR O A B C D E p R → IsS O A B C D E p S →
      ‖S - E‖ - ‖R - E‖ = 1 / (3 * (1 - p)) - 3 * p / 2) ∧
      IsLeast (values O A B C D E) (√2 - 3 / 2) ∧
      ∀ p, IsMinimizer O A B C D E p ↔ p = 1 - √2 / 3 := by
  have hval : ∀ p ∈ Set.Ioo (0 : ℝ) (2 / 3), ∀ R S, IsR O A B C D E p R →
      IsS O A B C D E p S → ‖S - E‖ - ‖R - E‖ = 1 / (3 * (1 - p)) - 3 * p / 2 :=
    fun p hp R S hR hS ↦ norm_ES_sub_norm_ER h hp hR hS
  -- p₀ = 1 - √2/3 は 0 < p₀ < 2/3 を満たす（1 < √2 < 3）
  have hs1 : 1 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3 : √2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp₀ : 1 - √2 / 3 ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨by linarith, by linarith⟩
  have hmin : 1 / (3 * (1 - (1 - √2 / 3))) - 3 * (1 - √2 / 3) / 2 = √2 - 3 / 2 :=
    (value_eq_iff (by linarith)).2 rfl
  have hleast : IsLeast (values O A B C D E) (√2 - 3 / 2) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨R, hR⟩, S, hS⟩ := exists_isR_isS h hp₀
      exact ⟨_, hp₀, R, S, hR, hS, by rw [hval _ hp₀ R S hR hS, hmin]⟩
    · rintro _ ⟨p, hp, R, S, hR, hS, rfl⟩
      rw [hval p hp R S hR hS]
      exact le_value (by linarith [hp.2])
  refine ⟨hval, hleast, fun p ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hp, R, S, hR, hS, hRS⟩
    have := hRS.unique hleast
    rw [hval p hp R S hR hS] at this
    exact (value_eq_iff (by linarith [hp.2])).1 this
  · rintro rfl
    obtain ⟨⟨R, hR⟩, S, hS⟩ := exists_isR_isS h hp₀
    refine ⟨hp₀, R, S, hR, hS, ?_⟩
    rw [hval _ hp₀ R S hR hS, hmin]
    exact hleast

/-! ### 別解（微分） -/

namespace Alt.Derivative

/-- f(p) = 1/(3(1 - p)) - 3p/2 の導関数は f'(p) = 1/(3(1 - p)²) - 3/2（p < 1）。 -/
theorem hasDerivAt_value {p : ℝ} (hp : p < 1) :
    HasDerivAt (fun q : ℝ ↦ 1 / (3 * (1 - q)) - 3 * q / 2) (1 / (3 * (1 - p) ^ 2) - 3 / 2) p := by
  have hx : 3 * (1 - p) ≠ 0 := by
    have : 0 < 1 - p := by linarith
    positivity
  have h1 : HasDerivAt (fun q : ℝ ↦ 3 * (1 - q)) (3 * (0 - 1)) p :=
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).const_mul 3
  have h2 := ((hasDerivAt_const p (1 : ℝ)).div h1 hx).sub
    (((hasDerivAt_id p).const_mul 3).div_const 2)
  convert h2 using 1
  · funext q
    simp only [Pi.sub_apply, Pi.div_apply, id]
  · field_simp
    ring

/-- p ≦ 1 - √2/3 では 1 - p ≧ √2/3 より f'(p) < 0（等号は端点のみ）なので，f は狭義単調減少。 -/
theorem strictAntiOn_value :
    StrictAntiOn (fun q : ℝ ↦ 1 / (3 * (1 - q)) - 3 * q / 2) (Set.Iic (1 - √2 / 3)) := by
  have hs0 : 0 < √2 := by positivity
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · exact (hasDerivAt_value (by simp only [Set.mem_Iic] at hq; linarith)).continuousAt
      |>.continuousWithinAt
  · rw [interior_Iic, Set.mem_Iio] at hq
    have hx : √2 / 3 < 1 - q := by linarith
    have hx0 : 0 < 1 - q := by linarith
    rw [(hasDerivAt_value (by linarith)).deriv, sub_neg, div_lt_iff₀ (by positivity)]
    nlinarith

/-- 1 - √2/3 ≦ p < 1 では 0 < 1 - p ≦ √2/3 より f'(p) > 0（等号は端点のみ）なので，f は狭義単調増加。 -/
theorem strictMonoOn_value :
    StrictMonoOn (fun q : ℝ ↦ 1 / (3 * (1 - q)) - 3 * q / 2) (Set.Ico (1 - √2 / 3) 1) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · exact (hasDerivAt_value hq.2).continuousAt.continuousWithinAt
  · rw [interior_Ico, Set.mem_Ioo] at hq
    have hx : 0 < 1 - q := by linarith
    have hx' : 1 - q < √2 / 3 := by linarith
    rw [(hasDerivAt_value hq.2).deriv, sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith

/-- p = 1 - √2/3 のとき f(p) = 1/√2 - 3/2 + √2/2 = √2 - 3/2。 -/
theorem value_min : 1 / (3 * (1 - (1 - √2 / 3))) - 3 * (1 - √2 / 3) / 2 = √2 - 3 / 2 := by
  have hs0 : √2 ≠ 0 := by positivity
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  field_simp
  linear_combination (-1 : ℝ) * h2

/-- 増減表より，p < 1 で f(p) ≧ f(1 - √2/3) = √2 - 3/2。 -/
theorem le_value {p : ℝ} (hp : p < 1) : √2 - 3 / 2 ≤ 1 / (3 * (1 - p)) - 3 * p / 2 := by
  rw [← value_min]
  rcases le_or_gt p (1 - √2 / 3) with hle | hlt
  · exact strictAntiOn_value.antitoneOn hle (Set.mem_Iic.2 le_rfl) hle
  · exact strictMonoOn_value.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hlt.le, hp⟩ hlt.le

/-- 増減表より，p < 1 で f(p) = √2 - 3/2 となるのは p = 1 - √2/3 のときに限る。 -/
theorem value_eq_iff {p : ℝ} (hp : p < 1) :
    1 / (3 * (1 - p)) - 3 * p / 2 = √2 - 3 / 2 ↔ p = 1 - √2 / 3 := by
  refine ⟨fun heq ↦ ?_, fun hp₀ ↦ hp₀ ▸ value_min⟩
  rw [← value_min] at heq
  rcases lt_trichotomy p (1 - √2 / 3) with hlt | heq' | hgt
  · exact absurd heq (strictAntiOn_value hlt.le (Set.mem_Iic.2 le_rfl) hlt).ne'
  · exact heq'
  · exact absurd heq (strictMonoOn_value ⟨le_rfl, by linarith⟩ ⟨hgt.le, hp⟩ hgt).ne'

/-- (5) 別解（微分）：0 < p < 2/3 のとき |ES→| - |ER→| = 1/(3(1 - p)) - 3p/2 で，その最小値は √2 - 3/2，
そのときの p の値は 1 - √2/3。 -/
theorem part5 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    (∀ p ∈ Set.Ioo (0 : ℝ) (2 / 3), ∀ R S, IsR O A B C D E p R → IsS O A B C D E p S →
      ‖S - E‖ - ‖R - E‖ = 1 / (3 * (1 - p)) - 3 * p / 2) ∧
      IsLeast (values O A B C D E) (√2 - 3 / 2) ∧
      ∀ p, IsMinimizer O A B C D E p ↔ p = 1 - √2 / 3 := by
  have hval : ∀ p ∈ Set.Ioo (0 : ℝ) (2 / 3), ∀ R S, IsR O A B C D E p R →
      IsS O A B C D E p S → ‖S - E‖ - ‖R - E‖ = 1 / (3 * (1 - p)) - 3 * p / 2 :=
    fun p hp R S hR hS ↦ norm_ES_sub_norm_ER h hp hR hS
  -- p₀ = 1 - √2/3 は 0 < p₀ < 2/3 を満たす（1 < √2 < 3）
  have hs1 : 1 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3 : √2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp₀ : 1 - √2 / 3 ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨by linarith, by linarith⟩
  have hmin : 1 / (3 * (1 - (1 - √2 / 3))) - 3 * (1 - √2 / 3) / 2 = √2 - 3 / 2 :=
    (value_eq_iff (by linarith)).2 rfl
  have hleast : IsLeast (values O A B C D E) (√2 - 3 / 2) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨R, hR⟩, S, hS⟩ := exists_isR_isS h hp₀
      exact ⟨_, hp₀, R, S, hR, hS, by rw [hval _ hp₀ R S hR hS, hmin]⟩
    · rintro _ ⟨p, hp, R, S, hR, hS, rfl⟩
      rw [hval p hp R S hR hS]
      exact le_value (by linarith [hp.2])
  refine ⟨hval, hleast, fun p ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hp, R, S, hR, hS, hRS⟩
    have := hRS.unique hleast
    rw [hval p hp R S hR hS] at this
    exact (value_eq_iff (by linarith [hp.2])).1 this
  · rintro rfl
    obtain ⟨⟨R, hR⟩, S, hS⟩ := exists_isR_isS h hp₀
    refine ⟨hp₀, R, S, hR, hS, ?_⟩
    rw [hval _ hp₀ R S hR hS, hmin]
    exact hleast

end Alt.Derivative

end NyushiMath.YNU.Y2026.LateHumanities.Problem02
