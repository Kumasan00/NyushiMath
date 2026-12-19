module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween

/-!
# 筑波大学 2026年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem03

open MeasureTheory

/-- 関数 f(x) = |x(x + a)|。 -/
def f (a x : ℝ) : ℝ := |x * (x + a)|

/-- 関数 g(x) = -2x。 -/
def g (x : ℝ) : ℝ := -2 * x

/-- y = f(x) のグラフ C。 -/
def C (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = f a p.1}

/-- y = g(x) のグラフ ℓ。 -/
def ℓ : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- P, Q, R は C と ℓ の3つの共有点を，x 座標の大きい方から順に並べたもの。 -/
def IsPQR (a : ℝ) (P Q R : ℝ × ℝ) : Prop :=
  C a ∩ ℓ = {P, Q, R} ∧ R.1 < Q.1 ∧ Q.1 < P.1

/-- C と線分 AB で囲まれる図形：C 上にも線分 AB 上にもない点のうち，C と線分 AB を横切らずに
行ける範囲（C と線分 AB の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def enclosed (a : ℝ) (A B : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C a ∪ segment ℝ A B ∧
    Bornology.IsBounded (connectedComponentIn (C a ∪ segment ℝ A B)ᶜ p)}

/-- C と線分 AB で囲まれる図形の面積。 -/
noncomputable def area (a : ℝ) (A B : ℝ × ℝ) : ℝ := (volume (enclosed a A B)).toReal

/-! ### (1) -/

/-- -a ≤ x ≤ 0 のとき，x(x + a) ≤ 0 だから f(x) = -x² - ax。 -/
theorem f_of_mem_Icc {a x : ℝ} (hx : x ∈ Set.Icc (-a) 0) : f a x = -x ^ 2 - a * x := by
  unfold f
  rw [abs_of_nonpos (by nlinarith [hx.1, hx.2])]
  ring

/-- x ≤ -a または 0 ≤ x のとき（a > 0），x(x + a) ≥ 0 だから f(x) = x² + ax。 -/
theorem f_of_le_or_ge {a x : ℝ} (ha : 0 < a) (hx : x ≤ -a ∨ 0 ≤ x) :
    f a x = x ^ 2 + a * x := by
  unfold f
  rw [abs_of_nonneg (by rcases hx with hx | hx <;> nlinarith)]
  ring

/-- [1] -a ≤ x < 0 のとき，f(x) = g(x) ⇔ x(x + a - 2) = 0 で，この範囲の解は x = -a + 2。 -/
theorem f_eq_g_iff_of_mem {a x : ℝ} (hx : x ∈ Set.Ico (-a) 0) :
    f a x = g x ↔ x = 2 - a := by
  rw [f_of_mem_Icc ⟨hx.1, hx.2.le⟩, g]
  constructor
  · intro h
    have h' : x * (x + a - 2) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h₀ | h₀
    · exact absurd h₀ hx.2.ne
    · linarith
  · rintro rfl
    ring

/-- [2] x < -a または 0 ≤ x のとき，f(x) = g(x) ⇔ x(x + a + 2) = 0 ⇔ x = -a - 2, 0。 -/
theorem f_eq_g_iff_of_notMem {a x : ℝ} (ha : 2 < a) (hx : x < -a ∨ 0 ≤ x) :
    f a x = g x ↔ x = 0 ∨ x = -a - 2 := by
  rw [f_of_le_or_ge (by linarith) (hx.imp_left le_of_lt), g]
  constructor
  · intro h
    have h' : x * (x + a + 2) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h₀ | h₀
    · exact Or.inl h₀
    · right
      linarith
  · rintro (rfl | rfl) <;> ring

/-- f(x) = g(x) の実数解は x = 0, -a + 2, -a - 2 の3つ。 -/
theorem f_eq_g_iff {a : ℝ} (ha : 2 < a) (x : ℝ) :
    f a x = g x ↔ x = 0 ∨ x = 2 - a ∨ x = -a - 2 := by
  by_cases hx : x ∈ Set.Ico (-a) 0
  · rw [f_eq_g_iff_of_mem hx]
    constructor
    · exact fun h ↦ Or.inr (Or.inl h)
    · rintro (rfl | h | rfl)
      · exact absurd hx.2 (lt_irrefl 0)
      · exact h
      · linarith [hx.1]
  · have hx' : x < -a ∨ 0 ≤ x := by
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr hx
    rw [f_eq_g_iff_of_notMem ha hx']
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | rfl | h)
      · exact Or.inl h
      · rcases hx' with h | h <;> linarith
      · exact Or.inr h

/-- C と ℓ の共有点は (0, 0)，(-a + 2, 2a - 4)，(-a - 2, 2a + 4) の3点。 -/
theorem C_inter_ℓ {a : ℝ} (ha : 2 < a) :
    C a ∩ ℓ = {(0, 0), (2 - a, 2 * a - 4), (-a - 2, 2 * a + 4)} := by
  ext ⟨x, y⟩
  simp only [C, ℓ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    rcases (f_eq_g_iff ha x).1 (h₁ ▸ h₂) with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, by rw [h₂, g]; ring⟩
    · exact Or.inr (Or.inl ⟨rfl, by rw [h₂, g]; ring⟩)
    · exact Or.inr (Or.inr ⟨rfl, by rw [h₂, g]; ring⟩)
  · intro h
    have hx : x = 0 ∨ x = 2 - a ∨ x = -a - 2 := by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    have hy : y = g x := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [g] <;> ring
    exact ⟨hy.trans ((f_eq_g_iff ha x).2 hx).symm, hy⟩

/-- (1) a > 2 のとき，C と ℓ は相異なる3つの共有点を持つ。 -/
theorem part1 {a : ℝ} (ha : 2 < a) : (C a ∩ ℓ).encard = 3 := by
  rw [C_inter_ℓ ha, Set.encard_insert_of_notMem, Set.encard_pair]
  · norm_num
  · simp only [ne_eq, Prod.mk.injEq, not_and]
    intro h
    linarith
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- a > 2 のとき，C と ℓ の3つの共有点を x 座標の大きい方から順に P, Q, R と名付けられる。 -/
theorem exists_isPQR {a : ℝ} (ha : 2 < a) : ∃ P Q R, IsPQR a P Q R := by
  refine ⟨(0, 0), (2 - a, 2 * a - 4), (-a - 2, 2 * a + 4), C_inter_ℓ ha, ?_, ?_⟩ <;>
    dsimp only <;> linarith

/-! ### (2) -/

/-- P, Q, R は x 座標の大きい方から (0, 0)，(-a + 2, 2a - 4)，(-a - 2, 2a + 4)
（-a - 2 < -a + 2 < 0 だから）。 -/
theorem eq_of_isPQR {a : ℝ} (ha : 2 < a) {P Q R : ℝ × ℝ} (h : IsPQR a P Q R) :
    P = (0, 0) ∧ Q = (2 - a, 2 * a - 4) ∧ R = (-a - 2, 2 * a + 4) := by
  obtain ⟨hs, hRQ, hQP⟩ := h
  rw [C_inter_ℓ ha] at hs
  have hP : P ∈ ({(0, 0), (2 - a, 2 * a - 4), (-a - 2, 2 * a + 4)} : Set (ℝ × ℝ)) := by
    rw [hs]; simp
  have hQ : Q ∈ ({(0, 0), (2 - a, 2 * a - 4), (-a - 2, 2 * a + 4)} : Set (ℝ × ℝ)) := by
    rw [hs]; simp
  have hR : R ∈ ({(0, 0), (2 - a, 2 * a - 4), (-a - 2, 2 * a + 4)} : Set (ℝ × ℝ)) := by
    rw [hs]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP hQ hR
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl <;> dsimp only at hRQ hQP <;>
    first
    | exact ⟨rfl, rfl, rfl⟩
    | (exfalso; linarith)

/-- 直線 ℓ 上の2点 (s, g(s))，(t, g(t))（s < t）を結ぶ線分上の点は，s ≤ x ≤ t の範囲で ℓ 上にある
点。 -/
theorem mem_segment_iff {s t : ℝ} (hst : s < t) (Y : ℝ × ℝ) :
    Y ∈ segment ℝ (s, g s) (t, g t) ↔ Y.1 ∈ Set.Icc s t ∧ Y.2 = g Y.1 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨θ, ⟨h₀, h₁⟩, rfl⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, g]
    exact ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    have hd : 0 < t - s := by linarith
    refine ⟨(Y.1 - s) / (t - s), ⟨div_nonneg (by linarith) hd.le, ?_⟩, ?_⟩
    · rw [div_le_one hd]
      linarith
    · ext
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_add]
        field_simp
        ring
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.snd_add, h, g]
        field_simp
        ring

/-- C と，x 座標が s ≤ x ≤ t の範囲にある図形 T の和集合について，x 座標が s ≤ x ≤ t の外にある
点（C 上にも T 上にもない）からは，縦に C を横切らずに遠くへ行けるから，その点を含む連結成分は
有界でない。 -/
theorem not_isBounded_of_notMem_Icc {a s t : ℝ} {T : Set (ℝ × ℝ)}
    (hT : ∀ q ∈ T, q.1 ∈ Set.Icc s t) {p : ℝ × ℝ} (hp : p ∉ C a ∪ T)
    (hx : p.1 ∉ Set.Icc s t) :
    ¬ Bornology.IsBounded (connectedComponentIn (C a ∪ T)ᶜ p) := by
  -- x 座標が p と等しい C ∪ T 上の点は (p.1, f(p.1)) だけ
  have hq : ∀ q ∈ C a ∪ T, q.1 = p.1 → q.2 = f a p.1 := by
    rintro q (hq | hq) h
    · rw [← h]
      exact hq
    · exact absurd (h ▸ hT q hq) hx
  have hpC : p.2 ≠ f a p.1 := fun h ↦ hp (Or.inl h)
  rcases hpC.lt_or_gt with h | h
  · exact NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq' h' ↦
      (hq q hq' h') ▸ h
  · exact NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq' h' ↦
      (hq q hq' h') ▸ h

/-- f は連続。 -/
theorem continuous_f (a : ℝ) : Continuous (f a) := by
  unfold f
  fun_prop

/-- g は連続。 -/
theorem continuous_g : Continuous g := by
  unfold g
  fun_prop

/-- -a + 2 < x < 0 では，f(x) - g(x) = -x(x + a - 2) > 0 だから，C が直線 PQ より上にある。 -/
theorem g_lt_f_of_mem {a x : ℝ} (hx : x ∈ Set.Ioo (2 - a) 0) : g x < f a x := by
  rw [f_of_mem_Icc ⟨by linarith [hx.1], hx.2.le⟩, g]
  nlinarith [hx.1, hx.2]

/-- -a - 2 < x < -a + 2 では，C が直線 QR より下にある（-a - 2 < x ≤ -a では
g(x) - f(x) = -x(x + a + 2) > 0，-a ≤ x < -a + 2 では g(x) - f(x) = x(x + a - 2) > 0）。 -/
theorem f_lt_g_of_mem {a x : ℝ} (ha : 2 < a) (hx : x ∈ Set.Ioo (-a - 2) (2 - a)) :
    f a x < g x := by
  rcases le_total x (-a) with h | h
  · rw [f_of_le_or_ge (by linarith) (Or.inl h), g]
    nlinarith [hx.1, hx.2]
  · rw [f_of_mem_Icc ⟨h, by linarith [hx.2]⟩, g]
    nlinarith [hx.1, hx.2]

/-- C と線分 PQ で囲まれる図形は，-a + 2 ≤ x ≤ 0 で直線 ℓ と C の間にある部分。 -/
theorem enclosed_PQ {a : ℝ} (ha : 2 < a) :
    enclosed a (0, 0) (2 - a, 2 * a - 4) =
      {p | p.1 ∈ Set.Icc (2 - a) 0 ∧ p.2 ∈ Set.Icc (g p.1) (f a p.1)} := by
  have hseg : segment ℝ ((0 : ℝ), (0 : ℝ)) (2 - a, 2 * a - 4) =
      segment ℝ (2 - a, g (2 - a)) (0, g 0) := by
    rw [segment_symm]
    congr 2 <;> simp only [g] <;> ring
  have hst : 2 - a < 0 := by linarith
  have hfg₁ : g (2 - a) = f a (2 - a) := ((f_eq_g_iff ha _).2 (Or.inr (Or.inl rfl))).symm
  have hfg₂ : g 0 = f a 0 := ((f_eq_g_iff ha _).2 (Or.inl rfl)).symm
  unfold enclosed
  rw [hseg]
  refine NyushiMath.closure_enclosed_eq_between_of_graphs continuous_g (continuous_f a) hst
    (fun x hx ↦ g_lt_f_of_mem hx) hfg₁ hfg₂ ?_ ?_ ?_ ?_
  · rintro q (hq | hq)
    · exact Or.inr hq
    · exact Or.inl ((mem_segment_iff hst q).1 hq).2
  · intro x hx
    exact Or.inr ((mem_segment_iff hst _).2 ⟨hx, rfl⟩)
  · intro x hx
    exact Or.inl rfl
  · intro p hp hx
    exact not_isBounded_of_notMem_Icc (fun q hq ↦ ((mem_segment_iff hst q).1 hq).1) hp hx

/-- C と線分 QR で囲まれる図形は，-a - 2 ≤ x ≤ -a + 2 で C と直線 ℓ の間にある部分。 -/
theorem enclosed_QR {a : ℝ} (ha : 2 < a) :
    enclosed a (2 - a, 2 * a - 4) (-a - 2, 2 * a + 4) =
      {p | p.1 ∈ Set.Icc (-a - 2) (2 - a) ∧ p.2 ∈ Set.Icc (f a p.1) (g p.1)} := by
  have hseg : segment ℝ (2 - a, 2 * a - 4) (-a - 2, 2 * a + 4) =
      segment ℝ (-a - 2, g (-a - 2)) (2 - a, g (2 - a)) := by
    rw [segment_symm]
    congr 2 <;> simp only [g] <;> ring
  have hst : -a - 2 < 2 - a := by linarith
  have hfg₁ : f a (-a - 2) = g (-a - 2) := (f_eq_g_iff ha _).2 (Or.inr (Or.inr rfl))
  have hfg₂ : f a (2 - a) = g (2 - a) := (f_eq_g_iff ha _).2 (Or.inr (Or.inl rfl))
  unfold enclosed
  rw [hseg]
  refine NyushiMath.closure_enclosed_eq_between_of_graphs (continuous_f a) continuous_g hst
    (fun x hx ↦ f_lt_g_of_mem ha hx) hfg₁ hfg₂ ?_ ?_ ?_ ?_
  · rintro q (hq | hq)
    · exact Or.inl hq
    · exact Or.inr ((mem_segment_iff hst q).1 hq).2
  · intro x hx
    exact Or.inl rfl
  · intro x hx
    exact Or.inr ((mem_segment_iff hst _).2 ⟨hx, rfl⟩)
  · intro p hp hx
    exact not_isBounded_of_notMem_Icc (fun q hq ↦ ((mem_segment_iff hst q).1 hq).1) hp hx

/-- S₁ = ∫_{-a+2}^0 (f(x) - g(x)) dx = ∫_{-a+2}^0 -x(x + a - 2) dx = (a - 2)³/6（1/6公式）。 -/
theorem integral_S₁ {a : ℝ} (ha : 2 < a) :
    ∫ x in (2 - a)..0, (f a x - g x) = (a - 2) ^ 3 / 6 := by
  have h : Set.EqOn (fun x ↦ f a x - g x) (fun x ↦ -((x - (2 - a)) * (x - 0)))
      (Set.uIcc (2 - a) 0) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    change f a x - g x = _
    rw [f_of_mem_Icc (show x ∈ Set.Icc (-a) 0 from ⟨by linarith [hx.1], hx.2⟩), g]
    ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_neg,
    NyushiMath.integral_sub_mul_sub]
  ring

/-- 台形 Q₀QRR₀ の面積：∫_{-a-2}^{-a+2} g(x) dx = 8a。 -/
theorem integral_g (a : ℝ) : ∫ x in (-a - 2)..(2 - a), g x = 8 * a := by
  simp only [g]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- S₃ = ∫_{-a-2}^{-a} f(x) dx = ∫_{-a-2}^{-a} (x² + ax) dx = 2a + 8/3。 -/
theorem integral_S₃ {a : ℝ} (ha : 2 < a) : ∫ x in (-a - 2)..(-a), f a x = 2 * a + 8 / 3 := by
  have h : Set.EqOn (f a) (fun x ↦ x ^ 2 + a * x) (Set.uIcc (-a - 2) (-a)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact f_of_le_or_ge (by linarith) (Or.inl hx.2)
  rw [intervalIntegral.integral_congr h,
    intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable _ _)
      ((continuous_const_mul a).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_id]
  ring

/-- S₄ = ∫_{-a}^{-a+2} f(x) dx = ∫_{-a}^{-a+2} (-x² - ax) dx = 2a - 8/3。 -/
theorem integral_S₄ {a : ℝ} (ha : 2 < a) : ∫ x in (-a)..(2 - a), f a x = 2 * a - 8 / 3 := by
  have h : Set.EqOn (f a) (fun x ↦ -x ^ 2 - a * x) (Set.uIcc (-a) (2 - a)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact f_of_mem_Icc ⟨hx.1, by linarith [hx.2]⟩
  rw [intervalIntegral.integral_congr h,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ -x ^ 2).intervalIntegrable _ _)
      ((continuous_const_mul a).intervalIntegrable _ _),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_pow, integral_id]
  ring

/-- S₂ = (台形 Q₀QRR₀) - S₃ - S₄ = 8a - (2a + 8/3) - (2a - 8/3) = 4a。 -/
theorem integral_S₂ {a : ℝ} (ha : 2 < a) :
    ∫ x in (-a - 2)..(2 - a), (g x - f a x) = 4 * a := by
  have hf : ∀ u v : ℝ, IntervalIntegrable (f a) volume u v :=
    fun u v ↦ (continuous_f a).intervalIntegrable u v
  rw [intervalIntegral.integral_sub (continuous_g.intervalIntegrable _ _) (hf _ _), integral_g,
    ← intervalIntegral.integral_add_adjacent_intervals (hf _ (-a)) (hf (-a) _), integral_S₃ ha,
    integral_S₄ ha]
  ring

/-- (2) S₁ = (a - 2)³/6，S₂ = 4a。 -/
theorem part2 {a : ℝ} (ha : 2 < a) {P Q R : ℝ × ℝ} (h : IsPQR a P Q R) :
    area a P Q = (a - 2) ^ 3 / 6 ∧ area a Q R = 4 * a := by
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_isPQR ha h
  constructor
  · rw [area, enclosed_PQ ha, NyushiMath.area_between continuous_g.measurable
      (continuous_f a).measurable (by linarith) continuous_g.integrableOn_Icc
      (continuous_f a).integrableOn_Icc, integral_S₁ ha]
    intro x hx
    rw [f_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩, g]
    nlinarith [hx.1, hx.2]
  · rw [area, enclosed_QR ha, NyushiMath.area_between (continuous_f a).measurable
      continuous_g.measurable (by linarith) (continuous_f a).integrableOn_Icc
      continuous_g.integrableOn_Icc, integral_S₂ ha]
    intro x hx
    rcases le_total x (-a) with h | h
    · rw [f_of_le_or_ge (by linarith) (Or.inl h), g]
      nlinarith [hx.1, hx.2]
    · rw [f_of_mem_Icc ⟨h, by linarith [hx.2]⟩, g]
      nlinarith [hx.1, hx.2]

/-! ### (3) -/

/-- h(a) = S₁ - S₂ = (a - 2)³/6 - 4a の導関数は h'(a) = a²/2 - 2a - 2。 -/
theorem hasDerivAt_h (a : ℝ) :
    HasDerivAt (fun a : ℝ ↦ (a - 2) ^ 3 / 6 - 4 * a) (a ^ 2 / 2 - 2 * a - 2) a := by
  have h := ((((hasDerivAt_id' a).sub_const 2).pow 3).div_const 6).sub
    ((hasDerivAt_id' a).const_mul 4)
  exact h.congr_deriv (by norm_num; ring)

/-- 2 ≤ a ≤ 2 + 2√2 で h は減少（2 < a < 2 + 2√2 で h'(a) = ((a - 2)² - 8)/2 < 0）。 -/
theorem strictAntiOn_h :
    StrictAntiOn (fun a : ℝ ↦ (a - 2) ^ 3 / 6 - 4 * a) (Set.Icc 2 (2 + 2 * √2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_h x).deriv]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [hx.1, hx.2, Real.sqrt_nonneg 2]

/-- 2 + 2√2 ≤ a で h は増加（a > 2 + 2√2 で h'(a) = ((a - 2)² - 8)/2 > 0）。 -/
theorem strictMonoOn_h :
    StrictMonoOn (fun a : ℝ ↦ (a - 2) ^ 3 / 6 - 4 * a) (Set.Icc (2 + 2 * √2) 8) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_h x).deriv]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [hx.1, hx.2, Real.sqrt_nonneg 2]

/-- 0 < 2√2 < 2・2 = 4 だから，2 < 2 + 2√2 < 8。 -/
theorem two_lt_two_add_two_mul_sqrt_two : 2 < 2 + 2 * √2 ∧ 2 + 2 * √2 < 8 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 : 0 < √2 := by positivity
  constructor <;> nlinarith

/-- h(2 + 2√2) = (2√2)³/6 - 4(2 + 2√2) = -16√2/3 - 8。 -/
theorem h_min : (2 + 2 * √2 - 2) ^ 3 / 6 - 4 * (2 + 2 * √2) = -8 - 16 * √2 / 3 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  ring_nf
  rw [h3]
  ring

/-- -8 - 16√2/3 ≤ s ≤ 4 を満たす s は，2 + 2√2 ≤ a ≤ 8 のある a について S₁ - S₂ の値になる
（h は [2 + 2√2, 8] で連続で，h(2 + 2√2) = -8 - 16√2/3，h(8) = 4 だから，中間値の定理による）。 -/
theorem exists_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (-8 - 16 * √2 / 3) 4) :
    ∃ a, 2 < a ∧ a ≤ 8 ∧ ∃ P Q R, IsPQR a P Q R ∧ area a P Q - area a Q R = s := by
  obtain ⟨hm₁, hm₂⟩ := two_lt_two_add_two_mul_sqrt_two
  have hc : ContinuousOn (fun a : ℝ ↦ (a - 2) ^ 3 / 6 - 4 * a) (Set.Icc (2 + 2 * √2) 8) := by
    fun_prop
  have hs' : s ∈ Set.Icc ((2 + 2 * √2 - 2) ^ 3 / 6 - 4 * (2 + 2 * √2))
      ((8 - 2) ^ 3 / 6 - 4 * 8) := by
    rw [h_min, show ((8 : ℝ) - 2) ^ 3 / 6 - 4 * 8 = 4 by norm_num]
    exact hs
  obtain ⟨a, ⟨ha₁, ha₂⟩, has⟩ := intermediate_value_Icc hm₂.le hc hs'
  obtain ⟨P, Q, R, hPQR⟩ := exists_isPQR (hm₁.trans_le ha₁)
  obtain ⟨h₁, h₂⟩ := part2 (hm₁.trans_le ha₁) hPQR
  exact ⟨a, hm₁.trans_le ha₁, ha₂, P, Q, R, hPQR, by rw [h₁, h₂]; exact has⟩

/-- (3) 2 < a ≤ 8 のとき，S₁ - S₂ のとりうる値の範囲は -8 - 16√2/3 ≤ S₁ - S₂ ≤ 4。 -/
theorem part3 (s : ℝ) :
    (∃ a, 2 < a ∧ a ≤ 8 ∧ ∃ P Q R, IsPQR a P Q R ∧ area a P Q - area a Q R = s) ↔
      s ∈ Set.Icc (-8 - 16 * √2 / 3) 4 := by
  obtain ⟨hm₁, hm₂⟩ := two_lt_two_add_two_mul_sqrt_two
  constructor
  · rintro ⟨a, ha₁, ha₂, P, Q, R, hPQR, rfl⟩
    obtain ⟨h₁, h₂⟩ := part2 ha₁ hPQR
    rw [h₁, h₂]
    rcases le_total a (2 + 2 * √2) with ha | ha
    · -- 2 < a ≤ 2 + 2√2 では h(2 + 2√2) ≤ h(a) < h(2) = -8
      have hl : (2 + 2 * √2 - 2) ^ 3 / 6 - 4 * (2 + 2 * √2) ≤ (a - 2) ^ 3 / 6 - 4 * a :=
        strictAntiOn_h.antitoneOn ⟨ha₁.le, ha⟩ ⟨hm₁.le, le_rfl⟩ ha
      have hu : (a - 2) ^ 3 / 6 - 4 * a < (2 - 2) ^ 3 / 6 - 4 * 2 :=
        strictAntiOn_h ⟨le_rfl, hm₁.le⟩ ⟨ha₁.le, ha⟩ ha₁
      rw [h_min] at hl
      exact ⟨hl, by linarith⟩
    · -- 2 + 2√2 ≤ a ≤ 8 では h(2 + 2√2) ≤ h(a) ≤ h(8) = 4
      have hl : (2 + 2 * √2 - 2) ^ 3 / 6 - 4 * (2 + 2 * √2) ≤ (a - 2) ^ 3 / 6 - 4 * a :=
        strictMonoOn_h.monotoneOn ⟨le_rfl, hm₂.le⟩ ⟨ha, ha₂⟩ ha
      have hu : (a - 2) ^ 3 / 6 - 4 * a ≤ (8 - 2) ^ 3 / 6 - 4 * 8 :=
        strictMonoOn_h.monotoneOn ⟨ha, ha₂⟩ ⟨hm₂.le, le_rfl⟩ ha₂
      rw [h_min] at hl
      exact ⟨hl, by linarith⟩
  · exact exists_of_mem_Icc

namespace Alt.Factorization

/-! ### (3) 別解（因数分解による評価） -/

/-- h(a) - (-8 - 16√2/3) = (a - 2 - 2√2)²(a - 2 + 4√2)/6（a = 2 + 2√2 で重解をもつ）。 -/
theorem h_sub_min_eq (a : ℝ) :
    (a - 2) ^ 3 / 6 - 4 * a - (-8 - 16 * √2 / 3) =
      (a - 2 - 2 * √2) ^ 2 * (a - 2 + 4 * √2) / 6 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (2 * (a - 2) - 8 * √2 / 3) * h2

/-- 4 - h(a) = (8 - a)((a - 2)² + 6(a - 2) + 12)/6。 -/
theorem four_sub_h_eq (a : ℝ) :
    4 - ((a - 2) ^ 3 / 6 - 4 * a) = (8 - a) * ((a - 2) ^ 2 + 6 * (a - 2) + 12) / 6 := by
  ring

/-- (3) 別解（因数分解）：2 < a ≤ 8 のとき，S₁ - S₂ のとりうる値の範囲は
-8 - 16√2/3 ≤ S₁ - S₂ ≤ 4。 -/
theorem part3 (s : ℝ) :
    (∃ a, 2 < a ∧ a ≤ 8 ∧ ∃ P Q R, IsPQR a P Q R ∧ area a P Q - area a Q R = s) ↔
      s ∈ Set.Icc (-8 - 16 * √2 / 3) 4 := by
  constructor
  · rintro ⟨a, ha₁, ha₂, P, Q, R, hPQR, rfl⟩
    obtain ⟨h₁, h₂⟩ := part2 ha₁ hPQR
    rw [h₁, h₂]
    have h0 : 0 ≤ (a - 2 - 2 * √2) ^ 2 * (a - 2 + 4 * √2) / 6 := by
      have : 0 ≤ √2 := Real.sqrt_nonneg 2
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    have h0' : 0 ≤ (8 - a) * ((a - 2) ^ 2 + 6 * (a - 2) + 12) / 6 :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by norm_num)
    have hl := h_sub_min_eq a
    have hu := four_sub_h_eq a
    exact ⟨by linarith, by linarith⟩
  · exact exists_of_mem_Icc

end Alt.Factorization

end NyushiMath.Tsukuba.Y2026.General.Problem03
