module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Triangle

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem04

open MeasureTheory RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 折れ線 L：4点 (-1, 1)，(-3, 0)，(-1, -2)，(1, -2) をこの順に結んで得られる。 -/
def L : Set Plane :=
  segment ℝ !₂[-1, 1] !₂[-3, 0] ∪ segment ℝ !₂[-3, 0] !₂[-1, -2] ∪
    segment ℝ !₂[-1, -2] !₂[1, -2]

/-- 直線 l：y = ax。 -/
def l (a : ℝ) : Set Plane := {X | X 1 = a * X 0}

/-- 直線 m：l に直交する直線で原点を通るもの。ベクトル X - O が l 上の任意の2点 A, B を結ぶ
ベクトル B - A と直交する点 X 全体。 -/
def m (a : ℝ) : Set Plane := {X | ∀ A ∈ l a, ∀ B ∈ l a, ⟪X - O, B - A⟫ = 0}

/-- 折れ線 L と2直線 l，m の和集合。 -/
def boundary (a : ℝ) : Set Plane := L ∪ l a ∪ m a

/-- 折れ線 L と2直線 l，m で囲まれた部分：L，l，m のどれの上にもない点のうち，これらを
横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (a : ℝ) : Set Plane :=
  closure {X | X ∉ boundary a ∧ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ X)}

/-- 囲まれた部分の面積 S。 -/
noncomputable def S (a : ℝ) : ℝ := (volume (region a)).toReal

/-- (2) の対象：-1 ≤ a ≤ 1/2 の範囲で S を最大にする a 全体。 -/
def maximizers : Set ℝ :=
  {a | a ∈ Set.Icc (-1) (1 / 2) ∧ IsGreatest (S '' Set.Icc (-1) (1 / 2)) (S a)}

/-- (2) の対象：-1 ≤ a ≤ 1/2 の範囲で S を最小にする a 全体。 -/
def minimizers : Set ℝ :=
  {a | a ∈ Set.Icc (-1) (1 / 2) ∧ IsLeast (S '' Set.Icc (-1) (1 / 2)) (S a)}

/-- 折れ線 L の点の座標：直線 2y - x = 3 の -3 ≤ x ≤ -1 の部分，直線 x + y = -3 の
-3 ≤ x ≤ -1 の部分，直線 y = -2 の -1 ≤ x ≤ 1 の部分のどれかにある。 -/
theorem mem_L_iff {X : Plane} :
    X ∈ L ↔ (2 * X 1 - X 0 = 3 ∧ -3 ≤ X 0 ∧ X 0 ≤ -1) ∨
      (X 0 + X 1 = -3 ∧ -3 ≤ X 0 ∧ X 0 ≤ -1) ∨ (X 1 = -2 ∧ -1 ≤ X 0 ∧ X 0 ≤ 1) := by
  unfold L
  simp only [Set.mem_union, segment_eq_image', Set.mem_image, Set.mem_Icc, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by ring, by linarith, by linarith⟩
    · rintro ⟨h, h₀, h₁⟩
      refine ⟨(-1 - X 0) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
  · constructor
    · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by ring, by linarith, by linarith⟩
    · rintro ⟨h, h₀, h₁⟩
      refine ⟨(X 0 + 3) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
  · constructor
    · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ⟨by ring, by linarith, by linarith⟩
    · rintro ⟨h, h₀, h₁⟩
      refine ⟨(X 0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith

/-- 直線 m の方程式は x + ay = 0。 -/
theorem mem_m_iff {a : ℝ} {X : Plane} : X ∈ m a ↔ X 0 + a * X 1 = 0 := by
  constructor
  · intro h
    have := h !₂[0, 0] (by simp [l]) !₂[1, a] (by simp [l])
    rw [NyushiMath.inner_eq_fin_two] at this
    simp [O] at this
    linarith
  · intro h A hA B hB
    have hA' : A 1 = a * A 0 := hA
    have hB' : B 1 = a * B 0 := hB
    rw [NyushiMath.inner_eq_fin_two]
    simp only [O, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hA', hB']
    linear_combination (B 0 - A 0) * h

/-- L，l，m の和集合の点の座標による表し方。 -/
theorem mem_boundary_iff {a : ℝ} {X : Plane} :
    X ∈ boundary a ↔ X ∈ L ∨ X 1 = a * X 0 ∨ X 0 + a * X 1 = 0 := by
  rw [boundary, Set.mem_union, Set.mem_union, mem_m_iff, or_assoc]
  rfl

/-- L の点はすべて 2y - x ≤ 3，x + y ≥ -3，y ≥ -2 をみたし，そのどれかで等号が成り立つ。 -/
theorem side_of_mem_L {X : Plane} (h : X ∈ L) :
    2 * X 1 - X 0 ≤ 3 ∧ -3 ≤ X 0 + X 1 ∧ -2 ≤ X 1 ∧
      (2 * X 1 - X 0 = 3 ∨ X 0 + X 1 = -3 ∨ X 1 = -2) := by
  rcases mem_L_iff.1 h with ⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩
  · exact ⟨h.le, by linarith, by linarith, .inl h⟩
  · exact ⟨by linarith, h.ge, by linarith, .inr (.inl h)⟩
  · exact ⟨by linarith, by linarith, h.ge, .inr (.inr h)⟩

/-- 囲まれた部分の内部にあたる，x + ay < 0，y < ax，2y - x < 3，x + y > -3，y > -2 の表す部分の
閉包は，不等号に等号を加えた不等式の表す部分。 -/
theorem closure_inner {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) :
    closure {X : Plane | X 0 + a * X 1 < 0 ∧ X 1 < a * X 0 ∧ 2 * X 1 - X 0 < 3 ∧
        -3 < X 0 + X 1 ∧ -2 < X 1} =
      {X : Plane | X 0 + a * X 1 ≤ 0 ∧ X 1 ≤ a * X 0 ∧ 2 * X 1 - X 0 ≤ 3 ∧
        -3 ≤ X 0 + X 1 ∧ -2 ≤ X 1} := by
  obtain ⟨ha₁, ha₂⟩ := ha
  apply subset_antisymm
  · refine closure_minimal (fun X ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁.le, h₂.le, h₃.le, h₄.le, h₅.le⟩) ?_
    simp only [Set.ofPred_and]
    apply_rules [IsClosed.inter, isClosed_le] <;> fun_prop
  · rintro X ⟨h₁, h₂, h₃, h₄, h₅⟩
    -- 内部の点 (a - 1, -a - 1) と結ぶ線分上を X に近づく。
    have hlim : Filter.Tendsto (fun s : ℝ ↦ X + s • ((!₂[a - 1, -a - 1] : Plane) - X))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds X) := by
      have : Continuous fun s : ℝ ↦ X + s • ((!₂[a - 1, -a - 1] : Plane) - X) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s ⟨hs₀, hs₁⟩
    have hs : 0 ≤ 1 - s := by linarith
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hs (sub_nonneg.2 h₁), mul_nonneg hs₀.le (sq_nonneg a)]
    · nlinarith [mul_nonneg hs (sub_nonneg.2 h₂), mul_nonneg hs₀.le (sq_nonneg a)]
    · nlinarith [mul_nonneg hs (sub_nonneg.2 h₃), mul_nonneg hs₀.le (by linarith : 0 ≤ a + 1)]
    · nlinarith [mul_nonneg hs (sub_nonneg.2 h₄)]
    · nlinarith [mul_nonneg hs (sub_nonneg.2 h₅),
        mul_nonneg hs₀.le (by linarith : 0 ≤ 1 / 2 - a)]

/-- x + ay ≤ 0，y ≤ ax，2y - x ≤ 3，x + y ≥ -3，y ≥ -2 の表す部分の点で，どれかの等号が成り立つものは，
L，l，m のどれかの上にある（この部分の周は L，l，m に含まれる）。 -/
theorem mem_boundary_of_edge {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) {X : Plane}
    (h : X 0 + a * X 1 ≤ 0 ∧ X 1 ≤ a * X 0 ∧ 2 * X 1 - X 0 ≤ 3 ∧ -3 ≤ X 0 + X 1 ∧ -2 ≤ X 1)
    (h' : ¬ (X 0 + a * X 1 < 0 ∧ X 1 < a * X 0 ∧ 2 * X 1 - X 0 < 3 ∧ -3 < X 0 + X 1 ∧
      -2 < X 1)) : X ∈ boundary a := by
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  by_contra hX
  rw [mem_boundary_iff, mem_L_iff] at hX
  push Not at hX
  obtain ⟨⟨e₁, e₂, e₃⟩, el, em⟩ := hX
  refine h' ⟨lt_of_le_of_ne h₁ em, lt_of_le_of_ne h₂ el, lt_of_le_of_ne h₃ fun e ↦ ?_,
    lt_of_le_of_ne h₄ fun e ↦ ?_, lt_of_le_of_ne h₅ fun e ↦ ?_⟩
  · have := e₁ e (by linarith)
    nlinarith
  · have := e₂ e.symm (by linarith)
    linarith
  · have := e₃ e.symm (by linarith)
    rw [← e] at h₁
    linarith

/-- x + ay < 0，y < ax，2y - x < 3，x + y > -3，y > -2 の表す部分は，L，l，m の和集合の補集合の
連結成分。 -/
theorem connectedComponentIn_inner {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) {X : Plane}
    (hX : X 0 + a * X 1 < 0 ∧ X 1 < a * X 0 ∧ 2 * X 1 - X 0 < 3 ∧ -3 < X 0 + X 1 ∧ -2 < X 1) :
    connectedComponentIn (boundary a)ᶜ X =
      {X : Plane | X 0 + a * X 1 < 0 ∧ X 1 < a * X 0 ∧ 2 * X 1 - X 0 < 3 ∧
        -3 < X 0 + X 1 ∧ -2 < X 1} := by
  refine NyushiMath.connectedComponentIn_eq_of_isOpen ?_ isClosed_closure subset_closure ?_ ?_ ?_ hX
  · simp only [Set.ofPred_and]
    apply_rules [IsOpen.inter, isOpen_lt] <;> fun_prop
  · rintro Y ⟨h₁, h₂, h₃, h₄, h₅⟩ hY
    rcases mem_boundary_iff.1 hY with h | h | h
    · rcases (side_of_mem_L h).2.2.2 with h | h | h <;> linarith
    · linarith
    · linarith
  · rintro Y ⟨hY, hK⟩
    rw [closure_inner ha] at hK
    by_contra h
    exact hY (mem_boundary_of_edge ha hK h)
  · refine Convex.isPreconnected fun Y hY Z hZ s t hs ht hst ↦ ?_
    obtain ⟨y₁, y₂, y₃, y₄, y₅⟩ := hY
    obtain ⟨z₁, z₂, z₃, z₄, z₅⟩ := hZ
    obtain rfl : t = 1 - s := by linarith
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    -- 1次式 f，g の値がともに正なら，s : (1 - s) に内分した値も正。
    have key : ∀ f g : ℝ, 0 < f → 0 < g → 0 < s * f + (1 - s) * g := fun f g hf hg ↦ by
      rcases hs.eq_or_lt with rfl | hs
      · simpa using hg
      · exact add_pos_of_pos_of_nonneg (mul_pos hs hf) (mul_nonneg ht hg.le)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith [key _ _ (sub_pos.2 y₁) (sub_pos.2 z₁)]
    · linarith [key _ _ (sub_pos.2 y₂) (sub_pos.2 z₂)]
    · linarith [key _ _ (sub_pos.2 y₃) (sub_pos.2 z₃)]
    · linarith [key _ _ (sub_pos.2 y₄) (sub_pos.2 z₄)]
    · linarith [key _ _ (sub_pos.2 y₅) (sub_pos.2 z₅)]

/-- x + ay ≤ 0，y ≤ ax，2y - x ≤ 3，x + y ≥ -3，y ≥ -2 の表す部分は有界。 -/
theorem isBounded_inner {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) :
    Bornology.IsBounded {X : Plane | X 0 + a * X 1 ≤ 0 ∧ X 1 ≤ a * X 0 ∧ 2 * X 1 - X 0 ≤ 3 ∧
      -3 ≤ X 0 + X 1 ∧ -2 ≤ X 1} := by
  obtain ⟨ha₁, ha₂⟩ := ha
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 6)).subset ?_
  rintro X ⟨h₁, h₂, h₃, h₄, h₅⟩
  have b₁ : -3 ≤ X 0 := by linarith
  have b₂ : X 1 ≤ 3 := by nlinarith
  have b₃ : X 0 ≤ 3 := by nlinarith
  rw [mem_closedBall_zero_iff, NyushiMath.norm_eq_fin_two]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩

/-- 原点から見て L より外側の点：2y - x，x + y，y のどれかについて 2y - x ≥ 3，x + y ≤ -3，y ≤ -2 が
成り立つ L，l，m 上にない点からは，原点と反対の向きにいくらでも遠くへ行ける。 -/
theorem not_isBounded_of_outside {a : ℝ} {X : Plane} (hX : X ∉ boundary a)
    (h : 3 ≤ 2 * X 1 - X 0 ∨ X 0 + X 1 ≤ -3 ∨ X 1 ≤ -2) :
    ¬ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ X) := by
  refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul (v := X) ?_ fun t ht hY ↦ ?_
  · rintro rfl
    norm_num at h
  · rcases ht.eq_or_lt with rfl | ht
    · rw [zero_smul, add_zero] at hY
      exact hX hY
    rw [mem_boundary_iff] at hX hY
    push Not at hX
    obtain ⟨-, hl, hm⟩ := hX
    have hpos : 0 < 1 + t := by linarith
    rcases hY with hY | hY | hY
    · obtain ⟨h₁, h₂, h₃, -⟩ := side_of_mem_L hY
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h₁ h₂ h₃
      rcases h with h | h | h <;> nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hY
      exact hl (mul_left_cancel₀ hpos.ne' (by linear_combination hY))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hY
      exact hm (mul_left_cancel₀ hpos.ne' (by linear_combination hY))

/-- 原点から見て L より内側（2y - x < 3，x + y > -3，y > -2）にある L，l，m 上にない点 X は，
0 < s ≤ 1 のとき sX と同じ連結成分にある（L，l，m を横切らずに原点のいくらでも近くへ行ける）。 -/
theorem connectedComponentIn_smul {a : ℝ} {X : Plane} (hX : X ∉ boundary a)
    (h₁ : 2 * X 1 - X 0 < 3) (h₂ : -3 < X 0 + X 1) (h₃ : -2 < X 1) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) :
    connectedComponentIn (boundary a)ᶜ (s • X) = connectedComponentIn (boundary a)ᶜ X := by
  have hc : IsPreconnected ((fun r : ℝ ↦ r • X) '' Set.Ioc 0 1) :=
    isPreconnected_Ioc.image _ (by fun_prop)
  have hsub : (fun r : ℝ ↦ r • X) '' Set.Ioc 0 1 ⊆ (boundary a)ᶜ := by
    rintro _ ⟨r, ⟨hr₀, hr₁⟩, rfl⟩ hY
    rw [mem_boundary_iff] at hX hY
    push Not at hX
    obtain ⟨-, hl, hm⟩ := hX
    rcases hY with hY | hY | hY
    · have := (side_of_mem_L hY).2.2.2
      simp only [PiLp.smul_apply, smul_eq_mul] at this
      rcases this with h | h | h <;> nlinarith
    · simp only [PiLp.smul_apply, smul_eq_mul] at hY
      exact hl (mul_left_cancel₀ hr₀.ne' (by linear_combination hY))
    · simp only [PiLp.smul_apply, smul_eq_mul] at hY
      exact hm (mul_left_cancel₀ hr₀.ne' (by linear_combination hY))
  exact (connectedComponentIn_eq (hc.subset_connectedComponentIn ⟨1, by simp, by simp⟩ hsub
    ⟨s, ⟨hs₀, hs₁⟩, rfl⟩)).symm

/-- l，m で分けられた4つの部分のうち x + ay < 0，y < ax 以外の3つでは，L より内側の点からも，
原点の近くへ行ってから l か m に平行に進めば，L，l，m を横切らずにいくらでも遠くへ行ける。 -/
theorem not_isBounded_of_inside {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) {X : Plane}
    (hX : X ∉ boundary a) (h₁ : 2 * X 1 - X 0 < 3) (h₂ : -3 < X 0 + X 1) (h₃ : -2 < X 1)
    (h : ¬ (X 0 + a * X 1 < 0 ∧ X 1 < a * X 0)) :
    ¬ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ X) := by
  obtain ⟨ha₁, ha₂⟩ := ha
  -- 原点に近い点 sX（座標の絶対値が 1/8 以下）をとる。
  obtain ⟨s, hs₀, hs₁, hx, hy⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ |s * X 0| ≤ 1 / 8 ∧
      |s * X 1| ≤ 1 / 8 := by
    have hp : 0 < 8 * (1 + |X 0| + |X 1|) := by positivity
    refine ⟨1 / (8 * (1 + |X 0| + |X 1|)), by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one hp]
      linarith [abs_nonneg (X 0), abs_nonneg (X 1)]
    all_goals
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ hp (by norm_num)]
      linarith [abs_nonneg (X 0), abs_nonneg (X 1)]
  rw [← connectedComponentIn_smul hX h₁ h₂ h₃ hs₀ hs₁]
  rw [abs_le] at hx hy
  rw [mem_boundary_iff] at hX
  push Not at hX
  obtain ⟨-, hl, hm⟩ := hX
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  by_cases hm' : X 0 + a * X 1 < 0
  · -- 左上の部分：m に平行に，向き (-a, 1) へ進む。
    have hl' : a * X 0 < X 1 := lt_of_le_of_ne (not_lt.1 fun h' ↦ h ⟨hm', h'⟩) hl.symm
    have k₁ := mul_neg_of_pos_of_neg hs₀ hm'
    have k₂ := mul_pos hs₀ (sub_pos.2 hl')
    refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul (v := !₂[-a, 1])
      (fun h ↦ by simpa using congrArg (fun Y : Plane ↦ Y 1) h) fun t ht hY ↦ ?_
    rw [mem_boundary_iff, mem_L_iff] at hY
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hY
    rcases hY with (⟨e, e₁, e₂⟩ | ⟨e, e₁, e₂⟩ | ⟨e, e₁, e₂⟩) | e | e
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith [mul_nonneg ht (sq_nonneg a)]
    · nlinarith
  · -- 右側の部分：l に平行に，向き (1, a) へ進む。
    have hm'' : 0 < X 0 + a * X 1 := lt_of_le_of_ne (not_lt.1 hm') hm.symm
    have k₁ := mul_pos hs₀ hm''
    refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul (v := !₂[1, a])
      (fun h ↦ by simpa using congrArg (fun Y : Plane ↦ Y 0) h) fun t ht hY ↦ ?_
    rw [mem_boundary_iff, mem_L_iff] at hY
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hY
    rcases hY with (⟨e, e₁, e₂⟩ | ⟨e, e₁, e₂⟩ | ⟨e, e₁, e₂⟩) | e | e
    · linarith
    · linarith
    · nlinarith
    · exact hl (mul_left_cancel₀ hs₀.ne' (by linear_combination e))
    · nlinarith [mul_nonneg ht (sq_nonneg a)]

/-- 囲まれた部分は，x + ay ≤ 0，y ≤ ax，2y - x ≤ 3，x + y ≥ -3，y ≥ -2 の表す部分
（l，m の左下の角の内部で，L より原点側の部分）。 -/
theorem region_eq {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) :
    region a = {X : Plane | X 0 + a * X 1 ≤ 0 ∧ X 1 ≤ a * X 0 ∧ 2 * X 1 - X 0 ≤ 3 ∧
      -3 ≤ X 0 + X 1 ∧ -2 ≤ X 1} := by
  rw [region, ← closure_inner ha]
  congr 1
  ext X
  constructor
  · rintro ⟨hX, hb⟩
    by_contra h
    by_cases ho : 3 ≤ 2 * X 1 - X 0 ∨ X 0 + X 1 ≤ -3 ∨ X 1 ≤ -2
    · exact not_isBounded_of_outside hX ho hb
    · push Not at ho
      obtain ⟨h₁, h₂, h₃⟩ := ho
      exact not_isBounded_of_inside ha hX h₁ h₂ h₃ (fun h' ↦ h ⟨h'.1, h'.2, h₁, h₂, h₃⟩) hb
  · intro hX
    have hc := connectedComponentIn_inner ha hX
    refine ⟨connectedComponentIn_nonempty_iff.1 ⟨X, hc ▸ hX⟩, hc ▸ (isBounded_inner ha).subset ?_⟩
    rw [← closure_inner ha]
    exact subset_closure

/-- 原点 O と，O のまわりに反時計回りに並ぶ2点 P(p, q)，Q(r, s)（ps - rq > 0）を頂点とする三角形の点は，
直線 OP，OQ，PQ についての3つの不等式で表される。 -/
theorem mem_triangle_iff {p q r s : ℝ} (hd : 0 < p * s - r * q) {X : Plane} :
    X ∈ convexHull ℝ {0, (!₂[p, q] : Plane), !₂[r, s]} ↔
      0 ≤ X 0 * s - r * X 1 ∧ 0 ≤ p * X 1 - X 0 * q ∧
        (X 0 * s - r * X 1) + (p * X 1 - X 0 * q) ≤ p * s - r * q := by
  rw [NyushiMath.mem_convexHull_triangle_zero_iff]
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_nonneg hu hd.le]
    · linarith [mul_nonneg hv hd.le]
    · linarith [mul_nonneg (sub_nonneg.2 huv) hd.le]
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨_, _, div_nonneg h₁ hd.le, div_nonneg h₂ hd.le, ?_, ?_⟩
    · rwa [← add_div, div_le_one hd]
    · have := hd.ne'
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff this] <;> ring

/-- 原点 O と P(p, q)，Q(r, s)（ps - rq > 0）を頂点とする三角形の面積は (ps - rq)/2。 -/
theorem area_triangle_of_pos {p q r s : ℝ} (hd : 0 < p * s - r * q) :
    (volume (convexHull ℝ {0, (!₂[p, q] : Plane), !₂[r, s]})).toReal = (p * s - r * q) / 2 := by
  rw [NyushiMath.area_triangle_origin_fin_two]
  simp [abs_of_pos hd]

/-- 原点を通る直線 ux + vy = 0 の両側にある2つのコンパクトな図形を合わせた図形の面積は，それぞれの面積の和。 -/
theorem area_union {T₁ T₂ : Set Plane} {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) (h₁ : IsCompact T₁)
    (h₂ : IsCompact T₂) (hs₁ : ∀ X ∈ T₁, u * X 0 + v * X 1 ≤ 0)
    (hs₂ : ∀ X ∈ T₂, 0 ≤ u * X 0 + v * X 1) :
    (volume (T₁ ∪ T₂)).toReal = (volume T₁).toReal + (volume T₂).toReal := by
  let f : Plane →ₗ[ℝ] ℝ :=
    u • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).toLinearMap +
      v • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).toLinearMap
  have hf (X : Plane) : f X = u * X 0 + v * X 1 := by simp [f]
  refine NyushiMath.volume_union_of_inter_subset_hyperplane volume h₁ h₂ (f := f) ?_ 0 ?_
  · intro h
    rcases huv with hu | hv
    · exact hu (by simpa [h] using (hf !₂[1, 0]).symm)
    · exact hv (by simpa [h] using (hf !₂[0, 1]).symm)
  · rintro X ⟨hX₁, hX₂⟩
    exact (hf X).trans (le_antisymm (hs₁ X hX₁) (hs₂ X hX₂))

/-- 三角形（3点の凸包）はコンパクト。 -/
theorem isCompact_triangle (P Q : Plane) : IsCompact (convexHull ℝ {0, P, Q}) :=
  (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

/-- (1) -1 ≤ a ≤ -1/2 のとき：l と L の交点 P は直線 2y - x = 3 上，m と L の交点 Q は直線
x + y = -3 上にあり，B(-3, 0) として S = △OPB + △OBQ。 -/
theorem S_eq_of_le {a : ℝ} (h₁ : -1 ≤ a) (h₂ : a ≤ -(1 / 2)) :
    S a = 9 * a / (2 * (2 * a - 1)) - 9 / (2 * (a - 1)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = 3 / (1 - 2 * a) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 3 / (1 - a) := ⟨_, rfl⟩
  have d₁ : 0 < 1 - 2 * a := by linarith
  have d₂ : 0 < 1 - a := by linarith
  have hk₀ : 0 < k := hk ▸ by positivity
  have hh₀ : 0 < h := hh ▸ by positivity
  have hk' : k * (1 - 2 * a) = 3 := by rw [hk, div_mul_cancel₀ _ d₁.ne']
  have hh' : h * (1 - a) = 3 := by rw [hh, div_mul_cancel₀ _ d₂.ne']
  have hka : 0 < k * -a := mul_pos hk₀ (by linarith)
  have D₁ : 0 < -k * 0 - -3 * -(a * k) := by linarith
  have D₂ : 0 < -3 * -h - a * h * 0 := by linarith
  have hT : region a = convexHull ℝ {0, (!₂[-k, -(a * k)] : Plane), !₂[-3, 0]} ∪
      convexHull ℝ {0, (!₂[-3, 0] : Plane), !₂[a * h, -h]} := by
    rw [region_eq ⟨h₁, by linarith⟩]
    ext X
    rw [Set.mem_union, mem_triangle_iff D₁, mem_triangle_iff D₂]
    -- 三角形を表す不等式を，直線 l，m，L の不等式に直す。
    have e₁ : -k * X 1 - X 0 * -(a * k) = k * (a * X 0 - X 1) := by ring
    have e₂ : -k * 0 - -3 * -(a * k) - (X 0 * 0 - -3 * X 1 + (-k * X 1 - X 0 * -(a * k))) =
        k * -a * (3 - (2 * X 1 - X 0)) := by linear_combination X 1 * hk'
    have e₃ : X 0 * -h - a * h * X 1 = h * -(X 0 + a * X 1) := by ring
    have e₄ : -3 * -h - a * h * 0 - (X 0 * -h - a * h * X 1 + (-3 * X 1 - X 0 * 0)) =
        h * (X 0 + X 1 - -3) := by linear_combination -X 1 * hh'
    rw [← sub_nonneg (a := -k * 0 - -3 * -(a * k)), e₂, e₁, ← sub_nonneg (a := -3 * -h - a * h * 0),
      e₄, e₃, mul_nonneg_iff_of_pos_left hk₀, mul_nonneg_iff_of_pos_left hka,
      mul_nonneg_iff_of_pos_left hh₀, mul_nonneg_iff_of_pos_left hh₀]
    constructor
    · rintro ⟨i₁, i₂, i₃, i₄, i₅⟩
      rcases le_total 0 (X 1) with hy | hy
      · exact .inl ⟨by linarith, by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith, by linarith⟩
    · rintro (⟨i₁, i₂, i₃⟩ | ⟨i₁, i₂, i₃⟩)
      · have hy : 0 ≤ X 1 := by linarith
        have hx : X 0 ≤ 0 := by nlinarith
        exact ⟨by nlinarith, by linarith, by linarith, by linarith, by linarith⟩
      · have hy : X 1 ≤ 0 := by linarith
        have hx : X 0 ≤ 0 := by nlinarith
        exact ⟨by linarith, by nlinarith, by linarith, by linarith, by nlinarith⟩
  rw [S, hT, area_union (u := 0) (v := -1) (.inr (by norm_num)) (isCompact_triangle _ _)
    (isCompact_triangle _ _)
    (fun X hX ↦ by linarith [((mem_triangle_iff D₁).1 hX).1])
    (fun X hX ↦ by linarith [((mem_triangle_iff D₂).1 hX).2.1]),
    area_triangle_of_pos D₁, area_triangle_of_pos D₂, hk, hh]
  have n₁ : 2 * a - 1 ≠ 0 := by linarith
  have n₂ : a - 1 ≠ 0 := by linarith
  have n₃ := d₁.ne'
  have n₄ := d₂.ne'
  field_simp
  ring

/-- 三角形 OCQ（C(-1, -2)，Q(2a, -2) は m と直線 y = -2 の交点）を表す不等式（-1/2 < a）。 -/
theorem mem_triangle_OCQ_iff {a : ℝ} (ha : -(1 / 2) < a) {X : Plane} :
    X ∈ convexHull ℝ {0, (!₂[-1, -2] : Plane), !₂[2 * a, -2]} ↔
      X 0 + a * X 1 ≤ 0 ∧ X 1 ≤ 2 * X 0 ∧ -2 ≤ X 1 := by
  have hp : 0 < 1 + 2 * a := by linarith
  rw [mem_triangle_iff (by linarith)]
  constructor
  · rintro ⟨i₁, i₂, i₃⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have : 0 ≤ (1 + 2 * a) * (X 1 + 2) := by linarith
    linarith [nonneg_of_mul_nonneg_right this hp]
  · rintro ⟨i₁, i₂, i₃⟩
    have := mul_nonneg hp.le (by linarith : 0 ≤ X 1 + 2)
    exact ⟨by linarith, by linarith, by linarith⟩

/-- 三角形 OCQ の面積は ½ · CQ · 2 = 2a + 1（-1/2 < a）。 -/
theorem area_triangle_OCQ {a : ℝ} (ha : -(1 / 2) < a) :
    (volume (convexHull ℝ {0, (!₂[-1, -2] : Plane), !₂[2 * a, -2]})).toReal = 2 * a + 1 := by
  rw [area_triangle_of_pos (by linarith)]
  ring

/-- (1) -1/2 < a < 0 のとき：l と L の交点 P は直線 2y - x = 3 上，m と L の交点 Q は直線 y = -2 上に
あり，B(-3, 0)，C(-1, -2) として S = △OPB + △OBC + △OCQ。 -/
theorem S_eq_of_neg {a : ℝ} (h₁ : -(1 / 2) < a) (h₂ : a < 0) :
    S a = 2 * a + 9 * a / (2 * (2 * a - 1)) + 4 := by
  obtain ⟨k, hk⟩ : ∃ k, k = 3 / (1 - 2 * a) := ⟨_, rfl⟩
  have d₁ : 0 < 1 - 2 * a := by linarith
  have hk₀ : 0 < k := hk ▸ by positivity
  have hk' : k * (1 - 2 * a) = 3 := by rw [hk, div_mul_cancel₀ _ d₁.ne']
  have hka : 0 < k * -a := mul_pos hk₀ (by linarith)
  have D₁ : 0 < -k * 0 - -3 * -(a * k) := by linarith
  have D₂ : (0 : ℝ) < -3 * -2 - -1 * 0 := by norm_num
  have t₁ (X : Plane) : X ∈ convexHull ℝ {0, (!₂[-k, -(a * k)] : Plane), !₂[-3, 0]} ↔
      0 ≤ X 1 ∧ X 1 ≤ a * X 0 ∧ 2 * X 1 - X 0 ≤ 3 := by
    have e₁ : -k * X 1 - X 0 * -(a * k) = k * (a * X 0 - X 1) := by ring
    have e₂ : -k * 0 - -3 * -(a * k) - (X 0 * 0 - -3 * X 1 + (-k * X 1 - X 0 * -(a * k))) =
        k * -a * (3 - (2 * X 1 - X 0)) := by linear_combination X 1 * hk'
    rw [mem_triangle_iff D₁, ← sub_nonneg (a := -k * 0 - -3 * -(a * k)), e₂, e₁,
      mul_nonneg_iff_of_pos_left hk₀, mul_nonneg_iff_of_pos_left hka, sub_nonneg]
    constructor <;> rintro ⟨i₁, i₂, i₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have t₂ (X : Plane) : X ∈ convexHull ℝ {0, (!₂[-3, 0] : Plane), !₂[-1, -2]} ↔
      2 * X 0 ≤ X 1 ∧ X 1 ≤ 0 ∧ -3 ≤ X 0 + X 1 := by
    rw [mem_triangle_iff D₂]
    constructor <;> rintro ⟨i₁, i₂, i₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hT : region a = (convexHull ℝ {0, (!₂[-k, -(a * k)] : Plane), !₂[-3, 0]} ∪
      convexHull ℝ {0, (!₂[-3, 0] : Plane), !₂[-1, -2]}) ∪
      convexHull ℝ {0, (!₂[-1, -2] : Plane), !₂[2 * a, -2]} := by
    rw [region_eq ⟨by linarith, by linarith⟩]
    ext X
    rw [Set.mem_union, Set.mem_union, t₁, t₂, mem_triangle_OCQ_iff h₁]
    constructor
    · rintro ⟨i₁, i₂, i₃, i₄, i₅⟩
      rcases le_total 0 (X 1) with hy | hy
      · exact .inl (.inl ⟨hy, i₂, i₃⟩)
      · rcases le_total (2 * X 0) (X 1) with hx | hx
        · exact .inl (.inr ⟨hx, hy, i₄⟩)
        · exact .inr ⟨i₁, hx, i₅⟩
    · rintro ((⟨i₁, i₂, i₃⟩ | ⟨i₁, i₂, i₃⟩) | ⟨i₁, i₂, i₃⟩)
      · have hx : X 0 ≤ 0 := by nlinarith
        exact ⟨by nlinarith, i₂, i₃, by linarith, by linarith⟩
      · exact ⟨by nlinarith, by nlinarith, by linarith, i₃, by linarith⟩
      · have hy : X 1 ≤ 0 := by nlinarith
        have hx : X 0 ≤ 0 := by nlinarith
        exact ⟨i₁, by nlinarith, by linarith, by linarith, i₃⟩
  rw [S, hT, area_union (u := 2) (v := -1) (.inl (by norm_num))
    ((isCompact_triangle _ _).union (isCompact_triangle _ _)) (isCompact_triangle _ _) ?_
    (fun X hX ↦ by linarith [((mem_triangle_OCQ_iff h₁).1 hX).2.1]),
    area_union (u := 0) (v := -1) (.inr (by norm_num)) (isCompact_triangle _ _)
    (isCompact_triangle _ _) (fun X hX ↦ by linarith [((t₁ X).1 hX).1])
    (fun X hX ↦ by linarith [((t₂ X).1 hX).2.1]),
    area_triangle_of_pos D₁, area_triangle_of_pos D₂, area_triangle_OCQ h₁, hk]
  · have n₁ : 2 * a - 1 ≠ 0 := by linarith
    have n₃ := d₁.ne'
    field_simp
    ring
  · rintro X (hX | hX)
    · obtain ⟨i₁, i₂, -⟩ := (t₁ X).1 hX
      have hx : X 0 ≤ 0 := by nlinarith
      linarith
    · linarith [((t₂ X).1 hX).1]

/-- (1) 0 ≤ a ≤ 1/2 のとき：l と L の交点 P は直線 x + y = -3 上，m と L の交点 Q は直線 y = -2 上に
あり，C(-1, -2) として S = △OPC + △OCQ。 -/
theorem S_eq_of_nonneg {a : ℝ} (h₁ : 0 ≤ a) (h₂ : a ≤ 1 / 2) :
    S a = 2 * a - 9 * a / (2 * (a + 1)) + 4 := by
  obtain ⟨g, hg⟩ : ∃ g, g = 3 / (a + 1) := ⟨_, rfl⟩
  have d₁ : 0 < a + 1 := by linarith
  have hg₀ : 0 < g := hg ▸ by positivity
  have hg' : g * (a + 1) = 3 := by rw [hg, div_mul_cancel₀ _ d₁.ne']
  have hga : 0 < g * (2 - a) := mul_pos hg₀ (by linarith)
  have ha : -(1 / 2) < a := by linarith
  have D₁ : 0 < -g * -2 - -1 * -(a * g) := by linarith
  have t₁ (X : Plane) : X ∈ convexHull ℝ {0, (!₂[-g, -(a * g)] : Plane), !₂[-1, -2]} ↔
      2 * X 0 ≤ X 1 ∧ X 1 ≤ a * X 0 ∧ -3 ≤ X 0 + X 1 := by
    have e₁ : -g * X 1 - X 0 * -(a * g) = g * (a * X 0 - X 1) := by ring
    have e₂ : -g * -2 - -1 * -(a * g) - (X 0 * -2 - -1 * X 1 + (-g * X 1 - X 0 * -(a * g))) =
        g * (2 - a) * ((X 0 + X 1 - -3) / 3) := by
      linear_combination -((2 * X 0 - X 1) / 3) * hg'
    rw [mem_triangle_iff D₁, ← sub_nonneg (a := -g * -2 - -1 * -(a * g)), e₂, e₁,
      mul_nonneg_iff_of_pos_left hg₀, mul_nonneg_iff_of_pos_left hga]
    constructor <;> rintro ⟨i₁, i₂, i₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hT : region a = convexHull ℝ {0, (!₂[-g, -(a * g)] : Plane), !₂[-1, -2]} ∪
      convexHull ℝ {0, (!₂[-1, -2] : Plane), !₂[2 * a, -2]} := by
    rw [region_eq ⟨by linarith, h₂⟩]
    ext X
    rw [Set.mem_union, t₁, mem_triangle_OCQ_iff ha]
    constructor
    · rintro ⟨i₁, i₂, i₃, i₄, i₅⟩
      rcases le_total (2 * X 0) (X 1) with hx | hx
      · exact .inl ⟨hx, i₂, i₄⟩
      · exact .inr ⟨i₁, hx, i₅⟩
    · rintro (⟨i₁, i₂, i₃⟩ | ⟨i₁, i₂, i₃⟩)
      · have hx : X 0 ≤ 0 := by nlinarith
        have hy : X 1 ≤ 0 := by nlinarith
        exact ⟨by nlinarith, i₂, by linarith, i₃, by linarith⟩
      · have hy : X 1 ≤ 0 := by nlinarith
        exact ⟨i₁, by nlinarith, by linarith, by linarith, i₃⟩
  rw [S, hT, area_union (u := 2) (v := -1) (.inl (by norm_num)) (isCompact_triangle _ _)
    (isCompact_triangle _ _) (fun X hX ↦ by linarith [((t₁ X).1 hX).1])
    (fun X hX ↦ by linarith [((mem_triangle_OCQ_iff ha).1 hX).2.1]),
    area_triangle_of_pos D₁, area_triangle_OCQ ha, hg]
  have n₁ := d₁.ne'
  field_simp
  ring

/-- (1) S は，-1 ≤ a ≤ -1/2 のとき 9a/(2(2a - 1)) - 9/(2(a - 1))，-1/2 < a ≤ 0 のとき
2a + 9a/(2(2a - 1)) + 4，0 < a ≤ 1/2 のとき 2a - 9a/(2(a + 1)) + 4。 -/
theorem part1 {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) :
    S a =
      if a ≤ -(1 / 2) then 9 * a / (2 * (2 * a - 1)) - 9 / (2 * (a - 1))
      else if a ≤ 0 then 2 * a + 9 * a / (2 * (2 * a - 1)) + 4
      else 2 * a - 9 * a / (2 * (a + 1)) + 4 := by
  obtain ⟨h₁, h₂⟩ := ha
  split_ifs with h h'
  · exact S_eq_of_le h₁ h
  · rcases h'.eq_or_lt with rfl | h'
    · rw [S_eq_of_nonneg le_rfl h₂]
      norm_num
    · exact S_eq_of_neg (not_le.1 h) h'
  · exact S_eq_of_nonneg (not_le.1 h').le h₂

/-- (1) の場合分けの境目 a = -1/2，0 も含めて，-1/2 ≤ a ≤ 0 のとき S = 2a + 9a/(2(2a - 1)) + 4。 -/
theorem S_eq_of_mid {a : ℝ} (h₁ : -(1 / 2) ≤ a) (h₂ : a ≤ 0) :
    S a = 2 * a + 9 * a / (2 * (2 * a - 1)) + 4 := by
  rcases h₁.eq_or_lt with rfl | h₁
  · rw [S_eq_of_le (by norm_num) le_rfl]
    norm_num
  rcases h₂.eq_or_lt with rfl | h₂
  · rw [S_eq_of_nonneg le_rfl (by norm_num)]
    norm_num
  · exact S_eq_of_neg h₁ h₂

/-- 9a/(2(2a - 1)) の導関数は -9/(2(2a - 1)²)（a < 1/2）。 -/
theorem hasDerivAt_frac {a : ℝ} (ha : a < 1 / 2) :
    HasDerivAt (fun a : ℝ ↦ 9 * a / (2 * (2 * a - 1))) (-9 / (2 * (2 * a - 1) ^ 2)) a := by
  have h : 2 * a - 1 ≠ 0 := by linarith
  convert ((hasDerivAt_id' a).const_mul 9).fun_div
    ((((hasDerivAt_id' a).const_mul 2).sub_const 1).const_mul 2) (mul_ne_zero two_ne_zero h) using 1
  field_simp
  ring

/-- -1 ≤ a ≤ -1/2 で S は増加する：dS/da = 9a(3a - 2)/(2(2a - 1)²(a - 1)²) > 0。 -/
theorem strictMonoOn_left : StrictMonoOn S (Set.Icc (-1) (-(1 / 2))) := by
  have hd : ∀ a : ℝ, a ≤ -(1 / 2) →
      HasDerivAt (fun a : ℝ ↦ 9 * a / (2 * (2 * a - 1)) - 9 / (2 * (a - 1)))
        (9 * (a * (3 * a - 2)) / (2 * ((2 * a - 1) ^ 2 * (a - 1) ^ 2))) a := fun a ha ↦ by
    have h : a - 1 ≠ 0 := by linarith
    have h' : 2 * a - 1 ≠ 0 := by linarith
    have h'' : a * 2 - 1 ≠ 0 := by linarith
    convert (hasDerivAt_frac (by linarith : a < 1 / 2)).fun_sub
      ((hasDerivAt_const a (9 : ℝ)).fun_div
      (((hasDerivAt_id' a).sub_const 1).const_mul 2) (mul_ne_zero two_ne_zero h)) using 1
    field_simp
    ring
  refine StrictMonoOn.congr (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun a ha ↦ (hd a ha.2).continuousAt.continuousWithinAt) fun a ha ↦ ?_)
    fun a ha ↦ (S_eq_of_le ha.1 ha.2).symm
  rw [interior_Icc] at ha
  rw [(hd a ha.2.le).deriv]
  have h₁ : 0 < a * (3 * a - 2) := mul_pos_of_neg_of_neg (by linarith [ha.2]) (by linarith [ha.2])
  have h₂ : 0 < (2 * a - 1) ^ 2 := sq_pos_of_neg (by linarith [ha.2])
  have h₃ : 0 < (a - 1) ^ 2 := sq_pos_of_neg (by linarith [ha.2])
  positivity

/-- -1/2 ≤ a ≤ 0 で dS/da = (4a + 1)(4a - 5)/(2(2a - 1)²)。 -/
theorem hasDerivAt_mid {a : ℝ} (ha : a ≤ 0) :
    HasDerivAt (fun a : ℝ ↦ 2 * a + 9 * a / (2 * (2 * a - 1)) + 4)
      ((4 * a + 1) * (4 * a - 5) / (2 * (2 * a - 1) ^ 2)) a := by
  have h : 2 * a - 1 ≠ 0 := by linarith
  have h' : a * 2 - 1 ≠ 0 := by linarith
  convert (((hasDerivAt_id' a).const_mul 2).fun_add
    (hasDerivAt_frac (by linarith : a < 1 / 2))).add_const 4 using 1
  field_simp
  ring

/-- -1/2 ≤ a ≤ -1/4 で S は増加する。 -/
theorem strictMonoOn_mid : StrictMonoOn S (Set.Icc (-(1 / 2)) (-(1 / 4))) := by
  refine StrictMonoOn.congr (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun a ha ↦ (hasDerivAt_mid (by linarith [ha.2])).continuousAt.continuousWithinAt)
    fun a ha ↦ ?_)
    fun a ha ↦ (S_eq_of_mid ha.1 (by linarith [ha.2])).symm
  rw [interior_Icc] at ha
  rw [(hasDerivAt_mid (by linarith [ha.2])).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (by linarith [ha.2]) (by linarith [ha.2]))
    (mul_pos two_pos (sq_pos_of_neg (by linarith [ha.2])))

/-- -1/4 ≤ a ≤ 0 で S は減少する。 -/
theorem strictAntiOn_mid : StrictAntiOn S (Set.Icc (-(1 / 4)) 0) := by
  refine StrictAntiOn.congr (strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun a ha ↦ (hasDerivAt_mid ha.2).continuousAt.continuousWithinAt) fun a ha ↦ ?_)
    fun a ha ↦ (S_eq_of_mid (by linarith [ha.1]) ha.2).symm
  rw [interior_Icc] at ha
  rw [(hasDerivAt_mid ha.2.le).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [ha.1]) (by linarith [ha.2]))
    (mul_pos two_pos (sq_pos_of_neg (by linarith [ha.2])))

/-- 0 ≤ a ≤ 1/2 で S は減少する：dS/da = (2a + 5)(2a - 1)/(2(a + 1)²) ≤ 0。 -/
theorem strictAntiOn_right : StrictAntiOn S (Set.Icc 0 (1 / 2)) := by
  have hd : ∀ a : ℝ, 0 ≤ a → HasDerivAt (fun a : ℝ ↦ 2 * a - 9 * a / (2 * (a + 1)) + 4)
      ((2 * a + 5) * (2 * a - 1) / (2 * (a + 1) ^ 2)) a := fun a ha ↦ by
    have h : a + 1 ≠ 0 := by linarith
    convert (((hasDerivAt_id' a).const_mul 2).fun_sub (((hasDerivAt_id' a).const_mul 9).fun_div
      (((hasDerivAt_id' a).add_const 1).const_mul 2) (mul_ne_zero two_ne_zero h))).add_const 4
      using 1
    field_simp
    ring
  refine StrictAntiOn.congr (strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun a ha ↦ (hd a ha.1).continuousAt.continuousWithinAt) fun a ha ↦ ?_)
    fun a ha ↦ (S_eq_of_nonneg ha.1 ha.2).symm
  rw [interior_Icc] at ha
  rw [(hd a ha.1.le).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [ha.1]) (by linarith [ha.2]))
    (mul_pos two_pos (pow_pos (by linarith [ha.1]) 2))

/-- S(-1) = 15/4，S(-1/4) = 17/4，S(1/2) = 7/2。 -/
theorem S_values : S (-1) = 15 / 4 ∧ S (-(1 / 4)) = 17 / 4 ∧ S (1 / 2) = 7 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [S_eq_of_le le_rfl (by norm_num)]
    norm_num
  · rw [S_eq_of_neg (by norm_num) (by norm_num)]
    norm_num
  · rw [S_eq_of_nonneg (by norm_num) le_rfl]
    norm_num

/-- -1/4 以外の点での S の値が 17/4 より小さく，1/2 以外の点での値が 7/2 より大きければ，最大値・最小値と
それらをとる a が決まる。 -/
theorem extrema_of_lt
    (hM : ∀ a ∈ Set.Icc (-1 : ℝ) (1 / 2), a ≠ -(1 / 4) → S a < 17 / 4)
    (hm : ∀ a ∈ Set.Icc (-1 : ℝ) (1 / 2), a ≠ 1 / 2 → 7 / 2 < S a) :
    IsGreatest (S '' Set.Icc (-1) (1 / 2)) (17 / 4) ∧ maximizers = {-(1 / 4)} ∧
      IsLeast (S '' Set.Icc (-1) (1 / 2)) (7 / 2) ∧ minimizers = {1 / 2} := by
  obtain ⟨-, v₁, v₂⟩ := S_values
  have m₁ : (-(1 / 4) : ℝ) ∈ Set.Icc (-1 : ℝ) (1 / 2) := by constructor <;> norm_num
  have m₂ : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hG : IsGreatest (S '' Set.Icc (-1) (1 / 2)) (17 / 4) := by
    refine ⟨⟨_, m₁, v₁⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rcases eq_or_ne a (-(1 / 4)) with rfl | h
    · exact v₁.le
    · exact (hM a ha h).le
  have hL : IsLeast (S '' Set.Icc (-1) (1 / 2)) (7 / 2) := by
    refine ⟨⟨_, m₂, v₂⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rcases eq_or_ne a (1 / 2) with rfl | h
    · exact v₂.ge
    · exact (hm a ha h).le
  refine ⟨hG, ?_, hL, ?_⟩
  · ext a
    constructor
    · rintro ⟨ha, h⟩
      by_contra hne
      exact (hM a ha hne).ne (h.unique hG)
    · rintro rfl
      exact ⟨m₁, v₁ ▸ hG⟩
  · ext a
    constructor
    · rintro ⟨ha, h⟩
      by_contra hne
      exact (hm a ha hne).ne' (h.unique hL)
    · rintro rfl
      exact ⟨m₂, v₂ ▸ hL⟩

/-- (2) S は a = -1/4 のときだけ最大値 17/4 をとり，a = 1/2 のときだけ最小値 7/2 をとる。 -/
theorem part2 :
    IsGreatest (S '' Set.Icc (-1) (1 / 2)) (17 / 4) ∧ maximizers = {-(1 / 4)} ∧
      IsLeast (S '' Set.Icc (-1) (1 / 2)) (7 / 2) ∧ minimizers = {1 / 2} := by
  -- 増減表：S は -1 ≤ a ≤ -1/4 で増加し，-1/4 ≤ a ≤ 1/2 で減少する。
  have h₁ : StrictMonoOn S (Set.Icc (-1) (-(1 / 4))) := by
    have := strictMonoOn_left.union strictMonoOn_mid (c := -(1 / 2))
      (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
    rwa [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  have h₂ : StrictAntiOn S (Set.Icc (-(1 / 4)) (1 / 2)) := by
    have := strictAntiOn_mid.union strictAntiOn_right (c := 0)
      (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
    rwa [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  obtain ⟨v₀, v₁, v₂⟩ := S_values
  refine extrema_of_lt (fun a ha hne ↦ ?_) fun a ha hne ↦ ?_
  · exact v₁ ▸ NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc h₁ h₂
      (by constructor <;> norm_num) ha hne
  · rcases ha.1.eq_or_lt with rfl | h
    · rw [v₀]
      norm_num
    · have := NyushiMath.min_lt_of_strictMonoOn_of_strictAntiOn h₁ h₂
        ⟨h, lt_of_le_of_ne ha.2 hne⟩
      rw [v₀, v₂] at this
      norm_num at this
      linarith

namespace Alt.AMGM

/-- -1/2 ≤ a ≤ 0 のとき，相加平均・相乗平均の関係より
S = 29/4 - {(1 - 2a) + (9/4)/(1 - 2a)} ≤ 29/4 - 3 = 17/4。等号は 1 - 2a = 3/2，つまり
a = -1/4 のときだけ成り立つ。 -/
theorem S_lt_of_mid {a : ℝ} (h₁ : -(1 / 2) ≤ a) (h₂ : a ≤ 0) (hne : a ≠ -(1 / 4)) :
    S a < 17 / 4 := by
  have ht : 0 < 1 - 2 * a := by linarith
  have hS : S a = 29 / 4 - ((1 - 2 * a) + 9 / 4 / (1 - 2 * a)) := by
    rw [S_eq_of_mid h₁ h₂]
    have h : 2 * a - 1 ≠ 0 := by linarith
    have h' := ht.ne'
    field_simp
    ring
  have hsq : 0 < (1 - 2 * a - 3 / 2) ^ 2 := by
    refine sq_pos_of_ne_zero fun h ↦ hne ?_
    linarith
  have : 3 < (1 - 2 * a) + 9 / 4 / (1 - 2 * a) := by
    rw [← sub_pos, show (1 - 2 * a) + 9 / 4 / (1 - 2 * a) - 3 =
      (1 - 2 * a - 3 / 2) ^ 2 / (1 - 2 * a) by have := ht.ne'; field_simp; ring]
    positivity
  linarith

/-- -1/2 ≤ a ≤ 0 のとき 4 ≤ S（S - 4 = a(8a + 5)/(2(2a - 1))）。 -/
theorem four_le_S_of_mid {a : ℝ} (h₁ : -(1 / 2) ≤ a) (h₂ : a ≤ 0) : 4 ≤ S a := by
  have h : 2 * a - 1 < 0 := by linarith
  have h' := h.ne
  rw [S_eq_of_mid h₁ h₂, ← sub_nonneg, show 2 * a + 9 * a / (2 * (2 * a - 1)) + 4 - 4 =
    a * (8 * a + 5) / (2 * (2 * a - 1)) by field_simp; ring]
  exact div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h₂ (by linarith)) (by linarith)

/-- -1 ≤ a ≤ -1/2 のとき 7/2 < S < 17/4（2a - 1 < 0，a - 1 < 0 で分母を払って比べる）。 -/
theorem S_mem_of_le {a : ℝ} (h₁ : -1 ≤ a) (h₂ : a ≤ -(1 / 2)) :
    7 / 2 < S a ∧ S a < 17 / 4 := by
  have hp : 0 < (2 * a - 1) * (a - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hS : S a = 9 * (a ^ 2 - 3 * a + 1) / (2 * ((2 * a - 1) * (a - 1))) := by
    rw [S_eq_of_le h₁ h₂]
    have h : 2 * a - 1 ≠ 0 := by linarith
    have h' : a - 1 ≠ 0 := by linarith
    have h'' : a * 2 - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hS, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

/-- 0 ≤ a ≤ 1/2 のとき 7/2 ≤ S < 17/4 で，7/2 となるのは a = 1/2 のときだけ
（S - 7/2 = (1 - 2a)²/(2(a + 1))，S - 4 = a(4a - 5)/(2(a + 1)) ≤ 0）。 -/
theorem S_mem_of_nonneg {a : ℝ} (h₁ : 0 ≤ a) (h₂ : a ≤ 1 / 2) :
    (a ≠ 1 / 2 → 7 / 2 < S a) ∧ S a < 17 / 4 := by
  have hp : 0 < a + 1 := by linarith
  have hp' := hp.ne'
  rw [S_eq_of_nonneg h₁ h₂]
  constructor
  · intro hne
    have hsq : 0 < (1 - 2 * a) ^ 2 := by
      refine sq_pos_of_ne_zero fun h ↦ hne ?_
      linarith
    rw [← sub_pos, show 2 * a - 9 * a / (2 * (a + 1)) + 4 - 7 / 2 =
      (1 - 2 * a) ^ 2 / (2 * (a + 1)) by field_simp; ring]
    positivity
  · have : a * (4 * a - 5) / (2 * (a + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₁ (by linarith)) (by linarith)
    rw [show a * (4 * a - 5) / (2 * (a + 1)) = 2 * a - 9 * a / (2 * (a + 1)) by
      field_simp; ring] at this
    linarith

/-- (2) 別解（相加平均・相乗平均の関係）：S は a = -1/4 のときだけ最大値 17/4 をとり，a = 1/2 のときだけ
最小値 7/2 をとる。 -/
theorem part2 :
    IsGreatest (S '' Set.Icc (-1) (1 / 2)) (17 / 4) ∧ maximizers = {-(1 / 4)} ∧
      IsLeast (S '' Set.Icc (-1) (1 / 2)) (7 / 2) ∧ minimizers = {1 / 2} := by
  refine extrema_of_lt (fun a ha hne ↦ ?_) fun a ha hne ↦ ?_
  · rcases le_total a (-(1 / 2)) with h | h
    · exact (S_mem_of_le ha.1 h).2
    rcases le_total a 0 with h' | h'
    · exact S_lt_of_mid h h' hne
    · exact (S_mem_of_nonneg h' ha.2).2
  · rcases le_total a (-(1 / 2)) with h | h
    · exact (S_mem_of_le ha.1 h).1
    rcases le_total a 0 with h' | h'
    · linarith [four_le_S_of_mid h h']
    · exact (S_mem_of_nonneg h' ha.2).1 hne

end Alt.AMGM

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem04
