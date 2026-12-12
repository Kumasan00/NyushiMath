module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Triangle

/-!
# 東北大学 2025年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateHumanities.Problem04

open MeasureTheory RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C: y = x² + 2。 -/
def C : Set Plane := {X | X 1 = X 0 ^ 2 + 2}

/-- 直線 l: y = (1/2)x - 1。 -/
def l : Set Plane := {X | X 1 = 1 / 2 * X 0 - 1}

/-- 直線 m：点 P を通り l に垂直な直線（P は l 上の点なので，l と P で垂直に交わる）。
ベクトル X - P が l 上の任意の2点 A, B を結ぶベクトル B - A と直交する点 X 全体。 -/
def m (P : Plane) : Set Plane := {X | ∀ A ∈ l, ∀ B ∈ l, ⟪X - P, B - A⟫ = 0}

/-- 点 Q の定め方：m と C の共有点が2つある場合は直線 l に近い方，1つのみの場合はその共有点。 -/
def IsQ (P Q : Plane) : Prop :=
  (∃ R, R ≠ Q ∧ m P ∩ C = ({Q, R} : Set Plane) ∧ Metric.infDist Q l < Metric.infDist R l) ∨
    m P ∩ C = {Q}

/-- (2) の対象：P が l 上を x 座標 4/5 ≤ x ≤ 12/5 の範囲（(1) の値を代入）で動くとき，
線分 PQ が通過してできる図形。 -/
def swept : Set Plane :=
  {X | ∃ P ∈ l, P 0 ∈ Set.Icc (4 / 5) (12 / 5) ∧ ∃ Q, IsQ P Q ∧ X ∈ segment ℝ P Q}

/-- P が l 上の点のとき，m は P を通り傾き -2 の直線：X ∈ m ↔ y + 2x = (5/2)a - 1
（a は P の x 座標）。 -/
theorem mem_m {P : Plane} (hP : P ∈ l) (X : Plane) :
    X ∈ m P ↔ X 1 + 2 * X 0 = 5 / 2 * P 0 - 1 := by
  simp only [m, l, Set.mem_ofPred_eq] at hP ⊢
  constructor
  · intro h
    have := h !₂[0, -1] (by simp) !₂[2, 0] (by simp)
    simp [PiLp.inner_apply, Fin.sum_univ_two] at this
    linarith
  · intro h A hA B hB
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination (B 1 - A 1) * h - (B 1 - A 1) * hP + 2 * (P 0 - X 0) * hB -
      2 * (P 0 - X 0) * hA

/-- m と C の共有点：x² + 2 = -2x + (5/2)a - 1 より (x + 1)² = (5/2)a - 2，y = x² + 2。 -/
theorem mem_m_inter_C {P : Plane} (hP : P ∈ l) (X : Plane) :
    X ∈ m P ∩ C ↔ (X 0 + 1) ^ 2 = 5 / 2 * P 0 - 2 ∧ X 1 = X 0 ^ 2 + 2 := by
  rw [Set.mem_inter_iff, mem_m hP]
  simp only [C, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 - h2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 + h2, h2⟩

/-- C の傾き -2 の接線は点 Q₁(-1, 3) での接線 y = -2x + 1（x² + 2 - (-2x + 1) = (x + 1)²）。
m（傾き -2，y 切片 (5/2)a - 1）が C と共有点をもつのは，m の y 切片がこの接線の y 切片 1
以上のとき。 -/
theorem inter_nonempty_iff {P : Plane} (hP : P ∈ l) :
    (m P ∩ C).Nonempty ↔ 1 ≤ 5 / 2 * P 0 - 1 := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨h1, -⟩ := (mem_m_inter_C hP X).1 hX
    nlinarith [sq_nonneg (X 0 + 1)]
  · intro h
    refine ⟨!₂[-1 + √(5 / 2 * P 0 - 2), (-1 + √(5 / 2 * P 0 - 2)) ^ 2 + 2], ?_⟩
    rw [mem_m_inter_C hP]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_add_cancel_comm, and_true]
    exact Real.sq_sqrt (by linarith)

/-- (1) P が l 上の x 座標 12/5 以下の点で，m と C が共有点をもつような P の x 座標 a の
とり得る値の範囲は 4/5 ≤ a ≤ 12/5。 -/
theorem part1 (a : ℝ) :
    (∃ P ∈ l, P 0 ≤ 12 / 5 ∧ (m P ∩ C).Nonempty ∧ P 0 = a) ↔ a ∈ Set.Icc (4 / 5) (12 / 5) := by
  constructor
  · rintro ⟨P, hP, hle, hne, rfl⟩
    exact ⟨by linarith [(inter_nonempty_iff hP).1 hne], hle⟩
  · rintro ⟨h1, h2⟩
    have hP : (!₂[a, 1 / 2 * a - 1] : Plane) ∈ l := by simp [l]
    refine ⟨_, hP, by simpa using h2, (inter_nonempty_iff hP).2 ?_, by simp⟩
    simp only [Fin.isValue, Matrix.cons_val_zero]
    linarith

/-- 点と直線の距離の公式：X から l: (1/2)x - y - 1 = 0 までの距離。 -/
theorem infDist_l (X : Plane) :
    Metric.infDist X l = |1 / 2 * X 0 + (-1) * X 1 + (-1)| / √((1 / 2) ^ 2 + (-1) ^ 2) := by
  have : l = {X : Plane | 1 / 2 * X 0 + (-1) * X 1 + (-1) = 0} := by
    ext Y
    simp only [l, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [this, NyushiMath.infDist_line X (Or.inl (by norm_num))]

/-- m と C の共有点 X と l の距離は (5/2)(a - x)/√(5/4)（a は P の，x は X の x 座標）。
C は l より上にあり，X の y 座標を m の式で書き直すと得られる。 -/
theorem infDist_l_of_mem {P : Plane} (hP : P ∈ l) {X : Plane} (hX : X ∈ m P ∩ C) :
    Metric.infDist X l = 5 / 2 * (P 0 - X 0) / √((1 / 2) ^ 2 + (-1) ^ 2) := by
  obtain ⟨h1, h2⟩ := (mem_m_inter_C hP X).1 hX
  rw [infDist_l, abs_of_neg (by rw [h2]; nlinarith [sq_nonneg (X 0 - 1 / 4)])]
  congr 1
  linear_combination h2 + h1

/-- 4/5 ≤ a のとき -1 + √((5/2)a - 2) < a：(a + 1)² - ((5/2)a - 2) = (a - 1/4)² + 47/16 > 0。 -/
theorem neg_one_add_sqrt_lt {a : ℝ} (ha : 4 / 5 ≤ a) : -1 + √(5 / 2 * a - 2) < a := by
  have := (Real.sqrt_lt' (by linarith : (0 : ℝ) < a + 1)).2
    (by nlinarith [sq_nonneg (a - 1 / 4)] : 5 / 2 * a - 2 < (a + 1) ^ 2)
  linarith

/-- Q は x 座標 -1 + √((5/2)a - 2) の共有点：2つの共有点のうち l に近いのは x 座標の大きい方。 -/
theorem isQ_iff {P : Plane} (hP : P ∈ l) (ha : 4 / 5 ≤ P 0) (Q : Plane) :
    IsQ P Q ↔ Q = !₂[-1 + √(5 / 2 * P 0 - 2), (-1 + √(5 / 2 * P 0 - 2)) ^ 2 + 2] := by
  have hs0 := Real.sqrt_nonneg (5 / 2 * P 0 - 2)
  have hs2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 5 / 2 * P 0 - 2)
  -- 共有点は x 座標が -1 ± s の2点（s = √((5/2)a - 2)）。
  have hmem (X : Plane) : X ∈ m P ∩ C ↔
      X = !₂[-1 + √(5 / 2 * P 0 - 2), (-1 + √(5 / 2 * P 0 - 2)) ^ 2 + 2] ∨
        X = !₂[-1 - √(5 / 2 * P 0 - 2), (-1 - √(5 / 2 * P 0 - 2)) ^ 2 + 2] := by
    rw [mem_m_inter_C hP]
    constructor
    · rintro ⟨h1, h2⟩
      have : (X 0 - (-1 + √(5 / 2 * P 0 - 2))) * (X 0 - (-1 - √(5 / 2 * P 0 - 2))) = 0 := by
        linear_combination h1 - hs2
      rcases mul_eq_zero.1 this with h | h
      · left
        ext i
        fin_cases i <;> simp [h2] <;> linarith
      · right
        ext i
        fin_cases i <;> simp [h2] <;> linarith
    · rintro (rfl | rfl)
      · simp [hs2]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, and_true]
        linear_combination hs2
  -- l からの距離は x 座標が大きいほど小さい。
  have hdist {X Y : Plane} (hX : X ∈ m P ∩ C) (hY : Y ∈ m P ∩ C) :
      Metric.infDist X l < Metric.infDist Y l ↔ Y 0 < X 0 := by
    rw [infDist_l_of_mem hP hX, infDist_l_of_mem hP hY,
      div_lt_div_iff_of_pos_right (by positivity)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro (⟨R, hRQ, hmC, hd⟩ | hmC)
    · have hQ : Q ∈ m P ∩ C := by rw [hmC]; exact Set.mem_insert _ _
      have hR : R ∈ m P ∩ C := by rw [hmC]; exact Set.mem_insert_of_mem _ rfl
      have hlt := (hdist hQ hR).1 hd
      rcases (hmem Q).1 hQ with hQ' | hQ'
      · exact hQ'
      · rcases (hmem R).1 hR with hR' | hR'
        · rw [hQ', hR'] at hlt
          simp at hlt
          linarith
        · exact absurd (hR'.trans hQ'.symm) hRQ
    · have := (hmem _).2 (Or.inl rfl)
      rw [hmC] at this
      exact this.symm
  · rintro rfl
    rcases hs0.eq_or_lt with h0 | h0
    · right
      ext X
      rw [hmem, Set.mem_singleton_iff, ← h0]
      simp
    · left
      refine ⟨!₂[-1 - √(5 / 2 * P 0 - 2), (-1 - √(5 / 2 * P 0 - 2)) ^ 2 + 2], ?_, ?_, ?_⟩
      · intro h
        have := congrArg (· 0) h
        simp at this
        linarith
      · ext X
        rw [hmem]
        simp
      · rw [hdist ((hmem _).2 (Or.inl rfl)) ((hmem _).2 (Or.inr rfl))]
        simp
        linarith

/-- 線分 PQ が通過する図形を m ごとに見る：t = y + 2x（m 上で一定）とおくと，1 ≤ t ≤ 5 かつ
-1 + √(t - 1) ≤ x ≤ 2(t + 1)/5 の部分（x = 2(t + 1)/5 が P，x = -1 + √(t - 1) が Q）。 -/
theorem mem_swept_param (X : Plane) : X ∈ swept ↔ X 1 + 2 * X 0 ∈ Set.Icc 1 5 ∧
    X 0 ∈ Set.Icc (-1 + √(X 1 + 2 * X 0 - 1)) (2 * (X 1 + 2 * X 0 + 1) / 5) := by
  constructor
  · rintro ⟨P, hP, ⟨ha1, ha2⟩, Q, hQ, t₁, t₂, ht₁, ht₂, ht, rfl⟩
    rw [isQ_iff hP ha1] at hQ
    subst hQ
    have hlt := neg_one_add_sqrt_lt ha1
    have hs2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 5 / 2 * P 0 - 2)
    simp only [l, Set.mem_ofPred_eq] at hP
    set s := √(5 / 2 * P 0 - 2)
    have h0 : (t₁ • P + t₂ • (!₂[-1 + s, (-1 + s) ^ 2 + 2] : Plane)) 0 =
        t₁ * P 0 + t₂ * (-1 + s) := by simp
    have hc : (t₁ • P + t₂ • (!₂[-1 + s, (-1 + s) ^ 2 + 2] : Plane)) 1 +
        2 * (t₁ • P + t₂ • (!₂[-1 + s, (-1 + s) ^ 2 + 2] : Plane)) 0 = 5 / 2 * P 0 - 1 := by
      simp
      linear_combination t₁ * hP + t₂ * hs2 + (5 / 2 * P 0 - 1) * ht
    rw [hc, h0, show 5 / 2 * P 0 - 1 - 1 = 5 / 2 * P 0 - 2 by ring]
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · nlinarith [mul_nonneg ht₁ (by linarith : 0 ≤ P 0 - (-1 + s))]
    · nlinarith [mul_nonneg ht₂ (by linarith : 0 ≤ P 0 - (-1 + s))]
  · rintro ⟨⟨hc1, hc2⟩, hx1, hx2⟩
    set c := X 1 + 2 * X 0 with hc
    have hP : (!₂[2 * (c + 1) / 5, 1 / 2 * (2 * (c + 1) / 5) - 1] : Plane) ∈ l := by simp [l]
    have ha1 : 4 / 5 ≤ (!₂[2 * (c + 1) / 5, 1 / 2 * (2 * (c + 1) / 5) - 1] : Plane) 0 := by
      simp only [Fin.isValue, Matrix.cons_val_zero]
      linarith
    have hca : 5 / 2 * (2 * (c + 1) / 5) - 2 = c - 1 := by ring
    have hlt := neg_one_add_sqrt_lt ha1
    have hs2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ c - 1)
    simp only [Fin.isValue, Matrix.cons_val_zero] at hlt
    rw [hca] at hlt
    refine ⟨_, hP, ⟨ha1, by simp only [Fin.isValue, Matrix.cons_val_zero]; linarith⟩, _,
      (isQ_iff hP ha1 _).2 rfl, ?_⟩
    simp only [Fin.isValue, Matrix.cons_val_zero]
    rw [hca]
    set q := -1 + √(c - 1) with hq
    have hd : 0 < 2 * (c + 1) / 5 - q := by linarith
    have key : (X 0 - q) * (1 / 2 * (2 * (c + 1) / 5) - 1) + (2 * (c + 1) / 5 - X 0) * (q ^ 2 + 2) =
        X 1 * (2 * (c + 1) / 5 - q) := by
      linear_combination (2 * (c + 1) / 5 - X 0) * hs2 + (2 * (c + 1) / 5 - q) * hc
    refine ⟨(X 0 - q) / (2 * (c + 1) / 5 - q), (2 * (c + 1) / 5 - X 0) / (2 * (c + 1) / 5 - q),
      div_nonneg (by linarith) hd.le, div_nonneg (by linarith) hd.le, ?_, ?_⟩
    · rw [← add_div, div_eq_one_iff_eq hd.ne']
      ring
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
        ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have e (u v w : ℝ) :
            u / (2 * (c + 1) / 5 - q) * v + w / (2 * (c + 1) / 5 - q) * (q ^ 2 + 2) =
              (u * v + w * (q ^ 2 + 2)) / (2 * (c + 1) / 5 - q) := by ring
        rw [e, div_eq_iff hd.ne']
        linear_combination key

/-- 線分 PQ が通過する図形は，台形 P₁P₂Q₂Q₁（直線 y + 2x = 1, 5，l，y = 3 で囲まれる部分）から，
C と線分 Q₁Q₂ で囲まれる部分（-1 ≤ x ≤ 1, x² + 2 < y ≤ 3）を除いたもの。
P₁(4/5, -3/5)，P₂(12/5, 1/5)，Q₁(-1, 3)，Q₂(1, 3)。 -/
theorem mem_swept (X : Plane) : X ∈ swept ↔
    (X 1 + 2 * X 0 ∈ Set.Icc 1 5 ∧ 1 / 2 * X 0 - 1 ≤ X 1 ∧ X 1 ≤ 3) ∧
      ¬ (X 0 ∈ Set.Icc (-1) 1 ∧ X 1 ∈ Set.Ioc (X 0 ^ 2 + 2) 3) := by
  rw [mem_swept_param]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hx1, hx2⟩
    have hs0 := Real.sqrt_nonneg (X 1 + 2 * X 0 - 1)
    have hs2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ X 1 + 2 * X 0 - 1)
    refine ⟨⟨⟨hc1, hc2⟩, by linarith, by nlinarith⟩, ?_⟩
    rintro ⟨-, h, -⟩
    nlinarith
  · rintro ⟨⟨⟨hc1, hc2⟩, h1, h2⟩, hn⟩
    have hx : -1 ≤ X 0 := by linarith
    have hC : X 1 ≤ X 0 ^ 2 + 2 := by
      by_contra h
      rw [not_le] at h
      exact hn ⟨⟨hx, by nlinarith⟩, h, h2⟩
    refine ⟨⟨hc1, hc2⟩, ?_, by linarith⟩
    have := Real.sqrt_le_sqrt (by nlinarith : X 1 + 2 * X 0 - 1 ≤ (X 0 + 1) ^ 2)
    rw [Real.sqrt_sq (by linarith)] at this
    linarith

/-- △Q₁P₁P₂ は台形 P₁P₂Q₂Q₁ のうち対角線 P₂Q₁（直線 14x + 17y = 37）の下側
（14x + 17y ≤ 37）にある。Q₁(-1, 3)，P₁(4/5, -3/5)，P₂(12/5, 1/5)。 -/
theorem convexHull_Q₁P₁P₂_subset :
    convexHull ℝ ({(-1, 3), (4 / 5, -3 / 5), (12 / 5, 1 / 5)} : Set (ℝ × ℝ)) ⊆
      {p : ℝ × ℝ | (p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3) ∧
        14 * p.1 + 17 * p.2 ≤ 37} := by
  refine convexHull_min ?_ fun p ⟨⟨⟨hp₁, hp₂⟩, hp₃, hp₄⟩, hp₅⟩ q ⟨⟨⟨hq₁, hq₂⟩, hq₃, hq₄⟩, hq₅⟩
    a b ha hb hab ↦ ?_
  · rintro p (rfl | rfl | rfl) <;> norm_num
  · simp only [Set.mem_ofPred_eq, Set.mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hq₁ hb,
        mul_le_mul_of_nonneg_left hp₂ ha, mul_le_mul_of_nonneg_left hq₂ hb,
        mul_le_mul_of_nonneg_left hp₃ ha, mul_le_mul_of_nonneg_left hq₃ hb,
        mul_le_mul_of_nonneg_left hp₄ ha, mul_le_mul_of_nonneg_left hq₄ hb,
        mul_le_mul_of_nonneg_left hp₅ ha, mul_le_mul_of_nonneg_left hq₅ hb]

/-- △Q₁P₂Q₂ は台形 P₁P₂Q₂Q₁ のうち対角線 P₂Q₁ の上側（14x + 17y ≥ 37）にある。
Q₁(-1, 3)，P₂(12/5, 1/5)，Q₂(1, 3)。 -/
theorem convexHull_Q₁P₂Q₂_subset :
    convexHull ℝ ({(-1, 3), (12 / 5, 1 / 5), (1, 3)} : Set (ℝ × ℝ)) ⊆
      {p : ℝ × ℝ | (p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3) ∧
        37 ≤ 14 * p.1 + 17 * p.2} := by
  refine convexHull_min ?_ fun p ⟨⟨⟨hp₁, hp₂⟩, hp₃, hp₄⟩, hp₅⟩ q ⟨⟨⟨hq₁, hq₂⟩, hq₃, hq₄⟩, hq₅⟩
    a b ha hb hab ↦ ?_
  · rintro p (rfl | rfl | rfl) <;> norm_num
  · simp only [Set.mem_ofPred_eq, Set.mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hq₁ hb,
        mul_le_mul_of_nonneg_left hp₂ ha, mul_le_mul_of_nonneg_left hq₂ hb,
        mul_le_mul_of_nonneg_left hp₃ ha, mul_le_mul_of_nonneg_left hq₃ hb,
        mul_le_mul_of_nonneg_left hp₄ ha, mul_le_mul_of_nonneg_left hq₄ hb,
        mul_le_mul_of_nonneg_left hp₅ ha, mul_le_mul_of_nonneg_left hq₅ hb]

/-- 台形 P₁P₂Q₂Q₁（直線 y + 2x = 1, 5，l，y = 3 で囲まれる部分）は，対角線 P₂Q₁ で
△Q₁P₁P₂ と △Q₁P₂Q₂ に分かれる。 -/
theorem trapezoid_eq :
    {p : ℝ × ℝ | p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} =
      convexHull ℝ ({(-1, 3), (4 / 5, -3 / 5), (12 / 5, 1 / 5)} : Set (ℝ × ℝ)) ∪
        convexHull ℝ ({(-1, 3), (12 / 5, 1 / 5), (1, 3)} : Set (ℝ × ℝ)) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (convexHull_Q₁P₁P₂_subset.trans fun p hp ↦ hp.1)
    (convexHull_Q₁P₂Q₂_subset.trans fun p hp ↦ hp.1))
  rintro ⟨x, y⟩ ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  simp only at h₁ h₂ h₃ h₄
  rcases le_total (14 * x + 17 * y) 37 with h | h
  -- 対角線の下側：各頂点の重みは，対辺の直線の式の値をその頂点での値で割ったもの。
  · left
    have := (convex_convexHull ℝ ({(-1, 3), (4 / 5, -3 / 5), (12 / 5, 1 / 5)} :
        Set (ℝ × ℝ))).sum_mem (t := Finset.univ)
      (w := ![(y - x / 2 + 1) / (9 / 2), (37 - 14 * x - 17 * y) / 36, (y + 2 * x - 1) / 4])
      (z := ![(-1, 3), (4 / 5, -3 / 5), (12 / 5, 1 / 5)])
      (fun i _ ↦ by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          linarith)
      (by
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    convert this using 1
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.smul_mk, smul_eq_mul,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  -- 対角線の上側。
  · right
    have := (convex_convexHull ℝ ({(-1, 3), (12 / 5, 1 / 5), (1, 3)} :
        Set (ℝ × ℝ))).sum_mem (t := Finset.univ)
      (w := ![(5 - y - 2 * x) / 4, (3 - y) / (14 / 5), (14 * x + 17 * y - 37) / 28])
      (z := ![(-1, 3), (12 / 5, 1 / 5), (1, 3)])
      (fun i _ ↦ by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          linarith)
      (by
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    convert this using 1
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.smul_mk, smul_eq_mul,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring

/-- △Q₁P₁P₂ と △Q₁P₂Q₂ の重なりは対角線 P₂Q₁ 上にあり，面積は 0。 -/
theorem volume_inter_triangles :
    volume (convexHull ℝ ({(-1, 3), (4 / 5, -3 / 5), (12 / 5, 1 / 5)} : Set (ℝ × ℝ)) ∩
      convexHull ℝ ({(-1, 3), (12 / 5, 1 / 5), (1, 3)} : Set (ℝ × ℝ))) = 0 := by
  -- 直線 14x + 17y = 37 は，縦線集合 (37 - 14x)/17 ≤ y ≤ (37 - 14x)/17 として面積 0。
  have hline : volume {p : ℝ × ℝ | p.1 ∈ Set.univ ∧
      p.2 ∈ Set.Icc ((fun x : ℝ ↦ (37 - 14 * x) / 17) p.1) ((fun x : ℝ ↦ (37 - 14 * x) / 17) p.1)}
      = 0 := by
    rw [NyushiMath.volume_between_cc (f := fun x : ℝ ↦ (37 - 14 * x) / 17)
      (g := fun x : ℝ ↦ (37 - 14 * x) / 17) (by fun_prop) (by fun_prop) MeasurableSet.univ]
    simp only [sub_self, ENNReal.ofReal_zero, lintegral_zero]
  refine measure_mono_null (fun p ⟨h₁, h₂⟩ ↦ ?_) hline
  have h₁ := (convexHull_Q₁P₁P₂_subset h₁).2
  have h₂ := (convexHull_Q₁P₂Q₂_subset h₂).2
  exact ⟨Set.mem_univ _, by linarith, by linarith⟩

/-- △Q₁P₁P₂ は ∠P₁ が直角で，面積は ½ P₁Q₁ · P₁P₂ = ½ · (9√5/5) · (4√5/5)（三角形の面積公式）。 -/
theorem area_Q₁P₁P₂ :
    (volume (convexHull ℝ ({(-1, 3), (4 / 5, -3 / 5), (12 / 5, 1 / 5)} : Set (ℝ × ℝ)))).toReal =
      1 / 2 * (9 * √5 / 5) * (4 * √5 / 5) := by
  rw [NyushiMath.area_triangle,
    show 1 / 2 * (9 * √5 / 5) * (4 * √5 / 5) = 18 / 25 * √5 ^ 2 by ring,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- △Q₁P₂Q₂ は底辺 P₂Q₂，高さが平行な2直線 P₁Q₁，P₂Q₂ の距離 P₁P₂ で，
面積は ½ · (7√5/5) · (4√5/5)（三角形の面積公式）。 -/
theorem area_Q₁P₂Q₂ :
    (volume (convexHull ℝ ({(-1, 3), (12 / 5, 1 / 5), (1, 3)} : Set (ℝ × ℝ)))).toReal =
      1 / 2 * (7 * √5 / 5) * (4 * √5 / 5) := by
  rw [NyushiMath.area_triangle,
    show 1 / 2 * (7 * √5 / 5) * (4 * √5 / 5) = 14 / 25 * √5 ^ 2 by ring,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- 台形 P₁P₂Q₂Q₁ の面積は，下底 P₁Q₁ = 9√5/5，上底 P₂Q₂ = 7√5/5，高さ P₁P₂ = 4√5/5 より
½(9√5/5 + 7√5/5) · 4√5/5 = 32/5（対角線 P₂Q₁ で分けた2つの三角形の面積の和）。 -/
theorem area_trapezoid :
    (volume {p : ℝ × ℝ | p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3}).toReal =
      32 / 5 := by
  -- 三角形（有限集合の凸包）はコンパクトなので，可測で面積は有限。
  have hc₁ := (Set.toFinite ({(-1, 3), (4 / 5, -3 / 5), (12 / 5, 1 / 5)} :
    Set (ℝ × ℝ))).isCompact_convexHull (𝕜 := ℝ)
  have hc₂ := (Set.toFinite ({(-1, 3), (12 / 5, 1 / 5), (1, 3)} :
    Set (ℝ × ℝ))).isCompact_convexHull (𝕜 := ℝ)
  rw [trapezoid_eq, measure_union₀ hc₂.isClosed.measurableSet.nullMeasurableSet
      volume_inter_triangles,
    ENNReal.toReal_add hc₁.measure_lt_top.ne hc₂.measure_lt_top.ne, area_Q₁P₁P₂,
    area_Q₁P₂Q₂,
    show 1 / 2 * (9 * √5 / 5) * (4 * √5 / 5) + 1 / 2 * (7 * √5 / 5) * (4 * √5 / 5) =
      1 / 2 * (9 * √5 / 5 + 7 * √5 / 5) * (4 * √5 / 5) by ring,
    show 1 / 2 * (9 * √5 / 5 + 7 * √5 / 5) * (4 * √5 / 5) = 32 / 25 * √5 ^ 2 by ring,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- C と線分 Q₁Q₂ で囲まれる部分の面積は ∫_{-1}^1 {3 - (x² + 2)} dx = -∫_{-1}^1 (x + 1)(x - 1) dx
= 4/3（1/6公式）。 -/
theorem area_cap :
    (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Ioc (p.1 ^ 2 + 2) 3}).toReal = 4 / 3 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧
      p.2 ∈ Set.Ioc ((fun x : ℝ ↦ x ^ 2 + 2) p.1) ((fun _ : ℝ ↦ (3 : ℝ)) p.1)} :=
    measurableSet_region_between_oc (f := fun x : ℝ ↦ x ^ 2 + 2) (g := fun _ : ℝ ↦ (3 : ℝ))
      (by fun_prop) measurable_const measurableSet_Icc
  -- x を固定した切り口は区間 (x² + 2, 3]。
  have hslice (x : ℝ) : volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧
      p.2 ∈ Set.Ioc ((fun x : ℝ ↦ x ^ 2 + 2) p.1) ((fun _ : ℝ ↦ (3 : ℝ)) p.1)}) =
      (Set.Icc (-1) 1).indicator (fun x ↦ ENNReal.ofReal (3 - (x ^ 2 + 2))) x := by
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx, ← Real.volume_Ioc]
      congr 1
      ext y
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · rw [Set.indicator_of_notMem hx]
      convert measure_empty (μ := volume)
      ext y
      exact ⟨fun h ↦ hx h.1, fun h ↦ h.elim⟩
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] fun x ↦ 3 - (x ^ 2 + 2) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
      change (0 : ℝ) ≤ 3 - (x ^ 2 + 2)
      nlinarith [hx.1, hx.2]
  have hint : ∫ x in (-1 : ℝ)..1, (3 - (x ^ 2 + 2)) = 4 / 3 := by
    have h : (fun x : ℝ ↦ 3 - (x ^ 2 + 2)) = fun x ↦ -((x - (-1)) * (x - 1)) := by
      funext x
      ring
    rw [h, intervalIntegral.integral_neg, NyushiMath.integral_sub_mul_sub]
    norm_num
  change (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧
    p.2 ∈ Set.Ioc ((fun x : ℝ ↦ x ^ 2 + 2) p.1) ((fun _ : ℝ ↦ (3 : ℝ)) p.1)}).toReal = 4 / 3
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, funext hslice,
    lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop)) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), hint]

/-- 線分 PQ が通過してできる図形の面積は，(台形 P₁P₂Q₂Q₁) - (C と線分 Q₁Q₂ で囲まれる部分)。 -/
theorem area_swept_eq : (volume swept).toReal =
    (volume {p : ℝ × ℝ | p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3}).toReal -
      (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Ioc (p.1 ^ 2 + 2) 3}).toReal := by
  -- 平面の点 (x, y) を `ℝ × ℝ` の元と同一視しても面積は変わらない。
  let e : ℝ × ℝ ≃ᵐ Plane :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  set T := {p : ℝ × ℝ | p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} with hT
  set D := {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Ioc (p.1 ^ 2 + 2) 3} with hD
  have hpre : e ⁻¹' swept = T \ D := by
    ext p
    exact mem_swept (e p)
  -- C と線分 Q₁Q₂ で囲まれる部分は台形に含まれる。
  have hDT : D ⊆ T := by
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by nlinarith, by linarith⟩, by nlinarith, h4⟩
  have hDm : MeasurableSet D :=
    measurableSet_region_between_oc (f := fun x : ℝ ↦ x ^ 2 + 2) (g := fun _ ↦ 3)
      (by fun_prop) measurable_const measurableSet_Icc
  -- 台形は有界なので面積は有限。
  have hTfin : volume T ≠ ⊤ := by
    refine (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (Metric.isBounded_Icc ((-1, -2) : ℝ × ℝ) (3, 3)).subset ?_
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [← he.measure_preimage_equiv, hpre, measure_sdiff hDT hDm.nullMeasurableSet
      (ne_top_of_le_ne_top hTfin (measure_mono hDT)),
    ENNReal.toReal_sub_of_le (measure_mono hDT) hTfin]

/-- (2) 線分 PQ が通過してできる図形の面積は 76/15。 -/
theorem part2 : (volume swept).toReal = 76 / 15 := by
  rw [area_swept_eq, area_trapezoid, area_cap]
  norm_num

namespace Alt.Shear

/-- (x, y) ↦ (x, y + 2x) は面積を変えない（x ごとの切り口を平行移動するだけ）。 -/
theorem measurePreserving_shear :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + 2 * p.1)) := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product (g := fun x y : ℝ ↦ y + 2 * x)
    (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ (measurePreserving_add_right volume (2 * x)).map_eq)

/-- 台形 P₁P₂Q₂Q₁ の面積は 32/5。(x, y) ↦ (x, y + 2x) は面積を変えず，台形を
1 ≤ t ≤ 5，(t - 3)/2 ≤ x ≤ 2(t + 1)/5 にうつすので，t で積分して求める。 -/
theorem area_trapezoid :
    (volume {p : ℝ × ℝ | p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3}).toReal =
      32 / 5 := by
  have hf : Measurable fun t : ℝ ↦ (t - 3) / 2 := by fun_prop
  have hg : Measurable fun t : ℝ ↦ 2 * (t + 1) / 5 := by fun_prop
  have hT : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Icc 1 5 ∧
      q.1 ∈ Set.Icc ((fun t : ℝ ↦ (t - 3) / 2) q.2) ((fun t : ℝ ↦ 2 * (t + 1) / 5) q.2)} :=
    (measurableSet_region_between_cc hf hg measurableSet_Icc).preimage measurable_swap
  have hpre : {p : ℝ × ℝ | p.2 + 2 * p.1 ∈ Set.Icc 1 5 ∧ 1 / 2 * p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} =
      (fun p : ℝ × ℝ ↦ (p.1, p.2 + 2 * p.1)) ⁻¹' {q : ℝ × ℝ | q.2 ∈ Set.Icc 1 5 ∧
        q.1 ∈ Set.Icc ((fun t : ℝ ↦ (t - 3) / 2) q.2) ((fun t : ℝ ↦ 2 * (t + 1) / 5) q.2)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, by linarith, by linarith⟩
  rw [hpre, measurePreserving_shear.measure_preimage hT.nullMeasurableSet,
    NyushiMath.area_between_y hf hg (by norm_num) (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop)) (fun t ht ↦ by linarith [ht.2])]
  have h : (fun t : ℝ ↦ 2 * (t + 1) / 5 - (t - 3) / 2) = fun t ↦ -(1 / 10) * t + 19 / 10 := by
    funext t
    ring
  rw [h, intervalIntegral.integral_add (f := fun t : ℝ ↦ -(1 / 10) * t) (g := fun _ ↦ 19 / 10)
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  norm_num

/-- (2) 別解（面積を変えない変換）：線分 PQ が通過してできる図形の面積は 76/15。 -/
theorem part2 : (volume swept).toReal = 76 / 15 := by
  rw [area_swept_eq, area_trapezoid, area_cap]
  norm_num

end Alt.Shear

namespace Alt.Cavalieri

/-- (x, y) ↦ (x, y + 2x) は面積を変えず，線分 PQ が通過する図形を，m の位置 t = y + 2x ごとの
切り口 -1 + √(t - 1) ≤ x ≤ 2(t + 1)/5（1 ≤ t ≤ 5）を並べた図形にうつす。 -/
theorem area_swept_eq_slice : (volume swept).toReal =
    (volume {q : ℝ × ℝ | q.2 ∈ Set.Icc 1 5 ∧
      q.1 ∈ Set.Icc (-1 + √(q.2 - 1)) (2 * (q.2 + 1) / 5)}).toReal := by
  -- 平面の点 (x, y) を `ℝ × ℝ` の元と同一視しても面積は変わらない。
  let e : ℝ × ℝ ≃ᵐ Plane :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Set.Icc 1 5 ∧
      q.1 ∈ Set.Icc (-1 + √(q.2 - 1)) (2 * (q.2 + 1) / 5)} :=
    (measurableSet_region_between_cc (f := fun t : ℝ ↦ -1 + √(t - 1))
      (g := fun t : ℝ ↦ 2 * (t + 1) / 5) (by fun_prop) (by fun_prop) measurableSet_Icc).preimage
      measurable_swap
  have hpre : e ⁻¹' swept = (fun p : ℝ × ℝ ↦ (p.1, p.2 + 2 * p.1)) ⁻¹' {q : ℝ × ℝ |
      q.2 ∈ Set.Icc 1 5 ∧ q.1 ∈ Set.Icc (-1 + √(q.2 - 1)) (2 * (q.2 + 1) / 5)} := by
    ext p
    exact mem_swept_param (e p)
  rw [← he.measure_preimage_equiv, hpre,
    Alt.Shear.measurePreserving_shear.measure_preimage hS.nullMeasurableSet]

/-- 切り口の長さの積分：∫_1^5 {2(t + 1)/5 - (-1 + √(t - 1))} dt
= ∫_1^5 (2t/5 + 7/5) dt - ∫_0^4 √u du = 52/5 - 16/3 = 76/15。 -/
theorem integral_width :
    ∫ t in (1 : ℝ)..5, (2 * (t + 1) / 5 - (-1 + √(t - 1))) = 76 / 15 := by
  have hsqrt : ∫ t in (1 : ℝ)..5, √(t - 1) = 16 / 3 := by
    rw [intervalIntegral.integral_comp_sub_right (fun u ↦ √u) 1]
    simp only [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h : (fun t : ℝ ↦ 2 * (t + 1) / 5 - (-1 + √(t - 1))) =
      fun t ↦ (2 / 5 * t + 7 / 5) - √(t - 1) := by
    funext t
    ring
  rw [h, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (f := fun t : ℝ ↦ 2 / 5 * t) (g := fun _ ↦ 7 / 5)
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, hsqrt]
  norm_num

/-- (2) 別解（カヴァリエリの原理）：線分 PQ を含む直線 y + 2x = t ごとの切り口の長さを
t で積分すると，線分 PQ が通過してできる図形の面積は 76/15。 -/
theorem part2 : (volume swept).toReal = 76 / 15 := by
  rw [area_swept_eq_slice, NyushiMath.area_between_y (f := fun t : ℝ ↦ -1 + √(t - 1))
      (g := fun t : ℝ ↦ 2 * (t + 1) / 5) (by fun_prop) (by fun_prop) (by norm_num)
      (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop))
      fun t ht ↦ ?_, integral_width]
  -- 切り口の左端 Q は右端 P より左にある。
  have := neg_one_add_sqrt_lt (a := 2 * (t + 1) / 5) (by linarith [ht.1])
  rw [show 5 / 2 * (2 * (t + 1) / 5) - 2 = t - 1 by ring] at this
  exact this.le

end Alt.Cavalieri

end NyushiMath.Tohoku.Y2025.LateHumanities.Problem04
