module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Area
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Vector
import NyushiMath.Lib.Volume

/-!
# 慶應義塾大学 2026年度入試 薬学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Pharmacy/Problem01/README.md)

(1) の玉はすべて区別し，初期状態で箱 A に入っている 5 個を `.inl i`，箱 B に入っている 7 個を `.inr i` で
表す。どちらの箱も i = 0，1，2 が赤玉，残りが白玉。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Pharmacy.Problem01

open MeasureTheory
open scoped Affine

/-! ### (1) の設定 -/

/-- 玉：初期状態で A に入っている 5 個（`.inl i`）と，B に入っている 7 個（`.inr i`）。 -/
abbrev Ball := Fin 5 ⊕ Fin 7

/-- 初期状態で箱 A に入っている玉。 -/
def boxA : Finset Ball := {x | x.isLeft}

/-- 初期状態で箱 B に入っている玉。 -/
def boxB : Finset Ball := {x | x.isRight}

/-- 赤玉：A の 5 個のうち 3 個と，B の 7 個のうち 3 個（残りの 2 個と 4 個は白玉）。 -/
def redBalls : Finset Ball := Finset.disjSum {0, 1, 2} {0, 1, 2}

/-- (i) の起こりうる結果 (a, b) の全体：A から玉 a を，B から玉 b を取り出して C に入れる。 -/
def outcomes₁ : Finset (Ball × Ball) := boxA ×ˢ boxB

/-- (i) の操作の後に C に入っている玉。 -/
def boxC₁ (a b : Ball) : Finset Ball := {a, b}

/-- (ii) の起こりうる結果 (a, b, b', c) の全体：(i) の操作に続けて，B に残っている玉から b' を，C に
入っている玉から c を同時に取り出して交換する。 -/
def outcomes₂ : Finset (Ball × Ball × Ball × Ball) :=
  {(a, b, b', c) | (a, b) ∈ outcomes₁ ∧ b' ∈ boxB.erase b ∧ c ∈ boxC₁ a b}

/-- (ii) の操作の後に C に入っている玉：c を取り出し，b' を入れる。 -/
def boxC₂ (a b b' c : Ball) : Finset Ball := insert b' ((boxC₁ a b).erase c)

/-- 起こりうる結果の全体を Ω（どの結果も同様に確からしい）とするときの，事象 E の確率。 -/
def prob {α : Type*} (Ω : Finset α) (E : α → Prop) [DecidablePred E] : ℚ :=
  (Ω.filter E).card / Ω.card

/-! ### (2) の設定 -/

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- (2) の設定：OA = OB = 1 の三角形 OAB（3 点は同一直線上にない）と 0 < p < 1 について，C は辺 OA 上の
OC : CA = p : (1 - p) を満たす点，D は辺 OB 上の OD : DB = (1 - p) : p を満たす点，E は線分 AD と BC の
交点，F は直線 OE と辺 AB の交点。 -/
def Setting₂ (p : ℝ) (O A B C D E F : Plane) : Prop :=
  AffineIndependent ℝ ![O, A, B] ∧ dist O A = 1 ∧ dist O B = 1 ∧ 0 < p ∧ p < 1 ∧
    (C ∈ segment ℝ O A ∧ dist O C * (1 - p) = dist C A * p) ∧
    (D ∈ segment ℝ O B ∧ dist O D * p = dist D B * (1 - p)) ∧
    (E ∈ segment ℝ A D ∧ E ∈ segment ℝ B C) ∧
    (F ∈ line[ℝ, O, E] ∧ F ∈ segment ℝ A B)

/-- (2) の設定を満たす点が存在する（0 < p < 1 と ∠AOB の大きさ θ は任意にとれる）。 -/
theorem exists_setting₂ {p θ : ℝ} (hp : p ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∃ O A B C D E F, Setting₂ p O A B C D E F ∧ EuclideanGeometry.angle A O B = θ := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hθ0, hθπ⟩ := hθ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hd : 0 < 1 - p + p ^ 2 := by nlinarith
  have hk : 0 < p ^ 2 + (1 - p) ^ 2 := by positivity
  let A : Plane := !₂[1, 0]
  let B : Plane := !₂[Real.cos θ, Real.sin θ]
  have hA : ‖A‖ = 1 := by simp [A, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hB : ‖B‖ = 1 := by simp [B, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  -- OE→ = (p²/(1 - p + p²)) OA→ + ((1 - p)²/(1 - p + p²)) OB→
  let E : Plane := (p ^ 2 / (1 - p + p ^ 2)) • A + ((1 - p) ^ 2 / (1 - p + p ^ 2)) • B
  refine ⟨0, A, B, p • A, (1 - p) • B, E, ((1 - p + p ^ 2) / (p ^ 2 + (1 - p) ^ 2)) • E,
    ⟨?_, by simpa using hA, by simpa using hB, hp0, hp1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub, LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrArg (fun q : Plane ↦ q 0) h
    have h1 := congrArg (fun q : Plane ↦ q 1) h
    simp only [A, B, vsub_eq_sub, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, mul_one, mul_zero,
      zero_add] at h0 h1
    have ht : t = 0 := (mul_eq_zero.1 h1).resolve_right hsin.ne'
    exact ⟨by simpa [ht] using h0, ht⟩
  · exact ⟨1 - p, p, by linarith, hp0.le, by ring, by simp⟩
  · rw [dist_zero_left, dist_eq_norm, show p • A - A = -((1 - p) • A) by module, norm_neg,
      norm_smul, norm_smul, hA, Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg (by linarith)]
    ring
  · exact ⟨p, 1 - p, hp0.le, by linarith, by ring, by simp⟩
  · rw [dist_zero_left, dist_eq_norm, show (1 - p) • B - B = -(p • B) by module, norm_neg,
      norm_smul, norm_smul, hB, Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg (by linarith)]
    ring
  · -- AE : ED = (1 - p) : p²
    refine ⟨p ^ 2 / (1 - p + p ^ 2), (1 - p) / (1 - p + p ^ 2), by positivity,
      div_nonneg (by linarith) hd.le, by field_simp; ring, ?_⟩
    simp only [E, smul_smul]
    congr 2
    ring
  · -- BE : EC = p : (1 - p)²
    refine ⟨(1 - p) ^ 2 / (1 - p + p ^ 2), p / (1 - p + p ^ 2), by positivity, by positivity,
      by field_simp; ring, ?_⟩
    simp only [E, smul_smul]
    rw [add_comm]
    congr 2
    ring
  · convert AffineMap.lineMap_mem_affineSpan_pair
      ((1 - p + p ^ 2) / (p ^ 2 + (1 - p) ^ 2)) (0 : Plane) E using 1
    simp [AffineMap.lineMap_apply]
  · refine ⟨p ^ 2 / (p ^ 2 + (1 - p) ^ 2), (1 - p) ^ 2 / (p ^ 2 + (1 - p) ^ 2), by positivity,
      by positivity, by field_simp, ?_⟩
    simp only [E, smul_add, smul_smul]
    congr 2 <;> field_simp
  · rw [NyushiMath.angle_of_sub_eq_polar (r := 1) (s := 1) (α := 0) (β := θ) one_pos one_pos
      (by simp [A]) (by simp [B]) (by rw [zero_sub, abs_neg, abs_of_pos hθ0]; exact hθπ.le),
      zero_sub, abs_neg, abs_of_pos hθ0]

/-! ### (3) の設定 -/

/-- 数列 {a_n}（n ≧ 1）の条件：a₁ = 1/2，n ≧ 2 のとき a_n / a_{n-1} = n / ((n + 1)(n - 1))。 -/
def IsSeq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 / 2 ∧ ∀ n : ℕ, 2 ≤ n → a n / a (n - 1) = n / ((n + 1) * (n - 1))

/-- 条件を満たす数列 {a_n} が存在する。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  -- a_n = n/(n + 1)!
  refine ⟨fun n ↦ n / (n + 1).factorial, by norm_num, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hf : (0 : ℝ) < (m + 1).factorial := by positivity
  simp only [Nat.add_sub_cancel, Nat.factorial_succ (m + 1)]
  push_cast
  rw [add_sub_cancel_right]
  field_simp

/-! ### (4) の設定 -/

/-- 放物線 C の式 ax²。 -/
def f (a x : ℝ) : ℝ := a * x ^ 2

/-- 放物線 C：y = ax²。 -/
def parabola (a : ℝ) : Set Plane := {q | q 1 = f a (q 0)}

/-- y 軸。 -/
noncomputable def yAxis : AffineSubspace ℝ Plane := line[ℝ, !₂[0, 0], !₂[0, 1]]

/-- 直線 l：y = b。 -/
def l (b : ℝ) : Set Plane := {q | q 1 = b}

/-- 放物線 C 上の点 Q における C の接線：Q を通り，傾きが Q の x 座標での微分係数の直線。 -/
def tangent (a : ℝ) (Q : Plane) : Set Plane := {q | q 1 - Q 1 = deriv (f a) (Q 0) * (q 0 - Q 0)}

/-- (4) の設定：a，b は正の定数，p ≠ 0，b > ap²。P は l 上の点 (p, b)，Q は直線 PQ が y 軸と平行となる
C 上の点，S，T は Q における C の接線 m と，y 軸，直線 l それぞれとの交点。 -/
def Setting₄ (a b p : ℝ) (P Q S T : Plane) : Prop :=
  0 < a ∧ 0 < b ∧ p ≠ 0 ∧ b > a * p ^ 2 ∧ P = !₂[p, b] ∧
    (Q ∈ parabola a ∧ line[ℝ, P, Q] ∥ yAxis) ∧
    (S ∈ tangent a Q ∧ S ∈ yAxis) ∧ (T ∈ tangent a Q ∧ T ∈ l b)

/-- y = ax² の導関数は y' = 2ax。 -/
theorem deriv_f (a x : ℝ) : deriv (f a) x = 2 * a * x := by
  have h : HasDerivAt (f a) (a * (2 * x)) x := by
    have h₁ := (hasDerivAt_pow 2 x).const_mul a
    norm_num at h₁
    exact h₁
  rw [h.deriv]
  ring

/-- y 軸上の点は，x 座標が 0 の点。 -/
theorem mem_yAxis_iff {q : Plane} : q ∈ yAxis ↔ q 0 = 0 := by
  rw [yAxis, ← SetLike.mem_coe,
    NyushiMath.coe_affineSpan_pair_eq_fin_two (by simp)]
  simp

/-- (4) の設定を満たす点 P，Q，S，T が存在する。 -/
theorem exists_setting₄ {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p ≠ 0) (h : b > a * p ^ 2) :
    ∃ P Q S T, Setting₄ a b p P Q S T := by
  have hbap : 0 < b - a * p ^ 2 := by linarith
  have hderiv : deriv (f a) p = 2 * a * p := deriv_f a p
  refine ⟨!₂[p, b], !₂[p, a * p ^ 2], !₂[0, -(a * p ^ 2)],
    !₂[(b + a * p ^ 2) / (2 * a * p), b], ha, hb, hp, h, rfl, ⟨by simp [parabola, f], ?_⟩,
    ⟨?_, ?_⟩, ?_, by simp [l]⟩
  · rw [yAxis, AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev,
      vectorSpan_pair_rev,
      show (!₂[p, a * p ^ 2] : Plane) -ᵥ !₂[p, b] =
        (a * p ^ 2 - b) • ((!₂[0, 1] : Plane) -ᵥ !₂[0, 0]) by
          ext i; fin_cases i <;> simp]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (by linarith)) _
  · simp only [tangent, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hderiv]
    ring
  · exact mem_yAxis_iff.2 (by simp)
  · simp only [tangent, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hderiv]
    field_simp
    ring

/-- (4) (ii) の点 R の条件：R は y 軸の正の部分にあり，∠RQS = ∠PQT。 -/
def IsR (P Q S T R : Plane) : Prop :=
  (R ∈ yAxis ∧ 0 < R 1) ∧ EuclideanGeometry.angle R Q S = EuclideanGeometry.angle P Q T

/-! ### (5) の設定 -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 1 つの頂点 V から出る 3 辺のベクトルを u₀，u₁，u₂ とする立方体の頂点：V に，添字の集合 s に属する
u_i を加えた点（s は 8 通り）。 -/
def vertex (V : Space) (u : Fin 3 → Space) (s : Finset (Fin 3)) : Space := V + ∑ i ∈ s, u i

/-- u₀，u₁，u₂ は 1 辺の長さが 2 の立方体の 3 辺のベクトル：長さが 2 で，互いに垂直。 -/
def IsCubeEdges (u : Fin 3 → Space) : Prop :=
  (∀ i, ‖u i‖ = 2) ∧ ∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0

/-- 立方体 T：8 頂点の凸包。 -/
def cube (V : Space) (u : Fin 3 → Space) : Set Space := convexHull ℝ (Set.range (vertex V u))

/-- 立方体 T の 12 本の辺：u_i だけ離れた 2 頂点を結ぶ線分。 -/
def edges (V : Space) (u : Fin 3 → Space) : Set (Set Space) :=
  {e | ∃ i s, i ∉ s ∧ e = segment ℝ (vertex V u s) (vertex V u (insert i s))}

/-- 立方体 T の 6 つの面：各 i について，u_i を加えない 4 頂点を頂点とする正方形と，u_i を加えた 4 頂点を
頂点とする正方形。 -/
def faces (V : Space) (u : Fin 3 → Space) : Set (Set Space) :=
  {K | ∃ i, K = convexHull ℝ (vertex V u '' {s | i ∉ s}) ∨
    K = convexHull ℝ (vertex V u '' {s | i ∈ s})}

/-- 球面 S が辺（面）K に接する：K を含む直線（平面）と S の共有点がただ 1 つで，それが K 上にある。 -/
def Touches (S K : Set Space) : Prop := ∃ P ∈ K, (affineSpan ℝ K : Set Space) ∩ S = {P}

/-- (5) (i) 中心 c，半径 r の球 S が立方体 T に内接する：S が T の 6 つの面すべてに接する。 -/
def IsInscribed (V : Space) (u : Fin 3 → Space) (c : Space) (r : ℝ) : Prop :=
  ∀ K ∈ faces V u, Touches (Metric.sphere c r) K

/-- (5) (ii) 中心 c，半径 r の球 S が立方体 T に外接する：S が T の 8 頂点すべてを通る。 -/
def IsCircumscribed (V : Space) (u : Fin 3 → Space) (c : Space) (r : ℝ) : Prop :=
  ∀ s, vertex V u s ∈ Metric.sphere c r

/-- (5) (iii) 中心 c，半径 r の球 S が立方体 T の 12 辺すべてに接する。 -/
def TouchesEdges (V : Space) (u : Fin 3 → Space) (c : Space) (r : ℝ) : Prop :=
  ∀ e ∈ edges V u, Touches (Metric.sphere c r) e

/-- 1 辺の長さが 2 の立方体が存在する。 -/
theorem exists_isCubeEdges : ∃ u, IsCubeEdges u := by
  -- 座標軸の向きの長さ 2 のベクトル
  refine ⟨fun i ↦ (2 : ℝ) • EuclideanSpace.single i 1, fun i ↦ by simp [norm_smul],
    fun i j hij ↦ ?_⟩
  simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, hij]

/-! ### 主定理 -/

/-- (i) の起こりうる結果は 5 · 7 = 35 通り。 -/
theorem card_outcomes₁ : outcomes₁.card = 35 := by
  have h : boxA.card = 5 ∧ boxB.card = 7 := by decide
  rw [outcomes₁, Finset.card_product, h.1, h.2]

/-- (1) (i) (ア) C の中に赤玉が少なくとも 1 個入る確率は 27/35。 -/
theorem part1_1 : prob outcomes₁ (fun (a, b) ↦ 1 ≤ (boxC₁ a b ∩ redBalls).card) = 27 / 35 := by
  have h : outcomes₁.filter (fun (a, b) ↦ 1 ≤ (boxC₁ a b ∩ redBalls).card) =
      outcomes₁ \ ((boxA \ redBalls) ×ˢ (boxB \ redBalls)) := by
    ext ⟨a, b⟩
    simp only [outcomes₁, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_product,
      Finset.one_le_card, boxC₁, Finset.Nonempty, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hab, x, rfl | rfl, hx⟩ <;> tauto
    · rintro ⟨hab, h⟩
      by_cases ha : a ∈ redBalls
      · exact ⟨hab, a, Or.inl rfl, ha⟩
      · exact ⟨hab, b, Or.inr rfl, by tauto⟩
  have hw : (boxA \ redBalls).card = 2 ∧ (boxB \ redBalls).card = 4 := by decide
  have hsub : (boxA \ redBalls) ×ˢ (boxB \ redBalls) ⊆ outcomes₁ :=
    Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset
  rw [prob, h, Finset.card_sdiff_of_subset hsub, Finset.card_product, card_outcomes₁, hw.1, hw.2]
  norm_num

/-- A の玉と B の玉は異なる。 -/
theorem ne_of_mem_box {a b : Ball} (ha : a ∈ boxA) (hb : b ∈ boxB) : a ≠ b := by
  rintro rfl
  simp only [boxA, boxB, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact absurd hb (by simpa using ha)

/-- (ii) の結果のうち事象 E が起こるものの個数は，最初に取り出す玉 (a, b) ごとに，続く交換の結果
(b', c) のうち E が起こるものを数えて足したもの。 -/
theorem card_filter_outcomes₂ (E : Ball × Ball × Ball × Ball → Prop) [DecidablePred E] :
    (outcomes₂.filter E).card = ∑ x ∈ outcomes₁,
      ((boxB.erase x.2 ×ˢ boxC₁ x.1 x.2).filter fun y ↦ E (x.1, x.2, y.1, y.2)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ω ↦ (ω.1, ω.2.1)) (t := outcomes₁)]
  · refine Finset.sum_congr rfl fun ⟨a, b⟩ hx ↦ ?_
    refine Finset.card_nbij' (fun ω ↦ (ω.2.2.1, ω.2.2.2)) (fun y ↦ (a, b, y.1, y.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a', b₁, b', c⟩ h
      simp only [Finset.coe_filter, Finset.mem_filter, outcomes₂, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨-, h₁, h₂⟩, hE⟩, rfl, rfl⟩ := h
      simpa using ⟨⟨by simpa using h₁, h₂⟩, hE⟩
    · rintro ⟨b', c⟩ h
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h
      simpa [outcomes₂] using ⟨⟨hx, by simpa using h.1.1, h.1.2⟩, h.2⟩
    · rintro ⟨a', b₁, b', c⟩ h
      simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rfl
    · intro y _
      rfl
  · rintro ⟨a, b, b', c⟩ h
    simp only [Finset.coe_filter, outcomes₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at h
    exact h.1.1

/-- 交換の後に C の赤玉が 2 個になるのは，B から赤玉を取り出し，C に残る玉も赤玉のとき。 -/
theorem card_boxC₂_inter_eq_two_iff {a b b' c : Ball} (ha : a ∈ boxA) (hb : b ∈ boxB)
    (hb' : b' ∈ boxB.erase b) (hc : c ∈ boxC₁ a b) :
    (boxC₂ a b b' c ∩ redBalls).card = 2 ↔ b' ∈ redBalls ∧ (boxC₁ a b).erase c ⊆ redBalls := by
  obtain ⟨hb'b, hb'B⟩ := Finset.mem_erase.1 hb'
  have hnot : b' ∉ (boxC₁ a b).erase c := by
    simp [boxC₁, hb'b, (ne_of_mem_box ha hb'B).symm]
  have hcard : (boxC₂ a b b' c).card = 2 := by
    rw [boxC₂, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hc, boxC₁,
      Finset.card_pair (ne_of_mem_box ha hb)]
  rw [← Finset.insert_subset_iff]
  change _ ↔ boxC₂ a b b' c ⊆ redBalls
  rw [← Finset.inter_eq_left]
  constructor
  · exact fun h ↦ Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, hcard])
  · exact fun h ↦ by rw [h, hcard]

/-- 最初に A から a，B から b を取り出したとき，交換の後に C の赤玉が 2 個になる (b', c) の個数：
b' は B に残る赤玉（b が赤玉なら 2 個，白玉なら 3 個），c は，もう一方が赤玉であるもの。 -/
theorem card_exchange {a b : Ball} (ha : a ∈ boxA) (hb : b ∈ boxB) :
    ((boxB.erase b ×ˢ boxC₁ a b).filter
      fun y ↦ (boxC₂ a b y.1 y.2 ∩ redBalls).card = 2).card =
      (if b ∈ redBalls then 2 else 3) *
        ((if b ∈ redBalls then 1 else 0) + if a ∈ redBalls then 1 else 0) := by
  have hab := ne_of_mem_box ha hb
  rw [Finset.filter_congr (q := fun y ↦ y.1 ∈ redBalls ∧ (boxC₁ a b).erase y.2 ⊆ redBalls)
    fun y hy ↦ card_boxC₂_inter_eq_two_iff ha hb (Finset.mem_product.1 hy).1
      (Finset.mem_product.1 hy).2, Finset.filter_product (fun b' ↦ b' ∈ redBalls)
      fun c ↦ (boxC₁ a b).erase c ⊆ redBalls, Finset.card_product]
  congr 1
  · have h3 : (boxB ∩ redBalls).card = 3 := by decide
    rw [Finset.filter_mem_eq_inter, Finset.erase_inter]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hb, h⟩), h3]
    · rw [Finset.erase_eq_of_notMem (by simp [h]), h3]
  · have h₁ : (boxC₁ a b).erase a = {b} := by
      simp [boxC₁, hab]
    have h₂ : (boxC₁ a b).erase b = {a} := by
      rw [boxC₁, Finset.pair_comm, Finset.erase_insert (by simp [hab.symm])]
    rw [boxC₁, Finset.card_filter, Finset.sum_pair hab, ← boxC₁, h₁, h₂]
    simp only [Finset.singleton_subset_iff]

/-- (1) (ii) (イ) C の中に赤玉が 2 個入る確率は 1/5。 -/
theorem part1_2 :
    prob outcomes₂ (fun (a, b, b', c) ↦ (boxC₂ a b b' c ∩ redBalls).card = 2) = 1 / 5 := by
  have h420 : outcomes₂.card = 420 := by
    have h := card_filter_outcomes₂ fun _ ↦ True
    simp only [Finset.filter_true] at h
    have h7 : boxB.card = 7 := by decide
    rw [h, Finset.sum_const_nat (m := 12), card_outcomes₁]
    intro x hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hx
    rw [Finset.card_product, Finset.card_erase_of_mem hb, h7, boxC₁,
      Finset.card_pair (ne_of_mem_box ha hb)]
  have h84 : (outcomes₂.filter fun (a, b, b', c) ↦ (boxC₂ a b b' c ∩ redBalls).card = 2).card =
      84 := by
    rw [card_filter_outcomes₂]
    refine (Finset.sum_congr rfl fun x hx ↦
      card_exchange (Finset.mem_product.1 hx).1 (Finset.mem_product.1 hx).2).trans ?_
    decide
  rw [prob, h84, h420]
  norm_num

/-- 長さ 1 の線分 OA を p : (1 - p) に内分する点 C は OC→ = p OA→。 -/
theorem sub_eq_smul_of_ratio {p : ℝ} {O A C : Plane} (hOA : dist O A = 1)
    (hC : C ∈ segment ℝ O A) (h : dist O C * (1 - p) = dist C A * p) :
    C - O = p • (A - O) := by
  rw [segment_eq_image_lineMap] at hC
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hC
  rw [dist_left_lineMap, dist_lineMap_right, hOA, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg (by linarith)] at h
  obtain rfl : t = p := by linarith
  rw [← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub]

/-- (2) (i) (ウ) OE→ = (p²/(1 - p + p²)) OA→ + ((1 - p)²/(1 - p + p²)) OB→。 -/
theorem part2_1 {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    E - O = (p ^ 2 / (1 - p + p ^ 2)) • (A - O) + ((1 - p) ^ 2 / (1 - p + p ^ 2)) • (B - O) := by
  obtain ⟨hO, hOA, hOB, hp0, hp1, ⟨hC, hC'⟩, ⟨hD, hD'⟩, ⟨hE₁, hE₂⟩, -⟩ := h
  have hC₁ := sub_eq_smul_of_ratio hOA hC hC'
  have hD₁ := sub_eq_smul_of_ratio (p := 1 - p) hOB hD (by rw [sub_sub_cancel]; exact hD')
  have hd : 1 - p + p ^ 2 ≠ 0 := by nlinarith
  obtain ⟨s, s', -, -, hs, hsE⟩ := hE₁
  obtain ⟨t, t', -, -, ht, htE⟩ := hE₂
  -- OE→ = s OA→ + (1 - s)(1 - p) OB→
  have h₁ : E - O = s • (A - O) + (s' * (1 - p)) • (B - O) := by
    rw [mul_smul, ← hD₁, ← hsE]
    linear_combination (norm := module) hs • O
  -- OE→ = p(1 - t) OA→ + t OB→
  have h₂ : E - O = (t' * p) • (A - O) + t • (B - O) := by
    rw [mul_smul, ← hC₁, ← htE]
    linear_combination (norm := module) ht • O
  obtain ⟨h₃, h₄⟩ := NyushiMath.coeff_eq_of_affineIndependent hO (h₁.symm.trans h₂)
  obtain rfl : s' = 1 - s := by linarith
  obtain rfl : t' = 1 - t := by linarith
  rw [h₁, h₄, show s = p ^ 2 / (1 - p + p ^ 2) by
      rw [eq_div_iff hd]; linear_combination h₃ + p * h₄,
    show t = (1 - p) ^ 2 / (1 - p + p ^ 2) by
      rw [eq_div_iff hd]; linear_combination -(1 - p) * h₃ - h₄]

/-- AF : FB = (1 - p)² : p²。F は直線 OE 上にあるので OF→ の係数の比は OE→ と同じ p² : (1 - p)² で，
F は AB 上にあるので係数の和は 1 である。 -/
theorem ratio_AF_FB {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    dist A F * p ^ 2 = dist F B * (1 - p) ^ 2 := by
  have hE := part2_1 h
  obtain ⟨hO, hOA, hOB, hp0, hp1, -, -, -, hFO, hFAB⟩ := h
  -- OF→ = k OE→
  rw [← vsub_vadd F O, vadd_left_mem_affineSpan_pair] at hFO
  obtain ⟨k, h₁⟩ := hFO
  rw [segment_eq_image_lineMap] at hFAB
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hFAB
  have h₂ : F - O = (1 - u) • (A - O) + u • (B - O) := by
    rw [← hu, AffineMap.lineMap_apply_module]
    module
  rw [vsub_eq_sub, vsub_eq_sub, hE, smul_add, smul_smul, smul_smul, h₂] at h₁
  obtain ⟨h₃, h₄⟩ := NyushiMath.coeff_eq_of_affineIndependent hO h₁
  rw [← hu, dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg hu0,
    Real.norm_of_nonneg (by linarith)]
  linear_combination dist A B * ((1 - p) ^ 2 * h₃ - p ^ 2 * h₄)

/-- AF : FB = 9 : 4 ⟺ p = 2/5。AF : FB = (1 - p)² : p² から。 -/
theorem ratio_iff {p : ℝ} {A B F : Plane} (hAB : A ≠ B) (hp0 : 0 < p) (hp1 : p < 1)
    (hF : F ∈ segment ℝ A B) (h : dist A F * p ^ 2 = dist F B * (1 - p) ^ 2) :
    dist A F * 4 = dist F B * 9 ↔ p = 2 / 5 := by
  have hsum := dist_add_dist_of_mem_segment hF
  have hAB' : 0 < dist A B := dist_pos.2 hAB
  constructor
  · intro h₁
    have hFB : 0 < dist F B := by linarith
    -- (1 - p)² : p² = 9 : 4 で，p，1 - p は正
    have h₂ : dist F B * ((5 * p - 2) * (p + 2)) = 0 := by
      linear_combination 4 * h - p ^ 2 * h₁
    have h₃ := (mul_eq_zero.1 ((mul_eq_zero.1 h₂).resolve_left hFB.ne')).resolve_right
      (by linarith)
    linarith
  · rintro rfl
    linarith

/-- OE→・OB→ = (p² cos∠AOB + (1 - p)²)/(1 - p + p²)。 -/
theorem inner_OE_OB {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    inner ℝ (E - O) (B - O) =
      p ^ 2 / (1 - p + p ^ 2) * Real.cos (EuclideanGeometry.angle A O B) +
        (1 - p) ^ 2 / (1 - p + p ^ 2) := by
  have hE := part2_1 h
  obtain ⟨-, hOA, hOB, -⟩ := h
  rw [dist_comm, dist_eq_norm] at hOA hOB
  rw [hE, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hOA, hOB, EuclideanGeometry.angle,
    vsub_eq_sub, vsub_eq_sub]
  ring

/-- (2) (ii) AF : FB = 9 : 4，OE→・OB→ = 1/2 であるのは，(エ) p = 2/5，(オ) cos∠AOB = 1/8 のとき。 -/
theorem part2_2 {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    (dist A F * 4 = dist F B * 9 ∧ inner ℝ (E - O) (B - O) = 1 / 2) ↔
      p = 2 / 5 ∧ Real.cos (EuclideanGeometry.angle A O B) = 1 / 8 := by
  have hin := inner_OE_OB h
  have hF := ratio_AF_FB h
  obtain ⟨hO, -, -, hp0, hp1, -, -, -, -, hFAB⟩ := h
  have hAB : A ≠ B := fun hAB ↦ by simpa using hO.injective.ne (show (1 : Fin 3) ≠ 2 by decide) hAB
  rw [ratio_iff hAB hp0 hp1 hFAB hF, hin]
  refine and_congr_right ?_
  rintro rfl
  constructor <;> intro h₁ <;> norm_num at h₁ ⊢ <;> linarith

/-- すべての項は正（a_{n-1} ≠ 0 なので，比の漸化式の分母は 0 にならない）。 -/
theorem IsSeq.pos {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  induction n, hn using Nat.le_induction with
  | base => rw [ha.1]; norm_num
  | succ n hn ih =>
    have h := ha.2 (n + 1) (by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.add_sub_cancel, div_eq_iff ih.ne'] at h
    rw [h]
    push_cast
    rw [add_sub_cancel_right]
    positivity

/-- 漸化式を a_{n+1} = (n + 1)/((n + 2)n) · a_n の形に直したもの。 -/
theorem IsSeq.succ {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) = (n + 1) / ((n + 2) * n) * a n := by
  have h := ha.2 (n + 1) (by omega)
  rw [Nat.add_sub_cancel, div_eq_iff (ha.pos hn).ne'] at h
  rw [h]
  push_cast
  ring

/-- (3) (i) (カ) a₃ = 1/8，(キ) n ≧ 6 のとき
a_n = a_{n-5} / ((n + 1)(n - 1)(n - 2)(n - 3)(n - 5))。 -/
theorem part3_1 {a : ℕ → ℝ} (ha : IsSeq a) :
    a 3 = 1 / 8 ∧ ∀ n : ℕ, 6 ≤ n →
      a n = a (n - 5) / ((n + 1) * (n - 1) * (n - 2) * (n - 3) * (n - 5)) := by
  constructor
  · have h₁ := ha.succ le_rfl
    have h₂ := ha.succ (n := 2) (by norm_num)
    norm_num [ha.1] at h₁ h₂
    rw [h₂, h₁]
    norm_num
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [ha.succ (n := m + 4) (by omega), ha.succ (n := m + 3) (by omega),
      ha.succ (n := m + 2) (by omega), ha.succ (n := m + 1) (by omega), ha.succ (by omega),
      Nat.add_sub_cancel]
    push_cast
    have h₁ : (m : ℝ) + 5 - 1 ≠ 0 := by linarith
    have h₂ : (m : ℝ) + 5 - 2 ≠ 0 := by linarith
    have h₃ : (m : ℝ) + 5 - 3 ≠ 0 := by linarith
    have h₅ : (m : ℝ) + 5 - 5 ≠ 0 := by linarith
    field_simp
    ring

/-- a_n = n/(n + 1)!。b_n = a_n/n とおくと b_n = b_{n-1}/(n + 1)，b₁ = 1/2 なので b_n = 1/(n + 1)!。 -/
theorem general_term {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = n / (n + 1).factorial := by
  have hb : a n / n = 1 / (n + 1).factorial := by
    induction n, hn using Nat.le_induction with
    | base => rw [ha.1]; norm_num
    | succ n hn ih =>
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hstep : a (n + 1) / ((n + 1 : ℕ) : ℝ) = 1 / (n + 2) * (a n / n) := by
        rw [ha.succ hn]
        push_cast
        field_simp
      rw [hstep, ih, Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
      ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [div_eq_iff hn'] at hb
  rw [hb]
  ring

/-- a_n = 1/n! - 1/(n + 1)!。 -/
theorem term_eq_sub {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / n.factorial - 1 / (n + 1).factorial := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  rw [general_term ha hn, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- (3) (ii) (ク) a_n = n/(n + 1)!，(ケ) a₁ + a₂ + … + a_n = 1 - 1/(n + 1)!。 -/
theorem part3_2 {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = n / (n + 1).factorial ∧
      ∑ k ∈ Finset.Icc 1 n, a k = 1 - 1 / (n + 1).factorial := by
  refine ⟨general_term ha hn, ?_⟩
  rw [Finset.sum_congr rfl fun k hk ↦ term_eq_sub ha (Finset.mem_Icc.1 hk).1]
  -- 途中の項が消え，最初と最後だけが残る
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- Q の x 座標は P と同じ p なので，Q(p, ap²)。 -/
theorem Q_eq {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) :
    Q = !₂[p, a * p ^ 2] := by
  obtain ⟨-, -, -, -, rfl, ⟨hQ, hpar⟩, -⟩ := h
  have hdir : Q -ᵥ !₂[p, b] ∈ yAxis.direction := by
    rw [← hpar.direction_eq]
    exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ _ _)
      (left_mem_affineSpan_pair ℝ _ _)
  rw [yAxis, direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  have h0 := congrArg (fun q : Plane ↦ q 0) ht
  simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero, smul_eq_mul,
    sub_zero, mul_zero] at h0
  have hQ0 : Q 0 = p := by linarith
  refine NyushiMath.eq_vec_iff_fin_two.2 ⟨hQ0, ?_⟩
  rw [← hQ0]
  exact hQ

/-- (4) (i) (コ) 接線 m の方程式は y = 2apx - ap²。 -/
theorem part4_1 {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) :
    tangent a Q = {q | q 1 = 2 * a * p * q 0 - a * p ^ 2} := by
  rw [Q_eq h]
  ext q
  simp only [tangent, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, deriv_f]
  constructor <;> intro hq <;> linarith

/-- 接線 m と y 軸の交点は S(0, -ap²)。 -/
theorem S_eq {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) :
    S = !₂[0, -(a * p ^ 2)] := by
  have hm := part4_1 h
  obtain ⟨-, -, -, -, -, -, ⟨hS, hS0⟩, -⟩ := h
  rw [hm] at hS
  have hS0 := mem_yAxis_iff.1 hS0
  refine NyushiMath.eq_vec_iff_fin_two.2 ⟨hS0, ?_⟩
  rw [Set.mem_ofPred_eq, hS0] at hS
  linarith

/-- QT→ は SQ→ と同じ向き：QT→ = ((b - ap²)/(2ap²)) SQ→。 -/
theorem T_sub_Q {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) :
    T - Q = ((b - a * p ^ 2) / (2 * a * p ^ 2)) • (Q - S) := by
  have hm := part4_1 h
  rw [Q_eq h, S_eq h]
  obtain ⟨ha, -, hp, -, -, -, -, hT, hTb⟩ := h
  rw [hm, Set.mem_ofPred_eq, show T 1 = b from hTb] at hT
  have hT0 : T 0 = (b + a * p ^ 2) / (2 * a * p) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [NyushiMath.eq_vec_iff_fin_two.2 ⟨hT0, hTb⟩, NyushiMath.vec_sub_fin_two,
    NyushiMath.vec_sub_fin_two, NyushiMath.vec_smul_fin_two, NyushiMath.vec_eq_iff_fin_two]
  constructor <;> field_simp <;> ring

/-- SR→ と QP→，SQ→ と QT→ はそれぞれ同じ向きなので，∠QSR = ∠PQT。 -/
theorem angle_QSR {a b p : ℝ} {P Q S T R : Plane} (h : Setting₄ a b p P Q S T)
    (hR0 : R ∈ yAxis) (hR1 : 0 < R 1) :
    EuclideanGeometry.angle Q S R = EuclideanGeometry.angle P Q T := by
  have hT := T_sub_Q h
  have hQ := Q_eq h
  have hS := S_eq h
  obtain ⟨ha, -, hp, hb, hP, -⟩ := h
  have hap : 0 < a * p ^ 2 := by positivity
  have hbp : 0 < b - a * p ^ 2 := by linarith
  have hPQ : P - Q = ((b - a * p ^ 2) / (R 1 + a * p ^ 2)) • (R - S) := by
    rw [hP, hQ, hS]
    have hR0 := mem_yAxis_iff.1 hR0
    have : R 1 + a * p ^ 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> simp [hR0]
    field_simp
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
    vsub_eq_sub, hT, hPQ, InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity),
    InnerProductGeometry.angle_comm]

/-- ∠RQS = ∠PQT ⟺ RQ = RS。∠PQT = ∠QSR なので，三角形 QRS の 2 角が等しいことになる。 -/
theorem angle_RQS_eq_iff {a b p : ℝ} {P Q S T R : Plane} (h : Setting₄ a b p P Q S T)
    (hR0 : R ∈ yAxis) (hR1 : 0 < R 1) :
    EuclideanGeometry.angle R Q S = EuclideanGeometry.angle P Q T ↔ dist R Q = dist R S := by
  rw [← angle_QSR h hR0 hR1, EuclideanGeometry.angle_comm Q S R]
  refine ⟨fun hang ↦ EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi hang ?_,
    EuclideanGeometry.angle_eq_angle_of_dist_eq⟩
  -- Q は y 軸上にないので，R は線分 QS 上にない
  intro hpi
  have hQ := Q_eq h
  have hS := S_eq h
  obtain ⟨-, -, hp, -⟩ := h
  obtain ⟨⟨r, -, hr⟩, -, hRS⟩ := EuclideanGeometry.angle_eq_pi_iff_sbtw.1 hpi
  have h0 := congrArg (fun q : Plane ↦ q 0) hr
  simp only [AffineMap.lineMap_apply_module, hQ, hS, mem_yAxis_iff.1 hR0, PiLp.add_apply,
    PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero, add_zero] at h0
  obtain rfl : r = 1 := by linarith [(mul_eq_zero.1 h0).resolve_right hp]
  exact hRS (by rw [← hr, AffineMap.lineMap_apply_one])

/-- RQ = RS ⟺ R の y 座標は 1/(4a)。R(0, r) とすると p² + (r - ap²)² = (r + ap²)²。 -/
theorem dist_RQ_eq_RS_iff {a b p : ℝ} {P Q S T R : Plane} (h : Setting₄ a b p P Q S T)
    (hR0 : R ∈ yAxis) : dist R Q = dist R S ↔ R 1 = 1 / (4 * a) := by
  have hQ := Q_eq h
  have hS := S_eq h
  obtain ⟨ha, -, hp, -⟩ := h
  have hR0 := mem_yAxis_iff.1 hR0
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, NyushiMath.dist_sq_eq_fin_two,
    NyushiMath.dist_sq_eq_fin_two, hQ, hS, hR0, eq_div_iff (by positivity)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h₁
    -- p² = 4arp²
    have h₂ : p ^ 2 * (R 1 * (4 * a) - 1) = 0 := by linear_combination -h₁
    linarith [(mul_eq_zero.1 h₂).resolve_left (by positivity)]
  · intro h₁
    linear_combination -p ^ 2 * h₁

/-- (4) (ii) (サ) 点 R の座標は (0, 1/(4a))。 -/
theorem part4_2 {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) (R : Plane) :
    IsR P Q S T R ↔ R = !₂[0, 1 / (4 * a)] := by
  constructor
  · rintro ⟨⟨hR0, hR1⟩, hang⟩
    have hRQS := (angle_RQS_eq_iff h hR0 hR1).1 hang
    have hR := (dist_RQ_eq_RS_iff h hR0).1 hRQS
    exact NyushiMath.eq_vec_iff_fin_two.2 ⟨mem_yAxis_iff.1 hR0, hR⟩
  · rintro rfl
    have ha : 0 < a := h.1
    have hR0 : (!₂[0, 1 / (4 * a)] : Plane) ∈ yAxis := mem_yAxis_iff.2 (by simp)
    have hR1 : 0 < (!₂[0, 1 / (4 * a)] : Plane) 1 := by simpa using ha
    exact ⟨⟨hR0, hR1⟩, (angle_RQS_eq_iff h hR0 hR1).2
      ((dist_RQ_eq_RS_iff h hR0).2 (by simp))⟩

/-! ### (5) の補題

立方体の中心 M を原点とし，3 辺の向きの単位ベクトル e₀，e₁，e₂ を軸の向きとする座標をとる。点 X の
座標は ⟪e_i, X - M⟫ で，T は |⟪e_i, X - M⟫| ≦ 1 (i = 0，1，2) の部分になる。 -/

section Cube

variable {V M c : Space} {u : Fin 3 → Space} {e : OrthonormalBasis (Fin 3) ℝ Space} {r : ℝ}

/-- 3 辺のベクトルは，互いに垂直な単位ベクトル e₀，e₁，e₂ の 2 倍。 -/
theorem exists_orthonormalBasis (hu : IsCubeEdges u) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ Space, ∀ i, u i = (2 : ℝ) • e i := by
  have ho : Orthonormal ℝ (Set.univ.domRestrict fun i ↦ (2⁻¹ : ℝ) • u i) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Set.domRestrict_apply, norm_smul, hu.1]
      norm_num
    · change inner ℝ ((2⁻¹ : ℝ) • u i) ((2⁻¹ : ℝ) • u j) = 0
      rw [real_inner_smul_left, real_inner_smul_right,
        hu.2 _ _ fun h ↦ hij (Subtype.ext h), mul_zero, mul_zero]
  obtain ⟨e, he⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨e, fun i ↦ by rw [he i (Set.mem_univ i), smul_smul]; norm_num⟩

/-- 頂点の座標は 1 か -1。 -/
theorem vertex_eq (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i) (s : Finset (Fin 3)) :
    vertex V u s = M + ∑ i, (if i ∈ s then (1 : ℝ) else -1) • e i := by
  have h : ∑ i ∈ s, u i = ∑ i, if i ∈ s then u i else 0 := by simp
  rw [vertex, hM, h, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [he]
    module
  · module

/-- 頂点の座標（内積の形）。 -/
theorem inner_vertex (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i)
    (s : Finset (Fin 3)) (i : Fin 3) :
    inner ℝ (e i) (vertex V u s - M) = if i ∈ s then (1 : ℝ) else -1 := by
  rw [vertex_eq he hM, add_sub_cancel_left, e.orthonormal.inner_right_fintype]

/-- 距離の 2 乗は座標の差の 2 乗の和。 -/
theorem dist_sq_eq_sum (M X Y : Space) :
    dist X Y ^ 2 = ∑ i, (inner ℝ (e i) (X - M) - inner ℝ (e i) (Y - M)) ^ 2 := by
  rw [dist_eq_norm, ← e.sum_sq_inner_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_sub_right, sub_sub_sub_cancel_right]

/-- いくつかの頂点の第 i 座標がすべて k なら，それらを通る直線・平面の点の第 i 座標も k。 -/
theorem inner_eq_of_mem_affineSpan {F : Set (Finset (Fin 3))} {i : Fin 3} {k : ℝ}
    (h : ∀ s ∈ F, inner ℝ (e i) (vertex V u s - M) = k) {X : Space}
    (hX : X ∈ affineSpan ℝ (vertex V u '' F)) : inner ℝ (e i) (X - M) = k := by
  refine affineSpan_induction (p := fun X ↦ inner ℝ (e i) (X - M) = k) hX ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  · intro t x y z hx hy hz
    rw [vsub_eq_sub, vadd_eq_add, show t • (x - y) + z - M = t • ((x - M) - (y - M)) + (z - M) by
      module, inner_add_right, real_inner_smul_right, inner_sub_right, hx, hy, hz]
    ring

/-- 球 S が直線・平面 L に接するとき，L が辺 u_i に平行なら，接点と S の中心 c の第 i 座標は等しい
（接点は c から L に下ろした垂線の足）。 -/
theorem inner_foot_eq (he : ∀ i, u i = (2 : ℝ) • e i) {F : Set (Finset (Fin 3))} {P : Space}
    (h : (affineSpan ℝ (vertex V u '' F) : Set Space) ∩ Metric.sphere c r = {P}) {i : Fin 3}
    {s : Finset (Fin 3)} (his : i ∉ s) (hs : s ∈ F) (hs' : insert i s ∈ F) :
    inner ℝ (e i) (P - M) = inner ℝ (e i) (c - M) := by
  have ht := (NyushiMath.inter_sphere_eq_singleton_iff ⟨c, r⟩ _ P).1 h
  have h₁ := ht.inner_left_eq_zero_of_mem (subset_affineSpan ℝ _ (Set.mem_image_of_mem _ hs))
  have h₂ := ht.inner_left_eq_zero_of_mem (subset_affineSpan ℝ _ (Set.mem_image_of_mem _ hs'))
  have h₃ : vertex V u (insert i s) - P - (vertex V u s - P) = (2 : ℝ) • e i := by
    rw [vertex, vertex, Finset.sum_insert his, he i]
    module
  simp only [vsub_eq_sub] at h₁ h₂
  have h₄ : inner ℝ ((2 : ℝ) • e i) (P - c) = 0 := by
    rw [← h₃, inner_sub_left, h₁, h₂, sub_zero]
  rw [real_inner_smul_left] at h₄
  rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right]
  linarith

/-- 中心 M の球面が，いくつかの頂点を通る直線・平面に，それらの頂点の凸包の点 P で接する条件：
半径 MP がその直線・平面に垂直。 -/
theorem touches_of_inner_eq_zero {F : Set (Finset (Fin 3))} {P : Space}
    (hP : P ∈ convexHull ℝ (vertex V u '' F))
    (h : ∀ s ∈ F, inner ℝ (vertex V u s - P) (P - M) = 0) (hr : dist P M = r) :
    Touches (Metric.sphere M r) (convexHull ℝ (vertex V u '' F)) := by
  refine ⟨P, hP, ?_⟩
  rw [affineSpan_convexHull]
  refine (NyushiMath.inter_sphere_eq_singleton_iff ⟨M, r⟩ _ P).2
    ⟨hr, convexHull_subset_affineSpan _ hP, affineSpan_le.2 ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left).2 (h s hs)

/-- 辺は両端の 2 頂点の凸包。 -/
theorem segment_eq_convexHull (i : Fin 3) (s : Finset (Fin 3)) :
    segment ℝ (vertex V u s) (vertex V u (insert i s)) =
      convexHull ℝ (vertex V u '' {s, insert i s}) := by
  rw [Set.image_pair, convexHull_pair]

/-- 頂点 V + Σ_{i ∈ s} u_i を，中心 M から見た形に直したもの。 -/
theorem vertex_eq_sub (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i)
    (s : Finset (Fin 3)) : vertex V u s = M - ∑ i, e i + (2 : ℝ) • ∑ i ∈ s, e i := by
  rw [vertex, hM, add_sub_cancel_right, Finset.smul_sum]
  simp only [he]

/-- 接点 P は球面上にある。 -/
theorem mem_sphere_of_inter {L : Set Space} {P : Space} (h : L ∩ Metric.sphere c r = {P}) :
    dist P c = r :=
  ((Set.ext_iff.1 h P).2 rfl).2

/-- 直線・平面と球面が共有点をもてば，球の半径は 0 以上。 -/
theorem nonneg_of_inter_sphere {L : Set Space} {P : Space} (h : L ∩ Metric.sphere c r = {P}) :
    0 ≤ r :=
  mem_sphere_of_inter h ▸ dist_nonneg

/-- (5) (i)：6 つの面に接する球の中心 c と，向かい合う 2 つの面との距離は，どちらも r。 -/
theorem radius_sq_of_isInscribed (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i)
    (h : IsInscribed V u c r) (i : Fin 3) :
    r ^ 2 = (-1 - inner ℝ (e i) (c - M)) ^ 2 ∧ r ^ 2 = (1 - inner ℝ (e i) (c - M)) ^ 2 := by
  constructor
  · obtain ⟨P, hPK, hP⟩ := h _ ⟨i, Or.inl rfl⟩
    rw [affineSpan_convexHull] at hP
    have hi : inner ℝ (e i) (P - M) = -1 := inner_eq_of_mem_affineSpan
      (fun s (hs : i ∉ s) ↦ by rw [inner_vertex he hM, ite_eq_right hs])
      (convexHull_subset_affineSpan _ hPK)
    have hPr : dist P c = r := mem_sphere_of_inter hP
    rw [← hPr, dist_sq_eq_sum (e := e) M, Finset.sum_eq_single i, hi]
    · intro j _ hj
      rw [inner_foot_eq he hP (i := j) (s := ∅) (by simp) (by simp) (by simpa using hj.symm),
        sub_self, zero_pow two_ne_zero]
    · simp
  · obtain ⟨P, hPK, hP⟩ := h _ ⟨i, Or.inr rfl⟩
    rw [affineSpan_convexHull] at hP
    have hi : inner ℝ (e i) (P - M) = 1 := inner_eq_of_mem_affineSpan
      (fun s (hs : i ∈ s) ↦ by rw [inner_vertex he hM, ite_eq_left hs])
      (convexHull_subset_affineSpan _ hPK)
    have hPr : dist P c = r := mem_sphere_of_inter hP
    rw [← hPr, dist_sq_eq_sum (e := e) M, Finset.sum_eq_single i, hi]
    · intro j _ hj
      rw [inner_foot_eq he hP (i := j) (s := {i}) (by simpa using hj) (by simp) (by simp),
        sub_self, zero_pow two_ne_zero]
    · simp

/-- (5) (iii)：頂点 s から u_i の向きに出る辺に接する球の中心 c と，その辺との距離は r。 -/
theorem radius_sq_of_touchesEdges (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i)
    (h : TouchesEdges V u c r) {i : Fin 3} {s : Finset (Fin 3)} (his : i ∉ s) :
    r ^ 2 = ∑ j ∈ Finset.univ.erase i,
      ((if j ∈ s then (1 : ℝ) else -1) - inner ℝ (e j) (c - M)) ^ 2 := by
  obtain ⟨P, hPK, hP⟩ := h _ ⟨i, s, his, rfl⟩
  rw [segment_eq_convexHull] at hPK hP
  rw [affineSpan_convexHull] at hP
  have hPr : dist P c = r := mem_sphere_of_inter hP
  rw [← hPr, dist_sq_eq_sum (e := e) M, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    inner_foot_eq he hP his (by simp) (by simp), sub_self, zero_pow two_ne_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji := Finset.ne_of_mem_erase hj
  congr 2
  refine inner_eq_of_mem_affineSpan (fun t ht ↦ ?_) (convexHull_subset_affineSpan _ hPK)
  rw [inner_vertex he hM]
  rcases ht with rfl | rfl <;> simp [hji]

/-- 座標がすべて 0 の点は中心 M。 -/
theorem eq_center (h : ∀ i, inner ℝ (e i) (c - M) = 0) : c = M := by
  have h₁ := dist_sq_eq_sum (e := e) M c M
  simp only [h, sub_self, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at h₁
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁)

/-- 12 辺すべてに接する球の中心は立方体の中心 M で，半径は √2。 -/
theorem center_and_radius_of_touchesEdges (he : ∀ i, u i = (2 : ℝ) • e i)
    (hM : M = V + ∑ i, e i) (h : TouchesEdges V u c r) : c = M ∧ r = √2 := by
  -- u_i に平行な辺のうち，第 j 座標が -1，1 のものまでの距離が等しいので，c の第 j 座標は 0
  have h0 (i j k : Fin 3) (hij : i ≠ j) (hu : Finset.univ.erase i = {j, k}) (hjk : j ≠ k) :
      inner ℝ (e j) (c - M) = 0 := by
    have h₁ := radius_sq_of_touchesEdges he hM h (i := i) (s := ∅) (by simp)
    have h₂ := radius_sq_of_touchesEdges he hM h (i := i) (s := {j}) (by simpa using hij)
    rw [hu, Finset.sum_pair hjk] at h₁ h₂
    simp only [Finset.notMem_empty, ite_false, Finset.mem_singleton, ite_true, hjk.symm] at h₁ h₂
    linarith
  have hc₀ := h0 1 0 2 (by decide) (by decide) (by decide)
  have hc₁ := h0 0 1 2 (by decide) (by decide) (by decide)
  have hc₂ := h0 0 2 1 (by decide) (by decide) (by decide)
  refine ⟨eq_center (e := e) fun i ↦ by fin_cases i <;> assumption, ?_⟩
  have h₁ := radius_sq_of_touchesEdges he hM h (i := 0) (s := ∅) (by simp)
  rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide), hc₁,
    hc₂] at h₁
  have hr : 0 ≤ r := by
    obtain ⟨P, -, hP⟩ := h _ ⟨0, ∅, by simp, rfl⟩
    exact nonneg_of_inter_sphere hP
  rw [← Real.sqrt_sq hr, h₁]
  norm_num

/-- 立方体の中心 M を中心とする半径 √2 の球は，12 辺すべてに中点で接する。 -/
theorem touchesEdges_center (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i) :
    TouchesEdges V u M (√2) := by
  rintro _ ⟨i, s, his, rfl⟩
  rw [segment_eq_convexHull]
  -- 辺の中点 P：第 i 座標は 0，ほかの座標は 1 か -1
  set P := M + ∑ j, (if j = i then (0 : ℝ) else if j ∈ s then 1 else -1) • e j with hPdef
  have hPi (j : Fin 3) :
      inner ℝ (e j) (P - M) = if j = i then (0 : ℝ) else if j ∈ s then 1 else -1 := by
    rw [hPdef, add_sub_cancel_left, e.orthonormal.inner_right_fintype]
  have h₁ : vertex V u s = P - e i := by
    rw [vertex_eq he hM, hPdef, add_sub_assoc]
    congr 1
    rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_right his, ite_eq_left rfl]
    have h : ∑ j ∈ Finset.univ.erase i, (if j ∈ s then (1 : ℝ) else -1) • e j =
        ∑ j ∈ Finset.univ.erase i, (if j = i then (0 : ℝ) else if j ∈ s then 1 else -1) • e j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [h]
    module
  have h₂ : vertex V u (insert i s) = P + e i := by
    have h : vertex V u (insert i s) = vertex V u s + u i := by
      rw [vertex, vertex, Finset.sum_insert his]
      abel
    rw [h, h₁, he]
    module
  refine touches_of_inner_eq_zero (P := P) ?_ ?_ ?_
  · have h : P = midpoint ℝ (vertex V u s) (vertex V u (insert i s)) := by
      rw [h₁, h₂, midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [h]
    exact (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ ⟨s, by simp, rfl⟩)
      (subset_convexHull ℝ _ ⟨insert i s, by simp, rfl⟩)
  · rintro t (rfl | rfl)
    · rw [h₁, sub_sub_cancel_left, inner_neg_left, hPi, ite_eq_left rfl, neg_zero]
    · rw [h₂, add_sub_cancel_left, hPi, ite_eq_left rfl]
  · have h : dist P M ^ 2 = 2 := by
      rw [dist_sq_eq_sum (e := e) M, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hPi,
        ite_eq_left rfl, Finset.sum_congr rfl fun j hj ↦ show _ = (1 : ℝ) by
          rw [hPi, ite_eq_right (Finset.ne_of_mem_erase hj)]
          split_ifs <;> simp]
      simp
    rw [← h, Real.sqrt_sq dist_nonneg]

open scoped Pointwise in
/-- 立方体 T は，中心 M から見た座標がすべて -1 以上 1 以下の部分。 -/
theorem mem_cube_iff (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i) {X : Space} :
    X ∈ cube V u ↔ ∀ i, |inner ℝ (e i) (X - M)| ≤ 1 := by
  have hrange : Set.range (vertex V u) = V +ᵥ ∑ i, ({0, u i} : Set Space) := by
    ext Y
    simp only [Set.mem_range, Set.mem_vadd_set, Set.mem_finsetSum, vadd_eq_add]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨fun i ↦ if i ∈ s then u i else 0, fun {i} _ ↦ by
          by_cases h : i ∈ s <;> simp [h], rfl⟩,
        by simp [vertex]⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨Finset.univ.filter fun i ↦ g i = u i, ?_⟩
      rw [vertex, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hg (Finset.mem_univ i) with h | h
      · rw [h]
        split_ifs with h'
        · exact h'.symm
        · rfl
      · rw [Set.mem_singleton_iff.1 h, ite_eq_left rfl]
  have hsub (t : Fin 3 → ℝ) : V + ∑ i, t i • u i - M = ∑ i, (2 * t i - 1) • e i := by
    simp only [hM, he, smul_smul, sub_smul, one_smul, Finset.sum_sub_distrib, mul_comm (2 : ℝ)]
    abel
  rw [cube, hrange, convexHull_vadd, ← parallelepiped_eq_convexHull, Set.mem_vadd_set]
  simp only [mem_parallelepiped_iff, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩ i
    rw [hsub, e.orthonormal.inner_right_fintype, abs_le]
    have h0 := ht0 i
    have h1 := ht1 i
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    constructor <;> linarith
  · intro h
    refine ⟨_, ⟨fun i ↦ (inner ℝ (e i) (X - M) + 1) / 2, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩, ?_⟩
    · have := (abs_le.1 (h i)).1
      simp only [Pi.zero_apply]
      linarith
    · have := (abs_le.1 (h i)).2
      simp only [Pi.one_apply]
      linarith
    · rw [← sub_left_inj (a := M), hsub]
      conv_rhs => rw [← e.sum_repr (X - M)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [e.repr_apply_apply]
      congr 1
      ring

end Cube

/-- 球冠の体積：中心 M，半径 √2 の球のうち，M から向き v（単位ベクトル）に 1 だけ離れた平面より外側の
部分の体積は ∫₁^√2 π(2 - t²)dt = π(4√2 - 5)/3。 -/
theorem volume_cap {v : Space} (hv : ‖v‖ = 1) (M : Space) :
    volume {X | dist X M ≤ √2 ∧ 1 < inner ℝ v (X - M)} =
      ENNReal.ofReal (Real.pi * (4 * √2 - 5) / 3) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  -- 平面上の部分を加えても体積は変わらない
  have hclosed : volume {X | dist X M ≤ √2 ∧ 1 < inner ℝ v (X - M)} =
      volume {X | dist X M ≤ √2 ∧ 1 ≤ inner ℝ v (X - M)} := by
    refine le_antisymm (measure_mono fun X hX ↦ ⟨hX.1, hX.2.le⟩) ?_
    have hplane : volume {X : Space | (innerₛₗ ℝ v) X = 1 + inner ℝ v M} = 0 := by
      refine NyushiMath.addHaar_setOf_linear_eq volume (fun h ↦ ?_) _
      have h₁ := LinearMap.congr_fun h v
      rw [innerₛₗ_apply_apply, real_inner_self_eq_norm_sq, hv] at h₁
      norm_num at h₁
    refine (measure_mono (t := {X | dist X M ≤ √2 ∧ 1 < inner ℝ v (X - M)} ∪
      {X : Space | (innerₛₗ ℝ v) X = 1 + inner ℝ v M}) fun X hX ↦ ?_).trans
      ((measure_union_le _ _).trans (by rw [hplane, add_zero]))
    rcases hX.2.lt_or_eq with h | h
    · exact Or.inl ⟨hX.1, h⟩
    · right
      rw [inner_sub_right] at h
      rw [Set.mem_ofPred_eq, innerₛₗ_apply_apply]
      linarith
  -- v の向きの軸からの距離で表す
  have hset : {X | dist X M ≤ √2 ∧ 1 ≤ inner ℝ v (X - M)} =
      {q : Space | inner ℝ v (q - M) ∈ Set.Icc 1 (√2) ∧
        (fun _ ↦ (0 : ℝ)) (inner ℝ v (q - M)) ≤ dist q (M + inner ℝ v (q - M) • v) ∧
        dist q (M + inner ℝ v (q - M) • v) ≤
          (fun t ↦ √(2 - t ^ 2)) (inner ℝ v (q - M))} := by
    ext X
    set t := inner ℝ v (X - M) with ht
    have hpyth : dist X (M + t • v) ^ 2 = dist X M ^ 2 - t ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, ← sub_sub, norm_sub_sq_real, real_inner_smul_right,
        real_inner_comm, ← ht, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have htle : t ≤ dist X M := by
      have := real_inner_le_norm v (X - M)
      rwa [hv, one_mul, ← dist_eq_norm] at this
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, ← ht]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨h₂, htle.trans h₁⟩, dist_nonneg, Real.le_sqrt_of_sq_le ?_⟩
      rw [hpyth]
      nlinarith [dist_nonneg (x := X) (y := M)]
    · rintro ⟨⟨h₂, h₃⟩, -, h₁⟩
      refine ⟨Real.le_sqrt_of_sq_le ?_, h₂⟩
      rw [Real.le_sqrt dist_nonneg (by nlinarith), hpyth] at h₁
      linarith
  have hfin : volume {X | dist X M ≤ √2 ∧ 1 ≤ inner ℝ v (X - M)} ≠ ⊤ :=
    ((measure_mono (s := {X | dist X M ≤ √2 ∧ 1 ≤ inner ℝ v (X - M)})
      (t := Metric.closedBall M (√2)) fun X hX ↦ hX.1).trans_lt
      measure_closedBall_lt_top).ne
  have hrot := NyushiMath.volume_solid_of_revolution_axis (O := M) hv (a := 1) (b := √2)
    (f := fun t ↦ √(2 - t ^ 2)) (g := fun _ ↦ 0) (by fun_prop) (by fun_prop) h1
    (fun _ _ ↦ le_rfl) fun _ _ ↦ Real.sqrt_nonneg _
  rw [hclosed, ← ENNReal.ofReal_toReal hfin, hset, hrot]
  congr 1
  have hint : ∫ t in (1 : ℝ)..√2, (√(2 - t ^ 2) ^ 2 - 0 ^ 2) = ∫ t in (1 : ℝ)..√2, (2 - t ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le h1] at ht
    rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2]), zero_pow two_ne_zero, sub_zero]
  rw [hint, intervalIntegral.integral_sub (by simp) (by simp), integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, h2]
  norm_num [h3]
  ring

/-- (5) (iii) (ソ)：S のうち T の外側にある部分は，6 つの面の外側の球冠に分かれる。2 つの球冠に共通する点は
ない（座標の 2 乗が 2 つとも 1 より大きいと，M からの距離が √2 を超える）ので，体積は球冠の 6 倍。 -/
theorem volume_diff_cube {V M : Space} {u : Fin 3 → Space} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : ∀ i, u i = (2 : ℝ) • e i) (hM : M = V + ∑ i, e i) :
    volume (Metric.closedBall M (√2) \ cube V u) =
      ENNReal.ofReal ((8 * √2 - 10) * Real.pi) := by
  -- 6 つの面の外向きの単位ベクトル
  let v : Fin 3 × Bool → Space := fun k ↦ if k.2 then e k.1 else -e k.1
  have hv (k) : ‖v k‖ = 1 := by
    simp only [v]
    split_ifs <;> simp
  let cap : Fin 3 × Bool → Set Space := fun k ↦ {X | dist X M ≤ √2 ∧ 1 < inner ℝ (v k) (X - M)}
  have hunion : Metric.closedBall M (√2) \ cube V u = ⋃ k, cap k := by
    ext X
    simp only [Set.mem_sdiff, Metric.mem_closedBall, mem_cube_iff he hM, not_forall, not_le,
      Set.mem_iUnion, cap, Set.mem_ofPred_eq, exists_and_left, Prod.exists, Bool.exists_bool, v,
      lt_abs, inner_neg_left, ite_true, Bool.false_eq_true, ite_false]
    exact and_congr_right fun _ ↦ exists_congr fun _ ↦ or_comm
  have hdisj : Pairwise (Function.onFun Disjoint cap) := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ hne
    refine Set.disjoint_left.2 fun X ⟨hX, h₁⟩ ⟨_, h₂⟩ ↦ ?_
    have hsq {b : Bool} {i : Fin 3} (h : 1 < inner ℝ (v (i, b)) (X - M)) :
        1 < inner ℝ (e i) (X - M) ^ 2 := by
      cases b
      · simp only [v, Bool.false_eq_true, ite_false, inner_neg_left] at h
        nlinarith
      · simp only [v, ite_true] at h
        nlinarith
    by_cases hij : i = j
    · subst hij
      cases b <;> cases b' <;>
        simp only [v, ite_true, Bool.false_eq_true, ite_false, inner_neg_left, ne_eq,
          not_true_eq_false] at h₁ h₂ hne <;> linarith
    · have h₃ : dist X M ^ 2 ≤ 2 := by
        rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        exact pow_le_pow_left₀ dist_nonneg hX 2
      have h₄ : inner ℝ (e i) (X - M) ^ 2 + inner ℝ (e j) (X - M) ^ 2 ≤ dist X M ^ 2 := by
        rw [dist_eq_norm, ← e.sum_sq_inner_right, ← Finset.sum_pair hij
          (f := fun k ↦ inner ℝ (e k) (X - M) ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ sq_nonneg _
      linarith [hsq h₁, hsq h₂]
  have hmeas (k) : MeasurableSet (cap k) := by
    have h₁ : MeasurableSet {X : Space | dist X M ≤ √2} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have h₂ : MeasurableSet {X : Space | 1 < inner ℝ (v k) (X - M)} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    exact h₁.inter h₂
  have h1 : 5 / 4 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype,
    Finset.sum_congr rfl fun k _ ↦ volume_cap (hv k) M, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

/-- (5) (i) (シ) 球 S が立方体 T に内接するとき r = 1。 -/
theorem part5_1 (V : Space) {u : Fin 3 → Space} (hu : IsCubeEdges u) (r : ℝ) :
    (∃ c, IsInscribed V u c r) ↔ r = 1 := by
  obtain ⟨e, he⟩ := exists_orthonormalBasis hu
  obtain ⟨M, hM⟩ : ∃ M, M = V + ∑ i, e i := ⟨_, rfl⟩
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h₁, h₂⟩ := radius_sq_of_isInscribed he hM hc 0
    have hr : 0 ≤ r := by
      obtain ⟨P, -, hP⟩ := hc _ ⟨0, Or.inl rfl⟩
      exact nonneg_of_inter_sphere hP
    -- 向かい合う 2 面までの距離が等しいので，c は 2 面の中間にある
    have h₃ : inner ℝ (e 0) (c - M) = 0 := by linarith
    rw [h₃] at h₁
    nlinarith
  · rintro rfl
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl | rfl⟩
    · refine touches_of_inner_eq_zero (P := M - e i) ?_ (fun s hs ↦ ?_) (by simp)
      · -- 面の中心は，面の対角線の中点
        have h : M - e i = midpoint ℝ (vertex V u ∅) (vertex V u {i}ᶜ) := by
          rw [vertex_eq_sub he hM ∅, vertex_eq_sub he hM {i}ᶜ, midpoint_eq_smul_add, invOf_eq_inv]
          simp only [Finset.sum_empty, ← Finset.sum_compl_add_sum {i}, Finset.sum_singleton]
          module
        rw [h]
        exact (convex_convexHull ℝ _).midpoint_mem
          (subset_convexHull ℝ _ ⟨∅, by simp, rfl⟩) (subset_convexHull ℝ _ ⟨{i}ᶜ, by simp, rfl⟩)
      · have h := inner_vertex (V := V) he hM s i
        rw [ite_eq_right (show i ∉ s from hs)] at h
        rw [show vertex V u s - (M - e i) = vertex V u s - M + e i by abel,
          sub_sub_cancel_left, inner_neg_right, inner_add_left, real_inner_comm, h,
          real_inner_self_eq_norm_sq, e.norm_eq_one]
        norm_num
    · refine touches_of_inner_eq_zero (P := M + e i) ?_ (fun s hs ↦ ?_) (by simp)
      · have h : M + e i = midpoint ℝ (vertex V u {i}) (vertex V u Finset.univ) := by
          rw [vertex_eq_sub he hM {i}, vertex_eq_sub he hM Finset.univ,
            midpoint_eq_smul_add, invOf_eq_inv]
          simp only [Finset.sum_singleton]
          module
        rw [h]
        exact (convex_convexHull ℝ _).midpoint_mem
          (subset_convexHull ℝ _ ⟨{i}, by simp, rfl⟩)
          (subset_convexHull ℝ _ ⟨Finset.univ, by simp, rfl⟩)
      · have h := inner_vertex (V := V) he hM s i
        rw [ite_eq_left (show i ∈ s from hs)] at h
        rw [show vertex V u s - (M + e i) = vertex V u s - M - e i by abel,
          add_sub_cancel_left, inner_sub_left, real_inner_comm, h,
          real_inner_self_eq_norm_sq, e.norm_eq_one]
        norm_num

/-- (5) (ii) (ス) 球 S が立方体 T に外接するとき r = √3。 -/
theorem part5_2 (V : Space) {u : Fin 3 → Space} (hu : IsCubeEdges u) (r : ℝ) :
    (∃ c, IsCircumscribed V u c r) ↔ r = √3 := by
  obtain ⟨e, he⟩ := exists_orthonormalBasis hu
  obtain ⟨M, hM⟩ : ∃ M, M = V + ∑ i, e i := ⟨_, rfl⟩
  have hdist (c) (s) : dist (vertex V u s) c ^ 2 =
      ∑ j, ((if j ∈ s then (1 : ℝ) else -1) - inner ℝ (e j) (c - M)) ^ 2 := by
    rw [dist_sq_eq_sum (e := e) M]
    simp only [inner_vertex he hM]
  constructor
  · rintro ⟨c, hc⟩
    have h (s) := (hdist c s).symm.trans (congrArg (· ^ 2) (hc s))
    have hr : 0 ≤ r := (hc ∅) ▸ dist_nonneg
    -- 頂点 ∅，{j} までの距離が等しいので，c の第 j 座標は 0
    have h0 := h ∅
    have h₁ := h {0}
    have h₂ := h {1}
    have h₃ := h {2}
    simp only [Fin.sum_univ_three, Finset.notMem_empty, Finset.mem_singleton, Fin.isValue,
      ite_true, ite_false, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at h0 h₁ h₂ h₃
    have hc₀ : inner ℝ (e 0) (c - M) = 0 := by linarith
    have hc₁ : inner ℝ (e 1) (c - M) = 0 := by linarith
    have hc₂ : inner ℝ (e 2) (c - M) = 0 := by linarith
    rw [hc₀, hc₁, hc₂] at h0
    rw [← Real.sqrt_sq hr, ← h0]
    norm_num
  · rintro rfl
    refine ⟨M, fun s ↦ ?_⟩
    have h : dist (vertex V u s) M ^ 2 = 3 := by
      rw [hdist, Finset.sum_congr rfl fun j _ ↦ show _ = (1 : ℝ) by
        rw [sub_self, inner_zero_right]
        split_ifs <;> norm_num]
      simp
    rw [Metric.mem_sphere, ← h, Real.sqrt_sq dist_nonneg]

/-- (5) (iii) 球 S が立方体 T の 12 辺すべてに接するとき (セ) r = √2 であり，(ソ) S のうち T の外側にある
部分の体積は (8√2 - 10)π。 -/
theorem part5_3 (V : Space) {u : Fin 3 → Space} (hu : IsCubeEdges u) :
    (∀ r, (∃ c, TouchesEdges V u c r) ↔ r = √2) ∧
      ∀ c r, TouchesEdges V u c r →
        volume (Metric.closedBall c r \ cube V u) =
          ENNReal.ofReal ((8 * √2 - 10) * Real.pi) := by
  obtain ⟨e, he⟩ := exists_orthonormalBasis hu
  obtain ⟨M, hM⟩ : ∃ M, M = V + ∑ i, e i := ⟨_, rfl⟩
  refine ⟨fun r ↦ ⟨?_, ?_⟩, fun c r h ↦ ?_⟩
  · rintro ⟨c, hc⟩
    exact (center_and_radius_of_touchesEdges he hM hc).2
  · rintro rfl
    exact ⟨M, touchesEdges_center he hM⟩
  · obtain ⟨rfl, rfl⟩ := center_and_radius_of_touchesEdges he hM h
    exact volume_diff_cube he hM

namespace Alt.InclusionExclusion

/-- (1) (i) 別解（和事象の確率）：C の中に赤玉が少なくとも 1 個入る確率は 27/35。A から赤玉を取り出す場合と
B から赤玉を取り出す場合を足し，両方赤玉の場合を引く。 -/
theorem part1_1 : prob outcomes₁ (fun (a, b) ↦ 1 ≤ (boxC₁ a b ∩ redBalls).card) = 27 / 35 := by
  have h : outcomes₁.filter (fun (a, b) ↦ 1 ≤ (boxC₁ a b ∩ redBalls).card) =
      (boxA ∩ redBalls) ×ˢ boxB ∪ boxA ×ˢ (boxB ∩ redBalls) := by
    ext ⟨a, b⟩
    simp only [outcomes₁, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
      Finset.one_le_card, boxC₁, Finset.Nonempty, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hab, x, rfl | rfl, hx⟩ <;> tauto
    · rintro (⟨⟨ha, hr⟩, hb⟩ | ⟨ha, hb, hr⟩)
      · exact ⟨⟨ha, hb⟩, a, Or.inl rfl, hr⟩
      · exact ⟨⟨ha, hb⟩, b, Or.inr rfl, hr⟩
  have hc : boxA.card = 5 ∧ boxB.card = 7 ∧ (boxA ∩ redBalls).card = 3 ∧
      (boxB ∩ redBalls).card = 3 := by decide
  have hu := Finset.card_union_add_card_inter ((boxA ∩ redBalls) ×ˢ boxB)
    (boxA ×ˢ (boxB ∩ redBalls))
  rw [Finset.product_inter_product, Finset.inter_eq_left.2 Finset.inter_subset_left,
    Finset.inter_eq_right.2 (Finset.inter_subset_left (s₁ := boxB)), Finset.card_product,
    Finset.card_product, Finset.card_product, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2] at hu
  rw [prob, h, card_outcomes₁, show ((boxA ∩ redBalls) ×ˢ boxB ∪
    boxA ×ˢ (boxB ∩ redBalls)).card = 27 by omega]
  norm_num

end Alt.InclusionExclusion

namespace Alt.Ceva

/-- チェバの定理から AF : FB = (1 - p)² : p²。三角形 OAB で直線 AD，BC，OF は E で交わる。 -/
theorem ratio_AF_FB {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    dist A F * p ^ 2 = dist F B * (1 - p) ^ 2 := by
  obtain ⟨hO, hOA, hOB, hp0, hp1, ⟨hC, hC'⟩, ⟨hD, hD'⟩, ⟨hE₁, hE₂⟩, hFO, hFAB⟩ := h
  have hC₁ := sub_eq_smul_of_ratio hOA hC hC'
  have hD₁ := sub_eq_smul_of_ratio (p := 1 - p) hOB hD (by rw [sub_sub_cancel]; exact hD')
  -- C，D，F は辺 OA，BO，AB を p : (1 - p)，p : (1 - p)，u : (1 - u) に内分する
  have hC₂ : AffineMap.lineMap O A p = C := by
    rw [AffineMap.lineMap_apply_module]
    linear_combination (norm := module) -hC₁
  have hD₂ : AffineMap.lineMap B O p = D := by
    rw [AffineMap.lineMap_apply_module]
    linear_combination (norm := module) -hD₁
  rw [segment_eq_image_lineMap] at hFAB
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hFAB
  -- F は AB 上の点なので O と異なり，直線 OE は直線 OF と一致する
  have hFne : F ≠ O := by
    rintro rfl
    have h₁ : (1 - u) • (A -ᵥ F) + u • (B -ᵥ F) = 0 := by
      rw [AffineMap.lineMap_apply_module] at hu
      rw [vsub_eq_sub, vsub_eq_sub]
      linear_combination (norm := module) hu
    obtain ⟨h₂, h₃⟩ := NyushiMath.eq_zero_of_affineIndependent hO h₁
    linarith
  have hEF : E ∈ line[ℝ, O, F] := by
    rw [← vsub_vadd F O, vadd_left_mem_affineSpan_pair] at hFO
    obtain ⟨k, hk⟩ := hFO
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hk
      exact hFne (vsub_eq_zero_iff_eq.1 hk.symm)
    rw [← vsub_vadd E O, vadd_left_mem_affineSpan_pair]
    exact ⟨k⁻¹, by rw [← hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]⟩
  have hceva := Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap
    (t := ⟨![O, A, B], hO⟩) (r := ![u, p, p]) (p' := E) fun i ↦ by
      fin_cases i
      · change E ∈ line[ℝ, O, AffineMap.lineMap A B u]
        rw [hu]
        exact hEF
      · change E ∈ line[ℝ, A, AffineMap.lineMap B O p]
        rw [hD₂]
        exact (mem_segment_iff_wbtw.1 hE₁).mem_affineSpan
      · change E ∈ line[ℝ, B, AffineMap.lineMap O A p]
        rw [hC₂]
        exact (mem_segment_iff_wbtw.1 hE₂).mem_affineSpan
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hceva
  rw [← hu, dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg hu0,
    Real.norm_of_nonneg (by linarith)]
  linear_combination dist A B * hceva

/-- (2) (ii) 別解（チェバの定理）：AF : FB = 9 : 4，OE→・OB→ = 1/2 であるのは，(エ) p = 2/5，
(オ) cos∠AOB = 1/8 のとき。 -/
theorem part2_2 {p : ℝ} {O A B C D E F : Plane} (h : Setting₂ p O A B C D E F) :
    (dist A F * 4 = dist F B * 9 ∧ inner ℝ (E - O) (B - O) = 1 / 2) ↔
      p = 2 / 5 ∧ Real.cos (EuclideanGeometry.angle A O B) = 1 / 8 := by
  have hin := inner_OE_OB h
  have hF := ratio_AF_FB h
  obtain ⟨hO, -, -, hp0, hp1, -, -, -, -, hFAB⟩ := h
  have hAB : A ≠ B := fun hAB ↦ by simpa using hO.injective.ne (show (1 : Fin 3) ≠ 2 by decide) hAB
  rw [ratio_iff hAB hp0 hp1 hFAB hF, hin]
  refine and_congr_right ?_
  rintro rfl
  constructor <;> intro h₁ <;> norm_num at h₁ ⊢ <;> linarith

end Alt.Ceva

namespace Alt.InnerProduct

/-- cos∠RQS = cos∠PQT を成分で表すと，R(0, r) について p² - 2ap²(r - ap²) = 2ap² · QR。 -/
theorem cos_eq_iff {a b p : ℝ} {P Q S T R : Plane} (h : Setting₄ a b p P Q S T)
    (hR0 : R 0 = 0) :
    Real.cos (EuclideanGeometry.angle R Q S) = Real.cos (EuclideanGeometry.angle P Q T) ↔
      p ^ 2 - 2 * a * p ^ 2 * (R 1 - a * p ^ 2) = 2 * a * p ^ 2 * dist R Q := by
  have hT := T_sub_Q h
  have hQ := Q_eq h
  have hS := S_eq h
  obtain ⟨ha, -, hp, hb, hP, -⟩ := h
  have hbp : 0 < b - a * p ^ 2 := by linarith
  have hPQ : P - Q = (b - a * p ^ 2) • (!₂[0, 1] : Plane) := by
    rw [hP, hQ, NyushiMath.vec_sub_fin_two, NyushiMath.vec_smul_fin_two]
    simp
  have hQS : Q - S = !₂[p, 2 * a * p ^ 2] := by
    rw [hQ, hS, NyushiMath.vec_sub_fin_two, NyushiMath.vec_eq_iff_fin_two]
    constructor <;> ring
  have hw : 0 < ‖(!₂[p, 2 * a * p ^ 2] : Plane)‖ := by
    refine norm_pos_iff.2 fun h ↦ hp ?_
    simpa using congrArg (fun q : Plane ↦ q 0) h
  have hRQ : 0 < dist R Q := by
    refine dist_pos.2 fun h ↦ hp ?_
    rw [h, hQ] at hR0
    simpa using hR0
  have h1 : ‖(!₂[0, 1] : Plane)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
    vsub_eq_sub, hT, hPQ, InnerProductGeometry.angle_smul_left_of_pos _ _ hbp,
    InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity), ← neg_sub Q S,
    InnerProductGeometry.angle_neg_right, Real.cos_pi_sub, hQS, InnerProductGeometry.cos_angle,
    InnerProductGeometry.cos_angle, ← dist_eq_norm, h1, one_mul, ← neg_div,
    div_eq_div_iff (by positivity) hw.ne', NyushiMath.inner_eq_fin_two,
    NyushiMath.vec_inner_fin_two]
  simp only [PiLp.sub_apply, hQ, hR0, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h₁
    refine mul_right_cancel₀ hw.ne' ?_
    linear_combination h₁
  · intro h₁
    linear_combination ‖(!₂[p, 2 * a * p ^ 2] : Plane)‖ * h₁

/-- (4) (ii) 別解（内積）：点 R の座標は (0, 1/(4a))。2 つの角の余弦をベクトルの内積で表して比べる。 -/
theorem part4_2 {a b p : ℝ} {P Q S T : Plane} (h : Setting₄ a b p P Q S T) (R : Plane) :
    IsR P Q S T R ↔ R = !₂[0, 1 / (4 * a)] := by
  have hcos {R : Plane} (hR0 : R 0 = 0) :
      EuclideanGeometry.angle R Q S = EuclideanGeometry.angle P Q T ↔
        p ^ 2 - 2 * a * p ^ 2 * (R 1 - a * p ^ 2) = 2 * a * p ^ 2 * dist R Q := by
    rw [← cos_eq_iff h hR0]
    exact ⟨congrArg Real.cos, fun h₁ ↦ Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ h₁⟩
  have hdist {R : Plane} (hR0 : R 0 = 0) : dist R Q ^ 2 = p ^ 2 + (R 1 - a * p ^ 2) ^ 2 := by
    rw [NyushiMath.dist_sq_eq_fin_two, Q_eq h, hR0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have ha : 0 < a := h.1
  have hp : p ≠ 0 := h.2.2.1
  have hp2 : 0 < p ^ 2 := by positivity
  constructor
  · rintro ⟨⟨hR, hR1⟩, hang⟩
    have hR0 := mem_yAxis_iff.1 hR
    have h₁ := (hcos hR0).1 hang
    -- 1 - 2a(r - ap²) = 2a · QR の両辺を 2 乗する
    have h₂ : 1 - 2 * a * (R 1 - a * p ^ 2) = 2 * a * dist R Q := by
      refine mul_left_cancel₀ hp2.ne' ?_
      linear_combination h₁
    have h₃ := congrArg (· ^ 2) h₂
    simp only [mul_pow, hdist hR0] at h₃
    refine NyushiMath.eq_vec_iff_fin_two.2 ⟨hR0, ?_⟩
    rw [eq_div_iff (by positivity)]
    linear_combination -h₃
  · rintro rfl
    have hR0 : (!₂[0, 1 / (4 * a)] : Plane) 0 = 0 := by simp
    refine ⟨⟨mem_yAxis_iff.2 hR0, by simpa using ha⟩, (hcos hR0).2 ?_⟩
    have hd := hdist hR0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hd ⊢
    -- QR = 1/(4a) + ap²
    have h₁ : dist (!₂[0, 1 / (4 * a)] : Plane) Q = 1 / (4 * a) + a * p ^ 2 := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), hd]
      field_simp
      ring
    rw [h₁]
    field_simp
    ring

end Alt.InnerProduct

end NyushiMath.Keio.Y2026.Pharmacy.Problem01
