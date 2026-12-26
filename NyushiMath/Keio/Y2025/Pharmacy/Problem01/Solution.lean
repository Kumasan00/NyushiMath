module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Polygon
import NyushiMath.Lib.Tetrahedron

/-!
# 慶應義塾大学 2025年度入試 薬学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Pharmacy/Problem01/README.md)

(4) は大学が出題ミスを発表した（図形の設定が不十分で適切な解答が得られない）ので扱わない。主定理名は
問題の番号に合わせ，(5) を `part5_1`，`part5_2`，`part5_3` とする。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Pharmacy.Problem01

open MeasureTheory Filter
open scoped Topology

/-! ### (1) の設定 -/

/-- 2 次関数 f(x) = x² - ax + a + 2。 -/
def f (a x : ℝ) : ℝ := x ^ 2 - a * x + a + 2

/-- 条件：すべての実数 x に対して f(x) ≧ 0。 -/
def Nonneg (a : ℝ) : Prop := ∀ x, 0 ≤ f a x

/-- m は -2 ≦ x ≦ 3 における f(x) の最小値。 -/
def IsMinValue (a m : ℝ) : Prop := IsLeast (f a '' Set.Icc (-2) 3) m

/-- M は -2 ≦ x ≦ 3 における f(x) の最大値。 -/
def IsMaxValue (a M : ℝ) : Prop := IsGreatest (f a '' Set.Icc (-2) 3) M

/-- (1) (ii) (イ) の対象：条件を満たす a のうち，最小値 m が最大となるもの全体。 -/
def maximizers : Set ℝ :=
  {a | Nonneg a ∧ ∃ m, IsMinValue a m ∧ ∀ b n, Nonneg b → IsMinValue b n → n ≤ m}

/-- -2 ≦ x ≦ 3 における f(x) の最小値 m と最大値 M が存在する。 -/
theorem exists_isMinValue_isMaxValue (a : ℝ) :
    (∃ m, IsMinValue a m) ∧ ∃ M, IsMaxValue a M := by
  -- 閉区間で連続な関数は最大値・最小値をもつ
  have hc : ContinuousOn (f a) (Set.Icc (-2) 3) := by unfold f; fun_prop
  have hne : (Set.Icc (-2 : ℝ) 3).Nonempty := Set.nonempty_Icc.2 (by norm_num)
  exact ⟨(isCompact_Icc.image_of_continuousOn hc).exists_isLeast (hne.image _),
    (isCompact_Icc.image_of_continuousOn hc).exists_isGreatest (hne.image _)⟩

/-! ### (2) の設定 -/

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 多面体 S：6 点 (a, 0, 0)，(0, a, 0)，(0, 0, a)，(-a, 0, 0)，(0, -a, 0)，(0, 0, -a) を頂点とする。 -/
def S (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[a, 0, 0], !₂[0, a, 0], !₂[0, 0, a], !₂[-a, 0, 0], !₂[0, -a, 0], !₂[0, 0, -a]}

/-- 多面体 K の辺：K の露出面のうち1次元のもの。 -/
def edges (K : Set Space) : Set (Set Space) :=
  {e | IsExposed ℝ K e ∧ Module.finrank ℝ (affineSpan ℝ e).direction = 1}

/-- 立方体 ABCD-EFGH：辺 AB，AD，AE は長さが等しく（長さは 0 でない）互いに垂直で，ほかの頂点は
AC→ = AB→ + AD→，AF→ = AB→ + AE→，AG→ = AB→ + AD→ + AE→，AH→ = AD→ + AE→ で定まる。 -/
def IsCube (A B C D E F G H : Space) : Prop :=
  A ≠ B ∧ dist A D = dist A B ∧ dist A E = dist A B ∧
    inner ℝ (B - A) (D - A) = 0 ∧ inner ℝ (B - A) (E - A) = 0 ∧ inner ℝ (D - A) (E - A) = 0 ∧
    C - A = (B - A) + (D - A) ∧ F - A = (B - A) + (E - A) ∧
    G - A = (B - A) + (D - A) + (E - A) ∧ H - A = (D - A) + (E - A)

/-- (2) (ii) の設定：立方体 U = ABCD-EFGH のすべての頂点が S の辺上にある。 -/
def IsU (a : ℝ) (A B C D E F G H : Space) : Prop :=
  IsCube A B C D E F G H ∧ ∀ P ∈ ({A, B, C, D, E, F, G, H} : Set Space), ∃ e ∈ edges (S a), P ∈ e

/-- どの実数 x にも符号 σ = ±1 があって σx = |x|。 -/
theorem exists_sign_mul_eq_abs (x : ℝ) : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) * x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, by simp [abs_of_nonpos h]⟩

/-- 符号 σ = ±1 は σ² = 1 を満たす。 -/
theorem sign_mul_self (σ : ℤˣ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num

/-- 符号 σ₀，σ₁，σ₂ の象限の四面体：O と (σ₀a, 0, 0)，(0, σ₁a, 0)，(0, 0, σ₂a) を頂点とする四面体は，
σ₀x，σ₁y，σ₂z ≧ 0，σ₀x + σ₁y + σ₂z ≦ a で表される。 -/
theorem mem_octant_iff {a : ℝ} (ha : 0 < a) (σ : Fin 3 → ℤˣ) (p : Space) :
    p ∈ convexHull ℝ ({0, !₂[(σ 0 : ℤ) * a, 0, 0], !₂[0, (σ 1 : ℤ) * a, 0],
      !₂[0, 0, (σ 2 : ℤ) * a]} : Set Space) ↔
      (∀ i, 0 ≤ ((σ i : ℤ) : ℝ) * p i) ∧
        (σ 0 : ℤ) * p 0 + (σ 1 : ℤ) * p 1 + (σ 2 : ℤ) * p 2 ≤ a := by
  have h0 := sign_mul_self (σ 0)
  have h1 := sign_mul_self (σ 1)
  have h2 := sign_mul_self (σ 2)
  rw [NyushiMath.mem_convexHull_tetrahedron_zero_iff]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hxyz, rfl⟩
    have e0 : ((σ 0 : ℤ) : ℝ) * (x * ((σ 0 : ℤ) * a)) = x * a := by linear_combination x * a * h0
    have e1 : ((σ 1 : ℤ) : ℝ) * (y * ((σ 1 : ℤ) * a)) = y * a := by linear_combination y * a * h1
    have e2 : ((σ 2 : ℤ) : ℝ) * (z * ((σ 2 : ℤ) * a)) = z * a := by linear_combination z * a * h2
    simp only [Fin.forall_fin_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero, zero_add, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      e0, e1, e2, IsEmpty.forall_iff, and_true]
    exact ⟨⟨by positivity, by positivity, by positivity⟩, by nlinarith⟩
  · rintro ⟨hp, hsum⟩
    refine ⟨(σ 0 : ℤ) * p 0 / a, (σ 1 : ℤ) * p 1 / a, (σ 2 : ℤ) * p 2 / a,
      div_nonneg (hp 0) ha.le, div_nonneg (hp 1) ha.le, div_nonneg (hp 2) ha.le, ?_, ?_⟩
    · rw [← add_div, ← add_div, div_le_one ha]
      exact hsum
    · rw [NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
        NyushiMath.vec_add_fin_three, NyushiMath.eq_vec_iff_fin_three]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
      · linear_combination -(p 0 * a) * h0
      · linear_combination -(p 1 * a) * h1
      · linear_combination -(p 2 * a) * h2

/-- S は |x| + |y| + |z| ≦ a で表される。 -/
theorem mem_S_iff {a : ℝ} (ha : 0 < a) (p : Space) : p ∈ S a ↔ |p 0| + |p 1| + |p 2| ≤ a := by
  constructor
  · -- 6 頂点を含む凸集合
    intro hp
    refine convexHull_min (t := {p : Space | |p 0| + |p 1| + |p 2| ≤ a}) ?_ ?_ hp
    · rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [abs_of_pos ha]
    · intro x (hx : _ ≤ _) y (hy : _ ≤ _) s t hs ht hst
      have h (i : Fin 3) : |s * x i + t * y i| ≤ s * |x i| + t * |y i| := by
        simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using
          abs_add_le (s * x i) (t * y i)
      change |s * x 0 + t * y 0| + |s * x 1 + t * y 1| + |s * x 2 + t * y 2| ≤ a
      have h' : s * (|x 0| + |x 1| + |x 2|) + t * (|y 0| + |y 1| + |y 2|) ≤ s * a + t * a := by
        gcongr
      rw [← add_mul, hst, one_mul] at h'
      linarith [h 0, h 1, h 2]
  · -- 象限ごとの四面体は，O が S の点なので S に含まれる
    intro hp
    choose σ hσ using exists_sign_mul_eq_abs
    have hmem := (mem_octant_iff ha (fun i ↦ σ (p i)) p).2
      ⟨fun i ↦ (abs_nonneg _).trans_eq (hσ _).symm, by simpa only [hσ] using hp⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hmem
    have hv {X : Space} (hX : X ∈ ({!₂[a, 0, 0], !₂[0, a, 0], !₂[0, 0, a], !₂[-a, 0, 0],
        !₂[0, -a, 0], !₂[0, 0, -a]} : Set Space)) : X ∈ S a := subset_convexHull ℝ _ hX
    rintro _ (rfl | rfl | rfl | rfl)
    · have := (convex_convexHull ℝ _) (hv (X := !₂[a, 0, 0]) (by simp))
        (hv (X := !₂[-a, 0, 0]) (by simp)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1
      ext i
      fin_cases i <;> simp
    · rcases Int.units_eq_one_or (σ (p 0)) with h | h <;> simp only [h] <;> apply hv <;> simp
    · rcases Int.units_eq_one_or (σ (p 1)) with h | h <;> simp only [h] <;> apply hv <;> simp
    · rcases Int.units_eq_one_or (σ (p 2)) with h | h <;> simp only [h] <;> apply hv <;> simp

/-- S の頂点 (±a, 0, 0) などは S の点。 -/
theorem single_mem_S {a : ℝ} (ha : 0 < a) (i : Fin 3) (σ : ℤˣ) :
    EuclideanSpace.single i ((σ : ℤ) * a) ∈ S a := by
  rw [mem_S_iff ha]
  fin_cases i <;> rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos ha]

/-- 異なる 3 つの添字 i，j，l についての和は，3 つの座標すべての和。 -/
theorem sum_eq_add_add {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (g : Fin 3 → ℝ) :
    ∑ k, g k = g i + g j + g l := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
    symm
    rw [← Finset.card_eq_iff_eq_univ, Finset.card_eq_three.2 ⟨i, j, l, hij, hil, hjl, rfl⟩]
    rfl
  rw [h, Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, add_assoc]

/-- 2 頂点 (σa, 0, 0)，(0, τa, 0) などを結ぶ線分の点：σx = |x|，τy = |y|，|x| + |y| = a で残りの座標が
0 の点は線分上にある。 -/
theorem mem_segment_of_abs {a : ℝ} (ha : 0 < a) {i j : Fin 3} (hij : i ≠ j) {σ τ : ℤˣ} {x : Space}
    (hσ : (σ : ℤ) * x i = |x i|) (hτ : (τ : ℤ) * x j = |x j|) (hsum : |x i| + |x j| = a)
    (h0 : ∀ l, l ≠ i → l ≠ j → x l = 0) :
    x ∈ segment ℝ (EuclideanSpace.single i (((σ : ℤ) : ℝ) * a))
      (EuclideanSpace.single j (((τ : ℤ) : ℝ) * a)) := by
  refine ⟨|x i| / a, |x j| / a, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, hsum, div_self ha.ne']
  · have h1 := sign_mul_self σ
    have h2 := sign_mul_self τ
    ext l
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.single_apply]
    rcases eq_or_ne l i with rfl | hi
    · rw [ite_eq_left rfl, ite_eq_right hij, smul_zero, add_zero, smul_eq_mul, ← hσ]
      field_simp
      linear_combination x l * h1
    · rcases eq_or_ne l j with rfl | hj
      · rw [ite_eq_left rfl, ite_eq_right hi, smul_zero, zero_add, smul_eq_mul, ← hτ]
        field_simp
        linear_combination x l * h2
      · rw [ite_eq_right hi, ite_eq_right hj, smul_zero, smul_zero, add_zero, h0 l hi hj]

/-- 2 頂点 (σa, 0, 0)，(0, τa, 0) などを結ぶ線分は S の辺。平面 σx + τy = a が S に線分で接する。 -/
theorem segment_mem_edges {a : ℝ} (ha : 0 < a) {i j : Fin 3} (hij : i ≠ j) (σ τ : ℤˣ) :
    segment ℝ (EuclideanSpace.single i (((σ : ℤ) : ℝ) * a))
      (EuclideanSpace.single j (((τ : ℤ) : ℝ) * a)) ∈ edges (S a) := by
  have h1 := sign_mul_self σ
  have h2 := sign_mul_self τ
  constructor
  · rintro -
    let l : StrongDual ℝ Space := ((σ : ℤ) : ℝ) • EuclideanSpace.proj i +
      ((τ : ℤ) : ℝ) • EuclideanSpace.proj j
    have hl (x : Space) : l x = (σ : ℤ) * x i + (τ : ℤ) * x j := rfl
    have hle (s : ℤˣ) (t : ℝ) : ((s : ℤ) : ℝ) * t ≤ |t| := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · simpa using le_abs_self t
      · simpa using neg_le_abs t
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
      clear * - hij
      decide +revert
    have habs {x : Space} (hx : x ∈ S a) : |x i| + |x j| + |x k| ≤ a := by
      rw [← sum_eq_add_add hij hk.1 hk.2 fun k ↦ |x k|, Fin.sum_univ_three]
      exact (mem_S_iff ha x).1 hx
    have hA : l (EuclideanSpace.single i (((σ : ℤ) : ℝ) * a)) = a := by
      rw [hl, PiLp.single_apply, PiLp.single_apply, ite_eq_left rfl, ite_eq_right hij.symm]
      linear_combination a * h1
    have hB : l (EuclideanSpace.single j (((τ : ℤ) : ℝ) * a)) = a := by
      rw [hl, PiLp.single_apply, PiLp.single_apply, ite_eq_left rfl, ite_eq_right hij]
      linear_combination a * h2
    refine ⟨l, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      refine ⟨(convex_convexHull ℝ _).segment_subset (single_mem_S ha i σ) (single_mem_S ha j τ) hx,
        fun y hy ↦ ?_⟩
      obtain ⟨s, t, _, _, hst, rfl⟩ := hx
      rw [map_add, map_smul, map_smul, hA, hB, smul_eq_mul, smul_eq_mul, ← add_mul, hst, one_mul,
        hl]
      linarith [hle σ (y i), hle τ (y j), habs hy, abs_nonneg (y k)]
    · rintro x ⟨hxS, hx⟩
      have h := hx _ (single_mem_S ha i σ)
      rw [hA, hl] at h
      have h3 := habs hxS
      have h4 := hle σ (x i)
      have h5 := hle τ (x j)
      have h6 := abs_nonneg (x k)
      refine mem_segment_of_abs ha hij (by linarith) (by linarith) (by linarith) fun m hi hj ↦ ?_
      have hm : m = k := by
        obtain ⟨hk₁, hk₂⟩ := hk
        omega
      rw [hm]
      exact abs_eq_zero.1 (by linarith)
  · rw [← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair]
    refine finrank_span_singleton fun h ↦ ha.ne' ?_
    have h3 := congrArg (fun p : Space ↦ p i) h
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.single_apply, ite_eq_right hij, ite_eq_left,
      sub_zero, PiLp.zero_apply] at h3
    linear_combination ((σ : ℤ) : ℝ) * h3 - a * h1

/-- |x| + |y| = a で残りの座標が 0 の点は S の辺上にある（座標の順は問わない）。 -/
theorem exists_edge {a : ℝ} (ha : 0 < a) {P : Space} {i j : Fin 3} (hij : i ≠ j)
    (hsum : |P i| + |P j| = a) (h0 : ∀ l, l ≠ i → l ≠ j → P l = 0) :
    ∃ e ∈ edges (S a), P ∈ e := by
  obtain ⟨σ, hσ⟩ := exists_sign_mul_eq_abs (P i)
  obtain ⟨τ, hτ⟩ := exists_sign_mul_eq_abs (P j)
  exact ⟨_, segment_mem_edges ha hij σ τ, mem_segment_of_abs ha hij hσ hτ hsum h0⟩

/-- (2) (ii) の立方体 U が存在する。 -/
theorem exists_isU {a : ℝ} (ha : 0 < a) : ∃ A B C D E F G H, IsU a A B C D E F G H := by
  -- k = (√2 - 1)a とし，平面 z = ±k と S の辺の交点 (±√2k, 0, ±k)，(0, ±√2k, ±k) をとる
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨k, hk⟩ : ∃ k, k = (√2 - 1) * a := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ mul_pos (by linarith) ha
  have hsum : √2 * k + k = a := by rw [hk]; linear_combination a * h2
  have hd {X Y : Space} (h : dist X Y ^ 2 = (2 * k) ^ 2) : dist X Y = 2 * k :=
    (sq_eq_sq₀ dist_nonneg (by positivity)).1 h
  have hAB : dist !₂[√2 * k, 0, -k] !₂[0, √2 * k, -k] = 2 * k := hd (by
    rw [NyushiMath.dist_sq_eq_fin_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * k ^ 2 * h2)
  refine ⟨!₂[√2 * k, 0, -k], !₂[0, √2 * k, -k], !₂[-(√2 * k), 0, -k], !₂[0, -(√2 * k), -k],
    !₂[√2 * k, 0, k], !₂[0, √2 * k, k], !₂[-(√2 * k), 0, k], !₂[0, -(√2 * k), k],
    ⟨fun h ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h, dist_self] at hAB
    linarith
  · rw [hAB]
    refine hd ?_
    rw [NyushiMath.dist_sq_eq_fin_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * k ^ 2 * h2
  · rw [hAB]
    refine hd ?_
    rw [NyushiMath.dist_sq_eq_fin_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · rw [NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
    ring
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_add_fin_three]
    ring_nf
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_add_fin_three]
    ring_nf
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_add_fin_three]
    ring_nf
  · simp only [NyushiMath.vec_sub_fin_three, NyushiMath.vec_add_fin_three]
    ring_nf
  · have hs0 : 0 < √2 * k := by positivity
    have hxz (x z : ℝ) (hx : |x| = √2 * k) (hz : |z| = k) :
        ∃ e ∈ edges (S a), (!₂[x, 0, z] : Space) ∈ e := by
      refine exists_edge ha (i := 0) (j := 2) (by decide) ?_ fun l h₀ h₂ ↦ ?_
      · change |x| + |z| = a
        rw [hx, hz, hsum]
      · obtain rfl : l = 1 := by omega
        rfl
    have hyz (y z : ℝ) (hy : |y| = √2 * k) (hz : |z| = k) :
        ∃ e ∈ edges (S a), (!₂[0, y, z] : Space) ∈ e := by
      refine exists_edge ha (i := 1) (j := 2) (by decide) ?_ fun l h₁ h₂ ↦ ?_
      · change |y| + |z| = a
        rw [hy, hz, hsum]
      · obtain rfl : l = 0 := by omega
        rfl
    have e1 := abs_of_pos hs0
    have e2 := abs_of_pos hk0
    have e3 := (abs_neg (√2 * k)).trans e1
    have e4 := (abs_neg k).trans e2
    rintro P (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hxz _ _ e1 e4, hyz _ _ e1 e4, hxz _ _ e3 e4, hyz _ _ e3 e4, hxz _ _ e1 e2,
      hyz _ _ e1 e2, hxz _ _ e3 e2, hyz _ _ e3 e2]

/-! ### (3) の設定 -/

/-- 関数 f(x) = |1 / (10⁻ˣ log 10⁻ˣ)|（問題では x > 0 に対して定める）。 -/
noncomputable def f₃ (x : ℝ) : ℝ :=
  |1 / ((10 : ℝ) ^ (-x) * Real.log ((10 : ℝ) ^ (-x)))|

/-- x の小数第 3 位を四捨五入して小数第 2 位まで求めた値。 -/
noncomputable def round₂ (x : ℝ) : ℝ := round (x * 100) / 100

/-! ### (5) の設定 -/

/-- 複素数 z = cos(2π/n) + i sin(2π/n)。 -/
noncomputable def z (n : ℕ) : ℂ :=
  Real.cos (2 * Real.pi / n) + Complex.I * Real.sin (2 * Real.pi / n)

/-- 点 P_k：複素数平面において zᵏ が表す点。 -/
noncomputable def P (n k : ℕ) : ℂ := z n ^ k

/-- P₀，P₁，…，P_{n-1} を頂点とする正 n 角形の面積 S_n。 -/
noncomputable def area (n : ℕ) : ℝ := (volume (convexHull ℝ (P n '' Set.Iio n))).toReal

/-- 三角形 ABC の重心を表す複素数。 -/
noncomputable def centroid (A B C : ℂ) : ℂ := (A + B + C) / 3

/-! ### (1) の証明 -/

/-- 平方完成：f(x) = (x - a/2)² + 3 - (a - 2)²/4。 -/
theorem f_eq (a x : ℝ) : f a x = (x - a / 2) ^ 2 + (3 - (a - 2) ^ 2 / 4) := by
  unfold f
  ring

/-- 頂点の y 座標が 0 以上：(i) の条件は (a - 2)² ≦ 12 = (2√3)² と同値。 -/
theorem nonneg_iff (a : ℝ) : Nonneg a ↔ (a - 2) ^ 2 ≤ (2 * √3) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · intro h
    have := h (a / 2)
    rw [f_eq, sub_self] at this
    linarith
  · intro h x
    rw [f_eq]
    nlinarith [sq_nonneg (x - a / 2)]

/-- f(1) = 3 なので m ≦ 3。 -/
theorem isMinValue_le_three {a m : ℝ} (hm : IsMinValue a m) : m ≤ 3 := by
  refine hm.2 ⟨1, by norm_num, ?_⟩
  unfold f
  ring

/-- a = 2 のとき f(x) = (x - 1)² + 3 で m = 3。 -/
theorem isMinValue_two : IsMinValue 2 3 := by
  refine ⟨⟨1, by norm_num, by norm_num [f]⟩, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  rw [f_eq]
  nlinarith [sq_nonneg (x - 2 / 2)]

/-- a = 2 のとき f(x) = (x - 1)² + 3 で M = f(-2) = 12。 -/
theorem isMaxValue_two : IsMaxValue 2 12 := by
  refine ⟨⟨-2, by norm_num, by norm_num [f]⟩, ?_⟩
  rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
  unfold f
  nlinarith

/-- a = 2 は (i) の範囲に入る。 -/
theorem nonneg_two : Nonneg 2 := fun x ↦ by
  rw [f_eq]
  nlinarith [sq_nonneg (x - 2 / 2)]

/-- (i) の範囲では頂点の x 座標 a/2 が -2 ≦ a/2 ≦ 3 を満たすので，m ≦ 3 - (a - 2)²/4。 -/
theorem isMinValue_le_vertex {a m : ℝ} (ha : Nonneg a) (hm : IsMinValue a m) :
    m ≤ 3 - (a - 2) ^ 2 / 4 := by
  obtain ⟨h₁, h₂⟩ := abs_le_of_sq_le_sq' ((nonneg_iff a).1 ha) (by positivity)
  have h3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine hm.2 ⟨a / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [f_eq]
  ring

/-! ### (3) の証明 -/

/-- x > 0 のとき f(x) = 10ˣ/(x log 10)。 -/
theorem f₃_eq {x : ℝ} (hx : 0 < x) : f₃ x = 10 ^ x / (x * Real.log 10) := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hp : (0 : ℝ) < 10 ^ x := by positivity
  rw [f₃, Real.log_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [show 1 / (((10 : ℝ) ^ x)⁻¹ * (-x * Real.log 10)) = -(10 ^ x / (x * Real.log 10)) by
    field_simp, abs_neg, abs_of_pos (by positivity)]

/-- g(x) = 10ˣ/(x log 10) の導関数は g'(x) = 10ˣ(x log 10 - 1)/(x² log 10)（x > 0）。 -/
theorem hasDerivAt_g₃ {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ ↦ 10 ^ x / (x * Real.log 10))
      (10 ^ x * (x * Real.log 10 - 1) / (x ^ 2 * Real.log 10)) x := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h := ((Real.hasStrictDerivAt_const_rpow (a := 10) (by norm_num) x).hasDerivAt).div
    ((hasDerivAt_id' x).mul_const (Real.log 10)) (by positivity)
  refine h.congr_deriv ?_
  field_simp

/-- x = 1/log 10 での値は e。 -/
theorem f₃_min : f₃ (1 / Real.log 10) = Real.exp 1 := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [f₃_eq (by positivity), one_div_mul_cancel hl.ne', div_one,
    Real.rpow_def_of_pos (by norm_num), mul_one_div_cancel hl.ne']

/-- 増減表：f(x) は 0 < x ≦ 1/log 10 で減少，x ≧ 1/log 10 で増加するので，x > 0，x ≠ 1/log 10 の
とき f(x) > e。 -/
theorem exp_one_lt_f₃ {x : ℝ} (hx : 0 < x) (hne : x ≠ 1 / Real.log 10) : Real.exp 1 < f₃ x := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hc (D : Set ℝ) (hD : D ⊆ Set.Ioi 0) :
      ContinuousOn (fun x : ℝ ↦ (10 : ℝ) ^ x / (x * Real.log 10)) D :=
    fun x hx ↦ (hasDerivAt_g₃ (hD hx)).continuousAt.continuousWithinAt
  rw [← f₃_min, f₃_eq (by positivity), f₃_eq hx]
  refine NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.Ioi 0)
    (f := fun x : ℝ ↦ (10 : ℝ) ^ x / (x * Real.log 10)) ?_ ?_ (Set.mem_Ioi.2 (by positivity)) hx hne
  · refine strictAntiOn_of_deriv_neg ((convex_Ioi 0).inter (convex_Iic _))
      (hc _ Set.inter_subset_left) fun y hy ↦ ?_
    rw [Set.Ioi_inter_Iic, interior_Ioc] at hy
    have hy0 : 0 < y := hy.1
    rw [(hasDerivAt_g₃ hy0).deriv]
    have : y * Real.log 10 < 1 := (lt_div_iff₀ hl).1 hy.2
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      (by positivity)
  · refine strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Ici _))
      (hc _ Set.inter_subset_left) fun y hy ↦ ?_
    rw [interior_inter, interior_Ici, interior_Ioi] at hy
    have hy0 : 0 < y := hy.1
    rw [(hasDerivAt_g₃ hy0).deriv]
    have : 1 < y * Real.log 10 := (div_lt_iff₀ hl).1 hy.2
    exact div_pos (mul_pos (by positivity) (by linarith)) (by positivity)

/-- 1/log 10 = 1/(log 2 + log 5) = 1/2.30… = 0.434… を小数第 2 位まで求めると 0.43。 -/
theorem round₂_one_div_log_ten : round₂ (1 / Real.log 10) = 0.43 := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h5 := Real.log_five_gt_d9
  have h5' := Real.log_five_lt_d9
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h : round (1 / Real.log 10 * 100) = 43 := by
    rw [round_eq, Int.floor_eq_iff, div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add,
      ← lt_sub_iff_add_lt, le_div_iff₀ hl, div_lt_iff₀ hl, Real.log_ten_eq]
    push_cast
    constructor <;> linarith
  rw [round₂, h]
  norm_num

/-- e = 2.718… を小数第 2 位まで求めると 2.72。 -/
theorem round₂_exp_one : round₂ (Real.exp 1) = 2.72 := by
  have h₁ := Real.exp_one_gt_d9
  have h₂ := Real.exp_one_lt_d9
  have h : round (Real.exp 1 * 100) = 272 := by
    rw [round_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [round₂, h]
  norm_num

/-- 最小値の読み取り：x > 0，x ≠ 1/log 10 で f(x) > e，f(1/log 10) = e ならば，最小値をとるのは
x = 1/log 10 のときに限り，最小値は e。 -/
theorem min_f₃ (h : ∀ x, 0 < x → x ≠ 1 / Real.log 10 → Real.exp 1 < f₃ x) :
    {x | 0 < x ∧ IsMinOn f₃ (Set.Ioi 0) x} = {1 / Real.log 10} ∧
      IsLeast (f₃ '' Set.Ioi 0) (Real.exp 1) := by
  have hl : 0 < 1 / Real.log 10 := one_div_pos.2 (Real.log_pos (by norm_num))
  have hle : ∀ x, 0 < x → Real.exp 1 ≤ f₃ x := fun x hx ↦ by
    rcases eq_or_ne x (1 / Real.log 10) with rfl | hne
    · exact f₃_min.ge
    · exact (h x hx hne).le
  refine ⟨?_, ⟨_, hl, f₃_min⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hmin⟩
      by_contra hne
      have h₁ : f₃ x ≤ f₃ (1 / Real.log 10) := hmin (Set.mem_Ioi.2 hl)
      exact (h x hx hne).not_ge (f₃_min ▸ h₁)
    · rintro rfl
      exact ⟨hl, fun y hy ↦ f₃_min.trans_le (hle y hy)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hle x hx

/-! ### (2) (i) の証明：S を 8 つの四面体に分ける -/

/-- S は 8 つの象限の四面体の和集合。 -/
theorem S_eq_iUnion {a : ℝ} (ha : 0 < a) :
    S a = ⋃ σ : Fin 3 → ℤˣ, convexHull ℝ ({0, !₂[(σ 0 : ℤ) * a, 0, 0], !₂[0, (σ 1 : ℤ) * a, 0],
      !₂[0, 0, (σ 2 : ℤ) * a]} : Set Space) := by
  ext p
  simp only [Set.mem_iUnion, mem_octant_iff ha, mem_S_iff ha]
  constructor
  · intro hp
    choose σ hσ using exists_sign_mul_eq_abs
    exact ⟨fun i ↦ σ (p i), fun i ↦ (abs_nonneg _).trans_eq (hσ _).symm,
      by simpa only [hσ] using hp⟩
  · rintro ⟨σ, hσ, hsum⟩
    have h (i : Fin 3) : |p i| = ((σ i : ℤ) : ℝ) * p i := by
      rw [← abs_of_nonneg (hσ i), abs_mul]
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
    rwa [h, h, h]

/-- 異なる象限の四面体の共通部分は座標平面に含まれるので，体積は 0。 -/
theorem aedisjoint_octant {a : ℝ} (ha : 0 < a) {σ τ : Fin 3 → ℤˣ} (h : σ ≠ τ) :
    AEDisjoint volume
      (convexHull ℝ ({0, !₂[(σ 0 : ℤ) * a, 0, 0], !₂[0, (σ 1 : ℤ) * a, 0],
        !₂[0, 0, (σ 2 : ℤ) * a]} : Set Space))
      (convexHull ℝ ({0, !₂[(τ 0 : ℤ) * a, 0, 0], !₂[0, (τ 1 : ℤ) * a, 0],
        !₂[0, 0, (τ 2 : ℤ) * a]} : Set Space)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hf : (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap ≠ 0 := fun h0 ↦ by
    have := LinearMap.congr_fun h0 (EuclideanSpace.single i 1)
    simp at this
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _
    (fun h0 ↦ hf (LinearMap.ker_eq_top.1 h0)))
  rintro p ⟨h₁, h₂⟩
  have h₁ := ((mem_octant_iff ha σ p).1 h₁).1 i
  have h₂ := ((mem_octant_iff ha τ p).1 h₂).1 i
  change p i = 0
  rcases Int.units_eq_one_or (σ i) with hs | hs <;> rcases Int.units_eq_one_or (τ i) with ht | ht
  · exact absurd (hs.trans ht.symm) hi
  · rw [hs] at h₁; rw [ht] at h₂; norm_num at h₁ h₂; linarith
  · rw [hs] at h₁; rw [ht] at h₂; norm_num at h₁ h₂; linarith
  · exact absurd (hs.trans ht.symm) hi

/-- 1 つの象限の四面体の体積は (1/3)・(a²/2)・a = a³/6。 -/
theorem volume_octant {a : ℝ} (ha : 0 < a) (σ : Fin 3 → ℤˣ) :
    volume (convexHull ℝ ({0, !₂[(σ 0 : ℤ) * a, 0, 0], !₂[0, (σ 1 : ℤ) * a, 0],
      !₂[0, 0, (σ 2 : ℤ) * a]} : Set Space)) = ENNReal.ofReal (a ^ 3 / 6) := by
  have hfin := ((Set.toFinite ({0, !₂[(σ 0 : ℤ) * a, 0, 0], !₂[0, (σ 1 : ℤ) * a, 0],
      !₂[0, 0, (σ 2 : ℤ) * a]} : Set Space)).isCompact_convexHull ℝ).measure_lt_top (μ := volume)
  rw [← ENNReal.ofReal_toReal hfin.ne, NyushiMath.volume_tetrahedron_origin_fin_three]
  congr 2
  have h : |((σ 0 : ℤ) : ℝ) * a * ((σ 1 : ℤ) * a) * ((σ 2 : ℤ) * a)| = a ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ha]
    have h1 (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [h1, h1, h1]
    ring
  rw [← h]
  simp [Matrix.det_fin_three]

/-! ### (2) (ii) の証明 -/

/-- 座標空間の一次式は l(p) = l₀x + l₁y + l₂z の形。 -/
theorem dual_apply (l : StrongDual ℝ Space) (p : Space) :
    l p = p 0 * l (EuclideanSpace.single 0 1) + p 1 * l (EuclideanSpace.single 1 1) +
      p 2 * l (EuclideanSpace.single 2 1) := by
  have h : p = p 0 • EuclideanSpace.single 0 (1 : ℝ) + p 1 • EuclideanSpace.single 1 (1 : ℝ) +
      p 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul]

/-- 3 点 (±a, 0, 0)，(0, ±a, 0)，(0, 0, ±a) を含む集合は，1 次元でない。 -/
theorem finrank_ne_one {a : ℝ} (ha : 0 < a) {e : Set Space} (σ : Fin 3 → ℤˣ)
    (h : ∀ i, EuclideanSpace.single i (((σ i : ℤ) : ℝ) * a) ∈ e) :
    Module.finrank ℝ (affineSpan ℝ e).direction ≠ 1 := by
  intro h1
  obtain ⟨v, _, hv⟩ := finrank_eq_one_iff'.1 h1
  have hmem (i : Fin 3) : EuclideanSpace.single i (((σ i : ℤ) : ℝ) * a) -
      EuclideanSpace.single 0 (((σ 0 : ℤ) : ℝ) * a) ∈ (affineSpan ℝ e).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ e (h i)) (subset_affineSpan ℝ e (h 0))
  obtain ⟨s, hs⟩ := hv ⟨_, hmem 1⟩
  obtain ⟨t, ht⟩ := hv ⟨_, hmem 2⟩
  have hs' := congrArg (Subtype.val) hs
  have ht' := congrArg (Subtype.val) ht
  have hne (i : Fin 3) : ((σ i : ℤ) : ℝ) * a ≠ 0 := fun h0 ↦ ha.ne' (by
    have := sign_mul_self (σ i)
    linear_combination ((σ i : ℤ) : ℝ) * h0 - a * this)
  -- V₁ - V₀ = s v，V₂ - V₀ = t v の第 1，第 2 成分を比べる
  have s1 : s * (v : Space) 1 = (σ 1 : ℤ) * a := by simpa using congrArg (fun p : Space ↦ p 1) hs'
  have t0 : t * (v : Space) 0 = -((σ 0 : ℤ) * a) := by
    simpa using congrArg (fun p : Space ↦ p 0) ht'
  have t1 : t * (v : Space) 1 = 0 := by simpa using congrArg (fun p : Space ↦ p 1) ht'
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hne 0 (by simpa using t0)
  have hv1 : (v : Space) 1 = 0 := by simpa [ht0] using t1
  exact hne 1 (by rw [← s1, hv1, mul_zero])

/-- S の辺上の点は，座標の 1 つが 0 で |x| + |y| + |z| = a を満たす。 -/
theorem of_mem_edge {a : ℝ} (ha : 0 < a) {P : Space} {e : Set Space} (he : e ∈ edges (S a))
    (hP : P ∈ e) : |P 0| + |P 1| + |P 2| = a ∧ ∃ i, P i = 0 := by
  obtain ⟨hexp, hdim⟩ := he
  obtain ⟨l, hl⟩ := hexp ⟨P, hP⟩
  have hPe := hP
  rw [hl] at hPe
  obtain ⟨hPS, hmax⟩ := hPe
  have hPS' := (mem_S_iff ha P).1 hPS
  set L : Fin 3 → ℝ := fun i ↦ l (EuclideanSpace.single i 1) with hL
  have hlP : l P = P 0 * L 0 + P 1 * L 1 + P 2 * L 2 := dual_apply l P
  have hls (i : Fin 3) (t : ℝ) : l (EuclideanSpace.single i t) = t * L i := by
    rw [show EuclideanSpace.single i t = t • EuclideanSpace.single i (1 : ℝ) by
      ext j; simp [PiLp.single_apply], map_smul, smul_eq_mul]
  -- 頂点での値は l(P) 以下
  have hle (i : Fin 3) (σ : ℤˣ) : (σ : ℤ) * a * L i ≤ l P := by
    rw [← hls]
    exact hmax _ (single_mem_S ha i σ)
  have habs (i : Fin 3) : a * |L i| ≤ l P := by
    obtain ⟨σ, hσ⟩ := exists_sign_mul_eq_abs (L i)
    rw [← hσ]
    linarith [hle i σ]
  -- l(P) に達する頂点は辺 e に入る
  have hmem (i : Fin 3) (σ : ℤˣ) (h : (σ : ℤ) * a * L i = l P) :
      EuclideanSpace.single i ((σ : ℤ) * a) ∈ e := by
    rw [hl]
    exact ⟨single_mem_S ha i σ, fun y hy ↦ by rw [hls, h]; exact hmax y hy⟩
  have hub (i : Fin 3) : P i * L i ≤ |P i| * |L i| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hub' (i : Fin 3) : a * (|P i| * |L i|) ≤ |P i| * l P := by
    nlinarith [mul_le_mul_of_nonneg_left (habs i) (abs_nonneg (P i))]
  have hlP0 : 0 ≤ l P := (by positivity : 0 ≤ a * |L 0|).trans (habs 0)
  have hlPpos : 0 < l P := by
    refine hlP0.lt_of_ne fun h0 ↦ finrank_ne_one ha (fun _ ↦ 1) (fun i ↦ hmem i 1 ?_) hdim
    have h1 := habs i
    rw [← h0] at h1 ⊢
    have : L i = 0 := abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h1 ha) (abs_nonneg _))
    rw [this, mul_zero]
  have hsum : |P 0| + |P 1| + |P 2| = a := by
    refine le_antisymm hPS' (le_of_mul_le_mul_right ?_ hlPpos)
    nlinarith [hub 0, hub 1, hub 2, hub' 0, hub' 1, hub' 2]
  refine ⟨hsum, ?_⟩
  by_contra! hne
  -- 座標がどれも 0 でなければ，3 頂点 (±a, 0, 0)，(0, ±a, 0)，(0, 0, ±a) が e に入る
  choose σ hσ using exists_sign_mul_eq_abs
  refine finrank_ne_one ha (fun i ↦ σ (P i)) (fun i ↦ hmem i _ ?_) hdim
  have key (i : Fin 3) : a * (P i * L i) = |P i| * l P := by
    have hs : (|P 0| + |P 1| + |P 2|) * l P = a * l P := by rw [hsum]
    have h (j : Fin 3) : a * (P j * L j) ≤ |P j| * l P :=
      (mul_le_mul_of_nonneg_left (hub j) ha.le).trans (hub' j)
    fin_cases i
    · refine le_antisymm (h 0) ?_
      change |P 0| * l P ≤ a * (P 0 * L 0)
      nlinarith [h 1, h 2]
    · refine le_antisymm (h 1) ?_
      change |P 1| * l P ≤ a * (P 1 * L 1)
      nlinarith [h 0, h 2]
    · refine le_antisymm (h 2) ?_
      change |P 2| * l P ≤ a * (P 2 * L 2)
      nlinarith [h 0, h 1]
  have h1 := key i
  rw [← hσ (P i)] at h1
  have h2 := sign_mul_self (σ (P i))
  refine mul_left_cancel₀ (hne i) ?_
  linear_combination ((σ (P i) : ℤ) : ℝ) * h1 + P i * l P * h2

/-- 符号のとり方の比較：3 つの符号の組 s，t が異なる 2 つの成分で一致すれば，内積 s・t は正。 -/
theorem sum_sign_mul_pos {s t : Fin 3 → ℤˣ} {i j : Fin 3} (hij : i ≠ j) (hi : s i = t i)
    (hj : s j = t j) : 0 < ∑ k, ((s k : ℤ) : ℝ) * (t k : ℤ) := by
  have h (k : Fin 3) : 0 ≤ ((s k : ℤ) : ℝ) * (t k : ℤ) + 1 := by
    rcases Int.units_eq_one_or (s k) with h | h <;>
      rcases Int.units_eq_one_or (t k) with h' | h' <;> rw [h, h'] <;> norm_num
  have h2 := Finset.sum_le_univ_sum_of_nonneg (s := {i, j}) h
  rw [Finset.sum_pair hij, hi, hj, sign_mul_self, sign_mul_self, Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat] at h2
  linarith

/-- 立方体の頂点 P = c + ε₁u₁ + ε₂u₂ + ε₃u₃ が S の面 s・x = a 上にあれば，ほかの頂点は s・x ≦ a を
満たすので，隣の頂点と比べて s・(εⱼuⱼ) ≧ 0。 -/
theorem normal_mul_nonneg {a : ℝ} {c : Fin 3 → ℝ} {u : Fin 3 → Fin 3 → ℝ}
    (hN : ∀ ε : Fin 3 → ℤˣ, ∑ i, |c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i| = a) {ε s : Fin 3 → ℤˣ}
    (hs : ∑ i, ((s i : ℤ) : ℝ) * (c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i) = a) (j : Fin 3) :
    0 ≤ ((ε j : ℤ) : ℝ) * ∑ i, ((s i : ℤ) : ℝ) * u j i := by
  -- 隣の頂点 P - 2εⱼuⱼ
  have h1 : ∑ i, ((s i : ℤ) : ℝ) * (c i + ∑ k, ((ε k : ℤ) : ℝ) * u k i -
      2 * (((ε j : ℤ) : ℝ) * u j i)) ≤ a := by
    rw [← hN (Function.update ε j (-ε j))]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2 : ∑ k, ((Function.update ε j (-ε j) k : ℤ) : ℝ) * u k i =
        ∑ k, ((ε k : ℤ) : ℝ) * u k i - 2 * (((ε j : ℤ) : ℝ) * u j i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun k ↦ ((ε k : ℤ) : ℝ) * u k i) (Finset.mem_univ j),
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
      rw [Function.update_self]
      push_cast
      ring
    rw [h2, ← add_sub_assoc]
    rcases Int.units_eq_one_or (s i) with h | h <;> rw [h]
    · rw [Units.val_one, Int.cast_one, one_mul]
      exact le_abs_self _
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact neg_le_abs _
  simp only [mul_sub, Finset.sum_sub_distrib, hs] at h1
  have h3 : ∑ i, ((s i : ℤ) : ℝ) * (2 * (((ε j : ℤ) : ℝ) * u j i)) =
      2 * (((ε j : ℤ) : ℝ) * ∑ i, ((s i : ℤ) : ℝ) * u j i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h3] at h1
  linarith

/-- 向かい合う頂点 P，P' が S の面 s・x = a，t・x = a 上にあれば，P の側の 3 辺に対して s は鋭角側，
t は鈍角側にあるので s・t ≦ 0。 -/
theorem sum_sign_mul_nonpos {a H : ℝ} (hH : 0 < H) {c : Fin 3 → ℝ} {u : Fin 3 → Fin 3 → ℝ}
    (hO : ∀ i k, ∑ j, u j i * u j k = if i = k then H else 0)
    (hN : ∀ ε : Fin 3 → ℤˣ, ∑ i, |c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i| = a) {ε s t : Fin 3 → ℤˣ}
    (hs : ∑ i, ((s i : ℤ) : ℝ) * (c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i) = a)
    (ht : ∑ i, ((t i : ℤ) : ℝ) * (c i + ∑ j, (((-ε) j : ℤ) : ℝ) * u j i) = a) :
    ∑ i, ((s i : ℤ) : ℝ) * (t i : ℤ) ≤ 0 := by
  -- 直交する 3 辺の方向に分けて内積を計算する
  have key : ∑ j, (∑ i, ((s i : ℤ) : ℝ) * u j i) * (∑ i, ((t i : ℤ) : ℝ) * u j i) =
      H * ∑ i, ((s i : ℤ) : ℝ) * (t i : ℤ) := by
    calc _ = ∑ i, ∑ k, ((s i : ℤ) : ℝ) * (t k : ℤ) * ∑ j, u j i * u j k := by
          simp only [Fin.sum_univ_three]
          ring
      _ = _ := by
          simp only [hO, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h : ∑ j, (∑ i, ((s i : ℤ) : ℝ) * u j i) * (∑ i, ((t i : ℤ) : ℝ) * u j i) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have h1 := normal_mul_nonneg hN hs j
    have h2 := normal_mul_nonneg hN ht j
    have h3 := sign_mul_self (ε j)
    simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg] at h2
    nlinarith [mul_nonneg h1 h2]
  rw [key] at h
  exact nonpos_of_mul_nonpos_right h hH

/-- 向かい合う頂点 P，P' は同じ座標平面上にあり，立方体の中心 c もその座標平面上にある。さらに c は
P を通る面の法線 s と垂直である。 -/
theorem exists_common_plane {a H : ℝ} (hH : 0 < H) {c : Fin 3 → ℝ} {u : Fin 3 → Fin 3 → ℝ}
    (hO : ∀ i k, ∑ j, u j i * u j k = if i = k then H else 0)
    (hN : ∀ ε : Fin 3 → ℤˣ, ∑ i, |c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i| = a)
    (hZ : ∀ ε : Fin 3 → ℤˣ, ∃ i, c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i = 0) (ε : Fin 3 → ℤˣ) :
    ∃ i, ∑ j, ((ε j : ℤ) : ℝ) * u j i = 0 ∧ c i = 0 ∧
      ∃ s : Fin 3 → ℤˣ, ∑ k, ((s k : ℤ) : ℝ) * c k = 0 := by
  obtain ⟨i, hi⟩ := hZ ε
  obtain ⟨j, hj⟩ := hZ (-ε)
  choose σ hσ using exists_sign_mul_eq_abs
  have hneg (k : Fin 3) : ∑ j, (((-ε) j : ℤ) : ℝ) * u j k = -∑ j, ((ε j : ℤ) : ℝ) * u j k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hNs := hN ε
  have hNt := hN (-ε)
  -- 0 である座標の符号は自由に選べる
  have hup {p : Fin 3 → ℝ} {l : Fin 3} (hp : p l = 0) (h : ∑ k, |p k| = a) (τ : ℤˣ) :
      ∑ k, ((Function.update (fun k ↦ σ (p k)) l τ k : ℤ) : ℝ) * p k = a := by
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k l with rfl | hk
    · rw [hp, mul_zero, abs_zero]
    · rw [Function.update_of_ne hk, hσ]
  set p : Fin 3 → ℝ := fun k ↦ c k + ∑ j, ((ε j : ℤ) : ℝ) * u j k with hp
  set q : Fin 3 → ℝ := fun k ↦ c k + ∑ j, (((-ε) j : ℤ) : ℝ) * u j k with hq
  have key (τ ρ : ℤˣ) := sum_sign_mul_nonpos hH hO hN (hup (p := p) hi hNs τ)
    (hup (p := q) hj hNt ρ)
  obtain rfl : i = j := by
    by_contra hij
    refine (sum_sign_mul_pos hij ?_ ?_).not_ge (key (σ (q i)) (σ (p j)))
    · rw [Function.update_self, Function.update_of_ne hij]
    · rw [Function.update_self, Function.update_of_ne (ne_comm.1 hij)]
  have hpq (k : Fin 3) : p k + q k = 2 * c k := by
    simp only [hp, hq, hneg]
    ring
  have hci : c i = 0 := by
    have h := hpq i
    rw [show p i = 0 from hi, show q i = 0 from hj] at h
    linarith
  refine ⟨i, by linarith, hci, Function.update (fun k ↦ σ (p k)) i 1, ?_⟩
  -- 0 でない座標の符号は P と P' で逆
  have hst (k : Fin 3) (hk : k ≠ i) : σ (q k) = -σ (p k) := by
    by_contra h
    refine (sum_sign_mul_pos hk ?_ ?_).not_ge (key 1 1)
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
      rcases Int.units_eq_one_or (σ (p k)) with h₁ | h₁ <;>
        rcases Int.units_eq_one_or (σ (q k)) with h₂ | h₂ <;> simp_all
    · rw [Function.update_self, Function.update_self]
  have h : ∑ k, ((Function.update (fun k ↦ σ (p k)) i 1 k : ℤ) : ℝ) * (2 * c k) =
      ∑ k, ((Function.update (fun k ↦ σ (p k)) i 1 k : ℤ) : ℝ) * p k -
        ∑ k, ((Function.update (fun k ↦ σ (q k)) i 1 k : ℤ) : ℝ) * q k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k i with rfl | hk
    · rw [hci, show p k = 0 from hi, show q k = 0 from hj]
      ring
    · rw [Function.update_of_ne hk, Function.update_of_ne hk, hst k hk, ← hpq]
      push_cast
      ring
  rw [hup hi hNs, hup hj hNt, sub_self] at h
  have h2 : ∑ k, ((Function.update (fun k ↦ σ (p k)) i 1 k : ℤ) : ℝ) * (2 * c k) =
      2 * ∑ k, ((Function.update (fun k ↦ σ (p k)) i 1 k : ℤ) : ℝ) * c k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- 立方体の中心は原点。 -/
theorem center_eq_zero {a H : ℝ} (hH : 0 < H) {c : Fin 3 → ℝ} {u : Fin 3 → Fin 3 → ℝ}
    (hO : ∀ i k, ∑ j, u j i * u j k = if i = k then H else 0)
    (hN : ∀ ε : Fin 3 → ℤˣ, ∑ i, |c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i| = a)
    (hZ : ∀ ε : Fin 3 → ℤˣ, ∃ i, c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i = 0) (l : Fin 3) :
    c l = 0 := by
  choose i hi hci hs using exists_common_plane hH hO hN hZ
  by_cases hne : ∃ ε, i ε ≠ i 1
  · -- 2 つの座標が 0 で，法線 s と垂直なので，残りの座標も 0
    obtain ⟨ε, hε⟩ := hne
    by_contra hl
    obtain ⟨s, hs⟩ := hs 1
    have h1 : l ≠ i ε := fun h ↦ hl (h ▸ hci ε)
    have h2 : l ≠ i 1 := fun h ↦ hl (h ▸ hci 1)
    rw [Finset.sum_eq_single l (fun k _ hk ↦ ?_) (by simp)] at hs
    · have := sign_mul_self (s l)
      exact hl (by linear_combination ((s l : ℤ) : ℝ) * hs - c l * this)
    · obtain h | h : k = i ε ∨ k = i 1 := by omega
      · rw [h, hci, mul_zero]
      · rw [h, hci, mul_zero]
  · -- 8 頂点が 1 つの座標平面上にあることはない
    push Not at hne
    have h0 := hi 1
    have h1 := hi ![1, -1, -1]
    have h2 := hi ![-1, 1, -1]
    have h3 := hi ![-1, -1, 1]
    have h4 := hO (i 1) (i 1)
    rw [hne] at h1 h2 h3
    simp only [Fin.sum_univ_three, Pi.one_apply, Units.val_one, Int.cast_one, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_neg, Int.cast_neg,
      neg_mul, ite_true] at h0 h1 h2 h3 h4
    have e0 : u 0 (i 1) = 0 := by linarith
    have e1 : u 1 (i 1) = 0 := by linarith
    have e2 : u 2 (i 1) = 0 := by linarith
    rw [e0, e1, e2] at h4
    linarith

/-- 2 本の対角線が同じ座標平面上にあるとき：立方体の辺の半分のベクトル p，q，r（長さ h）について，
p と q + r がある座標平面（z = 0 など）に平行なら，q - r はその座標平面に垂直で長さ √2h。頂点
p + q - r が S の辺上にあることから p は残りの座標軸の一方に平行で，a = h + √2h。 -/
theorem eq_of_two_diagonals {a h : ℝ} (hh : 0 < h) {p q r : Fin 3 → ℝ}
    (hO : ∀ i k, p i * p k + q i * q k + r i * r k = if i = k then h ^ 2 else 0) {i : Fin 3}
    (hp : p i = 0) (hqr : q i + r i = 0) (hN : ∑ k, |p k + q k - r k| = a)
    (hZ : ∃ l, p l + q l - r l = 0) : (1 + √2) * h = a := by
  have hr : r i = -q i := by linarith
  have hq : 2 * q i ^ 2 = h ^ 2 := by
    have h1 := hO i i
    rw [hp, hr, ite_eq_left rfl] at h1
    linear_combination h1
  have hq0 : q i ≠ 0 := fun h0 ↦ by
    rw [h0] at hq
    have : 0 < h ^ 2 := by positivity
    linarith
  -- q - r は i 軸に平行
  have hqr' (l : Fin 3) (hl : l ≠ i) : q l = r l := by
    have h1 := hO i l
    rw [hp, hr, ite_eq_right hl.symm] at h1
    exact mul_left_cancel₀ hq0 (by linear_combination h1)
  obtain ⟨l, hl⟩ := hZ
  have hli : l ≠ i := by
    rintro rfl
    exact hq0 (by linarith)
  have hpl : p l = 0 := by linarith [hqr' l hli]
  have hql : 2 * q l ^ 2 = h ^ 2 := by
    have h1 := hO l l
    rw [hpl, ← hqr' l hli, ite_eq_left rfl] at h1
    linear_combination h1
  have hql0 : q l ≠ 0 := fun h0 ↦ by
    rw [h0] at hql
    have : 0 < h ^ 2 := by positivity
    linarith
  obtain ⟨m, hmi, hml⟩ : ∃ m : Fin 3, i ≠ m ∧ l ≠ m := by
    clear * - hli
    decide +revert
  have hqm : q m = 0 := by
    have h1 := hO l m
    rw [hpl, ← hqr' l hli, ← hqr' m hmi.symm, ite_eq_right hml] at h1
    exact mul_left_cancel₀ hql0 (by linear_combination h1 / 2)
  have hpm : |p m| = h := by
    have h1 := hO m m
    rw [← hqr' m hmi.symm, hqm, ite_eq_left rfl] at h1
    rw [← abs_of_pos hh]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linear_combination h1)
  have hqi : |2 * q i| = √2 * h := by
    rw [← abs_of_pos (show 0 < √2 * h by positivity)]
    refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linear_combination 2 * hq
  rw [sum_eq_add_add hli.symm hmi hml, hl, ← hqr' m hmi.symm, hp, hr, abs_zero,
    add_sub_cancel_right, hpm, show 0 + q i - -q i = 2 * q i by ring, hqi] at hN
  linarith

/-- S の辺上に全頂点がある立方体は，辺の半分の長さ h が (1 + √2)h = a を満たす。4 本の対角線はどれも
座標平面上にあるので，2 本は同じ座標平面上にある。 -/
theorem half_edge {a h : ℝ} (hh : 0 < h) {c : Fin 3 → ℝ} {u : Fin 3 → Fin 3 → ℝ}
    (hO : ∀ i k, ∑ j, u j i * u j k = if i = k then h ^ 2 else 0)
    (hN : ∀ ε : Fin 3 → ℤˣ, ∑ i, |c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i| = a)
    (hZ : ∀ ε : Fin 3 → ℤˣ, ∃ i, c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i = 0) :
    (1 + √2) * h = a := by
  have hc := center_eq_zero (by positivity) hO hN hZ
  simp only [hc, zero_add] at hN hZ
  obtain ⟨i₀, h₀⟩ := hZ ![1, 1, 1]
  obtain ⟨i₁, h₁⟩ := hZ ![1, -1, -1]
  obtain ⟨i₂, h₂⟩ := hZ ![-1, 1, -1]
  obtain ⟨i₃, h₃⟩ := hZ ![-1, -1, 1]
  have hN₀ := hN ![1, 1, 1]
  have hN₁ := hN ![1, 1, -1]
  have hN₂ := hN ![-1, 1, 1]
  have hN₃ := hN ![1, -1, 1]
  have hZ₀ := hZ ![1, 1, 1]
  have hZ₁ := hZ ![1, 1, -1]
  have hZ₂ := hZ ![-1, 1, 1]
  have hZ₃ := hZ ![1, -1, 1]
  simp only [Fin.sum_univ_three (M := ℝ) (fun j ↦ _ * u j _), Units.val_one, Int.cast_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Units.val_neg, Int.cast_neg,
    neg_mul] at h₀ h₁ h₂ h₃ hN₀ hN₁ hN₂ hN₃ hZ₀ hZ₁ hZ₂ hZ₃
  simp only [Fin.sum_univ_three] at hO
  obtain h | h | h | h | h | h : i₀ = i₁ ∨ i₀ = i₂ ∨ i₀ = i₃ ∨ i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃ := by
    omega
  all_goals subst h
  · exact eq_of_two_diagonals hh (p := u 0) (q := u 1) (r := u 2) (i := i₀) hO (by linarith)
      (by linarith) (by simpa only [sub_eq_add_neg] using hN₁)
      (by simpa only [sub_eq_add_neg] using hZ₁)
  · refine eq_of_two_diagonals hh (p := u 1) (q := u 0) (r := u 2) (i := i₀)
      (fun i k ↦ by rw [← hO]; ring) (by linarith) (by linarith) ?_ ?_
    · simpa only [sub_eq_add_neg, add_comm (u 1 _)] using hN₁
    · simpa only [sub_eq_add_neg, add_comm (u 1 _)] using hZ₁
  · refine eq_of_two_diagonals hh (p := u 2) (q := u 0) (r := u 1) (i := i₀)
      (fun i k ↦ by rw [← hO]; ring) (by linarith) (by linarith) ?_ ?_
    · rw [← hN₃]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (by ring)
    · obtain ⟨l, hl⟩ := hZ₃
      exact ⟨l, by linarith⟩
  · refine eq_of_two_diagonals hh (p := u 2) (q := u 0) (r := fun k ↦ -u 1 k) (i := i₁)
      (fun i k ↦ by rw [← hO]; ring) (by linarith) (by linarith) ?_ ?_
    · rw [← hN₀]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (by ring)
    · obtain ⟨l, hl⟩ := hZ₀
      exact ⟨l, by linarith⟩
  · refine eq_of_two_diagonals hh (p := u 1) (q := u 0) (r := fun k ↦ -u 2 k) (i := i₁)
      (fun i k ↦ by rw [← hO]; ring) (by linarith) (by linarith) ?_ ?_
    · rw [← hN₀]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (by ring)
    · obtain ⟨l, hl⟩ := hZ₀
      exact ⟨l, by linarith⟩
  · refine eq_of_two_diagonals hh (p := u 0) (q := u 1) (r := fun k ↦ -u 2 k) (i := i₂)
      (fun i k ↦ by rw [← hO]; ring) (by linarith) (by linarith) ?_ ?_
    · rw [← hN₀]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (by ring)
    · obtain ⟨l, hl⟩ := hZ₀
      exact ⟨l, by linarith⟩

/-- 互いに垂直で長さ h の 3 つのベクトルを並べた行列は，行どうしも互いに垂直で長さ h。 -/
theorem orthogonal_transpose {H : ℝ} (hH : 0 < H) {u : Fin 3 → Fin 3 → ℝ}
    (h : ∀ j k, ∑ i, u j i * u k i = if j = k then H else 0) (i k : Fin 3) :
    ∑ j, u j i * u j k = if i = k then H else 0 := by
  have h1 : (H⁻¹ • Matrix.of u) * (Matrix.of u).transpose = 1 := by
    ext j k
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, h, smul_eq_mul, mul_ite, mul_zero,
      inv_mul_cancel₀ hH.ne']
  have h1' := mul_eq_one_comm.1 h1
  have h2 := congrFun (congrFun h1' i) k
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply] at h2
  simp only [Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul] at h2
  rw [inv_mul_eq_iff_eq_mul₀ hH.ne'] at h2
  rw [h2, mul_ite, mul_one, mul_zero]

/-- 立方体 U の 1 辺の長さは 2(√2 - 1)a。 -/
theorem edge_length {a : ℝ} (ha : 0 < a) {A B C D E F G H : Space} (hU : IsU a A B C D E F G H) :
    dist A B = 2 * (√2 - 1) * a := by
  obtain ⟨⟨hAB, hAD, hAE, h1, h2, h3, hC, hF, hG, hH⟩, hE⟩ := hU
  have hpos : 0 < dist A B := dist_pos.2 hAB
  have hC (i : Fin 3) : C i = B i + D i - A i := by
    have := congrArg (fun p : Space ↦ p i) hC
    simp only [PiLp.sub_apply, PiLp.add_apply] at this
    linarith
  have hF (i : Fin 3) : F i = B i + E i - A i := by
    have := congrArg (fun p : Space ↦ p i) hF
    simp only [PiLp.sub_apply, PiLp.add_apply] at this
    linarith
  have hG (i : Fin 3) : G i = B i + D i + E i - 2 * A i := by
    have := congrArg (fun p : Space ↦ p i) hG
    simp only [PiLp.sub_apply, PiLp.add_apply] at this
    linarith
  have hH (i : Fin 3) : H i = D i + E i - A i := by
    have := congrArg (fun p : Space ↦ p i) hH
    simp only [PiLp.sub_apply, PiLp.add_apply] at this
    linarith
  -- 中心 c と，辺の半分のベクトル u₁，u₂，u₃
  let c : Fin 3 → ℝ := fun i ↦ (B i + D i + E i - A i) / 2
  let u : Fin 3 → Fin 3 → ℝ :=
    ![fun i ↦ (B i - A i) / 2, fun i ↦ (D i - A i) / 2, fun i ↦ (E i - A i) / 2]
  have hv (ε : Fin 3 → ℤˣ) : ∃ P ∈ ({A, B, C, D, E, F, G, H} : Set Space),
      ∀ i, c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i = P i := by
    simp only [Fin.sum_univ_three]
    rcases Int.units_eq_one_or (ε 0) with e0 | e0 <;>
      rcases Int.units_eq_one_or (ε 1) with e1 | e1 <;>
      rcases Int.units_eq_one_or (ε 2) with e2 | e2 <;> rw [e0, e1, e2]
    · exact ⟨G, by simp, fun i ↦ by rw [hG]; simp [c, u]; ring⟩
    · exact ⟨C, by simp, fun i ↦ by rw [hC]; simp [c, u]; ring⟩
    · exact ⟨F, by simp, fun i ↦ by rw [hF]; simp [c, u]; ring⟩
    · exact ⟨B, by simp, fun i ↦ by simp [c, u]; ring⟩
    · exact ⟨H, by simp, fun i ↦ by rw [hH]; simp [c, u]; ring⟩
    · exact ⟨D, by simp, fun i ↦ by simp [c, u]; ring⟩
    · exact ⟨E, by simp, fun i ↦ by simp [c, u]; ring⟩
    · exact ⟨A, by simp, fun i ↦ by simp [c, u]; ring⟩
  have hon (ε : Fin 3 → ℤˣ) : ∑ i, |c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i| = a ∧
      ∃ i, c i + ∑ j, ((ε j : ℤ) : ℝ) * u j i = 0 := by
    obtain ⟨P, hP, hPi⟩ := hv ε
    obtain ⟨e, he, hPe⟩ := hE P hP
    simp only [hPi]
    rw [Fin.sum_univ_three]
    exact of_mem_edge ha he hPe
  have hO : ∀ j k, ∑ i, u j i * u k i = if j = k then (dist A B / 2) ^ 2 else 0 := by
    have hAB2 := NyushiMath.dist_sq_eq_fin_three A B
    have hAD2 := NyushiMath.dist_sq_eq_fin_three A D
    have hAE2 := NyushiMath.dist_sq_eq_fin_three A E
    rw [hAD] at hAD2
    rw [hAE] at hAE2
    rw [NyushiMath.inner_eq_fin_three] at h1 h2 h3
    simp only [PiLp.sub_apply] at h1 h2 h3
    intro j k
    rw [Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> simp [u]
    · linear_combination -hAB2 / 4
    · linear_combination h1 / 4
    · linear_combination h2 / 4
    · linear_combination h1 / 4
    · linear_combination -hAD2 / 4
    · linear_combination h3 / 4
    · linear_combination h2 / 4
    · linear_combination h3 / 4
    · linear_combination -hAE2 / 4
  have h := half_edge (half_pos hpos) (orthogonal_transpose (by positivity) hO)
    (fun ε ↦ (hon ε).1) (fun ε ↦ (hon ε).2)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← h]
  linear_combination -dist A B * h2

open scoped Pointwise in
/-- 1 辺の長さが s の立方体の体積は s³。 -/
theorem volume_cube {A B C D E F G H : Space} (hU : IsCube A B C D E F G H) :
    volume (convexHull ℝ {A, B, C, D, E, F, G, H}) = ENNReal.ofReal (dist A B ^ 3) := by
  obtain ⟨hAB, hAD, hAE, h1, h2, h3, hC, hF, hG, hH⟩ := hU
  have hpos : 0 < dist A B := dist_pos.2 hAB
  set s := dist A B with hs
  let v : Fin 3 → Space := ![B - A, D - A, E - A]
  have hnorm (i : Fin 3) : ‖v i‖ = s := by
    fin_cases i
    · exact (dist_eq_norm' A B).symm
    · exact (dist_eq_norm' A D).symm.trans hAD
    · exact (dist_eq_norm' A E).symm.trans hAE
  have horth (i j : Fin 3) (hij : i ≠ j) : inner ℝ (v i) (v j) = 0 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h1
    · exact h2
    · exact (real_inner_comm _ _).trans h1
    · exact absurd rfl hij
    · exact h3
    · exact (real_inner_comm _ _).trans h2
    · exact (real_inner_comm _ _).trans h3
    · exact absurd rfl hij
  -- 辺の向きの単位ベクトルは正規直交基底をなす
  have hon : Orthonormal ℝ fun i ↦ s⁻¹ • v i := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [norm_smul, hnorm, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    · change inner ℝ (s⁻¹ • v i) (s⁻¹ • v j) = 0
      rw [real_inner_smul_left, real_inner_smul_right, horth i j hij, mul_zero, mul_zero]
  let b : OrthonormalBasis (Fin 3) ℝ Space := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hv : v = (s • LinearMap.id : Space →ₗ[ℝ] Space) ∘ b := by
    funext i
    simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, b,
      OrthonormalBasis.coe_mk]
    rw [smul_inv_smul₀ hpos.ne']
  -- 立方体は，単位立方体を s 倍に拡大して平行移動したもの
  have hset : ({A, B, C, D, E, F, G, H} : Set Space) = A +ᵥ ∑ i, {(0 : Space), v i} := by
    have hC' : C = A + ((B - A) + (D - A)) := by rw [← hC]; abel
    have hF' : F = A + ((B - A) + (E - A)) := by rw [← hF]; abel
    have hG' : G = A + ((B - A) + (D - A) + (E - A)) := by rw [← hG]; abel
    have hH' : H = A + ((D - A) + (E - A)) := by rw [← hH]; abel
    rw [Fin.sum_univ_three, hC', hF', hG', hH']
    change _ = A +ᵥ (({0, B - A} + {0, D - A}) + {0, E - A} : Set Space)
    simp only [Set.insert_eq, Set.union_add, Set.add_union, Set.singleton_add_singleton,
      Set.vadd_set_union, Set.vadd_set_singleton, vadd_eq_add, zero_add, add_zero, add_sub_cancel]
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff]
    tauto
  rw [hset, convexHull_vadd, measure_vadd, ← parallelepiped_eq_convexHull, hv,
    ← image_parallelepiped]
  change volume ((fun x : Space ↦ s • x) '' _) = _
  rw [Set.image_smul, Measure.addHaar_smul, b.volume_parallelepiped, mul_one,
    finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity)]

/-! ### (5) (ii)(iii) の証明 -/

/-- ド・モアブルの定理：zᵏ = cos(k・2π/n) + i sin(k・2π/n)。 -/
theorem z_pow (n k : ℕ) : z n ^ k =
    (Real.cos (k * (2 * Real.pi / n)) : ℂ) + Real.sin (k * (2 * Real.pi / n)) * Complex.I := by
  have := NyushiMath.cos_add_sin_mul_I_zpow (2 * Real.pi / n) k
  rw [zpow_natCast, Int.cast_natCast] at this
  rw [z, mul_comm Complex.I, this]

/-- zⁿ = 1。 -/
theorem z_pow_self {n : ℕ} (hn : 3 ≤ n) : z n ^ n = 1 := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  rw [z_pow, mul_div_cancel₀ _ h0]
  simp

/-- 0 < 2π/n < π なので sin(2π/n) > 0。 -/
theorem sin_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (2 * Real.pi / n) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- z ≠ 1。 -/
theorem z_ne_one {n : ℕ} (hn : 3 ≤ n) : z n ≠ 1 := fun h ↦ by
  have := congrArg Complex.im h
  rw [← pow_one (z n), z_pow] at this
  simp only [Nat.cast_one, one_mul, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_im, Complex.ofReal_re, Complex.I_re, Complex.one_im] at this
  linarith [sin_pos hn]

/-- 等比数列の和：(1 + z + … + zⁿ⁻¹)(z - 1) = zⁿ - 1 = 0 と z ≠ 1 より 1 + z + … + zⁿ⁻¹ = 0。 -/
theorem sum_range_z_pow {n : ℕ} (hn : 3 ≤ n) : ∑ k ∈ Finset.range n, z n ^ k = 0 := by
  have h := geom_sum_mul (z n) n
  rw [z_pow_self hn, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 (z_ne_one hn))

/-- n = 7 のとき z + z² + z³ + z⁴ + z⁵ + z⁶ = -1。 -/
theorem sum_z_seven : z 7 + z 7 ^ 2 + z 7 ^ 3 + z 7 ^ 4 + z 7 ^ 5 + z 7 ^ 6 = -1 := by
  have h := sum_range_z_pow (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  linear_combination h

/-- α + β = -1/3。 -/
theorem add_centroid : centroid (P 7 1) (P 7 2) (P 7 4) + centroid (P 7 3) (P 7 5) (P 7 6) =
    -1 / 3 := by
  unfold centroid P
  linear_combination sum_z_seven / 3

/-- αβ = 2/9（z⁷ = 1 を使って展開する）。 -/
theorem mul_centroid : centroid (P 7 1) (P 7 2) (P 7 4) * centroid (P 7 3) (P 7 5) (P 7 6) =
    2 / 9 := by
  have h7 : z 7 ^ 7 = 1 := z_pow_self (by norm_num)
  unfold centroid P
  linear_combination sum_z_seven / 9 + (3 + z 7 + z 7 ^ 2 + z 7 ^ 3) / 9 * h7

/-- α の虚部は正：sin(2π/7) + sin(4π/7) + sin(8π/7) = (sin(2π/7) - sin(π/7)) + sin(4π/7) > 0。 -/
theorem im_centroid_pos : 0 < (centroid (P 7 1) (P 7 2) (P 7 4)).im := by
  have hpi := Real.pi_pos
  have h₁ : Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have h₂ : 0 < Real.sin (2 * (2 * Real.pi / 7)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have h₃ : Real.sin (4 * (2 * Real.pi / 7)) = -Real.sin (Real.pi / 7) := by
    rw [← Real.sin_add_pi]
    congr 1
    ring
  have h : (centroid (P 7 1) (P 7 2) (P 7 4)).im = (Real.sin (2 * Real.pi / 7) +
      Real.sin (2 * (2 * Real.pi / 7)) + Real.sin (4 * (2 * Real.pi / 7))) / 3 := by
    unfold centroid P
    rw [Complex.div_ofNat_im, z_pow, z_pow, z_pow]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  rw [h, h₃]
  linarith

/-! ### (5) (i) の証明：正 n 角形を中心 O と隣り合う 2 頂点の n 個の三角形に分ける -/

/-- θ = 2π/n は 0 < θ < π，nθ = 2π を満たす。 -/
theorem theta_bounds {n : ℕ} (hn : 3 ≤ n) :
    0 < 2 * Real.pi / n ∧ 2 * Real.pi / n < Real.pi ∧ n * (2 * Real.pi / n) = 2 * Real.pi := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by positivity, ?_, by field_simp⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- 三角形 OP_kP_{k+1} の面積は (1/2)·1·1·sin(2π/n)。 -/
theorem volume_triangle {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    volume (convexHull ℝ {0, P n k, P n (k + 1)}) =
      ENNReal.ofReal (Real.sin (2 * Real.pi / n) / 2) := by
  have hfin := ((Set.toFinite {0, P n k, P n (k + 1)}).isCompact_convexHull ℝ).measure_lt_top
    (μ := volume)
  rw [← ENNReal.ofReal_toReal hfin.ne, NyushiMath.area_triangle_origin_complex]
  have h : (starRingEnd ℂ (P n k) * P n (k + 1)).im = Real.sin (2 * Real.pi / n) := by
    unfold P
    rw [z_pow, z_pow]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add]
    rw [show 2 * Real.pi / n = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / n) - k * (2 * Real.pi / n) by
      push_cast; ring, Real.sin_sub]
    push_cast
    ring_nf
  rw [h, abs_of_pos (sin_pos hn)]

/-- 三角形 OP_kP_{k+1} の点は，偏角 kθ + φ（0 ≦ φ ≦ θ，θ = 2π/n）で表される。 -/
theorem exists_polar_of_mem_triangle {n : ℕ} (hn : 3 ≤ n) {k : ℕ} {w : ℂ}
    (hw : w ∈ convexHull ℝ {0, P n k, P n (k + 1)}) :
    ∃ φ, 0 ≤ φ ∧ φ ≤ 2 * Real.pi / n ∧
      w = (‖w‖ : ℂ) * (Real.cos (k * (2 * Real.pi / n) + φ) +
        Real.sin (k * (2 * Real.pi / n) + φ) * Complex.I) := by
  obtain ⟨h0, hπ, -⟩ := theta_bounds hn
  have hsin := sin_pos hn
  obtain ⟨s, t, hs, ht, -, hst⟩ := NyushiMath.mem_convexHull_triangle_zero_iff.1 hw
  unfold P at hst
  rw [z_pow, z_pow] at hst
  set θ := 2 * Real.pi / n
  obtain ⟨ψ, hψ₀, hψ₁, hψ⟩ := NyushiMath.exists_eq_polar w (k * θ)
  rcases (norm_nonneg w).eq_or_lt with hr | hr
  · refine ⟨0, le_rfl, h0.le, ?_⟩
    rw [← hr, norm_eq_zero.1 hr.symm]
    simp
  obtain ⟨φ, rfl⟩ : ∃ φ, ψ = k * θ + φ := ⟨ψ - k * θ, by ring⟩
  have hkθ : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
  rw [hkθ] at hst
  have hre := congrArg Complex.re (hψ.symm.trans hst)
  have him := congrArg Complex.im (hψ.symm.trans hst)
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add] at hre him
  have hcs := Real.sin_sq_add_cos_sq (k * θ)
  -- OP_k，OP_{k+1} の方向との符号つき距離
  have h1 : ‖w‖ * Real.sin φ = t * Real.sin θ := by
    rw [Real.cos_add, Real.cos_add] at hre
    rw [Real.sin_add, Real.sin_add] at him
    linear_combination Real.cos (k * θ) * him - Real.sin (k * θ) * hre -
      (‖w‖ * Real.sin φ - t * Real.sin θ) * hcs
  have h2 : ‖w‖ * Real.cos φ = s + t * Real.cos θ := by
    rw [Real.cos_add, Real.cos_add] at hre
    rw [Real.sin_add, Real.sin_add] at him
    linear_combination Real.sin (k * θ) * him + Real.cos (k * θ) * hre -
      (‖w‖ * Real.cos φ - s - t * Real.cos θ) * hcs
  have h3 : ‖w‖ * Real.sin (φ - θ) = -(s * Real.sin θ) := by
    rw [Real.sin_sub]
    linear_combination Real.cos θ * h1 - Real.sin θ * h2
  refine ⟨φ, by linarith, ?_, hψ⟩
  by_contra! hφ
  rcases le_or_gt φ Real.pi with h | h
  · have := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < φ - θ) (by linarith))
    have := mul_nonneg hs hsin.le
    linarith
  · have h4 : Real.sin φ < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have := mul_neg_of_pos_of_neg hr h4
    have := mul_nonneg ht hsin.le
    linarith

/-- 正 n 角形は辺 P_kP_{k+1} を含む直線の O 側にある：偏角 (k + 1/2)θ の方向の成分は
cos(θ/2) 以下。 -/
theorem le_cos_of_mem_polygon {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < n) {w : ℂ}
    (hw : w ∈ convexHull ℝ (P n '' Set.Iio n)) :
    w.re * Real.cos (k * (2 * Real.pi / n) + 2 * Real.pi / n / 2) +
      w.im * Real.sin (k * (2 * Real.pi / n) + 2 * Real.pi / n / 2) ≤
        Real.cos (2 * Real.pi / n / 2) := by
  obtain ⟨h0, hπ, hnθ⟩ := theta_bounds hn
  set θ := 2 * Real.pi / n
  set m := k * θ + θ / 2 with hm
  refine convexHull_min (t := {w : ℂ | w.re * Real.cos m + w.im * Real.sin m ≤ Real.cos (θ / 2)})
    ?_ ?_ hw
  · rintro _ ⟨j, hj : j < n, rfl⟩
    have h : (P n j).re * Real.cos m + (P n j).im * Real.sin m = Real.cos (j * θ - m) := by
      unfold P
      rw [z_pow, Real.cos_sub]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, add_zero, zero_add]
      rfl
    change _ ≤ _
    rw [h]
    rcases le_or_gt j k with hjk | hjk
    · have h1 : (j : ℝ) ≤ k := by exact_mod_cast hjk
      have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      rw [← Real.cos_neg]
      refine NyushiMath.cos_le_cos_of_mem_Icc (by positivity) ⟨?_, ?_⟩
      · nlinarith
      · have : (0 : ℝ) ≤ j := by positivity
        nlinarith
    · have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      have h2 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      refine NyushiMath.cos_le_cos_of_mem_Icc (by positivity) ⟨?_, ?_⟩
      · nlinarith
      · have : (0 : ℝ) ≤ k := by positivity
        nlinarith
  · refine convex_halfSpace_le (f := fun w : ℂ ↦ w.re * Real.cos m + w.im * Real.sin m) ?_ _
    constructor
    · intro x y
      rw [Complex.add_re, Complex.add_im]
      ring
    · intro c x
      rw [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_eq_mul]
      ring

/-- 偏角 kθ + φ（0 ≦ φ ≦ θ）の点 w が，辺 P_kP_{k+1} を含む直線の O 側にあれば，三角形 OP_kP_{k+1} の
点である。 -/
theorem mem_triangle_of_polar {n : ℕ} (hn : 3 ≤ n) {k : ℕ} {r φ : ℝ} (hr : 0 ≤ r) (hφ₀ : 0 ≤ φ)
    (hφ₁ : φ ≤ 2 * Real.pi / n)
    (h : r * Real.cos (φ - 2 * Real.pi / n / 2) ≤ Real.cos (2 * Real.pi / n / 2)) :
    (r : ℂ) * (Real.cos (k * (2 * Real.pi / n) + φ) +
      Real.sin (k * (2 * Real.pi / n) + φ) * Complex.I) ∈
        convexHull ℝ {0, P n k, P n (k + 1)} := by
  obtain ⟨h0, hπ, -⟩ := theta_bounds hn
  have hsin := sin_pos hn
  unfold P
  rw [z_pow, z_pow]
  set θ := 2 * Real.pi / n
  have hkθ : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
  rw [hkθ]
  -- w = (r sin(θ - φ)/sin θ) P_k + (r sin φ/sin θ) P_{k+1}
  refine NyushiMath.mem_convexHull_triangle_zero_iff.2
    ⟨r * Real.sin (θ - φ) / Real.sin θ, r * Real.sin φ / Real.sin θ, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith))) hsin.le
  · exact div_nonneg (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith))) hsin.le
  · -- sin(θ - φ) + sin φ = 2 sin(θ/2) cos(φ - θ/2)，sin θ = 2 sin(θ/2) cos(θ/2)
    have h1 : Real.sin (θ - φ) + Real.sin φ = 2 * Real.sin (θ / 2) * Real.cos (φ - θ / 2) := by
      rw [show θ - φ = θ / 2 - (φ - θ / 2) by ring]
      nth_rw 2 [show φ = θ / 2 + (φ - θ / 2) by ring]
      rw [Real.sin_sub (θ / 2), Real.sin_add]
      ring
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    have h3 : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [← add_div, div_le_one hsin, ← mul_add, h1, h2]
    nlinarith [mul_le_mul_of_nonneg_left h h3]
  · have h1 := hsin.ne'
    have hcs := Real.sin_sq_add_cos_sq θ
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re,
        Complex.I_re, mul_zero, add_zero]
      rw [Real.cos_add, Real.cos_add, Real.sin_sub]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul, Complex.ofReal_im,
        Complex.I_im, mul_one, zero_add]
      rw [Real.sin_add, Real.sin_add, Real.sin_sub]
      field_simp
      ring

/-- 正 n 角形は n 個の三角形 OP_kP_{k+1} の和集合。 -/
theorem polygon_eq_iUnion {n : ℕ} (hn : 3 ≤ n) :
    convexHull ℝ (P n '' Set.Iio n) =
      ⋃ k ∈ Finset.range n, convexHull ℝ {0, P n k, P n (k + 1)} := by
  obtain ⟨h0, hπ, hnθ⟩ := theta_bounds hn
  have hn0 : 0 < n := by omega
  ext w
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · -- w の偏角 ψ に対し kθ ≦ ψ < (k + 1)θ となる k をとる
    intro hw
    obtain ⟨ψ, hψ₀, hψ₁, hψ⟩ := NyushiMath.exists_eq_polar_zero w
    have hk₁ := Nat.floor_le (div_nonneg hψ₀ h0.le)
    have hk₂ := Nat.lt_floor_add_one (ψ / (2 * Real.pi / n))
    set k := ⌊ψ / (2 * Real.pi / n)⌋₊
    rw [le_div_iff₀ h0] at hk₁
    rw [div_lt_iff₀ h0] at hk₂
    have hk : k < n := by
      have : (k : ℝ) * (2 * Real.pi / n) < n * (2 * Real.pi / n) := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right this h0.le
    refine ⟨k, hk, ?_⟩
    have h := le_cos_of_mem_polygon hn hk hw
    have hre := congrArg Complex.re hψ
    have him := congrArg Complex.im hψ
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add] at hre him
    rw [hψ, show ψ = k * (2 * Real.pi / n) + (ψ - k * (2 * Real.pi / n)) by ring]
    refine mem_triangle_of_polar hn (norm_nonneg w) (by linarith) (by linarith) ?_
    rw [show ψ - k * (2 * Real.pi / n) - 2 * Real.pi / n / 2 =
      ψ - (k * (2 * Real.pi / n) + 2 * Real.pi / n / 2) by ring, Real.cos_sub, mul_add,
      ← mul_assoc, ← mul_assoc, ← hre, ← him]
    exact h
  · -- O は P₀，…，P_{n-1} の重心なので正 n 角形の点
    rintro ⟨k, hk, hw⟩
    have hP (j : ℕ) (hj : j < n) : P n j ∈ convexHull ℝ (P n '' Set.Iio n) :=
      subset_convexHull ℝ _ ⟨j, hj, rfl⟩
    refine convexHull_min ?_ (convex_convexHull ℝ _) hw
    rintro _ (rfl | rfl | rfl)
    · have h := (convex_convexHull ℝ (P n '' Set.Iio n)).sum_mem (t := Finset.range n)
        (w := fun _ ↦ (1 / n : ℝ)) (z := P n) (fun _ _ ↦ by positivity)
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
        (fun j hj ↦ hP j (Finset.mem_range.1 hj))
      rw [← Finset.smul_sum] at h
      unfold P at h
      rwa [sum_range_z_pow hn, smul_zero] at h
    · exact hP k hk
    · rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
      · exact hP _ h
      · have h1 : P n (k + 1) = P n 0 := by
          unfold P
          rw [show k + 1 = n from h, z_pow_self hn, pow_zero]
        rw [h1]
        exact hP 0 hn0

/-- 異なる 2 つの三角形 OP_kP_{k+1}，OP_lP_{l+1} の共通部分は，O と頂点を通る直線に含まれるので，
面積は 0。 -/
theorem aedisjoint_triangle {n : ℕ} (hn : 3 ≤ n) {k l : ℕ} (hk : k < n) (hl : l < n)
    (hkl : k ≠ l) : AEDisjoint volume (convexHull ℝ {0, P n k, P n (k + 1)})
      (convexHull ℝ {0, P n l, P n (l + 1)}) := by
  obtain ⟨h0, hπ, hnθ⟩ := theta_bounds hn
  -- 直線 OP_j の面積は 0
  have hline (j : ℕ) : volume (Submodule.span ℝ {P n j} : Set ℂ) = 0 := by
    refine Measure.addHaar_submodule volume _ fun h ↦ ?_
    have h1 : Module.finrank ℝ (Submodule.span ℝ {P n j}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({P n j} : Set ℂ)
    rw [h, finrank_top, Complex.finrank_real_complex] at h1
    omega
  have hmem (j : ℕ) (r : ℝ) : (r : ℂ) * (Real.cos (j * (2 * Real.pi / n)) +
      Real.sin (j * (2 * Real.pi / n)) * Complex.I) ∈ (Submodule.span ℝ {P n j} : Set ℂ) := by
    rw [← z_pow, ← Complex.real_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  -- 共通部分の点は OP_k，OP_{k+1}，OP_l，OP_{l+1} のどれかの上にある
  refine measure_mono_null (t := ⋃ j : ℕ, (Submodule.span ℝ {P n j} : Set ℂ)) ?_
    (measure_iUnion_null hline)
  rintro w ⟨hwk, hwl⟩
  rw [Set.mem_iUnion]
  obtain ⟨φ, hφ₀, hφ₁, hφ⟩ := exists_polar_of_mem_triangle hn hwk
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := exists_polar_of_mem_triangle hn hwl
  have hend (j : ℕ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 2 * Real.pi / n)
      (hτ : w = (‖w‖ : ℂ) * (Real.cos (j * (2 * Real.pi / n) + τ) +
        Real.sin (j * (2 * Real.pi / n) + τ) * Complex.I))
      (h : ¬(0 < τ ∧ τ < 2 * Real.pi / n)) :
      ∃ j : ℕ, w ∈ (Submodule.span ℝ {P n j} : Set ℂ) := by
    rcases hτ₀.eq_or_lt with h1 | h1
    · refine ⟨j, ?_⟩
      rw [hτ, ← h1, add_zero]
      exact hmem j _
    · refine ⟨j + 1, ?_⟩
      have h2 : τ = 2 * Real.pi / n := le_antisymm hτ₁ (not_lt.1 fun h3 ↦ h ⟨h1, h3⟩)
      rw [hτ, h2, show (j : ℝ) * (2 * Real.pi / n) + 2 * Real.pi / n =
        ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / n) by push_cast; ring]
      exact hmem (j + 1) _
  by_cases h1 : 0 < φ ∧ φ < 2 * Real.pi / n
  swap
  · exact hend k hφ₀ hφ₁ hφ h1
  by_cases h2 : 0 < ρ ∧ ρ < 2 * Real.pi / n
  swap
  · exact hend l hρ₀ hρ₁ hρ h2
  rcases (norm_nonneg w).eq_or_lt with hr | hr
  · refine ⟨0, ?_⟩
    rw [norm_eq_zero.1 hr.symm]
    exact Submodule.zero_mem _
  -- 偏角は一致するので kθ + φ = lθ + ρ となり，k = l
  have hlt {j : ℕ} (hj : j < n) {τ : ℝ} (hτ : τ < 2 * Real.pi / n) :
      j * (2 * Real.pi / n) + τ < 2 * Real.pi := by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    nlinarith
  have h := (NyushiMath.polar_unique_zero hr hr (by positivity) (hlt hk h1.2) (by positivity)
    (hlt hl h2.2) (hφ.symm.trans hρ)).2
  refine absurd ?_ hkl
  have hle {i j : ℕ} {τ υ : ℝ} (hτ : 0 < τ) (hυ : υ < 2 * Real.pi / n)
      (h : i * (2 * Real.pi / n) + τ = j * (2 * Real.pi / n) + υ) : i ≤ j := by
    have : (i : ℝ) * (2 * Real.pi / n) < ((j + 1 : ℕ) : ℝ) * (2 * Real.pi / n) := by
      push_cast
      linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right this h0.le)
  exact le_antisymm (hle h1.1 h2.2 h) (hle h2.1 h1.2 h.symm)

/-- S_n は三角形 OP₀P₁ の面積 (1/2)sin(2π/n) の n 倍。 -/
theorem area_eq {n : ℕ} (hn : 3 ≤ n) : area n = n / 2 * Real.sin (2 * Real.pi / n) := by
  rw [area, polygon_eq_iUnion hn, measure_biUnion_finset₀
    (fun k hk l hl hkl ↦ aedisjoint_triangle hn (Finset.mem_range.1 hk) (Finset.mem_range.1 hl) hkl)
    fun k _ ↦ ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet]
  simp only [volume_triangle hn]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by linarith [sin_pos hn])]
  ring

/-! ### 主定理 -/

/-- (1) (i) (ア) a の値の範囲は 2 - 2√3 ≦ a ≦ 2 + 2√3。 -/
theorem part1_1 (a : ℝ) : Nonneg a ↔ a ∈ Set.Icc (2 - 2 * √3) (2 + 2 * √3) := by
  rw [nonneg_iff, Set.mem_Icc]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := abs_le_of_sq_le_sq' h (by positivity)
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact sq_le_sq' (by linarith) (by linarith)

/-- (1) (ii) (イ) m が最大となるのは a = 2 のときであり，このとき (ウ) m = 3，(エ) M = 12。 -/
theorem part1_2 : maximizers = {2} ∧ IsMinValue 2 3 ∧ IsMaxValue 2 12 := by
  refine ⟨?_, isMinValue_two, isMaxValue_two⟩
  ext a
  constructor
  · -- m が最大なら m ≧ 3 で，m ≦ 3 - (a - 2)²/4 から a = 2
    rintro ⟨ha, m, hm, hmax⟩
    have h₁ := hmax 2 3 nonneg_two isMinValue_two
    have h₂ := isMinValue_le_vertex ha hm
    have h₃ : (a - 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₃)
  · rintro rfl
    exact ⟨nonneg_two, 3, isMinValue_two, fun b n _ hn ↦ isMinValue_le_three hn⟩

/-- (2) (i) (オ) S の体積は (4/3)a³。 -/
theorem part2_1 {a : ℝ} (ha : 0 < a) : volume (S a) = ENNReal.ofReal (4 / 3 * a ^ 3) := by
  rw [S_eq_iUnion ha, measure_iUnion₀ (fun σ τ h ↦ aedisjoint_octant ha h)
    fun σ ↦ ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet]
  simp only [volume_octant ha]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ,
    show Fintype.card (Fin 3 → ℤˣ) = 8 by simp, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- (2) (ii) (カ) U の体積は (40√2 - 56)a³。 -/
theorem part2_2 {a : ℝ} (ha : 0 < a) {A B C D E F G H : Space} (hU : IsU a A B C D E F G H) :
    volume (convexHull ℝ {A, B, C, D, E, F, G, H}) =
      ENNReal.ofReal ((40 * √2 - 56) * a ^ 3) := by
  rw [volume_cube hU.1, edge_length ha hU]
  congr 1
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (8 * √2 - 24) * a ^ 3 * h2

/-- (3) f(x) は x > 0 において，x = 1/log 10 のときに限り最小値 e をとる。小数第 2 位まで求めると
(キ) x = 0.43，(ク) 最小値 2.72。 -/
theorem part3 :
    {x | 0 < x ∧ IsMinOn f₃ (Set.Ioi 0) x} = {1 / Real.log 10} ∧
      IsLeast (f₃ '' Set.Ioi 0) (Real.exp 1) ∧
      round₂ (1 / Real.log 10) = 0.43 ∧ round₂ (Real.exp 1) = 2.72 := by
  obtain ⟨h₁, h₂⟩ := min_f₃ fun x hx hne ↦ exp_one_lt_f₃ hx hne
  exact ⟨h₁, h₂, round₂_one_div_log_ten, round₂_exp_one⟩

/-- (5) (i) (シ) S_n = (n/2) sin(2π/n)，(ス) n → ∞ のとき S_n → π。 -/
theorem part5_1 :
    (∀ n : ℕ, 3 ≤ n → area n = n / 2 * Real.sin (2 * Real.pi / n)) ∧
      Tendsto area atTop (𝓝 Real.pi) := by
  refine ⟨fun n hn ↦ area_eq hn, ?_⟩
  -- t = 2π/n → 0 とおくと S_n = π · (sin t)/t
  have ht : Tendsto (fun n : ℕ ↦ 2 * Real.pi / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact (theta_bounds hn).1.ne'
  have h := (Real.tendsto_sin_div_nhdsNE_zero.comp ht).const_mul Real.pi
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have := Real.pi_ne_zero
  rw [area_eq hn, Function.comp_apply]
  field_simp

/-- (5) (ii) (セ) z + z² + … + zⁿ⁻¹ = -1。 -/
theorem part5_2 {n : ℕ} (hn : 3 ≤ n) : ∑ k ∈ Finset.Icc 1 (n - 1), z n ^ k = -1 := by
  have h₁ := sum_range_z_pow hn
  have h₂ : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [h₂, Finset.sum_insert (by simp), pow_zero] at h₁
  linear_combination h₁

/-- (5) (iii) n = 7 のとき，三角形 P₁P₂P₄ の重心は (ソ) α = (-1 + √7 i)/6，三角形 P₃P₅P₆ の重心は
(タ) β = (-1 - √7 i)/6。 -/
theorem part5_3 :
    centroid (P 7 1) (P 7 2) (P 7 4) = (-1 + √7 * Complex.I) / 6 ∧
      centroid (P 7 3) (P 7 5) (P 7 6) = (-1 - √7 * Complex.I) / 6 := by
  have hs := add_centroid
  have hm := mul_centroid
  have hi := im_centroid_pos
  set α := centroid (P 7 1) (P 7 2) (P 7 4)
  set β := centroid (P 7 3) (P 7 5) (P 7 6)
  have h7 : ((√7 : ℝ) : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  -- α は x² + x/3 + 2/9 = 0 の解
  have hq : (α - (-1 + √7 * Complex.I) / 6) * (α - (-1 - √7 * Complex.I) / 6) = 0 := by
    linear_combination α * hs - hm - (1 / 36 : ℂ) * √7 ^ 2 * Complex.I_sq + (1 / 36 : ℂ) * h7
  have hα : α = (-1 + √7 * Complex.I) / 6 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 hq).resolve_right fun h ↦ ?_)
    rw [sub_eq_zero.1 h, Complex.div_ofNat_im] at hi
    simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, Complex.im_ofReal_mul,
      Complex.I_im, mul_one, zero_sub] at hi
    linarith [Real.sqrt_nonneg 7]
  refine ⟨hα, ?_⟩
  linear_combination hs - hα

/-! ### (1) (ii) の別解：最小値の場合分け -/

namespace Alt.CaseSplit

/-- 頂点の x 座標 a/2 と区間 -2 ≦ x ≦ 3 の位置関係で場合分けすると，a < -4 のとき m = f(-2) = 3a + 6，
-4 ≦ a ≦ 6 のとき m = f(a/2) = 3 - (a - 2)²/4，6 < a のとき m = f(3) = 11 - 2a。 -/
theorem isMinValue_cases {a m : ℝ} (hm : IsMinValue a m) :
    (a < -4 ∧ m = 3 * a + 6) ∨ (-4 ≤ a ∧ a ≤ 6 ∧ m = 3 - (a - 2) ^ 2 / 4) ∨
      (6 < a ∧ m = 11 - 2 * a) := by
  rcases lt_or_ge a (-4) with h₁ | h₁
  · refine .inl ⟨h₁, hm.unique ⟨⟨-2, by norm_num, by unfold f; ring⟩, ?_⟩⟩
    rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    unfold f
    nlinarith
  rcases le_or_gt a 6 with h₂ | h₂
  · refine .inr (.inl ⟨h₁, h₂, hm.unique ⟨⟨a / 2, ⟨by linarith, by linarith⟩, ?_⟩, ?_⟩⟩)
    · rw [f_eq]
      ring
    · rintro _ ⟨x, _, rfl⟩
      rw [f_eq]
      linarith [sq_nonneg (x - a / 2)]
  · refine .inr (.inr ⟨h₂, hm.unique ⟨⟨3, by norm_num, by unfold f; ring⟩, ?_⟩⟩)
    rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    unfold f
    nlinarith

/-- (1) (ii) 別解（最小値の場合分け）：(イ) m が最大となるのは a = 2 のときであり，このとき (ウ) m = 3，
(エ) M = 12。 -/
theorem part1_2 : maximizers = {2} ∧ IsMinValue 2 3 ∧ IsMaxValue 2 12 := by
  refine ⟨?_, isMinValue_two, isMaxValue_two⟩
  -- m を a の関数とみたグラフから，m ≦ 3 で，等号は a = 2 のときに限る
  have hle {b n : ℝ} (hn : IsMinValue b n) : n ≤ 3 ∧ (n = 3 → b = 2) := by
    rcases isMinValue_cases hn with ⟨h, rfl⟩ | ⟨-, -, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨by linarith, fun _ ↦ by linarith⟩
    · refine ⟨by linarith [sq_nonneg (b - 2)], fun h ↦ ?_⟩
      have h₁ : (b - 2) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h₁]
    · exact ⟨by linarith, fun _ ↦ by linarith⟩
  ext a
  constructor
  · rintro ⟨-, m, hm, hmax⟩
    exact (hle hm).2 (le_antisymm (hle hm).1 (hmax 2 3 nonneg_two isMinValue_two))
  · rintro rfl
    exact ⟨nonneg_two, 3, isMinValue_two, fun b n _ hn ↦ (hle hn).1⟩

end Alt.CaseSplit

/-! ### (3) の別解：t = 10⁻ˣ とおく置換 -/

namespace Alt.Substitution

/-- g(t) = t log t は 0 < t ≦ 1/e で減少，t ≧ 1/e で増加するので，t > 0，t ≠ 1/e のとき
g(t) > g(1/e) = -1/e。 -/
theorem neg_exp_lt_mul_log {t : ℝ} (ht : 0 < t) (hne : t ≠ Real.exp (-1)) :
    -Real.exp (-1) < t * Real.log t := by
  have hd {y : ℝ} (hy : 0 < y) : HasDerivAt (fun t ↦ t * Real.log t) (Real.log y + 1) y :=
    Real.hasDerivAt_mul_log hy.ne'
  have hc (D : Set ℝ) (hD : D ⊆ Set.Ioi 0) : ContinuousOn (fun t ↦ t * Real.log t) D :=
    fun y hy ↦ (hd (hD hy)).continuousAt.continuousWithinAt
  have h := NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.Ioi 0)
    (f := fun t ↦ t * Real.log t) (b := Real.exp (-1)) ?_ ?_ (Set.mem_Ioi.2 (Real.exp_pos _)) ht hne
  · simpa only [Real.log_exp, mul_neg, mul_one] using h
  · refine strictAntiOn_of_deriv_neg ((convex_Ioi 0).inter (convex_Iic _))
      (hc _ Set.inter_subset_left) fun y hy ↦ ?_
    rw [Set.Ioi_inter_Iic, interior_Ioc] at hy
    rw [(hd hy.1).deriv]
    linarith [(Real.log_lt_iff_lt_exp hy.1).2 hy.2]
  · refine strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Ici _))
      (hc _ Set.inter_subset_left) fun y hy ↦ ?_
    rw [interior_inter, interior_Ici, interior_Ioi] at hy
    rw [(hd hy.1).deriv]
    linarith [(Real.lt_log_iff_exp_lt hy.1).2 hy.2]

/-- x > 0，x ≠ 1/log 10 のとき，t = 10⁻ˣ は 0 < t < 1，t ≠ 1/e を満たし，f(x) = 1/|t log t| > e。 -/
theorem exp_one_lt_f₃ {x : ℝ} (hx : 0 < x) (hne : x ≠ 1 / Real.log 10) : Real.exp 1 < f₃ x := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold f₃
  have ht : (0 : ℝ) < 10 ^ (-x) := by positivity
  have hlog : Real.log ((10 : ℝ) ^ (-x)) = -x * Real.log 10 := Real.log_rpow (by norm_num) _
  set t : ℝ := 10 ^ (-x)
  have hlt : t * Real.log t < 0 := by
    rw [hlog]
    exact mul_neg_of_pos_of_neg ht (by nlinarith [mul_pos hx hl])
  have h := neg_exp_lt_mul_log ht fun h ↦ hne (by
    rw [h, Real.log_exp] at hlog
    rw [eq_div_iff hl.ne']
    linarith)
  rw [abs_div, abs_one, abs_of_neg hlt, lt_div_iff₀ (by linarith)]
  calc Real.exp 1 * -(t * Real.log t) < Real.exp 1 * Real.exp (-1) := by
        gcongr
        linarith
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- (3) 別解（t = 10⁻ˣ とおく置換）：f(x) は x > 0 において，x = 1/log 10 のときに限り最小値 e をとる。
小数第 2 位まで求めると (キ) x = 0.43，(ク) 最小値 2.72。 -/
theorem part3 :
    {x | 0 < x ∧ IsMinOn f₃ (Set.Ioi 0) x} = {1 / Real.log 10} ∧
      IsLeast (f₃ '' Set.Ioi 0) (Real.exp 1) ∧
      round₂ (1 / Real.log 10) = 0.43 ∧ round₂ (Real.exp 1) = 2.72 := by
  obtain ⟨h₁, h₂⟩ := min_f₃ fun x hx hne ↦ exp_one_lt_f₃ hx hne
  exact ⟨h₁, h₂, round₂_one_div_log_ten, round₂_exp_one⟩

end Alt.Substitution

/-! ### (3) の別解：接線の不等式 eᵘ ≧ eu -/

namespace Alt.TangentLine

/-- u = x log 10 とおくと f(x) = eᵘ/u。曲線 y = eᵘ は u = 1 での接線 y = eu より（接点を除いて）上に
あるので，x > 0，x ≠ 1/log 10 のとき f(x) > e。 -/
theorem exp_one_lt_f₃ {x : ℝ} (hx : 0 < x) (hne : x ≠ 1 / Real.log 10) : Real.exp 1 < f₃ x := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hu : 0 < x * Real.log 10 := mul_pos hx hl
  have h := Real.add_one_lt_exp (x := x * Real.log 10 - 1) fun h ↦ hne (by
    rw [eq_div_iff hl.ne']
    linarith)
  rw [f₃_eq hx, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10), lt_div_iff₀ hu]
  calc Real.exp 1 * (x * Real.log 10) < Real.exp 1 * Real.exp (x * Real.log 10 - 1) := by
        gcongr
        linarith
    _ = Real.exp (x * Real.log 10) := by rw [← Real.exp_add, add_sub_cancel]

/-- (3) 別解（接線の不等式）：f(x) は x > 0 において，x = 1/log 10 のときに限り最小値 e をとる。
小数第 2 位まで求めると (キ) x = 0.43，(ク) 最小値 2.72。 -/
theorem part3 :
    {x | 0 < x ∧ IsMinOn f₃ (Set.Ioi 0) x} = {1 / Real.log 10} ∧
      IsLeast (f₃ '' Set.Ioi 0) (Real.exp 1) ∧
      round₂ (1 / Real.log 10) = 0.43 ∧ round₂ (Real.exp 1) = 2.72 := by
  obtain ⟨h₁, h₂⟩ := min_f₃ fun x hx hne ↦ exp_one_lt_f₃ hx hne
  exact ⟨h₁, h₂, round₂_one_div_log_ten, round₂_exp_one⟩

end Alt.TangentLine

end NyushiMath.Keio.Y2025.Pharmacy.Problem01
