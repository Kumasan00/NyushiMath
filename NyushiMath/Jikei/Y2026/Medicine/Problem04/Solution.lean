module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Vector
import NyushiMath.Lib.Volume

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem04

open MeasureTheory Set

/-- 点 B(0, 2, 0)。 -/
def B : ℝ × ℝ × ℝ := (0, 2, 0)

/-- 点 C(0, 0, 2)。 -/
def C : ℝ × ℝ × ℝ := (0, 0, 2)

/-- 点 D(1, 1, 0)。 -/
def D : ℝ × ℝ × ℝ := (1, 1, 0)

/-- 点 E(0, 0, 1)。 -/
def E : ℝ × ℝ × ℝ := (0, 0, 1)

/-- 線分 OA（A(2, 0, 0)）上の動点 P(p, 0, 0)（0 ≤ p ≤ 2 で用いる）。 -/
def P (p : ℝ) : ℝ × ℝ × ℝ := (p, 0, 0)

/-- 点 Q の条件：Q は平面 PDE と直線 BC との（ただ 1 つの）交点。 -/
def IsQ (p : ℝ) (Q : ℝ × ℝ × ℝ) : Prop :=
  (affineSpan ℝ {P p, D, E} : Set (ℝ × ℝ × ℝ)) ∩ line[ℝ, B, C] = {Q}

/-- 図形 S：p が 0 ≤ p ≤ 2 の範囲を動くときに線分 PQ が通過してできる図形。 -/
def S : Set (ℝ × ℝ × ℝ) := {X | ∃ p ∈ Icc 0 2, ∃ Q, IsQ p Q ∧ X ∈ segment ℝ (P p) Q}

/-- 平面 x = 0。 -/
def planeX : Set (ℝ × ℝ × ℝ) := {X | X.1 = 0}

/-- 平面 z = 0。 -/
def planeZ : Set (ℝ × ℝ × ℝ) := {X | X.2.2 = 0}

/-- 立体 K：図形 S，平面 x = 0，平面 z = 0 のいずれの上にもない点のうち，これらを横切らずに行ける
範囲（3つの和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def K : Set (ℝ × ℝ × ℝ) :=
  closure {X | X ∉ S ∪ planeX ∪ planeZ ∧
    Bornology.IsBounded (connectedComponentIn (S ∪ planeX ∪ planeZ)ᶜ X)}

/-- P，D，E は同一直線上にない（PD→ = (1 - p, 1, 0)，PE→ = (-p, 0, 1) は1次独立）。 -/
theorem affineIndependent_PDE (p : ℝ) : AffineIndependent ℝ ![P p, D, E] := by
  rw [NyushiMath.affineIndependent_iff_linearIndependent_vsub_vsub, LinearIndependent.pair_iff]
  intro s t h
  simp only [P, D, E, vsub_eq_sub, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk_eq_zero] at h
  constructor <;> linarith [h.2.1, h.2.2]

/-- 直線 BC の方程式は x = 0，y + z = 2。 -/
theorem mem_line_BC_iff {X : ℝ × ℝ × ℝ} : X ∈ line[ℝ, B, C] ↔ X.1 = 0 ∧ X.2.1 + X.2.2 = 2 := by
  obtain ⟨x, y, z⟩ := X
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply, B, C,
    vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r, h₁, h₂, h₃⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact ⟨z / 2, by linarith, by linarith, by ring⟩

/-- 平面 PDE と直線 BC の交点 Q の座標は (0, p, 2 - p)。 -/
theorem isQ_iff {p : ℝ} {Q : ℝ × ℝ × ℝ} : IsQ p Q ↔ Q = (0, p, 2 - p) := by
  have h : (affineSpan ℝ {P p, D, E} : Set (ℝ × ℝ × ℝ)) ∩ line[ℝ, B, C] = {(0, p, 2 - p)} := by
    rw [NyushiMath.affineSpan_eq_setOf (a := 1) (b := p - 1) (c := p) (d := -p)
      (Or.inl one_ne_zero) (affineIndependent_PDE p) (by simp [P]) (by simp [D]) (by simp [E])]
    ext ⟨x, y, z⟩
    simp only [mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe, mem_line_BC_iff,
      mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, rfl, h₂⟩
      obtain rfl : z = 2 - y := by linarith
      have : y = p := by linarith
      exact ⟨rfl, this, by rw [this]⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨by ring, rfl, by ring⟩
  rw [IsQ, h, singleton_eq_singleton_iff, eq_comm]

/-- 0 ≤ p ≤ 2 のとき，P，D，E は同一直線上になく（平面 PDE が定まり），平面 PDE と直線 BC は
ただ 1 点で交わる。 -/
theorem exists_isQ {p : ℝ} (_hp : p ∈ Icc 0 2) :
    AffineIndependent ℝ ![P p, D, E] ∧ ∃ Q, IsQ p Q := by
  exact ⟨affineIndependent_PDE p, _, isQ_iff.2 rfl⟩

/-- 線分 PQ 上の点は ((1 - u)p, up, u(2 - p))（0 ≤ u ≤ 1）と表せる。 -/
theorem mem_S_iff {X : ℝ × ℝ × ℝ} :
    X ∈ S ↔ ∃ p ∈ Icc (0 : ℝ) 2, ∃ u ∈ Icc (0 : ℝ) 1, X = ((1 - u) * p, u * p, u * (2 - p)) := by
  simp only [S, mem_ofPred_eq, isQ_iff, exists_eq_left, segment_eq_image, mem_image, P,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, zero_add, eq_comm (a := X)]

/-- x > 0，z > 0 の範囲では，S は平面 y = k の上で曲線 z = 2k/(x + k) - k（0 < k，x < 2 - k）を
なす（分母を払って z(x + k) = k(2 - x - k) と書く）。 -/
theorem mem_S_iff_of_pos {x y z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    (x, y, z) ∈ S ↔ 0 < y ∧ x + y < 2 ∧ z * (x + y) = y * (2 - x - y) := by
  simp only [mem_S_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, u, hu, rfl, rfl, rfl⟩
    have hu₀ : 0 < u := hu.1.lt_of_ne fun h ↦ by simp [← h] at hz
    have hp₂ : p < 2 := by nlinarith
    have hp₀ : 0 < p := hp.1.lt_of_ne fun h ↦ by simp [← h] at hx
    exact ⟨mul_pos hu₀ hp₀, by linarith, by ring⟩
  · rintro ⟨hy, hxy, h⟩
    have hs : 0 < x + y := by linarith
    refine ⟨x + y, ⟨hs.le, hxy.le⟩, y / (x + y), ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩
    · rw [div_le_one hs]
      linarith
    · field_simp
      ring
    · field_simp
    · field_simp
      linarith

/-- 境界を除いた立体 K の内部：x > 0，y > 0，z > 0 で，平面 y = k の上では曲線
z = 2k/(x + k) - k より下にある部分（分母を払って書く）。 -/
def inside : Set (ℝ × ℝ × ℝ) :=
  {X | 0 < X.1 ∧ 0 < X.2.1 ∧ 0 < X.2.2 ∧ X.2.2 * (X.1 + X.2.1) < X.2.1 * (2 - X.1 - X.2.1)}

/-- `inside` に境界を含めた集合（x + y ≤ 2，z ≤ 2 の範囲に限る）。 -/
def insideClosed : Set (ℝ × ℝ × ℝ) :=
  {X | 0 ≤ X.1 ∧ 0 ≤ X.2.1 ∧ 0 ≤ X.2.2 ∧ X.1 + X.2.1 ≤ 2 ∧ X.2.2 ≤ 2 ∧
    X.2.2 * (X.1 + X.2.1) ≤ X.2.1 * (2 - X.1 - X.2.1)}

/-- `insideClosed` は閉集合。 -/
theorem isClosed_insideClosed : IsClosed insideClosed := by
  unfold insideClosed
  apply_rules [IsClosed.and, isClosed_le] <;> fun_prop

/-- `inside` は `insideClosed` に含まれる。 -/
theorem inside_subset : inside ⊆ insideClosed := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, h⟩
  simp only at hx hy hz h
  have hs : 0 < x + y := by linarith
  have hxy : 0 < y * (2 - x - y) := (mul_pos hz hs).trans h
  have hxy₂ : x + y ≤ 2 := by linarith [pos_of_mul_pos_right hxy hy.le]
  refine ⟨hx.le, hy.le, hz.le, hxy₂, le_of_mul_le_mul_right ?_ hs, h.le⟩
  nlinarith

/-- `insideClosed` は有界（0 ≤ x, y, z ≤ 2 の範囲にある）。 -/
theorem isBounded_insideClosed : Bornology.IsBounded insideClosed := by
  refine (Metric.isBounded_Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (2, 2, 2)).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hxy, hz₂, -⟩
  simp only at hx hy hz hxy hz₂
  exact ⟨⟨hx, hy, hz⟩, by linarith, by linarith, hz₂⟩

/-- 囲まれた部分から外へは出られない：`inside` の点を含む連結成分は `inside` に含まれる。 -/
theorem connectedComponentIn_subset {X : ℝ × ℝ × ℝ} (hX : X ∈ inside) :
    connectedComponentIn (S ∪ planeX ∪ planeZ)ᶜ X ⊆ inside := by
  refine NyushiMath.connectedComponentIn_subset_of_isOpen ?_ isClosed_insideClosed inside_subset
    ?_ hX
  · unfold inside
    apply_rules [IsOpen.and, isOpen_lt] <;> fun_prop
  · rintro ⟨x, y, z⟩ ⟨hS, hx, hy, hz, -, -, h⟩
    simp only [mem_compl_iff, mem_union, not_or, planeX, planeZ, mem_ofPred_eq] at hS hx hy hz h
    obtain ⟨⟨hS, hx₀⟩, hz₀⟩ := hS
    replace hx := hx.lt_of_ne' hx₀
    replace hz := hz.lt_of_ne' hz₀
    have hy' : 0 < y := hy.lt_of_ne' fun h₀ ↦ by
      subst h₀
      nlinarith [mul_pos hz hx]
    refine ⟨hx, hy', hz, h.lt_of_ne fun h₀ ↦ hS ?_⟩
    refine (mem_S_iff_of_pos hx hz).2 ⟨hy', ?_, h₀⟩
    have : 0 < y * (2 - x - y) := h₀ ▸ by positivity
    linarith [pos_of_mul_pos_right this hy]

/-- `inside` の外の点は，S，平面 x = 0，平面 z = 0 を横切らずにいくらでも遠くへ行ける
（x < 0 なら x 軸の負の向き，x > 0 なら z 座標の符号に合わせて z 軸の向きに進む）。 -/
theorem not_isBounded_of_notMem_inside {X : ℝ × ℝ × ℝ} (hX : X ∉ S ∪ planeX ∪ planeZ)
    (h : X ∉ inside) :
    ¬ Bornology.IsBounded (connectedComponentIn (S ∪ planeX ∪ planeZ)ᶜ X) := by
  obtain ⟨x, y, z⟩ := X
  simp only [mem_union, not_or, planeX, planeZ, mem_ofPred_eq] at hX
  obtain ⟨⟨hS, hx⟩, hz⟩ := hX
  have hS₀ : ∀ {a b c : ℝ}, (a, b, c) ∈ S → 0 ≤ a ∧ 0 ≤ c := fun h ↦ by
    obtain ⟨p, hp, u, hu, h⟩ := mem_S_iff.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨mul_nonneg (by linarith [hu.2]) hp.1, mul_nonneg hu.1 (by linarith [hp.2])⟩
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul (v := (-1, 0, 0)) (by simp)
      fun t ht ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, mem_union, not_or,
      planeX, planeZ, mem_ofPred_eq]
    exact ⟨⟨fun h ↦ by linarith [(hS₀ h).1], by linarith⟩, hz⟩
  rcases lt_or_gt_of_ne hz with hz | hz
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul (v := (0, 0, -1)) (by simp)
      fun t ht ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, mem_union, not_or,
      planeX, planeZ, mem_ofPred_eq]
    exact ⟨⟨fun h ↦ by linarith [(hS₀ h).2], hx.ne'⟩, by linarith⟩
  · refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul (v := (0, 0, 1)) (by simp)
      fun t ht ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, mul_one, mem_union,
      not_or, planeX, planeZ, mem_ofPred_eq]
    have hzt : 0 < z + t := by linarith
    refine ⟨⟨fun hSt ↦ ?_, hx.ne'⟩, hzt.ne'⟩
    obtain ⟨hy, hxy, he⟩ := (mem_S_iff_of_pos hx hzt).1 hSt
    have hle : z * (x + y) ≤ y * (2 - x - y) := by nlinarith
    rcases hle.lt_or_eq with hlt | heq
    · exact h ⟨hx, hy, hz, hlt⟩
    · exact hS ((mem_S_iff_of_pos hx hz).2 ⟨hy, hxy, heq⟩)

/-- 立体 K は `inside` に境界を含めたもの。 -/
theorem K_eq_closure : K = closure inside := by
  unfold K
  congr 1
  ext X
  refine ⟨fun ⟨hX, hb⟩ ↦ by_contra fun h ↦ not_isBounded_of_notMem_inside hX h hb, fun h ↦ ⟨?_,
    isBounded_insideClosed.subset ((connectedComponentIn_subset h).trans inside_subset)⟩⟩
  obtain ⟨x, y, z⟩ := X
  obtain ⟨hx, hy, hz, h⟩ := h
  simp only at hx hy hz h
  simp only [mem_union, not_or, planeX, planeZ, mem_ofPred_eq]
  exact ⟨⟨fun hS ↦ h.ne ((mem_S_iff_of_pos hx hz).1 hS).2.2, hx.ne'⟩, hz.ne'⟩

/-- 立体 K は `insideClosed` に含まれる。 -/
theorem K_subset : K ⊆ insideClosed :=
  K_eq_closure ▸ closure_minimal inside_subset isClosed_insideClosed

/-- 0 < k < 2 のとき，立体 K の平面 y = k による断面は，0 ≤ x ≤ 2 - k で x 軸と曲線
z = 2k/(x + k) - k の間にある部分。 -/
theorem mem_K_iff {x k z : ℝ} (hk : k ∈ Ioo 0 2) :
    (x, k, z) ∈ K ↔ x ∈ Icc 0 (2 - k) ∧ z ∈ Icc 0 (2 * k / (x + k) - k) := by
  obtain ⟨hk₀, hk₂⟩ := hk
  constructor
  · intro h
    obtain ⟨hx, -, hz, -, -, h⟩ := K_subset h
    simp only at hx hz h
    have hs : 0 < x + k := by linarith
    have h₀ : 0 ≤ k * (2 - x - k) := (mul_nonneg hz hs.le).trans h
    refine ⟨⟨hx, by linarith [nonneg_of_mul_nonneg_right h₀ hk₀]⟩, hz, ?_⟩
    rw [le_sub_iff_add_le, le_div_iff₀ hs]
    linarith
  · intro h
    have hcl := NyushiMath.closure_regionBetween (u := fun _ ↦ 0)
      (v := fun x ↦ 2 * k / (x + k) - k) (a := 0) (b := 2 - k) continuousOn_const
      (ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun x hx ↦ by linarith [hx.1]) continuousOn_const) (by linarith)
      fun x hx ↦ by
        have hs : 0 < x + k := by linarith [hx.1]
        rw [sub_pos, lt_div_iff₀ hs]
        nlinarith [hx.2]
    have hmem : (x, z) ∈ closure (regionBetween (fun _ ↦ 0) (fun x ↦ 2 * k / (x + k) - k)
        (Ioo 0 (2 - k))) := by
      rw [hcl]
      exact h
    rw [K_eq_closure]
    refine map_mem_closure (f := fun w : ℝ × ℝ ↦ (w.1, k, w.2)) (by fun_prop) hmem ?_
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hs : 0 < x + k := by linarith [hx.1]
    refine ⟨hx.1, hk₀, hz.1, ?_⟩
    have := hz.2
    simp only [lt_sub_iff_add_lt, lt_div_iff₀ hs] at this ⊢
    linarith

/-- K の x ≤ 2y をみたす部分は閉集合。 -/
theorem isClosed_part : IsClosed (K ∩ {X | X.1 ≤ 2 * X.2.1}) :=
  isClosed_closure.inter (isClosed_le (by fun_prop) (by fun_prop))

/-- 平面 y = k による断面の面積 L(k)：0 < k < 2 で，x の範囲が 0 ≤ x ≤ m（m は 2 - k と 2k の
小さい方）のとき，L(k) = ∫_0^m (2k/(x + k) - k) dx = 2k log((m + k)/k) - km。 -/
theorem area_slice {k m : ℝ} (hk : k ∈ Ioo 0 2) (hm : m = min (2 - k) (2 * k)) :
    (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈ K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal =
      2 * k * Real.log ((m + k) / k) - k * m := by
  obtain ⟨hk₀, hk₂⟩ := hk
  have hm₀ : 0 ≤ m := hm ▸ le_min (by linarith) (by linarith)
  have hm₂ : m ≤ 2 - k := hm ▸ min_le_left _ _
  have hset : {w : ℝ × ℝ | (w.1, k, w.2) ∈ K ∩ {X | X.1 ≤ 2 * X.2.1}} =
      {w | w.1 ∈ Icc 0 m ∧ w.2 ∈ Icc 0 (2 * k / (w.1 + k) - k)} := by
    ext ⟨x, z⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_K_iff ⟨hk₀, hk₂⟩, mem_Icc, hm, le_min_iff]
    tauto
  have hc : ContinuousOn (fun x ↦ 2 * k / (x + k)) (Icc 0 m) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by linarith [hx.1]
  rw [hset, NyushiMath.area_between (f := fun _ ↦ 0) (g := fun x ↦ 2 * k / (x + k) - k) hm₀
    continuousOn_const.integrableOn_Icc
    (hc.sub continuousOn_const).integrableOn_Icc fun x hx ↦ by
      have hs : 0 < x + k := by linarith [hx.1]
      rw [sub_nonneg, le_div_iff₀ hs]
      nlinarith [hx.2]]
  have hd : ∀ x ∈ uIcc 0 m, HasDerivAt (fun x ↦ 2 * k * Real.log (x + k) - k * x)
      (2 * k / (x + k) - k - 0) x := fun x hx ↦ by
    rw [uIcc_of_le hm₀] at hx
    have hs : x + k ≠ 0 := by linarith [hx.1]
    convert ((((hasDerivAt_id' x).add_const k).log hs).const_mul (2 * k)).sub
      ((hasDerivAt_id' x).const_mul k) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, Real.log_div (by linarith) hk₀.ne']
  · simp only [zero_add]
    ring
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hm₀]
    exact ((hc.sub continuousOn_const).sub continuousOn_const).integrableOn_Icc

/-- 0 < k ≤ 2/3 のとき L(k) = 2k log 3 - 2k²。 -/
theorem area_slice_left {k : ℝ} (hk : k ∈ Ioo 0 (2 / 3)) :
    (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈ K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal =
      2 * k * Real.log 3 - 2 * k ^ 2 := by
  obtain ⟨hk₀, hk₂⟩ := hk
  rw [area_slice (m := 2 * k) ⟨hk₀, by linarith⟩ (min_eq_right (by linarith)).symm,
    show (2 * k + k) / k = 3 by field_simp; norm_num]
  ring

/-- 2/3 ≤ k < 2 のとき L(k) = 2(log 2 - 1)k + k² - 2k log k。 -/
theorem area_slice_right {k : ℝ} (hk : k ∈ Ioo (2 / 3) 2) :
    (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈ K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal =
      2 * (Real.log 2 - 1) * k + k ^ 2 - 2 * (k * Real.log k) := by
  obtain ⟨hk₁, hk₂⟩ := hk
  have hk₀ : 0 < k := by linarith
  rw [area_slice (m := 2 - k) ⟨hk₀, hk₂⟩ (min_eq_left (by linarith)).symm, sub_add_cancel,
    Real.log_div two_ne_zero hk₀.ne']
  ring

/-- ∫_0^(2/3) (2k log 3 - 2k²) dk = (4/9) log 3 - 16/81。 -/
theorem integral_left :
    ∫ k in (0 : ℝ)..2 / 3, (2 * k * Real.log 3 - 2 * k ^ 2) = 4 / 9 * Real.log 3 - 16 / 81 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

/-- ∫_(2/3)^2 (2(log 2 - 1)k + k² - 2k log k) dk = 64/81 - (4/9) log 3。
∫ k log k dk = (1/2)k² log k - (1/4)k² + C を使う。 -/
theorem integral_right :
    ∫ k in (2 / 3 : ℝ)..2, (2 * (Real.log 2 - 1) * k + k ^ 2 - 2 * (k * Real.log k)) =
      64 / 81 - 4 / 9 * Real.log 3 := by
  have hd : ∀ k ∈ uIcc (2 / 3 : ℝ) 2, HasDerivAt (fun k ↦ (Real.log 2 - 1) * k ^ 2 + k ^ 3 / 3 -
      2 * (k ^ 2 / 2 * Real.log k - k ^ 2 / 4))
      (2 * (Real.log 2 - 1) * k + k ^ 2 - 2 * (k * Real.log k)) k := fun k hk ↦ by
    rw [uIcc_of_le (by norm_num)] at hk
    have hk₀ : k ≠ 0 := by linarith [hk.1]
    convert (((hasDerivAt_pow 2 k).const_mul (Real.log 2 - 1)).add
      ((hasDerivAt_pow 3 k).div_const 3)).sub
      (((((hasDerivAt_pow 2 k).div_const 2).mul (Real.hasDerivAt_log hk₀)).sub
        ((hasDerivAt_pow 2 k).div_const 4)).const_mul 2) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, Real.log_div two_ne_zero three_ne_zero]
  · ring
  · exact ContinuousOn.intervalIntegrable (ContinuousOn.sub (by fun_prop)
      (Real.continuous_mul_log.const_mul 2).continuousOn)

/-- 体積は断面積 L(k) の 0 ≤ k ≤ 2 での積分。 -/
theorem volume_eq_integral : (volume (K ∩ {X | X.1 ≤ 2 * X.2.1})).toReal =
    ∫ k in (0 : ℝ)..2,
      (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈ K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal := by
  have hm := isClosed_part.measurableSet
  have hpre := NyushiMath.volume_preserving_swap_xy.measure_preimage hm.nullMeasurableSet
  rw [← hpre]
  refine NyushiMath.volume_eq_integral_slice (hm.preimage (by fun_prop)) ?_ zero_le_two ?_
  · refine (Metric.isBounded_Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (2, 2, 2)).subset ?_
    rintro ⟨k, x, z⟩ ⟨hK, -⟩
    obtain ⟨hx, hk, hz, hxk, hz₂, -⟩ := K_subset hK
    simp only at hx hk hz hxk hz₂
    exact ⟨⟨hk, hx, hz⟩, by linarith, by linarith, hz₂⟩
  · rintro ⟨k, x, z⟩ ⟨hK, -⟩
    obtain ⟨hx, hk, hz, hxk, -⟩ := K_subset hK
    simp only at hx hk hxk
    exact ⟨hk, by linarith⟩

/-- K の x ≤ 2y をみたす部分の体積は 16/27。 -/
theorem main : (volume (K ∩ {X | X.1 ≤ 2 * X.2.1})).toReal = 16 / 27 := by
  have hL : EqOn (fun k ↦ (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈
      K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal) (fun k ↦ 2 * k * Real.log 3 - 2 * k ^ 2)
      (Ioo 0 (2 / 3)) := fun k hk ↦ area_slice_left hk
  have hR : EqOn (fun k ↦ (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈
      K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal)
      (fun k ↦ 2 * (Real.log 2 - 1) * k + k ^ 2 - 2 * (k * Real.log k))
      (Ioo (2 / 3) 2) := fun k hk ↦ area_slice_right hk
  have hiL : IntervalIntegrable (fun k ↦ (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈
      K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal) volume 0 (2 / 3) :=
    IntervalIntegrable.congr_uIoo
      (f := fun k ↦ 2 * k * Real.log 3 - 2 * k ^ 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (by rw [uIoo_of_le (by norm_num)]; exact hL.symm)
  have hiR : IntervalIntegrable (fun k ↦ (volume {w : ℝ × ℝ | (w.1, k, w.2) ∈
      K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal) volume (2 / 3) 2 :=
    IntervalIntegrable.congr_uIoo
      (f := fun k ↦ 2 * (Real.log 2 - 1) * k + k ^ 2 - 2 * (k * Real.log k))
      (Continuous.intervalIntegrable (Continuous.sub (by fun_prop)
        (Real.continuous_mul_log.const_mul 2)) _ _)
      (by rw [uIoo_of_le (by norm_num)]; exact hR.symm)
  rw [volume_eq_integral, ← intervalIntegral.integral_add_adjacent_intervals hiL hiR,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hL,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hR, integral_left, integral_right]
  ring

namespace Alt.DiagonalSlice

/-- (p, y, z) ↦ (p - y, y, z) は体積を変えない（平面 x + y = p で切った断面を yz 平面への正射影で
測るための変数変換）。 -/
theorem measurePreserving_shear :
    MeasurePreserving (fun q : ℝ × ℝ × ℝ ↦ (q.1 - q.2.1, q.2.1, q.2.2)) volume volume :=
  ((volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp
    ((measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ)))).comp
    (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).symm

/-- 0 < p < 2 のとき，平面 x + y = p による断面の yz 平面への正射影は，p/3 ≤ y ≤ p，
0 ≤ z ≤ (2 - p)y/p の表す台形で（上の辺は線分 PQ の一部），その面積は (4/9)p(2 - p)。 -/
theorem area_slice {p : ℝ} (hp : p ∈ Ioo 0 2) :
    (volume {w : ℝ × ℝ | (p - w.1, w.1, w.2) ∈ K ∩ {X | X.1 ≤ 2 * X.2.1}}).toReal =
      4 / 9 * (p * (2 - p)) := by
  obtain ⟨hp₀, hp₂⟩ := hp
  have hset : {w : ℝ × ℝ | (p - w.1, w.1, w.2) ∈ K ∩ {X | X.1 ≤ 2 * X.2.1}} =
      {w | w.1 ∈ Icc (p / 3) p ∧ w.2 ∈ Icc 0 ((2 - p) / p * w.1)} := by
    ext ⟨y, z⟩
    simp only [mem_inter_iff, mem_ofPred_eq]
    have he : 2 * y / (p - y + y) - y = (2 - p) / p * y := by
      rw [sub_add_cancel]
      field_simp
    constructor
    · rintro ⟨hK, hy⟩
      have hx := (K_subset hK).1
      simp only at hx
      rw [mem_K_iff ⟨by linarith, by linarith⟩, he] at hK
      exact ⟨⟨by linarith, by linarith⟩, hK.2⟩
    · rintro ⟨hy, hz⟩
      refine ⟨?_, by linarith [hy.1]⟩
      rw [mem_K_iff ⟨by linarith [hy.1], by linarith [hy.2]⟩, he]
      exact ⟨⟨by linarith [hy.2], by linarith⟩, hz⟩
  rw [hset, NyushiMath.area_between (f := fun _ ↦ 0) (g := fun y ↦ (2 - p) / p * y) (by linarith)
    (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop))
    fun y hy ↦ mul_nonneg (div_nonneg (by linarith) hp₀.le) (by linarith [hy.1])]
  simp only [sub_zero]
  rw [intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

/-- 別解（平面 x + y = p による断面）：K の x ≤ 2y をみたす部分の体積は 16/27。線分 PQ は平面
x + y = p 上にあるので断面は台形になり，対数の積分が要らない。 -/
theorem main : (volume (K ∩ {X | X.1 ≤ 2 * X.2.1})).toReal = 16 / 27 := by
  have hm := isClosed_part.measurableSet
  rw [← measurePreserving_shear.measure_preimage hm.nullMeasurableSet,
    NyushiMath.volume_eq_integral_slice (hm.preimage (by fun_prop)) ?_ zero_le_two ?_]
  · refine (intervalIntegral.integral_congr_Ioo_of_le (g := fun p ↦ -(4 / 9) * ((p - 0) * (p - 2)))
      zero_le_two fun p hp ↦ (area_slice hp).trans (by ring)).trans ?_
    rw [intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub]
    norm_num
  · refine (Metric.isBounded_Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (2, 2, 2)).subset ?_
    rintro ⟨p, y, z⟩ ⟨hK, -⟩
    obtain ⟨hx, hy, hz, hp, hz₂, -⟩ := K_subset hK
    simp only at hx hy hz hp hz₂
    exact ⟨⟨by linarith, hy, hz⟩, by linarith, by linarith, hz₂⟩
  · rintro ⟨p, y, z⟩ ⟨hK, -⟩
    obtain ⟨hx, hy, -, hp, -⟩ := K_subset hK
    simp only at hx hy hp
    exact ⟨by linarith, by linarith⟩

end Alt.DiagonalSlice

end NyushiMath.Jikei.Y2026.Medicine.Problem04
