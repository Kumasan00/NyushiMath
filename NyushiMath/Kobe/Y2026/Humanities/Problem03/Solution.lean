module

public import Mathlib
import NyushiMath.Lib.RegularPolygon

/-!
# 神戸大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Humanities/Problem03/README.md)

正六角形の頂点 A，B，C，D，E，F を `H 0`，`H 1`，…，`H 5` で表す。三角形は頂点の集合で表す
（同一直線上にない 3 点からは三角形がただ 1 つ定まる）。四角形は辺の集合で表す（頂点の並べ方を
回転・裏返しで変えても辺の集合は変わらず，辺の集合が同じ四角形は同じ四角形である）。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Humanities.Problem03

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- ABCDEF（A = H₀，B = H₁，…，F = H₅）は一辺の長さが 1 の正六角形：へこみのない六角形（各辺を
通る直線に関して，残りの頂点がすべて同じ側にある）で，辺の長さがすべて 1，内角の大きさがすべて
等しい。添字は mod 6 で考える。 -/
def IsRegularHexagon (H : Fin 6 → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, H i, H (i + 1)].SSameSide (H j) (H k)) ∧
    (∀ i, dist (H i) (H (i + 1)) = 1) ∧
    ∀ i j, ∠ (H (i - 1)) (H i) (H (i + 1)) = ∠ (H (j - 1)) (H j) (H (j + 1))

/-- 一辺の長さが 1 の正六角形が存在する：円に内接する正 N 角形の存在で，N = 6，半径 1 とする
（1辺の長さは 2 sin(π/6) = 1）。 -/
theorem exists_isRegularHexagon : ∃ H : Fin 6 → Plane, IsRegularHexagon H := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨H, -, -, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon 6 (by norm_num)
    (0 : Plane) (EuclideanSpace.single 0 1) one_pos (by simp)
  refine ⟨H, hconv, fun i ↦ ?_, hangle⟩
  rw [hside]
  push_cast
  rw [sin_pi_div_six]
  norm_num

/-- 三角形全体の集合 T：三角形を頂点の集合 X で表す。X は A，…，F のいずれかである相異なる
3 点からなり，その 3 点は同一直線上にない。 -/
def T (H : Fin 6 → Plane) : Set (Set Plane) :=
  {X | X ⊆ Set.range H ∧ X.encard = 3 ∧ ¬ Collinear ℝ X}

/-- B₀B₁B₂B₃ は四角形：どの 3 頂点も同一直線上になく（頂点は相異なり，隣り合う 2 辺は一直線に
ならない），向かい合う辺（B₀B₁ と B₂B₃，B₁B₂ と B₃B₀）は共有点をもたない。 -/
def IsQuadrilateral (B : Fin 4 → Plane) : Prop :=
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear ℝ {B i, B j, B k}) ∧
    Disjoint (segment ℝ (B 0) (B 1)) (segment ℝ (B 2) (B 3)) ∧
    Disjoint (segment ℝ (B 1) (B 2)) (segment ℝ (B 3) (B 0))

/-- 四角形 B₀B₁B₂B₃ の辺 BᵢBᵢ₊₁ 全体（添字は mod 4）。辺は両端の点の非順序対で表す。 -/
def sides (B : Fin 4 → Plane) : Set (Sym2 Plane) := Set.range fun i ↦ s(B i, B (i + 1))

/-- 辺（両端の点の非順序対）の長さ。 -/
noncomputable def length (e : Sym2 Plane) : ℝ := Sym2.lift ⟨dist, dist_comm⟩ e

/-- 四角形全体の集合：すべての頂点が A，…，F のいずれかである四角形 B₀B₁B₂B₃ の辺の集合全体。 -/
def quadrilaterals (H : Fin 6 → Plane) : Set (Set (Sym2 Plane)) :=
  {Y | ∃ B, IsQuadrilateral B ∧ Set.range B ⊆ Set.range H ∧ Y = sides B}

/-- Q₁：長さの等しい辺がちょうど 3 本ある四角形全体の集合。 -/
def Q₁ (H : Fin 6 → Plane) : Set (Set (Sym2 Plane)) :=
  {Y ∈ quadrilaterals H | ∃ ℓ, {e ∈ Y | length e = ℓ}.encard = 3}

/-- Q₂：長さの等しい辺が 2 本ずつ 2 組ある四角形全体の集合。 -/
def Q₂ (H : Fin 6 → Plane) : Set (Set (Sym2 Plane)) :=
  {Y ∈ quadrilaterals H | ∃ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ ∧
    {e ∈ Y | length e = ℓ₁}.encard = 2 ∧ {e ∈ Y | length e = ℓ₂}.encard = 2}

/-- 四角形 Y は三角形 X を含む：Y = B₀B₁B₂B₃ と頂点を並べたとき，X ⊆ {B₀, B₁, B₂, B₃}。 -/
def Contains (Y : Set (Sym2 Plane)) (X : Set Plane) : Prop :=
  ∃ B, Y = sides B ∧ X ⊆ Set.range B

/-- S₁(X)：Q₁ の要素で X を含むもの全体。 -/
def S₁ (H : Fin 6 → Plane) (X : Set Plane) : Set (Set (Sym2 Plane)) :=
  {Y | Y ∈ Q₁ H ∧ Contains Y X}

/-- S₂(X)：Q₂ の要素で X を含むもの全体。 -/
def S₂ (H : Fin 6 → Plane) (X : Set Plane) : Set (Set (Sym2 Plane)) :=
  {Y | Y ∈ Q₂ H ∧ Contains Y X}

/-- 三角形 X（頂点の集合）は正三角形：3 辺の長さが等しい。 -/
def IsEquilateral (X : Set Plane) : Prop :=
  ∃ a b c, X = {a, b, c} ∧ dist a b = dist b c ∧ dist b c = dist c a

/-- 三角形 X（頂点の集合）は二等辺三角形：ある 2 辺の長さが等しい。 -/
def IsIsosceles (X : Set Plane) : Prop :=
  ∃ a b c, X = {a, b, c} ∧ dist a b = dist a c

/-- 三角形 X（頂点の集合）は直角三角形：ある内角が直角。 -/
def IsRight (X : Set Plane) : Prop :=
  ∃ a b c, X = {a, b, c} ∧ ∠ b a c = π / 2

/-! ### 正六角形の頂点の表し方 -/

/-- 証明用：頂点 H k を O + (coefP k) P + (coefQ k) Q と表したときの P の係数。 -/
def coefP : Fin 6 → ℤ := ![0, 1, 1, 0, -1, -1]

/-- 証明用：頂点 H k を O + (coefP k) P + (coefQ k) Q と表したときの Q の係数。 -/
def coefQ : Fin 6 → ℤ := ![-1, -1, 0, 1, 1, 0]

/-- 証明用：中心 O と，長さ 1 でなす角が 60° の 2 つのベクトル P，Q を用いて，頂点が
H₀ = O - Q，H₁ = O + P - Q，H₂ = O + P，H₃ = O + Q，H₄ = O + Q - P，H₅ = O - P と表されること。 -/
def HexForm (H : Fin 6 → Plane) (O P Q : Plane) : Prop :=
  ‖P‖ = 1 ∧ ‖Q‖ = 1 ∧ inner ℝ P Q = 1 / 2 ∧
    ∀ k, H k = O + (coefP k : ℝ) • P + (coefQ k : ℝ) • Q

/-- 証明用：2 頂点 H a，H b の間の距離の 2 乗（整数）。 -/
def d2 (a b : Fin 6) : ℤ :=
  (coefP b - coefP a) ^ 2 + (coefP b - coefP a) * (coefQ b - coefQ a) + (coefQ b - coefQ a) ^ 2

/-- 証明用：3 頂点 H a，H b，H c の向き（P，Q の係数で計算した外積。0 なら 3 点は同一直線上）。 -/
def D (a b c : Fin 6) : ℤ :=
  (coefP b - coefP a) * (coefQ c - coefQ a) - (coefQ b - coefQ a) * (coefP c - coefP a)

/-- 証明用：線分 H_a H_b と線分 H_c H_d が交差する条件：H_c，H_d が直線 H_a H_b の反対側にあり，
H_a，H_b が直線 H_c H_d の反対側にある。 -/
def Crosses (a b c d : Fin 6) : Prop := D a b c * D a b d < 0 ∧ D c d a * D c d b < 0

instance (a b c d : Fin 6) : Decidable (Crosses a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 2 つの頂点の距離の 2 乗が 0 になるのは同じ頂点のときだけ（正六角形の頂点は相異なる）。 -/
theorem eq_of_d2_eq_zero : ∀ a b : Fin 6, d2 a b = 0 → a = b := by decide

/-- 相異なる 3 頂点の向きは 0 でない（正六角形のどの 3 頂点も同一直線上にない。受験で証明なしに
使う事実で，6³ 通りの総当たりで確かめる）。 -/
theorem D_ne_zero : ∀ a b c : Fin 6, a ≠ b → b ≠ c → a ≠ c → D a b c ≠ 0 := by decide

/-- 相異なる 4 頂点 a，b，c，d について，線分 ab と cd，bc と da がともに交差しなければ，
対角線 ac と bd は交差する（4 頂点からできる四角形は周の順に結んだものだけ，という受験で証明なしに
使う事実のもとになる正六角形の頂点の並び方。6⁴ 通りの総当たりで確かめる）。 -/
theorem crosses_of_not_crosses : ∀ a b c d : Fin 6, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    c ≠ d ∧ ¬ Crosses a b c d ∧ ¬ Crosses b c d a) → Crosses a c b d := by decide

/-- 交差の条件は線分の端点の入れかえによらない。 -/
theorem crosses_swap_left {a b c d : Fin 6} : Crosses b a c d ↔ Crosses a b c d := by
  unfold Crosses D
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- 交差の条件は線分の端点の入れかえによらない。 -/
theorem crosses_swap_right {a b c d : Fin 6} : Crosses a b d c ↔ Crosses a b c d := by
  unfold Crosses D
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- 交差の条件は 2 つの線分の入れかえによらない。 -/
theorem crosses_comm {a b c d : Fin 6} : Crosses c d a b ↔ Crosses a b c d := by
  unfold Crosses
  exact and_comm

/-- 線分が同じ端点 c を 2 つもつ組は交差しない。 -/
theorem not_crosses_self (a b c : Fin 6) : ¬ Crosses a b c c := by
  rintro ⟨h, -⟩
  nlinarith [sq_nonneg (D a b c)]

section HexForm

variable {H : Fin 6 → Plane} {O P Q : Plane}

/-- H_b - H_a = (coefP b - coefP a) P + (coefQ b - coefQ a) Q。 -/
theorem HexForm.sub_eq (h : HexForm H O P Q) (a b : Fin 6) :
    H b - H a = ((coefP b - coefP a : ℤ) : ℝ) • P + ((coefQ b - coefQ a : ℤ) : ℝ) • Q := by
  rw [h.2.2.2 a, h.2.2.2 b]
  push_cast
  module

/-- 2 頂点の距離の 2 乗は d2。 -/
theorem HexForm.dist_sq (h : HexForm H O P Q) (a b : Fin 6) : dist (H a) (H b) ^ 2 = d2 a b := by
  rw [dist_eq_norm', h.sub_eq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, h.1, h.2.1, h.2.2.1, d2, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs]
  push_cast
  ring

/-- 2 辺の長さが等しいことは，距離の 2 乗 d2 が等しいことと同値。 -/
theorem HexForm.dist_eq_dist_iff (h : HexForm H O P Q) (a b c d : Fin 6) :
    dist (H a) (H b) = dist (H c) (H d) ↔ d2 a b = d2 c d := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h.dist_sq, h.dist_sq, Int.cast_inj]

/-- 頂点は相異なる。 -/
theorem HexForm.injective (h : HexForm H O P Q) : Function.Injective H := by
  intro a b hab
  have := h.dist_sq a b
  rw [hab, dist_self] at this
  exact eq_of_d2_eq_zero a b (by exact_mod_cast this.symm)

/-- P，Q は 1 次独立：O + xP + yQ = O + x'P + y'Q ならば x = x'，y = y'。 -/
theorem HexForm.coef_eq (h : HexForm H O P Q) {x y x' y' : ℝ}
    (he : O + x • P + y • Q = O + x' • P + y' • Q) : x = x' ∧ y = y' := by
  have h0 : (x - x') • P + (y - y') • Q = 0 := by
    rw [sub_smul, sub_smul]
    linear_combination (norm := module) he
  have h1 := congrArg (fun z ↦ inner ℝ z P) h0
  have h2 := congrArg (fun z ↦ inner ℝ z Q) h0
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left,
    h.1, h.2.1, real_inner_comm P Q, h.2.2.1] at h1 h2
  constructor <;> linarith

/-- 線分 H_a H_b 上の点は O + (s coefP a + t coefP b) P + (s coefQ a + t coefQ b) Q
（s, t ≥ 0，s + t = 1）と表される点。 -/
theorem HexForm.mem_segment_iff (h : HexForm H O P Q) (a b : Fin 6) (z : Plane) :
    z ∈ segment ℝ (H a) (H b) ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      z = O + (s * coefP a + t * coefP b) • P + (s * coefQ a + t * coefQ b) • Q := by
  rw [h.2.2.2 a, h.2.2.2 b]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    linear_combination (norm := module) hst • O
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    linear_combination (norm := module) hst • O

/-- 相異なる 3 頂点は同一直線上にない。 -/
theorem HexForm.not_collinear (h : HexForm H O P Q) {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : ¬ Collinear ℝ {H a, H b, H c} := by
  intro hcol
  have hmem := hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp : H c ∈ _)
    (h.injective.ne hab)
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hmem
  rw [AffineMap.lineMap_apply_module, h.2.2.2 a, h.2.2.2 b, h.2.2.2 c] at hr
  have hr' : O + ((1 - r) * coefP a + r * coefP b) • P + ((1 - r) * coefQ a + r * coefQ b) • Q =
      O + (coefP c : ℝ) • P + (coefQ c : ℝ) • Q := by
    rw [← hr]
    module
  obtain ⟨hx, hy⟩ := h.coef_eq hr'
  apply D_ne_zero a b c hab hbc hac
  have : (D a b c : ℝ) = 0 := by
    simp only [D]
    push_cast
    rw [← hx, ← hy]
    ring
  exact_mod_cast this

end HexForm

/-! ### 線分の交わり -/

/-- 座標で，点 C，D が直線 AB の同じ側にある（外積 (B - A) × (C - A)，(B - A) × (D - A) の符号が
同じ）ならば，線分 AB と線分 CD は共有点をもたない。 -/
theorem no_common_of_mul_pos {xa ya xb yb xc yc xd yd s t s' t' : ℝ}
    (hpos : 0 < ((xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)) *
      ((xb - xa) * (yd - ya) - (yb - ya) * (xd - xa)))
    (hs' : 0 ≤ s') (ht' : 0 ≤ t') (hst : s + t = 1) (hst' : s' + t' = 1)
    (hx : s * xa + t * xb = s' * xc + t' * xd) (hy : s * ya + t * yb = s' * yc + t' * yd) :
    False := by
  set Dc := (xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)
  set Dd := (xb - xa) * (yd - ya) - (yb - ya) * (xd - xa)
  -- 共有点は直線 AB 上にあるので，外積は s' Dc + t' Dd = 0
  have key : s' * Dc + t' * Dd = 0 := by
    linear_combination (-(xb - xa)) * hy + (yb - ya) * hx +
      ((xb - xa) * ya - (yb - ya) * xa) * hst - ((xb - xa) * ya - (yb - ya) * xa) * hst'
  have hDc : Dc ≠ 0 := by rintro hc; rw [hc, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have h1 : s' * Dc ^ 2 + t' * (Dc * Dd) = 0 := by linear_combination Dc * key
  have h2 : 0 < Dc ^ 2 := by positivity
  have e1 : s' * Dc ^ 2 = 0 := by nlinarith [mul_nonneg hs' h2.le, mul_nonneg ht' hpos.le]
  have e2 : t' * (Dc * Dd) = 0 := by linarith
  have := (mul_eq_zero.1 e1).resolve_right h2.ne'
  have := (mul_eq_zero.1 e2).resolve_right hpos.ne'
  linarith

/-- 座標で，C，D が直線 AB の反対側にあり，A，B が直線 CD の反対側にあるならば，線分 AB と線分 CD は
共有点をもつ。 -/
theorem exists_common_of_mul_neg {xa ya xb yb xc yc xd yd : ℝ}
    (h₁ : ((xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)) *
      ((xb - xa) * (yd - ya) - (yb - ya) * (xd - xa)) < 0)
    (h₂ : ((xd - xc) * (ya - yc) - (yd - yc) * (xa - xc)) *
      ((xd - xc) * (yb - yc) - (yd - yc) * (xb - xc)) < 0) :
    ∃ s t s' t' : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ 0 ≤ s' ∧ 0 ≤ t' ∧ s' + t' = 1 ∧
      s * xa + t * xb = s' * xc + t' * xd ∧ s * ya + t * yb = s' * yc + t' * yd := by
  set Dc := (xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)
  set Dd := (xb - xa) * (yd - ya) - (yb - ya) * (xd - xa)
  set Da := (xd - xc) * (ya - yc) - (yd - yc) * (xa - xc)
  set Db := (xd - xc) * (yb - yc) - (yd - yc) * (xb - xc)
  -- 異符号の 2 数 u，v について，-v/(u - v)，u/(u - v) は 0 以上で和が 1
  have weights : ∀ u v : ℝ, u * v < 0 →
      0 ≤ -v / (u - v) ∧ 0 ≤ u / (u - v) ∧ -v / (u - v) + u / (u - v) = 1 ∧ u - v ≠ 0 := by
    intro u v huv
    have hne : u - v ≠ 0 := by
      intro h0; rw [sub_eq_zero] at h0; rw [h0] at huv; nlinarith [sq_nonneg v]
    refine ⟨?_, ?_, by field_simp; ring, hne⟩
    · rcases lt_or_gt_of_ne hne with h | h
      · exact div_nonneg_of_nonpos (by nlinarith) h.le
      · exact div_nonneg (by nlinarith) h.le
    · rcases lt_or_gt_of_ne hne with h | h
      · exact div_nonneg_of_nonpos (by nlinarith) h.le
      · exact div_nonneg (by nlinarith) h.le
  obtain ⟨hs, ht, hst, hab⟩ := weights Da Db h₂
  obtain ⟨hs', ht', hst', hcd⟩ := weights Dc Dd h₁
  refine ⟨-Db / (Da - Db), Da / (Da - Db), -Dd / (Dc - Dd), Dc / (Dc - Dd),
    hs, ht, hst, hs', ht', hst', ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

section HexForm

variable {H : Fin 6 → Plane} {O P Q : Plane}

/-- D a b c，D a b d が同符号なら，線分 H_a H_b と線分 H_c H_d は交わらない。 -/
theorem HexForm.disjoint_of_mul_pos (h : HexForm H O P Q) {a b c d : Fin 6}
    (hpos : 0 < D a b c * D a b d) :
    Disjoint (segment ℝ (H a) (H b)) (segment ℝ (H c) (H d)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨s, t, -, -, hst, rfl⟩ := (h.mem_segment_iff a b z).1 hz
  obtain ⟨s', t', hs', ht', hst', he⟩ := (h.mem_segment_iff c d _).1 hz'
  obtain ⟨hx, hy⟩ := h.coef_eq he
  have hpos' : (0 : ℝ) < D a b c * D a b d := by exact_mod_cast hpos
  simp only [D] at hpos'
  push_cast at hpos'
  exact no_common_of_mul_pos hpos' hs' ht' hst hst' hx hy

/-- 線分 H_a H_b と線分 H_c H_d が交差する（`Crosses`）ならば，共有点をもつ。 -/
theorem HexForm.not_disjoint_of_crosses (h : HexForm H O P Q) {a b c d : Fin 6}
    (hc : Crosses a b c d) : ¬ Disjoint (segment ℝ (H a) (H b)) (segment ℝ (H c) (H d)) := by
  obtain ⟨h₁, h₂⟩ := hc
  have h₁' : (D a b c * D a b d : ℝ) < 0 := by exact_mod_cast h₁
  have h₂' : (D c d a * D c d b : ℝ) < 0 := by exact_mod_cast h₂
  simp only [D] at h₁' h₂'
  push_cast at h₁' h₂'
  obtain ⟨s, t, s', t', hs, ht, hst, hs', ht', hst', hx, hy⟩ := exists_common_of_mul_neg h₁' h₂'
  rw [Set.not_disjoint_iff]
  refine ⟨O + (s * coefP a + t * coefP b) • P + (s * coefQ a + t * coefQ b) • Q,
    (h.mem_segment_iff a b _).2 ⟨s, t, hs, ht, hst, rfl⟩,
    (h.mem_segment_iff c d _).2 ⟨s', t', hs', ht', hst', by rw [hx, hy]⟩⟩

/-- 相異なる 4 頂点について，線分 H_a H_b と線分 H_c H_d が交差しない（`Crosses` でない）ならば，
共有点をもたない。 -/
theorem HexForm.disjoint_of_not_crosses (h : HexForm H O P Q) {a b c d : Fin 6} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hc : ¬ Crosses a b c d) : Disjoint (segment ℝ (H a) (H b)) (segment ℝ (H c) (H d)) := by
  have h₁ := D_ne_zero a b c hab hbc hac
  have h₂ := D_ne_zero a b d hab hbd had
  have h₃ := D_ne_zero c d a hcd had.symm hac.symm
  have h₄ := D_ne_zero c d b hcd hbd.symm hbc.symm
  simp only [Crosses, not_and_or, not_lt] at hc
  rcases hc with hc | hc
  · exact h.disjoint_of_mul_pos (lt_of_le_of_ne hc (mul_ne_zero h₁ h₂).symm)
  · exact (h.disjoint_of_mul_pos (lt_of_le_of_ne hc (mul_ne_zero h₃ h₄).symm)).symm

end HexForm

/-! ### 四角形 -/

/-- 証明用：添字の組 σ について，H σ₀ H σ₁ H σ₂ H σ₃ が四角形になる条件：添字が相異なり，
向かい合う辺（σ₀σ₁ と σ₂σ₃，σ₁σ₂ と σ₃σ₀）が交差しない。 -/
def Good (σ : Fin 4 → Fin 6) : Prop :=
  Function.Injective σ ∧ ¬ Crosses (σ 0) (σ 1) (σ 2) (σ 3) ∧ ¬ Crosses (σ 1) (σ 2) (σ 3) (σ 0)

instance : DecidablePred Good := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- 証明用：四角形 H σ₀ H σ₁ H σ₂ H σ₃ の辺の添字の組全体。 -/
def sidesIdx (σ : Fin 4 → Fin 6) : Set (Sym2 (Fin 6)) := Set.range fun i ↦ s(σ i, σ (i + 1))

/-- 証明用：添字の集合 S の要素を小さい順に並べたもの（S が 4 点なら，周の順に並べた四角形）。 -/
def ofFinset (S : Finset (Fin 6)) (i : Fin 4) : Fin 6 :=
  ((List.finRange 6).filter fun x ↦ decide (x ∈ S)).getD i 0

/-- 4 頂点を周の順（小さい順）に並べると四角形になり，その頂点の集合は S。 -/
theorem good_ofFinset : ∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
    Good (ofFinset S) ∧ Finset.univ.image (ofFinset S) = S := by decide

/-- Fin 4 の添字 i，k について，k が i，i + 1 と異なれば k = i + 2 または k = i + 3。 -/
theorem fin4_eq_of_ne : ∀ i k : Fin 4, k ≠ i → k ≠ i + 1 → k = i + 2 ∨ k = i + 3 := by decide

/-- Fin 4 の添字 i，j に対し，i，j のどちらとも異なる添字 k がある。 -/
theorem fin4_exists_ne : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j := by decide

/-- Fin 4 の相異なる添字 i，j について，j = i + 1，i = j + 1，j = i + 2 のいずれか。 -/
theorem fin4_cases : ∀ i j : Fin 4, i ≠ j → j = i + 1 ∨ i = j + 1 ∨ j = i + 2 := by decide

/-- 四角形の各辺 σᵢσᵢ₊₁ について，残りの 2 頂点を結ぶ線分 σᵢ₊₂σᵢ₊₃ と交差しない。 -/
theorem Good.not_crosses {σ : Fin 4 → Fin 6} (hσ : Good σ) (i : Fin 4) :
    ¬ Crosses (σ i) (σ (i + 1)) (σ (i + 2)) (σ (i + 3)) := by
  obtain ⟨-, h₀, h₁⟩ := hσ
  fin_cases i
  · exact h₀
  · exact h₁
  · exact fun hc ↦ h₀ (crosses_comm.1 hc)
  · exact fun hc ↦ h₁ (crosses_comm.1 hc)

/-- 四角形の辺 σᵢσᵢ₊₁ について，残りの頂点 c，d を結ぶ線分とは交差しない。 -/
theorem Good.not_crosses_of_mem {σ : Fin 4 → Fin 6} (hσ : Good σ) (i : Fin 4) {c d : Fin 6}
    (hc : c ∈ Set.range σ) (hd : d ∈ Set.range σ) (hci : c ≠ σ i) (hci' : c ≠ σ (i + 1))
    (hdi : d ≠ σ i) (hdi' : d ≠ σ (i + 1)) : ¬ Crosses (σ i) (σ (i + 1)) c d := by
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨l, rfl⟩ := hd
  have hk := fin4_eq_of_ne i k (fun h ↦ hci (h ▸ rfl)) (fun h ↦ hci' (h ▸ rfl))
  have hl := fin4_eq_of_ne i l (fun h ↦ hdi (h ▸ rfl)) (fun h ↦ hdi' (h ▸ rfl))
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
  · exact not_crosses_self _ _ _
  · exact hσ.not_crosses i
  · exact fun hc ↦ hσ.not_crosses i (crosses_swap_right.1 hc)
  · exact not_crosses_self _ _ _

/-- 四角形の対角線 σᵢσᵢ₊₂ は，もう一方の対角線 σᵢ₊₁σᵢ₊₃ と交差する。 -/
theorem Good.crosses_diag {σ : Fin 4 → Fin 6} (hσ : Good σ) (i : Fin 4) :
    Crosses (σ i) (σ (i + 2)) (σ (i + 1)) (σ (i + 3)) := by
  have h₁ := hσ.not_crosses (i + 1)
  have e₂ : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
  have e₃ : i + 1 + 2 = i + 3 := by fin_cases i <;> rfl
  have e₄ : i + 1 + 3 = i := by fin_cases i <;> rfl
  rw [e₂, e₃, e₄] at h₁
  have hinj := hσ.1
  refine crosses_of_not_crosses _ _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, hσ.not_crosses i, h₁⟩ <;>
    refine hinj.ne ?_ <;> fin_cases i <;> decide

/-- 四角形の辺の特徴づけ：s(x, y) が辺であることは，x，y が相異なる頂点で，残りの 2 頂点を結ぶ
線分と交差しないことと同値（4 頂点の集合だけで決まる）。 -/
theorem Good.mem_sidesIdx_iff {σ : Fin 4 → Fin 6} (hσ : Good σ) (x y : Fin 6) :
    s(x, y) ∈ sidesIdx σ ↔ x ∈ Set.range σ ∧ y ∈ Set.range σ ∧ x ≠ y ∧
      ∀ c ∈ Set.range σ, ∀ d ∈ Set.range σ, c ≠ x → c ≠ y → d ≠ x → d ≠ y →
        ¬ Crosses x y c d := by
  constructor
  · rintro ⟨i, hi⟩
    have hne : σ i ≠ σ (i + 1) := hσ.1.ne (by fin_cases i <;> decide)
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨i, rfl⟩, ⟨i + 1, rfl⟩, hne, fun c hc d hd h₁ h₂ h₃ h₄ ↦
        hσ.not_crosses_of_mem i hc hd h₁ h₂ h₃ h₄⟩
    · exact ⟨⟨i + 1, rfl⟩, ⟨i, rfl⟩, hne.symm, fun c hc d hd h₁ h₂ h₃ h₄ ↦
        fun hcr ↦ hσ.not_crosses_of_mem i hc hd h₂ h₁ h₄ h₃ (crosses_swap_left.1 hcr)⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hne, hcr⟩
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    rcases fin4_cases i j hij with rfl | rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, Sym2.eq_swap⟩
    · exfalso
      have hinj := hσ.1
      refine hcr (σ (i + 1)) ⟨_, rfl⟩ (σ (i + 3)) ⟨_, rfl⟩ ?_ ?_ ?_ ?_ (hσ.crosses_diag i) <;>
        refine hinj.ne ?_ <;> fin_cases i <;> decide

/-- 頂点の集合が同じ 2 つの四角形は，辺の集合も同じ（4 頂点からできる四角形はただ 1 つ）。 -/
theorem Good.sidesIdx_eq {σ τ : Fin 4 → Fin 6} (hσ : Good σ) (hτ : Good τ)
    (h : Set.range σ = Set.range τ) : sidesIdx σ = sidesIdx τ := by
  ext e
  induction e using Sym2.ind with
  | _ x y => rw [hσ.mem_sidesIdx_iff, hτ.mem_sidesIdx_iff, h]

/-- 頂点 B が A，…，F のいずれかなら，B の辺の集合は添字の辺の集合の H による像。 -/
theorem sides_comp (H : Fin 6 → Plane) (σ : Fin 4 → Fin 6) :
    sides (H ∘ σ) = Sym2.map H '' sidesIdx σ := by
  rw [sides, sidesIdx, ← Set.range_comp]
  rfl

/-- 四角形の頂点は，辺の端点全体。 -/
theorem mem_range_iff_exists_mem_sides (B : Fin 4 → Plane) (x : Plane) :
    x ∈ Set.range B ↔ ∃ e ∈ sides B, x ∈ e := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩
  · rintro ⟨e, ⟨i, rfl⟩, hx⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨i + 1, rfl⟩

/-- 辺の集合が同じ四角形は，頂点の集合も同じ。 -/
theorem range_eq_of_sides_eq {B B' : Fin 4 → Plane} (h : sides B = sides B') :
    Set.range B = Set.range B' := by
  ext x
  rw [mem_range_iff_exists_mem_sides, mem_range_iff_exists_mem_sides, h]

section HexForm

variable {H : Fin 6 → Plane} {O P Q : Plane}

/-- H σ₀ H σ₁ H σ₂ H σ₃ が四角形であることは `Good σ` と同値。 -/
theorem HexForm.isQuadrilateral_iff (h : HexForm H O P Q) (σ : Fin 4 → Fin 6) :
    IsQuadrilateral (H ∘ σ) ↔ Good σ := by
  constructor
  · rintro ⟨hcol, h₁, h₂⟩
    have hinj : Function.Injective σ := by
      intro i j hij
      by_contra hne
      obtain ⟨k, hki, hkj⟩ := fin4_exists_ne i j
      apply hcol i j k hne (Ne.symm hkj) (Ne.symm hki)
      simp only [Function.comp_apply, hij, Set.insert_eq_of_mem (Set.mem_insert _ _)]
      exact collinear_pair ℝ _ _
    exact ⟨hinj, fun hc ↦ h.not_disjoint_of_crosses hc h₁, fun hc ↦ h.not_disjoint_of_crosses hc h₂⟩
  · rintro ⟨hinj, h₁, h₂⟩
    refine ⟨fun i j k hij hjk hik ↦ h.not_collinear (hinj.ne hij) (hinj.ne hjk) (hinj.ne hik),
      ?_, ?_⟩ <;>
      refine h.disjoint_of_not_crosses ?_ ?_ ?_ ?_ ?_ ?_ ‹_› <;> exact hinj.ne (by decide)

/-- 四角形全体は，4 頂点の集合 S ごとに，S を周の順に並べた四角形の辺の集合全体。 -/
theorem HexForm.quadrilaterals_eq (h : HexForm H O P Q) :
    quadrilaterals H = (fun S ↦ sides (H ∘ ofFinset S)) ''
      ↑((Finset.univ : Finset (Fin 6)).powersetCard 4) := by
  ext Y
  constructor
  · rintro ⟨B, hB, hrange, rfl⟩
    have hex : ∀ i, ∃ k, H k = B i := fun i ↦ hrange ⟨i, rfl⟩
    choose σ hσ using hex
    have hB' : B = H ∘ σ := funext fun i ↦ (hσ i).symm
    subst hB'
    have hgood := (h.isQuadrilateral_iff σ).1 hB
    set S := Finset.univ.image σ with hS
    have hS4 : S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4 := by
      rw [Finset.mem_powersetCard, Finset.card_image_of_injective _ hgood.1]
      exact ⟨Finset.subset_univ _, rfl⟩
    obtain ⟨hgood', himage⟩ := good_ofFinset S hS4
    refine ⟨S, hS4, ?_⟩
    have hr : Set.range (ofFinset S) = Set.range σ := by
      rw [← Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
        ← Finset.coe_image, himage]
    simp only
    rw [sides_comp, sides_comp, hgood'.sidesIdx_eq hgood hr]
  · rintro ⟨S, hS, rfl⟩
    exact ⟨H ∘ ofFinset S, (h.isQuadrilateral_iff _).2 (good_ofFinset S hS).1,
      Set.range_comp_subset_range _ _, rfl⟩

end HexForm

/-! ### 数え上げ -/

/-- 証明用：S を周の順に並べた四角形の i 番目の辺の長さの 2 乗。 -/
def sideD2 (S : Finset (Fin 6)) (i : Fin 4) : ℤ := d2 (ofFinset S i) (ofFinset S (i + 1))

/-- 証明用：S を周の順に並べた四角形で，i 番目の辺と長さの等しい辺の本数。 -/
def sameCount (S : Finset (Fin 6)) (i : Fin 4) : ℕ :=
  (Finset.univ.filter fun j ↦ sideD2 S j = sideD2 S i).card

/-- 証明用：S を周の順に並べた四角形は，長さの等しい辺がちょうど 3 本ある。 -/
def IsQ1 (S : Finset (Fin 6)) : Prop := ∃ i, sameCount S i = 3

/-- 証明用：S を周の順に並べた四角形は，長さの等しい辺が 2 本ずつ 2 組ある。 -/
def IsQ2 (S : Finset (Fin 6)) : Prop :=
  ∃ i j, sideD2 S i ≠ sideD2 S j ∧ sameCount S i = 2 ∧ sameCount S j = 2

instance : DecidablePred IsQ1 := fun _ ↦ inferInstanceAs (Decidable (∃ _, _))

instance : DecidablePred IsQ2 := fun _ ↦ inferInstanceAs (Decidable (∃ _, _))

/-- 4 頂点を周の順に並べた四角形の頂点の集合は S。 -/
theorem range_ofFinset {S : Finset (Fin 6)}
    (hS : S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4) :
    Set.range (ofFinset S) = ↑S := by
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, (good_ofFinset S hS).2]

/-- Fin 4 の添字で i = j + 1 かつ i + 1 = j となることはない。 -/
theorem fin4_not_swap : ∀ i j : Fin 4, i = j + 1 → i + 1 = j → False := by decide

/-- 頂点が相異なる四角形 B について，長さ ℓ の辺の本数は，dist(Bᵢ, Bᵢ₊₁) = ℓ となる i の個数。 -/
theorem encard_sides_length_eq {B : Fin 4 → Plane} (hB : Function.Injective B) (ℓ : ℝ) :
    {e ∈ sides B | length e = ℓ}.encard =
      (Finset.univ.filter fun i ↦ dist (B i) (B (i + 1)) = ℓ).card := by
  have hinj : Function.Injective fun i ↦ s(B i, B (i + 1)) := by
    intro i j hij
    rcases Sym2.eq_iff.1 hij with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · exact hB h₁
    · exact (fin4_not_swap i j (hB h₁) (hB h₂)).elim
  have : {e ∈ sides B | length e = ℓ} = (fun i ↦ s(B i, B (i + 1))) ''
      ↑(Finset.univ.filter fun i ↦ dist (B i) (B (i + 1)) = ℓ) := by
    ext e
    constructor
    · rintro ⟨⟨i, rfl⟩, hl⟩
      exact ⟨i, by simpa [length] using hl, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, by simpa [length] using hi⟩
  rw [this, hinj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]

/-- 長さ ℓ の辺があれば，ℓ はある辺 BᵢBᵢ₊₁ の長さ。 -/
theorem exists_dist_eq_of_encard_ne_zero {B : Fin 4 → Plane} {ℓ : ℝ}
    (h : {e ∈ sides B | length e = ℓ}.encard ≠ 0) : ∃ i, dist (B i) (B (i + 1)) = ℓ := by
  obtain ⟨e, ⟨i, rfl⟩, hl⟩ := Set.nonempty_of_encard_ne_zero h
  exact ⟨i, by simpa [length] using hl⟩

/-- 3 点の集合 U を含む 4 点の集合は，U に U 以外の 1 点 v を加えたもの。 -/
theorem card_filter_superset {U : Finset (Fin 6)} (hU : U.card = 3)
    (p : Finset (Fin 6) → Prop) [DecidablePred p] :
    (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter fun S ↦ p S ∧ U ⊆ S).card =
      ((Finset.univ \ U).filter fun v ↦ p (insert v U)).card := by
  have : (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter fun S ↦ p S ∧ U ⊆ S) =
      ((Finset.univ \ U).filter fun v ↦ p (insert v U)).image (insert · U) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.subset_univ]
    constructor
    · rintro ⟨hS, hp, hUS⟩
      have hcard : (S \ U).card = 1 := by rw [Finset.card_sdiff_of_subset hUS, hS, hU]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
      have hvS : v ∈ S \ U := hv ▸ Finset.mem_singleton_self v
      have hSeq : insert v U = S := by
        rw [Finset.insert_eq, ← hv, Finset.sdiff_union_of_subset hUS]
      exact ⟨v, ⟨(Finset.mem_sdiff.1 hvS).2, hSeq ▸ hp⟩, hSeq⟩
    · rintro ⟨v, ⟨hv, hp⟩, rfl⟩
      exact ⟨by rw [Finset.card_insert_of_notMem hv, hU], hp, Finset.subset_insert _ _⟩
  rw [this, Finset.card_image_of_injOn]
  intro v hv w hw hvw
  simp only [Finset.coe_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    at hv hw
  have hvw' : insert v U = insert w U := hvw
  have : v ∈ insert w U := hvw' ▸ Finset.mem_insert_self v U
  rcases Finset.mem_insert.1 this with h | h
  · exact h
  · exact absurd h hv.1

/-- 3 点の集合 {a, b, c} の要素数が 3 なら，a，b，c は相異なる。 -/
theorem ne_of_card_eq_three {a b c : Fin 6} (h : ({a, b, c} : Finset (Fin 6)).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      Finset.insert_eq_of_mem] at h <;>
    exact absurd h (Finset.card_le_two.trans_lt (by norm_num)).ne

/-- 証明用：添字の集合 U の三角形は二等辺三角形（ある頂点から他の 2 頂点までの距離が等しい）。 -/
def IsoIdx (U : Finset (Fin 6)) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d2 a b = d2 a c

/-- 証明用：添字の集合 U の三角形は正三角形（3 辺の長さが等しい）。 -/
def EquIdx (U : Finset (Fin 6)) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d2 a b = d2 b c ∧ d2 b c = d2 c a

/-- 証明用：添字の集合 U の三角形は直角三角形（三平方の定理が成り立つ）。 -/
def RightIdx (U : Finset (Fin 6)) : Prop :=
  ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d2 b c = d2 b a + d2 c a

instance : DecidablePred IsoIdx := fun _ ↦ by unfold IsoIdx; infer_instance

instance : DecidablePred EquIdx := fun _ ↦ by unfold EquIdx; infer_instance

instance : DecidablePred RightIdx := fun _ ↦ by unfold RightIdx; infer_instance

/-- 4 頂点の集合 15 個のうち，Q₁ に属する四角形になるのは 6 個，Q₂ に属する四角形になるのは 9 個。 -/
theorem card_isQ1_isQ2 :
    (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter IsQ1).card = 6 ∧
      (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter IsQ2).card = 9 := by
  decide

/-- 20 個の三角形それぞれについて，種類（正三角形でない二等辺三角形，直角三角形，正三角形）と，
残りの 1 頂点 v を加えた四角形のうち Q₁，Q₂ に属するものの個数。 -/
theorem triangle_table : ∀ U ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
    ((IsoIdx U ∧ ¬ EquIdx U) ∨ RightIdx U ∨ EquIdx U) ∧
      (IsoIdx U ∧ ¬ EquIdx U →
        ((Finset.univ \ U).filter fun v ↦ IsQ1 (insert v U)).card = 2 ∧
          ((Finset.univ \ U).filter fun v ↦ IsQ2 (insert v U)).card = 1) ∧
      (RightIdx U →
        ((Finset.univ \ U).filter fun v ↦ IsQ1 (insert v U)).card = 1 ∧
          ((Finset.univ \ U).filter fun v ↦ IsQ2 (insert v U)).card = 2) ∧
      (EquIdx U →
        ((Finset.univ \ U).filter fun v ↦ IsQ1 (insert v U)).card = 0 ∧
          ((Finset.univ \ U).filter fun v ↦ IsQ2 (insert v U)).card = 3) := by
  decide

section HexForm

variable {H : Fin 6 → Plane} {O P Q : Plane}

/-- 4 頂点の集合 S ごとの四角形の辺の集合は，S によって異なる。 -/
theorem HexForm.injOn_sides (h : HexForm H O P Q) :
    Set.InjOn (fun S ↦ sides (H ∘ ofFinset S))
      ↑((Finset.univ : Finset (Fin 6)).powersetCard 4) := by
  intro S hS S' hS' he
  have hr := range_eq_of_sides_eq he
  rw [Set.range_comp, Set.range_comp, range_ofFinset hS, range_ofFinset hS'] at hr
  exact Finset.coe_injective ((Set.image_injective.2 h.injective) hr)

/-- S を周の順に並べた四角形で，i 番目の辺と長さの等しい辺の本数は `sameCount S i`。 -/
theorem HexForm.encard_length_eq (h : HexForm H O P Q) {S : Finset (Fin 6)}
    (hS : S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4) (i : Fin 4) :
    {e ∈ sides (H ∘ ofFinset S) |
      length e = dist (H (ofFinset S i)) (H (ofFinset S (i + 1)))}.encard = sameCount S i := by
  rw [encard_sides_length_eq (h.injective.comp (good_ofFinset S hS).1.1), sameCount]
  congr 2
  ext j
  simp only [Function.comp_apply, h.dist_eq_dist_iff, sideD2]
  exact Iff.rfl

/-- S を周の順に並べた四角形が Q₁ の条件（長さの等しい辺がちょうど 3 本）を満たすことは
`IsQ1 S` と同値。 -/
theorem HexForm.q1_iff (h : HexForm H O P Q) {S : Finset (Fin 6)}
    (hS : S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4) :
    (∃ ℓ, {e ∈ sides (H ∘ ofFinset S) | length e = ℓ}.encard = 3) ↔ IsQ1 S := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨i, rfl⟩ := exists_dist_eq_of_encard_ne_zero (by rw [hℓ]; norm_num)
    rw [Function.comp_apply, Function.comp_apply, h.encard_length_eq hS i] at hℓ
    exact ⟨i, by exact_mod_cast hℓ⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, by rw [h.encard_length_eq hS i, hi]; rfl⟩

/-- S を周の順に並べた四角形が Q₂ の条件（長さの等しい辺が 2 本ずつ 2 組）を満たすことは
`IsQ2 S` と同値。 -/
theorem HexForm.q2_iff (h : HexForm H O P Q) {S : Finset (Fin 6)}
    (hS : S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4) :
    (∃ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ ∧ {e ∈ sides (H ∘ ofFinset S) | length e = ℓ₁}.encard = 2 ∧
      {e ∈ sides (H ∘ ofFinset S) | length e = ℓ₂}.encard = 2) ↔ IsQ2 S := by
  constructor
  · rintro ⟨ℓ₁, ℓ₂, hne, h₁, h₂⟩
    obtain ⟨i, rfl⟩ := exists_dist_eq_of_encard_ne_zero (by rw [h₁]; norm_num)
    obtain ⟨j, rfl⟩ := exists_dist_eq_of_encard_ne_zero (by rw [h₂]; norm_num)
    simp only [Function.comp_apply] at hne h₁ h₂
    rw [h.encard_length_eq hS i] at h₁
    rw [h.encard_length_eq hS j] at h₂
    exact ⟨i, j, fun he ↦ hne ((h.dist_eq_dist_iff _ _ _ _).2 he), by exact_mod_cast h₁,
      by exact_mod_cast h₂⟩
  · rintro ⟨i, j, hne, hi, hj⟩
    exact ⟨_, _, fun he ↦ hne ((h.dist_eq_dist_iff _ _ _ _).1 he),
      by rw [h.encard_length_eq hS i, hi]; rfl, by rw [h.encard_length_eq hS j, hj]; rfl⟩

/-- Q₁ は，`IsQ1` を満たす 4 頂点の集合 S を周の順に並べた四角形の辺の集合全体。 -/
theorem HexForm.Q₁_eq (h : HexForm H O P Q) :
    Q₁ H = (fun S ↦ sides (H ∘ ofFinset S)) ''
      ↑(((Finset.univ : Finset (Fin 6)).powersetCard 4).filter IsQ1) := by
  ext Y
  simp only [Q₁, h.quadrilaterals_eq, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, hc⟩
    exact ⟨S, ⟨hS, (h.q1_iff hS).1 hc⟩, rfl⟩
  · rintro ⟨S, ⟨hS, hc⟩, rfl⟩
    exact ⟨⟨S, hS, rfl⟩, (h.q1_iff hS).2 hc⟩

/-- Q₂ は，`IsQ2` を満たす 4 頂点の集合 S を周の順に並べた四角形の辺の集合全体。 -/
theorem HexForm.Q₂_eq (h : HexForm H O P Q) :
    Q₂ H = (fun S ↦ sides (H ∘ ofFinset S)) ''
      ↑(((Finset.univ : Finset (Fin 6)).powersetCard 4).filter IsQ2) := by
  ext Y
  simp only [Q₂, h.quadrilaterals_eq, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, hc⟩
    exact ⟨S, ⟨hS, (h.q2_iff hS).1 hc⟩, rfl⟩
  · rintro ⟨S, ⟨hS, hc⟩, rfl⟩
    exact ⟨⟨S, hS, rfl⟩, (h.q2_iff hS).2 hc⟩

/-- 三角形全体 T は，3 頂点の集合 U ごとの {H a | a ∈ U} 全体。 -/
theorem HexForm.T_eq (h : HexForm H O P Q) :
    T H = (fun U : Finset (Fin 6) ↦ H '' ↑U) ''
      ↑((Finset.univ : Finset (Fin 6)).powersetCard 3) := by
  classical
  ext X
  constructor
  · rintro ⟨hsub, hcard, -⟩
    refine ⟨Finset.univ.filter fun k ↦ H k ∈ X, ?_, ?_⟩
    · have hX : H '' ↑(Finset.univ.filter fun k ↦ H k ∈ X) = X := by
        ext x
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact hk
        · intro hx
          obtain ⟨k, rfl⟩ := hsub hx
          exact ⟨k, hx, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [← hX, h.injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard] at hcard
      exact_mod_cast hcard
    · ext x
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hx
        obtain ⟨k, rfl⟩ := hsub hx
        exact ⟨k, hx, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hU
    refine ⟨Set.image_subset_range _ _, ?_, ?_⟩
    · rw [h.injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard, hU.2]
      rfl
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hU.2
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      exact h.not_collinear hab hbc hac

/-- 3 頂点の集合 U の三角形 {H a | a ∈ U} を，3 つの頂点を並べて {p, q, r} と書くことは，
U の相異なる 3 要素 a，b，c をとって p = H a，q = H b，r = H c とすることと同じ。 -/
theorem HexForm.exists_triple_iff (h : HexForm H O P Q) {U : Finset (Fin 6)} (hU : U.card = 3)
    (R : Plane → Plane → Plane → Prop) :
    (∃ p q r, H '' ↑U = {p, q, r} ∧ R p q r) ↔
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ R (H a) (H b) (H c) := by
  constructor
  · rintro ⟨p, q, r, hX, hR⟩
    have hp : p ∈ H '' ↑U := hX ▸ by simp
    have hq : q ∈ H '' ↑U := hX ▸ by simp
    have hr : r ∈ H '' ↑U := hX ▸ by simp
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    obtain ⟨c, hc, rfl⟩ := hr
    have hUeq : U = {a, b, c} := by
      apply Finset.coe_injective
      apply Set.image_injective.2 h.injective
      rw [hX]
      simp [Set.image_insert_eq]
    obtain ⟨hab, hac, hbc⟩ := ne_of_card_eq_three (hUeq ▸ hU)
    exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hR⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hR⟩
    have hUeq : {a, b, c} = U := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [hU, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
    refine ⟨H a, H b, H c, ?_, hR⟩
    rw [← hUeq]
    simp [Set.image_insert_eq]

/-- 三角形 {H a | a ∈ U} が二等辺三角形であることは `IsoIdx U` と同値。 -/
theorem HexForm.isIsosceles_iff (h : HexForm H O P Q) {U : Finset (Fin 6)} (hU : U.card = 3) :
    IsIsosceles (H '' ↑U) ↔ IsoIdx U := by
  unfold IsIsosceles IsoIdx
  rw [h.exists_triple_iff hU fun p q r ↦ dist p q = dist p r]
  simp only [h.dist_eq_dist_iff]

/-- 三角形 {H a | a ∈ U} が正三角形であることは `EquIdx U` と同値。 -/
theorem HexForm.isEquilateral_iff (h : HexForm H O P Q) {U : Finset (Fin 6)} (hU : U.card = 3) :
    IsEquilateral (H '' ↑U) ↔ EquIdx U := by
  unfold IsEquilateral EquIdx
  rw [h.exists_triple_iff hU fun p q r ↦ dist p q = dist q r ∧ dist q r = dist r p]
  simp only [h.dist_eq_dist_iff]

/-- 三角形 {H a | a ∈ U} が直角三角形であることは `RightIdx U` と同値（三平方の定理）。 -/
theorem HexForm.isRight_iff (h : HexForm H O P Q) {U : Finset (Fin 6)} (hU : U.card = 3) :
    IsRight (H '' ↑U) ↔ RightIdx U := by
  unfold IsRight RightIdx
  rw [h.exists_triple_iff hU fun p q r ↦ ∠ q p r = π / 2]
  simp only [← EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two,
    ← sq, h.dist_sq]
  norm_cast

/-- 四角形 S（4 頂点を周の順に並べたもの）が三角形 {H a | a ∈ U} を含むことは U ⊆ S と同値。 -/
theorem HexForm.contains_iff (h : HexForm H O P Q) {S U : Finset (Fin 6)}
    (hS : S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4) :
    Contains (sides (H ∘ ofFinset S)) (H '' ↑U) ↔ U ⊆ S := by
  constructor
  · rintro ⟨B, hB, hsub⟩
    rw [← range_eq_of_sides_eq hB, Set.range_comp, range_ofFinset hS,
      Set.image_subset_image_iff h.injective] at hsub
    exact_mod_cast hsub
  · intro hUS
    refine ⟨H ∘ ofFinset S, rfl, ?_⟩
    rw [Set.range_comp, range_ofFinset hS]
    exact Set.image_mono (by exact_mod_cast hUS)

/-- S₁(X) の要素の個数は，X の 3 頂点に残りの 1 頂点 v を加えた四角形で Q₁ に属するものの個数。 -/
theorem HexForm.encard_S₁ (h : HexForm H O P Q) {U : Finset (Fin 6)} (hU : U.card = 3) :
    (S₁ H (H '' ↑U)).encard = ((Finset.univ \ U).filter fun v ↦ IsQ1 (insert v U)).card := by
  have : S₁ H (H '' ↑U) = (fun S ↦ sides (H ∘ ofFinset S)) ''
      ↑(((Finset.univ : Finset (Fin 6)).powersetCard 4).filter fun S ↦ IsQ1 S ∧ U ⊆ S) := by
    ext Y
    simp only [S₁, h.Q₁_eq, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨⟨S, ⟨hS, hq⟩, rfl⟩, hc⟩
      exact ⟨S, ⟨hS, hq, (h.contains_iff hS).1 hc⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hq, hc⟩, rfl⟩
      exact ⟨⟨S, ⟨hS, hq⟩, rfl⟩, (h.contains_iff hS).2 hc⟩
  rw [this, (h.injOn_sides.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))).encard_image,
    Set.encard_coe_eq_coe_finsetCard,
    card_filter_superset hU]

/-- S₂(X) の要素の個数は，X の 3 頂点に残りの 1 頂点 v を加えた四角形で Q₂ に属するものの個数。 -/
theorem HexForm.encard_S₂ (h : HexForm H O P Q) {U : Finset (Fin 6)} (hU : U.card = 3) :
    (S₂ H (H '' ↑U)).encard = ((Finset.univ \ U).filter fun v ↦ IsQ2 (insert v U)).card := by
  have : S₂ H (H '' ↑U) = (fun S ↦ sides (H ∘ ofFinset S)) ''
      ↑(((Finset.univ : Finset (Fin 6)).powersetCard 4).filter fun S ↦ IsQ2 S ∧ U ⊆ S) := by
    ext Y
    simp only [S₂, h.Q₂_eq, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨⟨S, ⟨hS, hq⟩, rfl⟩, hc⟩
      exact ⟨S, ⟨hS, hq, (h.contains_iff hS).1 hc⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hq, hc⟩, rfl⟩
      exact ⟨⟨S, ⟨hS, hq⟩, rfl⟩, (h.contains_iff hS).2 hc⟩
  rw [this, (h.injOn_sides.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))).encard_image,
    Set.encard_coe_eq_coe_finsetCard,
    card_filter_superset hU]

end HexForm

/-! ### 正六角形の形 -/

/-- 証明用：平面のベクトル x，y の外積 x₀y₁ - x₁y₀。 -/
def cross (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- 内積の成分表示。 -/
theorem inner_eq_coord (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

/-- 長さの 2 乗の成分表示。 -/
theorem norm_sq_eq_coord (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

/-- x ≠ 0 で外積 x × y が 0 ならば，y は x の実数倍。 -/
theorem exists_smul_of_cross_eq_zero {x y : Plane} (hx : x ≠ 0) (h : cross x y = 0) :
    ∃ r : ℝ, y = r • x := by
  unfold cross at h
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      ext i
      fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / x 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      have : x 1 * y 0 = 0 := by rw [h0] at h; linarith
      rw [(mul_eq_zero.1 this).resolve_left h1, h0, mul_zero]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨y 0 / x 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith

/-- 直線 pq 上の点 p₂ について，(q - p) × (y - p₂) = (q - p) × (y - p)。 -/
theorem cross_sub_of_mem {p q p₂ : Plane} (h : p₂ ∈ line[ℝ, p, q]) (y : Plane) :
    cross (q - p) (y - p₂) = cross (q - p) (y - p) := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  rw [AffineMap.lineMap_apply_module']
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- 直線 pq 上にない点 x について，外積 (q - p) × (x - p) は 0 でない。 -/
theorem cross_ne_zero_of_notMem {p q x : Plane} (hpq : p ≠ q) (hx : x ∉ line[ℝ, p, q]) :
    cross (q - p) (x - p) ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := exists_smul_of_cross_eq_zero (sub_ne_zero.2 hpq.symm) h0
  apply hx
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  exact ⟨r, by rw [AffineMap.lineMap_apply_module', ← hr, sub_add_cancel]⟩

/-- 直線 pq に関して x，y が同じ側にあれば，外積 (q - p) × (x - p) と (q - p) × (y - p) は
同符号。 -/
theorem cross_mul_pos_of_sSameSide {p q x y : Plane} (hpq : p ≠ q)
    (h : line[ℝ, p, q].SSameSide x y) : 0 < cross (q - p) (x - p) * cross (q - p) (y - p) := by
  have hx := cross_ne_zero_of_notMem hpq h.2.1
  have hy := cross_ne_zero_of_notMem hpq h.2.2
  rcases (AffineSubspace.wSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ p q)).1 h.1 with
    hx' | ⟨p₂, hp₂, hray⟩
  · exact absurd hx' h.2.1
  rw [vsub_eq_sub, vsub_eq_sub] at hray
  rw [← cross_sub_of_mem hp₂ y] at hy ⊢
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩
  · exact absurd (by rw [h0]; simp [cross]) hx
  · exact absurd (by rw [h0]; simp [cross]) hy
  · have hc : r₁ * cross (q - p) (x - p) = r₂ * cross (q - p) (y - p₂) := by
      have e₀ := congrArg (· 0) hr
      have e₁ := congrArg (· 1) hr
      simp only [PiLp.smul_apply, smul_eq_mul] at e₀ e₁
      simp only [cross]
      linear_combination (q - p) 0 * e₁ - (q - p) 1 * e₀
    have : 0 < r₁ * (cross (q - p) (x - p) * cross (q - p) (y - p₂)) := by
      rw [← mul_assoc, hc, mul_assoc, ← sq]
      exact mul_pos hr₂ (by positivity)
    exact pos_of_mul_pos_right this hr₁.le

/-- a² = b²，ab > 0 ならば a = b。 -/
theorem eq_of_sq_eq_of_mul_pos {a b : ℝ} (h₁ : a ^ 2 = b ^ 2) (h₂ : 0 < a * b) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h₁ with h | h
  · exact h
  · subst h
    nlinarith [sq_nonneg b]

/-- 正六角形の形：中心 O と，長さ 1 でなす角が 60° の 2 つのベクトル P，Q を用いて，頂点は
H₀ = O - Q，H₁ = O + P - Q，H₂ = O + P，H₃ = O + Q，H₄ = O + Q - P，H₅ = O - P と表される
（正六角形は中心のまわりの 6 個の正三角形に分かれる）。 -/
theorem exists_hexForm {H : Fin 6 → Plane} (hH : IsRegularHexagon H) :
    ∃ O P Q, HexForm H O P Q := by
  obtain ⟨hconv, hside, hang⟩ := hH
  -- 辺のベクトル vᵢ = Hᵢ₊₁ - Hᵢ（長さ 1）
  set v : Fin 6 → Plane := fun i ↦ H (i + 1) - H i with hv
  have hv1 : ∀ i, ‖v i‖ = 1 := fun i ↦ by rw [hv, ← dist_eq_norm', hside]
  have hN : ∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1 := fun i ↦ by rw [← norm_sq_eq_coord, hv1, one_pow]
  have hprev : ∀ i, H (i - 1) - H i = -v (i - 1) := fun i ↦ by simp [hv]
  -- 内角が等しいので，隣り合う辺のベクトルの内積 g は一定
  have hcos : ∀ i, Real.cos (∠ (H (i - 1)) (H i) (H (i + 1))) = -inner ℝ (v (i - 1)) (v i) := by
    intro i
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      hprev, norm_neg, hv1, show H (i + 1) - H i = v i from rfl, hv1, inner_neg_left]
    ring
  set g := inner ℝ (v 0) (v 1) with hg
  have hinner : ∀ i, inner ℝ (v (i - 1)) (v i) = g := by
    intro i
    have := congrArg Real.cos (hang i 1)
    rw [hcos, hcos] at this
    simpa using this
  -- へこみがないので，隣り合う辺のベクトルの外積 κᵢ はすべて同符号
  set κ : Fin 6 → ℝ := fun i ↦ cross (v (i - 1)) (v i) with hκ
  have hκpos : ∀ i, 0 < κ i * κ (i + 1) := by
    intro i
    have hne : H i ≠ H (i + 1) := by
      intro he
      have := hv1 i
      simp only [hv] at this
      rw [he, sub_self, norm_zero] at this
      exact zero_ne_one this
    have hs := hconv i (i - 1) (i + 2) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have := cross_mul_pos_of_sSameSide hne hs
    have e₂ : H (i + 2) - H i = v i + v (i + 1) := by
      have : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
      simp only [hv, this]
      abel
    rw [hprev, e₂, show H (i + 1) - H i = v i from rfl] at this
    convert this using 2 <;> simp only [hκ, cross, add_sub_cancel_right, PiLp.neg_apply,
      PiLp.add_apply] <;> ring
  -- κᵢ² + g² = 1 で同符号なので，κᵢ はすべて等しい
  have hsq : ∀ i, κ i ^ 2 = 1 - g ^ 2 := by
    intro i
    rw [← hinner i, inner_eq_coord]
    simp only [hκ, cross]
    linear_combination (v i 0 ^ 2 + v i 1 ^ 2) * hN (i - 1) + hN i
  have hstep : ∀ i, κ (i + 1) = κ i := fun i ↦
    (eq_of_sq_eq_of_mul_pos (by rw [hsq, hsq]) (hκpos i)).symm
  set k := κ 0 with hk
  have hconst : ∀ i, κ i = k := by
    intro i
    fin_cases i
    · rfl
    · exact (hstep 0).trans rfl
    · exact (hstep 1).trans (hstep 0)
    · exact (hstep 2).trans ((hstep 1).trans (hstep 0))
    · exact (hstep 3).trans ((hstep 2).trans ((hstep 1).trans (hstep 0)))
    · exact (hstep 4).trans ((hstep 3).trans ((hstep 2).trans ((hstep 1).trans (hstep 0))))
  have hk0 : k ≠ 0 := by
    intro h0
    have := hκpos 0
    rw [hconst, hconst, h0, mul_zero] at this
    exact lt_irrefl 0 this
  -- 複素数で表すと，vᵢ = z vᵢ₋₁（z = g + κ i）
  set w : Fin 6 → ℂ := fun i ↦ ⟨v i 0, v i 1⟩ with hw
  set z : ℂ := ⟨g, k⟩ with hz
  have hrot : ∀ i, w i = z * w (i - 1) := by
    intro i
    have hI := hinner i
    have hC := hconst i
    rw [inner_eq_coord] at hI
    simp only [hκ, cross] at hC
    apply Complex.ext <;> simp only [hw, hz, Complex.mul_re, Complex.mul_im]
    · linear_combination (-(v i 0)) * hN (i - 1) + v (i - 1) 0 * hI - v (i - 1) 1 * hC
    · linear_combination (-(v i 1)) * hN (i - 1) + v (i - 1) 1 * hI + v (i - 1) 0 * hC
  have hw1 : w 1 = z * w 0 := hrot 1
  have hw2 : w 2 = z * w 1 := hrot 2
  have hw3 : w 3 = z * w 2 := hrot 3
  have hw4 : w 4 = z * w 3 := hrot 4
  have hw5 : w 5 = z * w 4 := hrot 5
  -- 辺のベクトルの和は 0
  have hsumv : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0 := by
    simp only [hv]
    simp
  have hsum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 0 := by
    have e₀ := congrArg (· 0) hsumv
    have e₁ := congrArg (· 1) hsumv
    simp only [PiLp.add_apply, PiLp.zero_apply] at e₀ e₁
    apply Complex.ext <;> simp [hw, e₀, e₁]
  have hw0 : w 0 ≠ 0 := by
    intro h0
    have h₀ := congrArg Complex.re h0
    have h₁ := congrArg Complex.im h0
    simp only [hw, Complex.zero_re, Complex.zero_im] at h₀ h₁
    have := hN 0
    rw [h₀, h₁] at this
    norm_num at this
  have hpoly : w 0 * ((1 + z + z ^ 2) * (1 + z ^ 3)) = 0 := by
    rw [hw5, hw4, hw3, hw2, hw1] at hsum
    linear_combination hsum
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hpoly).resolve_left hw0) with hA | hB
  · -- 1 + z + z² = 0 なら H₃ = H₀ となり，へこみがないことに反する
    exfalso
    have h3 : w 0 + w 1 + w 2 = 0 := by
      rw [hw2, hw1]
      linear_combination w 0 * hA
    have e₀ := congrArg Complex.re h3
    have e₁ := congrArg Complex.im h3
    simp only [hw, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at e₀ e₁
    have hH3 : H 3 = H 0 := by
      have : v 0 + v 1 + v 2 = 0 := by
        ext j
        fin_cases j
        · simpa using e₀
        · simpa using e₁
      simp only [hv] at this
      have : H 3 - H 0 = 0 := by
        rw [← this]
        simp
      exact sub_eq_zero.1 this
    have hs := hconv 0 3 3 (by decide) (by decide) (by decide) (by decide)
    exact hs.2.1 (hH3 ▸ left_mem_affineSpan_pair ℝ _ _)
  · -- 1 + z³ = 0，z ≠ -1 より z² - z + 1 = 0 なので，g = 1/2
    have hz1 : z + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp only [hz, Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at this
      exact hk0 this
    have hq : z ^ 2 - z + 1 = 0 := by
      have : (z + 1) * (z ^ 2 - z + 1) = 0 := by linear_combination hB
      exact (mul_eq_zero.1 this).resolve_left hz1
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp only [hz, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, add_zero,
      Complex.zero_im] at hre him
    have hg2 : g = 1 / 2 := by
      have : k * (2 * g - 1) = 0 := by linear_combination him
      have := (mul_eq_zero.1 this).resolve_left hk0
      linarith
    -- v₂ = v₁ - v₀，v₃ = -v₀，v₄ = -v₁
    have hw2' : w 2 = w 1 - w 0 := by
      rw [hw2, hw1]
      linear_combination w 0 * hq
    have hw3' : w 3 = -w 0 := by
      rw [hw3, hw2', hw1]
      linear_combination w 0 * hq
    have hw4' : w 4 = -w 1 := by
      rw [hw4, hw3', hw1]
      ring
    have hv2 : v 2 = v 1 - v 0 := by
      have e₀ := congrArg Complex.re hw2'
      have e₁ := congrArg Complex.im hw2'
      simp only [hw, Complex.sub_re, Complex.sub_im] at e₀ e₁
      ext j
      fin_cases j <;> simp [e₀, e₁]
    have hv3 : v 3 = -v 0 := by
      have e₀ := congrArg Complex.re hw3'
      have e₁ := congrArg Complex.im hw3'
      simp only [hw, Complex.neg_re, Complex.neg_im] at e₀ e₁
      ext j
      fin_cases j <;> simp [e₀, e₁]
    have hv4 : v 4 = -v 1 := by
      have e₀ := congrArg Complex.re hw4'
      have e₁ := congrArg Complex.im hw4'
      simp only [hw, Complex.neg_re, Complex.neg_im] at e₀ e₁
      ext j
      fin_cases j <;> simp [e₀, e₁]
    have hH1 : H 1 = H 0 + v 0 := by simp [hv]
    have hH2 : H 2 = H 1 + v 1 := by simp [hv]
    have hH3 : H 3 = H 2 + v 2 := by simp [hv]
    have hH4 : H 4 = H 3 + v 3 := by simp [hv]
    have hH5 : H 5 = H 4 + v 4 := by simp [hv]
    refine ⟨H 0 + v 1, v 0, v 1, hv1 0, hv1 1, by rw [← hg, hg2], ?_⟩
    intro i
    fin_cases i <;> norm_num [coefP, coefQ, hH1, hH2, hH3, hH4, hH5, hv2, hv3, hv4] <;> module

/-- (1) n(T) = 20。 -/
theorem part1 (H : Fin 6 → Plane) (hH : IsRegularHexagon H) : (T H).encard = 20 := by
  obtain ⟨O, P, Q, h⟩ := exists_hexForm hH
  -- 6 頂点から 3 頂点を選ぶ選び方の数 ₆C₃
  have hinj : Function.Injective fun U : Finset (Fin 6) ↦ H '' ↑U := fun U V hUV ↦
    Finset.coe_injective ((Set.image_injective.2 h.injective) hUV)
  rw [h.T_eq, hinj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

/-- (2) n(Q₁) = 6，n(Q₂) = 9。 -/
theorem part2 (H : Fin 6 → Plane) (hH : IsRegularHexagon H) :
    (Q₁ H).encard = 6 ∧ (Q₂ H).encard = 9 := by
  obtain ⟨O, P, Q, h⟩ := exists_hexForm hH
  have hinj := h.injOn_sides
  rw [h.Q₁_eq, h.Q₂_eq,
    (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))).encard_image,
    (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))).encard_image,
    Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, card_isQ1_isQ2.1,
    card_isQ1_isQ2.2]
  exact ⟨rfl, rfl⟩

/-- (3) 各三角形 X ∈ T は正三角形でない二等辺三角形，直角三角形，正三角形のいずれかであり，
(n(S₁(X)), n(S₂(X))) は，正三角形でない二等辺三角形なら (2, 1)，直角三角形なら (1, 2)，
正三角形なら (0, 3)。 -/
theorem part3 (H : Fin 6 → Plane) (hH : IsRegularHexagon H) (X : Set Plane) (hX : X ∈ T H) :
    ((IsIsosceles X ∧ ¬ IsEquilateral X) ∨ IsRight X ∨ IsEquilateral X) ∧
      (IsIsosceles X ∧ ¬ IsEquilateral X → (S₁ H X).encard = 2 ∧ (S₂ H X).encard = 1) ∧
      (IsRight X → (S₁ H X).encard = 1 ∧ (S₂ H X).encard = 2) ∧
      (IsEquilateral X → (S₁ H X).encard = 0 ∧ (S₂ H X).encard = 3) := by
  obtain ⟨O, P, Q, h⟩ := exists_hexForm hH
  rw [h.T_eq] at hX
  obtain ⟨U, hU, rfl⟩ := hX
  have hU3 : U.card = 3 := (Finset.mem_powersetCard.1 hU).2
  rw [h.isIsosceles_iff hU3, h.isEquilateral_iff hU3, h.isRight_iff hU3, h.encard_S₁ hU3,
    h.encard_S₂ hU3]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := triangle_table U hU
  refine ⟨h₀, fun hc ↦ ?_, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [(h₁ hc).1, (h₁ hc).2]; exact ⟨rfl, rfl⟩
  · rw [(h₂ hc).1, (h₂ hc).2]; exact ⟨rfl, rfl⟩
  · rw [(h₃ hc).1, (h₃ hc).2]; exact ⟨rfl, rfl⟩

end NyushiMath.Kobe.Y2026.Humanities.Problem03
