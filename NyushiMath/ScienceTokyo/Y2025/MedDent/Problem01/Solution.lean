module

public import Mathlib
import NyushiMath.Lib.Polyhedron

/-!
# 東京科学大学 2025年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/MedDent/Problem01/README.md)

多面体は座標空間の部分集合（立体）として扱い，その面・辺・頂点は凸集合の言葉
（2次元・1次元の露出面，端点）で定める。各面には目が1つずつ対応するので，
サイコロを n 回投げた結果は，i 回目に出た目に対応する面 F_i を並べた `Fin n → Faces I` で表す。
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.MedDent.Problem01

open Real Pointwise

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- へこみのない多面体：有限個の点の凸包で，内部が空でない（立体である）もの。 -/
def IsConvexPolyhedron (I : Set Space) : Prop :=
  (∃ S : Finset Space, I = convexHull ℝ ↑S) ∧ (interior I).Nonempty

/-- 多面体 I の面：I の露出面のうち2次元のもの。 -/
def Faces (I : Set Space) : Set (Set Space) :=
  {F | IsExposed ℝ I F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 2}

/-- 多面体 I の辺：I の露出面のうち1次元のもの。 -/
def Edges (I : Set Space) : Set (Set Space) :=
  {e | IsExposed ℝ I e ∧ Module.finrank ℝ (affineSpan ℝ e).direction = 1}

/-- 多面体 I の頂点：I の端点。 -/
def Vertices (I : Set Space) : Set Space := Set.extremePoints ℝ I

/-- 正二十面体：20 個の合同な正三角形の面を持ち，各頂点に 5 つの面が集まるへこみのない多面体。 -/
def IsRegularIcosahedron (I : Set Space) : Prop :=
  IsConvexPolyhedron I ∧ (Faces I).ncard = 20 ∧
    (∃ s : ℝ, ∀ F ∈ Faces I, ∃ a b c : Space,
      F = convexHull ℝ {a, b, c} ∧ dist a b = s ∧ dist b c = s ∧ dist c a = s) ∧
    ∀ v ∈ Vertices I, {F ∈ Faces I | v ∈ F}.ncard = 5

/-- d(A, B)：I の表面上を，A の内部（相対内部）の点から B の内部の点へ，I の頂点を通らずに
移動するとき，経路と交わる I の辺の本数の最小値。同じ辺に複数回触れても 1 本と数える。
d(A, A) = 0 とする。 -/
noncomputable def d (I A B : Set Space) : ℕ :=
  if A = B then 0 else
    sInf {k | ∃ a ∈ intrinsicInterior ℝ A, ∃ b ∈ intrinsicInterior ℝ B, ∃ γ : Path a b,
      (∀ t, γ t ∈ frontier I \ Vertices I) ∧ {e ∈ Edges I | ∃ t, γ t ∈ e}.ncard = k}

/-- サイコロ I を独立に n 回投げて，結果（i 回目に出た目に対応する面 F_i の列）が事象 E に
入る確率。各投でどの面も等確率で出るとし，面の列全体に一様分布を置く。 -/
noncomputable def prob (I : Set Space) (n : ℕ) (E : (Fin n → Faces I) → Prop) : ℚ :=
  Nat.card {F : Fin n → Faces I // E F} / Nat.card (Fin n → Faces I)

/-- M：d(F_i, F_j)（1 ≤ i < j ≤ n）の最大値。 -/
noncomputable def M (I : Set Space) {n : ℕ} (F : Fin n → Faces I) : ℕ :=
  sSup {d I (F i) (F j) | (i : Fin n) (j : Fin n) (_ : i < j)}

/-- m：d(F_i, F_j)（1 ≤ i < j ≤ n）の最小値。 -/
noncomputable def m (I : Set Space) {n : ℕ} (F : Fin n → Faces I) : ℕ :=
  sInf {d I (F i) (F j) | (i : Fin n) (j : Fin n) (_ : i < j)}

/-- (2) の P_k：n = 2 のとき d(F₁, F₂) = k となる確率。 -/
noncomputable def P (I : Set Space) (k : ℕ) : ℚ := prob I 2 fun F ↦ d I (F 0) (F 1) = k

/-- I'：I の頂点または辺上の点を通り z 軸に平行な直線と xy 平面の交点全体。 -/
def shadow (I : Set Space) : Set Space :=
  {p | p 2 = 0 ∧ ∃ q, (q ∈ Vertices I ∨ ∃ e ∈ Edges I, q ∈ e) ∧
    ∃ t : ℝ, p = q + t • !₂[0, 0, 1]}

/-! ### 正二十面体の存在

φ を φ² = φ + 1 を満たす正の数（黄金比）とし，12 点 (0, ±1, ±φ) とその座標の巡回置換の凸包が
正二十面体であることを示す。頂点は `Fin 3 × Bool × Bool` で番号付けし，v (k, s, t) は
第 k + 1 座標が ±1（s が符号），第 k + 2 座標が ±φ（t が符号），残りの座標が 0 の点とする。 -/

/-- 有限個の点の凸包の露出面は，一次式 l を最大にする点たちの凸包である。 -/
theorem exposed_eq_convexHull {ι : Type*} (w : ι → Space) (l : StrongDual ℝ Space)
    (i₀ : ι) (h₀ : ∀ i, l (w i) ≤ l (w i₀)) :
    {x ∈ convexHull ℝ (Set.range w) | ∀ y ∈ convexHull ℝ (Set.range w), l y ≤ l x} =
      convexHull ℝ (w '' {i | l (w i) = l (w i₀)}) := by
  have hlin : IsLinearMap ℝ l := l.toLinearMap.isLinear
  have hle : ∀ y ∈ convexHull ℝ (Set.range w), l y ≤ l (w i₀) := fun y hy ↦
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact h₀ i) (convex_halfSpace_le hlin _) hy
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    have hm : l (w i₀) ≤ l x := hmax _ (subset_convexHull ℝ _ ⟨i₀, rfl⟩)
    obtain ⟨κ, _, c, z, hc0, hc1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hzle : ∀ j, l (z j) ≤ l (w i₀) := fun j ↦ by
      obtain ⟨i, hi⟩ := hz j
      exact hi ▸ h₀ i
    have hsum : ∑ j, c j * (l (w i₀) - l (z j)) = 0 := by
      have h1 : l (∑ j, c j • z j) = ∑ j, c j * l (z j) := by simp
      have h2 : ∑ j, c j * (l (w i₀) - l (z j)) = l (w i₀) - l (∑ j, c j • z j) := by
        rw [h1]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc1, one_mul]
      have h3 : 0 ≤ ∑ j, c j * (l (w i₀) - l (z j)) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc0 j) (sub_nonneg.mpr (hzle j))
      linarith
    have hkey : ∀ j, c j ≠ 0 → l (z j) = l (w i₀) := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hc0 j) (sub_nonneg.mpr (hzle j))).mp hsum j (Finset.mem_univ j)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hj
      · linarith
    classical
    refine mem_convexHull_of_exists_fintype c (fun j ↦ if c j = 0 then w i₀ else z j) hc0 hc1
      ?_ ?_
    · intro j
      split_ifs with hj
      · exact ⟨i₀, rfl, rfl⟩
      · obtain ⟨i, hi⟩ := hz j
        exact ⟨i, by rw [Set.mem_ofPred_eq, hi]; exact hkey j hj, hi⟩
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj <;> simp [hj]
  · intro hx
    refine ⟨convexHull_mono (Set.image_subset_range _ _) hx, fun y hy ↦ ?_⟩
    have : l (w i₀) ≤ l x := convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hi.ge)
      (convex_halfSpace_ge hlin _) hx
    linarith [hle y hy]

/-- 頂点どうしの内積：同じ頂点なら φ + 2，隣り合う（距離 2 の）頂点なら φ，
対蹠点なら -(φ + 2)，それ以外なら -φ。 -/
theorem inner_v {φ : ℝ} (hφ : φ ^ 2 = φ + 1) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    (x y : Fin 3 × Bool × Bool) :
    inner ℝ (v x) (v y) = if x = y then φ + 2 else
      if (y.1 = x.1 ∧ y.2.1 ≠ x.2.1 ∧ y.2.2 = x.2.2) ∨ (y.1 = x.1 + 1 ∧ y.2.1 = x.2.2) ∨
        (y.1 = x.1 + 2 ∧ y.2.2 = x.2.1) then φ else
      if y.1 = x.1 ∧ y.2.1 ≠ x.2.1 ∧ y.2.2 ≠ x.2.2 then -(φ + 2) else -φ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hv, RCLike.inner_apply, conj_trivial]
  obtain ⟨k, s, t⟩ := x
  obtain ⟨k', s', t'⟩ := y
  fin_cases k <;> fin_cases k' <;> cases s <;> cases t <;> cases s' <;> cases t' <;>
    simp only [Fin.isValue, Fin.zero_eta, zero_add, zero_ne_one, ↓reduceIte, Fin.reduceEq, mul_zero,
      Bool.false_eq_true, mul_neg, mul_one, neg_neg, neg_mul, Prod.mk.injEq, and_false, ne_eq,
      not_true_eq_false, Bool.true_eq_false, and_self, and_true, or_self, not_false_eq_true,
      or_false, neg_add_rev, Fin.mk_one, Fin.reduceAdd, one_ne_zero, neg_zero, add_zero, one_mul,
      or_true, Fin.reduceFinMk, zero_mul] <;>
    first | linear_combination hφ | linear_combination -hφ

/-- 頂点 v x, v y の内積が φ であることは，x, y の番号に関する隣接の条件と同値。 -/
theorem inner_eq_iff {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    (x y : Fin 3 × Bool × Bool) :
    inner ℝ (v x) (v y) = φ ↔ (y.1 = x.1 ∧ y.2.1 ≠ x.2.1 ∧ y.2.2 = x.2.2) ∨
      (y.1 = x.1 + 1 ∧ y.2.1 = x.2.2) ∨ (y.1 = x.1 + 2 ∧ y.2.2 = x.2.1) := by
  rw [inner_v hφ hv]
  split_ifs with h1 h2 h3
  · subst h1
    obtain ⟨k, s, t⟩ := x
    constructor
    · intro h; linarith
    · fin_cases k <;> simp
  · simp [h2]
  · simp only [h2, iff_false]; linarith
  · simp only [h2, iff_false]; linarith

/-- 異なる 2 頂点の内積は φ，-φ，-(φ + 2) のいずれか。 -/
theorem inner_cases {φ : ℝ} (hφ : φ ^ 2 = φ + 1) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {x y : Fin 3 × Bool × Bool} (hxy : x ≠ y) :
    inner ℝ (v x) (v y) = φ ∨ inner ℝ (v x) (v y) = -φ ∨ inner ℝ (v x) (v y) = -(φ + 2) := by
  rw [inner_v hφ hv]
  split_ifs <;> simp_all

/-- 頂点 v x の対蹠点は v (k, ¬s, ¬t)。 -/
theorem v_antipode {φ : ℝ} {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    (x : Fin 3 × Bool × Bool) : v (x.1, !x.2.1, !x.2.2) = -v x := by
  ext c
  obtain ⟨k, s, t⟩ := x
  simp only [hv, PiLp.neg_apply]
  cases s <;> cases t <;> split_ifs <;> simp_all

/-- 頂点 v x の長さの 2 乗は φ + 2。 -/
theorem inner_self_v {φ : ℝ} (hφ : φ ^ 2 = φ + 1) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    (x : Fin 3 × Bool × Bool) : inner ℝ (v x) (v x) = φ + 2 := by
  rw [inner_v hφ hv]
  simp

/-- 異なる 2 頂点の内積は φ 以下。 -/
theorem inner_le {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {x y : Fin 3 × Bool × Bool} (hxy : x ≠ y) : inner ℝ (v x) (v y) ≤ φ := by
  rcases inner_cases hφ hv hxy with h | h | h <;> rw [h] <;> linarith

/-- 内積が -(φ + 2) の 2 頂点は対蹠点。 -/
theorem eq_neg_of_inner {φ : ℝ} (hφ : φ ^ 2 = φ + 1) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {x y : Fin 3 × Bool × Bool} (h : inner ℝ (v x) (v y) = -(φ + 2)) : v y = -v x := by
  have h0 : inner ℝ (v x + v y) (v x + v y) = (0 : ℝ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_self_v hφ hv, inner_self_v hφ hv,
      real_inner_comm (v x), h]
    ring
  exact eq_neg_of_add_eq_zero_right (inner_self_eq_zero.mp h0)

/-- 内積が -φ の 2 頂点 x, y には，両方と隣り合い互いにも隣り合う 2 頂点 a, b がある。 -/
theorem exists_common_adj {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {x y : Fin 3 × Bool × Bool} (h : inner ℝ (v x) (v y) = -φ) :
    ∃ a b, inner ℝ (v a) (v x) = φ ∧ inner ℝ (v a) (v y) = φ ∧ inner ℝ (v b) (v x) = φ ∧
      inner ℝ (v b) (v y) = φ ∧ inner ℝ (v a) (v b) = φ := by
  simp only [inner_eq_iff hφ hφ0 hv]
  rw [inner_v hφ hv] at h
  split_ifs at h with h1 h2 h3
  · linarith
  · linarith
  · linarith
  · clear h
    revert x y
    set_option synthInstance.maxSize 2000 in decide

/-- 内積が -φ の 2 頂点 x, y に対し，ある 2 頂点 a, b で v a + v b = φ (v x + v y)。 -/
theorem exists_add_eq_smul {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {x y : Fin 3 × Bool × Bool} (h : inner ℝ (v x) (v y) = -φ) :
    ∃ a b, v a + v b = φ • (v x + v y) := by
  obtain ⟨a, b, hax, hay, hbx, hby, hab⟩ := exists_common_adj hφ hφ0 hv h
  refine ⟨a, b, ?_⟩
  have hxa := real_inner_comm (v a) (v x)
  have hya := real_inner_comm (v a) (v y)
  have hxb := real_inner_comm (v b) (v x)
  have hyb := real_inner_comm (v b) (v y)
  have hba := real_inner_comm (v a) (v b)
  have hyx := real_inner_comm (v x) (v y)
  have h0 : inner ℝ (v a + v b - φ • (v x + v y)) (v a + v b - φ • (v x + v y)) = (0 : ℝ) := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_self_v hφ hv]
    simp only [hxa, hya, hxb, hyb, hba, hyx, hax, hay, hbx, hby, hab, h]
    linear_combination (-4) * hφ
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- 互いに隣り合う 4 頂点はない。 -/
theorem not_four_adj {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {a b c d : Fin 3 × Bool × Bool} (hab : inner ℝ (v a) (v b) = φ)
    (hac : inner ℝ (v a) (v c) = φ) (had : inner ℝ (v a) (v d) = φ)
    (hbc : inner ℝ (v b) (v c) = φ) (hbd : inner ℝ (v b) (v d) = φ) :
    inner ℝ (v c) (v d) ≠ φ := by
  simp only [ne_eq, inner_eq_iff hφ hφ0 hv] at *
  revert a b c d
  set_option synthInstance.maxSize 2000 in decide

/-- 12 頂点の差は空間全体を張る。 -/
theorem vectorSpan_range_v {φ : ℝ} {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0) :
    vectorSpan ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  have : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis c =
      (1 / 2 : ℝ) • (v (c - 1, true, true) -ᵥ v (c - 1, false, true)) := by
    ext c'
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, vsub_eq_sub,
      PiLp.smul_apply, PiLp.sub_apply, hv, smul_eq_mul]
    fin_cases c <;> fin_cases c' <;> simp <;> norm_num
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ ⟨_, rfl⟩ ⟨_, rfl⟩)

/-- 頂点 v x が頂点集合 v '' T の凸包に入るのは x ∈ T のときに限る。 -/
theorem v_mem_convexHull_iff {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    (x : Fin 3 × Bool × Bool) (T : Set (Fin 3 × Bool × Bool)) :
    v x ∈ convexHull ℝ (v '' T) ↔ x ∈ T := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem v hx)⟩
  by_contra hxT
  have hsub : convexHull ℝ (v '' T) ⊆ {y | innerSL ℝ (v x) y ≤ φ} :=
    convexHull_min (by
      rintro _ ⟨z, hz, rfl⟩
      exact inner_le hφ hφ0 hv (fun h ↦ hxT (h ▸ hz)))
      (convex_halfSpace_le (innerSL ℝ (v x)).toLinearMap.isLinear _)
  have := hsub hx
  simp only [Set.mem_ofPred_eq, innerSL_apply_apply, inner_self_v hφ hv] at this
  linarith

/-- 凸包の頂点（端点）は 12 点 v x 全体。 -/
theorem vertices_eq {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0) :
    Vertices (convexHull ℝ (Set.range v)) = Set.range v := by
  refine subset_antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨x, rfl⟩
  apply exposedPoints_subset_extremePoints
  rw [mem_exposedPoints_iff_exposed_singleton]
  intro _
  refine ⟨innerSL ℝ (v x), ?_⟩
  have h₀ : ∀ i, innerSL ℝ (v x) (v i) ≤ innerSL ℝ (v x) (v x) := by
    intro i
    simp only [innerSL_apply_apply, inner_self_v hφ hv]
    by_cases hi : x = i
    · rw [hi, inner_self_v hφ hv]
    · linarith [inner_le hφ hφ0 hv hi]
  rw [exposed_eq_convexHull v _ x h₀]
  have : {i | innerSL ℝ (v x) (v i) = innerSL ℝ (v x) (v x)} = {x} := by
    ext i
    simp only [Set.mem_ofPred_eq, innerSL_apply_apply, inner_self_v hφ hv, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hi
      linarith [inner_le hφ hφ0 hv (Ne.symm hi)]
    · rintro rfl
      exact inner_self_v hφ hv i
  rw [this, Set.image_singleton, convexHull_singleton]

/-- 隣り合う 2 頂点の距離は 2。 -/
theorem dist_eq_two {φ : ℝ} (hφ : φ ^ 2 = φ + 1) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {x y : Fin 3 × Bool × Bool} (h : inner ℝ (v x) (v y) = φ) : dist (v x) (v y) = 2 := by
  rw [dist_eq_norm, norm_eq_sqrt_real_inner, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_self_v hφ hv, inner_self_v hφ hv, real_inner_comm (v x), h,
    show φ + 2 - φ - (φ - (φ + 2)) = (2 : ℝ) ^ 2 by ring]
  exact Real.sqrt_sq zero_le_two

/-- 互いに隣り合う 3 頂点 a, b, c に対し，v b - v a と v c - v a は一次独立。 -/
theorem linearIndependent_sub {φ : ℝ} (hφ : φ ^ 2 = φ + 1) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {a b c : Fin 3 × Bool × Bool} (hab : inner ℝ (v a) (v b) = φ)
    (hac : inner ℝ (v a) (v c) = φ) (hbc : inner ℝ (v b) (v c) = φ) :
    LinearIndependent ℝ ![v b - v a, v c - v a] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hba := real_inner_comm (v a) (v b)
  have hca := real_inner_comm (v a) (v c)
  have hcb := real_inner_comm (v b) (v c)
  have h1 := congrArg (fun w ↦ inner ℝ (v b - v a) w) hst
  have h2 := congrArg (fun w ↦ inner ℝ (v c - v a) w) hst
  simp only [inner_add_right, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_self_v hφ hv, inner_zero_right, hba, hca, hcb, hab, hac, hbc] at h1 h2
  constructor <;> linarith

/-- 互いに隣り合う 3 頂点の凸包は，凸包 I の面（2 次元の露出面）である。 -/
theorem convexHull_mem_faces {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {a b c : Fin 3 × Bool × Bool} (hab : inner ℝ (v a) (v b) = φ)
    (hac : inner ℝ (v a) (v c) = φ) (hbc : inner ℝ (v b) (v c) = φ) :
    convexHull ℝ (v '' {a, b, c}) ∈ Faces (convexHull ℝ (Set.range v)) := by
  have hba := real_inner_comm (v a) (v b)
  have hca := real_inner_comm (v a) (v c)
  have hcb := real_inner_comm (v b) (v c)
  have hne : ∀ {x y}, inner ℝ (v x) (v y) = φ → x ≠ y := by
    rintro x y h rfl
    rw [inner_self_v hφ hv] at h
    linarith
  -- 一次式 ⟪v a + v b + v c, ·⟫ の値は，a, b, c で 3φ + 2，それ以外の頂点で 3φ 以下
  have hval : ∀ z, (z ∈ ({a, b, c} : Set _) ∧ inner ℝ (v a + v b + v c) (v z) = 3 * φ + 2) ∨
      (z ∉ ({a, b, c} : Set _) ∧ inner ℝ (v a + v b + v c) (v z) ≤ 3 * φ) := by
    intro z
    simp only [inner_add_left, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hza : z = a
    · left; refine ⟨by simp [hza], ?_⟩; rw [hza, inner_self_v hφ hv a, hba, hca, hab, hac]; ring
    by_cases hzb : z = b
    · left; refine ⟨by simp [hzb], ?_⟩; rw [hzb, inner_self_v hφ hv b, hcb, hab, hbc]; ring
    by_cases hzc : z = c
    · left; refine ⟨by simp [hzc], ?_⟩; rw [hzc, inner_self_v hφ hv c, hac, hbc]; ring
    right
    refine ⟨by simp [hza, hzb, hzc], ?_⟩
    linarith [inner_le hφ hφ0 hv (Ne.symm hza), inner_le hφ hφ0 hv (Ne.symm hzb),
      inner_le hφ hφ0 hv (Ne.symm hzc)]
  have hva : inner ℝ (v a + v b + v c) (v a) = 3 * φ + 2 := by
    simp only [inner_add_left]; rw [inner_self_v hφ hv a, hba, hca, hab, hac]; ring
  refine ⟨fun _ ↦ ⟨innerSL ℝ (v a + v b + v c), ?_⟩, ?_⟩
  · have h₀ : ∀ i, innerSL ℝ (v a + v b + v c) (v i) ≤ innerSL ℝ (v a + v b + v c) (v a) := by
      intro i
      simp only [innerSL_apply_apply, hva]
      rcases hval i with h | h <;> linarith [h.2]
    rw [exposed_eq_convexHull v _ a h₀]
    congr 2
    ext z
    simp only [Set.mem_ofPred_eq, innerSL_apply_apply, hva]
    rcases hval z with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1 fun h' ↦ by linarith [h.2]
  · rw [affineSpan_convexHull, direction_affineSpan]
    apply le_antisymm
    · have hcard : ({a, b, c} : Finset (Fin 3 × Bool × Bool)).card = 2 + 1 :=
        Finset.card_eq_three.mpr ⟨a, b, c, hne hab, hne hac, hne hbc, rfl⟩
      have := finrank_vectorSpan_image_finset_le ℝ v {a, b, c} hcard
      rwa [Finset.coe_image, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at this
    · have hli := linearIndependent_sub hφ hv hab hac hbc
      have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v b - v a, v c - v a])) = 2 := by
        simpa using finrank_span_eq_card hli
      rw [← h2]
      apply Submodule.finrank_mono
      rw [Submodule.span_le, Set.range_subset_iff, Fin.forall_fin_two]
      exact ⟨vsub_mem_vectorSpan ℝ (by simp) (by simp), vsub_mem_vectorSpan ℝ (by simp) (by simp)⟩

/-- 凸包 I の，空でない 3 次元でない露出面は，互いに隣り合う頂点の凸包。 -/
theorem exists_of_isExposed {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0) {X : Set Space}
    (hX : IsExposed ℝ (convexHull ℝ (Set.range v)) X) (hne : X.Nonempty)
    (hdim : Module.finrank ℝ (affineSpan ℝ X).direction < 3) :
    ∃ J : Finset (Fin 3 × Bool × Bool), J.Nonempty ∧
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → inner ℝ (v x) (v y) = φ) ∧ X = convexHull ℝ (v '' ↑J) := by
  obtain ⟨l, rfl⟩ := hX hne
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i ↦ l (v i))
  classical
  set J := Finset.univ.filter (fun i ↦ l (v i) = l (v i₀)) with hJ
  have hJs : {i | l (v i) = l (v i₀)} = ↑J := by ext; simp [J]
  rw [exposed_eq_convexHull v l i₀ hi₀, hJs] at hdim ⊢
  rw [affineSpan_convexHull, direction_affineSpan] at hdim
  -- 最大値は正（0 以下なら全頂点で最大になり，面が 3 次元になる）
  have hm : 0 < l (v i₀) := by
    by_contra hm
    rw [not_lt] at hm
    have hall : ∀ i, i ∈ J := by
      intro i
      have h1 := hi₀ i
      have h2 := hi₀ (i.1, !i.2.1, !i.2.2)
      rw [v_antipode hv, map_neg] at h2
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    rw [show J = Finset.univ from Finset.eq_univ_of_forall hall, Finset.coe_univ, Set.image_univ,
      vectorSpan_range_v hv, finrank_top, finrank_euclideanSpace_fin] at hdim
    norm_num at hdim
  refine ⟨J, ⟨i₀, by simp [J]⟩, ?_, rfl⟩
  -- 最大を与える頂点は互いに隣り合う
  intro x hx y hy hxy
  simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  rcases inner_cases hφ hv hxy with h | h | h
  · exact h
  · exfalso
    obtain ⟨a, b, hab⟩ := exists_add_eq_smul hφ hφ0 hv h
    have := congrArg l hab
    simp only [map_add, map_smul, smul_eq_mul, hx, hy] at this
    nlinarith [hi₀ a, hi₀ b]
  · exfalso
    have := congrArg l (eq_neg_of_inner hφ hv h)
    rw [map_neg, hx, hy] at this
    linarith

/-- 凸包 I の面は，互いに隣り合う 3 頂点の凸包に限る。 -/
theorem exists_of_mem_faces {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ1 : 1 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0)
    {F : Set Space} (hF : F ∈ Faces (convexHull ℝ (Set.range v))) :
    ∃ T : Finset (Fin 3 × Bool × Bool), T.card = 3 ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (v x) (v y) = φ) ∧ F = convexHull ℝ (v '' ↑T) := by
  have hφ0 : 0 < φ := by linarith
  obtain ⟨hexp, hdim⟩ := hF
  have hne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, AffineSubspace.span_empty, AffineSubspace.direction_bot, finrank_bot] at hdim
    omega
  obtain ⟨J, hJne, hpair, rfl⟩ := exists_of_isExposed hφ hφ0 hv hexp hne (by omega)
  refine ⟨J, ?_, hpair, rfl⟩
  rw [affineSpan_convexHull, direction_affineSpan] at hdim
  apply le_antisymm
  · -- 4 頂点が互いに隣り合うことはない
    by_contra h4
    rw [not_le] at h4
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card_iff.mp (show 2 < J.card by omega)
    obtain ⟨d, hd, hdabc⟩ : ∃ d ∈ J, d ∉ ({a, b, c} : Finset _) := by
      by_contra hsub
      simp only [not_exists, not_and, not_not] at hsub
      have := Finset.card_le_card (show J ⊆ {a, b, c} from hsub)
      have := Finset.card_le_three (a := a) (b := b) (c := c)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdabc
    exact not_four_adj hφ hφ0 hv (hpair a ha b hb hab) (hpair a ha c hc hac)
      (hpair a ha d hd (Ne.symm hdabc.1)) (hpair b hb c hc hbc)
      (hpair b hb d hd (Ne.symm hdabc.2.1)) (hpair c hc d hd (Ne.symm hdabc.2.2))
  · -- 2 頂点以下では面が 2 次元にならない
    by_contra h3
    rw [not_le] at h3
    have hpos : 0 < J.card := hJne.card_pos
    have := finrank_vectorSpan_image_finset_le ℝ v J (n := J.card - 1) (by omega)
    rw [Finset.coe_image] at this
    omega

/-- 互いに隣り合う 3 頂点の組は 20 個。 -/
theorem ncard_triangles {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0) :
    {T : Finset (Fin 3 × Bool × Bool) |
      T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (v x) (v y) = φ}.ncard = 20 := by
  simp only [inner_eq_iff hφ hφ0 hv, ← Finset.mem_powersetCard_univ]
  rw [← Finset.coe_filter, Set.ncard_coe_finset]
  decide

/-- 各頂点を含む，互いに隣り合う 3 頂点の組は 5 個。 -/
theorem ncard_triangles_mem {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0) (x : Fin 3 × Bool × Bool) :
    {T : Finset (Fin 3 × Bool × Bool) |
      (T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (v x) (v y) = φ) ∧ x ∈ T}.ncard = 5 := by
  simp only [inner_eq_iff hφ hφ0 hv, ← Finset.mem_powersetCard_univ, and_assoc]
  rw [← Finset.coe_filter, Set.ncard_coe_finset]
  revert x
  decide

/-- 凸包 I の面全体は，互いに隣り合う 3 頂点の組それぞれの凸包全体。 -/
theorem faces_eq {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ1 : 1 < φ) {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0) :
    Faces (convexHull ℝ (Set.range v)) = (fun T : Finset _ ↦ convexHull ℝ (v '' ↑T)) ''
      {T | T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (v x) (v y) = φ} := by
  ext F
  constructor
  · intro hF
    obtain ⟨T, hT, hp, rfl⟩ := exists_of_mem_faces hφ hφ1 hv hF
    exact ⟨T, ⟨hT, hp⟩, rfl⟩
  · rintro ⟨T, ⟨hT, hp⟩, rfl⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
    simp only [Finset.coe_insert, Finset.coe_singleton]
    exact convexHull_mem_faces hφ (by linarith) hv (hp a (by simp) b (by simp) hab)
      (hp a (by simp) c (by simp) hac) (hp b (by simp) c (by simp) hbc)

/-- 頂点の組が異なれば，その凸包も異なる。 -/
theorem convexHull_image_injective {φ : ℝ} (hφ : φ ^ 2 = φ + 1) (hφ0 : 0 < φ)
    {v : Fin 3 × Bool × Bool → Space}
    (hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0) :
    Function.Injective (fun T : Finset (Fin 3 × Bool × Bool) ↦ convexHull ℝ (v '' ↑T)) := by
  intro T T' h
  simp only at h
  ext x
  rw [← Finset.mem_coe, ← Finset.mem_coe, ← v_mem_convexHull_iff hφ hφ0 hv x ↑T,
    ← v_mem_convexHull_iff hφ hφ0 hv x ↑T', h]

/-- 標準の正二十面体の頂点：ico (k, s, t) は第 k + 1 座標が ±1（s が符号），第 k + 2 座標が
±φ（t が符号，φ は黄金比），残りの座標が 0 の点。 -/
noncomputable def ico (x : Fin 3 × Bool × Bool) : Space := WithLp.toLp 2 fun c ↦
  if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
    if c = x.1 + 2 then (if x.2.2 then goldenRatio else -goldenRatio) else 0

/-- 頂点 ico x の座標。 -/
theorem ico_apply (x : Fin 3 × Bool × Bool) (c : Fin 3) :
    ico x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then goldenRatio else -goldenRatio) else 0 := rfl

/-- 12 点 ico x の凸包は正二十面体である。 -/
theorem isRegularIcosahedron_ico : IsRegularIcosahedron (convexHull ℝ (Set.range ico)) := by
  have hφ := goldenRatio_sq
  have hφ0 := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  set φ := goldenRatio
  set v := ico
  have hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0 := ico_apply
  have hinj := convexHull_image_injective hφ hφ0 hv
  refine ⟨⟨⟨Finset.univ.image v, by simp⟩, ?_⟩, ?_, ⟨2, ?_⟩, ?_⟩
  · rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ Space Space
        (Set.range_nonempty v)]
    exact vectorSpan_range_v hv
  · rw [faces_eq hφ hφ1 hv, Set.ncard_image_of_injective _ hinj, ncard_triangles hφ hφ0 hv]
  · intro F hF
    obtain ⟨T, hT, hp, rfl⟩ := exists_of_mem_faces hφ hφ1 hv hF
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
    refine ⟨v a, v b, v c, by simp [Set.image_insert_eq], ?_, ?_, ?_⟩
    · exact dist_eq_two hφ hv (hp a (by simp) b (by simp) hab)
    · exact dist_eq_two hφ hv (hp b (by simp) c (by simp) hbc)
    · exact dist_eq_two hφ hv (hp c (by simp) a (by simp) (Ne.symm hac))
  · intro p hp
    rw [vertices_eq hφ hφ0 hv] at hp
    obtain ⟨x, rfl⟩ := hp
    have : {F ∈ Faces (convexHull ℝ (Set.range v)) | v x ∈ F} =
        (fun T : Finset _ ↦ convexHull ℝ (v '' ↑T)) '' {T | (T.card = 3 ∧
          ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (v x) (v y) = φ) ∧ x ∈ T} := by
      rw [faces_eq hφ hφ1 hv]
      ext F
      constructor
      · rintro ⟨⟨T, hT, rfl⟩, hx⟩
        exact ⟨T, ⟨hT, (v_mem_convexHull_iff hφ hφ0 hv x ↑T).mp hx⟩, rfl⟩
      · rintro ⟨T, ⟨hT, hx⟩, rfl⟩
        exact ⟨⟨T, hT, rfl⟩, (v_mem_convexHull_iff hφ hφ0 hv x ↑T).mpr hx⟩
    rw [this, Set.ncard_image_of_injective _ hinj, ncard_triangles_mem hφ hφ0 hv]

/-- 正二十面体は存在する（以下の主定理の仮定が空でないことの確認）。 -/
theorem exists_isRegularIcosahedron : ∃ I, IsRegularIcosahedron I :=
  ⟨_, isRegularIcosahedron_ico⟩

/-! ### 標準の正二十面体の面

面は 20 個の三角形 `tri i`（`i : Fin 20`，頂点の番号の組）の凸包で，面 `tri i`，`tri j` の
隣接グラフ上の距離が `dtab i j`（表）である。表の性質は `decide` で確かめる。 -/

/-- 互いに隣り合う 3 頂点の組（面）の一覧。 -/
def tri : Fin 20 → Finset (Fin 3 × Bool × Bool) :=
  ![{(0, true, true), (0, false, true), (1, true, true)},
    {(0, true, true), (0, false, true), (1, true, false)},
    {(0, true, true), (1, true, true), (2, true, true)},
    {(0, true, true), (1, true, false), (2, false, true)},
    {(0, true, true), (2, true, true), (2, false, true)},
    {(0, true, false), (0, false, false), (1, false, true)},
    {(0, true, false), (0, false, false), (1, false, false)},
    {(0, true, false), (1, false, true), (2, true, true)},
    {(0, true, false), (1, false, false), (2, false, true)},
    {(0, true, false), (2, true, true), (2, false, true)},
    {(0, false, true), (1, true, true), (2, true, false)},
    {(0, false, true), (1, true, false), (2, false, false)},
    {(0, false, true), (2, true, false), (2, false, false)},
    {(0, false, false), (1, false, true), (2, true, false)},
    {(0, false, false), (1, false, false), (2, false, false)},
    {(0, false, false), (2, true, false), (2, false, false)},
    {(1, true, true), (1, false, true), (2, true, true)},
    {(1, true, true), (1, false, true), (2, true, false)},
    {(1, true, false), (1, false, false), (2, false, true)},
    {(1, true, false), (1, false, false), (2, false, false)}]

/-- 面 tri i と面 tri j の，辺を共有する面どうしを結んだグラフにおける距離の表。 -/
def dtab : Fin 20 → Fin 20 → ℕ :=
  ![![0, 1, 1, 2, 2, 4, 5, 3, 4, 3, 1, 2, 2, 3, 4, 3, 2, 2, 3, 3],
    ![1, 0, 2, 1, 2, 5, 4, 4, 3, 3, 2, 1, 2, 4, 3, 3, 3, 3, 2, 2],
    ![1, 2, 0, 2, 1, 3, 4, 2, 3, 2, 2, 3, 3, 3, 5, 4, 1, 2, 3, 4],
    ![2, 1, 2, 0, 1, 4, 3, 3, 2, 2, 3, 2, 3, 5, 3, 4, 3, 4, 1, 2],
    ![2, 2, 1, 1, 0, 3, 3, 2, 2, 1, 3, 3, 4, 4, 4, 5, 2, 3, 2, 3],
    ![4, 5, 3, 4, 3, 0, 1, 1, 2, 2, 3, 4, 3, 1, 2, 2, 2, 2, 3, 3],
    ![5, 4, 4, 3, 3, 1, 0, 2, 1, 2, 4, 3, 3, 2, 1, 2, 3, 3, 2, 2],
    ![3, 4, 2, 3, 2, 1, 2, 0, 2, 1, 3, 5, 4, 2, 3, 3, 1, 2, 3, 4],
    ![4, 3, 3, 2, 2, 2, 1, 2, 0, 1, 5, 3, 4, 3, 2, 3, 3, 4, 1, 2],
    ![3, 3, 2, 2, 1, 2, 2, 1, 1, 0, 4, 4, 5, 3, 3, 4, 2, 3, 2, 3],
    ![1, 2, 2, 3, 3, 3, 4, 3, 5, 4, 0, 2, 1, 2, 3, 2, 2, 1, 4, 3],
    ![2, 1, 3, 2, 3, 4, 3, 5, 3, 4, 2, 0, 1, 3, 2, 2, 4, 3, 2, 1],
    ![2, 2, 3, 3, 4, 3, 3, 4, 4, 5, 1, 1, 0, 2, 2, 1, 3, 2, 3, 2],
    ![3, 4, 3, 5, 4, 1, 2, 2, 3, 3, 2, 3, 2, 0, 2, 1, 2, 1, 4, 3],
    ![4, 3, 5, 3, 4, 2, 1, 3, 2, 3, 3, 2, 2, 2, 0, 1, 4, 3, 2, 1],
    ![3, 3, 4, 4, 5, 2, 2, 3, 3, 4, 2, 2, 1, 1, 1, 0, 3, 2, 3, 2],
    ![2, 3, 1, 3, 2, 2, 3, 1, 3, 2, 2, 4, 3, 2, 4, 3, 0, 1, 4, 5],
    ![2, 3, 2, 4, 3, 2, 3, 2, 4, 3, 1, 3, 2, 1, 3, 2, 1, 0, 5, 4],
    ![3, 2, 3, 1, 2, 3, 2, 3, 1, 2, 4, 2, 3, 4, 2, 3, 4, 5, 0, 1],
    ![3, 2, 4, 2, 3, 3, 2, 4, 2, 3, 3, 1, 2, 3, 1, 2, 5, 4, 1, 0]]

/-- 面 tri i の対面（頂点の番号を対蹠点のものに替えた面）。 -/
def anti : Fin 20 → Fin 20 :=
  ![6, 5, 14, 13, 15, 1, 0, 11, 10, 12, 8, 7, 9, 3, 2, 4, 19, 18, 17, 16]

/-- 異なる 2 面の共通の頂点は高々 2 個。 -/
theorem card_tri_inter_le {a b : Fin 20} (hab : a ≠ b) : (tri a ∩ tri b).card ≤ 2 := by
  revert a b
  decide +kernel

/-- 表 dtab で距離 1 なのは，2 頂点（1 辺）を共有する異なる 2 面。 -/
theorem dtab_eq_one_iff (a b : Fin 20) :
    (a ≠ b ∧ ((tri a ∩ tri b).card = 2 ∨ (tri b ∩ tri a).card = 2)) ↔ dtab a b = 1 := by
  revert a b
  decide +kernel

/-- 表 dtab で距離 0 なのは同じ面。 -/
theorem dtab_eq_zero_iff (a b : Fin 20) : dtab a b = 0 ↔ b = a := by
  revert a b
  decide +kernel

/-- 隣接する面へ移ると，表 dtab の距離は高々 1 しか増えない。 -/
theorem dtab_le_succ (i : Fin 20) {a b : Fin 20} (hab : dtab a b = 1) :
    dtab i b ≤ dtab i a + 1 := by
  revert i a b
  decide +kernel

/-- 面 i と異なる面 b には，面 i からの表 dtab の距離が 1 小さい隣接面がある。 -/
theorem exists_dtab_eq_one {i b : Fin 20} (hb : 0 < dtab i b) :
    ∃ a, dtab a b = 1 ∧ dtab i a + 1 = dtab i b := by
  revert i b
  decide +kernel

/-- 頂点 ico x は互いに異なる。 -/
theorem ico_injective : Function.Injective ico := by
  intro x y h
  have := (v_mem_convexHull_iff goldenRatio_sq goldenRatio_pos ico_apply x {y}).mp
    (by rw [Set.image_singleton, h, convexHull_singleton]; rfl)
  exact this

/-- 互いに隣り合う 3 頂点の組は tri i に限る。 -/
theorem triangles_eq : {T : Finset (Fin 3 × Bool × Bool) |
    T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (ico x) (ico y) = goldenRatio} =
      Set.range tri := by
  have hinj : Function.Injective tri := by decide +kernel
  have hsub : Set.range tri ⊆ {T : Finset (Fin 3 × Bool × Bool) |
      T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (ico x) (ico y) = goldenRatio} := by
    rintro _ ⟨i, rfl⟩
    simp only [Set.mem_ofPred_eq, inner_eq_iff goldenRatio_sq goldenRatio_pos ico_apply]
    revert i
    set_option synthInstance.maxSize 2000 in decide +kernel
  have hcard := ncard_triangles goldenRatio_sq goldenRatio_pos ico_apply
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_of_ncard_ne_zero (by omega))).symm
  rw [hcard, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- 標準の正二十面体の面は，三角形 tri i の凸包全体。 -/
theorem faces_ico : Faces (convexHull ℝ (Set.range ico)) =
    Set.range fun i ↦ convexHull ℝ (ico '' ↑(tri i)) := by
  rw [faces_eq goldenRatio_sq one_lt_goldenRatio ico_apply, triangles_eq, ← Set.range_comp]
  rfl

/-- 標準の正二十面体の露出面は，それに含まれる頂点の凸包。 -/
theorem eq_convexHull_of_isExposed {X : Set Space}
    (hX : IsExposed ℝ (convexHull ℝ (Set.range ico)) X) :
    X = convexHull ℝ (ico '' {i | ico i ∈ X}) := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨l, rfl⟩ := hX hne
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i ↦ l (ico i))
  rw [exposed_eq_convexHull ico l i₀ hi₀]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq, v_mem_convexHull_iff goldenRatio_sq goldenRatio_pos ico_apply]

/-- 2 つの面 tri i，tri j の共通部分は，共通の頂点の凸包。 -/
theorem inter_tri (i j : Fin 20) :
    convexHull ℝ (ico '' ↑(tri i)) ∩ convexHull ℝ (ico '' ↑(tri j)) =
      convexHull ℝ (ico '' ↑(tri i ∩ tri j)) := by
  have hf : ∀ k, IsExposed ℝ (convexHull ℝ (Set.range ico)) (convexHull ℝ (ico '' ↑(tri k))) :=
    fun k ↦ (show _ ∈ Faces (convexHull ℝ (Set.range ico)) from faces_ico ▸ ⟨k, rfl⟩).1
  rw [eq_convexHull_of_isExposed ((hf i).inter (hf j))]
  congr 2
  ext x
  simp [v_mem_convexHull_iff goldenRatio_sq goldenRatio_pos ico_apply]

/-- 高々 2 頂点の凸包が 1 次元であるのは，ちょうど 2 頂点のとき。 -/
theorem finrank_convexHull_ico (S : Finset (Fin 3 × Bool × Bool)) (hS : S.card ≤ 2) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (ico '' ↑S))).direction = 1 ↔ S.card = 2 := by
  rw [affineSpan_convexHull, direction_affineSpan]
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero.mp h, Finset.coe_empty, Set.image_empty, vectorSpan_empty, finrank_bot]
    simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.coe_singleton, Set.image_singleton, vectorSpan_singleton, finrank_bot]
    simp
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      vectorSpan_pair, finrank_span_singleton (by
        rw [vsub_eq_sub, sub_ne_zero]; exact ico_injective.ne hab)]
    exact iff_of_true rfl h

/-! ### 相似変換で面の構造は変わらない -/

/-- アフィン同型による露出面の像は露出面。 -/
theorem isExposed_image (h : Space ≃ᵃ[ℝ] Space) {A B : Set Space} (hAB : IsExposed ℝ A B) :
    IsExposed ℝ (h '' A) (h '' B) := by
  rintro ⟨_, b, hb, rfl⟩
  obtain ⟨l, hl⟩ := hAB ⟨b, hb⟩
  let l' : StrongDual ℝ Space :=
    LinearMap.toContinuousLinearMap (l.toLinearMap ∘ₗ h.symm.linear.toLinearMap)
  have hl' : ∀ x y, l' (h x) - l' (h y) = l x - l y := by
    intro x y
    simp only [l', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
    rw [← map_sub l, ← map_sub l]
    congr 1
    simpa using (h.symm : Space →ᵃ[ℝ] Space).linear_apply_vsub (h x) (h y)
  refine ⟨l', ?_⟩
  subst hl
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx, hxm⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    linarith [hl' x y, hxm y hy]
  · rintro ⟨⟨x, hx, rfl⟩, hm⟩
    refine ⟨x, ⟨hx, fun y hy ↦ ?_⟩, rfl⟩
    linarith [hl' x y, hm (h y) ⟨y, hy, rfl⟩]

/-- アフィン同型で像をとっても，アフィン包の次元は変わらない。 -/
theorem finrank_direction_image (h : Space ≃ᵃ[ℝ] Space) (X : Set Space) :
    Module.finrank ℝ (affineSpan ℝ (h '' X)).direction =
      Module.finrank ℝ (affineSpan ℝ X).direction := by
  rw [show h '' X = (h : Space →ᵃ[ℝ] Space) '' X from rfl, ← AffineSubspace.map_span,
    AffineSubspace.map_direction]
  exact h.linear.finrank_map_eq _

/-- アフィン同型による多面体の像の k 次元の露出面は，もとの k 次元の露出面の像。 -/
theorem exposed_finrank_image (h : Space ≃ᵃ[ℝ] Space) (I : Set Space) (k : ℕ) :
    {F | IsExposed ℝ (h '' I) F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = k} =
      (h '' ·) '' {F | IsExposed ℝ I F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = k} := by
  ext F
  constructor
  · rintro ⟨hF, hd⟩
    refine ⟨h.symm '' F, ⟨?_, ?_⟩, by simp [Set.image_preimage_eq F h.surjective]⟩
    · simpa [Set.image_image] using isExposed_image h.symm hF
    · rwa [finrank_direction_image]
  · rintro ⟨G, ⟨hG, hd⟩, rfl⟩
    exact ⟨isExposed_image h hG, by rwa [finrank_direction_image]⟩

/-- アフィン同型による多面体の像の面は，もとの面の像。 -/
theorem faces_image (h : Space ≃ᵃ[ℝ] Space) (I : Set Space) :
    Faces (h '' I) = (h '' ·) '' Faces I :=
  exposed_finrank_image h I 2

/-! ### グラフ上の距離 -/

/-- グラフ G 上の頂点 u からの距離は，u でだけ 0 になり，隣接する頂点へ移っても高々 1 しか増えず，
u 以外の各頂点に値が 1 小さい隣接頂点がある関数 f に等しい。 -/
theorem dist_eq_of_lipschitz {V : Type*} (G : SimpleGraph V) (u : V) (f : V → ℕ)
    (h0 : ∀ y, f y = 0 ↔ y = u) (hadj : ∀ x y, G.Adj x y → f y ≤ f x + 1)
    (hdesc : ∀ y, 0 < f y → ∃ x, G.Adj x y ∧ f x + 1 = f y) (w : V) : G.dist u w = f w := by
  have hwalk : ∀ n y, f y = n → ∃ p : G.Walk u y, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      obtain rfl := (h0 y).mp hy
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨x, hxy, hx⟩ := hdesc y (by omega)
      obtain ⟨p, hp⟩ := ih x (by omega)
      exact ⟨p.concat hxy, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have hlow : ∀ x y (p : G.Walk x y), f y ≤ f x + p.length := by
    intro x y p
    induction p with
    | nil => simp
    | cons hxy q ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hadj _ _ hxy
      omega
  obtain ⟨p, hp⟩ := hwalk (f w) w rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have h1 := hlow u w q
  have h2 := G.dist_le p
  rw [(h0 u).mpr rfl] at h1
  omega

/-! ### 一般の正二十面体の面と距離 d -/

/-- 正二十面体 I の面は Fin 20 で番号付けでき，面どうしの d は表 dtab で与えられる。 -/
theorem exists_equiv {I : Set Space} (hI : IsRegularIcosahedron I) :
    ∃ e : Fin 20 ≃ Faces I, ∀ i j, d I (e i) (e j) = dtab i j := by
  have h0 := isRegularIcosahedron_ico
  obtain ⟨h, -, -, -, rfl⟩ := NyushiMath.regularIcosahedron_similar h0.1.1 h0.1.2 h0.2.1 h0.2.2.1
    h0.2.2.2 hI.1.1 hI.1.2 hI.2.1 hI.2.2.1 hI.2.2.2
  set E : Fin 20 → Set Space := fun i ↦ h '' convexHull ℝ (ico '' ↑(tri i)) with hE
  have hfaces : Faces (h '' convexHull ℝ (Set.range ico)) = Set.range E := by
    rw [faces_image, faces_ico, ← Set.range_comp]
    rfl
  have hEinj : Function.Injective E := by
    intro i j hij
    have := convexHull_image_injective goldenRatio_sq goldenRatio_pos ico_apply
      ((Set.image_injective.mpr h.injective) hij)
    clear hij
    revert i j
    decide +kernel
  have hEmem : ∀ i, E i ∈ Faces (h '' convexHull ℝ (Set.range ico)) := fun i ↦ hfaces ▸ ⟨i, rfl⟩
  let e : Fin 20 ≃ Faces (h '' convexHull ℝ (Set.range ico)) :=
    Equiv.ofBijective (fun i ↦ ⟨E i, hEmem i⟩) ⟨fun i j hij ↦ hEinj (congrArg Subtype.val hij),
      fun F ↦ by
        obtain ⟨i, hi⟩ : (F : Set Space) ∈ Set.range E := by
          rw [← hfaces]
          exact F.2
        exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨e, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [d, ↓reduceIte]
    revert i
    decide +kernel
  have hne : (e i : Set Space) ≠ e j := fun h' ↦ hij (hEinj h')
  simp only [d, hne, ↓reduceIte]
  set G := SimpleGraph.fromRel fun F G : Faces (h '' convexHull ℝ (Set.range ico)) ↦
    Module.finrank ℝ (affineSpan ℝ (F.1 ∩ G.1)).direction = 1 with hG
  refine (NyushiMath.sInf_ncard_edges_eq_dist hI.1.1 hI.1.2 (e i).2 (e j).2).trans ?_
  change G.dist (e i) (e j) = dtab i j
  have hr : ∀ a b, a ≠ b → (Module.finrank ℝ (affineSpan ℝ ((e a : Set Space) ∩ e b)).direction = 1
      ↔ (tri a ∩ tri b).card = 2) := by
    intro a b hab
    change Module.finrank ℝ (affineSpan ℝ (E a ∩ E b)).direction = 1 ↔ _
    rw [hE, ← Set.image_inter h.injective, finrank_direction_image, inter_tri]
    exact finrank_convexHull_ico _ (card_tri_inter_le hab)
  have hadj : ∀ a b, G.Adj (e a) (e b) ↔ dtab a b = 1 := by
    intro a b
    rw [hG, ← dtab_eq_one_iff, SimpleGraph.fromRel_adj, e.injective.ne_iff]
    constructor
    · rintro ⟨hab, h1⟩
      exact ⟨hab, by rwa [hr a b hab, hr b a (Ne.symm hab)] at h1⟩
    · rintro ⟨hab, h1⟩
      exact ⟨hab, by rwa [hr a b hab, hr b a (Ne.symm hab)]⟩
  refine (dist_eq_of_lipschitz G (e i) (fun y ↦ dtab i (e.symm y)) ?_ ?_ ?_ (e j)).trans (by simp)
  · intro y
    obtain ⟨b, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply, e.injective.eq_iff]
    exact dtab_eq_zero_iff i b
  · intro x y hxy
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply]
    exact dtab_le_succ i ((hadj a b).mp hxy)
  · intro y hy
    obtain ⟨b, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply] at hy ⊢
    obtain ⟨a, hab, ha⟩ := exists_dtab_eq_one hy
    exact ⟨e a, (hadj a b).mpr hab, by simpa using ha⟩

/-! ### (1)：正二十面体の対称性 -/

/-- 辺の方向の直線を軸とする 180° 回転の，頂点への作用。 -/
theorem reflection_ico {a b : Fin 3 × Bool × Bool} (hab : inner ℝ (ico a) (ico b) = goldenRatio)
    (x : Fin 3 × Bool × Bool) :
    (ℝ ∙ (ico a - ico b)).reflection (ico x) =
      ((inner ℝ (ico a) (ico x) - inner ℝ (ico b) (ico x)) / 2) • (ico a - ico b) - ico x := by
  have hn : ‖ico a - ico b‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_v goldenRatio_sq ico_apply, inner_self_v goldenRatio_sq ico_apply,
      real_inner_comm (ico a), hab]
    ring
  rw [Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id, hn, inner_sub_left]
  module

/-- 軸 0 のまわりの 180° 回転による頂点の番号の置換。 -/
def perm0 : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool
  | (0, s, t) => (0, s, !t)
  | (1, s, t) => (1, !s, !t)
  | (2, s, t) => (2, !s, t)

/-- 軸 1 のまわりの 180° 回転による頂点の番号の置換。 -/
def perm1 : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool
  | (0, true, true) => (1, false, false)
  | (0, true, false) => (0, false, true)
  | (0, false, true) => (0, true, false)
  | (0, false, false) => (1, true, true)
  | (1, true, true) => (0, false, false)
  | (1, true, false) => (2, false, true)
  | (1, false, true) => (2, true, false)
  | (1, false, false) => (0, true, true)
  | (2, true, true) => (2, false, false)
  | (2, true, false) => (1, false, true)
  | (2, false, true) => (1, true, false)
  | (2, false, false) => (2, true, true)

/-- 軸 2 のまわりの 180° 回転による頂点の番号の置換。 -/
def perm2 : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool
  | (0, true, true) => (1, false, true)
  | (0, true, false) => (0, false, true)
  | (0, false, true) => (0, true, false)
  | (0, false, false) => (1, true, false)
  | (1, true, true) => (2, true, true)
  | (1, true, false) => (0, false, false)
  | (1, false, true) => (0, true, true)
  | (1, false, false) => (2, false, false)
  | (2, true, true) => (1, true, true)
  | (2, true, false) => (2, false, true)
  | (2, false, true) => (2, true, false)
  | (2, false, false) => (1, false, false)

/-- 正二十面体の 3 本の辺の方向（180° 回転の軸）を与える頂点の対。 -/
def axisPair : Fin 3 → (Fin 3 × Bool × Bool) × (Fin 3 × Bool × Bool)
  | 0 => ((0, true, true), (0, false, true))
  | 1 => ((0, true, true), (1, true, true))
  | 2 => ((0, true, true), (1, true, false))

/-- 軸 g のまわりの 180° 回転による頂点の番号の置換。 -/
def perm : Fin 3 → Fin 3 × Bool × Bool → Fin 3 × Bool × Bool
  | 0 => perm0
  | 1 => perm1
  | 2 => perm2

/-- 軸 g のまわりの 180° 回転は，頂点 ico x を頂点 ico (perm g x) に移す。 -/
theorem reflection_axis_ico (g : Fin 3) (x : Fin 3 × Bool × Bool) :
    (ℝ ∙ (ico (axisPair g).1 - ico (axisPair g).2)).reflection (ico x) = ico (perm g x) := by
  have hφ := goldenRatio_sq
  fin_cases g <;>
  · rw [reflection_ico (by simp [axisPair, inner_v goldenRatio_sq ico_apply])]
    simp only [inner_v goldenRatio_sq ico_apply]
    ext c
    obtain ⟨k, s, t⟩ := x
    fin_cases k <;> fin_cases c <;> cases s <;> cases t <;>
      simp [ico_apply, axisPair, perm, perm0, perm1, perm2] <;> grind

/-- 軸のまわりの回転の列（先に適用するものから並べる）による頂点の番号の置換。 -/
def permW : List (Fin 3) → Fin 3 × Bool × Bool → Fin 3 × Bool × Bool
  | [] => id
  | g :: w => permW w ∘ perm g

/-- 回転の列で頂点の番号の置換 permW w を引き起こす等長変換がある。 -/
theorem exists_isometry_permW (w : List (Fin 3)) :
    ∃ S : Space ≃ₗᵢ[ℝ] Space, ∀ x, S (ico x) = ico (permW w x) := by
  induction w with
  | nil => exact ⟨LinearIsometryEquiv.refl ℝ Space, fun x ↦ rfl⟩
  | cons g w ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨(ℝ ∙ (ico (axisPair g).1 - ico (axisPair g).2)).reflection.trans S, fun x ↦ ?_⟩
    rw [LinearIsometryEquiv.trans_apply, reflection_axis_ico, hS]
    rfl

/-- 面 tri 2 を面 tri i に移す回転の列。 -/
def word : Fin 20 → List (Fin 3) :=
  ![[0, 2, 1, 2], [0, 1], [], [2, 0, 1], [1, 2, 1], [0, 1, 0], [0, 2, 1, 2, 0], [0, 2, 1], [0],
    [1, 0, 2], [1, 0], [1, 0, 2, 1], [0, 2], [1, 2, 0, 1], [1], [2, 1], [2], [1, 2, 0], [2, 0],
    [1, 2]]

/-- 正二十面体の対称性：標準の正二十面体をそれ自身に移し，面 tri 2 を任意の面 tri i に移す
等長変換がある。 -/
theorem exists_sym (i : Fin 20) : ∃ S : Space ≃ₗᵢ[ℝ] Space,
    S '' convexHull ℝ (Set.range ico) = convexHull ℝ (Set.range ico) ∧
      S '' convexHull ℝ (ico '' ↑(tri 2)) = convexHull ℝ (ico '' ↑(tri i)) := by
  have hsurj : Function.Surjective (permW (word i)) := by
    revert i
    decide +kernel
  have himg : (tri 2).image (permW (word i)) = tri i := by
    revert i
    decide +kernel
  obtain ⟨S, hS⟩ := exists_isometry_permW (word i)
  have hconv : ∀ X, S '' convexHull ℝ X = convexHull ℝ (S '' X) := fun X ↦
    S.toLinearEquiv.toLinearMap.image_convexHull X
  have hico : ∀ X, S '' (ico '' X) = ico '' (permW (word i) '' X) := fun X ↦ by
    simp only [Set.image_image, hS]
  refine ⟨S, ?_, ?_⟩
  · rw [hconv, ← Set.image_univ, hico, Set.image_univ_of_surjective hsurj, Set.image_univ]
  · rw [hconv, hico, ← Finset.coe_image, himg]

/-! ### (1)：辺と影 -/

/-- z 座標を 0 にする（z 軸に平行に xy 平面へ移す）写像。 -/
noncomputable def flat : Space →ᵃ[ℝ] Space :=
  (LinearMap.id - (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap).smulRight !₂[0, 0, 1]).toAffineMap

/-- flat の座標表示。 -/
theorem flat_apply (p : Space) : flat p = p - p 2 • !₂[0, 0, 1] := rfl

/-- 標準の正二十面体の辺は，隣り合う 2 頂点を結ぶ線分。 -/
theorem edges_ico : Edges (convexHull ℝ (Set.range ico)) =
    {X | ∃ a b, inner ℝ (ico a) (ico b) = goldenRatio ∧ X = segment ℝ (ico a) (ico b)} := by
  have hφ := goldenRatio_sq
  have hφ0 := goldenRatio_pos
  have hv := ico_apply
  have hpair : ∀ a b : Fin 3 × Bool × Bool, a ≠ b →
      convexHull ℝ (ico '' ↑({a, b} : Finset _)) = segment ℝ (ico a) (ico b) := by
    intro a b _
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      convexHull_pair]
  ext X
  constructor
  · rintro ⟨hX, hdim⟩
    have hne : X.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, AffineSubspace.span_empty, AffineSubspace.direction_bot, finrank_bot] at hdim
      omega
    obtain ⟨J, hJne, hp, rfl⟩ := exists_of_isExposed hφ hφ0 hv hX hne (by omega)
    rw [affineSpan_convexHull, direction_affineSpan] at hdim
    have hcard : J.card = 2 := by
      by_contra hc
      rcases (show J.card = 1 ∨ 2 < J.card by have := hJne.card_pos; omega) with h1 | h3
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.coe_singleton, Set.image_singleton, vectorSpan_singleton, finrank_bot] at hdim
        omega
      · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h3
        have hli := linearIndependent_sub hφ hv (hp a ha b hb hab) (hp a ha c hc hac)
          (hp b hb c hc hbc)
        have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![ico b - ico a, ico c - ico a])) =
            2 := by
          simpa using finrank_span_eq_card hli
        have : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (ico '' ↑J)) := by
          rw [← h2]
          apply Submodule.finrank_mono
          rw [Submodule.span_le, Set.range_subset_iff, Fin.forall_fin_two]
          exact ⟨vsub_mem_vectorSpan ℝ ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩,
            vsub_mem_vectorSpan ℝ ⟨c, hc, rfl⟩ ⟨a, ha, rfl⟩⟩
        omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨a, b, hp a (by simp) b (by simp) hab, hpair a b hab⟩
  · rintro ⟨a, b, hab, rfl⟩
    have hne : a ≠ b := by
      rintro rfl
      rw [inner_self_v hφ hv] at hab
      linarith
    have hba := real_inner_comm (ico a) (ico b)
    rw [← hpair a b hne]
    have hval : ∀ z,
        (z ∈ ({a, b} : Set _) ∧ inner ℝ (ico a + ico b) (ico z) = 2 * goldenRatio + 2) ∨
        (z ∉ ({a, b} : Set _) ∧ inner ℝ (ico a + ico b) (ico z) ≤ 2 * goldenRatio) := by
      intro z
      simp only [inner_add_left, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hza : z = a
      · left
        refine ⟨by simp [hza], ?_⟩
        rw [hza, inner_self_v hφ hv a, hba, hab]
        ring
      by_cases hzb : z = b
      · left
        refine ⟨by simp [hzb], ?_⟩
        rw [hzb, inner_self_v hφ hv b, hab]
        ring
      right
      refine ⟨by simp [hza, hzb], ?_⟩
      linarith [inner_le hφ hφ0 hv (Ne.symm hza), inner_le hφ hφ0 hv (Ne.symm hzb)]
    have hva : inner ℝ (ico a + ico b) (ico a) = 2 * goldenRatio + 2 := by
      simp only [inner_add_left]
      rw [inner_self_v hφ hv a, hba, hab]
      ring
    refine ⟨fun _ ↦ ⟨innerSL ℝ (ico a + ico b), ?_⟩, ?_⟩
    · have h₀ : ∀ i, innerSL ℝ (ico a + ico b) (ico i) ≤ innerSL ℝ (ico a + ico b) (ico a) := by
        intro i
        simp only [innerSL_apply_apply, hva]
        rcases hval i with h | h <;> linarith [h.2]
      rw [exposed_eq_convexHull ico _ a h₀]
      congr 2
      ext z
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_ofPred_eq, innerSL_apply_apply,
        hva]
      rcases hval z with h | h
      · exact iff_of_true h.1 h.2
      · exact iff_of_false h.1 (fun h' ↦ by linarith [h.2])
    · rw [finrank_convexHull_ico _ (by rw [Finset.card_pair hne])]
      exact Finset.card_pair hne

/-- 影 I' は，辺の両端の頂点を z 軸に平行に xy 平面へ移した点を結ぶ線分の和集合。 -/
theorem shadow_image_ico (h : Space ≃ᵃ[ℝ] Space) :
    shadow (h '' convexHull ℝ (Set.range ico)) =
      ⋃ a, ⋃ b, ⋃ (_ : inner ℝ (ico a) (ico b) = goldenRatio),
        segment ℝ (flat (h (ico a))) (flat (h (ico b))) := by
  have hseg : ∀ a b, h '' segment ℝ a b = segment ℝ (h a) (h b) := fun a b ↦
    image_segment ℝ h.toAffineMap a b
  have hE : Edges (h '' convexHull ℝ (Set.range ico)) = {X | ∃ a b,
      inner ℝ (ico a) (ico b) = goldenRatio ∧ X = segment ℝ (h (ico a)) (h (ico b))} := by
    change {F | IsExposed ℝ (h '' _) F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 1} = _
    rw [exposed_finrank_image]
    change (h '' ·) '' Edges (convexHull ℝ (Set.range ico)) = _
    rw [edges_ico]
    ext X
    constructor
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      exact ⟨a, b, hab, hseg _ _⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨_, ⟨a, b, hab, rfl⟩, hseg _ _⟩
  have hV : Vertices (h '' convexHull ℝ (Set.range ico)) ⊆ Set.range (h ∘ ico) := by
    rw [Vertices, show h '' convexHull ℝ (Set.range ico) = convexHull ℝ (h '' Set.range ico) from
      h.toAffineMap.image_convexHull _, ← Set.range_comp]
    exact extremePoints_convexHull_subset
  have hnb : ∀ a, ∃ b, inner ℝ (ico a) (ico b) = goldenRatio := by
    simp only [inner_eq_iff goldenRatio_sq goldenRatio_pos ico_apply]
    decide
  have hflat : ∀ q : Space, ∀ t : ℝ,
      (q + t • !₂[0, 0, 1] : Space) 2 = 0 → q + t • !₂[0, 0, 1] = flat q := by
    intro q t hq
    have ht : t = -q 2 := by
      simp at hq
      linarith
    rw [flat_apply, ht, neg_smul, ← sub_eq_add_neg]
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hp, q, hq, t, rfl⟩
    have : ∃ a b, inner ℝ (ico a) (ico b) = goldenRatio ∧
        q ∈ segment ℝ (h (ico a)) (h (ico b)) := by
      rcases hq with hq | ⟨e, he, hqe⟩
      · obtain ⟨a, rfl⟩ := hV hq
        obtain ⟨b, hab⟩ := hnb a
        exact ⟨a, b, hab, left_mem_segment ℝ _ _⟩
      · rw [hE] at he
        obtain ⟨a, b, hab, rfl⟩ := he
        exact ⟨a, b, hab, hqe⟩
    obtain ⟨a, b, hab, hq⟩ := this
    refine ⟨a, b, hab, ?_⟩
    rw [hflat q t hp, ← image_segment ℝ flat]
    exact ⟨q, hq, rfl⟩
  · rintro ⟨a, b, hab, hp⟩
    rw [← image_segment ℝ flat] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine ⟨by simp [flat_apply], q, Or.inr ⟨_, hE ▸ ⟨a, b, hab, rfl⟩, hq⟩, -q 2, ?_⟩
    rw [flat_apply, neg_smul, ← sub_eq_add_neg]

/-! ### (1)：図 -/

/-- (1) の図の内側の点 S_k。 -/
noncomputable def Sfig (k : ℕ) : Space := !₂[cos (k * π / 3), sin (k * π / 3), 0]

/-- (1) の図の外側の点 H_k。 -/
noncomputable def Hfig (k : ℕ) : Space := ((1 + √5) / 2) • Sfig k

/-- 頂点 ico x の (1) の図での位置（外側か，偏角の番号 k）。 -/
def figLab : Fin 3 × Bool × Bool → Bool × ℕ
  | (0, true, true) => (false, 0)
  | (0, true, false) => (true, 4)
  | (0, false, true) => (true, 1)
  | (0, false, false) => (false, 3)
  | (1, true, true) => (false, 2)
  | (1, true, false) => (true, 0)
  | (1, false, true) => (true, 3)
  | (1, false, false) => (false, 5)
  | (2, true, true) => (false, 4)
  | (2, true, false) => (true, 2)
  | (2, false, true) => (true, 5)
  | (2, false, false) => (false, 1)

/-- 位置 l の (1) の図の点（外側なら H_k，内側なら S_k）。 -/
noncomputable def figPtLab (l : Bool × ℕ) : Space := if l.1 then Hfig l.2 else Sfig l.2

/-- 頂点 ico x に対応する (1) の図の点。 -/
noncomputable def figPt (x : Fin 3 × Bool × Bool) : Space := figPtLab (figLab x)

/-- S_k は k について周期 6。 -/
theorem Sfig_mod (n : ℕ) : Sfig n = Sfig (n % 6) := by
  have h6 : ∀ k, Sfig (k + 6) = Sfig k := by
    intro k
    simp only [Sfig]
    push_cast
    rw [show ((k : ℝ) + 6) * π / 3 = k * π / 3 + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]
  conv_lhs => rw [← Nat.mod_add_div n 6]
  induction n / 6 with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, h6, ih]

/-- 位置の番号は 6 で割った余りにしてよい。 -/
theorem figPtLab_mod (l : Bool × ℕ) : figPtLab l = figPtLab (l.1, l.2 % 6) := by
  simp only [figPtLab, Hfig]
  rw [Sfig_mod l.2]

/-- 2 組の線分の族の両端が（向きを除いて）一致すれば，和集合も一致する。 -/
theorem iUnion_segment_eq {α β : Type*} (P : α → Prop) (x₁ y₁ : α → Space)
    (x₂ y₂ : β → Space)
    (h₁ : ∀ a, P a → ∃ b, (x₁ a = x₂ b ∧ y₁ a = y₂ b) ∨ (x₁ a = y₂ b ∧ y₁ a = x₂ b))
    (h₂ : ∀ b, ∃ a, P a ∧ x₁ a = x₂ b ∧ y₁ a = y₂ b) :
    ⋃ a, ⋃ (_ : P a), segment ℝ (x₁ a) (y₁ a) = ⋃ b, segment ℝ (x₂ b) (y₂ b) := by
  apply subset_antisymm
  · simp only [Set.iUnion_subset_iff]
    intro a ha
    obtain ⟨b, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h₁ a ha
    · rw [h1, h2]
      exact Set.subset_iUnion (fun b ↦ segment ℝ (x₂ b) (y₂ b)) b
    · rw [h1, h2, segment_symm]
      exact Set.subset_iUnion (fun b ↦ segment ℝ (x₂ b) (y₂ b)) b
  · simp only [Set.iUnion_subset_iff]
    intro b
    obtain ⟨a, ha, h1, h2⟩ := h₂ b
    rw [← h1, ← h2]
    exact Set.subset_iUnion₂_of_subset a ha subset_rfl

/-- (1) の図の 30 本の線分の端点の位置。 -/
def figSeg (p : Fin 6 × Fin 5) : (Bool × ℕ) × (Bool × ℕ) :=
  match p.2 with
  | 0 => ((true, p.1), (true, p.1 + 1))
  | 1 => ((false, p.1), (false, p.1 + 2))
  | 2 => ((false, p.1), (true, p.1 + 5))
  | 3 => ((false, p.1), (true, p.1))
  | 4 => ((false, p.1), (true, p.1 + 1))

/-- 辺で結ばれた頂点の対の図の点を結ぶ線分の和集合は，(1) の図。 -/
theorem figure_eq :
    (⋃ a, ⋃ b, ⋃ (_ : inner ℝ (ico a) (ico b) = goldenRatio), segment ℝ (figPt a) (figPt b)) =
      ⋃ k ∈ Finset.range 6, (segment ℝ (Hfig k) (Hfig (k + 1)) ∪
        segment ℝ (Sfig k) (Sfig (k + 2)) ∪ segment ℝ (Sfig k) (Hfig (k + 5)) ∪
          segment ℝ (Sfig k) (Hfig k) ∪ segment ℝ (Sfig k) (Hfig (k + 1))) := by
  have hR : (⋃ k ∈ Finset.range 6, (segment ℝ (Hfig k) (Hfig (k + 1)) ∪
      segment ℝ (Sfig k) (Sfig (k + 2)) ∪ segment ℝ (Sfig k) (Hfig (k + 5)) ∪
        segment ℝ (Sfig k) (Hfig k) ∪ segment ℝ (Sfig k) (Hfig (k + 1)))) =
      ⋃ p : Fin 6 × Fin 5, segment ℝ (figPtLab (figSeg p).1) (figPtLab (figSeg p).2) := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, exists_prop, Prod.exists]
    constructor
    · rintro ⟨k, hk, (((h | h) | h) | h) | h⟩
      exacts [⟨⟨k, hk⟩, 0, h⟩, ⟨⟨k, hk⟩, 1, h⟩, ⟨⟨k, hk⟩, 2, h⟩, ⟨⟨k, hk⟩, 3, h⟩, ⟨⟨k, hk⟩, 4, h⟩]
    · rintro ⟨k, j, h⟩
      refine ⟨k, k.2, ?_⟩
      fin_cases j <;> simp_all [figSeg, figPtLab]
  have hL : (⋃ a, ⋃ b, ⋃ (_ : inner ℝ (ico a) (ico b) = goldenRatio),
      segment ℝ (figPt a) (figPt b)) =
      ⋃ p : (Fin 3 × Bool × Bool) × (Fin 3 × Bool × Bool),
        ⋃ (_ : (p.2.1 = p.1.1 ∧ p.2.2.1 ≠ p.1.2.1 ∧ p.2.2.2 = p.1.2.2) ∨
          (p.2.1 = p.1.1 + 1 ∧ p.2.2.1 = p.1.2.2) ∨ (p.2.1 = p.1.1 + 2 ∧ p.2.2.2 = p.1.2.1)),
        segment ℝ (figPt p.1) (figPt p.2) := by
    simp only [inner_eq_iff goldenRatio_sq goldenRatio_pos ico_apply, Set.iUnion_prod']
  rw [hR, hL]
  apply iUnion_segment_eq
  · intro p hp
    have key : ∀ p : (Fin 3 × Bool × Bool) × (Fin 3 × Bool × Bool),
        ((p.2.1 = p.1.1 ∧ p.2.2.1 ≠ p.1.2.1 ∧ p.2.2.2 = p.1.2.2) ∨
          (p.2.1 = p.1.1 + 1 ∧ p.2.2.1 = p.1.2.2) ∨ (p.2.1 = p.1.1 + 2 ∧ p.2.2.2 = p.1.2.1)) →
        ∃ q : Fin 6 × Fin 5,
          ((figLab p.1).1 = (figSeg q).1.1 ∧ (figLab p.1).2 % 6 = (figSeg q).1.2 % 6 ∧
            (figLab p.2).1 = (figSeg q).2.1 ∧ (figLab p.2).2 % 6 = (figSeg q).2.2 % 6) ∨
          ((figLab p.1).1 = (figSeg q).2.1 ∧ (figLab p.1).2 % 6 = (figSeg q).2.2 % 6 ∧
            (figLab p.2).1 = (figSeg q).1.1 ∧ (figLab p.2).2 % 6 = (figSeg q).1.2 % 6) := by
      set_option synthInstance.maxSize 2000 in decide +kernel
    obtain ⟨q, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ := key p hp
    · refine ⟨q, Or.inl ⟨?_, ?_⟩⟩
      · rw [figPt, figPtLab_mod, figPtLab_mod (figSeg q).1, h1, h2]
      · rw [figPt, figPtLab_mod, figPtLab_mod (figSeg q).2, h3, h4]
    · refine ⟨q, Or.inr ⟨?_, ?_⟩⟩
      · rw [figPt, figPtLab_mod, figPtLab_mod (figSeg q).2, h1, h2]
      · rw [figPt, figPtLab_mod, figPtLab_mod (figSeg q).1, h3, h4]
  · intro q
    have key : ∀ q : Fin 6 × Fin 5, ∃ p : (Fin 3 × Bool × Bool) × (Fin 3 × Bool × Bool),
        ((p.2.1 = p.1.1 ∧ p.2.2.1 ≠ p.1.2.1 ∧ p.2.2.2 = p.1.2.2) ∨
          (p.2.1 = p.1.1 + 1 ∧ p.2.2.1 = p.1.2.2) ∨ (p.2.1 = p.1.1 + 2 ∧ p.2.2.2 = p.1.2.1)) ∧
          ((figLab p.1).1 = (figSeg q).1.1 ∧ (figLab p.1).2 % 6 = (figSeg q).1.2 % 6 ∧
            (figLab p.2).1 = (figSeg q).2.1 ∧ (figLab p.2).2 % 6 = (figSeg q).2.2 % 6) := by
      set_option synthInstance.maxSize 2000 in decide +kernel
    obtain ⟨p, hp, h1, h2, h3, h4⟩ := key q
    refine ⟨p, hp, ?_, ?_⟩
    · rw [figPt, figPtLab_mod, figPtLab_mod (figSeg q).1, h1, h2]
    · rw [figPt, figPtLab_mod, figPtLab_mod (figSeg q).2, h3, h4]

/-! ### (1)：面 tri 2 に沿った座標 -/

/-- 面 tri 2 に沿った正規直交基底：u₀, u₁ は面に平行，u₂ は面に垂直。 -/
noncomputable def frame : Fin 3 → Space :=
  ![!₂[√3 / 6 * (-1 - goldenRatio), √3 / 6 * (2 - goldenRatio), √3 / 6 * (2 * goldenRatio - 1)],
    !₂[(goldenRatio - 1) / 2, -goldenRatio / 2, 1 / 2],
    !₂[1 / √3, 1 / √3, 1 / √3]]

/-- 座標で書いた内積。 -/
theorem inner_vec3 (a b c d e f : ℝ) :
    inner ℝ (!₂[a, b, c] : Space) !₂[d, e, f] = a * d + b * e + c * f := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- frame は正規直交基底をなす。 -/
theorem orthonormal_frame : Orthonormal ℝ frame := by
  have hφ := goldenRatio_sq
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [frame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, inner_vec3] <;>
    norm_num <;> field_simp <;> grind


/-- 座標で書いた内積（片方だけ成分表示）。 -/
theorem inner_vec3_left (a b c : ℝ) (y : Space) :
    inner ℝ (!₂[a, b, c] : Space) y = a * y 0 + b * y 1 + c * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- S₀ の座標。 -/
theorem Sfig_zero : Sfig 0 = !₂[1, 0, 0] := by simp [Sfig]

/-- S₁ の座標。 -/
theorem Sfig_one : Sfig 1 = !₂[1 / 2, √3 / 2, 0] := by
  simp [Sfig, cos_pi_div_three, sin_pi_div_three]

/-- S₂ の座標。 -/
theorem Sfig_two : Sfig 2 = !₂[-1 / 2, √3 / 2, 0] := by
  simp only [Sfig]
  push_cast
  rw [show (2 : ℝ) * π / 3 = π - π / 3 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_three,
    sin_pi_div_three]
  norm_num

/-- S₃ の座標。 -/
theorem Sfig_three : Sfig 3 = !₂[-1, 0, 0] := by
  simp only [Sfig]
  push_cast
  rw [show (3 : ℝ) * π / 3 = π by ring, cos_pi, sin_pi]

/-- S₄ の座標。 -/
theorem Sfig_four : Sfig 4 = !₂[-1 / 2, -(√3 / 2), 0] := by
  simp only [Sfig]
  push_cast
  rw [show (4 : ℝ) * π / 3 = π / 3 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_three,
    sin_pi_div_three]
  norm_num

/-- S₅ の座標。 -/
theorem Sfig_five : Sfig 5 = !₂[1 / 2, -(√3 / 2), 0] := by
  simp only [Sfig]
  push_cast
  rw [show (5 : ℝ) * π / 3 = (π - π / 3) + π by ring, cos_add_pi, sin_add_pi, cos_pi_sub,
    sin_pi_sub, cos_pi_div_three, sin_pi_div_three]
  norm_num

/-- 面 tri 2 に平行な 2 方向の座標は，(1) の図の点の 2/√3 倍。 -/
theorem inner_frame_ico (x : Fin 3 × Bool × Bool) :
    inner ℝ (frame 0) (ico x) = 2 / √3 * figPt x 0 ∧
      inner ℝ (frame 1) (ico x) = 2 / √3 * figPt x 1 := by
  have hφ := goldenRatio_sq
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have h5 : (1 + √5) / 2 = goldenRatio := rfl
  obtain ⟨k, s, t⟩ := x
  fin_cases k <;> cases s <;> cases t <;>
    simp only [frame, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_vec3_left, ico_apply, figPt, figLab, figPtLab, Hfig, h5, Sfig_zero, Sfig_one,
      Sfig_two, Sfig_three, Sfig_four, Sfig_five] <;>
    norm_num <;> constructor <;> field_simp <;> grind

/-- 面 tri 2 の 3 頂点は，面に垂直な方向の座標が等しい。 -/
theorem inner_frame_two_ico : inner ℝ (frame 2) (ico (0, true, true)) =
      inner ℝ (frame 2) (ico (1, true, true)) ∧
    inner ℝ (frame 2) (ico (1, true, true)) = inner ℝ (frame 2) (ico (2, true, true)) := by
  simp only [frame, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, inner_vec3_left,
    ico_apply]
  norm_num
  constructor <;> ring


/-- 長さを r 倍する線形写像が x 軸，y 軸方向を xy 平面に平行に移すなら，z 軸方向は z 軸に平行に移り，
z 座標を 0 にする操作と可換。 -/
theorem flat_comm (L : Space →ₗ[ℝ] Space) {r : ℝ} (hr : 0 < r) (hn : ∀ v, ‖L v‖ = r * ‖v‖)
    (h0 : L (EuclideanSpace.single 0 1) 2 = 0) (h1 : L (EuclideanSpace.single 1 1) 2 = 0)
    (v : Space) : flat (L v) = L (flat v) := by
  have hin : ∀ x y, inner ℝ (L x) (L y) = r ^ 2 * inner ℝ x y := by
    intro x y
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
      ← map_add, hn, hn, hn]
    ring
  set A := L (EuclideanSpace.single 0 1)
  set B := L (EuclideanSpace.single 1 1)
  set C := L (EuclideanSpace.single 2 1)
  have hco : ∀ x y : Space, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hAA := hin (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have hBB := hin (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  have hAB := hin (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hAC := hin (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
  have hBC := hin (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  simp only [hco] at hAA hBB hAB hAC hBC
  simp only [Fin.isValue, PiLp.single_eq_same, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
    PiLp.single_eq_of_ne, mul_zero, add_zero, Fin.reduceEq, zero_ne_one,
    zero_add] at hAA hBB hAB hAC hBC
  rw [h0] at hAA hAB hAC
  rw [h1] at hBB hAB hBC
  have hD : (A 0 * B 1 - A 1 * B 0) ^ 2 = r ^ 4 := by
    linear_combination (A 0 ^ 2 + A 1 ^ 2) * hBB + r ^ 2 * hAA - (A 0 * B 0 + A 1 * B 1) * hAB
  have hD0 : A 0 * B 1 - A 1 * B 0 ≠ 0 := by
    intro h
    rw [h] at hD
    have : 0 < r ^ 4 := by positivity
    linarith
  have hC0 : C 0 = 0 := by
    have : C 0 * (A 0 * B 1 - A 1 * B 0) = 0 := by
      linear_combination B 1 * hAC - A 1 * hBC
    simpa [hD0] using this
  have hC1 : C 1 = 0 := by
    have : C 1 * (A 0 * B 1 - A 1 * B 0) = 0 := by
      linear_combination A 0 * hBC - B 0 * hAC
    simpa [hD0] using this
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  have he : (!₂[0, 0, 1] : Space) = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [flat_apply, flat_apply, he, map_sub, map_smul]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_add, map_smul]
  ext i
  fin_cases i <;> simp [h0, h1, hC0, hC1, A, B, C]

/-- 面 tri 2 を xy 平面に平行な面に移す相似変換 h で頂点を移し，xy 平面へ移した点は，
(1) の図の点を等長変換で移したもの。 -/
theorem exists_frame (h : Space ≃ᵃ[ℝ] Space) {r : ℝ} (hr : 0 < r)
    (hd : ∀ x y, dist (h x) (h y) = r * dist x y) {c : ℝ} (hc : ∀ a ∈ tri 2, h (ico a) 2 = c) :
    ∃ g : Space ≃ᵃⁱ[ℝ] Space, ∀ x, flat (h (ico x)) = g ((r * (2 / √3)) • figPt x) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range frame) :=
    (orthonormal_frame.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  set ob := OrthonormalBasis.mk orthonormal_frame hsp
  have hob : ∀ y i, ob.repr y i = inner ℝ (frame i) y := fun y i ↦ by
    rw [ob.repr_apply_apply, OrthonormalBasis.coe_mk]
  have hfig2 : ∀ x, figPt x 2 = 0 := by
    intro x
    simp [figPt, figPtLab, Hfig, Sfig]
    split_ifs <;> simp
  -- 頂点の新しい座標
  have hP : ∀ x, flat (ob.repr (ico x)) = (2 / √3) • figPt x := by
    intro x
    ext i
    fin_cases i
    · simp [flat_apply, hob, (inner_frame_ico x).1]
    · simp [flat_apply, hob, (inner_frame_ico x).2]
    · simp [flat_apply, hfig2]
  let h₁ : Space ≃ᵃ[ℝ] Space := ob.repr.symm.toLinearEquiv.toAffineEquiv.trans h
  have hh₁ : ∀ x, h₁ (ob.repr (ico x)) = h (ico x) := fun x ↦ by
    simp [h₁]
  set L := h₁.linear
  have hL : ∀ y, h₁ y = L y + h₁ 0 := fun y ↦ by
    have := (h₁ : Space →ᵃ[ℝ] Space).linear_apply_vsub y 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [show L y = h₁ y - h₁ 0 from this]
    abel
  have hn : ∀ v, ‖L v‖ = r * ‖v‖ := fun v ↦ by
    rw [show L v = h₁ v - h₁ 0 by rw [hL v]; abel, ← dist_eq_norm]
    simp only [h₁, AffineEquiv.trans_apply]
    rw [hd, LinearEquiv.coe_toAffineEquiv]
    simp [dist_eq_norm]
  -- 面 tri 2 の頂点の差は xy 平面に平行に移る
  have hz : ∀ a b, a ∈ tri 2 → b ∈ tri 2 →
      L (ob.repr (ico a) - ob.repr (ico b)) 2 = 0 := by
    intro a b ha hb
    rw [map_sub, show L (ob.repr (ico a)) = h (ico a) - h₁ 0 by rw [← hh₁, hL]; abel,
      show L (ob.repr (ico b)) = h (ico b) - h₁ 0 by rw [← hh₁, hL]; abel]
    simp [hc a ha, hc b hb]
  have hd1 : ob.repr (ico (1, true, true)) - ob.repr (ico (2, true, true)) =
      (2 : ℝ) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;>
      simp [hob, (inner_frame_ico _).1, (inner_frame_ico _).2, inner_frame_two_ico.2, figPt,
        figLab, figPtLab, Sfig_two, Sfig_four]
    field_simp
    grind
  have hd0 : ob.repr (ico (0, true, true)) - ob.repr (ico (1, true, true)) =
      √3 • EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;>
      simp [hob, (inner_frame_ico _).1, (inner_frame_ico _).2, inner_frame_two_ico.1, figPt,
        figLab, figPtLab, Sfig_zero, Sfig_two]
    field_simp
    grind
  have h1 : L (EuclideanSpace.single 1 1) 2 = 0 := by
    have := hz (1, true, true) (2, true, true) (by decide) (by decide)
    rw [hd1, map_smul] at this
    simpa using this
  have h0 : L (EuclideanSpace.single 0 1) 2 = 0 := by
    have := hz (0, true, true) (1, true, true) (by decide) (by decide)
    rw [hd0, map_sub, map_smul] at this
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h1, sub_zero] at this
    simpa [hs0.ne'] using this
  -- 線形部分を 1/r 倍した等長変換
  let Q' : Space →ₗᵢ[ℝ] Space :=
    { toLinearMap := r⁻¹ • L.toLinearMap
      norm_map' := fun v ↦ by
        simp [norm_smul, hn, abs_of_pos hr, hr.ne'] }
  let Q := Q'.toLinearIsometryEquiv rfl
  have hQ : ∀ z, Q z = r⁻¹ • L z := fun z ↦ rfl
  let g := Q.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ Space (flat (h₁ 0)))
  refine ⟨g, fun x ↦ ?_⟩
  have hadd : ∀ a b : Space, flat (a + b) = flat a + flat b := by
    intro a b
    simp only [flat_apply, PiLp.add_apply]
    module
  rw [← hh₁, hL, hadd, show flat (L (ob.repr (ico x))) = L (flat (ob.repr (ico x))) from
    flat_comm L.toLinearMap hr (fun v ↦ hn v) h0 h1 _, hP]
  change _ = flat (h₁ 0) +ᵥ Q ((r * (2 / √3)) • figPt x)
  rw [hQ, map_smul, map_smul, smul_smul, vadd_eq_add, add_comm, ← mul_assoc,
    inv_mul_cancel₀ hr.ne', one_mul]

/-! ### 確率の計算 -/

/-- 確率は，面の番号の列のうち事象に入るものの割合。 -/
theorem prob_eq {I : Set Space} (e : Fin 20 ≃ Faces I) {n : ℕ} (E : (Fin n → Faces I) → Prop) :
    prob I n E = Nat.card {G : Fin n → Fin 20 // E (e ∘ G)} / 20 ^ n := by
  rw [prob, ← Nat.card_congr ((Equiv.arrowCongr (Equiv.refl (Fin n)) e).subtypeEquiv
    fun G ↦ Iff.rfl), ← Nat.card_congr (Equiv.arrowCongr (Equiv.refl (Fin n)) e),
    Nat.card_eq_fintype_card (α := Fin n → Fin 20), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  rfl

/-- d(F_i, F_j)（i < j）の値の集合は有限。 -/
theorem pairs_finite {n : ℕ} (g : Fin n → Fin n → ℕ) :
    {x | ∃ i j, ∃ (_ : i < j), g i j = x}.Finite :=
  (Set.finite_range fun p : Fin n × Fin n ↦ g p.1 p.2).subset
    (by rintro _ ⟨i, j, -, rfl⟩; exact ⟨(i, j), rfl⟩)

/-- n ≥ 2 なら，d(F_i, F_j)（i < j）の値の集合は空でない。 -/
theorem pairs_nonempty {n : ℕ} (hn : 2 ≤ n) (g : Fin n → Fin n → ℕ) :
    {x | ∃ i j, ∃ (_ : i < j), g i j = x}.Nonempty :=
  ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.lt_def], rfl⟩

/-- 最大値が c 以上であるのは，c 以上の値があるとき。 -/
theorem le_sSup_pairs_iff {n : ℕ} (hn : 2 ≤ n) (g : Fin n → Fin n → ℕ) (c : ℕ) :
    c ≤ sSup {x | ∃ i j, ∃ (_ : i < j), g i j = x} ↔ ∃ i j, i < j ∧ c ≤ g i j := by
  constructor
  · intro h
    obtain ⟨i, j, hij, hx⟩ := Nat.sSup_mem (pairs_nonempty hn g) (pairs_finite g).bddAbove
    exact ⟨i, j, hij, hx ▸ h⟩
  · rintro ⟨i, j, hij, hc⟩
    exact hc.trans (le_csSup (pairs_finite g).bddAbove ⟨i, j, hij, rfl⟩)

/-- 最大値が c 以下であるのは，すべての値が c 以下のとき。 -/
theorem sSup_pairs_le_iff {n : ℕ} (hn : 2 ≤ n) (g : Fin n → Fin n → ℕ) (c : ℕ) :
    sSup {x | ∃ i j, ∃ (_ : i < j), g i j = x} ≤ c ↔ ∀ i j, i < j → g i j ≤ c := by
  rw [csSup_le_iff (pairs_finite g).bddAbove (pairs_nonempty hn g)]
  constructor
  · intro h i j hij
    exact h _ ⟨i, j, hij, rfl⟩
  · rintro h _ ⟨i, j, hij, rfl⟩
    exact h i j hij

/-- 最小値が c 以上であるのは，すべての値が c 以上のとき。 -/
theorem le_sInf_pairs_iff {n : ℕ} (hn : 2 ≤ n) (g : Fin n → Fin n → ℕ) (c : ℕ) :
    c ≤ sInf {x | ∃ i j, ∃ (_ : i < j), g i j = x} ↔ ∀ i j, i < j → c ≤ g i j := by
  rw [le_csInf_iff (OrderBot.bddBelow _) (pairs_nonempty hn g)]
  constructor
  · intro h i j hij
    exact h _ ⟨i, j, hij, rfl⟩
  · rintro h _ ⟨i, j, hij, rfl⟩
    exact h i j hij

/-- 最小値は最大値以下。 -/
theorem sInf_pairs_le_sSup {n : ℕ} (hn : 2 ≤ n) (g : Fin n → Fin n → ℕ) :
    sInf {x | ∃ i j, ∃ (_ : i < j), g i j = x} ≤ sSup {x | ∃ i j, ∃ (_ : i < j), g i j = x} :=
  csInf_le_csSup (pairs_nonempty hn g) (OrderBot.bddBelow _) (pairs_finite g).bddAbove

/-- 面の番号の列 G に対する M は，表 dtab の値の最大値。 -/
theorem M_comp {I : Set Space} {e : Fin 20 ≃ Faces I} (he : ∀ i j, d I (e i) (e j) = dtab i j)
    {n : ℕ} (G : Fin n → Fin 20) :
    M I (e ∘ G) = sSup {x | ∃ i j, ∃ (_ : i < j), dtab (G i) (G j) = x} := by
  simp only [M, Function.comp_apply, he]

/-- 面の番号の列 G に対する m は，表 dtab の値の最小値。 -/
theorem m_comp {I : Set Space} {e : Fin 20 ≃ Faces I} (he : ∀ i j, d I (e i) (e j) = dtab i j)
    {n : ℕ} (G : Fin n → Fin 20) :
    m I (e ∘ G) = sInf {x | ∃ i j, ∃ (_ : i < j), dtab (G i) (G j) = x} := by
  simp only [m, Function.comp_apply, he]

/-- 2 個の組の数え上げ。 -/
theorem card_fin_two {α : Type*} [Fintype α] (P : α → α → Prop)
    [∀ a b, Decidable (P a b)] :
    Nat.card {G : Fin 2 → α // P (G 0) (G 1)} =
      (Finset.univ.filter fun p : α × α ↦ P p.1 p.2).card := by
  rw [Nat.card_congr ((finTwoArrowEquiv α).subtypeEquiv (p := fun G ↦ P (G 0) (G 1))
    (q := fun p ↦ P p.1 p.2) fun G ↦ Iff.rfl), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- (Fin 3 → α) と α × α × α の対応。 -/
def finThreeArrowEquiv (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun G := (G 0, G 1, G 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv G := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- (Fin 4 → α) と α × α × α × α の対応。 -/
def finFourArrowEquiv (α : Type*) : (Fin 4 → α) ≃ α × α × α × α where
  toFun G := (G 0, G 1, G 2, G 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv G := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- 3 個の組の数え上げ。 -/
theorem card_fin_three {α : Type*} [Fintype α] (P : α → α → α → Prop)
    [∀ a b c, Decidable (P a b c)] :
    Nat.card {G : Fin 3 → α // P (G 0) (G 1) (G 2)} =
      (Finset.univ.filter fun p : α × α × α ↦ P p.1 p.2.1 p.2.2).card := by
  rw [Nat.card_congr ((finThreeArrowEquiv α).subtypeEquiv (p := fun G ↦ P (G 0) (G 1) (G 2))
    (q := fun p ↦ P p.1 p.2.1 p.2.2) fun G ↦ Iff.rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- 4 個の組の数え上げ（最初の 2 個，3 個で条件を満たさない組を先に除く）。 -/
theorem card_fin_four {α : Type*} [Fintype α] (Q : α → α → Prop)
    (R : α → α → α → Prop) (S : α → α → α → α → Prop) [∀ a b, Decidable (Q a b)]
    [∀ a b c, Decidable (R a b c)] [∀ a b c d, Decidable (S a b c d)] :
    Nat.card {G : Fin 4 → α // Q (G 0) (G 1) ∧ R (G 0) (G 1) (G 2) ∧ S (G 0) (G 1) (G 2) (G 3)} =
      ∑ a, ∑ b, if Q a b then ∑ c, if R a b c then
        (Finset.univ.filter fun d ↦ S a b c d).card else 0 else 0 := by
  rw [Nat.card_congr ((finFourArrowEquiv α).subtypeEquiv
    (p := fun G ↦ Q (G 0) (G 1) ∧ R (G 0) (G 1) (G 2) ∧ S (G 0) (G 1) (G 2) (G 3))
    (q := fun p ↦ Q p.1 p.2.1 ∧ R p.1 p.2.1 p.2.2.1 ∧ S p.1 p.2.1 p.2.2.1 p.2.2.2) fun G ↦ Iff.rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hQ
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hR
    · rw [Finset.card_filter]
      simp [hQ, hR]
    · simp [hR]
  · simp [hQ]

/-- 不動点のない対合 σ をもつ有限集合 α から，同じ元も σ で移り合う 2 元も選ばずに n 個を順に選ぶ
方法は ∏_{i<n} (|α| - 2i) 通り。 -/
theorem card_avoid {α : Type*} [Fintype α] (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x ≠ x) (n : ℕ) :
    Nat.card {G : Fin n → α // ∀ i j, i < j → G i ≠ G j ∧ G j ≠ σ (G i)} =
      ∏ i ∈ Finset.range n, (Fintype.card α - 2 * i) := by
  classical
  have hsym : ∀ {n} (G : Fin n → α), (∀ i j, i < j → G i ≠ G j ∧ G j ≠ σ (G i)) ↔
      ∀ i j, i ≠ j → G i ≠ G j ∧ G i ≠ σ (G j) := by
    intro n G
    constructor
    · intro h i j hij
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · obtain ⟨h1, h2⟩ := h i j hlt
        exact ⟨h1, fun h3 ↦ h2 (by rw [h3, hσ])⟩
      · obtain ⟨h1, h2⟩ := h j i hlt
        exact ⟨Ne.symm h1, h2⟩
    · intro h i j hij
      exact ⟨(h i j hij.ne).1, (h j i hij.ne').2⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hsym)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    let T : (Fin n → α) → Finset α := fun G ↦ Finset.univ.image G ∪ Finset.univ.image (σ ∘ G)
    have hmemT : ∀ (G : Fin n → α) x, x ∈ T G ↔ ∃ j, x = G j ∨ x = σ (G j) := by
      intro G x
      simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Function.comp_apply]
      constructor
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        exacts [⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
      · rintro ⟨j, rfl | rfl⟩
        exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]
    have hcons : ∀ (x : α) (G : Fin n → α),
        (∀ i j, i ≠ j → (Fin.cons x G : Fin (n + 1) → α) i ≠ (Fin.cons x G : Fin (n + 1) → α) j ∧
          (Fin.cons x G : Fin (n + 1) → α) i ≠ σ ((Fin.cons x G : Fin (n + 1) → α) j)) ↔
        (∀ i j, i ≠ j → G i ≠ G j ∧ G i ≠ σ (G j)) ∧ x ∉ T G := by
      intro x G
      rw [hmemT]
      push Not
      constructor
      · intro h
        refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
        · simpa using h i.succ j.succ (fun h' ↦ hij (Fin.succ_injective _ h'))
        · simpa using h 0 j.succ (Fin.succ_ne_zero j).symm
      · rintro ⟨hG, hx⟩ i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => simpa using hx j
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact ⟨fun h ↦ (hx i).1 h.symm, fun h ↦ (hx i).2 (by rw [h, hσ])⟩
          | succ j => simpa using hG i j (fun h ↦ hij (h ▸ rfl))
    have hT : ∀ G : Fin n → α, (∀ i j, i ≠ j → G i ≠ G j ∧ G i ≠ σ (G j)) →
        (T G).card = 2 * n := by
      intro G hG
      have hinj : Function.Injective G := fun i j h ↦ by
        by_contra hij
        exact (hG i j hij).1 h
      have hσinj : Function.Injective σ := Function.LeftInverse.injective hσ
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hinj,
        Finset.card_image_of_injective _ (hσinj.comp hinj), Finset.card_univ, Fintype.card_fin]
      · ring
      · rw [Finset.disjoint_left]
        rintro _ hx hx'
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply] at hx hx'
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, hj⟩ := hx'
        by_cases hij : i = j
        · subst hij
          exact hfix _ hj
        · exact (hG i j hij).2 hj.symm
    let φ : {p : α × (Fin n → α) //
        (∀ i j, i ≠ j → p.2 i ≠ p.2 j ∧ p.2 i ≠ σ (p.2 j)) ∧ p.1 ∉ T p.2} ≃
        Σ G : {G : Fin n → α // ∀ i j, i ≠ j → G i ≠ G j ∧ G i ≠ σ (G j)},
        {x // x ∉ T G.1} :=
      { toFun := fun p ↦ ⟨⟨p.1.2, p.2.1⟩, ⟨p.1.1, p.2.2⟩⟩
        invFun := fun s ↦ ⟨(s.2.1, s.1.1), s.1.2, s.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr (((Fin.consEquiv fun _ ↦ α).subtypeEquiv fun _ ↦ Iff.rfl).symm.trans
      ((Equiv.subtypeEquivRight fun p : α × (Fin n → α) ↦ hcons p.1 p.2).trans φ)), Nat.card_sigma]
    have hfib : ∀ G : {G : Fin n → α // ∀ i j, i ≠ j → G i ≠ G j ∧ G i ≠ σ (G j)},
        Nat.card {x // x ∉ T G.1} = Fintype.card α - 2 * n := by
      intro G
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (Finset.mem_compl (s := T G.1)).symm),
        Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl, hT G.1 G.2]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- 表 dtab の値は 5 以下。 -/
theorem dtab_le_five (a b : Fin 20) : dtab a b ≤ 5 := by
  revert a b
  decide +kernel

/-- 表 dtab で距離 3 以上なのは，共通の頂点をもたない 2 面。 -/
theorem three_le_dtab_iff (a b : Fin 20) : 3 ≤ dtab a b ↔ Disjoint (tri a) (tri b) := by
  revert a b
  decide +kernel

/-- 各面の頂点は 3 個。 -/
theorem card_tri (a : Fin 20) : (tri a).card = 3 := by
  revert a
  decide +kernel

/-- 表 dtab で距離が 1 以上 4 以下なのは，同じ面でも対面でもない 2 面。 -/
theorem dtab_mem_Icc_iff (a b : Fin 20) : (1 ≤ dtab a b ∧ dtab a b ≤ 4) ↔ (a ≠ b ∧ b ≠ anti a) := by
  revert a b
  decide +kernel

/-- 対面の対面はもとの面。 -/
theorem anti_anti (a : Fin 20) : anti (anti a) = a := by
  revert a
  decide +kernel

/-- 対面はもとの面と異なる。 -/
theorem anti_ne (a : Fin 20) : anti a ≠ a := by
  revert a
  decide +kernel

/-- (1) I の1つの面が xy 平面と平行なとき，I' は，外周が正六角形 H₀H₁…H₅ で，その内部に
向きが互いに逆の2つの正三角形 S₀S₂S₄，S₁S₃S₅ が六芒星の形に重なり，各 S_k が外周の隣り合う
3頂点 H_{k-1}, H_k, H_{k+1} と線分で結ばれた図形と相似である。ここで S_k，H_k は xy 平面上の
原点中心・半径 1，(1 + √5)/2 の円周上で偏角 kπ/3 の点（偏角は 2π 周期なので H_{k+5} = H_{k-1}）。 -/
theorem part1 (I : Set Space) (hI : IsRegularIcosahedron I)
    (hF : ∃ F ∈ Faces I, ∃ c : ℝ, ∀ p ∈ F, p 2 = c) :
    let S : ℕ → Space := fun k ↦ !₂[cos (k * π / 3), sin (k * π / 3), 0]
    let H : ℕ → Space := fun k ↦ ((1 + √5) / 2) • S k
    ∃ r > (0 : ℝ), ∃ g : Space ≃ᵢ Space, shadow I = g '' (r • ⋃ k ∈ Finset.range 6,
      (segment ℝ (H k) (H (k + 1)) ∪ segment ℝ (S k) (S (k + 2)) ∪
        segment ℝ (S k) (H (k + 5)) ∪ segment ℝ (S k) (H k) ∪ segment ℝ (S k) (H (k + 1)))) := by
  intro S H
  change ∃ r > (0 : ℝ), ∃ g : Space ≃ᵢ Space, shadow I = g '' (r • ⋃ k ∈ Finset.range 6,
    (segment ℝ (Hfig k) (Hfig (k + 1)) ∪ segment ℝ (Sfig k) (Sfig (k + 2)) ∪
      segment ℝ (Sfig k) (Hfig (k + 5)) ∪ segment ℝ (Sfig k) (Hfig k) ∪
        segment ℝ (Sfig k) (Hfig (k + 1))))
  obtain ⟨F, hF, c, hc⟩ := hF
  have h0 := isRegularIcosahedron_ico
  obtain ⟨h, r, hr, hd, rfl⟩ := NyushiMath.regularIcosahedron_similar h0.1.1 h0.1.2 h0.2.1
    h0.2.2.1 h0.2.2.2 hI.1.1 hI.1.2 hI.2.1 hI.2.2.1 hI.2.2.2
  rw [faces_image, faces_ico] at hF
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hF
  beta_reduce at hc
  obtain ⟨T, hTI, hTi⟩ := exists_sym i
  let h' : Space ≃ᵃ[ℝ] Space := T.toLinearEquiv.toAffineEquiv.trans h
  have hh' : ∀ x, h' x = h (T x) := fun _ ↦ rfl
  have himg : ∀ X, h' '' X = h '' (T '' X) := fun X ↦ by
    rw [Set.image_image]
    rfl
  have hd' : ∀ x y, dist (h' x) (h' y) = r * dist x y := fun x y ↦ by
    rw [hh', hh', hd, T.dist_map]
  have hc' : ∀ a ∈ tri 2, h' (ico a) 2 = c := fun a ha ↦ hc _ (by
    rw [← hTi, ← himg]
    exact ⟨ico a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩, rfl⟩)
  obtain ⟨g, hg⟩ := exists_frame h' hr hd' hc'
  refine ⟨r * (2 / √3), by positivity, g.toIsometryEquiv, ?_⟩
  rw [← hTI, ← himg, shadow_image_ico, ← figure_eq]
  simp only [hg, Set.smul_set_iUnion, Set.image_iUnion]
  refine Set.iUnion_congr fun a ↦ Set.iUnion_congr fun b ↦ Set.iUnion_congr fun _ ↦ ?_
  rw [← Set.image_smul, Set.image_image, AffineIsometryEquiv.coe_toIsometryEquiv]
  rw [show (fun x ↦ g ((r * (2 / √3)) • x)) = (g.toAffineEquiv.toAffineMap.comp
    ((r * (2 / √3)) • LinearMap.id : Space →ₗ[ℝ] Space).toAffineMap) from rfl, image_segment]
  rfl

/-- (2) P₀ = 1/20，P₁ = 3/20，P₂ = 3/10，P₃ = 3/10，P₄ = 3/20，P₅ = 1/20 で，k ≥ 6 では P_k = 0。 -/
theorem part2 (I : Set Space) (hI : IsRegularIcosahedron I) :
    P I 0 = 1 / 20 ∧ P I 1 = 3 / 20 ∧ P I 2 = 3 / 10 ∧ P I 3 = 3 / 10 ∧ P I 4 = 3 / 20 ∧
      P I 5 = 1 / 20 ∧ ∀ k, 6 ≤ k → P I k = 0 := by
  obtain ⟨e, he⟩ := exists_equiv hI
  have key : ∀ k, P I k =
      ((Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ dtab p.1 p.2 = k).card : ℚ) / 400 := by
    intro k
    rw [P, prob_eq e]
    simp only [Function.comp_apply, he]
    have := card_fin_two fun a b : Fin 20 ↦ dtab a b = k
    rw [this]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [key, show (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ dtab p.1 p.2 = 0).card = 20 by
      decide +kernel]
    norm_num
  · rw [key, show (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ dtab p.1 p.2 = 1).card = 60 by
      decide +kernel]
    norm_num
  · rw [key, show (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ dtab p.1 p.2 = 2).card = 120 by
      decide +kernel]
    norm_num
  · rw [key, show (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ dtab p.1 p.2 = 3).card = 120 by
      decide +kernel]
    norm_num
  · rw [key, show (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ dtab p.1 p.2 = 4).card = 60 by
      decide +kernel]
    norm_num
  · rw [key, show (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ dtab p.1 p.2 = 5).card = 20 by
      decide +kernel]
    norm_num
  · rw [key, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ by
      have := dtab_le_five p.1 p.2
      omega)]
    simp

/-- (3) n = 3 のとき，M ≥ 3 となる確率は 33/40。 -/
theorem part3 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ M I F) = 33 / 40 := by
  obtain ⟨e, he⟩ := exists_equiv hI
  rw [prob_eq e]
  have h : ∀ G : Fin 3 → Fin 20, 3 ≤ M I (e ∘ G) ↔
      (3 ≤ dtab (G 0) (G 1) ∨ 3 ≤ dtab (G 0) (G 2) ∨ 3 ≤ dtab (G 1) (G 2)) := by
    intro G
    rw [M_comp he, le_sSup_pairs_iff (by norm_num)]
    constructor
    · rintro ⟨i, j, hij, h⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro (h | h | h)
      · exact ⟨0, 1, by decide, h⟩
      · exact ⟨0, 2, by decide, h⟩
      · exact ⟨1, 2, by decide, h⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
  have := card_fin_three fun a b c : Fin 20 ↦ 3 ≤ dtab a b ∨ 3 ≤ dtab a c ∨ 3 ≤ dtab b c
  rw [this, show (Finset.univ.filter fun p : Fin 20 × Fin 20 × Fin 20 ↦
    3 ≤ dtab p.1 p.2.1 ∨ 3 ≤ dtab p.1 p.2.2 ∨ 3 ≤ dtab p.2.1 p.2.2).card = 6600 by decide +kernel]
  norm_num

/-- (4) m ≥ 3 となる確率は，n = 3 のとき 3/40，n = 4 のとき 3/2000，n ≥ 5 のとき 0。 -/
theorem part4 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ m I F) = 3 / 40 ∧ prob I 4 (fun F ↦ 3 ≤ m I F) = 3 / 2000 ∧
      ∀ n, 5 ≤ n → prob I n (fun F ↦ 3 ≤ m I F) = 0 := by
  obtain ⟨e, he⟩ := exists_equiv hI
  refine ⟨?_, ?_, fun n hn ↦ ?_⟩
  · rw [prob_eq e]
    have h : ∀ G : Fin 3 → Fin 20, 3 ≤ m I (e ∘ G) ↔
        (3 ≤ dtab (G 0) (G 1) ∧ 3 ≤ dtab (G 0) (G 2) ∧ 3 ≤ dtab (G 1) (G 2)) := by
      intro G
      rw [m_comp he, le_sInf_pairs_iff (by norm_num)]
      constructor
      · intro h
        exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
      · rintro ⟨h1, h2, h3⟩ i j hij
        fin_cases i <;> fin_cases j <;> simp_all
    rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
    have := card_fin_three fun a b c : Fin 20 ↦ 3 ≤ dtab a b ∧ 3 ≤ dtab a c ∧ 3 ≤ dtab b c
    rw [this, show (Finset.univ.filter fun p : Fin 20 × Fin 20 × Fin 20 ↦
      3 ≤ dtab p.1 p.2.1 ∧ 3 ≤ dtab p.1 p.2.2 ∧ 3 ≤ dtab p.2.1 p.2.2).card = 600 by decide +kernel]
    norm_num
  · rw [prob_eq e]
    have h : ∀ G : Fin 4 → Fin 20, 3 ≤ m I (e ∘ G) ↔
        (3 ≤ dtab (G 0) (G 1) ∧ (3 ≤ dtab (G 0) (G 2) ∧ 3 ≤ dtab (G 1) (G 2)) ∧
          (3 ≤ dtab (G 0) (G 3) ∧ 3 ≤ dtab (G 1) (G 3) ∧ 3 ≤ dtab (G 2) (G 3))) := by
      intro G
      rw [m_comp he, le_sInf_pairs_iff (by norm_num)]
      constructor
      · intro h
        exact ⟨h 0 1 (by decide), ⟨h 0 2 (by decide), h 1 2 (by decide)⟩,
          ⟨h 0 3 (by decide), h 1 3 (by decide), h 2 3 (by decide)⟩⟩
      · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5, h6⟩⟩ i j hij
        fin_cases i <;> fin_cases j <;> simp_all
    rw [Nat.card_congr (Equiv.subtypeEquivRight h)]
    have := card_fin_four (fun a b : Fin 20 ↦ 3 ≤ dtab a b)
      (fun a b c ↦ 3 ≤ dtab a c ∧ 3 ≤ dtab b c)
      (fun a b c d ↦ 3 ≤ dtab a d ∧ 3 ≤ dtab b d ∧ 3 ≤ dtab c d)
    rw [this, show (∑ a : Fin 20, ∑ b : Fin 20, if 3 ≤ dtab a b then ∑ c : Fin 20,
      if 3 ≤ dtab a c ∧ 3 ≤ dtab b c then (Finset.univ.filter fun d ↦
        3 ≤ dtab a d ∧ 3 ≤ dtab b d ∧ 3 ≤ dtab c d).card else 0 else 0) = 240 by decide +kernel]
    norm_num
  · rw [prob_eq e]
    have : IsEmpty {G : Fin n → Fin 20 // 3 ≤ m I (e ∘ G)} := by
      constructor
      rintro ⟨G, hG⟩
      rw [m_comp he, le_sInf_pairs_iff (by omega)] at hG
      have hdisj : ∀ i j, i ≠ j → Disjoint (tri (G i)) (tri (G j)) := by
        intro i j hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact (three_le_dtab_iff _ _).mp (hG i j h)
        · exact ((three_le_dtab_iff _ _).mp (hG j i h)).symm
      have hcard := Finset.card_biUnion (s := Finset.univ) (t := fun i ↦ tri (G i))
        (fun i _ j _ hij ↦ hdisj i j hij)
      simp only [card_tri, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hcard
      have := Finset.card_le_univ (Finset.univ.biUnion fun i ↦ tri (G i))
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
      omega
    simp

/-- (5) 1 ≤ m ≤ M ≤ 4 となる確率は，n = 10 のとき 9!/10⁹，n ≥ 11 のとき 0。 -/
theorem part5 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 10 (fun F ↦ 1 ≤ m I F ∧ m I F ≤ M I F ∧ M I F ≤ 4) = Nat.factorial 9 / 10 ^ 9 ∧
      ∀ n, 11 ≤ n → prob I n (fun F ↦ 1 ≤ m I F ∧ m I F ≤ M I F ∧ M I F ≤ 4) = 0 := by
  obtain ⟨e, he⟩ := exists_equiv hI
  have key : ∀ n, 2 ≤ n → prob I n (fun F ↦ 1 ≤ m I F ∧ m I F ≤ M I F ∧ M I F ≤ 4) =
      ((∏ i ∈ Finset.range n, (20 - 2 * i) : ℕ) : ℚ) / 20 ^ n := by
    intro n hn
    rw [prob_eq e]
    have h : ∀ G : Fin n → Fin 20,
        (1 ≤ m I (e ∘ G) ∧ m I (e ∘ G) ≤ M I (e ∘ G) ∧ M I (e ∘ G) ≤ 4) ↔
          ∀ i j, i < j → G i ≠ G j ∧ G j ≠ anti (G i) := by
      intro G
      rw [m_comp he, M_comp he, le_sInf_pairs_iff hn, sSup_pairs_le_iff hn]
      simp only [sInf_pairs_le_sSup hn, true_and]
      constructor
      · rintro ⟨h1, h2⟩ i j hij
        exact (dtab_mem_Icc_iff _ _).mp ⟨h1 i j hij, h2 i j hij⟩
      · intro h
        exact ⟨fun i j hij ↦ ((dtab_mem_Icc_iff _ _).mpr (h i j hij)).1,
          fun i j hij ↦ ((dtab_mem_Icc_iff _ _).mpr (h i j hij)).2⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), card_avoid anti anti_anti anti_ne,
      Fintype.card_fin]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [key 10 (by norm_num)]
    norm_num [Finset.prod_range_succ, Nat.factorial]
  · rw [key n (by omega), Finset.prod_eq_zero (Finset.mem_range.mpr (show 10 < n by omega))
      (by norm_num)]
    simp

end NyushiMath.ScienceTokyo.Y2025.MedDent.Problem01
