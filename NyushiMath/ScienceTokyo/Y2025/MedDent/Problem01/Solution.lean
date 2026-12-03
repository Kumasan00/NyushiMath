module

public import Mathlib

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
移動するとき，横切る（通る点を含む）I の辺の本数の最小値。d(A, A) = 0 とする。 -/
noncomputable def d (I A B : Set Space) : ℕ :=
  if A = B then 0 else
    sInf {k | ∃ a ∈ intrinsicInterior ℝ A, ∃ b ∈ intrinsicInterior ℝ B, ∃ γ : Path a b,
      (∀ t, γ t ∈ frontier I \ Vertices I) ∧ {e ∈ Edges I | ∃ t, γ t ∈ e}.ncard = k}

/-- サイコロ I を n 回投げて，結果（i 回目に出た目に対応する面 F_i の列）が事象 E に入る確率。
すべての目が等しい確率で出るので，面の列はどれも同様に確からしい。 -/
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
  obtain ⟨l, rfl⟩ := hexp hne
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i ↦ l (v i))
  classical
  set J := Finset.univ.filter (fun i ↦ l (v i) = l (v i₀)) with hJ
  have hJs : {i | l (v i) = l (v i₀)} = ↑J := by ext; simp [J]
  rw [exposed_eq_convexHull v l i₀ hi₀, hJs] at hdim ⊢
  rw [affineSpan_convexHull, direction_affineSpan] at hdim
  -- 最大値は正（0 なら全頂点で最大になり，面が 3 次元になる）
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
  -- 最大を与える頂点は互いに隣り合う
  have hpair : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → inner ℝ (v x) (v y) = φ := by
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
  refine ⟨J, ?_, hpair, rfl⟩
  have hi₀J : i₀ ∈ J := by simp [J]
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
    have hpos : 0 < J.card := Finset.card_pos.mpr ⟨i₀, hi₀J⟩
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

/-- 正二十面体は存在する（以下の主定理の仮定が空でないことの確認）。 -/
theorem exists_isRegularIcosahedron : ∃ I, IsRegularIcosahedron I := by
  have hφ := goldenRatio_sq
  have hφ0 := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  set φ := goldenRatio
  let v : Fin 3 × Bool × Bool → Space := fun x ↦ WithLp.toLp 2 fun c ↦
    if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0
  have hv : ∀ x c, v x c = if c = x.1 + 1 then (if x.2.1 then 1 else -1) else
      if c = x.1 + 2 then (if x.2.2 then φ else -φ) else 0 := fun _ _ ↦ rfl
  have hinj := convexHull_image_injective hφ hφ0 hv
  refine ⟨convexHull ℝ (Set.range v), ⟨⟨Finset.univ.image v, by simp⟩, ?_⟩, ?_, ⟨2, ?_⟩, ?_⟩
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
  sorry

/-- (2) P₀ = 1/20，P₁ = 3/20，P₂ = 3/10，P₃ = 3/10，P₄ = 3/20，P₅ = 1/20 で，k ≥ 6 では P_k = 0。 -/
theorem part2 (I : Set Space) (hI : IsRegularIcosahedron I) :
    P I 0 = 1 / 20 ∧ P I 1 = 3 / 20 ∧ P I 2 = 3 / 10 ∧ P I 3 = 3 / 10 ∧ P I 4 = 3 / 20 ∧
      P I 5 = 1 / 20 ∧ ∀ k, 6 ≤ k → P I k = 0 := by
  sorry

/-- (3) n = 3 のとき，M ≥ 3 となる確率は 33/40。 -/
theorem part3 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ M I F) = 33 / 40 := by
  sorry

/-- (4) m ≥ 3 となる確率は，n = 3 のとき 3/40，n = 4 のとき 3/2000，n ≥ 5 のとき 0。 -/
theorem part4 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ m I F) = 3 / 40 ∧ prob I 4 (fun F ↦ 3 ≤ m I F) = 3 / 2000 ∧
      ∀ n, 5 ≤ n → prob I n (fun F ↦ 3 ≤ m I F) = 0 := by
  sorry

/-- (5) 1 ≤ m ≤ M ≤ 4 となる確率は，n = 10 のとき 9!/10⁹，n ≥ 11 のとき 0。 -/
theorem part5 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 10 (fun F ↦ 1 ≤ m I F ∧ m I F ≤ M I F ∧ M I F ≤ 4) = Nat.factorial 9 / 10 ^ 9 ∧
      ∀ n, 11 ≤ n → prob I n (fun F ↦ 1 ≤ m I F ∧ m I F ≤ M I F ∧ M I F ≤ 4) = 0 := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.MedDent.Problem01
