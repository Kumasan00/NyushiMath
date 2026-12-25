module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Polyhedron
import NyushiMath.Lib.Trigonometric

/-!
# 東京科学大学 2025年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/Medicine/Problem01/README.md)

多面体は座標空間の部分集合（立体）として扱い，その面・辺・頂点は凸集合の言葉
（2次元・1次元の露出面，端点）で定める。各面には目が1つずつ対応するので，
サイコロを n 回投げた結果は，i 回目に出た目に対応する面 F_i を並べた `Fin n → Faces I` で表す。
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.Medicine.Problem01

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
  obtain ⟨k, s, t⟩ := x
  obtain ⟨k', s', t'⟩ := y
  -- 座標を巡回させて，x の番号 k を 0 にしてよい（y の番号は k' - k になる）
  have hsh : ∀ (m : Fin 3) (s t : Bool) (c : Fin 3), v (m, s, t) c = v (0, s, t) (c - m) := by
    intro m s t c
    simp only [hv, zero_add, sub_eq_iff_eq_add, add_comm m]
  have hin : inner ℝ (v (k, s, t)) (v (k', s', t')) =
      inner ℝ (v (0, s, t)) (v (k' - k, s', t')) := by
    simp only [PiLp.inner_apply]
    refine Fintype.sum_equiv (Equiv.subRight k) _ _ fun c ↦ ?_
    rw [Equiv.subRight_apply, hsh k s t c, hsh k' s' t' c, hsh (k' - k) s' t' (c - k),
      sub_sub, add_sub_cancel]
  have e0 : k' = k ↔ k' - k = 0 := sub_eq_zero.symm
  have e1 : k' = k + 1 ↔ k' - k = 0 + 1 := by rw [zero_add, sub_eq_iff_eq_add, add_comm]
  have e2 : k' = k + 2 ↔ k' - k = 0 + 2 := by rw [zero_add, sub_eq_iff_eq_add, add_comm]
  have e3 : k = k' ↔ (0 : Fin 3) = k' - k := by rw [eq_comm, e0, eq_comm]
  simp only [hin, Prod.mk.injEq, e0, e1, e2, e3]
  generalize k' - k = d
  simp only [NyushiMath.inner_eq_fin_three, hv]
  fin_cases d <;> cases s <;> cases t <;> cases s' <;> cases t' <;>
    simp only [Fin.isValue, Fin.zero_eta, zero_add, zero_ne_one, ↓reduceIte, Fin.reduceEq, mul_zero,
      Bool.false_eq_true, mul_neg, mul_one, neg_neg, neg_mul, and_false, ne_eq,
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
  clear hv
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
  · clear h hv hφ hφ0
    obtain ⟨k, s, t⟩ := x
    obtain ⟨k', s', t'⟩ := y
    have f1 : ∀ m : Fin 3, m + 1 + 1 = m + 2 := by decide
    have f2 : ∀ m : Fin 3, m + 1 + 2 = m := by decide
    have f3 : ∀ m : Fin 3, m + 2 + 1 = m := by decide
    have f4 : ∀ m : Fin 3, m + 2 + 2 = m + 1 := by decide
    have n1 : ∀ m : Fin 3, m ≠ m + 1 ∧ m + 1 ≠ m := by decide
    have n2 : ∀ m : Fin 3, m ≠ m + 2 ∧ m + 2 ≠ m := by decide
    have n3 : ∀ m : Fin 3, m + 1 ≠ m + 2 ∧ m + 2 ≠ m + 1 := by decide
    rcases (show ∀ m m' : Fin 3, m = m' ∨ m' = m + 1 ∨ m' = m + 2 by decide) k k' with
      rfl | rfl | rfl
    · -- y = (k, s, ¬t)：共通の隣接頂点は (k + 2, ±1, s)
      refine ⟨(k + 2, true, s), (k + 2, false, s), ?_⟩
      simp only [ne_eq, f3, f4, n1, n2, n3, Prod.mk.injEq, false_and, true_and, and_true, or_false,
        false_or] at h1 h2 h3 ⊢
      revert h1 h2 h3
      cases s <;> cases t <;> cases s' <;> cases t' <;> decide
    · -- y = (k + 1, ¬t, t')：共通の隣接頂点は (k + 1, t, t')，(k + 2, t', s)
      refine ⟨(k + 1, t, t'), (k + 2, t', s), ?_⟩
      simp only [ne_eq, f1, f2, f3, f4, n1, n2, n3, Prod.mk.injEq, false_and, true_and, and_true,
        or_false, false_or, not_false_eq_true] at h1 h2 h3 ⊢
      revert h1 h2 h3
      cases s <;> cases t <;> cases s' <;> cases t' <;> decide
    · -- y = (k + 2, s', ¬s)：共通の隣接頂点は (k, ¬s, t)，(k + 1, t, s')
      refine ⟨(k, !s, t), (k + 1, t, s'), ?_⟩
      simp only [ne_eq, f1, f2, n1, n2, n3, Prod.mk.injEq, false_and, true_and, and_true, or_false,
        false_or, not_false_eq_true] at h1 h2 h3 ⊢
      revert h1 h2 h3
      cases s <;> cases t <;> cases s' <;> cases t' <;> decide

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
  intro hcd
  have hn := inner_self_v hφ hv
  have hba := (real_inner_comm (v a) (v b)).trans hab
  have hca := (real_inner_comm (v a) (v c)).trans hac
  have hda := (real_inner_comm (v a) (v d)).trans had
  have hcb := (real_inner_comm (v b) (v c)).trans hbc
  have hdb := (real_inner_comm (v b) (v d)).trans hbd
  have hdc := (real_inner_comm (v c) (v d)).trans hcd
  -- 互いの内積がすべて φ の 4 点は一次独立になるが，空間は 3 次元
  have hli : LinearIndependent ℝ ![v a, v b, v c, v d] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
    have h1 := congrArg (inner ℝ (v a)) hg
    have h2 := congrArg (inner ℝ (v b)) hg
    have h3 := congrArg (inner ℝ (v c)) hg
    have h4 := congrArg (inner ℝ (v d)) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hn, hab, hac, had, hbc,
      hbd, hcd, hba, hca, hda, hcb, hdb, hdc] at h1 h2 h3 h4
    have hS : (g 0 + g 1 + g 2 + g 3) * (4 * φ + 2) = 0 := by
      linear_combination h1 + h2 + h3 + h4
    have hS0 : g 0 + g 1 + g 2 + g 3 = 0 :=
      (mul_eq_zero.mp hS).resolve_right (by positivity)
    intro i
    fin_cases i
    · change g 0 = 0
      linear_combination (h1 - φ * hS0) / 2
    · change g 1 = 0
      linear_combination (h2 - φ * hS0) / 2
    · change g 2 = 0
      linear_combination (h3 - φ * hS0) / 2
    · change g 3 = 0
      linear_combination (h4 - φ * hS0) / 2
  have := hli.fintype_card_le_finrank
  simp at this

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

/-! ### 標準の正二十面体の面

面は 20 個の三角形 `tri i`（`i : Fin 20`，頂点の番号の組）の凸包である。 -/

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

/-- 頂点の番号の重み：頂点を (0, +, +)，(0, +, -)，(0, -, +)，(0, -, -)，(1, +, +)，… の順に
r = 0, 1, …, 11 と並べたとき，r 番目の頂点の重みは 2^(11 - r)。 -/
def vcode (x : Fin 3 × Bool × Bool) : ℕ :=
  2 ^ (11 - (4 * x.1.val + (if x.2.1 then 0 else 2) + (if x.2.2 then 0 else 1)))

/-- 面の一覧 tri i は頂点の辞書式順に並んでいる：頂点の重みの和は i について狭義減少。 -/
theorem strictAnti_tri : StrictAnti fun i ↦ ∑ x ∈ tri i, vcode x :=
  Fin.strictAnti_iff_succ_lt.mpr (by decide +kernel)

/-- 面の一覧 tri i は互いに異なる。 -/
theorem tri_injective : Function.Injective tri := fun _ _ h ↦
  strictAnti_tri.injective (congrArg (fun T ↦ ∑ x ∈ T, vcode x) h)

/-- 各面の頂点は 3 個。 -/
theorem card_tri (a : Fin 20) : (tri a).card = 3 := by
  revert a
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
  have hinj := tri_injective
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
      LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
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

/-! ### 正二十面体の対称性（辺の方向の軸のまわりの 180° 回転） -/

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
  obtain ⟨k, s, t⟩ := x
  fin_cases g <;>
  · rw [reflection_ico (by simp [axisPair, inner_v goldenRatio_sq ico_apply])]
    simp only [inner_v goldenRatio_sq ico_apply]
    -- 頂点の番号ごとに，内積と置換先の番号を先に計算してから座標を比べる
    fin_cases k <;> cases s <;> cases t <;>
    · simp +decide only [axisPair, perm, perm0, perm1, perm2, ↓reduceIte]
      ext c
      fin_cases c <;> simp [ico_apply] <;> grind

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

/-- 回転の列 word i は面 tri 2 を面 tri i に移す。 -/
theorem image_word (i : Fin 20) : (tri 2).image (permW (word i)) = tri i := by
  revert i
  decide +kernel

/-- 正二十面体の対称性：標準の正二十面体をそれ自身に移し，面 tri 2 を任意の面 tri i に移す
等長変換がある。 -/
theorem exists_sym (i : Fin 20) : ∃ S : Space ≃ₗᵢ[ℝ] Space,
    S '' convexHull ℝ (Set.range ico) = convexHull ℝ (Set.range ico) ∧
      S '' convexHull ℝ (ico '' ↑(tri 2)) = convexHull ℝ (ico '' ↑(tri i)) := by
  obtain ⟨S, hS⟩ := exists_isometry_permW (word i)
  have hsurj : Function.Surjective (permW (word i)) :=
    Finite.injective_iff_surjective.mp fun x y h ↦ ico_injective (S.injective (by rw [hS, hS, h]))
  have hconv : ∀ X, S '' convexHull ℝ X = convexHull ℝ (S '' X) := fun X ↦
    S.toLinearEquiv.toLinearMap.image_convexHull X
  have hico : ∀ X, S '' (ico '' X) = ico '' (permW (word i) '' X) := fun X ↦ by
    simp only [Set.image_image, hS]
  refine ⟨S, ?_, ?_⟩
  · rw [hconv, ← Set.image_univ, hico, Set.image_univ_of_surjective hsurj, Set.image_univ]
  · rw [hconv, hico, ← Finset.coe_image, image_word]

/-! ### 面の隣接グラフと対称性

辺を共有する面どうしを結んだグラフ `faceGraph` を考える。正二十面体の回転で面を移しても，
このグラフの距離は変わらない（`IsSym.dist_eq`）。回転で面 A = tri 2 を任意の面に移せるので
（`exists_isSym_two`），距離は A からの距離（`rowA`）だけからわかる。 -/

/-- 面 tri a と面 tri b が辺を共有する（2 頂点を共有する異なる面である）ことで結んだグラフ。 -/
def faceGraph : SimpleGraph (Fin 20) where
  Adj a b := a ≠ b ∧ (tri a ∩ tri b).card = 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- 面 tri a と面 tri b が辺を共有するかどうかは判定できる。 -/
instance : DecidableRel faceGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable (a ≠ b ∧ (tri a ∩ tri b).card = 2))

/-- 異なる 2 面の共通の頂点は高々 2 個。 -/
theorem card_tri_inter_le {a b : Fin 20} (hab : a ≠ b) : (tri a ∩ tri b).card ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ (tri a ∩ tri b).card := by omega
  have ha := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [card_tri]; exact h3)
  have hb := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [card_tri]; exact h3)
  exact hab (tri_injective (ha.symm.trans hb))

/-- 面の番号の写像 f が，頂点の番号の単射 τ から引き起こされる：τ は面 tri j を面 tri (f j) に移す。 -/
def IsSym (f : Fin 20 → Fin 20) : Prop :=
  ∃ τ : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool, Function.Injective τ ∧
    ∀ j, tri (f j) = (tri j).image τ

/-- 頂点の単射から引き起こされる面の写像は単射。 -/
theorem IsSym.injective {f : Fin 20 → Fin 20} (hf : IsSym f) : Function.Injective f := by
  obtain ⟨τ, hτ, h⟩ := hf
  intro a b hab
  apply tri_injective
  apply Finset.image_injective hτ
  rw [← h, ← h, hab]

/-- 頂点の単射から引き起こされる面の写像は全単射。 -/
theorem IsSym.bijective {f : Fin 20 → Fin 20} (hf : IsSym f) : Function.Bijective f :=
  Finite.injective_iff_bijective.mp hf.injective

/-- 頂点の単射から引き起こされる面の写像で，2 面の共通の頂点の個数は変わらない。 -/
theorem IsSym.card_inter {f : Fin 20 → Fin 20} (hf : IsSym f) (a b : Fin 20) :
    (tri (f a) ∩ tri (f b)).card = (tri a ∩ tri b).card := by
  obtain ⟨τ, hτ, h⟩ := hf
  rw [h, h, ← Finset.image_inter _ _ hτ, Finset.card_image_of_injective _ hτ]

/-- 頂点の単射から引き起こされる面の写像で，2 面が辺を共有するかどうかは変わらない。 -/
theorem IsSym.adj_iff {f : Fin 20 → Fin 20} (hf : IsSym f) (a b : Fin 20) :
    faceGraph.Adj (f a) (f b) ↔ faceGraph.Adj a b := by
  change (f a ≠ f b ∧ _) ↔ (a ≠ b ∧ _)
  rw [hf.injective.ne_iff, hf.card_inter]

/-- 頂点の単射から引き起こされる面の写像で，面どうしの距離は変わらない。 -/
theorem IsSym.dist_eq {f : Fin 20 → Fin 20} (hf : IsSym f) (a b : Fin 20) :
    faceGraph.dist (f a) (f b) = faceGraph.dist a b :=
  SimpleGraph.Iso.dist_eq (G := faceGraph) (H := faceGraph)
    { toEquiv := Equiv.ofBijective f hf.bijective, map_rel_iff' := hf.adj_iff _ _ } a b

/-- 頂点の単射から引き起こされる面の写像で，2 面が頂点を共有するかどうかは変わらない。 -/
theorem IsSym.nonempty_iff {f : Fin 20 → Fin 20} (hf : IsSym f) (a b : Fin 20) :
    (tri (f a) ∩ tri (f b)).Nonempty ↔ (tri a ∩ tri b).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, hf.card_inter]

/-- 面 A = tri 2 を動かさない，頂点の単射から引き起こされる面の写像で，A と頂点を共有するかどうかは
変わらない。 -/
theorem IsSym.nonempty_two_iff {f : Fin 20 → Fin 20} (hf : IsSym f) (hf2 : f 2 = 2) (c : Fin 20) :
    (tri 2 ∩ tri (f c)).Nonempty ↔ (tri 2 ∩ tri c).Nonempty := by
  rw [← hf.nonempty_iff 2 c, hf2]

/-- 頂点 x の対蹠点の番号。 -/
def vneg (x : Fin 3 × Bool × Bool) : Fin 3 × Bool × Bool := (x.1, !x.2.1, !x.2.2)

/-- 対蹠点の対蹠点はもとの頂点。 -/
theorem vneg_vneg (x : Fin 3 × Bool × Bool) : vneg (vneg x) = x := by
  simp [vneg]

/-- 頂点 ico (vneg x) は頂点 ico x の対蹠点。 -/
theorem ico_vneg (x : Fin 3 × Bool × Bool) : ico (vneg x) = -ico x :=
  v_antipode ico_apply x

/-- 面 tri i の対面（頂点を対蹠点に替えた面）の番号。 -/
def anti : Fin 20 → Fin 20 :=
  ![6, 5, 14, 13, 15, 1, 0, 11, 10, 12, 8, 7, 9, 3, 2, 4, 19, 18, 17, 16]

/-- 面 tri (anti j) は面 tri j の頂点を対蹠点に替えたもの。 -/
theorem tri_anti (j : Fin 20) : tri (anti j) = (tri j).image vneg := by
  revert j
  decide +kernel

/-- 対面をとる写像は頂点の単射（対蹠点をとる写像）から引き起こされる。 -/
theorem isSym_anti : IsSym anti :=
  ⟨vneg, Function.LeftInverse.injective vneg_vneg, tri_anti⟩

/-- 対面の対面はもとの面。 -/
theorem anti_anti (a : Fin 20) : anti (anti a) = a := tri_injective (by
  rw [tri_anti, tri_anti, Finset.image_image, show vneg ∘ vneg = id from funext vneg_vneg,
    Finset.image_id])

/-- 座標の巡回置換 (x, y, z) ↦ (z, x, y)（面 A = tri 2 の中心を通る軸のまわりの 120° 回転）による
頂点の番号の置換。 -/
def vcyc (x : Fin 3 × Bool × Bool) : Fin 3 × Bool × Bool := (x.1 + 1, x.2)

/-- 回転 vcyc による面の番号の置換。 -/
def cyc : Fin 20 → Fin 20 :=
  ![16, 17, 2, 10, 0, 18, 19, 3, 11, 1, 7, 13, 5, 8, 14, 6, 4, 9, 12, 15]

/-- 回転 vcyc は面 tri j を面 tri (cyc j) に移す。 -/
theorem tri_cyc (j : Fin 20) : tri (cyc j) = (tri j).image vcyc := by
  revert j
  decide +kernel

/-- 回転 cyc は頂点の単射から引き起こされる。 -/
theorem isSym_cyc : IsSym cyc :=
  ⟨vcyc, fun x y h ↦ by simpa [vcyc, Prod.ext_iff] using h, tri_cyc⟩

/-- 頂点を頂点に移す等長変換 S が引き起こす頂点の番号の写像 τ は，面の写像を引き起こし，
それは対面をとる操作と可換。 -/
theorem exists_isSym {τ : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool} (S : Space ≃ₗᵢ[ℝ] Space)
    (hS : ∀ x, S (ico x) = ico (τ x)) :
    ∃ f, IsSym f ∧ (∀ j, tri (f j) = (tri j).image τ) ∧ ∀ j, f (anti j) = anti (f j) := by
  have hτ : Function.Injective τ := fun x y h ↦ ico_injective (S.injective (by rw [hS, hS, h]))
  have hin : ∀ x y, inner ℝ (ico (τ x)) (ico (τ y)) = inner ℝ (ico x) (ico y) := fun x y ↦ by
    rw [← hS, ← hS, LinearIsometryEquiv.inner_map_map]
  have hneg : ∀ x, τ (vneg x) = vneg (τ x) := fun x ↦ ico_injective (by
    rw [ico_vneg, ← hS, ← hS, ico_vneg, map_neg])
  have hmem : ∀ j, ∃ i, tri i = (tri j).image τ := by
    intro j
    have hj : tri j ∈ {T : Finset (Fin 3 × Bool × Bool) | T.card = 3 ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (ico x) (ico y) = goldenRatio} := by
      rw [triangles_eq]
      exact ⟨j, rfl⟩
    have : (tri j).image τ ∈ {T : Finset (Fin 3 × Bool × Bool) | T.card = 3 ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (ico x) (ico y) = goldenRatio} := by
      refine ⟨by rw [Finset.card_image_of_injective _ hτ, hj.1], ?_⟩
      simp only [Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [hin]
      exact hj.2 x hx y hy fun h ↦ hxy (h ▸ rfl)
    rwa [triangles_eq] at this
  choose f hf using hmem
  refine ⟨f, ⟨τ, hτ, hf⟩, hf, fun j ↦ tri_injective ?_⟩
  rw [hf, tri_anti, tri_anti, hf, Finset.image_image, Finset.image_image]
  congr 1
  funext x
  exact hneg x

/-- 面 A = tri 2 を任意の面 a に移し，対面をとる操作と可換な面の写像（正二十面体の回転）がある。 -/
theorem exists_isSym_two (a : Fin 20) :
    ∃ f, IsSym f ∧ f 2 = a ∧ ∀ j, f (anti j) = anti (f j) := by
  obtain ⟨S, hS⟩ := exists_isometry_permW (word a)
  obtain ⟨f, hf, htri, hanti⟩ := exists_isSym S hS
  exact ⟨f, hf, tri_injective (by rw [htri, image_word]), hanti⟩

/-- 任意の 2 面 a, b は，対面をとる操作と可換な面の写像 f で，面 A = tri 2 と面 c から移る。 -/
theorem exists_sym_pair (a b : Fin 20) :
    ∃ f c, IsSym f ∧ a = f 2 ∧ b = f c ∧ anti b = f (anti c) := by
  obtain ⟨f, hf, h2, hanti⟩ := exists_isSym_two a
  obtain ⟨c, rfl⟩ := hf.bijective.2 b
  exact ⟨f, c, hf, h2.symm, rfl, (hanti c).symm⟩

/-! ### 正二十面体の存在（各頂点に集まる面の個数） -/

/-- 全単射 f で移した条件を満たすものの個数は，もとの条件を満たすものの個数に等しい。 -/
theorem card_filter_comp {α : Type*} [Fintype α] {f : α → α} (hf : Function.Bijective f)
    (Q : α → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun c ↦ Q (f c)).card = (Finset.univ.filter Q).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.ofBijective f hf).subtypeEquiv fun _ ↦ Iff.rfl)

/-- 頂点の単射 τ が面の写像 f を引き起こすとき，頂点 τ y を含む面の個数は，頂点 y を含む面の個数に
等しい。 -/
theorem card_mem_tri_map {τ : Fin 3 × Bool × Bool → Fin 3 × Bool × Bool}
    (hτ : Function.Injective τ) {f : Fin 20 → Fin 20} (hf : Function.Bijective f)
    (htri : ∀ j, tri (f j) = (tri j).image τ) (y : Fin 3 × Bool × Bool) :
    (Finset.univ.filter fun j ↦ τ y ∈ tri j).card =
      (Finset.univ.filter fun j ↦ y ∈ tri j).card := by
  rw [← card_filter_comp hf]
  simp only [htri, hτ.mem_finset_image]

/-- 各頂点 x を含む面の 1 つ tri (faceOf x)。 -/
def faceOf : Fin 3 × Bool × Bool → Fin 20
  | (0, true, true) => 0
  | (0, true, false) => 5
  | (0, false, true) => 0
  | (0, false, false) => 5
  | (1, true, true) => 0
  | (1, true, false) => 1
  | (1, false, true) => 5
  | (1, false, false) => 6
  | (2, true, true) => 2
  | (2, true, false) => 10
  | (2, false, true) => 3
  | (2, false, false) => 11

/-- 頂点 x は面 tri (faceOf x) に含まれる。 -/
theorem mem_faceOf (x : Fin 3 × Bool × Bool) : x ∈ tri (faceOf x) := by
  revert x
  decide +kernel

/-- 各頂点を含む面は 5 個。 -/
theorem card_mem_tri (x : Fin 3 × Bool × Bool) :
    (Finset.univ.filter fun j ↦ x ∈ tri j).card = 5 := by
  -- x を含む面は回転で面 tri 2 から移るので，x は tri 2 の頂点 y から移る
  obtain ⟨i, hi⟩ : ∃ i, x ∈ tri i := ⟨faceOf x, mem_faceOf x⟩
  obtain ⟨S, hS⟩ := exists_isometry_permW (word i)
  obtain ⟨f, hf, htri, -⟩ := exists_isSym S hS
  have hπ : Function.Injective (permW (word i)) := fun a b h ↦
    ico_injective (S.injective (by rw [hS, hS, h]))
  have hx : x ∈ (tri 2).image (permW (word i)) := by
    rwa [image_word]
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  rw [card_mem_tri_map hπ hf.bijective htri]
  -- tri 2 の 3 頂点は回転 vcyc で移り合う
  have hcyc := card_mem_tri_map (fun a b h ↦ by simpa [vcyc, Prod.ext_iff] using h)
    isSym_cyc.bijective tri_cyc
  have h0 : (Finset.univ.filter fun j ↦ (0, true, true) ∈ tri j).card = 5 := by
    decide +kernel
  have h2 : ∀ y ∈ tri 2, y = (0, true, true) ∨ y = vcyc (0, true, true) ∨
      y = vcyc (vcyc (0, true, true)) := by
    decide +kernel
  rcases h2 y hy with rfl | rfl | rfl
  · exact h0
  · rw [hcyc]
    exact h0
  · rw [hcyc, hcyc]
    exact h0

/-- 各頂点を含む，互いに隣り合う 3 頂点の組は 5 個。 -/
theorem ncard_triangles_mem (x : Fin 3 × Bool × Bool) :
    {T : Finset (Fin 3 × Bool × Bool) | (T.card = 3 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (ico x) (ico y) = goldenRatio) ∧ x ∈ T}.ncard = 5 := by
  have : {T : Finset (Fin 3 × Bool × Bool) | (T.card = 3 ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → inner ℝ (ico x) (ico y) = goldenRatio) ∧ x ∈ T} =
        tri '' ↑(Finset.univ.filter fun j ↦ x ∈ tri j) := by
    ext T
    constructor
    · rintro ⟨hT, hx⟩
      obtain ⟨j, rfl⟩ := (Set.ext_iff.mp triangles_eq T).mp hT
      exact ⟨j, by simpa using hx, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Set.ext_iff.mp triangles_eq (tri j)).mpr ⟨j, rfl⟩, by simpa using hj⟩
  rw [this, Set.ncard_image_of_injective _ tri_injective, Set.ncard_coe_finset, card_mem_tri]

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
    rw [this, Set.ncard_image_of_injective _ hinj]
    exact ncard_triangles_mem x

/-- 正二十面体は存在する（以下の主定理の仮定が空でないことの確認）。 -/
theorem exists_isRegularIcosahedron : ∃ I, IsRegularIcosahedron I :=
  ⟨_, isRegularIcosahedron_ico⟩

/-! ### 面 A = tri 2 からの距離

正二十面体の 12 頂点は，A の 3 頂点，対面 A* = tri 14 の 3 頂点，残りの 6 頂点に分かれる。
A からの距離は，A と共有する頂点が 3, 2, 1 個なら 0, 1, 2，A と頂点を共有せず A* と共有する頂点が
1, 2, 3 個なら 3, 4, 5 である。 -/

/-- 面 j が A = tri 2 と共有する頂点が a 個，A* = tri 14 と共有する頂点が b 個のとき，
a > 0 なら 3 - a，a = 0 なら 2 + b（A からの距離を与える，`dist_two`）。 -/
def rowA (j : Fin 20) : ℕ :=
  if 0 < (tri j ∩ tri 2).card then 3 - (tri j ∩ tri 2).card else 2 + (tri j ∩ tri 14).card

/-- 各面は，A の頂点と A* の頂点を同時には含まず，A の頂点を含まなければ A* の頂点を含む。 -/
theorem card_inter_two_fourteen (j : Fin 20) :
    ((tri j ∩ tri 2).card = 0 ∨ (tri j ∩ tri 14).card = 0) ∧
      ((tri j ∩ tri 2).card = 0 → 1 ≤ (tri j ∩ tri 14).card) := by
  revert j
  decide +kernel

/-- 2 点を共有する 3 点集合 X, Y について，集合 P と共通の点の個数は，X のほうが Y より
高々 1 しか多くない。 -/
theorem card_inter_le_succ {α : Type*} [DecidableEq α] {X Y : Finset α} (hX : X.card = 3)
    (hXY : (X ∩ Y).card = 2) (P : Finset α) : (X ∩ P).card ≤ (Y ∩ P).card + 1 := by
  have h1 : X ∩ P ⊆ (Y ∩ P) ∪ (X \ Y) := by
    intro x hx
    rw [Finset.mem_inter] at hx
    by_cases hy : x ∈ Y
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hx.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hy⟩)
  have h2 := Finset.card_sdiff_add_card_inter X Y
  calc (X ∩ P).card ≤ ((Y ∩ P) ∪ (X \ Y)).card := Finset.card_le_card h1
    _ ≤ (Y ∩ P).card + (X \ Y).card := Finset.card_union_le _ _
    _ = (Y ∩ P).card + 1 := by omega

/-- 辺を共有する面へ移ると，rowA の値は高々 1 しか増えない。 -/
theorem rowA_le_succ {x y : Fin 20} (h : faceGraph.Adj x y) : rowA y ≤ rowA x + 1 := by
  have hyx : (tri y ∩ tri x).card = 2 := by rw [Finset.inter_comm]; exact h.2
  have h1 := card_inter_le_succ (card_tri x) h.2 (tri 2)
  have h2 := card_inter_le_succ (card_tri y) hyx (tri 2)
  have h3 := card_inter_le_succ (card_tri x) h.2 (tri 14)
  have h4 := card_inter_le_succ (card_tri y) hyx (tri 14)
  have h5 := card_inter_two_fourteen x
  have h6 := card_inter_two_fourteen y
  have h7 : (tri x ∩ tri 2).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_tri x).le
  have h8 : (tri y ∩ tri 2).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_tri y).le
  unfold rowA
  split_ifs <;> omega

/-- 幅優先探索の親：A 以外の面 y に対し，A からの距離が 1 小さく y と辺を共有する面。 -/
def par : Fin 20 → Fin 20 :=
  ![2, 0, 2, 4, 2, 7, 5, 16, 9, 4, 0, 1, 10, 17, 6, 12, 2, 16, 3, 11]

/-- A 以外の各面 y は，rowA の値が 1 小さい面 par y と辺を共有する。 -/
theorem par_spec (y : Fin 20) (hy : 0 < rowA y) :
    faceGraph.Adj (par y) y ∧ rowA (par y) + 1 = rowA y := by
  revert y
  decide +kernel

/-- rowA の値が 0 なのは面 A だけ。 -/
theorem rowA_eq_zero_iff (y : Fin 20) : rowA y = 0 ↔ y = 2 := by
  revert y
  decide +kernel

/-- 面 A = tri 2 から面 j までの距離は rowA j。 -/
theorem dist_two (j : Fin 20) : faceGraph.dist 2 j = rowA j :=
  dist_eq_of_lipschitz faceGraph 2 rowA rowA_eq_zero_iff (fun _ _ h ↦ rowA_le_succ h)
    (fun y hy ↦ ⟨par y, par_spec y hy⟩) j

/-- A から距離 0, 1, 2, 3, 4, 5 の面はそれぞれ 1, 3, 6, 6, 3, 1 個。 -/
theorem card_rowA :
    (Finset.univ.filter fun c ↦ rowA c = 0).card = 1 ∧
      (Finset.univ.filter fun c ↦ rowA c = 1).card = 3 ∧
      (Finset.univ.filter fun c ↦ rowA c = 2).card = 6 ∧
      (Finset.univ.filter fun c ↦ rowA c = 3).card = 6 ∧
      (Finset.univ.filter fun c ↦ rowA c = 4).card = 3 ∧
      (Finset.univ.filter fun c ↦ rowA c = 5).card = 1 := by
  decide +kernel

/-- 面 c と対面 anti c の，A からの距離の和は 5。 -/
theorem rowA_add_rowA_anti (c : Fin 20) : rowA c + rowA (anti c) = 5 := by
  revert c
  decide +kernel

/-- A からの距離が 2 以下なのは，A と頂点を共有する面。 -/
theorem rowA_le_two_iff (c : Fin 20) : rowA c ≤ 2 ↔ (tri 2 ∩ tri c).Nonempty := by
  rw [Finset.inter_comm, ← Finset.card_pos]
  have := (card_inter_two_fourteen c).2
  unfold rowA
  split_ifs <;> constructor <;> intro <;> omega

/-! ### 一般の 2 面の距離

対称性より X = A としてよいので，`rowA` の性質から次がわかる。 -/

/-- d(X, Y) + d(X, Y*) = 5（Y* は Y の対面）。 -/
theorem dist_add_dist_anti (a b : Fin 20) :
    faceGraph.dist a b + faceGraph.dist a (anti b) = 5 := by
  obtain ⟨f, c, hf, rfl, rfl, h⟩ := exists_sym_pair a b
  rw [h, hf.dist_eq, hf.dist_eq, dist_two, dist_two, rowA_add_rowA_anti]

/-- d(X, Y) ≤ 2 となるのは，X と Y が頂点を共有するとき。 -/
theorem dist_le_two_iff (a b : Fin 20) :
    faceGraph.dist a b ≤ 2 ↔ (tri a ∩ tri b).Nonempty := by
  obtain ⟨f, c, hf, rfl, rfl, -⟩ := exists_sym_pair a b
  rw [hf.dist_eq, hf.nonempty_iff, dist_two, rowA_le_two_iff]

/-- d(X, Y) ≥ 3 となるのは，X と Y が頂点を共有しないとき。 -/
theorem three_le_dist_iff (a b : Fin 20) :
    3 ≤ faceGraph.dist a b ↔ Disjoint (tri a) (tri b) := by
  rw [← not_iff_not, not_le, Nat.lt_succ_iff, dist_le_two_iff,
    Finset.not_disjoint_iff_nonempty_inter]

/-- d(X, Y*) ≥ 3 となるのは，X と Y が頂点を共有するとき。 -/
theorem three_le_dist_anti_iff (a b : Fin 20) :
    3 ≤ faceGraph.dist a (anti b) ↔ (tri a ∩ tri b).Nonempty := by
  rw [← dist_le_two_iff]
  have := dist_add_dist_anti a b
  constructor <;> intro <;> omega

/-- d(X, Y) = 0 となるのは X = Y のとき。 -/
theorem dist_eq_zero_iff (a b : Fin 20) : faceGraph.dist a b = 0 ↔ a = b := by
  obtain ⟨f, c, hf, rfl, rfl, -⟩ := exists_sym_pair a b
  rw [hf.dist_eq, dist_two, rowA_eq_zero_iff, hf.injective.eq_iff, eq_comm]

/-- 対面はもとの面と異なる。 -/
theorem anti_ne (a : Fin 20) : anti a ≠ a := by
  intro h
  have := dist_add_dist_anti a a
  rw [h, SimpleGraph.dist_self] at this
  omega

/-- 1 ≤ d(X, Y) ≤ 4 となるのは，Y が X とも X の対面とも異なるとき。 -/
theorem dist_mem_Icc_iff (a b : Fin 20) :
    (1 ≤ faceGraph.dist a b ∧ faceGraph.dist a b ≤ 4) ↔ (a ≠ b ∧ b ≠ anti a) := by
  have h5 := dist_add_dist_anti a b
  have h0 := dist_eq_zero_iff a b
  have h0' := dist_eq_zero_iff a (anti b)
  constructor
  · rintro ⟨h1, h4⟩
    refine ⟨fun h ↦ by have := h0.mpr h; omega, fun h ↦ ?_⟩
    have := h0'.mpr (by rw [h, anti_anti])
    omega
  · rintro ⟨hab, hb⟩
    have h1 : faceGraph.dist a b ≠ 0 := fun h ↦ hab (h0.mp h)
    have h2 : faceGraph.dist a (anti b) ≠ 0 := fun h ↦ hb (by rw [h0'.mp h, anti_anti])
    omega

/-! ### 一般の正二十面体の面と距離 d -/

/-- 凸多面体の表面上の最短経路と面の隣接：へこみのない多面体 I の 2 つの面 A, B について，
I の表面上を A の内部（相対内部）の点から B の内部の点へ，I の頂点を通らずに移動するとき，
通る I の辺の本数の最小値は，I の面を頂点とし，共通部分が辺である 2 面を結んだグラフにおける
A と B の距離に等しい。受験で証明なしに使われる事実で，証明は未完（`sorry`）。 -/
theorem sInf_ncard_edges_eq_dist {I : Set Space} (hI : IsConvexPolyhedron I) {A B : Set Space}
    (hA : A ∈ Faces I) (hB : B ∈ Faces I) :
    sInf {k | ∃ a ∈ intrinsicInterior ℝ A, ∃ b ∈ intrinsicInterior ℝ B, ∃ γ : Path a b,
      (∀ t, γ t ∈ frontier I \ Vertices I) ∧ {e ∈ Edges I | ∃ t, γ t ∈ e}.ncard = k} =
      (SimpleGraph.fromRel fun F G : Faces I ↦
        Module.finrank ℝ (affineSpan ℝ (F.val ∩ G.val)).direction = 1).dist ⟨A, hA⟩ ⟨B, hB⟩ := by
  sorry

/-- 正二十面体 I の面は Fin 20 で番号付けでき，面どうしの d はグラフ faceGraph の距離で与えられる。 -/
theorem exists_equiv {I : Set Space} (hI : IsRegularIcosahedron I) :
    ∃ e : Fin 20 ≃ Faces I, ∀ i j, d I (e i) (e j) = faceGraph.dist i j := by
  have h0 := isRegularIcosahedron_ico
  obtain ⟨h, -, -, -, rfl⟩ := NyushiMath.regularIcosahedron_similar h0.1.1 h0.1.2 h0.2.1 h0.2.2.1
    h0.2.2.2 hI.1.1 hI.1.2 hI.2.1 hI.2.2.1 hI.2.2.2
  set E : Fin 20 → Set Space := fun i ↦ h '' convexHull ℝ (ico '' ↑(tri i)) with hE
  have hfaces : Faces (h '' convexHull ℝ (Set.range ico)) = Set.range E := by
    rw [faces_image, faces_ico, ← Set.range_comp]
    rfl
  have hEinj : Function.Injective E := fun i j hij ↦
    tri_injective (convexHull_image_injective goldenRatio_sq goldenRatio_pos ico_apply
      ((Set.image_injective.mpr h.injective) hij))
  have hEmem : ∀ i, E i ∈ Faces (h '' convexHull ℝ (Set.range ico)) := fun i ↦ hfaces ▸ ⟨i, rfl⟩
  let e : Fin 20 ≃ Faces (h '' convexHull ℝ (Set.range ico)) :=
    Equiv.ofBijective (fun i ↦ ⟨E i, hEmem i⟩) ⟨fun i j hij ↦ hEinj (congrArg Subtype.val hij),
      fun F ↦ by
        obtain ⟨i, hi⟩ : (F : Set Space) ∈ Set.range E := by
          rw [← hfaces]
          exact F.property
        exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨e, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [d, ↓reduceIte, SimpleGraph.dist_self]
  have hne : (e i : Set Space) ≠ e j := fun h' ↦ hij (hEinj h')
  simp only [d, hne, ↓reduceIte]
  set G := SimpleGraph.fromRel fun F G : Faces (h '' convexHull ℝ (Set.range ico)) ↦
    Module.finrank ℝ (affineSpan ℝ (F.val ∩ G.val)).direction = 1 with hG
  refine (sInf_ncard_edges_eq_dist hI.1 (e i).property (e j).property).trans ?_
  change G.dist (e i) (e j) = faceGraph.dist i j
  have hr : ∀ a b, a ≠ b → (Module.finrank ℝ (affineSpan ℝ ((e a : Set Space) ∩ e b)).direction = 1
      ↔ (tri a ∩ tri b).card = 2) := by
    intro a b hab
    change Module.finrank ℝ (affineSpan ℝ (E a ∩ E b)).direction = 1 ↔ _
    rw [hE, ← Set.image_inter h.injective, finrank_direction_image, inter_tri]
    exact finrank_convexHull_ico _ (card_tri_inter_le hab)
  have hadj : ∀ a b, G.Adj (e a) (e b) ↔ faceGraph.Adj a b := by
    intro a b
    rw [hG, SimpleGraph.fromRel_adj, e.injective.ne_iff]
    change _ ↔ a ≠ b ∧ (tri a ∩ tri b).card = 2
    constructor
    · rintro ⟨hab, h1 | h1⟩
      · exact ⟨hab, (hr a b hab).mp h1⟩
      · exact ⟨hab, by rw [Finset.inter_comm]; exact (hr b a (Ne.symm hab)).mp h1⟩
    · rintro ⟨hab, h1⟩
      exact ⟨hab, Or.inl ((hr a b hab).mpr h1)⟩
  exact SimpleGraph.Iso.dist_eq (G := faceGraph) (H := G)
    { toEquiv := e, map_rel_iff' := hadj _ _ } i j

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
  have hnb : ∀ a, ∃ b, inner ℝ (ico a) (ico b) = goldenRatio := fun a ↦
    ⟨(a.1, !a.2.1, a.2.2), (inner_eq_iff goldenRatio_sq goldenRatio_pos ico_apply _ _).mpr
      (Or.inl ⟨rfl, by simp, rfl⟩)⟩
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
      refine ⟨k, k.isLt, ?_⟩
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

/-- frame は正規直交基底をなす。 -/
theorem orthonormal_frame : Orthonormal ℝ frame := by
  have hφ := goldenRatio_sq
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [frame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      NyushiMath.vec_inner_fin_three] <;>
    norm_num <;> field_simp <;> grind


/-- S₀ の座標。 -/
theorem Sfig_zero : Sfig 0 = !₂[1, 0, 0] := by simp [Sfig]

/-- S₁ の座標。 -/
theorem Sfig_one : Sfig 1 = !₂[1 / 2, √3 / 2, 0] := by
  simp [Sfig, cos_pi_div_three, sin_pi_div_three]

/-- S₂ の座標。 -/
theorem Sfig_two : Sfig 2 = !₂[-1 / 2, √3 / 2, 0] := by
  simp only [Sfig]
  push_cast
  rw [NyushiMath.cos_two_pi_div_three, NyushiMath.sin_two_pi_div_three]

/-- S₃ の座標。 -/
theorem Sfig_three : Sfig 3 = !₂[-1, 0, 0] := by
  simp only [Sfig]
  push_cast
  rw [show (3 : ℝ) * π / 3 = π by ring, cos_pi, sin_pi]

/-- S₄ の座標。 -/
theorem Sfig_four : Sfig 4 = !₂[-1 / 2, -(√3 / 2), 0] := by
  simp only [Sfig]
  push_cast
  rw [NyushiMath.cos_four_pi_div_three, NyushiMath.sin_four_pi_div_three]
  norm_num

/-- S₅ の座標。 -/
theorem Sfig_five : Sfig 5 = !₂[1 / 2, -(√3 / 2), 0] := by
  simp only [Sfig]
  push_cast
  rw [NyushiMath.cos_five_pi_div_three, NyushiMath.sin_five_pi_div_three]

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
      NyushiMath.inner_eq_fin_three, ico_apply, figPt, figLab, figPtLab, Hfig, h5, Sfig_zero,
      Sfig_one, Sfig_two, Sfig_three, Sfig_four, Sfig_five] <;>
    norm_num <;> constructor <;> field_simp <;> grind

/-- 面 tri 2 の 3 頂点は，面に垂直な方向の座標が等しい。 -/
theorem inner_frame_two_ico : inner ℝ (frame 2) (ico (0, true, true)) =
      inner ℝ (frame 2) (ico (1, true, true)) ∧
    inner ℝ (frame 2) (ico (1, true, true)) = inner ℝ (frame 2) (ico (2, true, true)) := by
  simp only [frame, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    NyushiMath.inner_eq_fin_three, ico_apply]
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
  have hAA := hin (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have hBB := hin (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
  have hAB := hin (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hAC := hin (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
  have hBC := hin (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  simp only [NyushiMath.inner_eq_fin_three] at hAA hBB hAB hAC hBC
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

/-- 面の番号の列 G に対する M は，グラフ faceGraph の距離の最大値。 -/
theorem M_comp {I : Set Space} {e : Fin 20 ≃ Faces I}
    (he : ∀ i j, d I (e i) (e j) = faceGraph.dist i j) {n : ℕ} (G : Fin n → Fin 20) :
    M I (e ∘ G) = sSup {x | ∃ i j, ∃ (_ : i < j), faceGraph.dist (G i) (G j) = x} := by
  simp only [M, Function.comp_apply, he]

/-- 面の番号の列 G に対する m は，グラフ faceGraph の距離の最小値。 -/
theorem m_comp {I : Set Space} {e : Fin 20 ≃ Faces I}
    (he : ∀ i j, d I (e i) (e j) = faceGraph.dist i j) {n : ℕ} (G : Fin n → Fin 20) :
    m I (e ∘ G) = sInf {x | ∃ i j, ∃ (_ : i < j), faceGraph.dist (G i) (G j) = x} := by
  simp only [m, Function.comp_apply, he]

/-- 3 個の値 g i j（i < j）の最大値が c 以下であるのは，3 つの値がすべて c 以下のとき。 -/
theorem sSup_three_le_iff (g : Fin 3 → Fin 3 → ℕ) (c : ℕ) :
    sSup {x | ∃ i j, ∃ (_ : i < j), g i j = x} ≤ c ↔ g 0 1 ≤ c ∧ g 0 2 ≤ c ∧ g 1 2 ≤ c := by
  rw [sSup_pairs_le_iff (by norm_num)]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨h1, h2, h3⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- 3 個の値 g i j（i < j）の最小値が c 以上であるのは，3 つの値がすべて c 以上のとき。 -/
theorem le_sInf_three_iff (g : Fin 3 → Fin 3 → ℕ) (c : ℕ) :
    c ≤ sInf {x | ∃ i j, ∃ (_ : i < j), g i j = x} ↔ c ≤ g 0 1 ∧ c ≤ g 0 2 ∧ c ≤ g 1 2 := by
  rw [le_sInf_pairs_iff (by norm_num)]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨h1, h2, h3⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- 4 個の面の値 g i j（i < j）の最小値が c 以上であるのは，6 つの値がすべて c 以上のとき。 -/
theorem le_sInf_four_iff (g : Fin 4 → Fin 4 → ℕ) (c : ℕ) :
    c ≤ sInf {x | ∃ i j, ∃ (_ : i < j), g i j = x} ↔
      c ≤ g 0 1 ∧ c ≤ g 0 2 ∧ c ≤ g 0 3 ∧ c ≤ g 1 2 ∧ c ≤ g 1 3 ∧ c ≤ g 2 3 := by
  rw [le_sInf_pairs_iff (by norm_num)]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 1 2 (by decide),
      h 1 3 (by decide), h 2 3 (by decide)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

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

/-- 3 個の組の数え上げ。 -/
theorem card_fin_three {α : Type*} [Fintype α] (P : α → α → α → Prop)
    [∀ a b c, Decidable (P a b c)] :
    Nat.card {G : Fin 3 → α // P (G 0) (G 1) (G 2)} =
      (Finset.univ.filter fun p : α × α × α ↦ P p.1 p.2.1 p.2.2).card := by
  rw [Nat.card_congr ((finThreeArrowEquiv α).subtypeEquiv (p := fun G ↦ P (G 0) (G 1) (G 2))
    (q := fun p ↦ P p.1 p.2.1 p.2.2) fun G ↦ Iff.rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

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
        {x // x ∉ T G.val} :=
      { toFun := fun p ↦ ⟨⟨p.val.2, p.property.1⟩, ⟨p.val.1, p.property.2⟩⟩
        invFun := fun s ↦ ⟨(s.2.val, s.1.val), s.1.property, s.2.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr (((Fin.consEquiv fun _ ↦ α).subtypeEquiv fun _ ↦ Iff.rfl).symm.trans
      ((Equiv.subtypeEquivRight fun p : α × (Fin n → α) ↦ hcons p.1 p.2).trans φ)), Nat.card_sigma]
    have hfib : ∀ G : {G : Fin n → α // ∀ i j, i ≠ j → G i ≠ G j ∧ G i ≠ σ (G j)},
        Nat.card {x // x ∉ T G.val} = Fintype.card α - 2 * n := by
      intro G
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (Finset.mem_compl (s := T G.val)).symm),
        Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl, hT G.val G.property]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]


/-- 2 個の組の数え上げ（1 個目の値で分ける）。 -/
theorem card_fin_two_sum {α : Type*} [Fintype α] (Q : α → α → Prop)
    [∀ a b, Decidable (Q a b)] :
    Nat.card {G : Fin 2 → α // Q (G 0) (G 1)} = ∑ a, (Finset.univ.filter (Q a)).card := by
  rw [card_fin_two, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- 3 個の組の数え上げ（1 個目の値で分ける）。 -/
theorem card_fin_three_sum {α : Type*} [Fintype α] (Q : α → α → α → Prop)
    [∀ a b c, Decidable (Q a b c)] :
    Nat.card {G : Fin 3 → α // Q (G 0) (G 1) (G 2)} =
      ∑ a, (Finset.univ.filter fun p : α × α ↦ Q a p.1 p.2).card := by
  rw [card_fin_three, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- 対称性より F₁ = A としてよい：面の番号の列について，面どうしの距離だけで決まる事象の場合の数は，
最初の面を A = tri 2 に固定した場合の数の 20 倍。 -/
theorem card_fix {n : ℕ} (P : (Fin (n + 1) → Fin (n + 1) → ℕ) → Prop) :
    Nat.card {G : Fin (n + 1) → Fin 20 // P fun i j ↦ faceGraph.dist (G i) (G j)} =
      20 * Nat.card {H : Fin n → Fin 20 //
        P fun i j ↦ faceGraph.dist ((Fin.cons 2 H : Fin (n + 1) → Fin 20) i)
          ((Fin.cons 2 H : Fin (n + 1) → Fin 20) j)} := by
  choose f hf hf2 using exists_isSym_two
  let σ : Fin 20 → Equiv.Perm (Fin 20) := fun a ↦ Equiv.ofBijective (f a) (hf a).bijective
  have hσ2 : ∀ a, σ a 2 = a := fun a ↦ (hf2 a).1
  have hD : ∀ a (K : Fin (n + 1) → Fin 20),
      (fun i j ↦ faceGraph.dist (σ a (K i)) (σ a (K j))) = fun i j ↦ faceGraph.dist (K i) (K j) :=
    fun a K ↦ funext₂ fun _ _ ↦ (hf a).dist_eq _ _
  have hK : ∀ G : Fin (n + 1) → Fin 20,
      (Fin.cons 2 (Fin.tail fun i ↦ (σ (G 0)).symm (G i)) : Fin (n + 1) → Fin 20) =
        fun i ↦ (σ (G 0)).symm (G i) := by
    intro G
    have h2 : (σ (G 0)).symm (G 0) = 2 := ((σ (G 0)).symm_apply_eq).mpr (hσ2 (G 0)).symm
    have := Fin.cons_self_tail fun i ↦ (σ (G 0)).symm (G i)
    simp only [h2] at this
    exact this
  let e : {G : Fin (n + 1) → Fin 20 // P fun i j ↦ faceGraph.dist (G i) (G j)} ≃
      Fin 20 × {H : Fin n → Fin 20 //
        P fun i j ↦ faceGraph.dist ((Fin.cons 2 H : Fin (n + 1) → Fin 20) i)
          ((Fin.cons 2 H : Fin (n + 1) → Fin 20) j)} :=
    { toFun := fun G ↦ (G.val 0, ⟨Fin.tail fun i ↦ (σ (G.val 0)).symm (G.val i), by
        rw [hK, ← hD (G.val 0)]
        simpa using G.property⟩)
      invFun := fun p ↦ ⟨fun i ↦ σ p.1 ((Fin.cons 2 p.2.val : Fin (n + 1) → Fin 20) i), by
        rw [hD]; exact p.2.property⟩
      left_inv := fun G ↦ Subtype.ext (by
        funext i
        simp only [hK, Equiv.apply_symm_apply])
      right_inv := fun p ↦ by
        obtain ⟨a, H, hH⟩ := p
        have h0 : σ a ((Fin.cons 2 H : Fin (n + 1) → Fin 20) 0) = a := by rw [Fin.cons_zero, hσ2]
        refine Prod.ext h0 (Subtype.ext ?_)
        simp only [h0, Equiv.symm_apply_apply, Fin.tail_cons] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 20), Fintype.card_fin]

/-! ### A と頂点を共有する面の数え上げ -/

/-- A と頂点を共有する 10 面は，A 自身と，回転 cyc で移り合う 3 面ずつの 3 組
{tri 0, tri 16, tri 4}（A と辺を共有），{tri 1, tri 17, tri 9}，{tri 3, tri 10, tri 7}
（A と 1 頂点だけを共有）からなる。cyc で変わらない量のこの 10 面にわたる和は，
代表 tri 2，tri 0，tri 1，tri 3 の値で書ける。 -/
theorem sum_meet_two (F : Fin 20 → ℕ) (hF : ∀ b, F (cyc b) = F b) :
    ∑ b, (if (tri 2 ∩ tri b).Nonempty then F b else 0) = F 2 + 3 * F 0 + 3 * F 1 + 3 * F 3 := by
  rw [← Finset.sum_filter, show Finset.univ.filter (fun b ↦ (tri 2 ∩ tri b).Nonempty) =
    {2, 0, 16, 4, 1, 17, 9, 3, 10, 7} by decide +kernel]
  have h16 : F 16 = F 0 := hF 0
  have h4 : F 4 = F 0 := (hF 16).trans h16
  have h17 : F 17 = F 1 := hF 1
  have h9 : F 9 = F 1 := (hF 17).trans h17
  have h10 : F 10 = F 3 := hF 3
  have h7 : F 7 = F 3 := (hF 10).trans h10
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, h16, h4, h17, h9, h10, h7]
  ring

/-- 面 A と面 b の両方と頂点を共有する面の個数。 -/
def nMeet (b : Fin 20) : ℕ :=
  (Finset.univ.filter fun c ↦ (tri 2 ∩ tri c).Nonempty ∧ (tri b ∩ tri c).Nonempty).card

/-- nMeet は回転 cyc で変わらない。 -/
theorem nMeet_cyc (b : Fin 20) : nMeet (cyc b) = nMeet b := by
  unfold nMeet
  rw [← card_filter_comp isSym_cyc.bijective]
  simp only [isSym_cyc.nonempty_two_iff rfl, isSym_cyc.nonempty_iff]

/-- A と頂点を共有する面は 10 個。 -/
theorem nMeet_two : nMeet 2 = 10 := by
  decide +kernel

/-- A と辺を共有する面 tri 0 に対し，A と tri 0 の両方と頂点を共有する面は 8 個。 -/
theorem nMeet_zero : nMeet 0 = 8 := by
  decide +kernel

/-- A と 1 頂点だけを共有する面 tri 1 に対し，A と tri 1 の両方と頂点を共有する面は 6 個。 -/
theorem nMeet_one : nMeet 1 = 6 := by
  decide +kernel

/-- A と 1 頂点だけを共有する面 tri 3 に対し，A と tri 3 の両方と頂点を共有する面は 6 個。 -/
theorem nMeet_three : nMeet 3 = 6 := by
  decide +kernel

/-- A と頂点を共有し，面 b と頂点を共有しない面の集合。 -/
def apart (b : Fin 20) : Finset (Fin 20) :=
  Finset.univ.filter fun c ↦ (tri 2 ∩ tri c).Nonempty ∧ ¬(tri b ∩ tri c).Nonempty

/-- A と頂点を共有する面は，面 b と頂点を共有するものが nMeet b 個，共有しないもの（apart b）が
残り。 -/
theorem card_apart_add_nMeet (b : Fin 20) : (apart b).card + nMeet b = 10 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c ↦ (tri 2 ∩ tri c).Nonempty) fun c ↦ (tri b ∩ tri c).Nonempty
  rw [Finset.filter_filter, Finset.filter_filter, show (Finset.univ.filter fun c ↦
    (tri 2 ∩ tri c).Nonempty).card = 10 by simpa [nMeet] using nMeet_two] at h
  rw [apart, nMeet]
  omega

/-- A と辺を共有する面 tri 0 と頂点を共有しない，A と頂点を共有する面は tri 7，tri 9。 -/
theorem apart_zero : apart 0 = {7, 9} := by
  decide +kernel

/-- A と 1 頂点だけを共有する面 tri 1 と頂点を共有しない，A と頂点を共有する面は
tri 7，tri 9，tri 16，tri 17。 -/
theorem apart_one : apart 1 = {7, 9, 16, 17} := by
  decide +kernel

/-- A と 1 頂点だけを共有する面 tri 3 と頂点を共有しない，A と頂点を共有する面は
tri 7，tri 10，tri 16，tri 17。 -/
theorem apart_three : apart 3 = {7, 10, 16, 17} := by
  decide +kernel

/-- A と頂点を共有し，面 b とも互いにも頂点を共有しない面の組 (c, c') の個数。 -/
def nApartPair (b : Fin 20) : ℕ :=
  (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦ (tri 2 ∩ tri p.1).Nonempty ∧
    (tri 2 ∩ tri p.2).Nonempty ∧ ¬(tri b ∩ tri p.1).Nonempty ∧ ¬(tri b ∩ tri p.2).Nonempty ∧
      ¬(tri p.1 ∩ tri p.2).Nonempty).card

/-- nApartPair は回転 cyc で変わらない。 -/
theorem nApartPair_cyc (b : Fin 20) : nApartPair (cyc b) = nApartPair b := by
  unfold nApartPair
  rw [← card_filter_comp (isSym_cyc.bijective.prodMap isSym_cyc.bijective)]
  simp only [Prod.map_fst, Prod.map_snd, isSym_cyc.nonempty_two_iff rfl, isSym_cyc.nonempty_iff]

/-- nApartPair b は，apart b の 2 面の組で互いに頂点を共有しないものの個数。 -/
theorem nApartPair_eq (b : Fin 20) : nApartPair b =
    ((apart b ×ˢ apart b).filter fun p ↦ ¬(tri p.1 ∩ tri p.2).Nonempty).card := by
  unfold nApartPair apart
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  tauto

/-- A と頂点を共有する面はすべて A と頂点を共有するので，nApartPair 2 = 0。 -/
theorem nApartPair_two : nApartPair 2 = 0 := by
  unfold nApartPair
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  tauto

/-- tri 0 と頂点を共有しない 2 面 tri 7，tri 9 は互いに頂点を共有するので，nApartPair 0 = 0。 -/
theorem nApartPair_zero : nApartPair 0 = 0 := by
  rw [nApartPair_eq, apart_zero]
  decide +kernel

/-- tri 1 と頂点を共有しない 4 面のうち，互いに頂点を共有しないのは tri 9 と tri 17 の組だけ。 -/
theorem nApartPair_one : nApartPair 1 = 2 := by
  rw [nApartPair_eq, apart_one]
  decide +kernel

/-- tri 3 と頂点を共有しない 4 面のうち，互いに頂点を共有しないのは tri 7 と tri 10 の組だけ。 -/
theorem nApartPair_three : nApartPair 3 = 2 := by
  rw [nApartPair_eq, apart_three]
  decide +kernel

/-- 正二十面体を，原点を動かさない等長変換（回転など）で移したものは正二十面体。 -/
theorem IsRegularIcosahedron.image {I : Set Space} (hI : IsRegularIcosahedron I)
    (T : Space ≃ₗᵢ[ℝ] Space) : IsRegularIcosahedron (T '' I) := by
  obtain ⟨⟨⟨S, hS⟩, hint⟩, h20, ⟨s, hs⟩, h5⟩ := hI
  have hinj : Function.Injective (T '' · : Set Space → Set Space) :=
    Set.image_injective.mpr T.injective
  have hconv : ∀ X : Set Space, T '' convexHull ℝ X = convexHull ℝ (T '' X) := fun X ↦
    T.toLinearEquiv.toLinearMap.image_convexHull X
  have hfaces : Faces (T '' I) = (T '' ·) '' Faces I :=
    faces_image T.toLinearEquiv.toAffineEquiv I
  refine ⟨⟨⟨S.image T, by rw [hS, hconv, Finset.coe_image]⟩, ?_⟩, ?_, ⟨s, ?_⟩, ?_⟩
  · have h := T.toHomeomorph.image_interior I
    rw [LinearIsometryEquiv.coe_toHomeomorph] at h
    rw [← h]
    exact hint.image T
  · rw [hfaces, Set.ncard_image_of_injective _ hinj, h20]
  · rw [hfaces]
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨a, b, c, rfl, hab, hbc, hca⟩ := hs F hF
    refine ⟨T a, T b, T c, ?_, by rwa [T.dist_map], by rwa [T.dist_map], by rwa [T.dist_map]⟩
    beta_reduce
    rw [hconv, Set.image_insert_eq, Set.image_pair]
  · intro v hv
    -- T '' I の頂点は I の頂点の像で，その頂点を含む面は，もとの頂点を含む面の像
    have hv' : v ∈ T '' Vertices I := by
      exact (image_extremePoints T.toLinearEquiv I).ge hv
    obtain ⟨u, hu, rfl⟩ := hv'
    have : {F ∈ Faces (T '' I) | T u ∈ F} = (T '' ·) '' {F ∈ Faces I | u ∈ F} := by
      rw [hfaces]
      ext F
      constructor
      · rintro ⟨⟨G, hG, rfl⟩, hu⟩
        exact ⟨G, ⟨hG, (T.injective.mem_set_image).1 hu⟩, rfl⟩
      · rintro ⟨G, ⟨hG, hu⟩, rfl⟩
        exact ⟨⟨G, hG, rfl⟩, Set.mem_image_of_mem T hu⟩
    rw [this, Set.ncard_image_of_injective _ hinj, h5 u hu]

/-- 1つの面が xy 平面と平行な正二十面体が存在する（(1) の仮定が空でないことの確認）。
標準の正二十面体を，面 tri 2 に垂直な方向 frame 2 が z 軸の方向になるように回転したもの。 -/
theorem exists_isRegularIcosahedron_horizontal :
    ∃ I, IsRegularIcosahedron I ∧ ∃ F ∈ Faces I, ∃ c : ℝ, ∀ p ∈ F, p 2 = c := by
  -- 正規直交基底 frame についての座標をとる等長変換 T
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range frame) :=
    (orthonormal_frame.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let T : Space ≃ₗᵢ[ℝ] Space := (OrthonormalBasis.mk orthonormal_frame hsp).repr
  have hT : ∀ y, T y 2 = inner ℝ (frame 2) y := fun y ↦ by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
  refine ⟨_, isRegularIcosahedron_ico.image T, T '' convexHull ℝ (ico '' ↑(tri 2)), ?_,
    inner ℝ (frame 2) (ico (0, true, true)), ?_⟩
  · rw [show Faces (T '' convexHull ℝ (Set.range ico)) = _ from
      faces_image T.toLinearEquiv.toAffineEquiv _, faces_ico]
    exact ⟨_, ⟨2, rfl⟩, rfl⟩
  · -- 面 tri 2 の 3 頂点は frame 2 の方向の座標が等しいので，凸包の点もすべて等しい
    rintro _ ⟨p, hp, rfl⟩
    rw [hT]
    refine convexHull_min (t := {y | inner ℝ (frame 2) y = inner ℝ (frame 2) (ico (0, true, true))})
      ?_ (convex_hyperplane (innerₛₗ ℝ (frame 2)).isLinear _) hp
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x = (0, true, true) ∨ x = (1, true, true) ∨ x = (2, true, true) := by
      simpa [tri] using hx
    obtain ⟨h1, h2⟩ := inner_frame_two_ico
    rcases hx' with rfl | rfl | rfl
    · rfl
    · exact h1.symm
    · exact (h1.trans h2).symm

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
  -- 対称性より F₁ = A としてよく，P_k は A からの距離が k の面の個数の 1/20
  have key : ∀ k, P I k = ((Finset.univ.filter fun c ↦ rowA c = k).card : ℚ) / 20 := by
    intro k
    rw [P, prob_eq e]
    simp only [Function.comp_apply, he]
    have h := card_fix (n := 1) fun D ↦ D 0 1 = k
    simp only [Fin.cons_zero, Fin.cons_one] at h
    rw [h, Nat.card_congr ((Equiv.funUnique (Fin 1) (Fin 20)).subtypeEquiv
      (q := fun c ↦ rowA c = k) fun H ↦ by rw [← dist_two]; rfl),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    push_cast
    ring
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := card_rowA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [key, h0]
    norm_num
  · rw [key, h1]
    norm_num
  · rw [key, h2]
    norm_num
  · rw [key, h3]
    norm_num
  · rw [key, h4]
    norm_num
  · rw [key, h5]
    norm_num
  · rw [key, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ ↦ by
      have := dist_add_dist_anti 2 c
      rw [dist_two] at this
      omega)]
    simp

/-- (3) n = 3 のとき，M ≥ 3 となる確率は 33/40。 -/
theorem part3 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ M I F) = 33 / 40 := by
  obtain ⟨e, he⟩ := exists_equiv hI
  rw [prob_eq e]
  simp only [M_comp he]
  -- 余事象は，どの 2 面の距離も 2 以下，すなわちどの 2 面も頂点を共有すること
  have hc : Nat.card {G : Fin 3 → Fin 20 //
      ¬3 ≤ sSup {x | ∃ i j, ∃ (_ : i < j), faceGraph.dist (G i) (G j) = x}} = 20 * 70 := by
    have h := card_fix (n := 2) fun D ↦ ¬3 ≤ sSup {x | ∃ i j, ∃ (_ : i < j), D i j = x}
    beta_reduce at h
    rw [h]
    congr 1
    have hQ : ∀ H : Fin 2 → Fin 20, ¬3 ≤ sSup {x | ∃ i j, ∃ (_ : i < j),
        faceGraph.dist ((Fin.cons 2 H : Fin 3 → Fin 20) i)
          ((Fin.cons 2 H : Fin 3 → Fin 20) j) = x} ↔
        (tri 2 ∩ tri (H 0)).Nonempty ∧ (tri 2 ∩ tri (H 1)).Nonempty ∧
          (tri (H 0) ∩ tri (H 1)).Nonempty := by
      intro H
      rw [not_le, Nat.lt_succ_iff, sSup_three_le_iff, dist_le_two_iff, dist_le_two_iff,
        dist_le_two_iff]
      exact Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight hQ), card_fin_two_sum fun b c ↦
      (tri 2 ∩ tri b).Nonempty ∧ (tri 2 ∩ tri c).Nonempty ∧ (tri b ∩ tri c).Nonempty]
    -- F₁ = A のとき，F₂ ごとに F₃ の個数を数える
    rw [Finset.sum_congr rfl fun b _ ↦ show (Finset.univ.filter fun c ↦
        (tri 2 ∩ tri b).Nonempty ∧ (tri 2 ∩ tri c).Nonempty ∧ (tri b ∩ tri c).Nonempty).card =
        if (tri 2 ∩ tri b).Nonempty then nMeet b else 0 by
      split_ifs with hb <;> simp [hb, nMeet],
      sum_meet_two nMeet nMeet_cyc, nMeet_two, nMeet_zero, nMeet_one, nMeet_three]
  have htot := Nat.card_congr (Equiv.sumCompl fun G : Fin 3 → Fin 20 ↦
    3 ≤ sSup {x | ∃ i j, ∃ (_ : i < j), faceGraph.dist (G i) (G j) = x})
  rw [Nat.card_sum, hc, Nat.card_eq_fintype_card (α := Fin 3 → Fin 20), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, show (20 : ℕ) ^ 3 = 8000 by norm_num] at htot
  have h6600 : Nat.card {G : Fin 3 → Fin 20 //
      3 ≤ sSup {x | ∃ i j, ∃ (_ : i < j), faceGraph.dist (G i) (G j) = x}} = 6600 := by
    rw [Nat.eq_sub_of_add_eq htot]
  rw [h6600]
  norm_num

/-- (4) m ≥ 3 となる確率は，n = 3 のとき 3/40，n = 4 のとき 3/2000，n ≥ 5 のとき 0。 -/
theorem part4 (I : Set Space) (hI : IsRegularIcosahedron I) :
    prob I 3 (fun F ↦ 3 ≤ m I F) = 3 / 40 ∧ prob I 4 (fun F ↦ 3 ≤ m I F) = 3 / 2000 ∧
      ∀ n, 5 ≤ n → prob I n (fun F ↦ 3 ≤ m I F) = 0 := by
  obtain ⟨e, he⟩ := exists_equiv hI
  let antiE : Equiv.Perm (Fin 20) := Function.Involutive.toPerm anti anti_anti
  refine ⟨?_, ?_, fun n hn ↦ ?_⟩
  · rw [prob_eq e]
    simp only [m_comp he]
    have h := card_fix (n := 2) fun D ↦ 3 ≤ sInf {x | ∃ i j, ∃ (_ : i < j), D i j = x}
    beta_reduce at h
    rw [h]
    -- F₂，F₃ の対面を F₂'，F₃' とおくと，F₂'，F₃' は A と頂点を共有し，互いには共有しない
    have hQ : ∀ H : Fin 2 → Fin 20, ((tri 2 ∩ tri (H 0)).Nonempty ∧ (tri 2 ∩ tri (H 1)).Nonempty ∧
        ¬(tri (H 0) ∩ tri (H 1)).Nonempty) ↔ 3 ≤ sInf {x | ∃ i j, ∃ (_ : i < j),
          faceGraph.dist ((Fin.cons 2 (antiE ∘ H) : Fin 3 → Fin 20) i)
            ((Fin.cons 2 (antiE ∘ H) : Fin 3 → Fin 20) j) = x} := by
      intro H
      rw [le_sInf_three_iff]
      change _ ↔ 3 ≤ faceGraph.dist 2 (anti (H 0)) ∧ 3 ≤ faceGraph.dist 2 (anti (H 1)) ∧
        3 ≤ faceGraph.dist (anti (H 0)) (anti (H 1))
      simp only [isSym_anti.dist_eq, three_le_dist_anti_iff]
      simp only [three_le_dist_iff, Finset.disjoint_iff_inter_eq_empty,
        ← Finset.not_nonempty_iff_eq_empty]
    rw [← Nat.card_congr ((Equiv.arrowCongr (Equiv.refl (Fin 2)) antiE).subtypeEquiv hQ),
      card_fin_two_sum fun b c ↦
        (tri 2 ∩ tri b).Nonempty ∧ (tri 2 ∩ tri c).Nonempty ∧ ¬(tri b ∩ tri c).Nonempty]
    -- (3) の数え上げの残り：10 - nMeet b
    rw [Finset.sum_congr rfl fun b _ ↦ show (Finset.univ.filter fun c ↦
        (tri 2 ∩ tri b).Nonempty ∧ (tri 2 ∩ tri c).Nonempty ∧ ¬(tri b ∩ tri c).Nonempty).card =
        if (tri 2 ∩ tri b).Nonempty then (apart b).card else 0 by
      split_ifs with hb <;> simp [hb, apart]]
    have hcyc : ∀ b, (apart (cyc b)).card = (apart b).card := fun b ↦ by
      have h1 := card_apart_add_nMeet (cyc b)
      have h2 := card_apart_add_nMeet b
      rw [nMeet_cyc] at h1
      omega
    rw [sum_meet_two _ hcyc]
    have h2 := card_apart_add_nMeet 2
    have h0 := card_apart_add_nMeet 0
    have h1 := card_apart_add_nMeet 1
    have h3 := card_apart_add_nMeet 3
    rw [nMeet_two] at h2
    rw [nMeet_zero] at h0
    rw [nMeet_one] at h1
    rw [nMeet_three] at h3
    rw [show (apart 2).card = 0 by omega, show (apart 0).card = 2 by omega,
      show (apart 1).card = 4 by omega, show (apart 3).card = 4 by omega]
    norm_num
  · rw [prob_eq e]
    simp only [m_comp he]
    have h := card_fix (n := 3) fun D ↦ 3 ≤ sInf {x | ∃ i j, ∃ (_ : i < j), D i j = x}
    beta_reduce at h
    rw [h]
    -- F₂，F₃，F₄ の対面は，A と頂点を共有し，互いには共有しない
    have hQ : ∀ H : Fin 3 → Fin 20, ((tri 2 ∩ tri (H 0)).Nonempty ∧ (tri 2 ∩ tri (H 1)).Nonempty ∧
        (tri 2 ∩ tri (H 2)).Nonempty ∧ ¬(tri (H 0) ∩ tri (H 1)).Nonempty ∧
          ¬(tri (H 0) ∩ tri (H 2)).Nonempty ∧ ¬(tri (H 1) ∩ tri (H 2)).Nonempty) ↔
        3 ≤ sInf {x | ∃ i j, ∃ (_ : i < j),
          faceGraph.dist ((Fin.cons 2 (antiE ∘ H) : Fin 4 → Fin 20) i)
            ((Fin.cons 2 (antiE ∘ H) : Fin 4 → Fin 20) j) = x} := by
      intro H
      rw [le_sInf_four_iff]
      change _ ↔ 3 ≤ faceGraph.dist 2 (anti (H 0)) ∧ 3 ≤ faceGraph.dist 2 (anti (H 1)) ∧
        3 ≤ faceGraph.dist 2 (anti (H 2)) ∧ 3 ≤ faceGraph.dist (anti (H 0)) (anti (H 1)) ∧
          3 ≤ faceGraph.dist (anti (H 0)) (anti (H 2)) ∧
            3 ≤ faceGraph.dist (anti (H 1)) (anti (H 2))
      simp only [isSym_anti.dist_eq, three_le_dist_anti_iff]
      simp only [three_le_dist_iff, Finset.disjoint_iff_inter_eq_empty,
        ← Finset.not_nonempty_iff_eq_empty]
    rw [← Nat.card_congr ((Equiv.arrowCongr (Equiv.refl (Fin 3)) antiE).subtypeEquiv hQ),
      card_fin_three_sum fun b c c' ↦ (tri 2 ∩ tri b).Nonempty ∧ (tri 2 ∩ tri c).Nonempty ∧
        (tri 2 ∩ tri c').Nonempty ∧ ¬(tri b ∩ tri c).Nonempty ∧ ¬(tri b ∩ tri c').Nonempty ∧
          ¬(tri c ∩ tri c').Nonempty]
    rw [Finset.sum_congr rfl fun b _ ↦ show (Finset.univ.filter fun p : Fin 20 × Fin 20 ↦
        (tri 2 ∩ tri b).Nonempty ∧ (tri 2 ∩ tri p.1).Nonempty ∧ (tri 2 ∩ tri p.2).Nonempty ∧
          ¬(tri b ∩ tri p.1).Nonempty ∧ ¬(tri b ∩ tri p.2).Nonempty ∧
            ¬(tri p.1 ∩ tri p.2).Nonempty).card =
        if (tri 2 ∩ tri b).Nonempty then nApartPair b else 0 by
      split_ifs with hb <;> simp [hb, nApartPair],
      sum_meet_two nApartPair nApartPair_cyc, nApartPair_two, nApartPair_zero, nApartPair_one,
      nApartPair_three]
    norm_num
  · rw [prob_eq e]
    have : IsEmpty {G : Fin n → Fin 20 // 3 ≤ m I (e ∘ G)} := by
      constructor
      rintro ⟨G, hG⟩
      rw [m_comp he, le_sInf_pairs_iff (by omega)] at hG
      -- どの 2 面も頂点を共有しないので，n 面の頂点は 3n 個で，12 個以下
      have hdisj : ∀ i j, i ≠ j → Disjoint (tri (G i)) (tri (G j)) := by
        intro i j hij
        rcases lt_or_gt_of_ne hij with h | h
        · exact (three_le_dist_iff _ _).mp (hG i j h)
        · exact ((three_le_dist_iff _ _).mp (hG j i h)).symm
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
  -- どの 2 面も，同じ面でも対面どうしでもない列の個数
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
        exact (dist_mem_Icc_iff _ _).mp ⟨h1 i j hij, h2 i j hij⟩
      · intro h
        exact ⟨fun i j hij ↦ ((dist_mem_Icc_iff _ _).mpr (h i j hij)).1,
          fun i j hij ↦ ((dist_mem_Icc_iff _ _).mpr (h i j hij)).2⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), card_avoid anti anti_anti anti_ne,
      Fintype.card_fin]
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [key 10 (by norm_num)]
    norm_num [Finset.prod_range_succ, Nat.factorial]
  · rw [key n (by omega), Finset.prod_eq_zero (Finset.mem_range.mpr (show 10 < n by omega))
      (by norm_num)]
    simp

end NyushiMath.ScienceTokyo.Y2025.Medicine.Problem01
