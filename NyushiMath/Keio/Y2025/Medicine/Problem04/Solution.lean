module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 慶應義塾大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem04/README.md)

正方形 S，立方体 T に共通の「頂点」「辺」は，次元 n を変数にしてまとめて定める（n = 2 が S，
n = 3 が T）。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem04

open EuclideanGeometry Real Set

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- V は正方形 S：0 ≤ x ≤ 1，0 ≤ y ≤ 1（n = 2）・立方体 T：0 ≤ x ≤ 1，0 ≤ y ≤ 1，0 ≤ z ≤ 1
（n = 3）の頂点：座標がすべて 0 か 1。 -/
def IsVertex {n : ℕ} (V : EuclideanSpace ℝ (Fin n)) : Prop := ∀ j, V j = 0 ∨ V j = 1

/-- 線分 AB は正方形 S（n = 2）・立方体 T（n = 3）の辺：A，B は頂点で，座標がちょうど1つだけ異なる。 -/
def IsEdge {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsVertex A ∧ IsVertex B ∧ ∃! j, A j ≠ B j

/-- 点 X は正方形 S（n = 2）・立方体 T（n = 3）の辺上（両端を含む）にある。 -/
def OnEdge {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ A B, IsEdge A B ∧ X ∈ segment ℝ A B

/-! ### (1) の設定 -/

/-- (1) の5点 P₀(0, 0)，P₁(p₁, 1)，P₂(1, q₂)，P₃(p, 0)，P₄(p₄, q₄)。 -/
def P (p₁ q₂ p p₄ q₄ : ℝ) : Fin 5 → Plane :=
  ![!₂[0, 0], !₂[p₁, 1], !₂[1, q₂], !₂[p, 0], !₂[p₄, q₄]]

/-- (1) の条件（X = P_{i-1}，Y = P_i，Z = P_{i+1}）：Y は S の頂点でなく，Y を通る S の辺を線分 AB と
表すとき（A，B の付け方は適当に選ぶ），∠XYA = ∠ZYB，0° < ∠XYA < 90°。 -/
def Reflects₂ (X Y Z : Plane) : Prop :=
  ¬ IsVertex Y ∧ ∃ A B, IsEdge A B ∧ Y ∈ segment ℝ A B ∧
    ∠ X Y A = ∠ Z Y B ∧ 0 < ∠ X Y A ∧ ∠ X Y A < π / 2

/-- (1) の設定：P₀，…，P₄ は S の辺上の異なる5点で，i = 1, 2, 3 に対して条件を満たす。 -/
def Setting₂ (p₁ q₂ p p₄ q₄ : ℝ) : Prop :=
  let P := P p₁ q₂ p p₄ q₄
  Function.Injective P ∧ (∀ i, OnEdge (P i)) ∧
    Reflects₂ (P 0) (P 1) (P 2) ∧ Reflects₂ (P 1) (P 2) (P 3) ∧ Reflects₂ (P 2) (P 3) (P 4)

/-! ### (2) の設定 -/

/-- 立方体 T：0 ≤ x ≤ 1，0 ≤ y ≤ 1，0 ≤ z ≤ 1。 -/
def T : Set Space := {X | X 0 ∈ Icc 0 1 ∧ X 1 ∈ Icc 0 1 ∧ X 2 ∈ Icc 0 1}

/-- F は立方体 T の面：T のうち，1つの座標が 0 の部分か，1 の部分。 -/
def IsFace (F : Set Space) : Prop :=
  ∃ j, F = {X ∈ T | X j = 0} ∨ F = {X ∈ T | X j = 1}

/-- (2) の5点 Q₀(0, 0, 0)，Q₁(a₁, b₁, 1)，Q₂(a₂, 1, c₂)，Q₃(a, b, 0)，Q₄(a₄, b₄, c₄)。 -/
def Q (a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ) : Fin 5 → Space :=
  ![!₂[0, 0, 0], !₂[a₁, b₁, 1], !₂[a₂, 1, c₂], !₂[a, b, 0], !₂[a₄, b₄, c₄]]

/-- 2平面 α，β は直交する：なす角が 90° である。すなわち，交線 OD 上の点 O を通り交線に垂直な直線を，
α 上に OA，β 上に OB と引くと，∠AOB = 90°。 -/
def PlanesPerp (α β : AffineSubspace ℝ Space) : Prop :=
  ∃ O D A B, O ∈ α ∧ O ∈ β ∧ D ∈ α ∧ D ∈ β ∧ A ∈ α ∧ B ∈ β ∧ D ≠ O ∧ A ≠ O ∧ B ≠ O ∧
    ∠ A O D = π / 2 ∧ ∠ B O D = π / 2 ∧ ∠ A O B = π / 2

/-- (2) の条件（X = Q_{i-1}，Y = Q_i，Z = Q_{i+1}）：Y は T の頂点でなく，T の辺上にもない。
3点 X，Y，Z は平面を定め（同一直線上にない），Y を含む T の面 F はその平面と直交する。F とその平面が
共有する線分を CD と表すとき（C，D の付け方は適当に選ぶ），∠XYC = ∠ZYD，0° < ∠XYC < 90°。 -/
def Reflects₃ (X Y Z : Space) : Prop :=
  ¬ IsVertex Y ∧ ¬ OnEdge Y ∧ AffineIndependent ℝ ![X, Y, Z] ∧
    ∃ F, IsFace F ∧ Y ∈ F ∧ PlanesPerp (affineSpan ℝ F) (affineSpan ℝ {X, Y, Z}) ∧
      ∃ C D, C ≠ D ∧ F ∩ affineSpan ℝ {X, Y, Z} = segment ℝ C D ∧
        ∠ X Y C = ∠ Z Y D ∧ 0 < ∠ X Y C ∧ ∠ X Y C < π / 2

/-- (2) の設定：Q₀，…，Q₄ は T の面上の異なる5点で，i = 1, 2, 3 に対して条件を満たす。 -/
def Setting₃ (a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ) : Prop :=
  let Q := Q a₁ b₁ a₂ c₂ a b a₄ b₄ c₄
  Function.Injective Q ∧ (∀ i, ∃ F, IsFace F ∧ Q i ∈ F) ∧
    Reflects₃ (Q 0) (Q 1) (Q 2) ∧ Reflects₃ (Q 1) (Q 2) (Q 3) ∧ Reflects₃ (Q 2) (Q 3) (Q 4)

/-! ### 等角条件の言い換え：反射の法則 -/

section Angle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- αu + βe（u ⊥ e）と u のなす角が 90° より小さければ，α > 0。 -/
theorem coeff_pos_of_angle_lt {u e : E} (hue : inner ℝ u e = 0) {α β : ℝ}
    (h : InnerProductGeometry.angle (α • u + β • e) u < π / 2) : 0 < α := by
  have hc : 0 < cos (InnerProductGeometry.angle (α • u + β • e) u) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, InnerProductGeometry.angle_nonneg (α • u + β • e) u],
      h⟩
  rw [InnerProductGeometry.cos_angle] at hc
  have hi : inner ℝ (α • u + β • e) u = α * ‖u‖ ^ 2 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm u e, hue,
      real_inner_self_eq_norm_sq]
    simp
  by_contra hα
  refine hc.not_ge (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  rw [hi]
  exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hα) (by positivity)

/-- αu + βe（α > 0，u ⊥ e，|e| = 1）と u のなす角 θ は tan θ = |β|/(α|u|) を満たす。 -/
theorem tan_angle_of_orthogonal {u e : E} (hue : inner ℝ u e = 0) (he : ‖e‖ = 1) {α β : ℝ}
    (hα : 0 < α) :
    tan (InnerProductGeometry.angle (α • u + β • e) u) = |β| / (α * ‖u‖) := by
  rw [← InnerProductGeometry.angle_smul_right_of_pos _ u hα, InnerProductGeometry.angle_comm,
    InnerProductGeometry.tan_angle_add_of_inner_eq_zero (by simp [inner_smul_left, inner_smul_right,
      hue]), norm_smul, norm_smul, he, mul_one, norm_eq_abs, norm_eq_abs, abs_of_pos hα]

/-- 反射の法則：u ⊥ e，|e| = 1 とする。αu + βe と u のなす角と，α'u + β'e と -u のなす角が等しく，
0° より大きく 90° より小さいとき，e の側が同じなら，α'u + β'e は αu + βe の u 方向の成分だけを
反転したベクトルの正の数倍である。 -/
theorem exists_ratio_of_angle_eq {u e : E} (hu : u ≠ 0) (hue : inner ℝ u e = 0) (he : ‖e‖ = 1)
    {α β α' β' : ℝ} (hs : 0 ≤ β * β')
    (h : InnerProductGeometry.angle (α • u + β • e) u =
      InnerProductGeometry.angle (α' • u + β' • e) (-u))
    (h₀ : 0 < InnerProductGeometry.angle (α • u + β • e) u)
    (h₁ : InnerProductGeometry.angle (α • u + β • e) u < π / 2) :
    β ≠ 0 ∧ ∃ t, 0 < t ∧ α' = -(t * α) ∧ β' = t * β := by
  have e₁ : α' • u + β' • e = (-α') • (-u) + β' • e := by simp
  have hue' : inner ℝ (-u) e = 0 := by rw [inner_neg_left, hue, neg_zero]
  have hα := coeff_pos_of_angle_lt hue h₁
  have hα' : 0 < -α' := coeff_pos_of_angle_lt hue' (by rw [← e₁, ← h]; exact h₁)
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have ht : 0 < tan (InnerProductGeometry.angle (α • u + β • e) u) :=
    tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
  have ht' := congrArg tan h
  rw [tan_angle_of_orthogonal hue he hα] at ht ht'
  rw [e₁, tan_angle_of_orthogonal hue' he hα', norm_neg,
    div_eq_div_iff (by positivity) (by positivity)] at ht'
  have hβ : β ≠ 0 := by
    rintro rfl
    simp at ht
  have h2 : |β| * -α' = |β'| * α := by
    refine mul_right_cancel₀ hn.ne' ?_
    linarith
  refine ⟨hβ, -α' / α, by positivity, by field_simp, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hα.ne']
  rcases lt_or_gt_of_ne hβ with hb | hb
  · have : β' ≤ 0 := by
      by_contra hc
      exact hs.not_gt (mul_neg_of_neg_of_pos hb (not_le.1 hc))
    rw [abs_of_neg hb, abs_of_nonpos this] at h2
    linarith
  · have : 0 ≤ β' := by
      by_contra hc
      exact hs.not_gt (mul_neg_of_pos_of_neg hb (not_le.1 hc))
    rw [abs_of_pos hb, abs_of_nonneg this] at h2
    linarith

/-- 反射の法則の逆：u + βe（β ≠ 0）と u のなす角は，t(-u + βe)（t > 0）と -u のなす角に等しく，
0° より大きく 90° より小さい。 -/
theorem angle_reflect {u e : E} (hu : u ≠ 0) (hue : inner ℝ u e = 0) (he : ‖e‖ = 1)
    {β t k : ℝ} (hβ : β ≠ 0) (ht : 0 < t) (hk : 0 < k) :
    InnerProductGeometry.angle (u + β • e) u =
        InnerProductGeometry.angle (t • (-u + β • e)) (-(k • u)) ∧
      0 < InnerProductGeometry.angle (u + β • e) u ∧
      InnerProductGeometry.angle (u + β • e) u < π / 2 := by
  have h₀ : inner ℝ u (β • e) = 0 := by rw [inner_smul_right, hue, mul_zero]
  have h₁ : inner ℝ (-u) (β • e) = 0 := by rw [inner_neg_left, h₀, neg_zero]
  have hb : β • e ≠ 0 := smul_ne_zero hβ (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero))
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ht, ← smul_neg,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hk, InnerProductGeometry.angle_comm _ u,
    InnerProductGeometry.angle_comm _ (-u),
    InnerProductGeometry.angle_add_eq_arctan_of_inner_eq_zero h₀ hu,
    InnerProductGeometry.angle_add_eq_arctan_of_inner_eq_zero h₁ (neg_ne_zero.2 hu), norm_neg]
  refine ⟨rfl, ?_, arctan_lt_pi_div_two _⟩
  rw [← arctan_zero]
  exact arctan_strictMono <| div_pos (norm_pos_iff.2 hb) (norm_pos_iff.2 hu)

end Angle

/-- 線分 CD 上の点 Y が C とも D とも異なるなら，D - Y は C - Y の負の数倍である。 -/
theorem exists_sub_eq_neg_smul {n : ℕ} {Y C D : EuclideanSpace ℝ (Fin n)}
    (h : Y ∈ segment ℝ C D) (hC : C ≠ Y) (hD : D ≠ Y) :
    ∃ k : ℝ, 0 < k ∧ D - Y = -(k • (C - Y)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have hb' : 0 < b := by
    refine hb.lt_of_ne fun h0 ↦ hC ?_
    rw [← h0, add_zero] at hab
    rw [← h0, hab, one_smul, zero_smul, add_zero]
  have ha' : 0 < a := by
    refine ha.lt_of_ne fun h0 ↦ hD ?_
    rw [← h0, zero_add] at hab
    rw [← h0, hab, one_smul, zero_smul, zero_add]
  refine ⟨a / b, by positivity, ?_⟩
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  field_simp
  ring

/-- 反射の法則（座標）：Y は線分 CD 上にあり，C，D，Y の第 j 座標は等しい。X - Y，Z - Y が C - Y と
第 j 座標軸の方向のベクトルの1次結合で，X，Z が面の同じ側にあり，∠XYC = ∠ZYD，
0° < ∠XYC < 90° ならば，Y での折れ線の向きは，第 j 座標の向きだけが反転する。 -/
theorem reflect_direction {n : ℕ} {j : Fin n} {X Y Z C D : EuclideanSpace ℝ (Fin n)}
    (hY : Y ∈ segment ℝ C D) (hC : C j = Y j) {α β α' β' : ℝ}
    (hX : X - Y = α • (C - Y) + β • EuclideanSpace.single j 1)
    (hZ : Z - Y = α' • (C - Y) + β' • EuclideanSpace.single j 1)
    (hs : 0 ≤ (X j - Y j) * (Z j - Y j)) (h : ∠ X Y C = ∠ Z Y D) (h₀ : 0 < ∠ X Y C)
    (h₁ : ∠ X Y C < π / 2) :
    X j ≠ Y j ∧ ∃ t, 0 < t ∧ (∀ i ≠ j, Z i - Y i = t * (Y i - X i)) ∧
      Z j - Y j = t * (X j - Y j) := by
  have hCY : C ≠ Y := by
    rintro rfl
    rw [angle_self_right] at h₁
    exact lt_irrefl _ h₁
  have hDY : D ≠ Y := by
    rintro rfl
    rw [h, angle_self_right] at h₁
    exact lt_irrefl _ h₁
  obtain ⟨k, hk, hD⟩ := exists_sub_eq_neg_smul hY hCY hDY
  have hXi (i) : X i - Y i = α * (C i - Y i) + β * (EuclideanSpace.single j (1 : ℝ)) i := by
    simpa using congrArg (fun V : EuclideanSpace ℝ (Fin n) ↦ V i) hX
  have hZi (i) : Z i - Y i = α' * (C i - Y i) + β' * (EuclideanSpace.single j (1 : ℝ)) i := by
    simpa using congrArg (fun V : EuclideanSpace ℝ (Fin n) ↦ V i) hZ
  have hXj : X j - Y j = β := by simpa [hC] using hXi j
  have hZj : Z j - Y j = β' := by simpa [hC] using hZi j
  have hue : inner ℝ (C - Y) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_right, hC]
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hX] at h h₀ h₁
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hZ, hD, ← smul_neg,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hk] at h
  rw [hXj, hZj] at hs
  obtain ⟨hβ, t, ht, e₁, e₂⟩ :=
    exists_ratio_of_angle_eq (sub_ne_zero.2 hCY) hue (by simp) hs h h₀ h₁
  refine ⟨fun h0 ↦ hβ (by rw [← hXj, h0, sub_self]), t, ht, fun i hi ↦ ?_, by rw [hXj, hZj, e₂]⟩
  have hx := hXi i
  have hz := hZi i
  have h0 : (EuclideanSpace.single j (1 : ℝ)) i = 0 := by simp [hi]
  rw [h0] at hx hz
  rw [hz, e₁]
  linear_combination t * hx

/-! ### 頂点・辺・面上の点の座標 -/

/-- 辺上の点は，ある1つの座標を除いて座標が 0 か 1 で，どの座標も 0 以上 1 以下である。 -/
theorem OnEdge.coord {n : ℕ} {X : EuclideanSpace ℝ (Fin n)} (h : OnEdge X) :
    (∃ k, ∀ i ≠ k, X i = 0 ∨ X i = 1) ∧ ∀ i, X i ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨A, B, ⟨hA, hB, k, _, hk⟩, a, b, ha, hb, hab, rfl⟩ := h
  constructor
  · refine ⟨k, fun i hi ↦ ?_⟩
    have : A i = B i := by
      by_contra h0
      exact hi (hk i h0)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← this, ← add_mul, hab, one_mul]
    exact hA i
  · intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hA i with h₁ | h₁ <;> rcases hB i with h₂ | h₂ <;> rw [h₁, h₂] <;>
      constructor <;> linarith

/-- ある1つの座標を除いて座標が 0 か 1 で，どの座標も 0 以上 1 以下の点は，辺上にある。 -/
theorem onEdge_of_coord {n : ℕ} {X : EuclideanSpace ℝ (Fin n)} {k : Fin n}
    (h : ∀ i ≠ k, X i = 0 ∨ X i = 1) (hk : X k ∈ Icc (0 : ℝ) 1) : OnEdge X := by
  refine ⟨X - X k • EuclideanSpace.single k 1, X + (1 - X k) • EuclideanSpace.single k 1,
    ⟨fun i ↦ ?_, fun i ↦ ?_, k, ?_, fun i hi ↦ ?_⟩, 1 - X k, X k, by linarith [hk.2], hk.1, by ring,
    ?_⟩
  · by_cases hi : i = k
    · subst hi; simp
    · simpa [hi] using h i hi
  · by_cases hi : i = k
    · subst hi; simp
    · simpa [hi] using h i hi
  · simp
  · by_contra h0
    exact hi (by simp [h0])
  · module

/-- 正方形の頂点でない点 Y を通る辺 AB について，A，B の第 j 座標が Y と等しい（Y の第 j 座標が 0 か 1
のとき）。 -/
theorem edge_coord {j : Fin 2} {Y A B : Plane} (hYj : Y j = 0 ∨ Y j = 1) (hY : ¬ IsVertex Y)
    (hAB : IsEdge A B) (h : Y ∈ segment ℝ A B) : A j = Y j ∧ B j = Y j := by
  obtain ⟨hA, hB, k, hk, hk'⟩ := hAB
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have hi (i) (hi : i ≠ k) : A i = B i := by
    by_contra h0
    exact hi (hk' i h0)
  have hval (i) (hi' : i ≠ k) : (a • A + b • B) i = A i := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hi i hi', ← add_mul, hab, one_mul]
  have hjk : j ≠ k := by
    rintro rfl
    refine hY fun i ↦ ?_
    by_cases h0 : i = j
    · rw [h0]; exact hYj
    · rw [hval i h0]; exact hA i
  exact ⟨(hval j hjk).symm, by rw [hval j hjk, hi j hjk]⟩

/-! ### (1) の補題 -/

/-- (1) の反射の法則：X，Y，Z が S の辺上にあり，Y の第 j 座標が 0 か 1 のとき，Y での折れ線の向きは
第 j 座標の向きだけが反転する。 -/
theorem Reflects₂.direction {j i : Fin 2} (hij : i ≠ j) {X Y Z : Plane} (h : Reflects₂ X Y Z)
    (hYj : Y j = 0 ∨ Y j = 1) (hX : OnEdge X) (hY : OnEdge Y) (hZ : OnEdge Z) :
    Y i ∈ Ioo (0 : ℝ) 1 ∧ ∃ t, 0 < t ∧ Z i - Y i = t * (Y i - X i) ∧
      Z j - Y j = t * (X j - Y j) := by
  obtain ⟨hv, A, B, hAB, hYAB, h, h₀, h₁⟩ := h
  have huniv (k : Fin 2) : k = i ∨ k = j := by omega
  obtain ⟨hAj, hBj⟩ := edge_coord hYj hv hAB hYAB
  have hAi : A i ≠ Y i := by
    intro h0
    have : A = Y := by
      ext k
      rcases huniv k with rfl | rfl <;> assumption
    rw [this, angle_self_right] at h₁
    exact lt_irrefl _ h₁
  have hd (V : Plane) : V - Y = ((V i - Y i) / (A i - Y i)) • (A - Y) +
      (V j - Y j) • EuclideanSpace.single j 1 := by
    ext k
    rcases huniv k with rfl | rfl
    · simp [hij, div_mul_cancel₀ _ (sub_ne_zero.2 hAi)]
    · simp [hAj]
  have hs : 0 ≤ (X j - Y j) * (Z j - Y j) := by
    have hx := hX.coord.2 j
    have hz := hZ.coord.2 j
    rcases hYj with h' | h' <;> rw [h']
    · exact mul_nonneg (by linarith [hx.1]) (by linarith [hz.1])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hz.2])
  obtain ⟨_, t, ht, e₁, e₂⟩ := reflect_direction hYAB hAj (hd X) (hd Z) hs h h₀ h₁
  refine ⟨?_, t, ht, e₁ i hij, e₂⟩
  have hyi := hY.coord.2 i
  refine ⟨hyi.1.lt_of_ne fun h0 ↦ hv fun k ↦ ?_, hyi.2.lt_of_ne fun h0 ↦ hv fun k ↦ ?_⟩
  · rcases huniv k with rfl | rfl
    exacts [Or.inl h0.symm, hYj]
  · rcases huniv k with rfl | rfl
    exacts [Or.inr h0, hYj]

/-- (1) の折れ線の向き：P₀P₁ → P₁P₂ → P₂P₃ → P₃P₄ は，辺で反射するごとに，辺に垂直な成分だけが
反転する。 -/
theorem Setting₂.directions {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    p₁ ∈ Ioo (0 : ℝ) 1 ∧ q₂ ∈ Ioo (0 : ℝ) 1 ∧ p ∈ Ioo (0 : ℝ) 1 ∧
      (∃ t, 0 < t ∧ 1 - p₁ = t * p₁ ∧ q₂ - 1 = -t) ∧
      (∃ t, 0 < t ∧ p - 1 = t * (p₁ - 1) ∧ -q₂ = t * (q₂ - 1)) ∧
      ∃ t, 0 < t ∧ p₄ - p = t * (p - 1) ∧ q₄ = t * q₂ := by
  obtain ⟨_, hE, h₁, h₂, h₃⟩ := h
  obtain ⟨m₁, t₁, ht₁, e₁, f₁⟩ := h₁.direction (j := 1) (i := 0) (by decide) (Or.inr rfl)
    (hE 0) (hE 1) (hE 2)
  obtain ⟨m₂, t₂, ht₂, e₂, f₂⟩ := h₂.direction (j := 0) (i := 1) (by decide) (Or.inr rfl)
    (hE 1) (hE 2) (hE 3)
  obtain ⟨m₃, t₃, ht₃, e₃, f₃⟩ := h₃.direction (j := 1) (i := 0) (by decide) (Or.inl rfl)
    (hE 2) (hE 3) (hE 4)
  simp only [P, Matrix.cons_val] at m₁ m₂ m₃ e₁ e₂ e₃ f₁ f₂ f₃
  exact ⟨m₁, m₂, m₃, ⟨t₁, ht₁, by simpa using e₁, by simpa using f₁⟩,
    ⟨t₂, ht₂, by simpa using f₂, by simpa using e₂⟩, t₃, ht₃, by simpa using e₃, by simpa using f₃⟩

/-- (1) の P₄ は，P₃ から左上に進んだ点なので，辺 x = 0 か辺 y = 1 の上にある。 -/
theorem Setting₂.edge₄ {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    (p₄ = 0 ∨ q₄ = 1) ∧ 0 ≤ p₄ ∧ q₄ ≤ 1 := by
  obtain ⟨_, ⟨hq₂, _⟩, ⟨_, hp⟩, _, _, t, ht, e, f⟩ := h.directions
  have hq : 0 < q₄ := by rw [f]; positivity
  have hlt : p₄ < 1 := by linarith [mul_pos ht (sub_pos.2 hp)]
  obtain ⟨⟨k, hk⟩, hm⟩ := (h.2.1 4).coord
  have h0 : p₄ ∈ Icc (0 : ℝ) 1 := hm 0
  have h1 : q₄ ∈ Icc (0 : ℝ) 1 := hm 1
  refine ⟨?_, h0.1, h1.2⟩
  by_cases hk0 : k = 0
  · have : q₄ = 0 ∨ q₄ = 1 := hk 1 (by rw [hk0]; decide)
    exact Or.inr (this.resolve_left hq.ne')
  · have : p₄ = 0 ∨ p₄ = 1 := hk 0 (Ne.symm hk0)
    exact Or.inl (this.resolve_right hlt.ne)

/-- (1) (あ)(い)：P₀P₁，P₁P₂，P₂P₃ の傾きの絶対値が等しいことから，p₁ = (2 - p)/2，
q₂ = 2(1 - p)/(2 - p)。 -/
theorem Setting₂.p₁_q₂ {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    p₁ = (2 - p) / 2 ∧ q₂ = 2 * (1 - p) / (2 - p) := by
  obtain ⟨⟨hp₁, _⟩, _, ⟨_, hp⟩, ⟨t, ht, e₁, f₁⟩, ⟨s, hs, e₂, f₂⟩, _⟩ := h.directions
  have h₁ : p₁ * (1 - q₂) = 1 - p₁ := by linear_combination -e₁ - p₁ * f₁
  have h₂ : 1 - p = p₁ * q₂ := by
    refine mul_right_cancel₀ (sub_ne_zero.2 (show 1 ≠ q₂ by linarith)) ?_
    linear_combination (q₂ - 1) * e₂ - (p₁ - 1) * f₂ - q₂ * h₁
  have h₃ : p₁ = (2 - p) / 2 := by linarith
  refine ⟨h₃, ?_⟩
  rw [eq_div_iff (by linarith)]
  rw [h₃] at h₂
  linarith

/-- (1) の P₃P₄ の傾き：P₄ は P₃ から p₁ : 1 の比で左上に進んだ点である。 -/
theorem Setting₂.slope₄ {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    p - p₄ = p₁ * q₄ := by
  obtain ⟨h₁, h₂⟩ := h.p₁_q₂
  obtain ⟨_, _, ⟨_, hp⟩, _, _, t, _, e, f⟩ := h.directions
  have : p₁ * q₂ = 1 - p := by
    have : 2 - p ≠ 0 := by linarith
    rw [h₁, h₂]
    field_simp
  rw [f]
  linear_combination -e - t * this

/-! ### (2) の補題 -/

/-- 面の点は，立方体 T の点である。 -/
theorem IsFace.subset {F : Set Space} (hF : IsFace F) : F ⊆ T := by
  obtain ⟨j, rfl | rfl⟩ := hF <;> exact fun _ h ↦ h.1

/-- T の点のどの座標も 0 以上 1 以下である。 -/
theorem coord_mem {X : Space} (h : X ∈ T) (i : Fin 3) : X i ∈ Icc (0 : ℝ) 1 := by
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-- T の面上にあり，辺上にない点は，第 j 座標が 0 か 1 なら，ほかの座標は 0 より大きく 1 より小さい。 -/
theorem coord_mem_Ioo {Y : Space} {j : Fin 3} (hY : Y ∈ T) (hYj : Y j = 0 ∨ Y j = 1)
    (hE : ¬ OnEdge Y) {i : Fin 3} (hi : i ≠ j) : Y i ∈ Ioo (0 : ℝ) 1 := by
  have h01 : ¬ (Y i = 0 ∨ Y i = 1) := by
    intro h
    have h3 : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l ≠ k, l = i ∨ l = j := by decide
    obtain ⟨k, hk⟩ := h3 i j hi
    refine hE (onEdge_of_coord (k := k) (fun l hl ↦ ?_) (coord_mem hY k))
    rcases hk l hl with rfl | rfl <;> assumption
  have := coord_mem hY i
  exact ⟨this.1.lt_of_ne fun h ↦ h01 (Or.inl h.symm), this.2.lt_of_ne fun h ↦ h01 (Or.inr h)⟩

/-- 第 j 座標が c で一定の点の集合 F の張る平面でも，第 j 座標は c である。 -/
theorem coord_of_mem_affineSpan {F : Set Space} {j : Fin 3} {c : ℝ} (hF : ∀ V ∈ F, V j = c)
    {V : Space} (hV : V ∈ affineSpan ℝ F) : V j = c := by
  refine affineSpan_induction hV hF fun r u v w hu hv hw ↦ ?_
  simp [hu, hv, hw]

/-- 平面上の直交する2つのベクトル d，a（≠ 0）の両方に垂直なベクトルは 0 である。 -/
theorem eq_zero_of_orthogonal {d₁ d₂ a₁ a₂ b₁ b₂ : ℝ} (hd : d₁ ≠ 0 ∨ d₂ ≠ 0)
    (ha : a₁ ≠ 0 ∨ a₂ ≠ 0) (had : a₁ * d₁ + a₂ * d₂ = 0) (hbd : b₁ * d₁ + b₂ * d₂ = 0)
    (hab : a₁ * b₁ + a₂ * b₂ = 0) : b₁ = 0 ∧ b₂ = 0 := by
  have hd' : 0 < d₁ ^ 2 + d₂ ^ 2 := by rcases hd with h | h <;> positivity
  have ha' : 0 < a₁ ^ 2 + a₂ ^ 2 := by rcases ha with h | h <;> positivity
  have hD : d₁ * a₂ - d₂ * a₁ ≠ 0 := by
    intro h
    have : (d₁ ^ 2 + d₂ ^ 2) * (a₁ ^ 2 + a₂ ^ 2) = 0 := by
      linear_combination (d₁ * a₂ - d₂ * a₁) * h + (a₁ * d₁ + a₂ * d₂) * had
    exact (mul_pos hd' ha').ne' this
  constructor
  · refine (mul_eq_zero.1 (?_ : (d₁ * a₂ - d₂ * a₁) * b₁ = 0)).resolve_left hD
    linear_combination a₂ * hbd - d₂ * hab
  · refine (mul_eq_zero.1 (?_ : (d₁ * a₂ - d₂ * a₁) * b₂ = 0)).resolve_left hD
    linear_combination d₁ * hab - a₁ * hbd

/-- 第 j 座標以外の2つの座標を i，k とおく。 -/
theorem exists_other_coords (j : Fin 3) : ∃ i k : Fin 3, i ≠ j ∧ k ≠ j ∧ i ≠ k ∧
    (∀ l, l = i ∨ l = k ∨ l = j) ∧ ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f i + f k + f j := by
  fin_cases j
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, fun f ↦ by simp; ring⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, fun f ↦ by simp; ring⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, fun f ↦ rfl⟩

/-- 第 j 座標が 0 で互いに垂直な2つのベクトル d，a（≠ 0）の両方に垂直なベクトルは，第 j 座標以外が
0 である。 -/
theorem eq_smul_single_of_orthogonal {j : Fin 3} {d a b : Space} (hd : d ≠ 0) (ha : a ≠ 0)
    (hdj : d j = 0) (haj : a j = 0) (had : inner ℝ a d = 0) (hbd : inner ℝ b d = 0)
    (hab : inner ℝ a b = 0) : b = b j • EuclideanSpace.single j (1 : ℝ) := by
  obtain ⟨i, k, hi, hk, _, hall, hsum⟩ := exists_other_coords j
  have hne {v : Space} (hv : v ≠ 0) (hvj : v j = 0) : v i ≠ 0 ∨ v k ≠ 0 := by
    by_contra! h0
    refine hv ?_
    ext l
    rcases hall l with rfl | rfl | rfl
    exacts [h0.1, h0.2, hvj]
  rw [NyushiMath.inner_eq_fin_three, hsum fun l ↦ _ * _] at had hbd hab
  rw [hdj, mul_zero, add_zero] at had hbd
  rw [haj, zero_mul, add_zero] at hab
  obtain ⟨e₁, e₂⟩ := eq_zero_of_orthogonal (hne hd hdj) (hne ha haj) had hbd hab
  ext l
  rcases hall l with rfl | rfl | rfl
  · simp [e₁, hi]
  · simp [e₂, hk]
  · simp

/-- 第 j 座標が一定の面と直交する平面は，第 j 座標軸に平行である。 -/
theorem PlanesPerp.single_mem_direction {F : Set Space} {j : Fin 3} {c : ℝ}
    {β : AffineSubspace ℝ Space} (hF : ∀ V ∈ F, V j = c) (h : PlanesPerp (affineSpan ℝ F) β) :
    EuclideanSpace.single j (1 : ℝ) ∈ β.direction := by
  obtain ⟨O, D, A, B, hO, hO', hD, hD', hA, hB, hDO, hAO, hBO, h₁, h₂, h₃⟩ := h
  have hdj : (D - O) j = 0 := by
    simp [coord_of_mem_affineSpan hF hO, coord_of_mem_affineSpan hF hD]
  have haj : (A - O) j = 0 := by
    simp [coord_of_mem_affineSpan hF hO, coord_of_mem_affineSpan hF hA]
  have hb : B - O ∈ β.direction := AffineSubspace.vsub_mem_direction hB hO'
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h₁ h₂ h₃
  rw [← sub_ne_zero] at hDO hAO hBO
  have key := eq_smul_single_of_orthogonal hDO hAO hdj haj h₁ h₂ h₃
  set b := B - O
  have hbj : b j ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at key
    exact hBO key
  have : EuclideanSpace.single j (1 : ℝ) = (b j)⁻¹ • b := by
    rw [eq_inv_smul_iff₀ hbj]
    exact key.symm
  rw [this]
  exact Submodule.smul_mem _ _ hb

/-- 3点 X，Y，Z の定める平面に平行で，互いに平行でない2つのベクトル u，e があるとき，平面に平行な
ベクトルは u，e の1次結合で表せる。 -/
theorem exists_coeff_of_mem_direction {X Y Z : Space} (h : AffineIndependent ℝ ![X, Y, Z])
    {u e v : Space} (hu : u ∈ (affineSpan ℝ {X, Y, Z}).direction)
    (he : e ∈ (affineSpan ℝ {X, Y, Z}).direction) (hue : LinearIndependent ℝ ![u, e])
    (hv : v ∈ (affineSpan ℝ {X, Y, Z}).direction) : ∃ α β : ℝ, v = α • u + β • e := by
  have h₂ : Module.finrank ℝ (affineSpan ℝ {X, Y, Z}).direction = 2 := by
    have hr : Set.range ![X, Y, Z] = {X, Y, Z} := by
      rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
    rw [direction_affineSpan, ← hr]
    exact h.finrank_vectorSpan (Fintype.card_fin 3)
  have hle : Submodule.span ℝ {u, e} ≤ (affineSpan ℝ {X, Y, Z}).direction :=
    Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption)
  have h₁ : Module.finrank ℝ (Submodule.span ℝ {u, e}) = 2 := by
    rw [← Matrix.range_cons_cons_empty u e ![], finrank_span_eq_card hue, Fintype.card_fin]
  rw [← Submodule.eq_of_le_of_finrank_eq hle (h₁.trans h₂.symm), Submodule.mem_span_pair] at hv
  obtain ⟨α, β, h⟩ := hv
  exact ⟨α, β, h.symm⟩

/-- (2) の反射の法則：X，Y，Z が T の面上にあり，Y の第 j 座標が 0 か 1 のとき，Y での折れ線の向きは
第 j 座標の向きだけが反転する。 -/
theorem Reflects₃.direction (j : Fin 3) {X Y Z : Space} (h : Reflects₃ X Y Z)
    (hYj : Y j = 0 ∨ Y j = 1) (hX : X ∈ T) (hZ : Z ∈ T) :
    (∀ i ≠ j, Y i ∈ Ioo (0 : ℝ) 1) ∧ ∃ t, 0 < t ∧ (∀ i ≠ j, Z i - Y i = t * (Y i - X i)) ∧
      Z j - Y j = t * (X j - Y j) := by
  obtain ⟨_, hE, hind, F, hF, hYF, hperp, C, D, hCD, hseg, h, h₀, h₁⟩ := h
  have hY := hF.subset hYF
  have hm (i) (hi : i ≠ j) := coord_mem_Ioo hY hYj hE hi
  refine ⟨hm, ?_⟩
  have hFj : ∀ V ∈ F, V j = Y j := by
    obtain ⟨k, hk⟩ := hF
    have hYk : Y k = 0 ∨ Y k = 1 := by
      rcases hk with rfl | rfl
      exacts [Or.inl hYF.2, Or.inr hYF.2]
    have hkj : k = j := by
      by_contra h0
      have := hm k h0
      rcases hYk with h' | h' <;> rw [h'] at this
      exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
    subst hkj
    intro V hV
    rcases hk with rfl | rfl <;> rw [hV.2, hYF.2]
  set S := affineSpan ℝ {X, Y, Z}
  have hXS : X ∈ S := subset_affineSpan ℝ _ (by simp)
  have hYS : Y ∈ S := subset_affineSpan ℝ _ (by simp)
  have hZS : Z ∈ S := subset_affineSpan ℝ _ (by simp)
  have hC : C ∈ F ∩ (S : Set Space) := by rw [hseg]; exact left_mem_segment ℝ C D
  have hCj := hFj C hC.1
  have hCY : C ≠ Y := by
    rintro rfl
    rw [angle_self_right] at h₁
    exact lt_irrefl _ h₁
  have hue : LinearIndependent ℝ ![C - Y, EuclideanSpace.single j (1 : ℝ)] := by
    refine LinearIndependent.pair_iff.2 fun s t h0 ↦ ?_
    have ht : t = 0 := by
      simpa [hCj] using congrArg (fun V : Space ↦ V j) h0
    rw [ht, zero_smul, add_zero] at h0
    exact ⟨(smul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hCY), ht⟩
  have hu : C - Y ∈ S.direction := AffineSubspace.vsub_mem_direction hC.2 hYS
  have he := hperp.single_mem_direction hFj
  obtain ⟨α, β, eX⟩ := exists_coeff_of_mem_direction hind hu he hue
    (AffineSubspace.vsub_mem_direction hXS hYS)
  obtain ⟨α', β', eZ⟩ := exists_coeff_of_mem_direction hind hu he hue
    (AffineSubspace.vsub_mem_direction hZS hYS)
  have hs : 0 ≤ (X j - Y j) * (Z j - Y j) := by
    have hx := coord_mem hX j
    have hz := coord_mem hZ j
    rcases hYj with h' | h' <;> rw [h']
    · exact mul_nonneg (by linarith [hx.1]) (by linarith [hz.1])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hz.2])
  exact (reflect_direction (hseg ▸ ⟨hYF, hYS⟩) hCj eX eZ hs h h₀ h₁).2

/-- (2) の折れ線の向き：Q₀Q₁ → Q₁Q₂ → Q₂Q₃ → Q₃Q₄ は，面で反射するごとに，面に垂直な成分だけが
反転する。 -/
theorem Setting₃.directions {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ}
    (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    (a₁ ∈ Ioo (0 : ℝ) 1 ∧ b₁ ∈ Ioo (0 : ℝ) 1) ∧ (a₂ ∈ Ioo (0 : ℝ) 1 ∧ c₂ ∈ Ioo (0 : ℝ) 1) ∧
      (a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1) ∧
      (∃ t, 0 < t ∧ a₂ - a₁ = t * a₁ ∧ 1 - b₁ = t * b₁ ∧ c₂ - 1 = -t) ∧
      (∃ t, 0 < t ∧ a - a₂ = t * (a₂ - a₁) ∧ b - 1 = t * (b₁ - 1) ∧ -c₂ = t * (c₂ - 1)) ∧
      ∃ t, 0 < t ∧ a₄ - a = t * (a - a₂) ∧ b₄ - b = t * (b - 1) ∧ c₄ = t * c₂ := by
  obtain ⟨_, hF, h₁, h₂, h₃⟩ := h
  have hT (i) : Q a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ i ∈ T := by
    obtain ⟨F, hF, h⟩ := hF i
    exact hF.subset h
  obtain ⟨m₁, t₁, ht₁, e₁, f₁⟩ := h₁.direction 2 (Or.inr rfl) (hT 0) (hT 2)
  obtain ⟨m₂, t₂, ht₂, e₂, f₂⟩ := h₂.direction 1 (Or.inr rfl) (hT 1) (hT 3)
  obtain ⟨m₃, t₃, ht₃, e₃, f₃⟩ := h₃.direction 2 (Or.inl rfl) (hT 2) (hT 4)
  have g₁ := e₁ 0 (by decide)
  have g₁' := e₁ 1 (by decide)
  have g₂ := e₂ 0 (by decide)
  have g₂' := e₂ 2 (by decide)
  have g₃ := e₃ 0 (by decide)
  have g₃' := e₃ 1 (by decide)
  simp only [Q, Matrix.cons_val] at g₁ g₁' g₂ g₂' g₃ g₃' f₁ f₂ f₃
  exact ⟨⟨m₁ 0 (by decide), m₁ 1 (by decide)⟩, ⟨m₂ 0 (by decide), m₂ 2 (by decide)⟩,
    ⟨m₃ 0 (by decide), m₃ 1 (by decide)⟩,
    ⟨t₁, ht₁, by simpa using g₁, by simpa using g₁', by simpa using f₁⟩,
    ⟨t₂, ht₂, g₂, f₂, by simpa using g₂'⟩, t₃, ht₃, g₃, g₃', by simpa using f₃⟩

/-- (2)(ii) の Q₄ は，Q₃ から x，z が増え y が減る向きに進んだ点なので，0 < c₄ で，面 x = 1，y = 0，
z = 1 のどれかの上にある。 -/
theorem Setting₃.face₄ {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    0 < c₄ ∧ (a₄ = 1 ∨ b₄ = 0 ∨ c₄ = 1) ∧ a₄ ≤ 1 ∧ 0 ≤ b₄ ∧ c₄ ≤ 1 := by
  obtain ⟨⟨⟨ha₁, _⟩, _⟩, ⟨_, ⟨hc₂, _⟩⟩, ⟨⟨ha, _⟩, ⟨_, hb⟩⟩, ⟨r, hr, e₁, _, _⟩, ⟨s, hs, e₂, _, _⟩,
    t, ht, e₃, f₃, g₃⟩ := h.directions
  have hc : 0 < c₄ := by rw [g₃]; positivity
  have h₁ : 0 < a₄ := by
    have : 0 < t * (a - a₂) := by rw [e₂, e₁]; positivity
    linarith
  have h₂ : b₄ < 1 := by linarith [mul_pos ht (sub_pos.2 hb)]
  obtain ⟨F, hF, h4⟩ := h.2.1 4
  have hT := hF.subset h4
  refine ⟨hc, ?_, hT.1.2, hT.2.1.1, hT.2.2.2⟩
  have : ∃ j, Q a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ 4 j = 0 ∨ Q a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ 4 j = 1 := by
    obtain ⟨j, rfl | rfl⟩ := hF
    exacts [⟨j, Or.inl h4.2⟩, ⟨j, Or.inr h4.2⟩]
  obtain ⟨j, hj⟩ := this
  fin_cases j
  · exact Or.inl ((hj : a₄ = 0 ∨ a₄ = 1).resolve_left h₁.ne')
  · exact Or.inr (Or.inl ((hj : b₄ = 0 ∨ b₄ = 1).resolve_right h₂.ne))
  · exact Or.inr (Or.inr ((hj : c₄ = 0 ∨ c₄ = 1).resolve_left hc.ne'))

/-- (2)(i)：xy 平面への正射影で Q₀，Q₁，Q₂ は一直線上に並ぶので，a₂ = a₁/b₁。 -/
theorem Setting₃.a₂_eq {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    a₂ = a₁ / b₁ := by
  obtain ⟨⟨_, ⟨hb₁, _⟩⟩, _, _, ⟨t, _, e, f, _⟩, _⟩ := h.directions
  rw [eq_div_iff hb₁.ne']
  linear_combination b₁ * e - a₁ * f

/-- (2)(ii) (く)(こ)：yz 平面への正射影を (1) と同様に考えて，b₁ = (2 - b)/2，
c₂ = 2(1 - b)/(2 - b)。 -/
theorem Setting₃.b₁_c₂ {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    b₁ = (2 - b) / 2 ∧ c₂ = 2 * (1 - b) / (2 - b) := by
  obtain ⟨_, ⟨_, ⟨_, hc₂⟩⟩, ⟨_, ⟨_, hb⟩⟩, ⟨t, _, _, e₁, f₁⟩, ⟨s, _, _, e₂, f₂⟩, _⟩ := h.directions
  have h₁ : b₁ * (1 - c₂) = 1 - b₁ := by linear_combination -e₁ - b₁ * f₁
  have h₂ : 1 - b = b₁ * c₂ := by
    refine mul_right_cancel₀ (sub_ne_zero.2 (show 1 ≠ c₂ by linarith)) ?_
    linear_combination (c₂ - 1) * e₂ - (b₁ - 1) * f₂ - c₂ * h₁
  have h₃ : b₁ = (2 - b) / 2 := by linarith
  refine ⟨h₃, ?_⟩
  rw [eq_div_iff (by linarith)]
  rw [h₃] at h₂
  linarith

/-- (2)(ii) (き)(け)：zx 平面への正射影の対称性から a₁ = a/2，これと (i) から a₂ = a/(2 - b)。 -/
theorem Setting₃.a₁_a₂ {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    a₁ = a / 2 ∧ a₂ = a / (2 - b) := by
  have h2 := h.a₂_eq
  obtain ⟨hb₁, _⟩ := h.b₁_c₂
  obtain ⟨_, _, ⟨_, ⟨_, hb⟩⟩, ⟨t, _, e₁, _, f₁⟩, ⟨s, _, e₂, _, f₂⟩, _⟩ := h.directions
  have h₁ : a₁ = a / 2 := by linear_combination (-1 / 2) * e₂ - (s + 1) / 2 * e₁ -
    a₁ / 2 * f₂ - (s + 1) * a₁ / 2 * f₁
  have : 2 - b ≠ 0 := by linarith
  refine ⟨h₁, ?_⟩
  rw [h2, h₁, hb₁]
  field_simp

/-- (2)(ii) の Q₃Q₄ の向き：Q₄ は，Q₃ から (a, -(2 - b), 2) の向きに進んだ点である。 -/
theorem Setting₃.slope₄ {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    2 * (a₄ - a) = a * c₄ ∧ 2 * (b - b₄) = (2 - b) * c₄ := by
  obtain ⟨_, h₂⟩ := h.b₁_c₂
  obtain ⟨_, h₃⟩ := h.a₁_a₂
  obtain ⟨_, _, ⟨_, ⟨_, hb⟩⟩, _, _, t, _, e₁, e₂, f⟩ := h.directions
  have hb' : 2 - b ≠ 0 := by linarith
  have h₄ : (2 - b) * c₂ = 2 * (1 - b) := by rw [h₂]; field_simp
  have h₅ : a * c₂ = 2 * (a - a₂) := by
    rw [h₂, h₃]
    field_simp
    ring
  constructor
  · rw [f]
    linear_combination 2 * e₁ - t * h₅
  · rw [f]
    linear_combination -2 * e₂ - t * h₄

/-! ### 存在の補題 -/

/-- D - Y が C - Y の負の数倍なら，Y は線分 CD 上にある。 -/
theorem mem_segment_of_sub_eq {n : ℕ} {Y C D : EuclideanSpace ℝ (Fin n)} {k : ℝ} (hk : 0 < k)
    (h : D - Y = -(k • (C - Y))) : Y ∈ segment ℝ C D := by
  have hD : D = Y + -(k • (C - Y)) := by rw [← h]; abel
  refine ⟨k / (1 + k), 1 / (1 + k), by positivity, by positivity, by field_simp; ring, ?_⟩
  rw [hD]
  match_scalars <;> field_simp
  ring

/-- (1) の条件の十分条件：A が X から辺（第 j 座標が一定）に下ろした垂線の足で，折れ線の向きが Y で
第 j 座標だけ反転するなら，Y での条件が成り立つ。 -/
theorem reflects₂_of {j : Fin 2} {X Y Z A B : Plane} {β t k : ℝ} (hAB : IsEdge A B)
    (hY : ¬ IsVertex Y) (hA : A j = Y j) (hAY : A ≠ Y) (hβ : β ≠ 0) (ht : 0 < t) (hk : 0 < k)
    (hB : B - Y = -(k • (A - Y))) (hX : X - Y = (A - Y) + β • EuclideanSpace.single j 1)
    (hZ : Z - Y = t • (-(A - Y) + β • EuclideanSpace.single j 1)) : Reflects₂ X Y Z := by
  refine ⟨hY, A, B, hAB, mem_segment_of_sub_eq hk hB, ?_⟩
  have hue : inner ℝ (A - Y) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_right, hA]
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [hX, hZ, hB]
  exact angle_reflect (sub_ne_zero.2 hAY) hue (by simp) hβ ht hk

/-- 1つの座標だけが異なる2頂点 A，B を結ぶ線分は，辺である。 -/
theorem isEdge_of {n : ℕ} {A B : EuclideanSpace ℝ (Fin n)} (hA : IsVertex A) (hB : IsVertex B)
    {k : Fin n} (hk : A k ≠ B k) (h : ∀ i ≠ k, A i = B i) : IsEdge A B :=
  ⟨hA, hB, k, hk, fun i hi ↦ by_contra fun h0 ↦ hi (h i h0)⟩

/-- (1) で P₃ から出た折れ線が辺に着くまでの P₄ の高さ τ：0 < τ ≤ 1 で，P₄ = (p - τ(2 - p)/2, τ) が
辺 x = 0 か辺 y = 1 の上にある。 -/
theorem exists_height₂ {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ p - τ * ((2 - p) / 2) ∧ (p - τ * ((2 - p) / 2) = 0 ∨ τ = 1) := by
  obtain ⟨hp₀, hp₁⟩ := hp
  have h2 : 0 < 2 - p := by linarith
  rcases le_total p (2 / 3) with h | h
  · have h0 : p - 2 * p / (2 - p) * ((2 - p) / 2) = 0 := by field_simp; ring
    refine ⟨2 * p / (2 - p), by positivity, ?_, h0.ge, Or.inl h0⟩
    rw [div_le_one h2]
    linarith
  · exact ⟨1, one_pos, le_rfl, by linarith, Or.inr rfl⟩

/-- (2) で Q₃ から出た折れ線の行き先：(a + σa/2, b - σ(2 - b)/2) は σ > 0 で辺 x = 1 か y = 0 に着く。
τ は σ と 1 の小さいほうで，Q₄ の高さである。 -/
theorem exists_height₃ {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ σ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ σ ∧ (τ = σ ∨ τ = 1) ∧ a + σ * (a / 2) ≤ 1 ∧
      0 ≤ b - σ * ((2 - b) / 2) ∧ (a + σ * (a / 2) = 1 ∨ b - σ * ((2 - b) / 2) = 0) := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  have h2 : 0 < 2 - b := by linarith
  have h1a : 0 < 1 - a := by linarith
  have e₁ : 2 * (1 - a) / a * (a / 2) = 1 - a := by field_simp
  have e₂ : 2 * b / (2 - b) * ((2 - b) / 2) = b := by field_simp
  obtain ⟨σ, hσ, h₁, h₂, h₃⟩ : ∃ σ : ℝ, 0 < σ ∧ a + σ * (a / 2) ≤ 1 ∧
      0 ≤ b - σ * ((2 - b) / 2) ∧ (a + σ * (a / 2) = 1 ∨ b - σ * ((2 - b) / 2) = 0) := by
    rcases le_total (2 * (1 - a) / a) (2 * b / (2 - b)) with h | h
    · have := mul_le_mul_of_nonneg_right h (show 0 ≤ (2 - b) / 2 by positivity)
      exact ⟨2 * (1 - a) / a, by positivity, by linarith, by linarith, Or.inl (by linarith)⟩
    · have := mul_le_mul_of_nonneg_right h (show 0 ≤ a / 2 by positivity)
      exact ⟨2 * b / (2 - b), by positivity, by linarith, by linarith, Or.inr (by linarith)⟩
  refine ⟨σ, min σ 1, lt_min hσ one_pos, min_le_right _ _, min_le_left _ _, ?_, h₁, h₂, h₃⟩
  exact min_choice σ 1

/-- (1) の5点が異なるための十分条件。 -/
theorem injective_P {p₁ q₂ p p₄ q₄ : ℝ} (h₁ : p₁ ≠ 1) (h₂ : p₁ ≠ 0) (h₃ : q₂ ≠ 0) (h₄ : q₂ ≠ 1)
    (h₅ : p ≠ 0) (h₆ : p ≠ 1) (h₇ : q₄ ≠ 0) (h₈ : p₄ ≠ p₁) (h₉ : p₄ ≠ 1) :
    Function.Injective (P p₁ q₂ p p₄ q₄) := by
  intro i j h
  have e₀ := congrArg (fun V : Plane ↦ V 0) h
  have e₁ := congrArg (fun V : Plane ↦ V 1) h
  fin_cases i <;> fin_cases j <;> simp_all [P, eq_comm]

/-- (2) の5点が異なるための十分条件。 -/
theorem injective_Q {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h₁ : b₁ ≠ 1) (h₂ : c₂ ≠ 0) (h₃ : c₂ ≠ 1)
    (h₄ : b ≠ 1) (h₅ : a ≠ 0) (h₆ : c₄ ≠ 0) (h₇ : a₄ ≠ a₁) (h₈ : b₄ ≠ 1) :
    Function.Injective (Q a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) := by
  intro i j h
  have e₀ := congrArg (fun V : Space ↦ V 0) h
  have e₁ := congrArg (fun V : Space ↦ V 1) h
  have e₂ := congrArg (fun V : Space ↦ V 2) h
  fin_cases i <;> fin_cases j <;> simp_all [Q, eq_comm]

/-! #### 立方体の面 -/

/-- T の点であることを座標ごとに確かめる。 -/
theorem mem_T_iff {X : Space} : X ∈ T ↔ ∀ i, X i ∈ Icc (0 : ℝ) 1 :=
  ⟨coord_mem, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- 第 j 座標が c の点は，T の面 x_j = c（c = 0, 1）を含む平面上にある。 -/
theorem mem_affineSpan_face {j : Fin 3} {c : ℝ} (hc : c = 0 ∨ c = 1) {V : Space} (hV : V j = c) :
    V ∈ affineSpan ℝ {X ∈ T | X j = c} := by
  obtain ⟨i, k, hi, hk, hik, hall, _⟩ := exists_other_coords j
  have hc' : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
  set K : Space := c • EuclideanSpace.single j 1
  have hK : K ∈ affineSpan ℝ {X ∈ T | X j = c} := by
    refine subset_affineSpan ℝ _ ⟨mem_T_iff.2 fun l ↦ ?_, by simp [K]⟩
    by_cases h : l = j
    · subst h; simpa [K] using hc'
    · simp [K, h]
  have hK' {l : Fin 3} (hl : l ≠ j) :
      K + EuclideanSpace.single l 1 ∈ affineSpan ℝ {X ∈ T | X j = c} := by
    refine subset_affineSpan ℝ _ ⟨mem_T_iff.2 fun m ↦ ?_, by simp [K, hl.symm]⟩
    by_cases h : m = j
    · subst h; simpa [K, hl.symm] using hc'
    · by_cases h' : m = l
      · subst h'; simp [K, h]
      · simp [K, h, h']
  have hd {l : Fin 3} (hl : l ≠ j) :
      EuclideanSpace.single l (1 : ℝ) ∈ (affineSpan ℝ {X ∈ T | X j = c}).direction := by
    have := AffineSubspace.vsub_mem_direction (hK' hl) hK
    rwa [vsub_eq_sub, add_sub_cancel_left] at this
  have hV' : V =
      (V i • EuclideanSpace.single i (1 : ℝ) + V k • EuclideanSpace.single k 1) +ᵥ K := by
    ext l
    rcases hall l with rfl | rfl | rfl
    · simp [K, hi, hik]
    · simp [K, hk, hik.symm]
    · simp [K, hi.symm, hk.symm, hV]
  rw [hV']
  exact AffineSubspace.vadd_mem_of_mem_direction
    (add_mem (Submodule.smul_mem _ _ (hd hi)) (Submodule.smul_mem _ _ (hd hk))) hK

/-- 面の内部の点 Y から面上を進むとき，辺上の点 Y + x を過ぎると面の外に出る（1つの座標についての
計算）。 -/
theorem le_one_of_mem_Icc {y x r : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hx : y + x = 0 ∨ y + x = 1)
    (hr : y + r * x ∈ Icc (0 : ℝ) 1) : r ≤ 1 := by
  obtain ⟨hy₀, hy₁⟩ := hy
  obtain ⟨hr₀, hr₁⟩ := hr
  rcases hx with h | h
  · obtain rfl : x = -y := by linarith
    refine le_of_mul_le_mul_right (?_ : r * y ≤ 1 * y) hy₀
    linarith
  · obtain rfl : x = 1 - y := by linarith
    refine le_of_mul_le_mul_right (?_ : r * (1 - y) ≤ 1 * (1 - y)) (by linarith)
    linarith

/-- u + βe，t(-u + βe)（u，e は1次独立，β ≠ 0，t > 0）だけ Y から進んだ点 X，Z と Y の定める平面は，
Y を通り u，e に平行な平面である。 -/
theorem mem_plane_iff {X Y Z u e : Space} {β t : ℝ} (hβ : β ≠ 0) (ht : 0 < t)
    (hX : X - Y = u + β • e) (hZ : Z - Y = t • (-u + β • e)) {V : Space} :
    V ∈ affineSpan ℝ {X, Y, Z} ↔ ∃ r s : ℝ, V = Y + r • u + s • e := by
  constructor
  · intro hV
    refine affineSpan_induction hV ?_ ?_
    · rintro W (rfl | rfl | rfl)
      · exact ⟨1, β, by rw [one_smul, add_assoc, ← hX]; abel⟩
      · exact ⟨0, 0, by simp⟩
      · refine ⟨-t, t * β, ?_⟩
        rw [← sub_add_cancel W Y, hZ]
        module
    · rintro c _ _ _ ⟨r₁, s₁, rfl⟩ ⟨r₂, s₂, rfl⟩ ⟨r₃, s₃, rfl⟩
      refine ⟨c * (r₁ - r₂) + r₃, c * (s₁ - s₂) + s₃, ?_⟩
      rw [vsub_eq_sub, vadd_eq_add]
      module
  · rintro ⟨r, s, rfl⟩
    have hY' : Y ∈ affineSpan ℝ {X, Y, Z} := subset_affineSpan ℝ _ (by simp)
    have h₁ : X - Y ∈ (affineSpan ℝ {X, Y, Z}).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hY'
    have h₂ : Z - Y ∈ (affineSpan ℝ {X, Y, Z}).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hY'
    have h₃ : Y + r • u + s • e =
        ((r / 2 + s / (2 * β)) • (X - Y) + ((s / (2 * β) - r / 2) / t) • (Z - Y)) +ᵥ Y := by
      rw [hX, hZ, vadd_eq_add]
      match_scalars <;> field_simp <;> ring
    rw [h₃]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)) hY'

/-- (2) の条件の十分条件：Y は面 x_j = c（c = 0, 1）の内部の点，C は X から面に下ろした垂線の足で
辺上にあり，D は直線 CY が再び辺と交わる点とする。折れ線の向きが Y で第 j 座標だけ反転するなら，
Y での条件が成り立つ。 -/
theorem reflects₃_of (j : Fin 3) {c : ℝ} (hc : c = 0 ∨ c = 1) {X Y Z C D : Space} {β t k : ℝ}
    (hYj : Y j = c) (hYi : ∀ i ≠ j, Y i ∈ Ioo (0 : ℝ) 1) (hCj : C j = c) (hCT : C ∈ T)
    (hDT : D ∈ T) (hCe : ∃ i ≠ j, C i = 0 ∨ C i = 1) (hDe : ∃ i ≠ j, D i = 0 ∨ D i = 1)
    (hβ : β ≠ 0) (ht : 0 < t) (hk : 0 < k)
    (hD : D - Y = -(k • (C - Y))) (hX : X - Y = (C - Y) + β • EuclideanSpace.single j 1)
    (hZ : Z - Y = t • (-(C - Y) + β • EuclideanSpace.single j 1)) : Reflects₃ X Y Z := by
  obtain ⟨i, k', hi, hk', hik, hall, _⟩ := exists_other_coords j
  have hu : ∃ l ≠ j, C l - Y l ≠ 0 := by
    obtain ⟨l, hl, h⟩ := hCe
    refine ⟨l, hl, fun h0 ↦ ?_⟩
    have := hYi l hl
    rw [← sub_eq_zero.1 h0] at this
    rcases h with h | h <;> rw [h] at this
    exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
  have hCY : C ≠ Y := by
    rintro rfl
    obtain ⟨l, _, h⟩ := hu
    exact h (sub_self _)
  have hYT : Y ∈ T := by
    refine mem_T_iff.2 fun l ↦ ?_
    by_cases h : l = j
    · rw [h, hYj]; rcases hc with rfl | rfl <;> simp
    · exact Ioo_subset_Icc_self (hYi l h)
  have hE : ¬ OnEdge Y := by
    intro h
    obtain ⟨m, hm⟩ := h.coord.1
    have : ∃ l, l ≠ m ∧ l ≠ j := by
      by_cases h0 : i = m
      · exact ⟨k', h0 ▸ hik.symm, hk'⟩
      · exact ⟨i, h0, hi⟩
    obtain ⟨l, hl, hl'⟩ := this
    have h1 := hYi l hl'
    rcases hm l hl with h | h <;> rw [h] at h1
    exacts [lt_irrefl _ h1.1, lt_irrefl _ h1.2]
  have hV : ¬ IsVertex Y := by
    intro h
    have h1 := hYi i hi
    rcases h i with h | h <;> rw [h] at h1
    exacts [lt_irrefl _ h1.1, lt_irrefl _ h1.2]
  have hue : inner ℝ (C - Y) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_right, hCj, hYj]
  have hplane {V : Space} := mem_plane_iff (V := V) hβ ht hX hZ
  have hDj : D j = c := by
    have := congrArg (fun V : Space ↦ V j) hD
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, hCj, hYj, sub_self, smul_zero,
      neg_zero] at this
    linarith
  have hD' (l) : D l = Y l + -k * (C l - Y l) := by
    have := congrArg (fun V : Space ↦ V l) hD
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  refine ⟨hV, hE, ?_, {V ∈ T | V j = c}, ⟨j, ?_⟩, ⟨hYT, hYj⟩, ?_, C, D, ?_, ?_, ?_⟩
  · -- X，Y，Z は一直線上にない
    rw [affineIndependent_iff_not_collinear_set,
      collinear_iff_of_mem (p₀ := Y) (by simp : Y ∈ ({X, Y, Z} : Set Space))]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv X (by simp)
    obtain ⟨s, hs⟩ := hv Z (by simp)
    obtain ⟨l, hl, hl'⟩ := hu
    rw [hr, vadd_eq_add, add_sub_cancel_right] at hX
    rw [hs, vadd_eq_add, add_sub_cancel_right] at hZ
    have e₁ : r * v j = β := by
      simpa [hCj, hYj] using congrArg (fun V : Space ↦ V j) hX
    have e₂ : r * v l = C l - Y l := by
      simpa [hl] using congrArg (fun V : Space ↦ V l) hX
    have e₃ : s * v j = t * β := by
      simpa [hCj, hYj] using congrArg (fun V : Space ↦ V j) hZ
    have e₄ : s * v l = t * -(C l - Y l) := by
      simpa [hl] using congrArg (fun V : Space ↦ V l) hZ
    have : t * β * (C l - Y l) = 0 := by
      linear_combination (1 / 2) * (s * v l * e₁ + β * e₄ - s * v j * e₂ - (C l - Y l) * e₃)
    exact mul_ne_zero (mul_ne_zero ht.ne' hβ) hl' this
  · rcases hc with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · -- 面と平面の直交：交線 CY，面上の垂線，面に垂直な直線
    have hwj : ∃ w : Space, w ≠ 0 ∧ w j = 0 ∧ inner ℝ w (C - Y) = 0 := by
      refine ⟨-(C k' - Y k') • EuclideanSpace.single i 1 +
        (C i - Y i) • EuclideanSpace.single k' 1, fun h0 ↦ ?_, by simp [hi.symm, hk'.symm], ?_⟩
      · have h₁ : C k' - Y k' = 0 := by
          have := congrArg (fun V : Space ↦ V i) h0
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hik, ↓reduceIte,
            smul_eq_mul, mul_one, mul_zero, add_zero, PiLp.zero_apply] at this
          linarith
        have h₂ : C i - Y i = 0 := by
          simpa [hik.symm] using congrArg (fun V : Space ↦ V k') h0
        obtain ⟨l, hl, hl'⟩ := hu
        rcases hall l with rfl | rfl | rfl
        exacts [hl' h₂, hl' h₁, hl rfl]
      · simp only [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
          PiLp.sub_apply, map_neg, map_one, one_mul, conj_trivial]
        ring
    obtain ⟨w, hw, hwj, hwu⟩ := hwj
    have he : EuclideanSpace.single j (1 : ℝ) ≠ 0 := by simp
    refine ⟨Y, C, Y + w, Y + EuclideanSpace.single j 1, mem_affineSpan_face hc hYj,
      hplane.2 ⟨0, 0, by simp⟩, mem_affineSpan_face hc hCj, hplane.2 ⟨1, 0, by simp⟩,
      mem_affineSpan_face hc (by simp [hYj, hwj]), hplane.2 ⟨0, 1, by simp⟩, hCY, by simpa using hw,
      by simp, ?_, ?_, ?_⟩ <;>
      rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
        ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    · rwa [add_sub_cancel_left]
    · rwa [add_sub_cancel_left, real_inner_comm]
    · rw [add_sub_cancel_left, add_sub_cancel_left]
      simp [EuclideanSpace.inner_single_right, hwj]
  · rintro rfl
    obtain ⟨l, _, hl⟩ := hu
    have := hD' l
    have : (1 + k) * (C l - Y l) = 0 := by linarith
    exact hl ((mul_eq_zero.1 this).resolve_left (by positivity))
  · -- 面と平面の共有する線分は CD
    ext V
    constructor
    · rintro ⟨⟨hVT, hVj⟩, hVP⟩
      obtain ⟨r, s, rfl⟩ := hplane.1 hVP
      have hs : s = 0 := by simpa [hCj, hYj] using hVj
      subst hs
      have hVl (l) : Y l + r * (C l - Y l) ∈ Icc (0 : ℝ) 1 := by
        simpa using mem_T_iff.1 hVT l
      have hr₁ : r ≤ 1 := by
        obtain ⟨l, hl, h⟩ := hCe
        exact le_one_of_mem_Icc (hYi l hl) (by rwa [add_sub_cancel]) (hVl l)
      have hr₂ : -r / k ≤ 1 := by
        obtain ⟨l, hl, h⟩ := hDe
        rw [hD' l] at h
        refine le_one_of_mem_Icc (hYi l hl) h ?_
        have : -r / k * (-k * (C l - Y l)) = r * (C l - Y l) := by field_simp
        rw [this]
        exact hVl l
      rw [div_le_one hk] at hr₂
      have hDeq : D = Y + -(k • (C - Y)) := by rw [← hD]; abel
      refine ⟨(r + k) / (1 + k), (1 - r) / (1 + k), div_nonneg (by linarith) (by positivity),
        div_nonneg (by linarith) (by positivity), by field_simp; ring, ?_⟩
      rw [hDeq]
      match_scalars <;> field_simp <;> ring
    · rintro ⟨p, q, hp, hq, hpq, rfl⟩
      refine ⟨⟨mem_T_iff.2 fun l ↦ ?_, ?_⟩, ?_⟩
      · exact convex_Icc (0 : ℝ) 1 (coord_mem hCT l) (coord_mem hDT l) hp hq hpq
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCj, hDj]
        rw [← add_mul, hpq, one_mul]
      · refine hplane.2 ⟨p - q * k, 0, ?_⟩
        have hDeq : D = Y + -(k • (C - Y)) := by rw [← hD]; abel
        obtain rfl : p = 1 - q := by linarith
        rw [hDeq]
        module
  · simp only [EuclideanGeometry.angle, vsub_eq_sub]
    rw [hX, hZ, hD]
    exact angle_reflect (sub_ne_zero.2 hCY) hue (by simp) hβ ht hk

/-! ### 設定を満たす配置の存在 -/

/-- 0 < p < 1 ならば，(1) の設定を満たす5点が存在する。 -/
theorem exists_setting₂ {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ p₁ q₂ p₄ q₄, Setting₂ p₁ q₂ p p₄ q₄ := by
  obtain ⟨τ, hτ, hτ₁, hx, hτe⟩ := exists_height₂ hp
  obtain ⟨hp₀, hp₁⟩ := hp
  have h2 : 0 < 2 - p := by linarith
  have h1 : 0 < 1 - p := by linarith
  have hx' : p - τ * ((2 - p) / 2) < p := by linarith [mul_pos hτ (half_pos h2)]
  have hq : 0 < 2 * (1 - p) / (2 - p) := by positivity
  have hq' : 1 - 2 * (1 - p) / (2 - p) = p / (2 - p) := by field_simp; ring
  have hq₁ : 2 * (1 - p) / (2 - p) < 1 := by
    have : 0 < p / (2 - p) := by positivity
    linarith
  have hne : p - τ * ((2 - p) / 2) ≠ (2 - p) / 2 := by
    intro h
    rcases hτe with h' | h'
    · linarith
    · rw [h'] at h
      linarith
  have hx₁ : p - τ * ((2 - p) / 2) ≤ 1 := by linarith
  refine ⟨(2 - p) / 2, 2 * (1 - p) / (2 - p), p - τ * ((2 - p) / 2), τ, ?_, ?_, ?_, ?_, ?_⟩
  · exact injective_P (by linarith) (by linarith) hq.ne' hq₁.ne hp₀.ne' hp₁.ne hτ.ne'
      hne (by linarith)
  · intro i
    fin_cases i
    · exact onEdge_of_coord (k := 0) (by simp [P]) (by simp [P])
    · exact onEdge_of_coord (k := 0) (by simp [P])
        (show (2 - p) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    · exact onEdge_of_coord (k := 1) (by simp [P]) ⟨hq.le, hq₁.le⟩
    · exact onEdge_of_coord (k := 0) (by simp [P]) ⟨hp₀.le, hp₁.le⟩
    · rcases hτe with h | h
      · refine onEdge_of_coord (k := 1) (fun i hi ↦ ?_) ⟨hτ.le, hτ₁⟩
        obtain rfl : i = 0 := by omega
        exact Or.inl h
      · refine onEdge_of_coord (k := 0) (fun i hi ↦ ?_) ⟨hx, hx₁⟩
        obtain rfl : i = 1 := by omega
        exact Or.inr h
  · -- P₁：辺 y = 1 での反射
    refine reflects₂_of (j := 1) (A := !₂[0, 1]) (B := !₂[1, 1]) (β := -1) (t := p / (2 - p))
      (k := p / (2 - p)) (isEdge_of (by simp [IsVertex]) (by simp [IsVertex]) (k := 0) (by simp)
      (by simp)) (fun h ↦ ?_) rfl (fun h ↦ ?_) (by simp) (by positivity) (by positivity) ?_ ?_ ?_
    · rcases h 0 with h | h <;> simp only [P, Matrix.cons_val] at h <;> linarith
    · have : (0 : ℝ) = (2 - p) / 2 := congrArg (fun V : Plane ↦ V 0) h
      linarith
    all_goals ext i; fin_cases i <;> simp [P] <;> field_simp <;> ring
  · -- P₂：辺 x = 1 での反射
    refine reflects₂_of (j := 0) (A := !₂[1, 1]) (B := !₂[1, 0]) (β := -(p / 2))
      (t := 2 * (1 - p) / p) (k := 2 * (1 - p) / p) (isEdge_of (by simp [IsVertex])
      (by simp [IsVertex]) (k := 1) (by simp) (by simp)) (fun h ↦ ?_) rfl (fun h ↦ ?_)
      (by simp [hp₀.ne']) (by positivity) (by positivity) ?_ ?_ ?_
    · have : 2 * (1 - p) / (2 - p) = 0 ∨ 2 * (1 - p) / (2 - p) = 1 := h 1
      rcases this with h | h <;> linarith
    · have : (1 : ℝ) = 2 * (1 - p) / (2 - p) := congrArg (fun V : Plane ↦ V 1) h
      linarith
    all_goals ext i; fin_cases i <;> simp [P] <;> field_simp <;> ring
  · -- P₃：辺 y = 0 での反射
    refine reflects₂_of (j := 1) (A := !₂[1, 0]) (B := !₂[0, 0]) (β := 2 * (1 - p) / (2 - p))
      (t := τ * (2 - p) / (2 * (1 - p))) (k := p / (1 - p)) (isEdge_of (by simp [IsVertex])
      (by simp [IsVertex]) (k := 0) (by simp) (by simp)) (fun h ↦ ?_) rfl (fun h ↦ ?_)
      hq.ne' (by positivity) (by positivity) ?_ ?_ ?_
    · have : p = 0 ∨ p = 1 := h 0
      rcases this with h | h <;> linarith
    · have : (1 : ℝ) = p := congrArg (fun V : Plane ↦ V 0) h
      linarith
    all_goals ext i; fin_cases i <;> simp [P] <;> field_simp
    ring

/-- 0 < a < 1，0 < b < 1 ならば，(2) の設定を満たす5点が存在する。 -/
theorem exists_setting₃ {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ∃ a₁ b₁ a₂ c₂ a₄ b₄ c₄, Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ := by
  obtain ⟨σ, τ, hτ, hτ₁, hτσ, hτe, hx, hy, he⟩ := exists_height₃ ha hb
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  have hσ : 0 < σ := hτ.trans_le hτσ
  have h2 : 0 < 2 - b := by linarith
  have h1 : 0 < 1 - b := by linarith
  have hx' : a + τ * (a / 2) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hτσ (half_pos ha₀).le]
  have hy' : 0 ≤ b - τ * ((2 - b) / 2) := by
    linarith [mul_le_mul_of_nonneg_right hτσ (half_pos h2).le]
  have hxτ : a < a + τ * (a / 2) := by linarith [mul_pos hτ (half_pos ha₀)]
  have hyτ : b - τ * ((2 - b) / 2) < b := by linarith [mul_pos hτ (half_pos h2)]
  have hxσ : a < a + σ * (a / 2) := by linarith [mul_pos hσ (half_pos ha₀)]
  have hyσ : b - σ * ((2 - b) / 2) < b := by linarith [mul_pos hσ (half_pos h2)]
  have hc : 0 < 2 * (1 - b) / (2 - b) := by positivity
  have hc₁ : 2 * (1 - b) / (2 - b) < 1 := by rw [div_lt_one h2]; linarith
  have ha₂ : 0 < a / (2 - b) := by positivity
  have ha₂' : a / (2 - b) < 1 := by rw [div_lt_one h2]; linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have ma₁ : a / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have mb₁ : (2 - b) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ma₄ : a + τ * (a / 2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hx'⟩
  have mb₄ : b - τ * ((2 - b) / 2) ∈ Icc (0 : ℝ) 1 := ⟨hy', by linarith⟩
  have maσ : a + σ * (a / 2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hx⟩
  have mbσ : b - σ * ((2 - b) / 2) ∈ Icc (0 : ℝ) 1 := ⟨hy, by linarith⟩
  refine ⟨a / 2, (2 - b) / 2, a / (2 - b), 2 * (1 - b) / (2 - b), a + τ * (a / 2),
    b - τ * ((2 - b) / 2), τ, ?_, ?_, ?_, ?_, ?_⟩
  · exact injective_Q (by linarith) hc.ne' hc₁.ne hb₁.ne ha₀.ne' hτ.ne' (by linarith)
      (by linarith)
  · intro i
    fin_cases i
    · exact ⟨_, ⟨2, Or.inl rfl⟩, ⟨h01, h01, h01⟩, rfl⟩
    · exact ⟨_, ⟨2, Or.inr rfl⟩, ⟨ma₁, mb₁, h11⟩, rfl⟩
    · exact ⟨_, ⟨1, Or.inr rfl⟩, ⟨⟨ha₂.le, ha₂'.le⟩, h11, ⟨hc.le, hc₁.le⟩⟩, rfl⟩
    · exact ⟨_, ⟨2, Or.inl rfl⟩, ⟨⟨ha₀.le, ha₁.le⟩, ⟨hb₀.le, hb₁.le⟩, h01⟩, rfl⟩
    · have hT : (!₂[a + τ * (a / 2), b - τ * ((2 - b) / 2), τ] : Space) ∈ T :=
        ⟨ma₄, mb₄, ⟨hτ.le, hτ₁⟩⟩
      rcases hτe with rfl | h
      · rcases he with h | h
        · exact ⟨_, ⟨0, Or.inr rfl⟩, hT, h⟩
        · exact ⟨_, ⟨1, Or.inl rfl⟩, hT, h⟩
      · exact ⟨_, ⟨2, Or.inr rfl⟩, hT, h⟩
  · -- Q₁：面 z = 1 での反射
    refine reflects₃_of 2 (Or.inr rfl) (C := !₂[0, 0, 1]) (D := !₂[a / (2 - b), 1, 1]) (β := -1)
      (t := b / (2 - b)) (k := b / (2 - b)) rfl (fun i hi ↦ ?_) rfl ⟨h01, h01, h11⟩
      ⟨⟨ha₂.le, ha₂'.le⟩, h11, h11⟩ ⟨0, by decide, Or.inl rfl⟩ ⟨1, by decide, Or.inr rfl⟩
      (by simp) (by positivity) (by positivity) ?_ ?_ ?_
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨show 0 < a / 2 by linarith, show a / 2 < 1 by linarith⟩
      · exact ⟨show 0 < (2 - b) / 2 by linarith, show (2 - b) / 2 < 1 by linarith⟩
    all_goals ext i; fin_cases i <;> simp [Q] <;> field_simp <;> ring
  · -- Q₂：面 y = 1 での反射
    refine reflects₃_of 1 (Or.inr rfl) (C := !₂[a / 2, 1, 1]) (D := !₂[a, 1, 0]) (β := -(b / 2))
      (t := 2 * (1 - b) / b) (k := 2 * (1 - b) / b) rfl (fun i hi ↦ ?_) rfl
      ⟨ma₁, h11, h11⟩ ⟨⟨ha₀.le, ha₁.le⟩, h11, h01⟩
      ⟨2, by decide, Or.inr rfl⟩ ⟨2, by decide, Or.inl rfl⟩
      (by simp [hb₀.ne']) (by positivity) (by positivity) ?_ ?_ ?_
    · obtain rfl | rfl : i = 0 ∨ i = 2 := by omega
      · exact ⟨ha₂, ha₂'⟩
      · exact ⟨hc, hc₁⟩
    all_goals ext i; fin_cases i <;> simp [Q] <;> field_simp <;> ring
  · -- Q₃：面 z = 0 での反射
    refine reflects₃_of 2 (Or.inl rfl) (C := !₂[a / (2 - b), 1, 0])
      (D := !₂[a + σ * (a / 2), b - σ * ((2 - b) / 2), 0]) (β := 2 * (1 - b) / (2 - b))
      (t := τ * (2 - b) / (2 * (1 - b))) (k := σ * (2 - b) / (2 * (1 - b))) rfl (fun i hi ↦ ?_) rfl
      ⟨⟨ha₂.le, ha₂'.le⟩, h11, h01⟩ ⟨maσ, mbσ, h01⟩
      ⟨1, by decide, Or.inr rfl⟩ ?_ hc.ne' (by positivity) (by positivity) ?_ ?_ ?_
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨ha₀, ha₁⟩
      · exact ⟨hb₀, hb₁⟩
    · rcases he with h | h
      · exact ⟨0, by decide, Or.inr h⟩
      · exact ⟨1, by decide, Or.inl h⟩
    all_goals ext i; fin_cases i <;> simp [Q] <;> field_simp <;> ring

/-! ### 主定理 -/

/-- (1) (あ) p₁ = (2 - p)/2，(い) q₂ = 2(1 - p)/(2 - p)。(う)(え) 0 < p ≤ 2/3 のとき
(p₄, q₄) = (0, 2p/(2 - p))，(う)(お) 2/3 ≤ p < 1 のとき (p₄, q₄) = ((3p - 2)/2, 1)。 -/
theorem part1 {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    p₁ = (2 - p) / 2 ∧ q₂ = 2 * (1 - p) / (2 - p) ∧
      (p ∈ Ioc 0 (2 / 3) → (p₄, q₄) = (0, 2 * p / (2 - p))) ∧
      (p ∈ Ico (2 / 3) 1 → (p₄, q₄) = ((3 * p - 2) / 2, 1)) := by
  obtain ⟨h₁, h₂⟩ := h.p₁_q₂
  obtain ⟨_, _, ⟨hp₀, hp₁⟩, _⟩ := h.directions
  have hs := h.slope₄
  obtain ⟨h₄, h₅, h₆⟩ := h.edge₄
  have h2p : 2 - p ≠ 0 := by linarith
  rw [h₁] at hs
  refine ⟨h₁, h₂, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h0 : p₄ = 0 := h₄.elim id fun h1 ↦ by
      rw [h1] at hs
      linarith [hp.2]
    refine Prod.ext h0 ((eq_div_iff h2p).2 ?_)
    rw [h0] at hs
    linarith
  · have h1 : q₄ = 1 := h₄.elim (fun h0 ↦ ?_) id
    · refine Prod.ext ?_ h1
      rw [h1] at hs
      change p₄ = (3 * p - 2) / 2
      linarith
    · rw [h0] at hs
      refine le_antisymm h₆ ?_
      have : (2 - p) * 1 ≤ (2 - p) * q₄ := by linarith [hp.1]
      exact le_of_mul_le_mul_left this (by linarith)

/-- (2)(i) (か) 2点 (0, 0, 0)，(a₁, b₁, 0) を通る直線と平面 y = 1 の交点は (a₁/b₁, 1, 0) で，
a₂ = a₁/b₁。 -/
theorem part2_1 {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    (line[ℝ, (!₂[0, 0, 0] : Space), !₂[a₁, b₁, 0]] : Set Space) ∩ {X | X 1 = 1} =
        {!₂[a₁ / b₁, 1, 0]} ∧
      a₂ = a₁ / b₁ := by
  refine ⟨?_, h.a₂_eq⟩
  obtain ⟨⟨_, ⟨hb₁, _⟩⟩, _⟩ := h.directions
  ext X
  simp only [mem_inter_iff, SetLike.mem_coe, mem_ofPred_eq, mem_singleton_iff,
    mem_affineSpan_pair_iff_exists_lineMap_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨⟨t, rfl⟩, h1⟩
    have ht : t * b₁ = 1 := by simpa using h1
    ext i
    fin_cases i
    · simp only [eq_div_iff hb₁.ne', Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, Matrix.cons_val, smul_eq_mul]
      linear_combination a₁ * ht
    · simpa using ht
    · simp
  · rintro rfl
    refine ⟨⟨1 / b₁, ?_⟩, rfl⟩
    ext i
    fin_cases i
    · simp [div_eq_inv_mul]
    · simp [hb₁.ne']
    · simp

/-- (2)(ii) (き) a₁ = a/2，(く) b₁ = (2 - b)/2，(け) a₂ = a/(2 - b)，(こ) c₂ = 2(1 - b)/(2 - b)。
(さ)(し) a₄ = 1，b₄ = 0 となる必要十分条件は 2/3 ≤ a < 1 かつ b = 2(1 - a) で，このとき
(す) c₄ = 2(1 - a)/a。(せ)(そ) 0 < a ≤ 2/3 かつ 2/3 ≤ b < 1 のとき
(a₄, b₄, c₄) = (3a/2, (3b - 2)/2, 1)。 -/
theorem part2_2 {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    a₁ = a / 2 ∧ b₁ = (2 - b) / 2 ∧ a₂ = a / (2 - b) ∧ c₂ = 2 * (1 - b) / (2 - b) ∧
      (a₄ = 1 ∧ b₄ = 0 ↔ a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a)) ∧
      (a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a) → c₄ = 2 * (1 - a) / a) ∧
      (a ∈ Ioc 0 (2 / 3) ∧ b ∈ Ico (2 / 3) 1 →
        (a₄, b₄, c₄) = (3 * a / 2, (3 * b - 2) / 2, 1)) := by
  obtain ⟨h₁, h₂⟩ := h.b₁_c₂
  obtain ⟨h₃, h₄⟩ := h.a₁_a₂
  obtain ⟨ha', hb'⟩ := h.slope₄
  obtain ⟨hc, hf, ha₄, hb₄, hc₄⟩ := h.face₄
  obtain ⟨_, _, ⟨⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩⟩, _⟩ := h.directions
  -- b = 2(1 - a) のとき，a₄ = 1 と b₄ = 0 は同値で，z = 1 に着くのは a₄ ≥ 1 のとき
  have key (h : a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a)) : a₄ = 1 ∧ b₄ = 0 := by
    obtain ⟨⟨h23, _⟩, rfl⟩ := h
    have hab : b₄ = 2 - 2 * a₄ := by linarith
    have : a₄ = 1 := by
      rcases hf with h0 | h0 | h0
      · exact h0
      · linarith
      · rw [h0] at ha'
        exact le_antisymm ha₄ (by linarith)
    exact ⟨this, by rw [hab, this]; ring⟩
  refine ⟨h₃, h₁, h₄, h₂, ⟨?_, key⟩, fun h ↦ ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    have h5 : a * c₄ ≤ a * 1 := mul_le_mul_of_nonneg_left hc₄ ha₀.le
    refine ⟨⟨by linarith, ha₁⟩, ?_⟩
    have : (c₄ + 2) * (b - 2 * (1 - a)) = 0 := by linear_combination hb' - 2 * ha'
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  · rw [(key h).1] at ha'
    rw [eq_div_iff ha₀.ne']
    linarith
  · rintro ⟨⟨_, ha⟩, ⟨hb, _⟩⟩
    -- x = 1，y = 0 に着くときは，同時に z = 1 にも着いている
    have h1 : c₄ = 1 := by
      rcases hf with h0 | h0 | h0
      · refine le_antisymm hc₄ (le_of_mul_le_mul_left (?_ : a * 1 ≤ a * c₄) ha₀)
        rw [h0] at ha'
        linarith
      · refine le_antisymm hc₄
          (le_of_mul_le_mul_left (?_ : (2 - b) * 1 ≤ (2 - b) * c₄) (by linarith))
        rw [h0] at hb'
        linarith
      · exact h0
    rw [h1] at ha' hb'
    refine Prod.ext ?_ (Prod.ext ?_ h1)
    · change a₄ = 3 * a / 2
      linarith
    · change b₄ = (3 * b - 2) / 2
      linarith

/-! ### 別解：展開 -/

namespace Alt.Unfold

/-- 展開：直線 y = 1，x = 1，y = 2 で順に折り返すと，P₂，P₃，P₄ は (1, 2 - q₂)，(2 - p, 2)，
(2 - p₄, 2 + q₄) に移り，どれも直線 OP₁（x = p₁y）上に並ぶ。 -/
theorem unfold₂ {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    1 = p₁ * (2 - q₂) ∧ 2 - p = p₁ * 2 ∧ 2 - p₄ = p₁ * (2 + q₄) := by
  obtain ⟨_, _, _, ⟨t, _, e₁, f₁⟩, ⟨s, _, e₂, f₂⟩, r, _, e₃, f₃⟩ := h.directions
  have h₂ : 1 = p₁ * (2 - q₂) := by linear_combination e₁ + p₁ * f₁
  have h₃ : 2 - p = p₁ * 2 := by
    linear_combination -e₂ + p₁ * f₂ + (1 + s) * h₂
  refine ⟨h₂, h₃, ?_⟩
  linear_combination -e₃ - p₁ * f₃ + (1 + r) * h₃ - r * h₂

/-- (1) 別解（展開）：(あ) p₁ = (2 - p)/2，(い) q₂ = 2(1 - p)/(2 - p)。(う)(え) 0 < p ≤ 2/3 のとき
(p₄, q₄) = (0, 2p/(2 - p))，(う)(お) 2/3 ≤ p < 1 のとき (p₄, q₄) = ((3p - 2)/2, 1)。 -/
theorem part1 {p₁ q₂ p p₄ q₄ : ℝ} (h : Setting₂ p₁ q₂ p p₄ q₄) :
    p₁ = (2 - p) / 2 ∧ q₂ = 2 * (1 - p) / (2 - p) ∧
      (p ∈ Ioc 0 (2 / 3) → (p₄, q₄) = (0, 2 * p / (2 - p))) ∧
      (p ∈ Ico (2 / 3) 1 → (p₄, q₄) = ((3 * p - 2) / 2, 1)) := by
  obtain ⟨h₂, h₃, h₄⟩ := unfold₂ h
  obtain ⟨_, _, ⟨_, hp₁⟩, _⟩ := h.directions
  obtain ⟨he, hp₄, hq₄⟩ := h.edge₄
  have h2p : 0 < 2 - p := by linarith
  obtain rfl : p₁ = (2 - p) / 2 := by linarith
  refine ⟨rfl, ?_, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [eq_div_iff h2p.ne']
    linarith
  · -- 直線は，x = 2 と y ≤ 3 の範囲で交わる
    have h0 : p₄ = 0 := he.elim id fun h1 ↦ by
      rw [h1] at h₄
      linarith [hp.2]
    refine Prod.ext h0 ((eq_div_iff h2p.ne').2 ?_)
    rw [h0] at h₄
    linarith
  · -- 直線は，y = 3 と x ≤ 2 の範囲で交わる
    have h1 : q₄ = 1 := he.elim (fun h0 ↦ ?_) id
    · refine Prod.ext ?_ h1
      rw [h1] at h₄
      change p₄ = (3 * p - 2) / 2
      linarith
    · rw [h0] at h₄
      refine le_antisymm hq₄ (le_of_mul_le_mul_left (?_ : (2 - p) * 1 ≤ (2 - p) * q₄) h2p)
      linarith [hp.1]

/-- 展開：平面 z = 1，y = 1，z = 2 で順に折り返すと，Q₂，Q₃，Q₄ は (a₂, 1, 2 - c₂)，(a, 2 - b, 2)，
(a₄, 2 - b₄, 2 + c₄) に移り，どれも直線 OQ₁（x = a₁z，y = b₁z）上に並ぶ。 -/
theorem unfold₃ {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    (a₂ = a₁ * (2 - c₂) ∧ 1 = b₁ * (2 - c₂)) ∧ (a = a₁ * 2 ∧ 2 - b = b₁ * 2) ∧
      a₄ = a₁ * (2 + c₄) ∧ 2 - b₄ = b₁ * (2 + c₄) := by
  obtain ⟨_, _, _, ⟨t, _, e₁, f₁, g₁⟩, ⟨s, _, e₂, f₂, g₂⟩, r, _, e₃, f₃, g₃⟩ := h.directions
  have h₂ : a₂ = a₁ * (2 - c₂) := by linear_combination e₁ + a₁ * g₁
  have h₂' : 1 = b₁ * (2 - c₂) := by linear_combination f₁ + b₁ * g₁
  have h₃ : a = a₁ * 2 := by linear_combination e₂ + a₁ * g₂ + (1 + s) * h₂
  have h₃' : 2 - b = b₁ * 2 := by linear_combination -f₂ + b₁ * g₂ + (1 + s) * h₂'
  refine ⟨⟨h₂, h₂'⟩, ⟨h₃, h₃'⟩, ?_, ?_⟩
  · linear_combination e₃ - a₁ * g₃ + (1 + r) * h₃ - r * h₂
  · linear_combination -f₃ - b₁ * g₃ + (1 + r) * h₃' - r * h₂'

/-- (2)(ii) 別解（展開）：(き) a₁ = a/2，(く) b₁ = (2 - b)/2，(け) a₂ = a/(2 - b)，
(こ) c₂ = 2(1 - b)/(2 - b)。(さ)(し) a₄ = 1，b₄ = 0 となる必要十分条件は 2/3 ≤ a < 1 かつ
b = 2(1 - a) で，このとき (す) c₄ = 2(1 - a)/a。(せ)(そ) 0 < a ≤ 2/3 かつ 2/3 ≤ b < 1 のとき
(a₄, b₄, c₄) = (3a/2, (3b - 2)/2, 1)。 -/
theorem part2_2 {a₁ b₁ a₂ c₂ a b a₄ b₄ c₄ : ℝ} (h : Setting₃ a₁ b₁ a₂ c₂ a b a₄ b₄ c₄) :
    a₁ = a / 2 ∧ b₁ = (2 - b) / 2 ∧ a₂ = a / (2 - b) ∧ c₂ = 2 * (1 - b) / (2 - b) ∧
      (a₄ = 1 ∧ b₄ = 0 ↔ a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a)) ∧
      (a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a) → c₄ = 2 * (1 - a) / a) ∧
      (a ∈ Ioc 0 (2 / 3) ∧ b ∈ Ico (2 / 3) 1 →
        (a₄, b₄, c₄) = (3 * a / 2, (3 * b - 2) / 2, 1)) := by
  obtain ⟨⟨h₂, h₂'⟩, ⟨h₃, h₃'⟩, h₄, h₄'⟩ := unfold₃ h
  obtain ⟨_, _, ⟨⟨ha₀, ha₁⟩, ⟨_, hb₁⟩⟩, _⟩ := h.directions
  obtain ⟨hc, hf, ha₄, hb₄, hc₄⟩ := h.face₄
  have h2b : 0 < 2 - b := by linarith
  obtain rfl : a₁ = a / 2 := by linarith
  obtain rfl : b₁ = (2 - b) / 2 := by linarith
  -- a₄ = 1，b₄ = 0 のとき，Q₄ を折り返した点 (1, 2, 2 + c₄) が直線上にある
  have hiff : a₄ = 1 ∧ b₄ = 0 ↔ a ∈ Ico (2 / 3) 1 ∧ b = 2 * (1 - a) := by
    constructor
    · rintro ⟨rfl, rfl⟩
      have : (2 + c₄) * (2 - b - 2 * a) = 0 := by linear_combination 4 * h₄ - 2 * h₄'
      have hb := (mul_eq_zero.1 this).resolve_left (by positivity)
      have : a * c₄ ≤ a * 1 := mul_le_mul_of_nonneg_left hc₄ ha₀.le
      exact ⟨⟨by linarith, ha₁⟩, by linarith⟩
    · rintro ⟨⟨ha, _⟩, rfl⟩
      have h1 : a₄ = 1 := by
        rcases hf with h0 | h0 | h0
        · exact h0
        · linarith
        · rw [h0] at h₄
          exact le_antisymm ha₄ (by linarith)
      exact ⟨h1, by linarith⟩
  refine ⟨rfl, rfl, ?_, ?_, hiff, fun h ↦ ?_, ?_⟩
  · rw [eq_div_iff h2b.ne']
    linear_combination (2 - b) * h₂ - a * h₂'
  · rw [eq_div_iff h2b.ne']
    linarith
  · rw [(hiff.2 h).1] at h₄
    rw [eq_div_iff ha₀.ne']
    linarith
  · -- 直線は，平面 z = 3 と x ≤ 1，y ≤ 2 の範囲で交わる
    rintro ⟨⟨_, ha⟩, ⟨hb, _⟩⟩
    have h1 : c₄ = 1 := by
      rcases hf with h0 | h0 | h0
      · refine le_antisymm hc₄ (le_of_mul_le_mul_left (?_ : a * 1 ≤ a * c₄) ha₀)
        rw [h0] at h₄
        linarith
      · refine le_antisymm hc₄ (le_of_mul_le_mul_left (?_ : (2 - b) * 1 ≤ (2 - b) * c₄) h2b)
        rw [h0] at h₄'
        linarith
      · exact h0
    rw [h1] at h₄ h₄'
    refine Prod.ext ?_ (Prod.ext ?_ h1)
    · change a₄ = 3 * a / 2
      linarith
    · change b₄ = (3 * b - 2) / 2
      linarith

end Alt.Unfold

end NyushiMath.Keio.Y2025.Medicine.Problem04
