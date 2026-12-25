module

public import Mathlib

/-!
# 空間ベクトル

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 3点を通る平面上の点のベクトル表示：X が3点 O, P, Q を通る平面上にある ⇔
  OX = s OP + t OQ と書ける。任意の点 O から見ると，X が平面 LMN 上にある ⇔
  OX = a OL + b OM + c ON，a + b + c = 1 と書ける。
- 直線のベクトル方程式：直線 ℓ（1次元）とその上の点 P について，ℓ 上の点は X = P + tv（v ≠ 0）と書ける。
  点 P と方向ベクトル v，2点 A, B，点 P と傾き m で与えた直線も同じ形・方程式で書く。直線は，その上の
  異なる2点を通る直線に一致する。
- 共面条件（逆）：4点 A, D, E, P が同一平面上にあり AD, AE が1次独立ならば AP = s AD + u AE と
  書ける。
- 4点 O, A, B, C が同一平面上にない ⟺ OA, OB, OC が1次独立。このとき OX を OA, OB, OC で表す
  係数はただ一通り（係数比較）で，空間（3次元）ではどの OX もそう表せる（空間ベクトルの基本定理）。
  互いに直交する 0 でない3ベクトルでの係数比較も置く。AP = s AB + t AC なら4点 A, B, C, P は同一平面上
  にある（共面条件）。Mathlib にあるのは3点の `affineIndependent_iff_not_collinear` で，4点の同一平面と
  1次独立の同値はない。
- 3点 A, B, C が一直線上にない（アフィン独立）⇔ AB, AC が1次独立。このとき AX を AB, AC で表す
  係数はただ一通り（係数比較の平面版）。座標空間では ⇔ AB × AC ≠ 0（外積）。
- 平面 ABC の方向は AB, AC で張られる。ベクトル v が平面 ABC に垂直 ⇔ v ⊥ AB かつ v ⊥ AC。
  直線 PQ が平面 ABC に垂直 ⇔ PQ ⊥ AB かつ PQ ⊥ AC。
- 平面の方程式：一直線上にない3点 A, B, C が平面 ax + by + cz + d = 0 上にあれば，平面 ABC は
  この平面（一般形は0でない線形関数 φ で φ(X) = d，内積空間では n ⊥ AB, AC のとき n · AX = 0）。
  点 P₀ を通り n に垂直な平面の方程式 n₀(x - x₀) + n₁(y - y₀) + n₂(z - z₀) = 0。
- 1次結合の大きさ・内積の展開：|su + tv|² = s²|u|² + 2st u·v + t²|v|²，
  (x₁u + y₁v)·(x₂u + y₂v) = x₁x₂|u|² + (x₁y₂ + y₁x₂) u·v + y₁y₂|v|²。Mathlib にあるのは
  `norm_add_sq_real`（|x + y|² の展開）で，スカラー倍つきの形はない。
- 2直線が垂直 ⟺ 方向ベクトルの内積が 0（2点で与えた直線どうし，方向ベクトルで与えた直線）。

点は実ベクトル空間 `V` の元とする（座標空間 `EuclideanSpace ℝ (Fin 3)`・`ℝ × ℝ × ℝ` のどちらにも
使う）。垂直を使うものは内積空間 `E` の元とする。

3点のアフィン独立と2辺のベクトルの1次独立の同値は，Mathlib の
`affineIndependent_iff_linearIndependent_vsub` の添字（`Fin 3` から基準点を除いた部分型）を
`![AB, AC]` の形に直したもの。外積の形は `crossProduct_ne_zero_iff_linearIndependent` につなぐ。

平面上の点のベクトル表示について，Mathlib には平面を `affineSpan` で表した形はなく，
`AffineSubspace.vsub_right_mem_direction_iff_mem`・`direction_affineSpan`・
`vectorSpan_eq_span_vsub_set_right`・`Submodule.mem_span_pair` を組み合わせて示す。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### 直線のベクトル方程式 -/

/-- 直線のベクトル方程式（点と方向ベクトル）：点 P を通り v に平行な直線上の点は，X = P + tv と
表される点。 -/
theorem mem_mk'_span_singleton_iff {P v X : V} :
    X ∈ AffineSubspace.mk' P (ℝ ∙ v) ↔ ∃ t : ℝ, X = P + t • v := by
  rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  exact exists_congr fun t ↦ by rw [vsub_eq_sub, eq_comm, sub_eq_iff_eq_add']

/-- 直線のベクトル方程式：直線 ℓ（1次元）とその上の点 P について，v ≠ 0 があって，ℓ 上の点は
X = P + tv と表される点。 -/
theorem exists_forall_mem_iff_eq_add_smul {ℓ : AffineSubspace ℝ V}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {P : V} (hP : P ∈ ℓ) :
    ∃ v : V, v ≠ 0 ∧ ∀ X, X ∈ ℓ ↔ ∃ t : ℝ, X = P + t • v := by
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.1 hℓ
  refine ⟨v, fun h' ↦ hv (Subtype.ext h'), fun X ↦ ?_⟩
  have hs : ℓ.direction = ℝ ∙ (v : V) := by
    refine le_antisymm (fun w hw ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 v.property)
    obtain ⟨c, hc⟩ := h ⟨w, hw⟩
    exact Submodule.mem_span_singleton.2 ⟨c, congrArg ((↑) : ℓ.direction → V) hc⟩
  rw [← mem_mk'_span_singleton_iff, ← hs, AffineSubspace.mk'_eq hP]

/-- 直線のベクトル方程式（2点）：直線 AB 上の点は，X = A + t AB→ と表される点。 -/
theorem mem_line_iff_exists_eq_add_smul {A B X : V} :
    X ∈ line[ℝ, A, B] ↔ ∃ t : ℝ, X = A + t • (B - A) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  exact exists_congr fun t ↦ by rw [AffineMap.lineMap_apply_module', eq_comm, add_comm]
open Filter Topology Set

/-- 直線は，その上の異なる2点を通る直線：直線 ℓ（1次元）上の異なる2点 P, Q について ℓ は直線 PQ。 -/
theorem eq_line_of_mem_of_mem {ℓ : AffineSubspace ℝ V}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {P Q : V} (hP : P ∈ ℓ) (hQ : Q ∈ ℓ) (hPQ : P ≠ Q) :
    ℓ = line[ℝ, P, Q] := by
  obtain ⟨v, hv, h⟩ := exists_forall_mem_iff_eq_add_smul hℓ hP
  obtain ⟨q, rfl⟩ := (h Q).1 hQ
  have hq : q ≠ 0 := by rintro rfl; simp at hPQ
  ext X
  rw [h, mem_line_iff_exists_eq_add_smul]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t / q, by rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hq]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * q, by rw [add_sub_cancel_left, smul_smul]⟩

/-- 点と傾きで与えた直線の方程式：点 P を通り傾き m の直線は y = m(x - p₁) + p₂。
`mem_mk'_span_singleton_iff` で v = (1, m) の場合。 -/
theorem mem_mk'_span_slope_iff {P X : ℝ × ℝ} {m : ℝ} :
    X ∈ AffineSubspace.mk' P (ℝ ∙ ((1, m) : ℝ × ℝ)) ↔ X.2 = m * (X.1 - P.1) + P.2 := by
  rw [mem_mk'_span_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp
    ring
  · intro h
    exact ⟨X.1 - P.1, Prod.ext (by simp) (by simp [h]; ring)⟩

/-- 点と傾きで与えた直線の方程式（`EuclideanSpace` の形）：点 P を通り傾き m の直線は
y = m(x - p₁) + p₂。`mem_mk'_span_singleton_iff` で v = (1, m) の場合。 -/
theorem mem_mk'_span_slope_iff_fin_two {P X : EuclideanSpace ℝ (Fin 2)} {m : ℝ} :
    X ∈ AffineSubspace.mk' P (ℝ ∙ (!₂[1, m] : EuclideanSpace ℝ (Fin 2))) ↔
      X 1 = m * (X 0 - P 0) + P 1 := by
  rw [mem_mk'_span_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp
    ring
  · intro h
    refine ⟨X 0 - P 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [h]; ring

/-! ### 平面上の点のベクトル表示 -/

/-- 3点を通る平面上の点のベクトル表示：点 X が3点 O, P, Q を通る平面上にあるのは，
OX→ = s OP→ + t OQ→ をみたす実数 s, t があるとき。 -/
theorem mem_affineSpan_iff_exists_vsub_eq {O P Q X : V} :
    X ∈ affineSpan ℝ {O, P, Q} ↔ ∃ s t : ℝ, X -ᵥ O = s • (P -ᵥ O) + t • (Q -ᵥ O) := by
  have hO : O ∈ ({O, P, Q} : Set V) := by simp
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ hO),
    direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hO, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton, vsub_self, Submodule.span_insert_zero,
    Submodule.mem_span_pair]
  exact exists₂_congr fun s t ↦ eq_comm

/-- 共面条件：OX→ = a OL→ + b OM→ + c ON→，a + b + c = 1 ならば，点 X は平面 LMN 上にある。 -/
theorem mem_affineSpan_of_vsub_eq {O L M N X : V} {a b c : ℝ}
    (habc : a + b + c = 1) (hX : X -ᵥ O = a • (L -ᵥ O) + b • (M -ᵥ O) + c • (N -ᵥ O)) :
    X ∈ affineSpan ℝ {L, M, N} := by
  have ha : a = 1 - b - c := by linarith
  subst ha
  have hX' : X = (b • (M -ᵥ L) + c • (N -ᵥ L)) +ᵥ L := by
    simp only [vsub_eq_sub, vadd_eq_add] at hX ⊢
    linear_combination (norm := module) hX
  rw [hX']
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan]
  exact add_mem (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))

/-- 平面上の点のベクトル表示（任意の点 O から見た形）：点 X が3点 L, M, N を通る平面上にあるのは，
OX→ = a OL→ + b OM→ + c ON→（a + b + c = 1）をみたす実数 a, b, c があるとき。
`mem_affineSpan_iff_exists_vsub_eq`（O = L の場合）で a = 1 - b - c とおいたもの。 -/
theorem mem_affineSpan_iff_exists_add_eq_one {O L M N X : V} :
    X ∈ affineSpan ℝ {L, M, N} ↔ ∃ a b c : ℝ, a + b + c = 1 ∧
      X -ᵥ O = a • (L -ᵥ O) + b • (M -ᵥ O) + c • (N -ᵥ O) := by
  constructor
  · intro hX
    obtain ⟨s, t, h⟩ := mem_affineSpan_iff_exists_vsub_eq.1 hX
    refine ⟨1 - s - t, s, t, by ring, ?_⟩
    simp only [vsub_eq_sub] at h ⊢
    linear_combination (norm := module) h
  · rintro ⟨a, b, c, habc, hX⟩
    exact mem_affineSpan_of_vsub_eq habc hX

/-- 共面条件（逆）：4点 A, D, E, P が同一平面上にあり，AD→, AE→ が1次独立ならば，
AP→ = s AD→ + u AE→ をみたす実数 s, u がある。 -/
theorem exists_eq_add_of_coplanar {A D E P : V}
    (hc : Coplanar ℝ ({A, D, E, P} : Set V))
    (hi : LinearIndependent ℝ ![D -ᵥ A, E -ᵥ A]) :
    ∃ s u : ℝ, P -ᵥ A = s • (D -ᵥ A) + u • (E -ᵥ A) := by
  have hle : Submodule.span ℝ {D -ᵥ A, E -ᵥ A} ≤
      vectorSpan ℝ ({A, D, E, P} : Set V) := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hfin := hc.finiteDimensional_vectorSpan
  have h2 : Module.finrank ℝ (Submodule.span ℝ {D -ᵥ A, E -ᵥ A}) = 2 := by
    have := finrank_span_eq_card hi
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      ← Set.insert_eq] at this
    simpa using this
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (by rw [h2]; exact coplanar_iff_finrank_le_two.1 hc)
  have hP : P -ᵥ A ∈ Submodule.span ℝ {D -ᵥ A, E -ᵥ A} :=
    heq ▸ vsub_mem_vectorSpan ℝ (by simp) (by simp)
  obtain ⟨s, u, h⟩ := Submodule.mem_span_pair.1 hP
  exact ⟨s, u, h.symm⟩

/-- 同一平面上にない条件：4点 O, A, B, C が同一平面上にない ⟺ OA→, OB→, OC→ が1次独立。 -/
theorem not_coplanar_iff_linearIndependent {O A B C : V} :
    ¬ Coplanar ℝ ({O, A, B, C} : Set V) ↔ LinearIndependent ℝ ![A -ᵥ O, B -ᵥ O, C -ᵥ O] := by
  have hr : Set.range ![O, A, B, C] = {O, A, B, C} := by
    ext
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  have := finite_vectorSpan_of_finite ℝ (Set.toFinite ({O, A, B, C} : Set V))
  have h : ¬ Coplanar ℝ ({O, A, B, C} : Set V) ↔ AffineIndependent ℝ ![O, A, B, C] := by
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ (n := 3) (by simp), hr,
      coplanar_iff_finrank_le_two]
    omega
  rw [h, affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
  congr!
  ext i : 1
  fin_cases i <;> rfl

/-- 同一平面上にない条件（係数の形）：4点 O, A, B, C が同一平面上にない ⟺
x OA→ + y OB→ + z OC→ = 0 ならば x = y = z = 0。`not_coplanar_iff_linearIndependent` を
係数で書いたもの。 -/
theorem not_coplanar_iff {O A B C : V} :
    ¬ Coplanar ℝ ({O, A, B, C} : Set V) ↔ ∀ x y z : ℝ,
      x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  rw [not_coplanar_iff_linearIndependent, Fintype.linearIndependent_iff]
  constructor
  · intro h x y z hxyz
    have := h ![x, y, z] (by simpa [Fin.sum_univ_three] using hxyz)
    exact ⟨this 0, this 1, this 2⟩
  · intro h g hg
    obtain ⟨h₀, h₁, h₂⟩ := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    intro i
    fin_cases i <;> assumption

/-- 4点 O, A, B, C が同一平面上にないとき，OA→, OB→, OC→ は1次独立：
x OA→ + y OB→ + z OC→ = 0 ならば x = y = z = 0。`not_coplanar_iff` の ⇒。 -/
theorem eq_zero_of_not_coplanar {O A B C : V}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set V))
    {x y z : ℝ} (hxyz : x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  not_coplanar_iff.1 h x y z hxyz

/-- 係数比較：4点 O, A, B, C が同一平面上にないとき，OX→ を OA→, OB→, OC→ で表す係数は
ただ一通り。 -/
theorem coeff_eq_of_not_coplanar {O A B C : V}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set V))
    {x y z x' y' z' : ℝ}
    (he : x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) =
      x' • (A -ᵥ O) + y' • (B -ᵥ O) + z' • (C -ᵥ O)) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_not_coplanar h (x := x - x') (y := y - y') (z := z - z')
    (by linear_combination (norm := module) he)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 空間ベクトルの基本定理：3次元の空間で，4点 O, A, B, C が同一平面上にないとき，どのベクトル
OX→ も OX→ = x OA→ + y OB→ + z OC→ と表せる（表し方がただ一通りであることは
`coeff_eq_of_not_coplanar`）。 -/
theorem exists_eq_add_of_not_coplanar (hV : Module.finrank ℝ V = 3) {O A B C : V}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set V)) (X : V) :
    ∃ x y z : ℝ, X -ᵥ O = x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hspan := (not_coplanar_iff_linearIndependent.1 h).span_eq_top_of_card_eq_finrank
    (by simp [hV])
  have hmem : X -ᵥ O ∈ Submodule.span ℝ (Set.range ![A -ᵥ O, B -ᵥ O, C -ᵥ O]) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  exact ⟨g 0, g 1, g 2, by rw [← hg, Fin.sum_univ_three]; simp⟩

/-- 共面条件：AP→ = s AB→ + t AC→ ならば，4点 A, B, C, P は同一平面上にある
（`mem_affineSpan_iff_exists_vsub_eq` で P は平面 ABC 上にある）。逆は `exists_eq_add_of_coplanar`。 -/
theorem coplanar_of_vsub_eq {A B C P : V} {s t : ℝ}
    (h : P -ᵥ A = s • (B -ᵥ A) + t • (C -ᵥ A)) : Coplanar ℝ ({A, B, C, P} : Set V) := by
  have hmem : P ∈ affineSpan ℝ {A, B, C} := mem_affineSpan_iff_exists_vsub_eq.2 ⟨s, t, h⟩
  rw [show ({A, B, C, P} : Set V) = insert P {A, B, C} by ext; simp; tauto,
    coplanar_insert_iff_of_mem_affineSpan hmem]
  exact coplanar_triple ℝ A B C

/-- 係数比較（互いに直交する3ベクトル）：0 でない u, v, w が互いに直交するとき，
xu + yv + zw = x'u + y'v + z'w ならば x = x'，y = y'，z = z'。`coeff_eq_of_not_coplanar` で
O = 0，OA→ = u，OB→ = v，OC→ = w の場合（直交する 0 でないベクトルは1次独立）。 -/
theorem coeff_eq_of_inner_eq_zero {u v w : E} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : ⟪u, v⟫ = 0) (huw : ⟪u, w⟫ = 0) (hvw : ⟪v, w⟫ = 0) {x y z x' y' z' : ℝ}
    (he : x • u + y • v + z • w = x' • u + y' • v + z' • w) : x = x' ∧ y = y' ∧ z = z' := by
  have hli : LinearIndependent ℝ ![u, v, w] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  have h := (not_coplanar_iff_linearIndependent (O := (0 : E)) (A := u) (B := v) (C := w)).2
    (by simpa using hli)
  exact coeff_eq_of_not_coplanar h (by simpa using he)

/-! ### 3点が一直線上にない条件 -/

/-- 3点が一直線上にない条件：3点 A, B, C が一直線上にない（アフィン独立）⟺ AB→, AC→ が1次独立。 -/
theorem affineIndependent_iff_linearIndependent_vsub_vsub {A B C : V} :
    AffineIndependent ℝ ![A, B, C] ↔ LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  congr!
  ext i : 1
  fin_cases i <;> rfl

/-- 3点 A, B, C が一直線上にないとき，AB→, AC→ は1次独立：x AB→ + y AC→ = 0 ならば x = y = 0。 -/
theorem eq_zero_of_affineIndependent {A B C : V} (h : AffineIndependent ℝ ![A, B, C])
    {x y : ℝ} (hxy : x • (B -ᵥ A) + y • (C -ᵥ A) = 0) : x = 0 ∧ y = 0 :=
  LinearIndependent.pair_iff.1 (affineIndependent_iff_linearIndependent_vsub_vsub.1 h) x y hxy

/-- 係数比較（平面版）：3点 A, B, C が一直線上にないとき，AX→ を AB→, AC→ で表す係数は
ただ一通り。`coeff_eq_of_not_coplanar` の平面版。 -/
theorem coeff_eq_of_affineIndependent {A B C : V} (h : AffineIndependent ℝ ![A, B, C])
    {x y x' y' : ℝ}
    (he : x • (B -ᵥ A) + y • (C -ᵥ A) = x' • (B -ᵥ A) + y' • (C -ᵥ A)) : x = x' ∧ y = y' := by
  obtain ⟨h₁, h₂⟩ := eq_zero_of_affineIndependent h (x := x - x') (y := y - y')
    (by linear_combination (norm := module) he)
  exact ⟨sub_eq_zero.1 h₁, sub_eq_zero.1 h₂⟩

/-- 3点が一直線上にない条件（座標空間，外積 ≠ 0）：座標空間の3点 A, B, C が一直線上にない
（アフィン独立）⟺ AB→ × AC→ ≠ 0。`affineIndependent_iff_linearIndependent_vsub_vsub` を
`crossProduct_ne_zero_iff_linearIndependent` につないだもの。 -/
theorem affineIndependent_iff_cross_ne_zero_fin_three {A B C : EuclideanSpace ℝ (Fin 3)} :
    AffineIndependent ℝ ![A, B, C] ↔ crossProduct (B - A).ofLp (C - A).ofLp ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub_vsub, crossProduct_ne_zero_iff_linearIndependent,
    ← LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
      (LinearEquiv.ker _)]
  congr!
  ext i : 1
  fin_cases i <;> rfl

/-- 3点が一直線上にない条件（`ℝ × ℝ × ℝ`，外積 ≠ 0）：座標空間の3点 A, B, C が一直線上にない
（アフィン独立）⟺ AB→ × AC→ ≠ 0。`affineIndependent_iff_cross_ne_zero_fin_three` の
`ℝ × ℝ × ℝ` 版。 -/
theorem affineIndependent_iff_cross_ne_zero {A B C : ℝ × ℝ × ℝ} :
    AffineIndependent ℝ ![A, B, C] ↔
      crossProduct ![B.1 - A.1, B.2.1 - A.2.1, B.2.2 - A.2.2]
        ![C.1 - A.1, C.2.1 - A.2.1, C.2.2 - A.2.2] ≠ 0 := by
  -- 座標を並べる写像 (x, y, z) ↦ ![x, y, z] は単射な線形写像
  let f : (ℝ × ℝ × ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q ↦ ![q.1, q.2.1, q.2.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r q ↦ by ext i; fin_cases i <;> rfl }
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun p q h ↦ by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  rw [affineIndependent_iff_linearIndependent_vsub_vsub, crossProduct_ne_zero_iff_linearIndependent,
    ← f.linearIndependent_iff hf]
  congr!
  ext i : 1
  fin_cases i <;> rfl

/-! ### 平面の方向・法線ベクトル・方程式 -/

/-- 平面の方向：3点 A, B, C を通る平面に平行なベクトル全体は AB→, AC→ で張られる。 -/
theorem direction_affineSpan_triple (A B C : V) :
    (affineSpan ℝ {A, B, C}).direction = Submodule.span ℝ {B -ᵥ A, C -ᵥ A} := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert A _)]
  simp [Set.image_insert_eq, Submodule.span_insert_zero]

/-- 平面の法線ベクトル：ベクトル v が3点 A, B, C を通る平面に垂直であることは，
v が AB→, AC→ の両方に垂直であることと同値。 -/
theorem mem_orthogonal_direction_affineSpan_iff {A B C v : E} :
    v ∈ (affineSpan ℝ {A, B, C}).directionᗮ ↔ ⟪B -ᵥ A, v⟫ = 0 ∧ ⟪C -ᵥ A, v⟫ = 0 := by
  rw [direction_affineSpan_triple, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span (by simp)), h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨h₁, h₂⟩ u hu
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h₁, h₂, mul_zero, mul_zero,
      add_zero]

/-- 直線と平面が垂直：2点 P, Q を通る直線が3点 A, B, C を通る平面に垂直であることは，
PQ→ が AB→, AC→ の両方に垂直であることと同値。 -/
theorem isOrtho_line_affineSpan_iff {P Q A B C : E} :
    line[ℝ, P, Q].direction ⟂ (affineSpan ℝ {A, B, C}).direction ↔
      ⟪Q -ᵥ P, B -ᵥ A⟫ = 0 ∧ ⟪Q -ᵥ P, C -ᵥ A⟫ = 0 := by
  rw [direction_affineSpan, vectorSpan_pair_rev, direction_affineSpan_triple,
    Submodule.isOrtho_span]
  simp

/-- 平面の方程式（一般形）：3次元の実ベクトル空間で，0 でない線形関数 φ について，一直線上にない
3点 A, B, C がすべて φ(X) = d を満たせば，平面 ABC は φ(X) = d の表す平面。 -/
theorem affineSpan_eq_setOf_linearMap [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 3)
    {φ : V →ₗ[ℝ] ℝ} (hφ : φ ≠ 0) {A B C : V} (hABC : AffineIndependent ℝ ![A, B, C]) {d : ℝ}
    (hA : φ A = d) (hB : φ B = d) (hC : φ C = d) :
    (affineSpan ℝ {A, B, C} : Set V) = {X | φ X = d} := by
  -- φ(X) = d の表す集合は，A を通り方向が ker φ の平面 S
  set S : AffineSubspace ℝ V := AffineSubspace.mk' A (LinearMap.ker φ)
  have hS : (S : Set V) = {X | φ X = d} := by
    ext X
    simp [S, AffineSubspace.mem_mk', hA, sub_eq_zero]
  have hle : affineSpan ℝ {A, B, C} ≤ S := by
    rw [affineSpan_le, hS]
    rintro X (rfl | rfl | rfl) <;> assumption
  -- ker φ の次元は 3 - 1 = 2
  have hker : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.Dual.range_eq_top_of_ne_zero hφ, finrank_top, Module.finrank_self, hV] at this
    omega
  -- 平面 ABC の方向の次元も 2
  have hr : Set.range ![A, B, C] = {A, B, C} := by
    ext
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  have hspan : Module.finrank ℝ (vectorSpan ℝ ({A, B, C} : Set V)) = 2 := by
    rw [← hr]
    exact hABC.finrank_vectorSpan (by simp)
  have hdir : (affineSpan ℝ {A, B, C}).direction = S.direction := by
    rw [AffineSubspace.direction_mk']
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [← AffineSubspace.direction_mk' A (LinearMap.ker φ)]
      exact AffineSubspace.direction_le hle
    · rw [direction_affineSpan, hspan, hker]
  rw [← hS, AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨A, mem_affineSpan ℝ (Set.mem_insert A _)⟩ hle]

/-- 平面の方程式（法線ベクトルの形）：3次元の内積空間で，一直線上にない3点 A, B, C について，
n ≠ 0 が AB→, AC→ に垂直なら，平面 ABC は n · AX→ = 0 の表す平面。
`affineSpan_eq_setOf_linearMap` で φ(X) = n · X の場合。 -/
theorem affineSpan_eq_setOf_inner [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3)
    {n A B C : E} (hn : n ≠ 0) (hABC : AffineIndependent ℝ ![A, B, C]) (hB : ⟪n, B -ᵥ A⟫ = 0)
    (hC : ⟪n, C -ᵥ A⟫ = 0) :
    (affineSpan ℝ {A, B, C} : Set E) = {X | ⟪n, X -ᵥ A⟫ = 0} := by
  have hφ : (innerₛₗ ℝ n : E →ₗ[ℝ] ℝ) ≠ 0 := fun h ↦
    hn (inner_self_eq_zero.1 (LinearMap.congr_fun h n))
  rw [vsub_eq_sub, inner_sub_right, sub_eq_zero] at hB hC
  rw [affineSpan_eq_setOf_linearMap hE hφ hABC (d := ⟪n, A⟫) rfl hB hC]
  ext X
  simp [inner_sub_right, sub_eq_zero]

/-- 平面の方程式（座標空間）：(a, b, c) ≠ (0, 0, 0) で，一直線上にない3点 A, B, C が平面
ax + by + cz + d = 0 上にあれば，平面 ABC はこの平面。`affineSpan_eq_setOf_linearMap` で
φ(X) = ax + by + cz の場合。直線の場合 `line_eq_setOf_fin_two` の空間版。 -/
theorem affineSpan_eq_setOf_fin_three {a b c d : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    {A B C : EuclideanSpace ℝ (Fin 3)} (hABC : AffineIndependent ℝ ![A, B, C])
    (hA : a * A 0 + b * A 1 + c * A 2 + d = 0) (hB : a * B 0 + b * B 1 + c * B 2 + d = 0)
    (hC : a * C 0 + b * C 1 + c * C 2 + d = 0) :
    (affineSpan ℝ {A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) =
      {X | a * X 0 + b * X 1 + c * X 2 + d = 0} := by
  let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    a • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap +
      b • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap +
      c • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  have hφ (X : EuclideanSpace ℝ (Fin 3)) : φ X = a * X 0 + b * X 1 + c * X 2 := by simp [φ]
  have hφ0 : φ ≠ 0 := by
    intro h
    have h0 := LinearMap.congr_fun h (EuclideanSpace.single 0 1)
    have h1 := LinearMap.congr_fun h (EuclideanSpace.single 1 1)
    have h2 := LinearMap.congr_fun h (EuclideanSpace.single 2 1)
    simp only [hφ, LinearMap.zero_apply] at h0 h1 h2
    simp at h0 h1 h2
    tauto
  rw [affineSpan_eq_setOf_linearMap finrank_euclideanSpace_fin hφ0 hABC (d := -d)
    (by rw [hφ]; linarith) (by rw [hφ]; linarith) (by rw [hφ]; linarith)]
  ext X
  simp only [Set.mem_ofPred_eq, hφ]
  constructor <;> intro h <;> linarith

/-- 平面の方程式（`ℝ × ℝ × ℝ`）：(a, b, c) ≠ (0, 0, 0) で，一直線上にない3点 A, B, C が平面
ax + by + cz + d = 0 上にあれば，平面 ABC はこの平面。`affineSpan_eq_setOf_fin_three` の
`ℝ × ℝ × ℝ` 版。 -/
theorem affineSpan_eq_setOf {a b c d : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    {A B C : ℝ × ℝ × ℝ} (hABC : AffineIndependent ℝ ![A, B, C])
    (hA : a * A.1 + b * A.2.1 + c * A.2.2 + d = 0) (hB : a * B.1 + b * B.2.1 + c * B.2.2 + d = 0)
    (hC : a * C.1 + b * C.2.1 + c * C.2.2 + d = 0) :
    (affineSpan ℝ {A, B, C} : Set (ℝ × ℝ × ℝ)) = {X | a * X.1 + b * X.2.1 + c * X.2.2 + d = 0} := by
  let φ : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    a • LinearMap.fst ℝ ℝ (ℝ × ℝ) + b • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      c • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hφ (X : ℝ × ℝ × ℝ) : φ X = a * X.1 + b * X.2.1 + c * X.2.2 := by simp [φ]
  have hφ0 : φ ≠ 0 := by
    intro h
    have h0 := LinearMap.congr_fun h (1, 0, 0)
    have h1 := LinearMap.congr_fun h (0, 1, 0)
    have h2 := LinearMap.congr_fun h (0, 0, 1)
    simp only [hφ, LinearMap.zero_apply] at h0 h1 h2
    simp at h0 h1 h2
    tauto
  have hV : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  rw [affineSpan_eq_setOf_linearMap hV hφ0 hABC (d := -d)
    (by rw [hφ]; linarith) (by rw [hφ]; linarith) (by rw [hφ]; linarith)]
  ext X
  simp only [Set.mem_ofPred_eq, hφ]
  constructor <;> intro h <;> linarith

/-- 法線ベクトルと通る点で定めた平面の方程式（座標空間）：点 P₀ を通り n に垂直な平面上の点 X は，
n₀(x - x₀) + n₁(y - y₀) + n₂(z - z₀) = 0 を満たす点。 -/
theorem mem_mk'_orthogonal_singleton_iff_fin_three {P₀ n X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ AffineSubspace.mk' P₀ (ℝ ∙ n)ᗮ ↔
      n 0 * (X 0 - P₀ 0) + n 1 * (X 1 - P₀ 1) + n 2 * (X 2 - P₀ 2) = 0 := by
  rw [AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-! ### 1次結合の大きさ・内積の展開 -/

/-- 1次結合どうしの内積の展開：
(x₁u + y₁v)·(x₂u + y₂v) = x₁x₂|u|² + (x₁y₂ + y₁x₂) u·v + y₁y₂|v|²。 -/
theorem inner_smul_add_smul_smul_add_smul (u v : E) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪x₁ • u + y₁ • v, x₂ • u + y₂ • v⟫ =
      x₁ * x₂ * ‖u‖ ^ 2 + (x₁ * y₂ + y₁ * x₂) * ⟪u, v⟫ + y₁ * y₂ * ‖v‖ ^ 2 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

/-- ベクトルの1次結合の大きさの展開：|su + tv|² = s²|u|² + 2st u·v + t²|v|²。
`inner_smul_add_smul_smul_add_smul` で x₁ = x₂ = s，y₁ = y₂ = t の場合。 -/
theorem norm_smul_add_smul_sq (u v : E) (s t : ℝ) :
    ‖s • u + t • v‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 + 2 * s * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_smul_add_smul_smul_add_smul]
  ring

/-- ベクトルの1次結合の大きさの展開（一方の係数が 1 の場合）：|tu + v|² = t²|u|² + 2t u·v + |v|²。
`norm_smul_add_smul_sq` で s = t，t = 1 の場合（直線 X = tu + v 上の点の大きさを t の2次式で表す）。 -/
theorem norm_smul_add_sq (u v : E) (t : ℝ) :
    ‖t • u + v‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 + 2 * t * ⟪u, v⟫ + ‖v‖ ^ 2 := by
  have h := norm_smul_add_smul_sq u v t 1
  rw [one_smul] at h
  rw [h]
  ring

/-- ベクトルの1次結合の大きさの展開（正規直交の場合）：直交する単位ベクトル u, v について
|au + bv|² = a² + b²。`norm_smul_add_smul_sq` で |u| = |v| = 1，u·v = 0 の場合。 -/
theorem norm_smul_add_smul_sq_of_orthonormal {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (a b : ℝ) : ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_smul_add_smul_sq, hu, hv, huv]
  ring

/-! ### 2直線が垂直 -/

/-- 2直線が垂直：2点 P, Q を通る直線と2点 R, S を通る直線が垂直であることは，
PQ→ · RS→ = 0 と同値。 -/
theorem isOrtho_line_line_iff {P Q R S : E} :
    line[ℝ, P, Q].direction ⟂ line[ℝ, R, S].direction ↔ ⟪Q -ᵥ P, S -ᵥ R⟫ = 0 := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair_rev, vectorSpan_pair_rev,
    Submodule.isOrtho_span]
  simp

/-- 2直線が垂直（方向ベクトルの形）：2点 P, Q を通る直線と方向ベクトル v の直線が垂直である
ことは，PQ→ · v = 0 と同値。 -/
theorem isOrtho_line_span_singleton_iff {P Q v : E} :
    line[ℝ, P, Q].direction ⟂ (ℝ ∙ v) ↔ ⟪Q -ᵥ P, v⟫ = 0 := by
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.isOrtho_span]
  simp

end NyushiMath
