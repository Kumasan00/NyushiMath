module

public import Mathlib
import NyushiMath.Lib.Vector

/-!
# 正八面体の対頂点を結ぶベクトル（横浜国立大学 2026年度入試 後期 理系 第3問 (1)・後期 文系 第2問 (2)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Common/OctahedronVectors/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Common.OctahedronVectors

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 6 頂点 O，A，B，C，D，E からなり，各辺の長さが 1 の正八面体（辺は図のとおり，正方形の周を
なす AB，BC，CD，DA と，O，E のそれぞれと A，B，C，D を結ぶ 8 本）。6 頂点が相異なることは，
辺で結ばれた 2 頂点は長さ 1 なので相異なるから，残りの 3 組（A と C，B と D，O と E）が
相異なることで書く。 -/
def IsRegularOctahedron (O A B C D E : Space) : Prop :=
  A ≠ C ∧ B ≠ D ∧ O ≠ E ∧
    dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1 ∧
    dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧ dist O D = 1 ∧
    dist E A = 1 ∧ dist E B = 1 ∧ dist E C = 1 ∧ dist E D = 1

/-- 各辺の長さが 1 の正八面体が存在する：s = √2/2 として A(s, 0, 0)，B(0, s, 0)，C(-s, 0, 0)，
D(0, -s, 0)，O(0, 0, s)，E(0, 0, -s)。 -/
theorem exists_isRegularOctahedron : ∃ O A B C D E : Space, IsRegularOctahedron O A B C D E := by
  set s : ℝ := √2 / 2 with hs_def
  have hs : s ^ 2 = 1 / 2 := by
    rw [hs_def, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : s ≠ 0 := by positivity
  have hne (i : Fin 3) (x y : Space) (hxy : x i ≠ y i) : x ≠ y := fun h ↦ hxy (by rw [h])
  refine ⟨!₂[0, 0, s], !₂[s, 0, 0], !₂[0, s, 0], !₂[-s, 0, 0], !₂[0, -s, 0], !₂[0, 0, -s],
    hne 0 _ _ ?_, hne 1 _ _ ?_, hne 2 _ _ ?_, ?_⟩
  -- 相異なること：x，y，z 座標のいずれかで s ≠ -s
  iterate 3 · simpa using fun h : s = -s ↦ hs0 (by linarith)
  -- 12 本の辺の長さはどれも √(s² + s²) = 1
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
  simp
  linear_combination 2 * hs

/-! ### 正八面体の構造 -/

/-- 辺の長さを位置ベクトルで：2 点 X，Y の距離は |OX→ - OY→|。 -/
theorem dist_eq_norm_sub_sub (O X Y : Space) : dist X Y = ‖(X - O) - (Y - O)‖ := by
  rw [dist_eq_norm, sub_sub_sub_cancel_right]

/-- 1 辺 1 の正三角形の 2 辺のベクトルの内積：|x→| = |y→| = |x→ - y→| = 1 ならば x→・y→ = 1/2。 -/
theorem inner_eq_half {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖x - y‖ = 1) :
    inner ℝ x y = 1 / 2 := by
  have := norm_sub_sq_real x y
  rw [hx, hy, hxy] at this
  linarith

/-- |x→| = 1，|e→ - x→| = 1 ならば e→・x→ = |e→|²/2。 -/
theorem inner_eq_half_norm_sq {e x : Space} (hx : ‖x‖ = 1) (hex : ‖e - x‖ = 1) :
    inner ℝ e x = ‖e‖ ^ 2 / 2 := by
  have := norm_sub_sq_real e x
  rw [hx, hex] at this
  linarith

/-- 空間で，互いに直交する 0 でない 3 つのベクトル u→，v→，w→ のすべてに直交するベクトル y→ は 0
（そうでなければ 0 でない 4 つのベクトルが互いに直交し，1 次独立になって次元 3 に反する）。 -/
theorem eq_zero_of_inner_eq_zero {u v w y : Space} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0)
    (hyu : inner ℝ y u = 0) (hyv : inner ℝ y v = 0) (hyw : inner ℝ y w = 0) : y = 0 := by
  by_contra hy
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  have huy : inner ℝ u y = 0 := by rw [real_inner_comm]; exact hyu
  have hvy : inner ℝ v y = 0 := by rw [real_inner_comm]; exact hyv
  have hwy : inner ℝ w y = 0 := by rw [real_inner_comm]; exact hyw
  have hli : LinearIndependent ℝ ![u, v, w, y] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i <;> simpa
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa
  have := hli.fintype_card_le_finrank
  simp at this

/-- 正八面体の向かい合う 2 辺は平行（問題文で証明せずに用いてよいとされる事実）：
AE→ = OC→，DE→ = OB→。O からのベクトルを a→，…，e→ として，a→ - c→，b→ - d→，e→ は互いに直交し，
a→ + c→ - e→ と b→ + d→ - e→ はこの 3 つに直交するので 0 になる。 -/
theorem vec_AE_and_vec_DE {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    E - A = C - O ∧ E - D = B - O := by
  obtain ⟨hAC, hBD, hOE, hAB, hBC, hCD, hDA, hOA, hOB, hOC, hOD, hEA, hEB, hEC, hED⟩ := h
  rw [dist_eq_norm_sub_sub O] at hAB hBC hCD hDA hEA hEB hEC hED
  rw [dist_comm, dist_eq_norm] at hOA hOB hOC hOD
  -- 内積の値
  have hab := inner_eq_half hOA hOB hAB
  have hbc := inner_eq_half hOB hOC hBC
  have hcd := inner_eq_half hOC hOD hCD
  have hda := inner_eq_half hOD hOA hDA
  have hea := inner_eq_half_norm_sq hOA hEA
  have heb := inner_eq_half_norm_sq hOB hEB
  have hec := inner_eq_half_norm_sq hOC hEC
  have hed := inner_eq_half_norm_sq hOD hED
  have hee := real_inner_self_eq_norm_sq (E - O)
  have haa := real_inner_self_eq_norm_sq (A - O)
  have hbb := real_inner_self_eq_norm_sq (B - O)
  have hcc := real_inner_self_eq_norm_sq (C - O)
  have hdd := real_inner_self_eq_norm_sq (D - O)
  rw [hOA] at haa
  rw [hOB] at hbb
  rw [hOC] at hcc
  rw [hOD] at hdd
  set a := A - O with ha
  set b := B - O with hb
  set c := C - O with hc
  set d := D - O with hd
  set e := E - O with he
  -- 内積の対称性
  have := real_inner_comm a b; have := real_inner_comm a c; have := real_inner_comm a d
  have := real_inner_comm a e; have := real_inner_comm b c; have := real_inner_comm b d
  have := real_inner_comm b e; have := real_inner_comm c d; have := real_inner_comm c e
  have := real_inner_comm d e
  -- a→ - c→，b→ - d→，e→ は 0 でなく，互いに直交する
  have hu : a - c ≠ 0 := by
    rw [ha, hc, sub_sub_sub_cancel_right]; exact sub_ne_zero.2 hAC
  have hv : b - d ≠ 0 := by
    rw [hb, hd, sub_sub_sub_cancel_right]; exact sub_ne_zero.2 hBD
  have hw : e ≠ 0 := by
    rw [he]; exact sub_ne_zero.2 hOE.symm
  have huv : inner ℝ (a - c) (b - d) = 0 := by
    simp only [inner_sub_left, inner_sub_right]
    linarith
  have huw : inner ℝ (a - c) e = 0 := by
    simp only [inner_sub_left]
    linarith
  have hvw : inner ℝ (b - d) e = 0 := by
    simp only [inner_sub_left]
    linarith
  -- a→ + c→ - e→ と b→ + d→ - e→ は a→ - c→，b→ - d→，e→ に直交するので 0
  have h₁ : a + c - e = 0 := by
    refine eq_zero_of_inner_eq_zero hu hv hw huv huw hvw ?_ ?_ ?_ <;>
      simp only [inner_sub_left, inner_add_left, inner_sub_right] <;>
      linarith
  have h₂ : b + d - e = 0 := by
    refine eq_zero_of_inner_eq_zero hu hv hw huv huw hvw ?_ ?_ ?_ <;>
      simp only [inner_sub_left, inner_add_left, inner_sub_right] <;>
      linarith
  constructor
  · calc E - A = e - a := (sub_sub_sub_cancel_right E A O).symm
      _ = c := by linear_combination (norm := module) -h₁
  · calc E - D = e - d := (sub_sub_sub_cancel_right E D O).symm
      _ = b := by linear_combination (norm := module) -h₂

/-- 向かい合う 2 辺 OC，AE は平行で，AE→ = OC→。 -/
theorem vec_AE {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : E - A = C - O :=
  (vec_AE_and_vec_DE h).1

/-- 向かい合う 2 辺 OB，DE は平行で，DE→ = OB→。 -/
theorem vec_DE {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : E - D = B - O :=
  (vec_AE_and_vec_DE h).2

/-- OE→ = OA→ + AE→ = a→ + c→。 -/
theorem vec_OE {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    E - O = (A - O) + (C - O) := by
  rw [← vec_AE h]
  abel

/-- 文系 (1)：OD→ = OE→ - DE→ = a→ - b→ + c→。 -/
theorem vec_OD {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    D - O = (A - O) - (B - O) + (C - O) := by
  have h₁ := vec_OE h
  have h₂ := vec_DE h
  linear_combination (norm := module) h₁ - h₂

/-- |a→| = OA = 1。 -/
theorem norm_OA {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : ‖A - O‖ = 1 := by
  rw [← dist_eq_norm, dist_comm]
  exact h.2.2.2.2.2.2.2.1

/-- |b→| = OB = 1。 -/
theorem norm_OB {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : ‖B - O‖ = 1 := by
  rw [← dist_eq_norm, dist_comm]
  exact h.2.2.2.2.2.2.2.2.1

/-- |c→| = OC = 1。 -/
theorem norm_OC {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : ‖C - O‖ = 1 := by
  rw [← dist_eq_norm, dist_comm]
  exact h.2.2.2.2.2.2.2.2.2.1

/-- |OD→| = OD = 1。 -/
theorem norm_OD {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) : ‖D - O‖ = 1 := by
  rw [← dist_eq_norm, dist_comm]
  exact h.2.2.2.2.2.2.2.2.2.2.1

/-- 三角形 OAB は 1 辺 1 の正三角形なので，a→・b→ = 1・1・cos(π/3) = 1/2。 -/
theorem inner_OA_OB {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    inner ℝ (A - O) (B - O) = 1 / 2 :=
  inner_eq_half (norm_OA h) (norm_OB h) (by rw [← dist_eq_norm_sub_sub]; exact h.2.2.2.1)

/-- 三角形 OBC は 1 辺 1 の正三角形なので，b→・c→ = 1・1・cos(π/3) = 1/2。 -/
theorem inner_OB_OC {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    inner ℝ (B - O) (C - O) = 1 / 2 :=
  inner_eq_half (norm_OB h) (norm_OC h) (by rw [← dist_eq_norm_sub_sub]; exact h.2.2.2.2.1)

/-- a→・c→ = 0：|OD→|² = |a→ - b→ + c→|² = 1 - 2 a→・b→ - 2 b→・c→ + 2 a→・c→ + 2 = 1 + 2 a→・c→ が
OD² = 1 に等しい。 -/
theorem inner_OA_OC {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    inner ℝ (A - O) (C - O) = 0 := by
  have hD := real_inner_self_eq_norm_sq (D - O)
  rw [norm_OD h, vec_OD h] at hD
  have hab := inner_OA_OB h
  have hbc := inner_OB_OC h
  have haa := real_inner_self_eq_norm_sq (A - O)
  have hbb := real_inner_self_eq_norm_sq (B - O)
  have hcc := real_inner_self_eq_norm_sq (C - O)
  rw [norm_OA h] at haa
  rw [norm_OB h] at hbb
  rw [norm_OC h] at hcc
  set a := A - O
  set b := B - O
  set c := C - O
  have := real_inner_comm a b
  have := real_inner_comm a c
  have := real_inner_comm b c
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right] at hD
  linarith

/-- a→，b→，c→ は 1 次独立：u a→ + v b→ + w c→ = 0 ならば，a→，b→，c→ との内積をとって
u + v/2 = 0，u/2 + v + w/2 = 0，v/2 + w = 0 となり，u = v = w = 0。 -/
theorem coeff_eq_zero {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) {u v w : ℝ}
    (huvw : u • (A - O) + v • (B - O) + w • (C - O) = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
  have h₁ := congrArg (inner ℝ (A - O)) huvw
  have h₂ := congrArg (inner ℝ (B - O)) huvw
  have h₃ := congrArg (inner ℝ (C - O)) huvw
  simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
    norm_OA h, norm_OB h, norm_OC h, inner_OA_OB h, inner_OB_OC h, inner_OA_OC h] at h₁ h₂ h₃
  rw [real_inner_comm, inner_OA_OB h] at h₂
  rw [real_inner_comm, inner_OA_OC h, real_inner_comm, inner_OB_OC h] at h₃
  refine ⟨by linarith, by linarith, by linarith⟩

/-- 係数比較：u a→ + v b→ + w c→ = u' a→ + v' b→ + w' c→ ならば u = u'，v = v'，w = w'。 -/
theorem coeff_eq {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E)
    {u v w u' v' w' : ℝ}
    (he : u • (A - O) + v • (B - O) + w • (C - O) = u' • (A - O) + v' • (B - O) + w' • (C - O)) :
    u = u' ∧ v = v' ∧ w = w' := by
  obtain ⟨h₁, h₂, h₃⟩ := coeff_eq_zero h (u := u - u') (v := v - v') (w := w - w')
    (by linear_combination (norm := module) he)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- a→，b→，c→ は 1 次独立。 -/
theorem linearIndependent {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    LinearIndependent ℝ ![A - O, B - O, C - O] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
  obtain ⟨h₀, h₁, h₂⟩ := coeff_eq_zero h hg
  intro i
  fin_cases i <;> assumption

/-- 4 点 O，A，B，C は同一平面上にない。 -/
theorem not_coplanar {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) :
    ¬ Coplanar ℝ ({O, A, B, C} : Set Space) := by
  intro hc
  have hi : LinearIndependent ℝ ![A -ᵥ O, B -ᵥ O] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨h₁, h₂, -⟩ := coeff_eq_zero h (u := s) (v := t) (w := 0)
      (by simpa using hst)
    exact ⟨h₁, h₂⟩
  obtain ⟨s, t, hst⟩ := NyushiMath.exists_eq_add_of_coplanar hc hi
  obtain ⟨-, -, h₃⟩ := coeff_eq_zero h (u := s) (v := t) (w := -1)
    (by simp only [vsub_eq_sub] at hst; rw [hst]; module)
  norm_num at h₃

/-- 理系 (1)・文系 (2) OE→ = u a→ + v b→ + w c→（a→ = OA→，b→ = OB→，c→ = OC→）と表すとき，
(u, v, w) = (1, 0, 1)。 -/
theorem part1 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) (u v w : ℝ) :
    E - O = u • (A - O) + v • (B - O) + w • (C - O) ↔ (u, v, w) = (1, 0, 1) := by
  simp only [Prod.mk.injEq]
  constructor
  · -- OE→ = a→ + c→ と係数比較
    intro hE
    obtain ⟨h₁, h₂, h₃⟩ := coeff_eq h (u := u) (v := v) (w := w) (u' := 1) (v' := 0) (w' := 1)
      (by rw [← hE, vec_OE h]; module)
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [vec_OE h]
    module

end NyushiMath.YNU.Y2026.Common.OctahedronVectors
