module

public import Mathlib
import NyushiMath.Lib.Sphere

/-!
# 東北大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem05

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 球面 S：原点 O を中心とする半径 1 の球面。 -/
noncomputable def S : Set Space := Metric.sphere 0 1

/-- 点 N(0, 0, 1)。 -/
def N : Space := !₂[0, 0, 1]

/-- xy 平面：z 座標が 0 の点全体。 -/
def xyPlane : Set Space := {X | X 2 = 0}

/-- 点 P は N とは異なる球面 S 上の点。 -/
def IsP (P : Space) : Prop := P ∈ S ∧ P ≠ N

/-- 直線 ℓ：点 P と点 N を通る直線。 -/
noncomputable def ℓ (P : Space) : AffineSubspace ℝ Space := line[ℝ, P, N]

/-- 点 Q は直線 ℓ と xy 平面との交点。 -/
def IsQ (P Q : Space) : Prop := Q ∈ ℓ P ∧ Q ∈ xyPlane

/-- 直線 m：xy 平面上の点 (p, q, 0) と点 N を通る直線。 -/
noncomputable def m (p q : ℝ) : AffineSubspace ℝ Space := line[ℝ, !₂[p, q, 0], N]

/-- 平面 α：点 (0, 0, 1/2) を通り，ベクトル (3, 4, 5) に直交する平面。 -/
noncomputable def α : AffineSubspace ℝ Space :=
  AffineSubspace.mk' !₂[0, 0, 1 / 2] (ℝ ∙ !₂[3, 4, 5])ᗮ

/-- xy 平面上の，中心 C，半径 r の円周：xy 平面上の点で C からの距離が r であるもの全体。 -/
def xyCircle (C : Space) (r : ℝ) : Set Space := {X | X ∈ xyPlane ∧ dist X C = r}

/-- 空間の点は座標で書ける：X = (X₀, X₁, X₂)。 -/
theorem eq_coord (X : Space) : X = !₂[X 0, X 1, X 2] := by
  ext i
  fin_cases i <;> simp

/-- 球面 S の方程式は x² + y² + z² = 1。 -/
theorem mem_S_iff (X : Space) : X ∈ S ↔ X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = 1 := by
  rw [S, NyushiMath.mem_sphere_zero_iff_fin_three zero_le_one, one_pow]

/-- 球面 S 上の点で z 座標が 1 となるものは点 N に限られる。 -/
theorem eq_N_of_mem_S {X : Space} (hX : X ∈ S) (h : X 2 = 1) : X = N := by
  rw [mem_S_iff, h] at hX
  have h0 : X 0 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  have h1 : X 1 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  rw [eq_coord X, h0, h1, h, N]

/-- 点 P が N とは異なる球面 S 上の点ならば，P の z 座標は 1 でない。 -/
theorem coord_two_ne_one {P : Space} (hP : IsP P) : P 2 ≠ 1 :=
  fun h ↦ hP.2 (eq_N_of_mem_S hP.1 h)

/-- 2点 Y，N を通る直線上の点 X は，実数 t を用いて OX = (1 - t)ON + tOY と表せる点である。 -/
theorem mem_line_iff (Y X : Space) :
    X ∈ line[ℝ, Y, N] ↔ ∃ t : ℝ, X 0 = t * Y 0 ∧ X 1 = t * Y 1 ∧ X 2 = 1 - t + t * Y 2 := by
  rw [Set.pair_comm, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine exists_congr fun t ↦ ?_
  rw [AffineMap.lineMap_apply_module, eq_comm]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun Z : Space ↦ Z 0) h
      simpa [N] using this
    · have := congrArg (fun Z : Space ↦ Z 1) h
      simpa [N] using this
    · have := congrArg (fun Z : Space ↦ Z 2) h
      simpa [N] using this
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> simp [N, h0, h1, h2]

/-- X が直線 YN 上の N 以外の点ならば，Y は直線 XN 上にある。 -/
theorem mem_line_swap {X Y : Space} (h : X ∈ line[ℝ, Y, N]) (hX : X ≠ N) :
    Y ∈ line[ℝ, X, N] := by
  obtain ⟨t, h0, h1, h2⟩ := (mem_line_iff Y X).1 h
  have ht : t ≠ 0 := by
    rintro rfl
    apply hX
    rw [eq_coord X, h0, h1, h2, N]
    norm_num
  refine (mem_line_iff X Y).2 ⟨1 / t, ?_, ?_, ?_⟩
  · rw [h0]
    field_simp
  · rw [h1]
    field_simp
  · rw [h2]
    field_simp
    ring

/-- (1) P(a, b, c) のとき，Q の座標は (a/(1 - c), b/(1 - c), 0)。 -/
theorem part1 {a b c : ℝ} (hP : IsP !₂[a, b, c]) (Q : Space) :
    IsQ !₂[a, b, c] Q ↔ Q = !₂[a / (1 - c), b / (1 - c), 0] := by
  have hc : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm (by simpa using coord_two_ne_one hP))
  constructor
  · rintro ⟨hl, hz⟩
    obtain ⟨t, h0, h1, h2⟩ := (mem_line_iff _ Q).1 hl
    have hz : Q 2 = 0 := hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have ht : t = 1 / (1 - c) := by
      field_simp
      linarith
    rw [eq_coord Q, h0, h1, hz, ht, one_div_mul_eq_div, one_div_mul_eq_div]
  · rintro rfl
    refine ⟨(mem_line_iff _ _).2 ⟨1 / (1 - c), ?_, ?_, ?_⟩, by simp [xyPlane]⟩
    · simp
      ring
    · simp
      ring
    · simp
      field_simp
      ring

/-- c ≠ 1 のとき，{p(1 - c)}² + {q(1 - c)}² + c² = 1 ならば c = (p² + q² - 1)/(p² + q² + 1)。 -/
theorem c_eq {p q c : ℝ} (hc : c ≠ 1)
    (h : (p * (1 - c)) ^ 2 + (q * (1 - c)) ^ 2 + c ^ 2 = 1) :
    c = (p ^ 2 + q ^ 2 - 1) / (p ^ 2 + q ^ 2 + 1) := by
  have hfac : (c - 1) * ((p ^ 2 + q ^ 2 + 1) * c - (p ^ 2 + q ^ 2 - 1)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hc)
  rw [eq_div_iff (by positivity)]
  linarith

/-- (2) 直線 m と球面 S の N 以外の交点の座標は
(2p/(p² + q² + 1), 2q/(p² + q² + 1), (p² + q² - 1)/(p² + q² + 1))。 -/
theorem part2 (p q : ℝ) (R : Space) :
    R ∈ m p q ∧ R ∈ S ∧ R ≠ N ↔
      R = !₂[2 * p / (p ^ 2 + q ^ 2 + 1), 2 * q / (p ^ 2 + q ^ 2 + 1),
        (p ^ 2 + q ^ 2 - 1) / (p ^ 2 + q ^ 2 + 1)] := by
  have hD : 0 < p ^ 2 + q ^ 2 + 1 := by positivity
  constructor
  · rintro ⟨hm, hS, hN⟩
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, R = !₂[a, b, c] := ⟨_, _, _, eq_coord R⟩
    have hP : IsP !₂[a, b, c] := ⟨hS, hN⟩
    have hc1 : c ≠ 1 := by simpa using coord_two_ne_one hP
    have hc : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
    have hQ := (part1 hP _).1 ⟨mem_line_swap hm hN, by simp [xyPlane]⟩
    have hp := congrArg (fun Z : Space ↦ Z 0) hQ
    have hq := congrArg (fun Z : Space ↦ Z 1) hQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp hq
    have ha : a = p * (1 - c) := by rw [hp]; field_simp
    have hb : b = q * (1 - c) := by rw [hq]; field_simp
    have hs := (mem_S_iff _).1 hS
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hs
    rw [ha, hb] at hs
    have hc' := c_eq hc1 hs
    have h1c : 1 - (p ^ 2 + q ^ 2 - 1) / (p ^ 2 + q ^ 2 + 1) = 2 / (p ^ 2 + q ^ 2 + 1) := by
      field_simp
      ring
    rw [ha, hb, hc', h1c]
    ext i
    fin_cases i <;> simp <;> ring
  · rintro rfl
    refine ⟨(mem_line_iff _ _).2 ⟨2 / (p ^ 2 + q ^ 2 + 1), ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp
      ring
    · simp
      ring
    · simp
      field_simp
      ring
    · rw [mem_S_iff]
      simp
      field_simp
      ring
    · intro h
      have := congrArg (fun Z : Space ↦ Z 2) h
      simp [N] at this
      field_simp at this
      linarith

/-- 平面 α の方程式は 3x + 4y + 5z = 5/2。 -/
theorem mem_α_iff (X : Space) : X ∈ α ↔ 3 * X 0 + 4 * X 1 + 5 * X 2 = 5 / 2 := by
  rw [α, AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [one_div, vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    PiLp.sub_apply, Pi.star_apply, star_trivial, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- (2) の点が平面 α 上にあるとき，(p + 6/5)² + (q + 8/5)² = 7。 -/
theorem circle_of_mem_α {p q : ℝ}
    (h : 3 * (2 * p / (p ^ 2 + q ^ 2 + 1)) + 4 * (2 * q / (p ^ 2 + q ^ 2 + 1)) +
      5 * ((p ^ 2 + q ^ 2 - 1) / (p ^ 2 + q ^ 2 + 1)) = 5 / 2) :
    (p + 6 / 5) ^ 2 + (q + 8 / 5) ^ 2 = 7 := by
  have hD : 0 < p ^ 2 + q ^ 2 + 1 := by positivity
  field_simp at h
  linarith

/-- 平面 α と球面 S の交わりには N 以外の点がある：P(2√3/5, -3√3/10, 1/2)。 -/
theorem exists_isP_mem_α : ∃ P, IsP P ∧ P ∈ α := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨!₂[2 * √3 / 5, -3 * √3 / 10, 1 / 2], ⟨?_, ?_⟩, ?_⟩
  · rw [S, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
    linear_combination h3 / 4
  · intro h
    have := congrArg (fun X : Space ↦ X 2) h
    norm_num [N] at this
  · rw [mem_α_iff]
    simp
    ring

/-- (3) 点 P が平面 α と球面 S の交わりを動くとき，点 Q は xy 平面上のある円周上を動く。 -/
theorem part3 :
    ∃ C ∈ xyPlane, ∃ r : ℝ, 0 < r ∧
      ∀ P Q, IsP P → P ∈ α → IsQ P Q → Q ∈ xyCircle C r := by
  refine ⟨!₂[-6 / 5, -8 / 5, 0], by simp [xyPlane], √7, by positivity, ?_⟩
  rintro P Q hP hα ⟨hl, hz⟩
  have hz : Q 2 = 0 := hz
  have hQN : Q ≠ N := fun h ↦ by simp [h, N] at hz
  have hQ : Q = !₂[Q 0, Q 1, 0] := by
    rw [← hz]
    exact eq_coord Q
  have hm : P ∈ m (Q 0) (Q 1) := by
    rw [m, ← hQ]
    exact mem_line_swap hl hQN
  have hP' := (part2 (Q 0) (Q 1) P).1 ⟨hm, hP.1, hP.2⟩
  rw [mem_α_iff, hP'] at hα
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hα
  have hc := circle_of_mem_α hα
  refine ⟨hz, ?_⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs, hz]
  congr 1
  linarith

namespace Alt.LineParametrization

/-- 直線 m 上の点 (tp, tq, 1 - t) が球面 S 上にあれば，t{(p² + q² + 1)t - 2} = 0。 -/
theorem quadratic_of_mem_S {p q t : ℝ}
    (h : (t * p) ^ 2 + (t * q) ^ 2 + (1 - t) ^ 2 = 1) :
    t * ((p ^ 2 + q ^ 2 + 1) * t - 2) = 0 := by
  linear_combination h

/-- t ≠ 0，t{(p² + q² + 1)t - 2} = 0 ならば t = 2/(p² + q² + 1)。 -/
theorem t_eq {p q t : ℝ} (ht : t ≠ 0) (h : t * ((p ^ 2 + q ^ 2 + 1) * t - 2) = 0) :
    t = 2 / (p ^ 2 + q ^ 2 + 1) := by
  have := (mul_eq_zero.1 h).resolve_left ht
  rw [eq_div_iff (by positivity)]
  linarith

/-- (2) 別解（直線のパラメータ表示）：直線 m と球面 S の N 以外の交点の座標は
(2p/(p² + q² + 1), 2q/(p² + q² + 1), (p² + q² - 1)/(p² + q² + 1))。 -/
theorem part2 (p q : ℝ) (R : Space) :
    R ∈ m p q ∧ R ∈ S ∧ R ≠ N ↔
      R = !₂[2 * p / (p ^ 2 + q ^ 2 + 1), 2 * q / (p ^ 2 + q ^ 2 + 1),
        (p ^ 2 + q ^ 2 - 1) / (p ^ 2 + q ^ 2 + 1)] := by
  have hD : 0 < p ^ 2 + q ^ 2 + 1 := by positivity
  constructor
  · rintro ⟨hm, hS, hN⟩
    obtain ⟨t, h0, h1, h2⟩ := (mem_line_iff _ R).1 hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h0 h1 h2
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hN
      rw [eq_coord R, h0, h1, h2, N]
      norm_num
    have hs := (mem_S_iff R).1 hS
    rw [h0, h1, h2] at hs
    have ht := t_eq ht0 (quadratic_of_mem_S hs)
    rw [eq_coord R, h0, h1, h2, ht]
    ext i
    fin_cases i <;> simp <;> field_simp
    ring
  · rintro rfl
    refine ⟨(mem_line_iff _ _).2 ⟨2 / (p ^ 2 + q ^ 2 + 1), ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp
      ring
    · simp
      ring
    · simp
      field_simp
      ring
    · rw [mem_S_iff]
      simp
      field_simp
      ring
    · intro h
      have := congrArg (fun Z : Space ↦ Z 2) h
      simp [N] at this
      field_simp at this
      linarith

end Alt.LineParametrization

namespace Alt.Elimination

/-- c ≠ 1 のとき，(1 - c)²(X² + Y²) + c² = 1 の両辺を 1 - c で割って
(1 - c)(X² + Y²) = 1 + c。 -/
theorem sphere_div {c X Y : ℝ} (hc : c ≠ 1)
    (h : ((1 - c) * X) ^ 2 + ((1 - c) * Y) ^ 2 + c ^ 2 = 1) :
    (1 - c) * (X ^ 2 + Y ^ 2) = 1 + c := by
  have hfac : (1 - c) * ((1 - c) * (X ^ 2 + Y ^ 2) - (1 + c)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 (Ne.symm hc))
  linarith

/-- 平面 α の方程式 3(1 - c)X + 4(1 - c)Y + 5c = 5/2 と (1 - c)(X² + Y²) = 1 + c から
c を消去すると (X + 6/5)² + (Y + 8/5)² = 7（後者を 2(3X + 4Y - 5) 倍し，前者から
2(3X + 4Y - 5)(1 - c) = -5，2(3X + 4Y - 5)(1 + c) = 12X + 16Y - 15 を使う）。 -/
theorem circle_of_eliminate {c X Y : ℝ}
    (hα : 3 * ((1 - c) * X) + 4 * ((1 - c) * Y) + 5 * c = 5 / 2)
    (hS : (1 - c) * (X ^ 2 + Y ^ 2) = 1 + c) :
    (X + 6 / 5) ^ 2 + (Y + 8 / 5) ^ 2 = 7 := by
  have h : -5 * (X ^ 2 + Y ^ 2) = 12 * X + 16 * Y - 15 := by
    linear_combination 2 * (3 * X + 4 * Y - 5) * hS - 2 * (X ^ 2 + Y ^ 2 + 1) * hα
  linarith

/-- (3) 別解（文字の消去）：点 P が平面 α と球面 S の交わりを動くとき，点 Q は xy 平面上の
ある円周上を動く。 -/
theorem part3 :
    ∃ C ∈ xyPlane, ∃ r : ℝ, 0 < r ∧
      ∀ P Q, IsP P → P ∈ α → IsQ P Q → Q ∈ xyCircle C r := by
  refine ⟨!₂[-6 / 5, -8 / 5, 0], by simp [xyPlane], √7, by positivity, ?_⟩
  intro P Q hP hα hQ
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, P = !₂[a, b, c] := ⟨_, _, _, eq_coord P⟩
  have hc1 : c ≠ 1 := by simpa using coord_two_ne_one hP
  have hc : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have hQ' := (part1 hP Q).1 hQ
  have hz : Q 2 = 0 := hQ.2
  have hX := congrArg (fun Z : Space ↦ Z 0) hQ'
  have hY := congrArg (fun Z : Space ↦ Z 1) hQ'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hX hY
  have ha : a = (1 - c) * Q 0 := by rw [hX]; field_simp
  have hb : b = (1 - c) * Q 1 := by rw [hY]; field_simp
  have hs := (mem_S_iff _).1 hP.1
  rw [mem_α_iff] at hα
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hs hα
  rw [ha, hb] at hs hα
  have hcirc := circle_of_eliminate hα (sphere_div hc1 hs)
  refine ⟨hz, ?_⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs, hz]
  congr 1
  linarith

end Alt.Elimination

end NyushiMath.Tohoku.Y2025.Science.Problem05
