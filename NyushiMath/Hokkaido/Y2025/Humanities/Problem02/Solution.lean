module

public import Mathlib

/-!
# 北海道大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem02

open EuclideanGeometry Real

/-- 条件：整数 a, b, c は 2 ≤ a < b < c ≤ 6 を満たす。 -/
def Admissible (a b c : ℤ) : Prop := 2 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 6

/-! ### (1)(2) -/

/-- 条件を満たす (a, b, c) は，2, 3, 4, 5, 6 から異なる3個を選んで小さい順に並べた10組。 -/
theorem admissible_iff {a b c : ℤ} :
    Admissible a b c ↔
      (a, b, c) ∈ ({(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5), (2, 3, 6), (2, 4, 6), (2, 5, 6),
        (3, 4, 6), (3, 5, 6), (4, 5, 6)} : Set (ℤ × ℤ × ℤ)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hab, hbc, hc⟩
    -- 2 ≤ a < b < c ≤ 6 から 2 ≤ a ≤ 4，3 ≤ b ≤ 5，4 ≤ c ≤ 6。
    have ha' : a ≤ 4 := by omega
    have hb : 3 ≤ b := by omega
    have hb' : b ≤ 5 := by omega
    have hc' : 4 ≤ c := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      norm_num [Admissible]

/-- (1) 不等式 a + b > c を満たす (a, b, c) は (2, 3, 4)，(2, 4, 5)，(2, 5, 6)，(3, 4, 5)，
(3, 4, 6)，(3, 5, 6)，(4, 5, 6)。 -/
theorem part1 :
    {(a, b, c) : ℤ × ℤ × ℤ | Admissible a b c ∧ a + b > c} =
      {(2, 3, 4), (2, 4, 5), (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, admissible_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · -- 10組それぞれで a + b - c を計算する。
    rintro ⟨h, h'⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      revert h' <;> norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      norm_num

/-- (2) 不等式 a² + b² ≥ c² を満たす (a, b, c) は (3, 4, 5)，(4, 5, 6)。 -/
theorem part2 :
    {(a, b, c) : ℤ × ℤ × ℤ | Admissible a b c ∧ a ^ 2 + b ^ 2 ≥ c ^ 2} =
      {(3, 4, 5), (4, 5, 6)} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, admissible_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · -- 10組それぞれで a² + b² - c² を計算する。
    rintro ⟨h, h'⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      revert h' <;> norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- △ABC：3点 A, B, C は一直線上になく，頂点 A, B, C と向かい合う辺 BC, CA, AB の長さが
それぞれ a, b, c。 -/
def IsTriangle (a b c : ℝ) (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist B C = a ∧ dist C A = b ∧ dist A B = c

/-- 3辺の長さが 3, 4, 5 の △ABC が存在する：C(0, 0)，B(3, 0)，A(0, 4)。 -/
theorem exists_isTriangle_345 : ∃ A B C : Plane, IsTriangle 3 4 5 A B C := by
  refine ⟨!₂[0, 4], !₂[3, 0], 0, ?_, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := 0) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r₁, e₁⟩ := hv !₂[0, 4] (by simp)
    obtain ⟨r₂, e₂⟩ := hv !₂[3, 0] (by simp)
    have e₁₀ := congrArg (fun p : Plane ↦ p.ofLp 0) e₁
    have e₁₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₁
    have e₂₀ := congrArg (fun p : Plane ↦ p.ofLp 0) e₂
    have e₂₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₂
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul] at e₁₀ e₁₁ e₂₀ e₂₁
    -- (0, 4) = r₁ v，(3, 0) = r₂ v から v の両成分が 0 になり矛盾。
    have hr₁ : r₁ ≠ 0 := by rintro rfl; norm_num at e₁₁
    have hr₂ : r₂ ≠ 0 := by rintro rfl; norm_num at e₂₀
    have hv₀ : v.ofLp 0 = 0 := (mul_eq_zero.1 e₁₀.symm).resolve_left hr₁
    rw [hv₀, mul_zero] at e₂₀
    norm_num at e₂₀
  all_goals
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    simp [Fin.sum_univ_two, Real.dist_eq]
    norm_num

/-- 3辺の長さが 4, 5, 6 の △ABC が存在する：C(0, 0)，B(4, 0)，A(5/8, 15√7/8)。 -/
theorem exists_isTriangle_456 : ∃ A B C : Plane, IsTriangle 4 5 6 A B C := by
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  refine ⟨!₂[5 / 8, 15 * √7 / 8], !₂[4, 0], 0, ?_, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := 0) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r₁, e₁⟩ := hv !₂[5 / 8, 15 * √7 / 8] (by simp)
    obtain ⟨r₂, e₂⟩ := hv !₂[4, 0] (by simp)
    have e₁₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₁
    have e₂₀ := congrArg (fun p : Plane ↦ p.ofLp 0) e₂
    have e₂₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₂
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul] at e₁₁ e₂₀ e₂₁
    -- (4, 0) = r₂ v から v の y 成分が 0，すると A の y 成分 15√7/8 も 0 になり矛盾。
    have hr₂ : r₂ ≠ 0 := by rintro rfl; norm_num at e₂₀
    have hv₁ : v.ofLp 1 = 0 := (mul_eq_zero.1 e₂₁.symm).resolve_left hr₂
    rw [hv₁, mul_zero] at e₁₁
    have : (0 : ℝ) < 15 * √7 / 8 := by positivity
    linarith
  all_goals
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    linarith [h7]

/-! ### (3) -/

/-- 余弦定理：△ABC で cos∠ACB = (a² + b² - c²)/(2ab)。 -/
theorem cos_angle_ACB {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C) :
    cos (∠ A C B) = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
  obtain ⟨hind, rfl, rfl, rfl⟩ := h
  -- 3点は一直線上にないので B ≠ C，C ≠ A。
  have hBC : B ≠ C := by
    simpa using hind.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have hCA : C ≠ A := by
    simpa using hind.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
  have ha : dist B C ≠ 0 := dist_ne_zero.2 hBC
  have hb : dist C A ≠ 0 := dist_ne_zero.2 hCA
  have hcos := EuclideanGeometry.law_cos A C B
  rw [dist_comm A C] at hcos
  field_simp
  linarith

/-- (3) (2) の答え (a, b, c) = (3, 4, 5)，(4, 5, 6) を代入：(3, 4, 5) のとき cos∠ACB = 0，
(4, 5, 6) のとき cos∠ACB = 1/8。 -/
theorem part3 :
    (∀ A B C : Plane, IsTriangle 3 4 5 A B C → cos (∠ A C B) = 0) ∧
      (∀ A B C : Plane, IsTriangle 4 5 6 A B C → cos (∠ A C B) = 1 / 8) := by
  refine ⟨fun A B C h ↦ ?_, fun A B C h ↦ ?_⟩ <;> rw [cos_angle_ACB h] <;> norm_num

/-! ### 別解 -/

namespace Alt.TriangleInequality

/-- a, b > 0 で a² + b² ≥ c² なら a + b > c：(a + b)² = a² + b² + 2ab > a² + b² ≥ c²。 -/
theorem add_gt_of_sq_add_sq_ge {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 + b ^ 2 ≥ c ^ 2) : a + b > c := by
  have hsq : c ^ 2 < (a + b) ^ 2 := by nlinarith [mul_pos ha hb]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- (2) 別解（(1) の結果を使う）：a² + b² ≥ c² を満たす (a, b, c) は (1) の7組に含まれるので，
その中で調べると (3, 4, 5)，(4, 5, 6)。 -/
theorem part2 :
    {(a, b, c) : ℤ × ℤ × ℤ | Admissible a b c ∧ a ^ 2 + b ^ 2 ≥ c ^ 2} =
      {(3, 4, 5), (4, 5, 6)} := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h, h'⟩
    have hmem : (a, b, c) ∈ {(a, b, c) : ℤ × ℤ × ℤ | Admissible a b c ∧ a + b > c} :=
      ⟨h, add_gt_of_sq_add_sq_ge (by linarith [h.1]) (by linarith [h.1, h.2.1]) h'⟩
    rw [part1] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    -- (1) の7組それぞれで a² + b² - c² を計算する。
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      revert h' <;> norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num [Admissible]

end Alt.TriangleInequality

end NyushiMath.Hokkaido.Y2025.Humanities.Problem02
