module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.RiemannSum

/-!
# 電気通信大学 2025年度入試 後期 情報理工学域 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateInfoEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateInfoEng.Problem05

open Complex Filter Topology

/-- (i) 楕円 3x² + 2y² - 18x - 4y + 23 = 0。 -/
def ellipse : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 3 * p 0 ^ 2 + 2 * p 1 ^ 2 - 18 * p 0 - 4 * p 1 + 23 = 0}

/-- 2点 F₁，F₂ が楕円の焦点である：楕円は F₁，F₂ からの距離の和が一定である点全体。 -/
def IsFoci (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ a : ℝ, ∀ p, p ∈ ellipse ↔ dist p F₁ + dist p F₂ = a

/-- 楕円の方程式の標準形：3(x - 3)² + 2(y - 1)² = 6。 -/
theorem mem_ellipse_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ ellipse ↔ 3 * (p 0 - 3) ^ 2 + 2 * (p 1 - 1) ^ 2 = 6 := by
  simp only [ellipse, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linear_combination h

/-- 楕円は2点 (3, 0)，(3, 2) からの距離の和が 2√3 である点全体（標準形
(x - 3)²/2 + (y - 1)²/3 = 1 の焦点は (3, 1 ± √(3 - 2))）。 -/
theorem mem_ellipse_iff_dist (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ ellipse ↔ dist p !₂[3, 0] + dist p !₂[3, 2] = 2 * √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have hd1 := NyushiMath.dist_sq_eq_fin_two p !₂[3, 0]
  have hd2 := NyushiMath.dist_sq_eq_fin_two p !₂[3, 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd1 hd2
  have hn1 := dist_nonneg (x := p) (y := !₂[3, 0])
  have hn2 := dist_nonneg (x := p) (y := !₂[3, 2])
  set d₁ := dist p !₂[3, 0]
  set d₂ := dist p !₂[3, 2]
  rw [mem_ellipse_iff]
  constructor
  · intro h
    -- d₁√3 = (y - 1) + 3，d₂√3 = 3 - (y - 1)
    have hY : (p 1 - 1) ^ 2 ≤ 3 := by nlinarith [sq_nonneg (p 0 - 3)]
    have e₁ : d₁ * √3 = p 1 - 1 + 3 :=
      (pow_left_inj₀ (by positivity) (by nlinarith) two_ne_zero).1
        (by rw [mul_pow, hd1, h3]; linear_combination h)
    have e₂ : d₂ * √3 = 3 - (p 1 - 1) :=
      (pow_left_inj₀ (by positivity) (by nlinarith) two_ne_zero).1
        (by rw [mul_pow, hd2, h3]; linear_combination h)
    exact mul_right_cancel₀ hs.ne' (by linear_combination e₁ + e₂ - 2 * h3)
  · intro h
    -- d₁² - d₂² = 4(y - 1) と d₁ + d₂ = 2√3 から d₁√3 = (y - 1) + 3
    have e : (d₁ - d₂) * (2 * √3) = 4 * (p 1 - 1) := by
      linear_combination -(d₁ - d₂) * h + hd1 - hd2
    have e₁ : d₁ * √3 = p 1 - 1 + 3 := by linear_combination e / 4 + √3 * h / 2 + h3
    linear_combination (d₁ * √3 + (p 1 - 1 + 3)) * e₁ - 3 * hd1 - d₁ ^ 2 * h3

/-- 楕円上の点と中心 (3, 1) の距離は √3 以下。 -/
theorem dist_center_le {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ellipse) :
    dist p !₂[3, 1] ≤ √3 := by
  rw [mem_ellipse_iff] at hp
  have hd := NyushiMath.dist_sq_eq_fin_two p !₂[3, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  rw [← abs_of_nonneg (dist_nonneg (x := p) (y := !₂[3, 1]))]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (p 0 - 3)])

/-- F₁F₂ ≤ a のとき，F₁，F₂ からの距離の和が a である2点で，距離が a のもの（直線 F₁F₂ 上の
2点）がある。 -/
theorem exists_dist_eq_of_le {F₁ F₂ : EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha : dist F₁ F₂ ≤ a) :
    ∃ p q, dist p F₁ + dist p F₂ = a ∧ dist q F₁ + dist q F₂ = a ∧ dist p q = a := by
  -- F₁ = F₂ + c e（c = F₁F₂，|e| = 1）と書く
  obtain ⟨e, he, hF⟩ : ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 ∧ F₁ = F₂ + dist F₁ F₂ • e := by
    rcases eq_or_ne F₁ F₂ with h | h
    · refine ⟨!₂[1, 0], ?_, by simp [h]⟩
      rw [NyushiMath.norm_eq_fin_two]
      simp
    · refine ⟨(dist F₁ F₂)⁻¹ • (F₁ - F₂), ?_, ?_⟩
      · rw [dist_eq_norm]
        exact norm_smul_inv_norm (sub_ne_zero.2 h)
      · rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.2 h), one_smul]
        abel
  have hc : 0 ≤ dist F₁ F₂ := dist_nonneg
  generalize dist F₁ F₂ = c at hF hc ha
  subst hF
  have key (t : ℝ) (ht : 0 ≤ t) (u v : EuclideanSpace ℝ (Fin 2)) (h : u - v = t • e) :
      dist u v = t := by
    rw [dist_eq_norm, h, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  refine ⟨F₂ + ((a + c) / 2) • e, F₂ - ((a - c) / 2) • e, ?_, ?_, ?_⟩
  · rw [key ((a - c) / 2) (by linarith) _ _ (by module),
      key ((a + c) / 2) (by linarith) _ _ (by module)]
    ring
  · rw [dist_comm, key ((a + c) / 2) (by linarith) _ _ (by module), dist_comm,
      key ((a - c) / 2) (by linarith) _ _ (by module)]
    ring
  · exact key a (by linarith) _ _ (by module)

/-- 2点 (3, 1 ± √3) からの距離の和が 2√3 である点 F は，線分上の点 (3, v)（|v - 1| ≤ √3）で，
距離はそれぞれ 1 + √3 - v，v - 1 + √3。 -/
theorem focus_eq {F : EuclideanSpace ℝ (Fin 2)}
    (h : dist !₂[3, 1 + √3] F + dist !₂[3, 1 - √3] F = 2 * √3) :
    F 0 = 3 ∧ dist !₂[3, 1 + √3] F = 1 + √3 - F 1 ∧ dist !₂[3, 1 - √3] F = F 1 - 1 + √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have hd1 := NyushiMath.dist_sq_eq_fin_two !₂[3, 1 + √3] F
  have hd2 := NyushiMath.dist_sq_eq_fin_two !₂[3, 1 - √3] F
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd1 hd2
  set d₁ := dist !₂[3, 1 + √3] F
  set d₂ := dist !₂[3, 1 - √3] F
  -- d₁² - d₂² = 4√3(1 - v) と d₁ + d₂ = 2√3 から d₁ - d₂ = 2(1 - v)
  have e : (d₁ - d₂) * (2 * √3) = 2 * (1 - F 1) * (2 * √3) := by
    linear_combination -(d₁ - d₂) * h + hd1 - hd2
  have e' := mul_right_cancel₀ (by positivity) e
  have e₁ : d₁ = 1 + √3 - F 1 := by linear_combination h / 2 + e' / 2
  refine ⟨?_, e₁, by linear_combination h / 2 - e' / 2⟩
  have : (3 - F 0) ^ 2 = 0 := by rw [e₁] at hd1; linear_combination -hd1
  linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]

/-- 焦点の一意性：楕円が2点 F₁，F₂ からの距離の和が一定である点全体ならば，{F₁, F₂} は
{(3, 0), (3, 2)}。 -/
theorem eq_of_isFoci {F₁ F₂ : EuclideanSpace ℝ (Fin 2)} (h : IsFoci F₁ F₂) :
    ({F₁, F₂} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[3, 0], !₂[3, 2]} := by
  obtain ⟨a, ha⟩ := h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  -- 楕円上の3点 (3, 1 + √3)，(3, 1 - √3)，(3 + √2, 1)
  have hp := (ha !₂[3, 1 + √3]).1 (by
    rw [mem_ellipse_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * h3)
  have hq := (ha !₂[3, 1 - √3]).1 (by
    rw [mem_ellipse_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * h3)
  have hr := (ha !₂[3 + √2, 1]).1 (by
    rw [mem_ellipse_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 3 * h2)
  -- 長軸の長さ：a ≤ 2√3
  have hF : dist F₁ F₂ ≤ a := (dist_triangle F₁ _ F₂).trans (by rw [dist_comm F₁]; exact hp.le)
  obtain ⟨p, q, hp', hq', hpq⟩ := exists_dist_eq_of_le hF
  have hpc := dist_center_le ((ha p).2 hp')
  have hqc := dist_center_le ((ha q).2 hq')
  have ha_le : a ≤ 2 * √3 := by
    rw [← hpq]
    linarith [dist_triangle p !₂[3, 1] q, dist_comm q !₂[3, 1]]
  -- 2つの頂点 (3, 1 ± √3) の距離は 2√3
  have hpq₀ : dist !₂[3, 1 + √3] !₂[3, 1 - √3] = 2 * √3 := by
    refine (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [NyushiMath.dist_sq_eq_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have t₁ := dist_triangle !₂[3, 1 + √3] F₁ !₂[3, 1 - √3]
  have t₂ := dist_triangle !₂[3, 1 + √3] F₂ !₂[3, 1 - √3]
  rw [dist_comm F₁, hpq₀] at t₁
  rw [dist_comm F₂, hpq₀] at t₂
  obtain ⟨hx₁, hp₁, hq₁⟩ := focus_eq (F := F₁) (by linarith)
  obtain ⟨hx₂, hp₂, hq₂⟩ := focus_eq (F := F₂) (by linarith)
  rw [hp₁, hp₂] at hp
  rw [hq₁, hq₂] at hq
  -- 焦点の y 座標の和は 2
  have hsum : F₂ 1 = 2 - F₁ 1 := by linarith
  -- (3 + √2, 1) からの距離は等しく √3，よって (v - 1)² = 1
  have hr₁ := NyushiMath.dist_sq_eq_fin_two !₂[3 + √2, 1] F₁
  have hr₂ := NyushiMath.dist_sq_eq_fin_two !₂[3 + √2, 1] F₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr₁ hr₂
  have heq : dist !₂[3 + √2, 1] F₁ = dist !₂[3 + √2, 1] F₂ :=
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
      (by rw [hr₁, hr₂, hx₁, hx₂, hsum]; ring)
  have hd : dist !₂[3 + √2, 1] F₁ = √3 := by linarith
  rw [hd, h3, hx₁] at hr₁
  have hv : (F₁ 1 - 0) * (F₁ 1 - 2) = 0 := by linear_combination -hr₁ - h2
  rcases mul_eq_zero.1 hv with hv | hv
  · have e₁ : F₁ = !₂[3, 0] := NyushiMath.eq_vec_iff_fin_two.2 ⟨hx₁, by linarith⟩
    have e₂ : F₂ = !₂[3, 2] := NyushiMath.eq_vec_iff_fin_two.2 ⟨hx₂, by linarith⟩
    rw [e₁, e₂]
  · have e₁ : F₁ = !₂[3, 2] := NyushiMath.eq_vec_iff_fin_two.2 ⟨hx₁, by linarith⟩
    have e₂ : F₂ = !₂[3, 0] := NyushiMath.eq_vec_iff_fin_two.2 ⟨hx₂, by linarith⟩
    rw [e₁, e₂, Set.pair_comm]

/-- (i) 楕円の焦点は (3, 0)，(3, 2)。 -/
theorem part1 (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) :
    IsFoci F₁ F₂ ↔ ({F₁, F₂} : Set (EuclideanSpace ℝ (Fin 2))) = {!₂[3, 0], !₂[3, 2]} := by
  refine ⟨eq_of_isFoci, fun h ↦ ⟨2 * √3, ?_⟩⟩
  rcases Set.pair_eq_pair_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mem_ellipse_iff_dist
  · intro p
    rw [mem_ellipse_iff_dist, add_comm]

/-- 3点 p，q，r を頂点とする正三角形：3辺の長さが等しく，三角形なので辺の長さは正
（このとき3点は相異なる）。 -/
def IsEquilateral (p q r : ℂ) : Prop :=
  0 < dist p q ∧ dist p q = dist q r ∧ dist q r = dist r p

/-- (ii) A(1 + i)，B(2 - i)，C(z) について △ABC が正三角形となるのは
z = 3/2 ± (√3/2)(2 + i) のとき。 -/
theorem part2 (z : ℂ) :
    IsEquilateral (1 + I) (2 - I) z ↔
      z = 3 / 2 + (Real.sqrt 3 / 2 : ℝ) * (2 + I) ∨
        z = 3 / 2 - (Real.sqrt 3 / 2 : ℝ) * (2 + I) := by
  have hAB : 0 < dist (1 + I) (2 - I) := dist_pos.2 fun h ↦ by
    simpa using congrArg Complex.re h
  rw [IsEquilateral, and_iff_right hAB, NyushiMath.equilateral_iff_rotation,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  -- z - (1 + i) = (1 - 2i)(1/2 ± (√3/2)i)
  constructor
  · rintro (h | h)
    · exact Or.inl (by linear_combination h - (√3 : ℂ) * I_sq)
    · exact Or.inr (by linear_combination h + (√3 : ℂ) * I_sq)
  · rintro (h | h)
    · exact Or.inl (by linear_combination h + (√3 : ℂ) * I_sq)
    · exact Or.inr (by linear_combination h - (√3 : ℂ) * I_sq)

/-- 分子・分母を n¹² で割る：Σk³ = n⁴ · (1/n)Σ(k/n)³。 -/
theorem sum_cube_eq {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 =
      (n : ℝ) ^ 4 * (1 / n * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / n) ^ 3) := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp

/-- 分母について：Σ(n + k)⁵ = n⁶ · (1/n)Σ(1 + k/n)⁵。 -/
theorem sum_fifth_eq {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) + k) ^ 5 =
      (n : ℝ) ^ 6 * (1 / n * ∑ k ∈ Finset.Icc 1 n, (1 + (k : ℝ) / n) ^ 5) := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp

/-- 区分求積法：(1/n)Σ(k/n)³ → ∫₀¹ x³ dx = 1/4。 -/
theorem tendsto_sum_cube :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / n) ^ 3) atTop
      (𝓝 (1 / 4)) := by
  convert NyushiMath.tendsto_sum_Icc_div (f := fun x ↦ x ^ 3) (by fun_prop) using 2
  rw [integral_pow]
  norm_num

/-- 区分求積法：(1/n)Σ(1 + k/n)⁵ → ∫₀¹ (1 + x)⁵ dx = 21/2。 -/
theorem tendsto_sum_fifth :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 + (k : ℝ) / n) ^ 5) atTop
      (𝓝 (21 / 2)) := by
  convert NyushiMath.tendsto_sum_Icc_div (f := fun x ↦ (1 + x) ^ 5) (by fun_prop) using 2
  rw [intervalIntegral.integral_comp_add_left (fun x ↦ x ^ 5), integral_pow]
  norm_num

/-- (iii) (1³ + 2³ + … + n³)³ / {(n + 1)⁵ + (n + 2)⁵ + … + (n + n)⁵}² → 1/7056（n → ∞）。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3) ^ 3 /
        (∑ k ∈ Finset.Icc 1 n, ((n : ℝ) + k) ^ 5) ^ 2) atTop (𝓝 (1 / 7056)) := by
  rw [show (1 / 7056 : ℝ) = (1 / 4) ^ 3 / (21 / 2) ^ 2 by norm_num]
  refine ((tendsto_sum_cube.pow 3).div (tendsto_sum_fifth.pow 2) (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Pi.div_apply]
  have hpos : 0 < 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 + (k : ℝ) / n) ^ 5 :=
    mul_pos (by positivity) (Finset.sum_pos (fun _ _ ↦ by positivity)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hn⟩⟩)
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [sum_cube_eq hn, sum_fifth_eq hn]
  generalize 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 + (k : ℝ) / n) ^ 5 = B at hpos ⊢
  field_simp

/-- [II] 連立不等式 (x - 1)² + (y - 2)² ≤ 4，x ≥ 0 の表す領域。 -/
def D : Set (ℝ × ℝ) := {p | (p.1 - 1) ^ 2 + (p.2 - 2) ^ 2 ≤ 4 ∧ 0 ≤ p.1}

/-- D に属する条件。 -/
theorem mem_D {x y : ℝ} : (x, y) ∈ D ↔ (x - 1) ^ 2 + (y - 2) ^ 2 ≤ 4 ∧ 0 ≤ x := Iff.rfl

/-- D の点 Q(x, y) について √5 - 2 ≤ OQ ≤ √5 + 2（OP = √5，PQ ≤ 2）。 -/
theorem dist_origin_mem_Icc {x y : ℝ} (h : (x, y) ∈ D) :
    √5 - 2 ≤ √(x ^ 2 + y ^ 2) ∧ √(x ^ 2 + y ^ 2) ≤ √5 + 2 := by
  obtain ⟨h, -⟩ := mem_D.1 h
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
  have h50 := Real.sqrt_nonneg 5
  set r := √(x ^ 2 + y ^ 2)
  -- x + 2y ≤ √5 r（ベクトル (1, 2) と (x, y) の内積は OP·OQ 以下）
  have hcs : x + 2 * y ≤ √5 * r := by
    nlinarith [sq_nonneg (2 * x - y), mul_nonneg h50 hr0]
  -- r² + 5 - 2(x + 2y) = PQ² ≤ 4 より (r - √5)² ≤ 4
  have hsq : (r - √5) ^ 2 ≤ 2 ^ 2 := by nlinarith
  obtain ⟨h₁, h₂⟩ := abs_le_of_sq_le_sq' hsq (by norm_num)
  constructor <;> linarith

/-- 9 - 4√5 ≤ s ≤ 9 + 4√5 ならば，線分 AB（直線 OP 上）の点 (x, y) = (√s/√5)(1, 2) は D に
属し x² + y² = s。 -/
theorem exists_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (9 - 4 * √5) (9 + 4 * √5)) :
    ∃ x y, (x, y) ∈ D ∧ x ^ 2 + y ^ 2 = s := by
  obtain ⟨h₁, h₂⟩ := hs
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 := Real.sqrt_nonneg 5
  have h52 : 2 ≤ √5 := by nlinarith
  have hs0 : 0 ≤ s := by nlinarith
  have ht : √s ^ 2 = s := Real.sq_sqrt hs0
  -- √5 - 2 ≤ √s ≤ √5 + 2
  have ht₁ : √5 - 2 ≤ √s := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ √5 - 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ht₂ : √s ≤ √5 + 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ √5 + 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨√s * √5 / 5, 2 * (√s * √5 / 5), mem_D.2 ⟨?_, by positivity⟩, ?_⟩
  · -- PQ² = (√s - √5)² ≤ 4
    have : (√s * √5 / 5 - 1) ^ 2 + (2 * (√s * √5 / 5) - 2) ^ 2 = (√s - √5) ^ 2 := by
      linear_combination (√s ^ 2 / 5 - 1) * h5
    rw [this]
    nlinarith
  · linear_combination (√s ^ 2 / 5) * h5 + ht

/-- (iv) s = x² + y² のとりうる値の範囲は 9 - 4√5 ≤ s ≤ 9 + 4√5。 -/
theorem part4 (s : ℝ) :
    (∃ x y, (x, y) ∈ D ∧ x ^ 2 + y ^ 2 = s) ↔
      s ∈ Set.Icc (9 - 4 * Real.sqrt 5) (9 + 4 * Real.sqrt 5) := by
  refine ⟨?_, exists_of_mem_Icc⟩
  rintro ⟨x, y, hD, rfl⟩
  obtain ⟨h₁, h₂⟩ := dist_origin_mem_Icc hD
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h52 : 2 ≤ √5 := by nlinarith [Real.sqrt_nonneg 5]
  rw [← Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
  constructor
  · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ √5 - 2) h₁ 2]
  · nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2]

/-- 直線 2x + y = k が円 C₁ と第1象限で接するときが最大：D の点で 2x + y ≤ 4 + 2√5
（点 P(1, 2) と直線の距離 |4 - k|/√5 ≤ 2）。 -/
theorem le_of_mem_D {x y : ℝ} (h : (x, y) ∈ D) : 2 * x + y ≤ 4 + 2 * √5 := by
  obtain ⟨h, -⟩ := mem_D.1 h
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 := Real.sqrt_nonneg 5
  nlinarith [sq_nonneg ((x - 1) - 2 * (y - 2)), sq_nonneg (2 * (x - 1) + (y - 2) - 2 * √5)]

/-- 直線 2x + y = k が点 Q(0, 2 - √3) を通るときが最小：D の点で 2 - √3 ≤ 2x + y
（Q における C₁ の接線の傾き -√3/3 は -2 より大きい）。 -/
theorem ge_of_mem_D {x y : ℝ} (h : (x, y) ∈ D) : 2 - √3 ≤ 2 * x + y := by
  obtain ⟨h, hx⟩ := mem_D.1 h
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 := Real.sqrt_nonneg 3
  have h31 : 1 ≤ √3 := by nlinarith
  -- u = x - 1 ≥ -1 で，(2u + 2 + √3)² - (4 - u²) = (u + 1)(5u + 3 + 4√3) ≥ 0
  have key : 0 ≤ (x - 1 + 1) * (5 * (x - 1) + 3 + 4 * √3) :=
    mul_nonneg (by linarith) (by linarith)
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [sq_nonneg (y - 2 + 2 * (x - 1) + 2 + √3)]

/-- D は凸：D の2点を結ぶ線分は D に含まれる。 -/
theorem segment_mem_D {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) ∈ D := by
  obtain ⟨hp, hpx⟩ := hp
  obtain ⟨hq, hqx⟩ := hq
  refine mem_D.2 ⟨?_, by nlinarith⟩
  have h1t : 0 ≤ 1 - t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hp h1t, mul_le_mul_of_nonneg_left hq ht₀,
    mul_nonneg (mul_nonneg ht₀ h1t) (add_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2)))]

/-- 円 C₁ と y 軸の交点 Q(0, 2 - √3) は D に属する。 -/
theorem Q_mem_D : ((0 : ℝ), 2 - √3) ∈ D := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact mem_D.2 ⟨by nlinarith, le_rfl⟩

/-- 接点 R(1 + 4/√5, 2 + 2/√5) は D に属する。 -/
theorem R_mem_D : (1 + 4 / √5, 2 + 2 / √5) ∈ D := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : (0 : ℝ) < √5 := by positivity
  refine mem_D.2 ⟨le_of_eq ?_, by positivity⟩
  field_simp
  linear_combination -4 * h5

/-- (v) k = 2x + y のとりうる値の範囲は 2 - √3 ≤ k ≤ 4 + 2√5。 -/
theorem part5 (k : ℝ) :
    (∃ x y, (x, y) ∈ D ∧ 2 * x + y = k) ↔
      k ∈ Set.Icc (2 - Real.sqrt 3) (4 + 2 * Real.sqrt 5) := by
  constructor
  · rintro ⟨x, y, hD, rfl⟩
    exact ⟨ge_of_mem_D hD, le_of_mem_D hD⟩
  · -- 線分 QR 上で k は 2 - √3 から 4 + 2√5 まで変わる
    rintro ⟨h₁, h₂⟩
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5' : (0 : ℝ) < √5 := by positivity
    have hR : 2 * (1 + 4 / √5) + (2 + 2 / √5) = 4 + 2 * √5 := by
      field_simp
      linear_combination -2 * h5
    have hd : 0 < 4 + 2 * √5 - (2 - √3) := by
      linarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 3]
    set t := (k - (2 - √3)) / (4 + 2 * √5 - (2 - √3))
    have ht₀ : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht₁ : t ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨_, _, segment_mem_D Q_mem_D R_mem_D ht₀ ht₁, ?_⟩
    have : t * (4 + 2 * √5 - (2 - √3)) = k - (2 - √3) := div_mul_cancel₀ _ hd.ne'
    simp only
    linear_combination this + t * hR

/-- (vi) の対象：D 上で k = 2x + y の値が最大となる点 (x, y) 全体。 -/
def maxPoints : Set (ℝ × ℝ) :=
  {p | p ∈ D ∧ ∀ q ∈ D, 2 * q.1 + q.2 ≤ 2 * p.1 + p.2}

/-- 直線 2x + y = 4 + 2√5 と D の共有点は接点 R(1 + 4/√5, 2 + 2/√5) だけ
（R は直線と，P を通り直線に垂直な直線 y = x/2 + 3/2 の交点）。 -/
theorem eq_R_of_mem_D {x y : ℝ} (h : (x, y) ∈ D) (hk : 2 * x + y = 4 + 2 * √5) :
    (x, y) = (1 + 4 / √5, 2 + 2 / √5) := by
  obtain ⟨h, -⟩ := mem_D.1 h
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : (0 : ℝ) < √5 := by positivity
  have hw : √5 * (2 / √5) = 2 := mul_div_cancel₀ _ h5'.ne'
  -- (x - 1 - 4/√5)² + (y - 2 - 2/√5)² ≤ 0
  have hsq : (x - 1 - 2 * (2 / √5)) ^ 2 + (y - 2 - 2 / √5) ^ 2 ≤ 0 := by
    have hw2 : (2 / √5) ^ 2 = 4 / 5 := by rw [div_pow, h5]; norm_num
    nlinarith
  have e₁ : x - 1 - 2 * (2 / √5) = 0 := by
    nlinarith [sq_nonneg (x - 1 - 2 * (2 / √5)), sq_nonneg (y - 2 - 2 / √5)]
  have e₂ : y - 2 - 2 / √5 = 0 := by
    nlinarith [sq_nonneg (x - 1 - 2 * (2 / √5)), sq_nonneg (y - 2 - 2 / √5)]
  rw [Prod.mk.injEq]
  exact ⟨by linear_combination e₁, by linear_combination e₂⟩

/-- (vi) k = 2x + y の値が最大となる点は (1 + 4/√5, 2 + 2/√5)。 -/
theorem part6 : maxPoints = {(1 + 4 / Real.sqrt 5, 2 + 2 / Real.sqrt 5)} := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : (0 : ℝ) < √5 := by positivity
  have hR : 2 * (1 + 4 / √5) + (2 + 2 / √5) = 4 + 2 * √5 := by
    field_simp
    linear_combination -2 * h5
  ext ⟨x, y⟩
  simp only [maxPoints, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hD, hmax⟩
    have := hmax _ R_mem_D
    exact eq_R_of_mem_D hD (le_antisymm (le_of_mem_D hD) (by simp only at this; linarith))
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨R_mem_D, fun q hq ↦ by linarith [le_of_mem_D (x := q.1) (y := q.2) hq]⟩

namespace Alt.SumFormula

/-- Σ_{k=1}^n k³ = {n(n + 1)/2}²。 -/
theorem sum_cube (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 = ((n : ℝ) * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Σ_{k=1}^m (n + k)⁵ = S(n + m) - S(n)，S(x) = x²(x + 1)²(2x² + 2x - 1)/12
（S(x) は Σ_{k=1}^x k⁵ の公式）。 -/
theorem sum_fifth_shift (n m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, ((n : ℝ) + k) ^ 5 =
      ((n : ℝ) + m) ^ 2 * (n + m + 1) ^ 2 * (2 * (n + m) ^ 2 + 2 * (n + m) - 1) / 12 -
        (n : ℝ) ^ 2 * (n + 1) ^ 2 * (2 * n ^ 2 + 2 * n - 1) / 12 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Σk³/n⁴ = (1 + 1/n)²/4 → 1/4。 -/
theorem tendsto_sum_cube_div :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3) / (n : ℝ) ^ 4) atTop
      (𝓝 (1 / 4)) := by
  have h : Tendsto (fun ε : ℝ ↦ (1 + ε) ^ 2 / 4) (𝓝 0) (𝓝 (1 / 4)) := by
    have hc : Continuous (fun ε : ℝ ↦ (1 + ε) ^ 2 / 4) := by fun_prop
    convert hc.tendsto 0 using 2
    norm_num
  refine (h.comp tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [Function.comp_apply, sum_cube]
  field_simp
  ring

/-- Σ(n + k)⁵/n⁶ = {4(2 + ε)²(8 + 4ε - ε²) - (1 + ε)²(2 + 2ε - ε²)}/12（ε = 1/n）→ 21/2。 -/
theorem tendsto_sum_fifth_div :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ((n : ℝ) + k) ^ 5) / (n : ℝ) ^ 6) atTop
      (𝓝 (21 / 2)) := by
  have h : Tendsto (fun ε : ℝ ↦ (4 * (2 + ε) ^ 2 * (8 + 4 * ε - ε ^ 2) -
      (1 + ε) ^ 2 * (2 + 2 * ε - ε ^ 2)) / 12) (𝓝 0) (𝓝 (21 / 2)) := by
    have hc : Continuous (fun ε : ℝ ↦ (4 * (2 + ε) ^ 2 * (8 + 4 * ε - ε ^ 2) -
        (1 + ε) ^ 2 * (2 + 2 * ε - ε ^ 2)) / 12) := by fun_prop
    convert hc.tendsto 0 using 2
    norm_num
  refine (h.comp tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [Function.comp_apply, sum_fifth_shift]
  field_simp
  ring

/-- (iii) 別解（和の公式）：(1³ + 2³ + … + n³)³ / {(n + 1)⁵ + (n + 2)⁵ + … + (n + n)⁵}² → 1/7056
（n → ∞）。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3) ^ 3 /
        (∑ k ∈ Finset.Icc 1 n, ((n : ℝ) + k) ^ 5) ^ 2) atTop (𝓝 (1 / 7056)) := by
  rw [show (1 / 7056 : ℝ) = (1 / 4) ^ 3 / (21 / 2) ^ 2 by norm_num]
  refine ((tendsto_sum_cube_div.pow 3).div (tendsto_sum_fifth_div.pow 2)
    (by norm_num)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Pi.div_apply]
  have hpos : 0 < ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) + k) ^ 5 :=
    Finset.sum_pos (fun _ _ ↦ by positivity)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hn⟩⟩
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  generalize ∑ k ∈ Finset.Icc 1 n, ((n : ℝ) + k) ^ 5 = B at hpos ⊢
  field_simp

end Alt.SumFormula

end NyushiMath.UEC.Y2025.LateInfoEng.Problem05
