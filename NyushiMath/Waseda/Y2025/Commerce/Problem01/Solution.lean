module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.EnclosedTriangle
import NyushiMath.Lib.Polynomial
import NyushiMath.Lib.Recurrence
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.RegularPolygon
import NyushiMath.Lib.Triangle

/-!
# 早稲田大学 2025年度入試 商学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Commerce/Problem01/README.md)

正九角形 P の頂点を順に `P 0`，`P 1`，…，`P 8` で表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Commerce.Problem01

open EuclideanGeometry Polynomial

/-! ### (1) -/

/-- 円 x² + (y - a)² = a²。 -/
def circle (a : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - a) ^ 2 = a ^ 2}

/-- 曲線 y = x³。 -/
def cubic : Set (ℝ × ℝ) := {p | p.2 = p.1 ^ 3}

/-- 共有点の個数は，方程式 x⁴ - 2ax + 1 = 0 の実数解の個数より 1 多い：y = x³ を円の方程式に代入すると
x²(x⁴ - 2ax + 1) = 0 で，x = 0 は x⁴ - 2ax + 1 = 0 の解でない。 -/
theorem encard_inter_eq (a : ℝ) :
    (circle a ∩ cubic).encard = {x : ℝ | x ^ 4 - 2 * a * x + 1 = 0}.encard + 1 := by
  have h : circle a ∩ cubic =
      (fun x : ℝ ↦ (x, x ^ 3)) '' insert 0 {x : ℝ | x ^ 4 - 2 * a * x + 1 = 0} := by
    ext ⟨x, y⟩
    simp only [circle, cubic, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_insert_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      have : x ^ 2 * (x ^ 4 - 2 * a * x + 1) = 0 := by linear_combination h
      exact ⟨x, (mul_eq_zero.1 this).imp_left (pow_eq_zero_iff two_ne_zero).1, rfl, rfl⟩
    · rintro ⟨x, hx | hx, rfl, rfl⟩
      · simp [hx]
      · exact ⟨by linear_combination x ^ 2 * hx, rfl⟩
  rw [h, Function.Injective.encard_image fun x y h ↦ (Prod.mk.inj h).1,
    Set.encard_insert_of_notMem (by simp)]

/-- f(x) = x⁴ - 4c³x + 1（c³ = a/2）は f'(x) = 4(x³ - c³) より，x ≦ c で減少し，x ≧ c で増加する。 -/
theorem strictAntiOn_strictMonoOn (c : ℝ) :
    StrictAntiOn (fun x : ℝ ↦ x ^ 4 - 2 * (2 * c ^ 3) * x + 1) (Set.Iic c) ∧
      StrictMonoOn (fun x : ℝ ↦ x ^ 4 - 2 * (2 * c ^ 3) * x + 1) (Set.Ici c) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 4 - 2 * (2 * c ^ 3) * x + 1)
      (4 * (x ^ 3 - c ^ 3)) x := by
    refine (((hasDerivAt_pow 4 x).sub ((hasDerivAt_id' x).const_mul (2 * (2 * c ^ 3)))).add_const
      1).congr_deriv ?_
    push_cast
    ring
  have hodd : StrictMono fun x : ℝ ↦ x ^ 3 := Odd.strictMono_pow (by decide)
  constructor
  · refine strictAntiOn_of_deriv_neg (convex_Iic c) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Iic] at hx
    rw [(hd x).deriv]
    linarith [hodd hx]
  · refine strictMonoOn_of_deriv_pos (convex_Ici c) (by fun_prop) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    linarith [hodd hx]

/-- x⁴ - 4c³x + 1 = 0（c > 0）がただ 1 つの実数解をもつのは，最小値 f(c) = 1 - 3c⁴ が 0 のとき。 -/
theorem encard_roots_eq_one_iff {c : ℝ} (hc : 0 < c) :
    {x : ℝ | x ^ 4 - 2 * (2 * c ^ 3) * x + 1 = 0}.encard = 1 ↔ 3 * c ^ 4 = 1 := by
  set f : ℝ → ℝ := fun x ↦ x ^ 4 - 2 * (2 * c ^ 3) * x + 1 with hf
  obtain ⟨hanti, hmono⟩ := strictAntiOn_strictMonoOn c
  have hfc : f c = 1 - 3 * c ^ 4 := by simp only [hf]; ring
  have hmin {x : ℝ} (hx : x ≠ c) : f c < f x := by
    rcases hx.lt_or_gt with h | h
    · exact hanti h.le (Set.mem_Iic.2 le_rfl) h
    · exact hmono (Set.mem_Ici.2 le_rfl) h.le h
  have hcont : Continuous f := by fun_prop
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Set.encard_eq_one.1 h
    have hroot (x : ℝ) : f x = 0 ↔ x = p := Set.ext_iff.1 hp x
    have hp0 : f p = 0 := (hroot p).2 rfl
    -- f(c) < 0 なら，f(0) > 0，f(2c) > 0 より 0 と c の間，c と 2c の間に解がある
    have hge : 0 ≤ f c := by
      by_contra! hneg
      have h0 : 0 < f 0 := by simp [hf]
      have h2 : 0 < f (2 * c) := by
        have : f (2 * c) = 8 * c ^ 4 + 1 := by simp only [hf]; ring
        rw [this]; positivity
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hc.le hcont.continuousOn ⟨hneg, h0⟩
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo (show c ≤ 2 * c by linarith)
        hcont.continuousOn ⟨hneg, h2⟩
      have hxy : x = y := ((hroot x).1 hx0).trans ((hroot y).1 hy0).symm
      linarith [hx.2, hy.1]
    -- f(c) > 0 なら解はないので，f(c) = 0
    by_cases hpc : p = c
    · rw [hpc, hfc] at hp0; linarith
    · linarith [hmin hpc]
  · intro h
    refine Set.encard_eq_one.2 ⟨c, Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · by_contra hxc
      have := hmin hxc
      rw [hfc, h, sub_self] at this
      exact this.ne' hx
    · rintro rfl
      change f x = 0
      rw [hfc, h, sub_self]

/-- c > 0 のとき，3c⁴ = 1 は a = 2c³ が 2/3^(3/4) であることと同値。 -/
theorem three_mul_pow_four_eq_one_iff {c : ℝ} (hc : 0 < c) :
    3 * c ^ 4 = 1 ↔ 2 * c ^ 3 = 2 / 3 ^ (3 / 4 : ℝ) := by
  set q : ℝ := 3 ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have hq4 : q ^ 4 = 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hq3 : (3 : ℝ) ^ (3 / 4 : ℝ) = q ^ 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hcq : 0 ≤ c * q := by positivity
  rw [hq3, eq_div_iff (by positivity), ← hq4, ← mul_pow, mul_comm q,
    pow_eq_one_iff_of_nonneg hcq (by norm_num), mul_assoc, ← mul_pow, mul_eq_left₀ two_ne_zero,
    pow_eq_one_iff_of_nonneg hcq (by norm_num)]

/-- 正の実数 a は a = 2c³（c = ∛(a/2) > 0）と表される。 -/
theorem exists_eq_two_mul_cube {a : ℝ} (ha : 0 < a) : ∃ c : ℝ, 0 < c ∧ a = 2 * c ^ 3 := by
  refine ⟨(a / 2) ^ (1 / 3 : ℝ), by positivity, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- (1) (ア) 正の実数 a に対して，円 x² + (y - a)² = a² と曲線 y = x³ がちょうど 2 つの共有点をもつのは
a = 2/3^(3/4) のとき。 -/
theorem part1 {a : ℝ} (ha : 0 < a) :
    (circle a ∩ cubic).encard = 2 ↔ a = 2 / 3 ^ (3 / 4 : ℝ) := by
  obtain ⟨c, hc, rfl⟩ := exists_eq_two_mul_cube ha
  rw [encard_inter_eq, ← three_mul_pow_four_eq_one_iff hc, ← encard_roots_eq_one_iff hc,
    show (2 : ℕ∞) = 1 + 1 by norm_num]
  exact ENat.add_left_injective_of_ne_top ENat.one_ne_top |>.eq_iff

/-! ### (2) -/

/-- 数列の条件：a₁ = a₂₀₂₅ = 0，a_{n+1} - 2a_n + a_{n-1} = -1（n = 2, 3, 4, …）。 -/
def IsSeq (a : ℕ → ℝ) : Prop :=
  a 1 = 0 ∧ a 2025 = 0 ∧ ∀ n, 2 ≤ n → a (n + 1) - 2 * a n + a (n - 1) = -1

/-- 条件を満たす数列が存在する：a_n = (n - 1)(2025 - n)/2。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  refine ⟨fun n ↦ (n - 1) * (2025 - n) / 2, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  simp only [Nat.cast_sub (show 1 ≤ n by omega)]
  push_cast
  ring

/-- 階差数列 {aₙ₊₁ - aₙ} は公差 -1 の等差数列：aₙ₊₁ - aₙ = a₂ - a₁ - (n - 1)（n ≧ 1）。 -/
theorem IsSeq.succ_sub_eq {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) - a n = a 2 - ((n : ℝ) - 1) := by
  have h := NyushiMath.eq_add_mul_of_succ_of_one_le (a := fun n ↦ a (n + 1) - a n) (d := -1)
    (fun n hn ↦ by
      have := ha.2.2 (n + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      linear_combination this) hn
  simp only [Nat.reduceAdd, ha.1] at h
  linear_combination h

/-- 階差数列の和をとると，aₙ = (n - 1)(2a₂ + 2 - n)/2（n ≧ 1）。 -/
theorem IsSeq.eq_of_two {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / 2 * (n - 1) * (2 * a 2 + 2 - n) := by
  rw [NyushiMath.eq_add_sum_of_succ_sub (b := fun k ↦ a 2 - ((k : ℝ) - 1))
    (fun k hk ↦ ha.succ_sub_eq hk) hn, ha.1, zero_add]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    push_cast
    ring

/-- (2) (イ) 一般項は a_n = (n - 1)(2025 - n)/2。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / 2 * (n - 1) * (2025 - n) := by
  -- a₂₀₂₅ = 0 より 2a₂ = 2023
  have h := ha.eq_of_two (n := 2025) (by norm_num)
  rw [ha.2.1] at h
  push_cast at h
  rw [ha.eq_of_two hn, show 2 * a 2 = 2023 by linarith]
  ring

/-! ### (3) -/

/-- m，n は正の整数，f(x) は n 次関数で，∫_0^x {f(t)}^(m-1) dt = (2x)^m f(x) がすべての x で
成り立つ。 -/
def IsF (m n : ℕ) (f : ℝ[X]) : Prop :=
  1 ≤ m ∧ 1 ≤ n ∧ f.natDegree = n ∧
    ∀ x, ∫ t in (0 : ℝ)..x, f.eval t ^ (m - 1) = (2 * x) ^ m * f.eval x

/-- 条件を満たす m，n，f が存在する：m = 3，n = 2，f(x) = 40x²。 -/
theorem exists_isF : ∃ m n f, IsF m n f := by
  refine ⟨3, 2, C 40 * X ^ 2, by norm_num, by norm_num,
    natDegree_C_mul_X_pow 2 40 (by norm_num), fun x ↦ ?_⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, Nat.reduceSub,
    Nat.reduceMul, intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- 等式の両辺を x で微分した整式の等式：f(x)^(m-1) = {(2x)^m f(x)}'。 -/
theorem IsF.pow_eq_derivative {m n : ℕ} {f : ℝ[X]} (hf : IsF m n f) :
    f ^ (m - 1) = derivative (C (2 ^ m) * X ^ m * f) := by
  refine Polynomial.funext fun x ↦ ?_
  have h₁ : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f.eval t ^ (m - 1)) (f.eval x ^ (m - 1)) x :=
    (by fun_prop : Continuous fun t ↦ f.eval t ^ (m - 1)).integral_hasStrictDerivAt 0 x
      |>.hasDerivAt
  have h₂ : (fun x ↦ ∫ t in (0 : ℝ)..x, f.eval t ^ (m - 1)) =
      fun x ↦ (C (2 ^ m) * X ^ m * f).eval x := by
    funext x
    rw [hf.2.2.2 x]
    simp [mul_pow]
  rw [h₂] at h₁
  rw [eval_pow, h₁.unique ((C (2 ^ m) * X ^ m * f).hasDerivAt x)]

/-- 両辺の次数を比べると n(m - 1) + 1 = m + n，つまり (m - 2)(n - 1) = 1 で，(m, n) = (3, 2)。 -/
theorem IsF.eq_three_two {m n : ℕ} {f : ℝ[X]} (hf : IsF m n f) : m = 3 ∧ n = 2 := by
  obtain ⟨hm, hn, hdeg, -⟩ := id hf
  have hf0 : f ≠ 0 := by rintro rfl; simp at hdeg; omega
  have h := congrArg natDegree hf.pow_eq_derivative
  rw [natDegree_pow, natDegree_derivative, mul_assoc, natDegree_C_mul (by positivity),
    natDegree_X_pow_mul m hf0, hdeg] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at h
  -- m, n を 1 ずつずらすと (m - 1)n = 1
  have h' : m * n = n + 1 := by
    have : m * (n + 1) = m + (n + 1) := by omega
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega)
  obtain rfl : k = 1 := Nat.dvd_one.1 (Dvd.intro n (show k * n = 1 by linarith))
  omega

/-- (3) (ウ) f(x) = 40x²。 -/
theorem part3 {m n : ℕ} {f : ℝ[X]} (hf : IsF m n f) (x : ℝ) : f.eval x = 40 * x ^ 2 := by
  obtain ⟨rfl, rfl⟩ := hf.eq_three_two
  obtain ⟨a, ha⟩ : ∃ a, a = f.coeff 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = f.coeff 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = f.coeff 0 := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    rw [ha, ← hf.2.2.1]
    refine leadingCoeff_ne_zero.2 ?_
    rintro rfl
    simpa using hf.2.2.1
  -- f(x) = ax² + bx + c とおいて係数を比べる
  have hfx (x : ℝ) : f.eval x = a * x ^ 2 + b * x + c := by
    rw [NyushiMath.eval_eq_of_natDegree_eq_two hf.2.2.1, ha, hb, hc]
  have hfC : f = C a * X ^ 2 + C b * X + C c := Polynomial.funext fun x ↦ by simp [hfx]
  have key (x : ℝ) : (a ^ 2 - 40 * a) * x ^ 4 + (2 * a * b - 32 * b) * x ^ 3 +
      (b ^ 2 + 2 * a * c - 24 * c) * x ^ 2 + 2 * b * c * x + c ^ 2 = 0 := by
    have h := congrArg (eval x) hf.pow_eq_derivative
    rw [hfC] at h
    simp only [derivative_mul, derivative_C, derivative_X_pow, derivative_add, derivative_X,
      eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_zero, eval_one, Nat.reduceSub] at h
    push_cast at h
    linear_combination h
  obtain ⟨h₄, -, h₂, -, h₀⟩ := NyushiMath.coeffs_eq_zero_of_forall_quartic key
  have hc0 : c = 0 := pow_eq_zero_iff two_ne_zero |>.1 h₀
  have hb0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa [hc0] using h₂)
  have ha40 : a = 40 := by
    have : a * (a - 40) = 0 := by linear_combination h₄
    linarith [(mul_eq_zero.1 this).resolve_left ha0]
  rw [hfx, ha40, hb0, hc0]
  ring

/-! ### (4) -/

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- P₀P₁…P₈ は正九角形：へこみのない九角形（各辺を通る直線に関して，残りの頂点がすべて同じ側に
ある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod 9 で考える。 -/
def IsRegularNonagon (P : Fin 9 → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, P i, P (i + 1)].SSameSide (P j) (P k)) ∧
    (∀ i j, dist (P i) (P (i + 1)) = dist (P j) (P (j + 1))) ∧
    ∀ i j, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P (j - 1)) (P j) (P (j + 1))

/-- 正九角形が存在する：円に内接する正 N 角形の存在で，N = 9，半径 1 とする。 -/
theorem exists_isRegularNonagon : ∃ P : Fin 9 → Plane, IsRegularNonagon P := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨P, -, -, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon 9 (by norm_num)
    (0 : Plane) (EuclideanSpace.single 0 1) one_pos (by simp)
  exact ⟨P, hconv, fun i j ↦ by rw [hside, hside], hangle⟩

/-- P の異なる 2 つの頂点を通る直線全体。 -/
def lines (P : Fin 9 → Plane) : Set (AffineSubspace ℝ Plane) :=
  {ℓ | ∃ i j, i ≠ j ∧ ℓ = line[ℝ, P i, P j]}

/-- 3 直線 ℓ₁，ℓ₂，ℓ₃ で囲まれた部分：どの直線上にもない点のうち，3 直線を横切らずに行ける範囲
（3 直線の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def enclosed (ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ Plane) : Set Plane :=
  closure {p | p ∉ (ℓ₁ ∪ ℓ₂ ∪ ℓ₃ : Set Plane) ∧
    Bornology.IsBounded (connectedComponentIn (ℓ₁ ∪ ℓ₂ ∪ ℓ₃ : Set Plane)ᶜ p)}

/-- 図形 T は正三角形（周と内部）：3 辺の長さが等しい三角形 ABC の 3 頂点の凸包。三角形なので
辺の長さは正（このとき 3 点は相異なり，同一直線上にない）。 -/
def IsEquilateralTriangle (T : Set Plane) : Prop :=
  ∃ A B C, 0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C A ∧ T = convexHull ℝ {A, B, C}

/-- (4) の対象：P の異なる 2 つの頂点を通る直線のうちの（異なる）3 本により囲まれてできる正三角形
全体。平面の点集合として異なるもの（位置の異なるもの）を異なる正三角形とする。 -/
def equilateralTriangles (P : Fin 9 → Plane) : Set (Set Plane) :=
  {T | IsEquilateralTriangle T ∧ ∃ ℓ₁ ∈ lines P, ∃ ℓ₂ ∈ lines P, ∃ ℓ₃ ∈ lines P,
    ℓ₁ ≠ ℓ₂ ∧ ℓ₂ ≠ ℓ₃ ∧ ℓ₃ ≠ ℓ₁ ∧ T = enclosed ℓ₁ ℓ₂ ℓ₃}

/-! 正九角形の中心を O，外接円の半径を r，O から P_k へ向かう単位ベクトルを u_k とする
（添字は mod 9）。P_{s+e} と P_{s-e} を通る直線（e = 1, 2, 3, 4）は u_s に垂直で，u_s 方向の座標は
r cos(2πe/9)。36 本の直線は，9 通りの方向 s と 4 通りの e で表される。 -/

/-- cos(2πk/9)（k は mod 9 で考えてよい）。 -/
noncomputable def cosv (k : Fin 9) : ℝ := Real.cos (2 * Real.pi * (k : ℕ) / 9)

/-- 中心 O，半径 r，単位ベクトル u_k による正九角形の表示：P_k = O + r u_k で，u_s と u_t のなす角は
2π(s - t)/9。 -/
structure IsFrame (P : Fin 9 → Plane) (O : Plane) (r : ℝ) (u : Fin 9 → Plane) : Prop where
  /-- 半径は正。 -/
  pos : 0 < r
  /-- P_k = O + r u_k。 -/
  coord : ∀ k i, P k i = O i + r * u k i
  /-- u_s・u_t = cos(2π(s - t)/9)。 -/
  dot : ∀ s t, u s 0 * u t 0 + u s 1 * u t 1 = cosv (s - t)

/-- 点 X の u_s 方向の座標 OX→・u_s。 -/
def height (O : Plane) (u : Fin 9 → Plane) (s : Fin 9) (X : Plane) : ℝ :=
  u s 0 * (X 0 - O 0) + u s 1 * (X 1 - O 1)

/-- u_s に垂直で，u_s 方向の座標が r cos(2πe/9) の直線（P_{s+e} と P_{s-e} を通る）。 -/
def axisLine (O : Plane) (r : ℝ) (u : Fin 9 → Plane) (s e : Fin 9) : Set Plane :=
  {X | height O u s X = r * cosv e}

/-- S 上にない点のうち S を横切らずに行ける範囲が有界なもの全体の閉包。 -/
def enclosedBy (S : Set Plane) : Set Plane :=
  closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)}

/-- cos は偶関数で周期 2π をもつので，s - t を mod 9 で考えても cos(2π(s - t)/9) は変わらない。 -/
theorem cosv_sub (s t : Fin 9) :
    cosv (s - t) = Real.cos (((s : ℕ) - (t : ℕ) : ℝ) * (2 * Real.pi / 9)) := by
  unfold cosv
  have h : ((s - t : Fin 9) : ℕ) + (t : ℕ) = (s : ℕ) ∨
      ((s - t : Fin 9) : ℕ) + (t : ℕ) = (s : ℕ) + 9 := by
    omega
  rcases h with h | h
  · have h' : (((s - t : Fin 9) : ℕ) : ℝ) = (s : ℕ) - (t : ℕ) := by
      rw [← h]; push_cast; ring
    rw [h']; ring_nf
  · have h' : (((s - t : Fin 9) : ℕ) : ℝ) = (s : ℕ) + 9 - (t : ℕ) := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast h
    rw [h', show 2 * Real.pi * ((s : ℕ) + 9 - (t : ℕ)) / 9 =
      ((s : ℕ) - (t : ℕ) : ℝ) * (2 * Real.pi / 9) + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- cos(-2πk/9) = cos(2πk/9)。 -/
theorem cosv_neg (k : Fin 9) : cosv (-k) = cosv k := by
  have h := cosv_sub 0 k
  have h' := cosv_sub k 0
  rw [zero_sub] at h
  rw [sub_zero] at h'
  rw [h, h', ← Real.cos_neg]
  simp

/-- cos 0° = 1，cos 120° = -1/2，cos 160° = -cos 40° - cos 80° と，cos 40°，cos 80° の範囲
（a = cos 40° は 3 倍角の公式より 4a³ - 3a = -1/2 を満たし，cos 80° = 2a² - 1）。 -/
theorem cosv_values : cosv 0 = 1 ∧ cosv 3 = -1 / 2 ∧ cosv 4 = -cosv 1 - cosv 2 ∧
    (3 / 4 < cosv 1 ∧ cosv 1 < 7 / 9) ∧ 1 / 8 < cosv 2 ∧ cosv 2 < 2 / 9 := by
  have h1 : cosv 1 = Real.cos (2 * Real.pi / 9) := by simp [cosv]
  have h2 : cosv 2 = 2 * cosv 1 ^ 2 - 1 := by
    rw [h1, ← Real.cos_two_mul, cosv, show ((2 : Fin 9) : ℕ) = 2 from rfl]
    congr 1; push_cast; ring
  have h3 : cosv 3 = -1 / 2 := by
    rw [cosv, show ((3 : Fin 9) : ℕ) = 3 from rfl,
      show 2 * Real.pi * (3 : ℕ) / 9 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h3' : 4 * cosv 1 ^ 3 - 3 * cosv 1 = -1 / 2 := by
    rw [← h3, h1, ← Real.cos_three_mul, cosv, show ((3 : Fin 9) : ℕ) = 3 from rfl]
    congr 1; push_cast; ring
  have h4 : cosv 4 = 2 * cosv 2 ^ 2 - 1 := by
    rw [cosv, cosv, ← Real.cos_two_mul, show ((4 : Fin 9) : ℕ) = 4 from rfl,
      show ((2 : Fin 9) : ℕ) = 2 from rfl]
    congr 1; push_cast; ring
  have hhalf : 1 / 2 < cosv 1 := by
    rw [h1, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  set a := cosv 1
  have hl : 3 / 4 < a := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.2 hhalf.le) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hhalf.le) (sub_nonneg.2 h)) (sub_nonneg.2 hhalf.le)]
  have hu : a < 7 / 9 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)) (sub_nonneg.2 h)]
  refine ⟨by simp [cosv], h3, ?_, ⟨hl, hu⟩, ?_, ?_⟩
  · rw [h4, h2]
    linear_combination (2 * a) * h3'
  · rw [h2]; nlinarith
  · rw [h2]; nlinarith

/-- k = 5, 6, 7, 8 では cos(2πk/9) = cos(2π(9 - k)/9)。 -/
theorem cosv_values' : cosv 5 = cosv 4 ∧ cosv 6 = cosv 3 ∧ cosv 7 = cosv 2 ∧ cosv 8 = cosv 1 :=
  ⟨cosv_neg 4, cosv_neg 3, cosv_neg 2, cosv_neg 1⟩

/-- 正九角形の中心・半径・単位ベクトルによる表示が存在する。 -/
theorem exists_isFrame {P : Fin 9 → Plane} (hP : IsRegularNonagon P) :
    ∃ O r u, IsFrame P O r u := by
  obtain ⟨hconv, hside, hangle⟩ := hP
  obtain ⟨z, c, hz, hre, -, h0, hrot⟩ :=
    NyushiMath.exists_rotation_regularPolygon (by norm_num) hconv hside hangle
  set w : Fin 9 → ℂ := fun i ↦ ⟨P i 0, P i 1⟩ with hw
  -- z = cos θ + i sin θ（θ = ±2π/9）
  obtain ⟨θ, hθ, hzθ⟩ : ∃ θ : ℝ, (θ = 2 * Real.pi / 9 ∨ θ = -(2 * Real.pi / 9)) ∧
      z = Real.cos θ + Real.sin θ * Complex.I := by
    have him : z.im ^ 2 = Real.sin (2 * Real.pi / 9) ^ 2 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hre] at this
      push_cast at this
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 9)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
    · refine ⟨_, .inl rfl, Complex.ext ?_ ?_⟩ <;> simp [hre, h, -Complex.ofReal_cos,
        -Complex.ofReal_sin]
    · refine ⟨_, .inr rfl, Complex.ext ?_ ?_⟩ <;> simp [hre, h, -Complex.ofReal_cos,
        -Complex.ofReal_sin]
  have hpow (n : ℕ) : w (Fin.ofNat 9 n) - c = z ^ n * (w 0 - c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hrot (Fin.ofNat 9 n)
      rw [show Fin.ofNat 9 (n + 1) = Fin.ofNat 9 n + 1 by ext; simp [Fin.val_add]]
      rw [pow_succ', mul_assoc, ← ih]
      exact this
  have hpow' (k : Fin 9) : w k - c = z ^ (k : ℕ) * (w 0 - c) := by
    simpa using hpow k
  have hr : 0 < ‖w 0 - c‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have hzpow (n : ℕ) : z ^ n = Real.cos (n * θ) + Real.sin (n * θ) * Complex.I := by
    rw [hzθ]
    push_cast
    exact Complex.cos_add_sin_mul_I_pow n θ
  refine ⟨!₂[c.re, c.im], ‖w 0 - c‖,
    fun k ↦ !₂[(w k - c).re / ‖w 0 - c‖, (w k - c).im / ‖w 0 - c‖], hr, fun k i ↦ ?_,
    fun s t ↦ ?_⟩
  · fin_cases i
    · simp [mul_div_cancel₀ _ hr.ne', w]
    · simp [mul_div_cancel₀ _ hr.ne', w]
  · have hn : ‖w 0 - c‖ ^ 2 = (w 0 - c).re ^ 2 + (w 0 - c).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hcos : Real.cos (((s : ℕ) : ℝ) * θ) * Real.cos (((t : ℕ) : ℝ) * θ) +
        Real.sin (((s : ℕ) : ℝ) * θ) * Real.sin (((t : ℕ) : ℝ) * θ) = cosv (s - t) := by
      rw [← Real.cos_sub, cosv_sub, ← sub_mul]
      rcases hθ with rfl | rfl
      · rfl
      · rw [mul_neg, Real.cos_neg]
    rw [← hcos]
    have hzre (n : ℕ) : (z ^ n).re = Real.cos (n * θ) := by
      rw [hzpow]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have hzim (n : ℕ) : (z ^ n).im = Real.sin (n * θ) := by
      rw [hzpow]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    change (w s - c).re / _ * ((w t - c).re / _) + (w s - c).im / _ * ((w t - c).im / _) = _
    rw [hpow' s, hpow' t, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.mul_im,
      hzre, hzre, hzim, hzim, div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_iff (by positivity), ← sq, hn]
    ring

section Frame

variable {P : Fin 9 → Plane} {O : Plane} {r : ℝ} {u : Fin 9 → Plane}

/-- u_s は単位ベクトル。 -/
theorem IsFrame.dot_self (h : IsFrame P O r u) (s : Fin 9) : u s 0 ^ 2 + u s 1 ^ 2 = 1 := by
  have := h.dot s s
  rw [sub_self, cosv_values.1] at this
  linear_combination this

/-- k ≠ 0 のとき cos²(2πk/9) ≠ 1。 -/
theorem cosv_sq_ne_one {k : Fin 9} (hk : k ≠ 0) : cosv k ^ 2 ≠ 1 := by
  obtain ⟨-, h3, h4, ⟨h1, h1'⟩, h2, h2'⟩ := cosv_values
  obtain ⟨h5, h6, h7, h8⟩ := cosv_values'
  intro h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (one_pow 2).symm) with h | h <;> fin_cases k <;>
    first | exact hk rfl | (simp only [Fin.reduceFinMk, Fin.mk_one] at h; linarith)

/-- cos²(2πk/9) = 1/4 となるのは k = 3, 6 だけ。 -/
theorem eq_of_cosv_sq {k : Fin 9} (h : cosv k ^ 2 = 1 / 4) : k = 3 ∨ k = 6 := by
  obtain ⟨h0, h3, h4, ⟨h1, h1'⟩, h2, h2'⟩ := cosv_values
  obtain ⟨h5, h6, h7, h8⟩ := cosv_values'
  have h : cosv k = 1 / 2 ∨ cosv k = -(1 / 2) :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h]; norm_num)
  rcases h with h | h <;> fin_cases k <;>
    first
    | exact .inl rfl
    | exact .inr rfl
    | (simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.mk_one] at h; linarith)

/-- 方向の異なる u_s，u_t は平行でない。 -/
theorem IsFrame.cross_ne (h : IsFrame P O r u) {s t : Fin 9} (hst : s ≠ t) :
    u s 0 * u t 1 - u s 1 * u t 0 ≠ 0 := by
  intro h0
  refine cosv_sq_ne_one (sub_ne_zero.2 hst) ?_
  have hs := h.dot_self s
  have ht := h.dot_self t
  rw [← h.dot]
  linear_combination -(u s 0 * u t 1 - u s 1 * u t 0) * h0 + (u t 0 ^ 2 + u t 1 ^ 2) * hs + ht

/-- 頂点 P_k の u_s 方向の座標は r cos(2π(k - s)/9)。 -/
theorem IsFrame.height_vertex (h : IsFrame P O r u) (s k : Fin 9) :
    height O u s (P k) = r * cosv (k - s) := by
  rw [height, h.coord, h.coord, ← h.dot]
  ring

/-- 方向の異なる 2 直線の交点は 1 つ以下。 -/
theorem IsFrame.eq_of_height_eq (h : IsFrame P O r u) {s t : Fin 9} (hst : s ≠ t) {X Y : Plane}
    (hs : height O u s X = height O u s Y) (ht : height O u t X = height O u t Y) : X = Y := by
  unfold height at hs ht
  have hc := h.cross_ne hst
  ext i
  fin_cases i
  · refine mul_left_cancel₀ hc ?_
    change _ * X 0 = _ * Y 0
    linear_combination u t 1 * hs - u s 1 * ht
  · refine mul_left_cancel₀ hc ?_
    change _ * X 1 = _ * Y 1
    linear_combination u s 0 * ht - u t 0 * hs

/-- 方向の異なる 2 直線は交わる。 -/
theorem IsFrame.exists_inter (h : IsFrame P O r u) {s t : Fin 9} (hst : s ≠ t) (e f : Fin 9) :
    ∃ X, X ∈ axisLine O r u s e ∧ X ∈ axisLine O r u t f := by
  have hc := h.cross_ne hst
  obtain ⟨d, hd⟩ : ∃ d, d = u s 0 * u t 1 - u s 1 * u t 0 := ⟨_, rfl⟩
  rw [← hd] at hc
  refine ⟨!₂[O 0 + r * (cosv e * u t 1 - cosv f * u s 1) / d,
    O 1 + r * (cosv f * u s 0 - cosv e * u t 0) / d], ?_, ?_⟩ <;>
  · simp only [axisLine, height, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_sub_cancel_left]
    field_simp
    rw [hd]
    ring

/-- 2 頂点を通る直線を表す e の範囲 {1, 2, 3, 4}。 -/
def E : Finset (Fin 9) := {1, 2, 3, 4}

/-- cos(2πe/9)（e = 1, 2, 3, 4）はすべて異なる。 -/
theorem cosv_injOn {e f : Fin 9} (he : e ∈ E) (hf : f ∈ E) (h : cosv e = cosv f) : e = f := by
  obtain ⟨-, h3, h4, ⟨h1, h1'⟩, h2, h2'⟩ := cosv_values
  simp only [E, Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; linarith)

/-- 2 点 X，Y（X ≠ Y）をともに通る直線は 1 つ：方向 s も e も一致する。 -/
theorem IsFrame.axisLine_unique (h : IsFrame P O r u) {s t e f : Fin 9} (he : e ∈ E) (hf : f ∈ E)
    {X Y : Plane} (hXY : X ≠ Y) (h₁ : X ∈ axisLine O r u s e) (h₂ : Y ∈ axisLine O r u s e)
    (h₃ : X ∈ axisLine O r u t f) (h₄ : Y ∈ axisLine O r u t f) : s = t ∧ e = f := by
  have hst : s = t := by
    by_contra hst
    exact hXY (h.eq_of_height_eq hst (h₁.trans h₂.symm) (h₃.trans h₄.symm))
  subst hst
  exact ⟨rfl, cosv_injOn he hf (mul_left_cancel₀ h.pos.ne' (h₁.symm.trans h₃))⟩

/-- 正九角形の異なる頂点は異なる点。 -/
theorem IsFrame.injective (h : IsFrame P O r u) : Function.Injective P := by
  intro i j hij
  by_contra hne
  refine cosv_sq_ne_one (sub_ne_zero.2 hne) ?_
  have := h.height_vertex j i
  rw [hij, h.height_vertex, sub_self, cosv_values.1] at this
  rw [← mul_left_cancel₀ h.pos.ne' this, one_pow]

open Fin.CommRing in
/-- 直線 P_iP_j は u_s（2s = i + j，つまり s = 5(i + j)）に垂直で，i - s = ±e となる
e ∈ {1, 2, 3, 4} がある。 -/
theorem exists_dir {i j : Fin 9} (hij : i ≠ j) :
    ∃ s, ∃ e ∈ E, (i - s = e ∧ j - s = -e) ∨ (i - s = -e ∧ j - s = e) := by
  have hk : i - j ≠ 0 := sub_ne_zero.2 hij
  have h9 : (9 : Fin 9) = 0 := rfl
  have h : ∀ k : Fin 9, k ≠ 0 → 5 * k ∈ E ∨ -(5 * k) ∈ E := by decide
  rcases h _ hk with h | h
  · refine ⟨5 * (i + j), _, h, .inl ⟨?_, ?_⟩⟩
    · linear_combination -i * h9
    · linear_combination -j * h9
  · refine ⟨5 * (i + j), _, h, .inr ⟨?_, ?_⟩⟩
    · linear_combination -i * h9
    · linear_combination -j * h9

/-- 2 頂点を通る直線は，9 通りの方向 s と e = 1, 2, 3, 4 で表される直線。 -/
theorem IsFrame.mem_lines (h : IsFrame P O r u) {ℓ : AffineSubspace ℝ Plane} (hℓ : ℓ ∈ lines P) :
    ∃ s, ∃ e ∈ E, (ℓ : Set Plane) = axisLine O r u s e := by
  obtain ⟨i, j, hij, rfl⟩ := hℓ
  obtain ⟨s, e, he, hse⟩ := exists_dir hij
  refine ⟨s, e, he, ?_⟩
  have hcos : cosv (i - s) = cosv e ∧ cosv (j - s) = cosv e := by
    rcases hse with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, cosv_neg]
  have hi := h.height_vertex s i
  have hj := h.height_vertex s j
  rw [hcos.1] at hi
  rw [hcos.2] at hj
  have hu : u s 0 ≠ 0 ∨ u s 1 ≠ 0 := by
    by_contra! h0
    simpa [h0.1, h0.2] using h.dot_self s
  unfold height at hi hj
  rw [NyushiMath.line_eq_setOf_fin_two (c := -(u s 0 * O 0 + u s 1 * O 1 + r * cosv e)) hu
    (h.injective.ne hij) (by linear_combination hi) (by linear_combination hj)]
  ext X
  simp only [axisLine, height, Set.mem_ofPred_eq]
  constructor <;> intro hX <;> linear_combination hX

/-- 逆に，方向 s と e = 1, 2, 3, 4 で表される直線は，2 頂点 P_{s+e}，P_{s-e} を通る直線。 -/
theorem IsFrame.exists_lines (h : IsFrame P O r u) (s : Fin 9) {e : Fin 9} (he : e ∈ E) :
    ∃ ℓ ∈ lines P, (ℓ : Set Plane) = axisLine O r u s e := by
  have hne : s + e ≠ s - e := by
    have : ∀ e ∈ E, e ≠ -e := by decide
    rw [sub_eq_add_neg]
    exact fun h' ↦ this e he (add_left_cancel h')
  refine ⟨_, ⟨s + e, s - e, hne, rfl⟩, ?_⟩
  have hi := h.height_vertex s (s + e)
  have hj := h.height_vertex s (s - e)
  rw [add_sub_cancel_left] at hi
  rw [sub_sub_cancel_left, cosv_neg] at hj
  have hu : u s 0 ≠ 0 ∨ u s 1 ≠ 0 := by
    by_contra! h0
    simpa [h0.1, h0.2] using h.dot_self s
  unfold height at hi hj
  rw [NyushiMath.line_eq_setOf_fin_two (c := -(u s 0 * O 0 + u s 1 * O 1 + r * cosv e)) hu
    (h.injective.ne hne) (by linear_combination hi) (by linear_combination hj)]
  ext X
  simp only [axisLine, height, Set.mem_ofPred_eq]
  constructor <;> intro hX <;> linear_combination hX
/-- 方向 s の直線を `ℝ × ℝ` の座標で書いた方程式。 -/
theorem preimage_axisLine (s e : Fin 9) :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' axisLine O r u s e =
      {p | u s 0 * p.1 + u s 1 * p.2 = u s 0 * O 0 + u s 1 * O 1 + r * cosv e} := by
  ext p
  simp only [axisLine, height, Set.mem_preimage, Set.mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> intro h <;> linear_combination h

/-- 平行な 2 直線と，もう 1 本の直線は，何も囲まない：どの直線上にもない点からは，平行な 2 直線に沿って
3 本目の直線から遠ざかる向きに，どこまでも行ける。 -/
theorem IsFrame.enclosedBy_of_parallel (h : IsFrame P O r u) (s t e₁ e₂ e₃ : Fin 9) :
    enclosedBy (axisLine O r u s e₁ ∪ axisLine O r u s e₂ ∪ axisLine O r u t e₃) = ∅ := by
  refine closure_empty_iff _ |>.2 <| Set.eq_empty_of_forall_notMem fun p ⟨hp, hb⟩ ↦ ?_
  simp only [Set.mem_union, axisLine, Set.mem_ofPred_eq, not_or] at hp
  obtain ⟨⟨hp₁, hp₂⟩, hp₃⟩ := hp
  -- u_s に垂直な単位ベクトルのうち，3 本目の直線から遠ざかる向きのもの
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧
      0 ≤ (height O u t p - r * cosv e₃) * (σ * (u s 0 * u t 1 - u s 1 * u t 0)) := by
    rcases le_total 0 ((height O u t p - r * cosv e₃) * (u s 0 * u t 1 - u s 1 * u t 0)) with h | h
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set v : Plane := !₂[-σ * u s 1, σ * u s 0] with hv
  have hv0 : v ≠ 0 := by
    intro h0
    have h1 : -σ * u s 1 = 0 := congrArg (fun X : Plane ↦ X 0) h0
    have h2 : σ * u s 0 = 0 := congrArg (fun X : Plane ↦ X 1) h0
    have := h.dot_self s
    have : σ ^ 2 = 0 := by
      linear_combination -σ ^ 2 * this - σ * u s 1 * h1 + σ * u s 0 * h2
    rw [hσ] at this
    exact one_ne_zero this
  refine NyushiMath.not_isBounded_connectedComponentIn_of_add_smul hv0 (fun τ hτ ↦ ?_) hb
  have hs : height O u s (p + τ • v) = height O u s p := by
    simp only [height, hv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have ht : height O u t (p + τ • v) =
      height O u t p + τ * (σ * (u s 0 * u t 1 - u s 1 * u t 0)) := by
    simp only [height, hv, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  simp only [Set.mem_union, axisLine, Set.mem_ofPred_eq, not_or, hs, ht]
  refine ⟨⟨hp₁, hp₂⟩, fun h0 ↦ ?_⟩
  have hpos := pow_pos (abs_pos.2 (sub_ne_zero.2 hp₃)) 2
  rw [sq_abs, show (height O u t p - r * cosv e₃) ^ 2 =
    -(τ * ((height O u t p - r * cosv e₃) * (σ * (u s 0 * u t 1 - u s 1 * u t 0)))) by
      linear_combination (height O u t p - r * cosv e₃) * h0] at hpos
  linarith [mul_nonneg hτ hσt]

/-- どの 2 本も平行でない 3 直線で囲まれた部分は，3 交点 A，B，C を頂点とする三角形の内部の閉包。 -/
theorem IsFrame.enclosedBy_eq (h : IsFrame P O r u) {s₁ s₂ s₃ e₁ e₂ e₃ : Fin 9} (h₁₂ : s₁ ≠ s₂)
    (h₁₃ : s₁ ≠ s₃) (h₂₃ : s₂ ≠ s₃) {A B C : Plane}
    (hA₂ : A ∈ axisLine O r u s₂ e₂) (hA₃ : A ∈ axisLine O r u s₃ e₃)
    (hB₁ : B ∈ axisLine O r u s₁ e₁) (hB₃ : B ∈ axisLine O r u s₃ e₃)
    (hC₁ : C ∈ axisLine O r u s₁ e₁) (hC₂ : C ∈ axisLine O r u s₂ e₂) :
    enclosedBy (axisLine O r u s₁ e₁ ∪ axisLine O r u s₂ e₂ ∪ axisLine O r u s₃ e₃) =
      closure (interior (convexHull ℝ {A, B, C})) := by
  let φ : (ℝ × ℝ) ≃L[ℝ] Plane :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hφ : (φ : ℝ × ℝ → Plane) = fun p ↦ !₂[p.1, p.2] := rfl
  have hφ' (X : Plane) : φ (X 0, X 1) = X := by
    ext i; fin_cases i <;> rfl
  have hmem {X : Plane} {s e : Fin 9} (hX : X ∈ axisLine O r u s e) :
      u s 0 * X 0 + u s 1 * X 1 = u s 0 * O 0 + u s 1 * O 1 + r * cosv e := by
    have : (X 0, X 1) ∈ (φ : ℝ × ℝ → Plane) ⁻¹' axisLine O r u s e := by
      rw [Set.mem_preimage, hφ']; exact hX
    rwa [hφ, preimage_axisLine] at this
  have hc {s t : Fin 9} (hst : s ≠ t) : u s 0 * u t 1 ≠ u t 0 * u s 1 := fun h0 ↦
    h.cross_ne hst (by linear_combination h0)
  refine φ.surjective.preimage_injective ?_
  rw [enclosedBy, hφ, NyushiMath.preimage_toLp_fin_two_closure_enclosed,
    NyushiMath.enclosed_three_lines_eq_interior_convexHull (hc h₁₂) (hc h₁₃) (hc h₂₃)
      (by rw [Set.preimage_union, Set.preimage_union, preimage_axisLine, preimage_axisLine,
        preimage_axisLine])
      (A := (A 0, A 1)) (B := (B 0, B 1)) (C := (C 0, C 1))
      (hmem hA₂) (hmem hA₃) (hmem hB₁) (hmem hB₃) (hmem hC₁) (hmem hC₂), ← hφ]
  change _ = φ.toHomeomorph ⁻¹' _
  rw [φ.toHomeomorph.preimage_closure, φ.toHomeomorph.preimage_interior]
  congr 2
  rw [← φ.toHomeomorph.image_symm]
  change _ = (φ.symm : Plane →ₗ[ℝ] ℝ × ℝ) '' _
  rw [LinearMap.image_convexHull]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton]
  have (X : Plane) : (φ.symm : Plane →ₗ[ℝ] ℝ × ℝ) X = (X 0, X 1) := rfl
  simp only [this]

/-- どの 2 本も平行でない 3 直線について，3 本が 1 点で交わるときは何も囲まれず，そうでないときは
3 交点 A，B，C を頂点とする三角形ができる。 -/
theorem IsFrame.exists_vertices (h : IsFrame P O r u) {s₁ s₂ s₃ : Fin 9} (e₁ e₂ e₃ : Fin 9)
    (h₁₂ : s₁ ≠ s₂) (h₁₃ : s₁ ≠ s₃) (h₂₃ : s₂ ≠ s₃) :
    ∃ A B C, (A ∈ axisLine O r u s₂ e₂ ∧ A ∈ axisLine O r u s₃ e₃) ∧
      (B ∈ axisLine O r u s₁ e₁ ∧ B ∈ axisLine O r u s₃ e₃) ∧
      (C ∈ axisLine O r u s₁ e₁ ∧ C ∈ axisLine O r u s₂ e₂) ∧
      (A ∈ axisLine O r u s₁ e₁ →
        enclosedBy (axisLine O r u s₁ e₁ ∪ axisLine O r u s₂ e₂ ∪ axisLine O r u s₃ e₃) = ∅) ∧
      (A ∉ axisLine O r u s₁ e₁ → AffineIndependent ℝ ![A, B, C] ∧
        enclosedBy (axisLine O r u s₁ e₁ ∪ axisLine O r u s₂ e₂ ∪ axisLine O r u s₃ e₃) =
          convexHull ℝ {A, B, C}) := by
  obtain ⟨A, hA₂, hA₃⟩ := h.exists_inter h₂₃ e₂ e₃
  obtain ⟨B, hB₁, hB₃⟩ := h.exists_inter h₁₃ e₁ e₃
  obtain ⟨C, hC₁, hC₂⟩ := h.exists_inter h₁₂ e₁ e₂
  have heq := h.enclosedBy_eq h₁₂ h₁₃ h₂₃ hA₂ hA₃ hB₁ hB₃ hC₁ hC₂
  refine ⟨A, B, C, ⟨hA₂, hA₃⟩, ⟨hB₁, hB₃⟩, ⟨hC₁, hC₂⟩, fun hA₁ ↦ ?_, fun hA₁ ↦ ?_⟩
  · obtain rfl : A = B := h.eq_of_height_eq h₁₃ (hA₁.trans hB₁.symm) (hA₃.trans hB₃.symm)
    obtain rfl : A = C := h.eq_of_height_eq h₁₂ (hA₁.trans hC₁.symm) (hA₂.trans hC₂.symm)
    rw [heq]
    simp
  · have hp : height O u s₂ B - r * cosv e₂ ≠ 0 := fun h0 ↦ hA₁ (by
      rwa [h.eq_of_height_eq h₂₃ (hA₂.trans (sub_eq_zero.1 h0).symm) (hA₃.trans hB₃.symm)])
    have hq : height O u s₃ C - r * cosv e₃ ≠ 0 := fun h0 ↦ hA₁ (by
      rwa [h.eq_of_height_eq h₂₃ (hA₂.trans hC₂.symm) (hA₃.trans (sub_eq_zero.1 h0).symm)])
    have hind : AffineIndependent ℝ ![A, B, C] := by
      rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_two]
      intro h0
      refine mul_ne_zero hp hq ?_
      simp only [axisLine, height, Set.mem_ofPred_eq] at hA₂ hA₃ hB₃ hC₂ ⊢
      rw [← hA₂, ← hA₃]
      have hB : u s₃ 0 * (B 0 - A 0) + u s₃ 1 * (B 1 - A 1) = 0 := by
        linear_combination hB₃ - hA₃
      linear_combination (u s₂ 0 * u s₃ 1 - u s₂ 1 * u s₃ 0) * h0 +
        (u s₂ 0 * (C 0 - A 0) + u s₂ 1 * (C 1 - A 1)) * hB
    refine ⟨hind, ?_⟩
    have hint : (interior (convexHull ℝ {A, B, C})).Nonempty := by
      have := (interior_convexHull_nonempty_iff_affineSpan_eq_top (s := Set.range ![A, B, C])).2
        (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp))
      rwa [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union] at this
    rw [heq, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
    exact ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.closure_eq

/-- 一直線上にない 3 点 A，B，C を頂点とする三角形の，点 A は端点（三角形に含まれる線分の内部の点に
ならない点）。 -/
theorem mem_extremePoints_triangle {A B C : Plane} (h : AffineIndependent ℝ ![A, B, C]) :
    A ∈ (convexHull ℝ {A, B, C}).extremePoints ℝ := by
  by_contra hA
  -- 三角形は端点の凸包なので，A が端点でなければ A は線分 BC 上にある
  have hsub : (convexHull ℝ {A, B, C}).extremePoints ℝ ⊆ {B, C} := fun X hX ↦ by
    rcases extremePoints_convexHull_subset hX with rfl | h
    · exact absurd hX hA
    · exact h
  have hKM := closure_convexHull_extremePoints ((Set.toFinite _).isCompact_convexHull ℝ)
    (convex_convexHull ℝ {A, B, C})
  have hmem : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
  rw [← hKM] at hmem
  have hmem' := closure_mono (convexHull_mono hsub) hmem
  rw [((Set.toFinite _).isCompact_convexHull ℝ).isClosed.closure_eq, convexHull_pair,
    mem_segment_iff_wbtw] at hmem'
  refine affineIndependent_iff_not_collinear_set.1 h ?_
  rw [Set.insert_comm]
  exact hmem'.collinear

/-- 三角形の端点は 3 頂点。 -/
theorem extremePoints_triangle {A B C : Plane} (h : AffineIndependent ℝ ![A, B, C]) :
    (convexHull ℝ {A, B, C}).extremePoints ℝ = {A, B, C} := by
  refine extremePoints_convexHull_subset.antisymm ?_
  have hc := affineIndependent_iff_not_collinear_set.1 h
  rintro X (rfl | rfl | rfl)
  · exact mem_extremePoints_triangle h
  · have := mem_extremePoints_triangle (A := X) (B := A) (C := C)
      (affineIndependent_iff_not_collinear_set.2 (by rwa [Set.insert_comm]))
    rwa [Set.insert_comm] at this
  · have := mem_extremePoints_triangle (A := X) (B := A) (C := B)
      (affineIndependent_iff_not_collinear_set.2 (by rwa [Set.insert_comm, Set.pair_comm]))
    rwa [Set.insert_comm, Set.pair_comm] at this

/-- 2 つの三角形が図形として一致すれば，3 頂点も（順序を除いて）一致する。 -/
theorem vertices_eq {A B C A' B' C' : Plane} (h : AffineIndependent ℝ ![A, B, C])
    (h' : AffineIndependent ℝ ![A', B', C'])
    (heq : convexHull ℝ {A, B, C} = convexHull ℝ {A', B', C'}) :
    ({A, B, C} : Set Plane) = {A', B', C'} := by
  rw [← extremePoints_triangle h, heq, extremePoints_triangle h']

/-- 3 辺の長さが等しく正である 3 点は一直線上にない。 -/
theorem affineIndependent_of_equilateral {A B C : Plane} (h₀ : 0 < dist A B)
    (h₁ : dist A B = dist B C) (h₂ : dist B C = dist C A) : AffineIndependent ℝ ![A, B, C] := by
  refine affineIndependent_iff_not_collinear_set.2 fun hc ↦ ?_
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
  · have := h.dist_add_dist; rw [dist_comm A C] at this; linarith
  · have := h.dist_add_dist; rw [dist_comm B A] at this; linarith
  · have := h.dist_add_dist; rw [dist_comm C B] at this; linarith

/-- u_s に垂直なベクトル D について，|D|² sin²(2π(s - t)/9) = (D・u_t)²。 -/
theorem IsFrame.dist_sq_mul (h : IsFrame P O r u) {s t e : Fin 9} {X Y : Plane}
    (hX : X ∈ axisLine O r u s e) (hY : Y ∈ axisLine O r u s e) :
    dist X Y ^ 2 * (1 - cosv (s - t) ^ 2) = (height O u t X - height O u t Y) ^ 2 := by
  have hD : u s 0 * (X 0 - Y 0) + u s 1 * (X 1 - Y 1) = 0 := by
    have := hX.trans hY.symm
    unfold height at this
    linear_combination this
  have hs := h.dot_self s
  have ht := h.dot_self t
  rw [NyushiMath.dist_sq_eq_fin_two, ← h.dot]
  simp only [height]
  rw [show u t 0 * (X 0 - O 0) + u t 1 * (X 1 - O 1) - (u t 0 * (Y 0 - O 0) + u t 1 * (Y 1 - O 1)) =
      ((X 0 - Y 0) * u s 1 - (X 1 - Y 1) * u s 0) * (u t 0 * u s 1 - u t 1 * u s 0) by
        linear_combination (u s 0 * u t 0 + u s 1 * u t 1) * hD -
          ((X 0 - Y 0) * u t 0 + (X 1 - Y 1) * u t 1) * hs,
    show (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = ((X 0 - Y 0) * u s 1 - (X 1 - Y 1) * u s 0) ^ 2 by
        linear_combination (u s 0 * (X 0 - Y 0) + u s 1 * (X 1 - Y 1)) * hD -
          ((X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2) * hs,
    show 1 - (u s 0 * u t 0 + u s 1 * u t 1) ^ 2 = (u t 0 * u s 1 - u t 1 * u s 0) ^ 2 by
        linear_combination -(u t 0 ^ 2 + u t 1 ^ 2) * hs - ht]
  ring

/-- 正三角形の 2 辺がそれぞれ u_s，u_t に垂直ならば，cos²(2π(s - t)/9) = 1/4，つまり
s - t = 3 または 6（mod 9）：辺 XY，XZ の長さを d とすると XY→・XZ→ = d²/2 で，これは
±d² cos(2π(s - t)/9) に等しい。 -/
theorem IsFrame.dir_of_equilateral (h : IsFrame P O r u) {s t e f : Fin 9} {X Y Z : Plane}
    (hY : X ∈ axisLine O r u s e ∧ Y ∈ axisLine O r u s e)
    (hZ : X ∈ axisLine O r u t f ∧ Z ∈ axisLine O r u t f) (h₀ : 0 < dist X Y)
    (h₁ : dist X Y = dist X Z) (h₂ : dist X Y = dist Y Z) : s - t = 3 ∨ s - t = 6 := by
  refine eq_of_cosv_sq ?_
  have hs := h.dot_self s
  have ht := h.dot_self t
  have hD : u s 0 * (Y 0 - X 0) + u s 1 * (Y 1 - X 1) = 0 := by
    have := hY.2.trans hY.1.symm
    unfold height at this
    linear_combination this
  have hF : u t 0 * (Z 0 - X 0) + u t 1 * (Z 1 - X 1) = 0 := by
    have := hZ.2.trans hZ.1.symm
    unfold height at this
    linear_combination this
  have d₁ := NyushiMath.dist_sq_eq_fin_two X Y
  have d₂ := NyushiMath.dist_sq_eq_fin_two X Z
  have d₃ := NyushiMath.dist_sq_eq_fin_two Y Z
  rw [← h₁] at d₂
  rw [← h₂] at d₃
  -- XY→ = β J u_s，XZ→ = γ J u_t（J は 90° 回転）
  obtain ⟨β, hβ⟩ : ∃ β, β = u s 0 * (Y 1 - X 1) - u s 1 * (Y 0 - X 0) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = u t 0 * (Z 1 - X 1) - u t 1 * (Z 0 - X 0) := ⟨_, rfl⟩
  have hY0 : Y 0 - X 0 = -β * u s 1 := by
    rw [hβ]; linear_combination u s 0 * hD - (Y 0 - X 0) * hs
  have hY1 : Y 1 - X 1 = β * u s 0 := by
    rw [hβ]; linear_combination u s 1 * hD - (Y 1 - X 1) * hs
  have hZ0 : Z 0 - X 0 = -γ * u t 1 := by
    rw [hγ]; linear_combination u t 0 * hF - (Z 0 - X 0) * ht
  have hZ1 : Z 1 - X 1 = γ * u t 0 := by
    rw [hγ]; linear_combination u t 1 * hF - (Z 1 - X 1) * ht
  have hβ2 : β ^ 2 = dist X Y ^ 2 := by
    rw [d₁, show X 0 - Y 0 = β * u s 1 by linear_combination -hY0,
      show X 1 - Y 1 = -β * u s 0 by linear_combination -hY1]
    linear_combination -β ^ 2 * hs
  have hγ2 : γ ^ 2 = dist X Y ^ 2 := by
    rw [d₂, show X 0 - Z 0 = γ * u t 1 by linear_combination -hZ0,
      show X 1 - Z 1 = -γ * u t 0 by linear_combination -hZ1]
    linear_combination -γ ^ 2 * ht
  have hin : 2 * (β * γ * cosv (s - t)) = dist X Y ^ 2 := by
    rw [show Y 0 - Z 0 = -β * u s 1 + γ * u t 1 by linear_combination hY0 - hZ0,
      show Y 1 - Z 1 = β * u s 0 - γ * u t 0 by linear_combination hY1 - hZ1] at d₃
    rw [← h.dot]
    linear_combination hβ2 + hγ2 + d₃ + β ^ 2 * hs + γ ^ 2 * ht
  have hd : dist X Y ^ 2 * dist X Y ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ hd ?_
  linear_combination (1 / 4) * (2 * (β * γ * cosv (s - t)) + dist X Y ^ 2) * hin -
    cosv (s - t) ^ 2 * (γ ^ 2 * hβ2 + dist X Y ^ 2 * hγ2)

/-- 120° ずつ離れた 3 方向では u_s + u_{s+3} + u_{s+6} = 0 なので，点 X の 3 方向の座標の和は 0。 -/
theorem IsFrame.height_add (h : IsFrame P O r u) (s : Fin 9) (X : Plane) :
    height O u s X + height O u (s + 3) X + height O u (s + 6) X = 0 := by
  have c6 : cosv 6 = -1 / 2 := cosv_values'.2.1.trans cosv_values.2.1
  have h₁ := h.dot (s + 3) s
  have h₂ := h.dot (s + 6) s
  have h₃ := h.dot (s + 6) (s + 3)
  rw [add_sub_cancel_left, cosv_values.2.1] at h₁
  rw [add_sub_cancel_left, c6] at h₂
  rw [add_sub_add_left_eq_sub, show (6 : Fin 9) - 3 = 3 from rfl, cosv_values.2.1] at h₃
  have hsq : (u s 0 + u (s + 3) 0 + u (s + 6) 0) ^ 2 +
      (u s 1 + u (s + 3) 1 + u (s + 6) 1) ^ 2 = 0 := by
    linear_combination h.dot_self s + h.dot_self (s + 3) + h.dot_self (s + 6) + 2 * h₁ + 2 * h₂ +
      2 * h₃
  have h0 : u s 0 + u (s + 3) 0 + u (s + 6) 0 = 0 := by nlinarith
  have h1 : u s 1 + u (s + 3) 1 + u (s + 6) 1 = 0 := by nlinarith
  unfold height
  linear_combination (X 0 - O 0) * h0 + (X 1 - O 1) * h1

/-- 120° ずつ離れた 3 方向の 3 直線が 1 点で交わるのは，cos(2πe₁/9) + cos(2πe₂/9) + cos(2πe₃/9) = 0
のとき。 -/
theorem IsFrame.concurrent_iff (h : IsFrame P O r u) {s e₁ e₂ e₃ : Fin 9} {A : Plane}
    (hA₂ : A ∈ axisLine O r u (s + 3) e₂) (hA₃ : A ∈ axisLine O r u (s + 6) e₃) :
    A ∈ axisLine O r u s e₁ ↔ cosv e₁ + cosv e₂ + cosv e₃ = 0 := by
  have hsum := h.height_add s A
  simp only [axisLine, Set.mem_ofPred_eq] at hA₂ hA₃ ⊢
  rw [hA₂, hA₃] at hsum
  constructor
  · intro hA
    rw [hA] at hsum
    exact (mul_eq_zero.1 (by linear_combination hsum : r * (cosv e₁ + cosv e₂ + cosv e₃) = 0))
      |>.resolve_left h.pos.ne'
  · intro h0
    linear_combination hsum - r * h0

/-- 3 本が 1 点で交わる (e₁, e₂, e₃)：1, 2, 4 の並べ替えの 6 通り。 -/
def concurrent : Finset (Fin 9 × Fin 9 × Fin 9) :=
  {(1, 2, 4), (1, 4, 2), (2, 1, 4), (2, 4, 1), (4, 1, 2), (4, 2, 1)}

/-- cos(2πe₁/9) + cos(2πe₂/9) + cos(2πe₃/9) = 0（eᵢ = 1, 2, 3, 4）となるのは，(e₁, e₂, e₃) が
1, 2, 4 の並べ替えのとき（cos 40° + cos 80° + cos 160° = 0）だけ。 -/
theorem cosv_add_eq_zero_iff {e₁ e₂ e₃ : Fin 9} (h₁ : e₁ ∈ E) (h₂ : e₂ ∈ E) (h₃ : e₃ ∈ E) :
    cosv e₁ + cosv e₂ + cosv e₃ = 0 ↔ (e₁, e₂, e₃) ∈ concurrent := by
  obtain ⟨-, c3, c4, ⟨c1, c1'⟩, c2, c2'⟩ := cosv_values
  simp only [E, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl | rfl <;>
    first
    | exact iff_of_true (by linarith) (by decide)
    | exact iff_of_false (fun h ↦ by linarith) (by decide)

/-- 正三角形を表す (s, e₁, e₂, e₃)：3 直線の方向は s, s + 3, s + 6（s = 0, 1, 2）で，
(e₁, e₂, e₃) は 3 本が 1 点で交わらない組。 -/
def index : Finset (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  {0, 1, 2} ×ˢ ((E ×ˢ E ×ˢ E) \ concurrent)

/-- 正三角形の個数は 3 × (4³ - 6) = 174。 -/
theorem card_index : index.card = 174 := by
  rw [index, Finset.card_product, Finset.card_sdiff_of_subset (by decide), Finset.card_product,
    Finset.card_product]
  rfl

/-- 方向 s, s + 3, s + 6 の 3 直線で囲まれた部分。 -/
def tri (O : Plane) (r : ℝ) (u : Fin 9 → Plane) (p : Fin 9 × Fin 9 × Fin 9 × Fin 9) : Set Plane :=
  enclosedBy (axisLine O r u p.1 p.2.1 ∪ axisLine O r u (p.1 + 3) p.2.2.1 ∪
    axisLine O r u (p.1 + 6) p.2.2.2)

/-- 方向 s, s + 3, s + 6 の 3 直線が 1 点で交わらなければ，囲まれた部分は正三角形 ABC。 -/
theorem IsFrame.tri_spec (h : IsFrame P O r u) {s e₁ e₂ e₃ : Fin 9}
    (hp : (s, e₁, e₂, e₃) ∈ index) :
    ∃ A B C, (A ∈ axisLine O r u (s + 3) e₂ ∧ A ∈ axisLine O r u (s + 6) e₃) ∧
      (B ∈ axisLine O r u s e₁ ∧ B ∈ axisLine O r u (s + 6) e₃) ∧
      (C ∈ axisLine O r u s e₁ ∧ C ∈ axisLine O r u (s + 3) e₂) ∧
      AffineIndependent ℝ ![A, B, C] ∧ tri O r u (s, e₁, e₂, e₃) = convexHull ℝ {A, B, C} ∧
      0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C A := by
  simp only [index, Finset.mem_product, Finset.mem_sdiff] at hp
  obtain ⟨-, ⟨he₁, he₂, he₃⟩, hbad⟩ := hp
  have h36 : s + 3 ≠ s + 6 := fun h' ↦ absurd (add_left_cancel h') (by decide)
  have h03 : s ≠ s + 3 := fun h' ↦ absurd (left_eq_add.1 h') (by decide)
  have h06 : s ≠ s + 6 := fun h' ↦ absurd (left_eq_add.1 h') (by decide)
  obtain ⟨A, B, C, ⟨hA₂, hA₃⟩, ⟨hB₁, hB₃⟩, ⟨hC₁, hC₂⟩, -, htri⟩ :=
    h.exists_vertices e₁ e₂ e₃ h03 h06 h36
  obtain ⟨hind, heq⟩ := htri fun hA₁ ↦
    hbad ((cosv_add_eq_zero_iff he₁ he₂ he₃).1 ((h.concurrent_iff hA₂ hA₃).1 hA₁))
  have hinj := hind.injective
  have hAB : A ≠ B := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
  -- 各辺の長さの 2 乗は (4/3){r(cos(2πe₁/9) + cos(2πe₂/9) + cos(2πe₃/9))}²
  have c6 : cosv 6 = -1 / 2 := cosv_values'.2.1.trans cosv_values.2.1
  have c3 := cosv_values.2.1
  have a₁ := h.height_add s A
  have b₁ := h.height_add s B
  have c₁ := h.height_add s C
  have dAB := h.dist_sq_mul (t := s) hA₃ hB₃
  have dBC := h.dist_sq_mul (t := s + 3) hB₁ hC₁
  have dCA := h.dist_sq_mul (t := s) hC₂ hA₂
  rw [add_sub_cancel_left, c6] at dAB
  rw [sub_add_cancel_left, cosv_neg, c3] at dBC
  rw [add_sub_cancel_left, c3] at dCA
  simp only [axisLine, Set.mem_ofPred_eq] at hA₂ hA₃ hB₁ hB₃ hC₁ hC₂
  rw [hA₂, hA₃] at a₁
  rw [hB₁, hB₃] at b₁
  rw [hC₁, hC₂] at c₁
  rw [hB₁, show height O u s A = -r * cosv e₂ - r * cosv e₃ by linear_combination a₁] at dAB
  rw [hC₂, show height O u (s + 3) B = -r * cosv e₁ - r * cosv e₃ by linear_combination b₁] at dBC
  rw [hC₁, show height O u s A = -r * cosv e₂ - r * cosv e₃ by linear_combination a₁] at dCA
  refine ⟨A, B, C, ⟨hA₂, hA₃⟩, ⟨hB₁, hB₃⟩, ⟨hC₁, hC₂⟩, hind, heq, dist_pos.2 hAB, ?_, ?_⟩
  · exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
      (by linear_combination (4 / 3) * (dAB - dBC))
  · exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
      (by linear_combination (4 / 3) * (dBC - dCA))

/-- 方向 s, s + 3, s + 6 の 3 直線が何かを囲むなら，3 本は 1 点で交わらない。 -/
theorem IsFrame.mem_index_of_nonempty (h : IsFrame P O r u) {s e₁ e₂ e₃ : Fin 9}
    (hs : s ∈ ({0, 1, 2} : Finset (Fin 9))) (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E) (he₃ : e₃ ∈ E)
    (hne : (tri O r u (s, e₁, e₂, e₃)).Nonempty) : (s, e₁, e₂, e₃) ∈ index := by
  simp only [index, Finset.mem_product, Finset.mem_sdiff]
  refine ⟨hs, ⟨he₁, he₂, he₃⟩, fun hbad ↦ ?_⟩
  have h36 : s + 3 ≠ s + 6 := fun h' ↦ absurd (add_left_cancel h') (by decide)
  have h03 : s ≠ s + 3 := fun h' ↦ absurd (left_eq_add.1 h') (by decide)
  have h06 : s ≠ s + 6 := fun h' ↦ absurd (left_eq_add.1 h') (by decide)
  obtain ⟨A, B, C, ⟨hA₂, hA₃⟩, -, -, hemp, -⟩ := h.exists_vertices e₁ e₂ e₃ h03 h06 h36
  exact hne.ne_empty
    (hemp ((h.concurrent_iff hA₂ hA₃).2 ((cosv_add_eq_zero_iff he₁ he₂ he₃).2 hbad)))

/-- 異なる組からは異なる正三角形ができる：正三角形の頂点から，3 辺を含む直線の組が決まる。 -/
theorem IsFrame.tri_injOn (h : IsFrame P O r u) : Set.InjOn (tri O r u) index := by
  rintro ⟨s, e₁, e₂, e₃⟩ hp ⟨t, f₁, f₂, f₃⟩ hq heq
  obtain ⟨A, B, C, ⟨hA₂, hA₃⟩, ⟨hB₁, hB₃⟩, ⟨hC₁, hC₂⟩, hind, hT, -⟩ := h.tri_spec hp
  obtain ⟨A', B', C', ⟨hA₂', hA₃'⟩, ⟨hB₁', hB₃'⟩, ⟨hC₁', hC₂'⟩, hind', hT', -⟩ := h.tri_spec hq
  have hV := vertices_eq hind hind' (by rw [← hT, heq, hT'])
  have hinj := hind'.injective
  have hAB : A' ≠ B' := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have hAC : A' ≠ C' := hinj.ne (show (0 : Fin 3) ≠ 2 by decide)
  have hBC : B' ≠ C' := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
  rw [Finset.mem_coe] at hp hq
  simp only [index, Finset.mem_product, Finset.mem_sdiff] at hp hq
  obtain ⟨hs, ⟨he₁, he₂, he₃⟩, -⟩ := hp
  obtain ⟨ht, ⟨hf₁, hf₂, hf₃⟩, -⟩ := hq
  -- 3 頂点 A，B，C のうち 2 点を通る直線は，3 辺を含む直線のどれか
  have key {X Y : Plane} (hX : X ∈ ({A', B', C'} : Set Plane)) (hY : Y ∈ ({A', B', C'} : Set Plane))
      (hXY : X ≠ Y) {t f : Fin 9} (hf : f ∈ E) (hXt : X ∈ axisLine O r u t f)
      (hYt : Y ∈ axisLine O r u t f) :
      (s = t ∧ e₁ = f) ∨ (s + 3 = t ∧ e₂ = f) ∨ (s + 6 = t ∧ e₃ = f) := by
    rw [← hV] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hXY
      | exact .inl (h.axisLine_unique he₁ hf hXY (by assumption) (by assumption) hXt hYt)
      | exact .inr (.inl (h.axisLine_unique he₂ hf hXY (by assumption) (by assumption) hXt hYt))
      | exact .inr (.inr (h.axisLine_unique he₃ hf hXY (by assumption) (by assumption) hXt hYt))
  have k₁ := key (by simp) (by simp) hBC hf₁ hB₁' hC₁'
  have k₂ := key (by simp) (by simp) hAC hf₂ hA₂' hC₂'
  have k₃ := key (by simp) (by simp) hAB hf₃ hA₃' hB₃'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  have hst : s = t := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> first | rfl | simp at k₁
  subst hst
  have n₃ : (3 : Fin 9) ≠ 0 := by decide
  have n₆ : (6 : Fin 9) ≠ 0 := by decide
  have n₃₆ : (3 : Fin 9) ≠ 6 := by decide
  simp only [left_eq_add, add_eq_left, add_right_inj, n₃, n₆, n₃₆, n₃₆.symm, true_and, false_and,
    or_false, false_or] at k₁ k₂ k₃
  rw [k₁, k₂, k₃]

/-- 方向が 120° ずつ離れた 3 直線の組は，方向 s, s + 3, s + 6 の s を 0, 1, 2 のどれかにとれる。 -/
theorem exists_tri_eq (s : Fin 9) {e₁ e₂ e₃ : Fin 9} (h₁ : e₁ ∈ E) (h₂ : e₂ ∈ E) (h₃ : e₃ ∈ E) :
    ∃ t ∈ ({0, 1, 2} : Finset (Fin 9)), ∃ f₁ ∈ E, ∃ f₂ ∈ E, ∃ f₃ ∈ E,
      enclosedBy (axisLine O r u s e₁ ∪ axisLine O r u (s + 3) e₂ ∪ axisLine O r u (s + 6) e₃) =
        tri O r u (t, f₁, f₂, f₃) := by
  have hs : ∃ t ∈ ({0, 1, 2} : Finset (Fin 9)), s = t ∨ (s = t + 3 ∧ s + 3 = t + 6 ∧ s + 6 = t) ∨
      (s = t + 6 ∧ s + 3 = t ∧ s + 6 = t + 3) := by
    revert s; decide
  obtain ⟨t, ht, rfl | ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ := hs
  · exact ⟨s, ht, e₁, h₁, e₂, h₂, e₃, h₃, rfl⟩
  · refine ⟨t, ht, e₃, h₃, e₁, h₁, e₂, h₂, ?_⟩
    rw [b, c, a, tri, Set.union_comm _ (axisLine O r u t e₃), ← Set.union_assoc]
  · refine ⟨t, ht, e₂, h₂, e₃, h₃, e₁, h₁, ?_⟩
    rw [b, c, a, tri, Set.union_assoc, Set.union_comm]

/-- 3 直線で囲まれてできる正三角形は，方向 s, s + 3, s + 6 の 3 直線で囲まれた正三角形。 -/
theorem IsFrame.equilateralTriangles_eq (h : IsFrame P O r u) :
    equilateralTriangles P = tri O r u '' index := by
  ext T
  constructor
  · rintro ⟨⟨A₀, B₀, C₀, h₀, h₁, h₂, hT₀⟩, ℓ₁, hℓ₁, ℓ₂, hℓ₂, ℓ₃, hℓ₃, -, -, -, hT⟩
    have hne : T.Nonempty := by rw [hT₀]; exact ⟨A₀, subset_convexHull ℝ _ (by simp)⟩
    obtain ⟨s₁, e₁, he₁, hs₁⟩ := h.mem_lines hℓ₁
    obtain ⟨s₂, e₂, he₂, hs₂⟩ := h.mem_lines hℓ₂
    obtain ⟨s₃, e₃, he₃, hs₃⟩ := h.mem_lines hℓ₃
    change T = enclosedBy (ℓ₁ ∪ ℓ₂ ∪ ℓ₃ : Set Plane) at hT
    rw [hs₁, hs₂, hs₃] at hT
    -- 3 直線のどの 2 本も平行でない
    have h₁₂ : s₁ ≠ s₂ := by
      rintro rfl
      exact hne.ne_empty (hT.trans (h.enclosedBy_of_parallel _ _ _ _ _))
    have h₁₃ : s₁ ≠ s₃ := by
      rintro rfl
      rw [Set.union_right_comm] at hT
      exact hne.ne_empty (hT.trans (h.enclosedBy_of_parallel _ _ _ _ _))
    have h₂₃ : s₂ ≠ s₃ := by
      rintro rfl
      rw [Set.union_assoc, Set.union_comm] at hT
      exact hne.ne_empty (hT.trans (h.enclosedBy_of_parallel _ _ _ _ _))
    obtain ⟨A, B, C, ⟨hA₂, hA₃⟩, ⟨hB₁, hB₃⟩, ⟨hC₁, hC₂⟩, hemp, htri⟩ :=
      h.exists_vertices e₁ e₂ e₃ h₁₂ h₁₃ h₂₃
    obtain ⟨hind, heq⟩ := htri fun hA₁ ↦ hne.ne_empty (hT.trans (hemp hA₁))
    -- 3 交点 A，B，C は正三角形の 3 頂点なので，どの 2 点の距離も等しい
    have hV := vertices_eq hind (affineIndependent_of_equilateral h₀ h₁ h₂)
      (by rw [← heq, ← hT, hT₀])
    have hd {X Y : Plane} (hX : X ∈ ({A, B, C} : Set Plane)) (hY : Y ∈ ({A, B, C} : Set Plane))
        (hXY : X ≠ Y) : dist X Y = dist A₀ B₀ := by
      rw [hV] at hX hY
      rcases hX with hX | hX | hX <;> rcases hY with hY | hY | hY <;>
        first
        | exact absurd (hX.trans hY.symm) hXY
        | exact (congrArg₂ dist hX hY).trans
            (by linarith [dist_comm A₀ B₀, dist_comm B₀ C₀, dist_comm C₀ A₀])
    have hinj := hind.injective
    have hAB : A ≠ B := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
    have hAC : A ≠ C := hinj.ne (show (0 : Fin 3) ≠ 2 by decide)
    have hBC : B ≠ C := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
    have dAB := hd (by simp) (by simp) hAB
    have dAC := hd (by simp) (by simp) hAC
    have dBC := hd (by simp) (by simp) hBC
    have dir₂ := h.dir_of_equilateral (X := C) (Y := A) (Z := B) ⟨hC₂, hA₂⟩ ⟨hC₁, hB₁⟩
      (dist_pos.2 hAC.symm) (by rw [dist_comm C A, dAC, dist_comm C B, dBC])
      (by rw [dist_comm C A, dAC, dAB])
    have dir₃ := h.dir_of_equilateral (X := B) (Y := A) (Z := C) ⟨hB₃, hA₃⟩ ⟨hB₁, hC₁⟩
      (dist_pos.2 hAB.symm) (by rw [dist_comm B A, dAB, dBC]) (by rw [dist_comm B A, dAB, dAC])
    simp only [sub_eq_iff_eq_add'] at dir₂ dir₃
    -- 3 直線の方向は s₁, s₁ + 3, s₁ + 6
    obtain ⟨t, ht, f₁, hf₁, f₂, hf₂, f₃, hf₃, htri⟩ : ∃ t ∈ ({0, 1, 2} : Finset (Fin 9)),
        ∃ f₁ ∈ E, ∃ f₂ ∈ E, ∃ f₃ ∈ E, T = tri O r u (t, f₁, f₂, f₃) := by
      rcases dir₂ with rfl | rfl <;> rcases dir₃ with rfl | rfl
      · exact absurd rfl h₂₃
      · rw [hT]; exact exists_tri_eq s₁ he₁ he₂ he₃
      · rw [hT, Set.union_right_comm]; exact exists_tri_eq s₁ he₁ he₃ he₂
      · exact absurd rfl h₂₃
    exact ⟨_, h.mem_index_of_nonempty ht hf₁ hf₂ hf₃ (htri ▸ hne), htri.symm⟩
  · rintro ⟨⟨s, e₁, e₂, e₃⟩, hp, rfl⟩
    obtain ⟨A, B, C, ⟨hA₂, hA₃⟩, ⟨hB₁, hB₃⟩, ⟨hC₁, hC₂⟩, hind, hT, h₀, h₁, h₂⟩ := h.tri_spec hp
    refine ⟨⟨A, B, C, h₀, h₁, h₂, hT⟩, ?_⟩
    rw [Finset.mem_coe, index, Finset.mem_product, Finset.mem_sdiff, Finset.mem_product,
      Finset.mem_product] at hp
    obtain ⟨-, ⟨he₁, he₂, he₃⟩, -⟩ := hp
    obtain ⟨ℓ₁, hℓ₁, hs₁⟩ := h.exists_lines s he₁
    obtain ⟨ℓ₂, hℓ₂, hs₂⟩ := h.exists_lines (s + 3) he₂
    obtain ⟨ℓ₃, hℓ₃, hs₃⟩ := h.exists_lines (s + 6) he₃
    -- 3 直線のうち 2 本が一致すると，一直線上にないはずの 3 交点のうち 2 点が一致する
    have hinj := hind.injective
    have hAB : A ≠ B := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
    have hAC : A ≠ C := hinj.ne (show (0 : Fin 3) ≠ 2 by decide)
    have hBC : B ≠ C := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
    refine ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, ℓ₃, hℓ₃, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hB₂ : B ∈ axisLine O r u (s + 3) e₂ := by rwa [← hs₂, hs₁]
      have := (h.axisLine_unique he₁ he₂ hBC hB₁ hC₁ hB₂ hC₂).1
      exact absurd (left_eq_add.1 this) (by decide)
    · rintro rfl
      have hC₃ : C ∈ axisLine O r u (s + 6) e₃ := by rwa [← hs₃, hs₂]
      have := (h.axisLine_unique he₂ he₃ hAC hA₂ hC₂ hA₃ hC₃).1
      exact absurd (add_left_cancel this) (by decide)
    · rintro rfl
      have hA₁ : A ∈ axisLine O r u s e₁ := by rwa [← hs₁, hs₃]
      have := (h.axisLine_unique he₁ he₃ hAB hA₁ hB₁ hA₃ hB₃).1
      exact absurd (left_eq_add.1 this) (by decide)
    · change _ = enclosedBy (ℓ₁ ∪ ℓ₂ ∪ ℓ₃ : Set Plane)
      rw [hs₁, hs₂, hs₃]
      rfl

end Frame

/-- (4) (エ) 正三角形の総数は 174。 -/
theorem part4 {P : Fin 9 → Plane} (hP : IsRegularNonagon P) :
    (equilateralTriangles P).encard = 174 := by
  obtain ⟨O, r, u, h⟩ := exists_isFrame hP
  rw [h.equilateralTriangles_eq, h.tri_injOn.encard_image, Set.encard_coe_eq_coe_finsetCard,
    card_index]
  rfl

/-! ### 別解 -/

namespace Alt.DoubleRoot

/-- x = p が x⁴ - 2ax + 1 = 0（a > 0）の解のとき，左辺を x - p で割った商の 3 次式
x³ + px² + p²x + p³ - 2a は 0 になる x をもつ（x = -p で負，x = 1/p³ で正）。 -/
theorem exists_cubic_root {a p : ℝ} (ha : 0 < a) (hp : p ^ 4 - 2 * a * p + 1 = 0) :
    ∃ q, q ^ 3 + p * q ^ 2 + p ^ 2 * q + p ^ 3 - 2 * a = 0 := by
  have hp0 : 0 < p := by
    have : 0 < 2 * a * p := by linarith [show 0 ≤ p ^ 4 by positivity]
    exact pos_of_mul_pos_right this (by positivity)
  have hq : p ^ 3 - 2 * a = -(1 / p) := by
    field_simp
    linear_combination hp
  have h := intermediate_value_Icc (f := fun x ↦ x ^ 3 + p * x ^ 2 + p ^ 2 * x + p ^ 3 - 2 * a)
    (show -p ≤ 1 / p ^ 3 by linarith [show 0 < 1 / p ^ 3 by positivity]) (by fun_prop)
  obtain ⟨q, -, hq⟩ := h (show (0 : ℝ) ∈ _ from ⟨by ring_nf; linarith, by
    have : (1 / p ^ 3) ^ 3 + p * (1 / p ^ 3) ^ 2 + p ^ 2 * (1 / p ^ 3) + p ^ 3 - 2 * a =
        (1 / p ^ 3) ^ 3 + p * (1 / p ^ 3) ^ 2 := by
      rw [add_sub_assoc, hq]
      field_simp
      ring
    rw [this]
    positivity⟩)
  exact ⟨q, hq⟩

/-- (1) 別解（因数分解と重解）：x⁴ - 2ax + 1 = 0 の実数解が p だけのとき，x - p で割った商の 3 次式も
実数解をもつから，それも p で，p は重解になる。 -/
theorem part1 {a : ℝ} (ha : 0 < a) :
    (circle a ∩ cubic).encard = 2 ↔ a = 2 / 3 ^ (3 / 4 : ℝ) := by
  rw [encard_inter_eq, show (2 : ℕ∞) = 1 + 1 by norm_num,
    (ENat.add_left_injective_of_ne_top ENat.one_ne_top).eq_iff, Set.encard_eq_one]
  constructor
  · rintro ⟨p, hp⟩
    have hroot (x : ℝ) : x ^ 4 - 2 * a * x + 1 = 0 ↔ x = p := Set.ext_iff.1 hp x
    have hp0 := (hroot p).2 rfl
    obtain ⟨q, hq⟩ := exists_cubic_root ha hp0
    obtain rfl : q = p := (hroot q).1 (by linear_combination (q - p) * hq + hp0)
    -- 重解なので 4q³ = 2a，これと q⁴ - 2aq + 1 = 0 から 3q⁴ = 1
    have ha' : a = 2 * q ^ 3 := by linear_combination -hq / 2
    have hq0 : 0 < q := (Odd.pow_pos_iff (by decide : Odd 3)).1 (by linarith)
    rw [ha']
    exact (three_mul_pow_four_eq_one_iff hq0).1 (by rw [ha'] at hp0; linear_combination -hp0)
  · intro h
    obtain ⟨c, hc, rfl⟩ := exists_eq_two_mul_cube ha
    have hc4 := (three_mul_pow_four_eq_one_iff hc).2 h
    refine ⟨c, Set.ext fun x ↦ ?_⟩
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      show x ^ 4 - 2 * (2 * c ^ 3) * x + 1 = (x - c) ^ 2 * ((x + c) ^ 2 + 2 * c ^ 2) by
        linear_combination -hc4,
      mul_eq_zero, or_iff_left (by positivity), pow_eq_zero_iff two_ne_zero, sub_eq_zero]

end Alt.DoubleRoot

namespace Alt.ParticularSolution

/-- bₙ = aₙ + n²/2 とおくと bₙ₊₁ - 2bₙ + bₙ₋₁ = 0 なので，{bₙ} は等差数列。 -/
theorem add_sq_eq {a : ℕ → ℝ} (ha : IsSeq a) :
    ∃ d, ∀ n : ℕ, 1 ≤ n → a n + (n : ℝ) ^ 2 / 2 = a 1 + 1 / 2 + (n - 1) * d := by
  set b : ℕ → ℝ := fun n ↦ a n + (n : ℝ) ^ 2 / 2 with hb
  have hdiff (n : ℕ) (hn : 1 ≤ n) : b (n + 1) - b n = b 2 - b 1 := by
    have h := NyushiMath.eq_add_mul_of_succ_of_one_le (a := fun n ↦ b (n + 1) - b n) (d := 0)
      (fun n hn ↦ by
        have := ha.2.2 (n + 1) (by omega)
        rw [Nat.add_sub_cancel] at this
        simp only [hb]
        push_cast
        linear_combination this) hn
    simpa using h
  refine ⟨b 2 - b 1, fun n hn ↦ ?_⟩
  have h := NyushiMath.eq_add_mul_of_succ_of_one_le (a := b) (d := b 2 - b 1)
    (fun n hn ↦ by linear_combination hdiff n hn) hn
  rw [show a 1 + 1 / 2 = b 1 by simp [hb], ← h]

/-- (2) 別解（特殊解を引いて等差数列に直す）：漸化式を満たす数列の 1 つ -n²/2 を引くと等差数列になる。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 1 / 2 * (n - 1) * (2025 - n) := by
  obtain ⟨d, hd⟩ := add_sq_eq ha
  -- a₁ = a₂₀₂₅ = 0 より公差は d = 1013
  have h := hd 2025 (by norm_num)
  rw [ha.1, ha.2.1] at h
  push_cast at h
  have hn' := hd n hn
  rw [ha.1, show d = 1013 by linarith] at hn'
  linear_combination hn'

end Alt.ParticularSolution

end NyushiMath.Waseda.Y2025.Commerce.Problem01
