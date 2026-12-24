module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Vieta

/-!
# 慶應義塾大学 2025年度入試 経済学部 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem06

open MeasureTheory

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C: y = 3x²。 -/
def C : Set Plane := {p | p 1 = 3 * p 0 ^ 2}

/-- C 上の点 A(a, 3a²)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[a, 3 * a ^ 2]

/-- C 上の点 B(b, 3b²)。 -/
noncomputable def B (b : ℝ) : Plane := !₂[b, 3 * b ^ 2]

/-- 直線 AB。 -/
noncomputable def lineAB (a b : ℝ) : Set Plane := line[ℝ, A a, B b]

/-- C と直線 AB で囲まれた図形：C 上にも直線 AB 上にもない点のうち，C と直線 AB を横切らずに
行ける範囲（C と直線 AB の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた図形は境界を含む）。 -/
noncomputable def region (a b : ℝ) : Set Plane :=
  closure {p | p ∉ C ∪ lineAB a b ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ lineAB a b)ᶜ p)}

/-- 図形の面積 S。 -/
noncomputable def S (a b : ℝ) : ℝ := (volume (region a b)).toReal

/-- 直線 AB の方程式：a < b のとき，点 X が直線 AB 上にある ⟺ y = 3(a + b)x - 3ab。 -/
theorem mem_lineAB_iff {a b : ℝ} (hab : a < b) (X : Plane) :
    X ∈ lineAB a b ↔ X 1 = 3 * (a + b) * X 0 - 3 * a * b := by
  have hne : A a ≠ B b := fun h ↦ hab.ne (NyushiMath.vec_eq_iff_fin_two.1 h).1
  have h := NyushiMath.line_eq_setOf_fin_two (a := 3 * (a + b)) (b := -1) (c := -(3 * a * b))
    (Or.inr (by norm_num)) hne (by simp [A]; ring) (by simp [B]; ring)
  rw [lineAB, h, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- C と直線 AB の和集合を，座標 (x, y) で2つのグラフ y = 3x²，y = 3(a + b)x - 3ab の
和集合とみる。 -/
theorem mem_preimage_union_iff {a b : ℝ} (hab : a < b) (q : ℝ × ℝ) :
    q ∈ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' (C ∪ lineAB a b) ↔
      q.2 = 3 * q.1 ^ 2 ∨ q.2 = 3 * (a + b) * q.1 - 3 * a * b := by
  rw [Set.mem_preimage, Set.mem_union, mem_lineAB_iff hab]
  simp [C]

/-- 囲まれた図形は a ≦ x ≦ b，3x² ≦ y ≦ 3(a + b)x - 3ab の部分だから，
S = ∫_a^b {3(a + b)x - 3ab - 3x²} dx。 -/
theorem S_eq_integral {a b : ℝ} (hab : a < b) :
    S a b = ∫ x in a..b, (3 * (a + b) * x - 3 * a * b - 3 * x ^ 2) := by
  have hu : Continuous fun x : ℝ ↦ 3 * x ^ 2 := by fun_prop
  have hv : Continuous fun x : ℝ ↦ 3 * (a + b) * x - 3 * a * b := by fun_prop
  rw [S, region, ← NyushiMath.volume_preimage_toLp_fin_two,
    NyushiMath.preimage_toLp_fin_two_closure_enclosed,
    NyushiMath.closure_enclosed_graph_union_graph_of_quadratic hu hv (mem_preimage_union_iff hab)
      three_pos hab fun x ↦ by ring]
  refine NyushiMath.area_between hab.le hu.integrableOn_Icc hv.integrableOn_Icc fun x hx ↦ ?_
  -- 差は 3(x - a)(b - x) ≧ 0
  linarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]

/-- 積分の計算：∫_a^b {3(a + b)x - 3ab - 3x²} dx = -3∫_a^b {(x - a)² - (b - a)(x - a)} dx
= -3{(b - a)³/3 - (b - a)³/2} = (b - a)³/2。 -/
theorem integral_eq (a b : ℝ) :
    ∫ x in a..b, (3 * (a + b) * x - 3 * a * b - 3 * x ^ 2) = 1 / 2 * (b - a) ^ 3 := by
  calc ∫ x in a..b, (3 * (a + b) * x - 3 * a * b - 3 * x ^ 2)
      = ∫ x in a..b, -3 * ((x - a) ^ 2 - (b - a) * (x - a)) := by
        congr 1 with x
        ring
    _ = ∫ t in (a - a)..(b - a), -3 * (t ^ 2 - (b - a) * t) :=
        intervalIntegral.integral_comp_sub_right (fun t ↦ -3 * (t ^ 2 - (b - a) * t)) a
    _ = -3 * ((b - a) ^ 3 / 3 - (b - a) * ((b - a) ^ 2 / 2)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul, integral_pow, integral_id]
        norm_num
    _ = 1 / 2 * (b - a) ^ 3 := by ring

/-- (1) 面積は S = (b - a)³/2。 -/
theorem part1 {a b : ℝ} (hab : a < b) : S a b = 1 / 2 * (b - a) ^ 3 := by
  rw [S_eq_integral hab, integral_eq]

/-- AB = 3 ⟺ (b - a)²{1 + 9(a + b)²} = 9。 -/
theorem dist_eq_three_iff (a b : ℝ) :
    dist (A a) (B b) = 3 ↔ (b - a) ^ 2 * (1 + 9 * (a + b) ^ 2) = 9 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_three, A, B, NyushiMath.dist_sq_eq_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- AB = 3 のとき，(a + b)² ≧ 0 より (b - a)² ≦ 9。 -/
theorem sub_sq_le {a b : ℝ} (hAB : dist (A a) (B b) = 3) : (b - a) ^ 2 ≤ 9 := by
  rw [dist_eq_three_iff] at hAB
  linarith [mul_nonneg (sq_nonneg (b - a)) (sq_nonneg (a + b))]

/-- (2) 2 点 A，B 間の距離が 3 のとき，S の取りうる値の最大値は T = 27/2。 -/
theorem part2 : IsGreatest {s | ∃ a b, a < b ∧ dist (A a) (B b) = 3 ∧ S a b = s} (27 / 2) := by
  constructor
  · -- 等号は a + b = 0，b - a = 3，つまり a = -3/2，b = 3/2 のとき成り立つ
    have hab : (-3 / 2 : ℝ) < 3 / 2 := by norm_num
    refine ⟨-3 / 2, 3 / 2, hab, (dist_eq_three_iff _ _).2 (by norm_num), ?_⟩
    rw [part1 hab]
    norm_num
  · -- 0 < b - a ≦ 3 より S = (b - a)³/2 ≦ 27/2
    rintro _ ⟨a, b, hab, hAB, rfl⟩
    have h3 : b - a ≤ 3 := abs_le_of_sq_le_sq' (by linarith [sub_sq_le hAB]) zero_le_three |>.2
    rw [part1 hab]
    linarith [pow_le_pow_left₀ (sub_nonneg.2 hab.le) h3 3]

/-- 直線 AB が点 (0, 7) を通るならば，7 = -3ab。 -/
theorem mul_eq_of_mem {a b : ℝ} (hab : a < b) (h : !₂[0, 7] ∈ lineAB a b) :
    3 * (a * b) = -7 := by
  have := (mem_lineAB_iff hab _).1 h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith

/-- (3) 2 点 A，B 間の距離が 3 のとき，直線 AB は点 (0, 7) を通らない。 -/
theorem part3 {a b : ℝ} (hab : a < b) (hAB : dist (A a) (B b) = 3) :
    !₂[0, 7] ∉ lineAB a b := by
  intro h
  -- (b - a)² = (a + b)² - 4ab = (a + b)² + 28/3 > 9 となり，(b - a)² ≦ 9 に反する
  have h₁ : (b - a) ^ 2 = (a + b) ^ 2 + 28 / 3 := by
    linear_combination (-4 / 3) * mul_eq_of_mem hab h
  linarith [sq_nonneg (a + b), sub_sq_le hAB]

namespace Alt.OneSixth

/-- (1) 別解（1/6公式）：C と直線 AB の差は 3(x - a)(b - x) だから，S = 3(b - a)³/6 = (b - a)³/2。 -/
theorem part1 {a b : ℝ} (hab : a < b) : S a b = 1 / 2 * (b - a) ^ 3 := by
  rw [S, region, ← NyushiMath.volume_preimage_toLp_fin_two,
    NyushiMath.preimage_toLp_fin_two_closure_enclosed,
    NyushiMath.area_closure_enclosed_sub_mul_sub (u := fun x ↦ 3 * x ^ 2)
      (v := fun x ↦ 3 * (a + b) * x - 3 * a * b) (by fun_prop) (by fun_prop)
      (mem_preimage_union_iff hab) three_pos hab fun x ↦ by ring]
  ring

end Alt.OneSixth

namespace Alt.Discriminant

/-- (3) 別解（判別式）：直線 AB が点 (0, 7) を通るとすると，q = b - a とおいて b は2次方程式
3x² - 3qx + 7 = 0 の実数解だが，q² ≦ 9 より判別式は 9q² - 84 < 0 で，実数解はない。 -/
theorem part3 {a b : ℝ} (hab : a < b) (hAB : dist (A a) (B b) = 3) :
    !₂[0, 7] ∉ lineAB a b := by
  intro h
  have hb : 3 * b ^ 2 + -(3 * (b - a)) * b + 7 = 0 := by linear_combination mul_eq_of_mem hab h
  have hD := (NyushiMath.exists_quadratic_eq_zero_iff three_ne_zero).1 ⟨b, hb⟩
  linarith [sub_sq_le hAB]

end Alt.Discriminant

namespace Alt.Vieta

/-- 直線 AB が点 (0, 7) を通るならば，その方程式を y = mx + 7 として，a，b は
2次方程式 3x² - mx - 7 = 0 の2解。 -/
theorem exists_slope {a b : ℝ} (hab : a < b) (h : !₂[0, 7] ∈ lineAB a b) :
    ∃ m : ℝ, 3 * a ^ 2 + -m * a + -7 = 0 ∧ 3 * b ^ 2 + -m * b + -7 = 0 :=
  ⟨3 * (a + b), by linear_combination -mul_eq_of_mem hab h,
    by linear_combination -mul_eq_of_mem hab h⟩

/-- (3) 別解（解と係数の関係）：直線 AB を y = mx + 7 とすると，a + b = m/3，ab = -7/3 より
AB² = (m²/9 + 28/3)(1 + m²) ≧ 28/3 > 9 となり，AB = 3 に反する。 -/
theorem part3 {a b : ℝ} (hab : a < b) (hAB : dist (A a) (B b) = 3) :
    !₂[0, 7] ∉ lineAB a b := by
  intro h
  obtain ⟨m, ha, hb⟩ := exists_slope hab h
  obtain ⟨hs, hp⟩ := NyushiMath.vieta_quadratic three_ne_zero hab.ne ha hb
  rw [dist_eq_three_iff, show (b - a) ^ 2 = (a + b) ^ 2 - 4 * (a * b) by ring, hs, hp] at hAB
  have h₁ : m ^ 4 / 9 + 85 / 9 * m ^ 2 + 28 / 3 = 9 := by linear_combination hAB
  linarith [sq_nonneg m, sq_nonneg (m ^ 2)]

end Alt.Vieta

end NyushiMath.Keio.Y2025.Economics.Problem06
