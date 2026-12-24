module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Trigonometric

/-!
# 日本医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem03

open Real

/-- 座標空間（座標は `X 0`，`X 1`，`X 2` が順に x，y，z）。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(1, 3, 4)。 -/
def A : Space := !₂[1, 3, 4]

/-- 点 P が動く曲線：xy 平面（z = 0）内の曲線 x = 2y²。 -/
def curveP : Set Space := {P | P 2 = 0 ∧ P 0 = 2 * P 1 ^ 2}

/-- 点 Q が動く曲線：zx 平面（y = 0）内の曲線 x = 2z²。 -/
def curveQ : Set Space := {Q | Q 1 = 0 ∧ Q 0 = 2 * Q 2 ^ 2}

/-- 集合 S：P，Q がそれぞれの曲線上を動くとき，OR→ = OP→ + OQ→ によって定められる点 R の全体。 -/
def S : Set Space := {R | ∃ P ∈ curveP, ∃ Q ∈ curveQ, R = P + Q}

/-- 平面 x = k。 -/
def plane (k : ℝ) : Set Space := {X | X 0 = k}

/-- 平面 x = k 内の，中心 c，半径 r の円：平面 x = k 上の点で c からの距離が r であるもの全体。 -/
def circle (k : ℝ) (c : Space) (r : ℝ) : Set Space := {X | X ∈ plane k ∧ dist X c = r}

/-- x 軸。 -/
def xAxis : Set Space := {X | X 1 = 0 ∧ X 2 = 0}

/-- H は点 A から x 軸に下した垂線 AH の足：H は x 軸上にあり，AH は x 軸（方向ベクトル
(1, 0, 0)）に垂直。 -/
def IsFoot (H : Space) : Prop := H ∈ xAxis ∧ inner ℝ (H - A) (!₂[1, 0, 0] : Space) = 0

/-- 点 X を x 軸の周りに角 θ だけ回転した点：x 座標は変わらず，(y, z) が原点の周りに角 θ だけ
回転する（X が平面 x = 1 上の点なら，平面 x = 1 内での点 (1, 0, 0) を中心とする回転）。 -/
noncomputable def rotate (θ : ℝ) (X : Space) : Space :=
  !₂[X 0, X 1 * cos θ - X 2 * sin θ, X 1 * sin θ + X 2 * cos θ]

/-- 問3 の点 B：A を x 軸の周りに回転した点で，xy 平面（z = 0）上にあり，y 座標が正。 -/
def IsB (B : Space) : Prop := (∃ θ, B = rotate θ A) ∧ B 2 = 0 ∧ 0 < B 1

/-- |AX→|。 -/
noncomputable def distA (X : Space) : ℝ := ‖X - A‖

/-- 問4 の対象：点 X が S 上を動くとき，|AX→| が最小となる X の全体。 -/
def minimizers : Set Space := {X | X ∈ S ∧ IsLeast (distA '' S) (distA X)}

/-- S の方程式：X(x, y, z) が S 上にあることは，x = 2(y² + z²) と同値。 -/
theorem mem_S_iff {X : Space} : X ∈ S ↔ X 0 = 2 * (X 1 ^ 2 + X 2 ^ 2) := by
  constructor
  · rintro ⟨P, ⟨hP2, hP0⟩, Q, ⟨hQ1, hQ0⟩, rfl⟩
    simp only [PiLp.add_apply, hP2, hP0, hQ1, hQ0]
    ring
  · intro h
    refine ⟨!₂[2 * X 1 ^ 2, X 1, 0], ⟨by simp, by simp⟩, !₂[2 * X 2 ^ 2, 0, X 2],
      ⟨by simp, by simp⟩, ?_⟩
    rw [NyushiMath.vec_add_fin_three, NyushiMath.eq_vec_iff_fin_three]
    exact ⟨by rw [h]; ring, by ring, by ring⟩

/-- 問1 k > 0 のとき，平面 x = k と S の共通部分は，平面 x = k 内の点 (k, (ア) 0, (イ) 0) を中心とし，
半径 (ウ) √(2k)/2 の円である。 -/
theorem part1 {k : ℝ} (hk : 0 < k) : plane k ∩ S = circle k !₂[k, 0, 0] (√(2 * k) / 2) := by
  ext X
  refine and_congr_right fun (hX : X 0 = k) ↦ ?_
  have hr : (√(2 * k) / 2) ^ 2 = k / 2 := by
    rw [div_pow, sq_sqrt (by positivity)]
    ring
  have hd : dist X !₂[k, 0, 0] ^ 2 = X 1 ^ 2 + X 2 ^ 2 := by
    simp [NyushiMath.dist_sq_eq_fin_three, hX]
  rw [mem_S_iff, ← sq_eq_sq₀ dist_nonneg (by positivity), hr, hd, hX]
  constructor <;> intro h <;> linarith

/-- 点 A から x 軸に垂線を下ろせる。 -/
theorem exists_isFoot : ∃ H, IsFoot H := by
  refine ⟨!₂[1, 0, 0], ⟨by simp, by simp⟩, ?_⟩
  simp [A, NyushiMath.inner_eq_fin_three]

/-- 問2 点 A から x 軸に下した垂線を AH とするとき，線分 AH の長さは (エ) 5 である。 -/
theorem part2 {H : Space} (hH : IsFoot H) : dist A H = 5 := by
  obtain ⟨⟨h1, h2⟩, h⟩ := hH
  -- AH ⊥ (1, 0, 0) から H の x 座標は 1。
  have h0 : H 0 = 1 := by
    simp only [A, NyushiMath.inner_eq_fin_three, PiLp.sub_apply, Matrix.cons_val] at h
    linarith
  have hd : dist A H ^ 2 = 5 ^ 2 := by
    rw [NyushiMath.dist_sq_eq_fin_three, h0, h1, h2]
    norm_num [A]
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).1 hd

/-- 問3 点 A を x 軸の周りに回転して xy 平面上に移した点のうち，y 座標が正となる点 B の座標は
((オ) 1, (カ) 5, (キ) 0) である。 -/
theorem part3 (B : Space) : IsB B ↔ B = !₂[1, 5, 0] := by
  constructor
  · rintro ⟨⟨θ, rfl⟩, h2, h1⟩
    simp only [rotate, A, PiLp.toLp_apply, Matrix.cons_val] at h1 h2 ⊢
    -- 回転で x 軸からの距離は変わらないので，y² + z² = 3² + 4² = 25。
    have h : (3 * cos θ - 4 * sin θ) ^ 2 + (3 * sin θ + 4 * cos θ) ^ 2 = 25 := by
      linear_combination 25 * sin_sq_add_cos_sq θ
    have hy : 3 * cos θ - 4 * sin θ = 5 := by
      rw [h2] at h
      exact (sq_eq_sq₀ h1.le (by norm_num)).1 (by linarith)
    rw [hy, h2]
  · rintro rfl
    -- cos θ = 3/5，sin θ = -4/5 となる角 θ だけ回転すればよい。
    obtain ⟨θ, -, hc, hs⟩ :=
      NyushiMath.exists_cos_sin_Ico (x := 3 / 5) (y := -4 / 5) (by norm_num) 0
    refine ⟨⟨θ, ?_⟩, by simp, by simp⟩
    rw [rotate, ← hc, ← hs, NyushiMath.vec_eq_iff_fin_three]
    norm_num [A]

/-- |AX→|² の成分表示：X(x, y, z) のとき |AX→|² = (x - 1)² + (y - 3)² + (z - 4)²。 -/
theorem distA_sq (X : Space) :
    distA X ^ 2 = (X 0 - 1) ^ 2 + (X 1 - 3) ^ 2 + (X 2 - 4) ^ 2 := by
  simp [distA, NyushiMath.norm_sq_eq_fin_three, A]

/-- 平面 x = k 上で A に近い点：X が S 上にあり x 軸からの距離が 5m（m ≧ 0）のとき，
|AX→|² ≧ (50m² - 1)² + (3m - 3)² + (4m - 4)²。等号は X が x 軸と A を含む平面上で x 軸に関して A と
同じ側にあるとき，つまり X(50m², 3m, 4m) のときに限り成り立つ。 -/
theorem le_distA_sq {X : Space} (hX : X ∈ S) {m : ℝ} (hm : 0 ≤ m)
    (hXm : X 1 ^ 2 + X 2 ^ 2 = (5 * m) ^ 2) :
    (50 * m ^ 2 - 1) ^ 2 + (3 * m - 3) ^ 2 + (4 * m - 4) ^ 2 ≤ distA X ^ 2 ∧
      (distA X ^ 2 = (50 * m ^ 2 - 1) ^ 2 + (3 * m - 3) ^ 2 + (4 * m - 4) ^ 2 →
        X = !₂[50 * m ^ 2, 3 * m, 4 * m]) := by
  have h0 : X 0 = 50 * m ^ 2 := by rw [mem_S_iff.1 hX, hXm]; ring
  -- (3, 4) と (y, z) の内積は 5 · 5m 以下。
  have hc : 3 * X 1 + 4 * X 2 ≤ 25 * m := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith [sq_nonneg (4 * X 1 - 3 * X 2)]
  have hd : distA X ^ 2 = (50 * m ^ 2 - 1) ^ 2 + (3 * m - 3) ^ 2 + (4 * m - 4) ^ 2 +
      2 * (25 * m - (3 * X 1 + 4 * X 2)) := by
    rw [distA_sq, h0]
    linear_combination hXm
  refine ⟨by linarith, fun h ↦ ?_⟩
  have he : 3 * X 1 + 4 * X 2 = 25 * m := by linarith
  have hs : (X 1 - 3 * m) ^ 2 + (X 2 - 4 * m) ^ 2 = 0 := by
    linear_combination hXm - 2 * m * he
  have h1 : X 1 - 3 * m = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    linarith [sq_nonneg (X 1 - 3 * m), sq_nonneg (X 2 - 4 * m)]
  have h2 : X 2 - 4 * m = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    linarith [sq_nonneg (X 1 - 3 * m), sq_nonneg (X 2 - 4 * m)]
  exact NyushiMath.eq_vec_iff_fin_three.2 ⟨h0, by linarith, by linarith⟩

/-- f(m) = (50m² - 1)² + (3m - 3)² + (4m - 4)² の導関数は
f'(m) = 50(5m - 1){40(m + 1/10)² + 3/5}。 -/
theorem hasDerivAt_f (m : ℝ) :
    HasDerivAt (fun m : ℝ ↦ (50 * m ^ 2 - 1) ^ 2 + (3 * m - 3) ^ 2 + (4 * m - 4) ^ 2)
      (50 * (5 * m - 1) * (40 * (m + 1 / 10) ^ 2 + 3 / 5)) m := by
  have h := (((((hasDerivAt_id' m).pow 2).const_mul 50).sub_const 1).pow 2).add
    ((((hasDerivAt_id' m).const_mul 3).sub_const 3).pow 2) |>.add
    ((((hasDerivAt_id' m).const_mul 4).sub_const 4).pow 2)
  refine h.congr_deriv ?_
  norm_num
  ring

/-- 増減表から，m ≠ 1/5 のとき f(m) > f(1/5) = 17。 -/
theorem lt_f {m : ℝ} (hm : m ≠ 1 / 5) :
    17 < (50 * m ^ 2 - 1) ^ 2 + (3 * m - 3) ^ 2 + (4 * m - 4) ^ 2 := by
  set f : ℝ → ℝ := fun m ↦ (50 * m ^ 2 - 1) ^ 2 + (3 * m - 3) ^ 2 + (4 * m - 4) ^ 2 with hf
  have hcont : Continuous f := by fun_prop
  have h₁ : StrictAntiOn f (Set.univ ∩ Set.Iic (1 / 5)) := by
    rw [Set.univ_inter]
    refine strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [(hasDerivAt_f x).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (by positivity)
  have h₂ : StrictMonoOn f (Set.univ ∩ Set.Ici (1 / 5)) := by
    rw [Set.univ_inter]
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_f x).deriv]
    exact mul_pos (by linarith) (by positivity)
  have h := NyushiMath.lt_of_strictAntiOn_of_strictMonoOn h₁ h₂ (Set.mem_univ _)
    (Set.mem_univ m) hm
  have hv : f (1 / 5) = 17 := by norm_num [hf]
  rwa [hv] at h

/-- S 上で |AX→|² ≧ 17 で，等号が X(2, 3/5, 4/5) のときに限り成り立つなら，|AX→| はその点でだけ
最小値 √17 をとる。 -/
theorem isLeast_and_minimizers_of_sq
    (h : ∀ X ∈ S, 17 ≤ distA X ^ 2 ∧ (distA X ^ 2 = 17 → X = !₂[2, 3 / 5, 4 / 5])) :
    IsLeast (distA '' S) √17 ∧ minimizers = {!₂[2, 3 / 5, 4 / 5]} := by
  have hS : (!₂[2, 3 / 5, 4 / 5] : Space) ∈ S := by
    rw [mem_S_iff]
    norm_num
  have hv : distA !₂[2, 3 / 5, 4 / 5] = √17 := by
    refine ((sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).2 ?_).symm
    rw [← distA, distA_sq]
    norm_num
  have hl : IsLeast (distA '' S) √17 := by
    refine ⟨⟨_, hS, hv⟩, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    exact sqrt_le_iff.2 ⟨norm_nonneg _, (h X hX).1⟩
  refine ⟨hl, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hS, hv ▸ hl⟩, fun X ⟨hX, hXl⟩ ↦ ?_⟩⟩
  refine (h X hX).2 ?_
  rw [hXl.unique hl, sq_sqrt (by norm_num)]

/-- 問4 点 X が S 上を動くとき，|AX→| は X の座標が ((ク) 2, (ケ) 3/5, (コ) 4/5) のとき（そのときに
限り），最小値 (サ) √17 をとる。 -/
theorem part4 : IsLeast (distA '' S) √17 ∧ minimizers = {!₂[2, 3 / 5, 4 / 5]} := by
  refine isLeast_and_minimizers_of_sq fun X hX ↦ ?_
  -- x 軸から X までの距離を 5m とおく。
  set m := √(X 1 ^ 2 + X 2 ^ 2) / 5 with hm
  have hXm : X 1 ^ 2 + X 2 ^ 2 = (5 * m) ^ 2 := by
    rw [hm, mul_div_cancel₀ _ (by norm_num), sq_sqrt (by positivity)]
  obtain ⟨hle, heq⟩ := le_distA_sq hX (by positivity) hXm
  by_cases h : m = 1 / 5
  · rw [h] at hle heq
    norm_num at hle heq
    exact ⟨hle, heq⟩
  · have := (lt_f h).trans_le hle
    exact ⟨this.le, fun h' ↦ absurd h' this.ne'⟩

namespace Alt.CompletingSquare

/-- S 上の点 X(x, y, z) について，|AX→|² = (x - 2)² + 5(y - 3/5)² + 5(z - 4/5)² + 17。 -/
theorem distA_sq_eq {X : Space} (hX : X ∈ S) :
    distA X ^ 2 = (X 0 - 2) ^ 2 + 5 * (X 1 - 3 / 5) ^ 2 + 5 * (X 2 - 4 / 5) ^ 2 + 17 := by
  rw [distA_sq]
  linear_combination 2 * mem_S_iff.1 hX

/-- 問4 別解（平方完成）：点 X が S 上を動くとき，|AX→| は X の座標が ((ク) 2, (ケ) 3/5, (コ) 4/5) の
とき（そのときに限り），最小値 (サ) √17 をとる。 -/
theorem part4 : IsLeast (distA '' S) √17 ∧ minimizers = {!₂[2, 3 / 5, 4 / 5]} := by
  refine isLeast_and_minimizers_of_sq fun X hX ↦ ?_
  rw [distA_sq_eq hX]
  have h0 := sq_nonneg (X 0 - 2)
  have h1 := sq_nonneg (X 1 - 3 / 5)
  have h2 := sq_nonneg (X 2 - 4 / 5)
  refine ⟨by linarith, fun h ↦ NyushiMath.eq_vec_iff_fin_three.2 ⟨?_, ?_, ?_⟩⟩ <;>
    refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_) <;> linarith

end Alt.CompletingSquare

end NyushiMath.NMS.Y2025.Medicine.Problem03
