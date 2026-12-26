module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 三角関数の合成と極形式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 極形式：x² + y² = t² ならば (x, y) = (t cos θ, t sin θ) と書ける。θ は長さ 2π の区間
  [α, α + 2π)・(α, α + 2π] にとれる。平面で中心 O，半径 r の円周上の点 X は
  X - O = r(cos θ, sin θ)。単位円周上で y ≥ 0（x ≥ 0）のときは，x（y）の範囲から
  θ を [α, β] ⊆ [0, π]（[-π/2, π/2]）にとれる（arccos・arcsin）。
- 偏角の一意性：cos θ = cos θ'，sin θ = sin θ' ⟺ θ' = θ + 2kπ（k は整数）。とくに θ, θ' が
  長さ 2π の区間 [α, α + 2π) にあれば θ = θ'。
  Mathlib には `Real.Angle` での等式 `Real.Angle.cos_sin_inj` までしかなく，実数の範囲の中で
  ずれが 0 であることを示す部分はない。
- 三角関数の合成：(a, b) ≠ (0, 0) のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²) となる α で
  a sin θ + b cos θ = √(a² + b²) sin(θ + α)（a cos θ - b sin θ = √(a² + b²) cos(θ + α)）。
  a > 0 なら α は -π/2 < α < π/2，a > 0，b > 0 なら 0 < α < π/2 にとれる。
  a sin θ + b cos θ のとる値の範囲は -√(a² + b²) 以上 √(a² + b²) 以下。
  とくに cos θ - sin θ = √2 cos(θ + π/4)。
  Mathlib には加法定理 `Real.sin_add` はあるが，合成の形はない。
- 範囲を限った三角方程式・不等式の解：0 ≤ θ ≤ 2π，0 ≤ α ≤ π のとき cos θ = cos α ⟺ θ = α または
  θ = 2π - α（cos θ = c なら α = arccos c）。-π/2 ≤ θ ≤ 3π/2，-π/2 ≤ α ≤ π/2 のとき
  sin θ = sin α ⟺ θ = α または θ = π - α（sin θ = k なら α = arcsin k）。
  n 周分の範囲 0 ≤ θ ≤ 2nπ（-π/2 ≤ θ ≤ -π/2 + 2nπ）では，これを 2kπ（k = 0, 1, …, n - 1）ずらしたもの。
  cos x ≠ 0，cos y ≠ 0 のとき tan x = tan y ⟺ x = y + kπ（k は整数）。
  0 ≤ θ ≤ π，0 ≤ α ≤ π/2 のとき sin θ ≤ sin α ⟺ θ ≤ α または π - α ≤ θ。
  Mathlib には整数 k を使う形 `Real.cos_eq_cos_iff`・`Real.sin_eq_sin_iff` と，[0, π]・[-π/2, π/2] での
  単射性 `Real.injOn_cos`・`Real.injOn_sin` があるが，範囲を限った解の形はない。
- 1周期の範囲での三角方程式の解の個数：a ≤ x < a + 2π で sin x = t（cos x = t）となる x は，
  |t| < 1 なら2個，|t| = 1 なら1個。一般に，周期 T で繰り返す条件を満たす x の個数は，幅 T の範囲の
  とり方によらない。
- 有名角の三角関数の値：2π/3，3π/4，5π/6，7π/6，5π/4，4π/3，3π/2，5π/3，7π/4，11π/6 の
  cos・sin。Mathlib には π/6・π/4・π/3・π/2・π の値はあるが，それ以外の値はない。
-/

@[expose] public section

namespace NyushiMath

open Real

/-- 三角関数の合成（角を与えた形）：r = √(a² + b²) として r cos α = a，r sin α = b のとき，
すべての θ で a sin θ + b cos θ = r sin(θ + α)。 -/
theorem mul_sin_add_mul_cos_eq {a b α : ℝ} (hc : √(a ^ 2 + b ^ 2) * cos α = a)
    (hs : √(a ^ 2 + b ^ 2) * sin α = b) (θ : ℝ) :
    a * sin θ + b * cos θ = √(a ^ 2 + b ^ 2) * sin (θ + α) := by
  rw [sin_add]
  linear_combination (-sin θ) * hc - cos θ * hs

/-- 三角関数の合成（cos での形）：r = √(a² + b²) として r cos α = a，r sin α = b のとき，
すべての θ で a cos θ - b sin θ = r cos(θ + α)。 -/
theorem mul_cos_sub_mul_sin_eq {a b α : ℝ} (hc : √(a ^ 2 + b ^ 2) * cos α = a)
    (hs : √(a ^ 2 + b ^ 2) * sin α = b) (θ : ℝ) :
    a * cos θ - b * sin θ = √(a ^ 2 + b ^ 2) * cos (θ + α) := by
  rw [cos_add]
  linear_combination (-cos θ) * hc + sin θ * hs

/-- 三角関数の合成：a ≠ 0 または b ≠ 0 のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²)，
-π < α ≤ π となる α があり，すべての θ で a sin θ + b cos θ = √(a² + b²) sin(θ + α)。 -/
theorem exists_sin_add (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ α, -π < α ∧ α ≤ π ∧ cos α = a / √(a ^ 2 + b ^ 2) ∧ sin α = b / √(a ^ 2 + b ^ 2) ∧
      ∀ θ, a * sin θ + b * cos θ = √(a ^ 2 + b ^ 2) * sin (θ + α) := by
  -- α は複素数 a + bi の偏角。
  set z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := by
    intro h
    rcases hab with ha | hb
    · exact ha (congrArg Complex.re h)
    · exact hb (congrArg Complex.im h)
  have hnorm : ‖z‖ = √(a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [z]
    ring
  have hr : √(a ^ 2 + b ^ 2) ≠ 0 := hnorm ▸ norm_ne_zero_iff.mpr hz
  have hc : cos (Complex.arg z) = a / √(a ^ 2 + b ^ 2) := by
    rw [Complex.cos_arg hz, hnorm]
  have hs : sin (Complex.arg z) = b / √(a ^ 2 + b ^ 2) := by
    rw [Complex.sin_arg, hnorm]
  refine ⟨Complex.arg z, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, hc, hs,
    mul_sin_add_mul_cos_eq ?_ ?_⟩
  · rw [hc, mul_div_cancel₀ _ hr]
  · rw [hs, mul_div_cancel₀ _ hr]

/-- 三角関数の合成（角の範囲）：a > 0 のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²)，
-π/2 < α < π/2 となる α があり，すべての θ で a sin θ + b cos θ = √(a² + b²) sin(θ + α)
（`exists_sin_add` の α は cos α > 0 なので -π/2 < α < π/2）。 -/
theorem exists_sin_add_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ α ∈ Set.Ioo (-(π / 2)) (π / 2), cos α = a / √(a ^ 2 + b ^ 2) ∧
      sin α = b / √(a ^ 2 + b ^ 2) ∧
      ∀ θ, a * sin θ + b * cos θ = √(a ^ 2 + b ^ 2) * sin (θ + α) := by
  obtain ⟨α, h₁, h₂, hc, hs, h⟩ := exists_sin_add a b (Or.inl ha.ne')
  have hc0 : 0 < cos α := by rw [hc]; exact div_pos ha (sqrt_pos.2 (by positivity))
  refine ⟨α, ⟨?_, ?_⟩, hc, hs, h⟩
  · by_contra! h'
    have := cos_nonpos_of_pi_div_two_le_of_le (x := -α) (by linarith) (by linarith)
    rw [cos_neg] at this
    linarith
  · by_contra! h'
    linarith [cos_nonpos_of_pi_div_two_le_of_le h' (by linarith)]

/-- 三角関数の合成（角の範囲）：a > 0，b > 0 のとき，cos α = a/√(a² + b²)，sin α = b/√(a² + b²)，
0 < α < π/2 となる α があり，すべての θ で a sin θ + b cos θ = √(a² + b²) sin(θ + α)
（`exists_sin_add_of_pos` の α は sin α > 0 なので 0 < α）。 -/
theorem exists_sin_add_of_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ α ∈ Set.Ioo 0 (π / 2), cos α = a / √(a ^ 2 + b ^ 2) ∧ sin α = b / √(a ^ 2 + b ^ 2) ∧
      ∀ θ, a * sin θ + b * cos θ = √(a ^ 2 + b ^ 2) * sin (θ + α) := by
  obtain ⟨α, ⟨h₁, h₂⟩, hc, hs, h⟩ := exists_sin_add_of_pos ha b
  have hs0 : 0 < sin α := by rw [hs]; exact div_pos hb (sqrt_pos.2 (by positivity))
  refine ⟨α, ⟨?_, h₂⟩, hc, hs, h⟩
  by_contra! h'
  linarith [sin_nonpos_of_nonpos_of_neg_pi_le h' (by linarith)]

/-- 三角関数の合成（値の範囲）：a sin θ + b cos θ = D を満たす θ があるのは D² ≤ a² + b² のとき
（a = b = 0 なら D = 0 のときに限る。そうでなければ合成して sin(θ + α) = D/√(a² + b²) とし，
右辺の絶対値が 1 以下である条件を見る）。 -/
theorem exists_mul_sin_add_mul_cos_eq_iff (a b D : ℝ) :
    (∃ θ, a * sin θ + b * cos θ = D) ↔ D ^ 2 ≤ a ^ 2 + b ^ 2 := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    constructor
    · rintro ⟨θ, rfl⟩
      simp
    · intro hD
      have : D ^ 2 = 0 := le_antisymm (by simpa using hD) (sq_nonneg D)
      exact ⟨0, by simp [pow_eq_zero_iff two_ne_zero |>.1 this]⟩
  obtain ⟨α, -, -, -, -, hα⟩ := exists_sin_add a b (not_and_or.1 hab)
  set r := √(a ^ 2 + b ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 (by
    rcases not_and_or.1 hab with h | h <;> positivity)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  simp only [hα]
  constructor
  · rintro ⟨θ, rfl⟩
    rw [← hr2, mul_pow]
    nlinarith [sin_sq_le_one (θ + α), sq_nonneg r]
  · intro hD
    obtain ⟨h1, h2⟩ := (Real.sq_le (by positivity)).1 hD
    have h1' : -1 ≤ D / r := by rw [le_div_iff₀ hr0]; linarith
    have h2' : D / r ≤ 1 := by rw [div_le_iff₀ hr0]; linarith
    refine ⟨arcsin (D / r) - α, ?_⟩
    rw [sub_add_cancel, sin_arcsin h1' h2']
    field_simp

/-- 三角関数の合成（値域）：θ が実数全体を動くとき，a sin θ + b cos θ のとる値の範囲は
-√(a² + b²) 以上 √(a² + b²) 以下（`exists_mul_sin_add_mul_cos_eq_iff` を区間で書いた形）。 -/
theorem range_mul_sin_add_mul_cos (a b : ℝ) :
    Set.range (fun θ ↦ a * sin θ + b * cos θ) = Set.Icc (-√(a ^ 2 + b ^ 2)) √(a ^ 2 + b ^ 2) := by
  ext D
  rw [Set.mem_range, exists_mul_sin_add_mul_cos_eq_iff, Real.sq_le (by positivity), Set.mem_Icc]

/-- 三角関数の合成：cos θ - sin θ = √2 cos(θ + π/4)（`mul_cos_sub_mul_sin_eq` で a = b = 1，
α = π/4 の場合）。 -/
theorem cos_sub_sin (θ : ℝ) : cos θ - sin θ = √2 * cos (θ + π / 4) := by
  have h : √(1 ^ 2 + 1 ^ 2) = √2 := by norm_num
  have h2 : √2 * (√2 / 2) = 1 := by rw [← mul_div_assoc, mul_self_sqrt zero_le_two]; norm_num
  have := mul_cos_sub_mul_sin_eq (a := 1) (b := 1) (α := π / 4)
    (by rw [h, cos_pi_div_four, h2]) (by rw [h, sin_pi_div_four, h2]) θ
  rwa [h, one_mul, one_mul] at this

/-- 極形式：x² + y² = t² ならば，ある θ で (x, y) = (t cos θ, t sin θ) と書ける。 -/
theorem exists_polar {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) :
    ∃ θ : ℝ, x = t * cos θ ∧ y = t * sin θ := by
  set w : ℂ := ⟨x, y⟩
  have hw : ‖w‖ = |t| := by
    have h1 : ‖w‖ ^ 2 = |t| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk, sq_abs, ← h]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  have hc := Complex.norm_mul_cos_arg w
  have hs := Complex.norm_mul_sin_arg w
  rw [hw] at hc hs
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hc hs
    exact ⟨Complex.arg w, hc.symm, hs.symm⟩
  · rw [abs_of_neg ht] at hc hs
    refine ⟨Complex.arg w + π, ?_, ?_⟩
    · rw [cos_add_pi]
      simpa [w] using hc.symm
    · rw [sin_add_pi]
      simpa [w] using hs.symm

/-- 2π/3 の余弦：cos(2π/3) = -1/2（2π/3 = π - π/3 より cos(2π/3) = -cos(π/3)）。 -/
theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

/-- 2π/3 の正弦：sin(2π/3) = √3/2（2π/3 = π - π/3 より sin(2π/3) = sin(π/3)）。 -/
theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- 3π/4 の余弦：cos(3π/4) = -√2/2（3π/4 = π - π/4）。 -/
theorem cos_three_pi_div_four : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

/-- 3π/4 の正弦：sin(3π/4) = √2/2（3π/4 = π - π/4）。 -/
theorem sin_three_pi_div_four : sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]

/-- 5π/6 の余弦：cos(5π/6) = -√3/2（5π/6 = π - π/6）。 -/
theorem cos_five_pi_div_six : cos (5 * π / 6) = -(√3 / 2) := by
  rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]

/-- 5π/6 の正弦：sin(5π/6) = 1/2（5π/6 = π - π/6）。 -/
theorem sin_five_pi_div_six : sin (5 * π / 6) = 1 / 2 := by
  rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]

/-- 7π/6 の余弦：cos(7π/6) = -√3/2（7π/6 = π/6 + π）。 -/
theorem cos_seven_pi_div_six : cos (7 * π / 6) = -(√3 / 2) := by
  rw [show 7 * π / 6 = π / 6 + π by ring, cos_add_pi, cos_pi_div_six]

/-- 7π/6 の正弦：sin(7π/6) = -1/2（7π/6 = π/6 + π）。 -/
theorem sin_seven_pi_div_six : sin (7 * π / 6) = -(1 / 2) := by
  rw [show 7 * π / 6 = π / 6 + π by ring, sin_add_pi, sin_pi_div_six]

/-- 5π/4 の余弦：cos(5π/4) = -√2/2（5π/4 = π/4 + π）。 -/
theorem cos_five_pi_div_four : cos (5 * π / 4) = -(√2 / 2) := by
  rw [show 5 * π / 4 = π / 4 + π by ring, cos_add_pi, cos_pi_div_four]

/-- 5π/4 の正弦：sin(5π/4) = -√2/2（5π/4 = π/4 + π）。 -/
theorem sin_five_pi_div_four : sin (5 * π / 4) = -(√2 / 2) := by
  rw [show 5 * π / 4 = π / 4 + π by ring, sin_add_pi, sin_pi_div_four]

/-- 4π/3 の余弦：cos(4π/3) = -1/2（4π/3 = π/3 + π）。 -/
theorem cos_four_pi_div_three : cos (4 * π / 3) = -(1 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]

/-- 4π/3 の正弦：sin(4π/3) = -√3/2（4π/3 = π/3 + π）。 -/
theorem sin_four_pi_div_three : sin (4 * π / 3) = -(√3 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]

/-- 3π/2 の余弦：cos(3π/2) = 0（3π/2 = π/2 + π）。 -/
theorem cos_three_pi_div_two : cos (3 * π / 2) = 0 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]

/-- 3π/2 の正弦：sin(3π/2) = -1（3π/2 = π/2 + π）。 -/
theorem sin_three_pi_div_two : sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]

/-- 5π/3 の余弦：cos(5π/3) = 1/2（5π/3 = 2π - π/3）。 -/
theorem cos_five_pi_div_three : cos (5 * π / 3) = 1 / 2 := by
  rw [show 5 * π / 3 = 2 * π - π / 3 by ring, cos_two_pi_sub, cos_pi_div_three]

/-- 5π/3 の正弦：sin(5π/3) = -√3/2（5π/3 = 2π - π/3）。 -/
theorem sin_five_pi_div_three : sin (5 * π / 3) = -(√3 / 2) := by
  rw [show 5 * π / 3 = 2 * π - π / 3 by ring, sin_two_pi_sub, sin_pi_div_three]

/-- 7π/4 の余弦：cos(7π/4) = √2/2（7π/4 = 2π - π/4）。 -/
theorem cos_seven_pi_div_four : cos (7 * π / 4) = √2 / 2 := by
  rw [show 7 * π / 4 = 2 * π - π / 4 by ring, cos_two_pi_sub, cos_pi_div_four]

/-- 7π/4 の正弦：sin(7π/4) = -√2/2（7π/4 = 2π - π/4）。 -/
theorem sin_seven_pi_div_four : sin (7 * π / 4) = -(√2 / 2) := by
  rw [show 7 * π / 4 = 2 * π - π / 4 by ring, sin_two_pi_sub, sin_pi_div_four]

/-- 11π/6 の余弦：cos(11π/6) = √3/2（11π/6 = 2π - π/6）。 -/
theorem cos_eleven_pi_div_six : cos (11 * π / 6) = √3 / 2 := by
  rw [show 11 * π / 6 = 2 * π - π / 6 by ring, cos_two_pi_sub, cos_pi_div_six]

/-- 11π/6 の正弦：sin(11π/6) = -1/2（11π/6 = 2π - π/6）。 -/
theorem sin_eleven_pi_div_six : sin (11 * π / 6) = -(1 / 2) := by
  rw [show 11 * π / 6 = 2 * π - π / 6 by ring, sin_two_pi_sub, sin_pi_div_six]

/-! ### 偏角の範囲と一意性 -/

section

open Set

/-- 偏角の一意性（整数倍のずれ）：cos θ = cos θ'，sin θ = sin θ' となるのは，θ' = θ + 2kπ
（k は整数）のとき。 -/
theorem cos_eq_cos_and_sin_eq_sin_iff {θ θ' : ℝ} :
    cos θ = cos θ' ∧ sin θ = sin θ' ↔ ∃ k : ℤ, θ' = θ + 2 * k * π := by
  constructor
  · rintro ⟨hc, hs⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    have h : θ + 2 * k * π = θ + k * (2 * π) := by ring
    rw [h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

/-- 偏角の一意性：|θ - θ'| < 2π で cos θ = cos θ'，sin θ = sin θ' ならば θ = θ'
（ずれ 2kπ が 2π 未満なので k = 0）。 -/
theorem eq_of_cos_eq_of_sin_eq {θ θ' : ℝ} (h : |θ - θ'| < 2 * π) (hc : cos θ = cos θ')
    (hs : sin θ = sin θ') : θ = θ' := by
  obtain ⟨k, hk⟩ := cos_eq_cos_and_sin_eq_sin_iff.1 ⟨hc, hs⟩
  rw [hk, show θ - (θ + 2 * k * π) = -(k * (2 * π)) by ring, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  -- |k|·2π < 2π より k = 0
  have hk1 : |(k : ℝ)| < 1 := by
    have := pi_pos
    nlinarith [abs_nonneg (k : ℝ)]
  have : k = 0 := by
    rw [← Int.cast_abs] at hk1
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.1 this
  simp [hk, this]

/-- 偏角の一意性（範囲つき）：α ≤ θ, θ' < α + 2π で cos θ = cos θ'，sin θ = sin θ' ならば θ = θ'。
`eq_of_cos_eq_of_sin_eq` で θ, θ' が長さ 2π の区間 [α, α + 2π) にある場合。 -/
theorem eq_of_cos_eq_of_sin_eq_Ico {α θ θ' : ℝ} (hθ : θ ∈ Ico α (α + 2 * π))
    (hθ' : θ' ∈ Ico α (α + 2 * π)) (hc : cos θ = cos θ') (hs : sin θ = sin θ') : θ = θ' :=
  eq_of_cos_eq_of_sin_eq
    (abs_sub_lt_iff.2 ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.1, hθ'.2]⟩) hc hs

/-- 偏角の一意性（範囲つき）：0 ≤ θ, θ' < 2π で cos θ = cos θ'，sin θ = sin θ' ならば θ = θ'。
`eq_of_cos_eq_of_sin_eq_Ico` で α = 0 の場合。 -/
theorem eq_of_cos_eq_of_sin_eq_Ico_zero {θ θ' : ℝ} (hθ : θ ∈ Ico 0 (2 * π))
    (hθ' : θ' ∈ Ico 0 (2 * π)) (hc : cos θ = cos θ') (hs : sin θ = sin θ') : θ = θ' :=
  eq_of_cos_eq_of_sin_eq_Ico (α := 0) (by rwa [zero_add]) (by rwa [zero_add]) hc hs

/-- 範囲つきの極形式：x² + y² = t² ならば，α ≤ θ < α + 2π を満たす θ で
(x, y) = (t cos θ, t sin θ) と書ける（`exists_polar` の θ を 2π の整数倍ずらしてとり直す）。 -/
theorem exists_polar_Ico {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) (α : ℝ) :
    ∃ θ ∈ Ico α (α + 2 * π), x = t * cos θ ∧ y = t * sin θ := by
  obtain ⟨θ, hx, hy⟩ := exists_polar h
  refine ⟨toIcoMod two_pi_pos α θ, toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [toIcoMod, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  exact ⟨hx, hy⟩

/-- 範囲つきの極形式：x² + y² = t² ならば，α < θ ≤ α + 2π を満たす θ で
(x, y) = (t cos θ, t sin θ) と書ける。`exists_polar_Ico` の区間の端を入れ替えた形。 -/
theorem exists_polar_Ioc {x y t : ℝ} (h : x ^ 2 + y ^ 2 = t ^ 2) (α : ℝ) :
    ∃ θ ∈ Ioc α (α + 2 * π), x = t * cos θ ∧ y = t * sin θ := by
  obtain ⟨θ, hx, hy⟩ := exists_polar h
  refine ⟨toIocMod two_pi_pos α θ, toIocMod_mem_Ioc _ _ _, ?_⟩
  rw [toIocMod, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  exact ⟨hx, hy⟩

/-- 単位円周上の点の極形式：x² + y² = 1 ならば，α ≤ θ < α + 2π を満たす θ で
(x, y) = (cos θ, sin θ) と書ける。`exists_polar_Ico` で t = 1 の場合。 -/
theorem exists_cos_sin_Ico {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (α : ℝ) :
    ∃ θ ∈ Ico α (α + 2 * π), x = cos θ ∧ y = sin θ := by
  simpa using exists_polar_Ico (t := 1) (by rw [h, one_pow]) α

/-- 円周上の点の極形式：平面で中心 O，半径 r の円周上の点 X は，α ≤ θ < α + 2π を満たす θ で
X - O = r(cos θ, sin θ) と書ける。 -/
theorem exists_sub_eq_polar_fin_two {O X : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : dist X O = r)
    (α : ℝ) : ∃ θ ∈ Ico α (α + 2 * π), X - O = r • !₂[cos θ, sin θ] := by
  have h2 : (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 = r ^ 2 := by
    rw [← h, dist_sq_eq_fin_two]
  obtain ⟨θ, hθ, hx, hy⟩ := exists_polar_Ico h2 α
  refine ⟨θ, hθ, ?_⟩
  ext i
  fin_cases i
  · simpa using hx
  · simpa using hy

/-- 単位円周上の点の極形式：平面で原点を中心とする半径 1 の円周上の点 X は，α ≤ θ < α + 2π を
満たす θ で X = (cos θ, sin θ) と書ける。`exists_sub_eq_polar_fin_two` で O = 0，r = 1 の場合。 -/
theorem exists_eq_cos_sin_fin_two {X : EuclideanSpace ℝ (Fin 2)} (h : dist X 0 = 1) (α : ℝ) :
    ∃ θ ∈ Ico α (α + 2 * π), X = !₂[cos θ, sin θ] := by
  simpa using exists_sub_eq_polar_fin_two h α

/-- 単位円周上の点の偏角の範囲（y ≥ 0 の側）：x² + y² = 1，y ≥ 0 で，0 ≤ α ≤ β ≤ π，
cos β ≤ x ≤ cos α ならば，α ≤ θ ≤ β を満たす θ で (x, y) = (cos θ, sin θ) と書ける（θ = arccos x）。 -/
theorem exists_cos_sin_mem_Icc {x y α β : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hy : 0 ≤ y) (hα : 0 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ π) (h₁ : cos β ≤ x) (h₂ : x ≤ cos α) :
    ∃ θ ∈ Icc α β, x = cos θ ∧ y = sin θ := by
  have hx₁ : -1 ≤ x := (neg_one_le_cos β).trans h₁
  have hx₂ : x ≤ 1 := h₂.trans (cos_le_one α)
  refine ⟨arccos x, ⟨?_, ?_⟩, (cos_arccos hx₁ hx₂).symm, ?_⟩
  · calc α = arccos (cos α) := (arccos_cos hα (hαβ.trans hβ)).symm
      _ ≤ arccos x := arccos_le_arccos h₂
  · calc arccos x ≤ arccos (cos β) := arccos_le_arccos h₁
      _ = β := arccos_cos (hα.trans hαβ) hβ
  · rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, sqrt_sq hy]

/-- 単位円周上の点の偏角の範囲（x ≥ 0 の側）：x² + y² = 1，x ≥ 0 で，-π/2 ≤ α ≤ β ≤ π/2，
sin α ≤ y ≤ sin β ならば，α ≤ θ ≤ β を満たす θ で (x, y) = (cos θ, sin θ) と書ける（θ = arcsin y）。 -/
theorem exists_cos_sin_mem_Icc_of_cos_nonneg {x y α β : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hx : 0 ≤ x)
    (hα : -(π / 2) ≤ α) (hαβ : α ≤ β) (hβ : β ≤ π / 2) (h₁ : sin α ≤ y) (h₂ : y ≤ sin β) :
    ∃ θ ∈ Icc α β, x = cos θ ∧ y = sin θ := by
  have hy₁ : -1 ≤ y := (neg_one_le_sin α).trans h₁
  have hy₂ : y ≤ 1 := h₂.trans (sin_le_one β)
  refine ⟨arcsin y, ⟨?_, ?_⟩, ?_, (sin_arcsin hy₁ hy₂).symm⟩
  · calc α = arcsin (sin α) := (arcsin_sin hα (hαβ.trans hβ)).symm
      _ ≤ arcsin y := arcsin_le_arcsin h₁
  · calc arcsin y ≤ arcsin (sin β) := arcsin_le_arcsin h₂
      _ = β := arcsin_sin (hα.trans hαβ) hβ
  · rw [cos_arcsin, show 1 - y ^ 2 = x ^ 2 by linarith, sqrt_sq hx]

end

/-! ### 範囲を限った三角方程式・不等式 -/

section

open Set

/-- 三角方程式 cos θ = cos α の解：0 ≤ θ ≤ 2π，0 ≤ α ≤ π のとき，cos θ = cos α となるのは
θ = α または θ = 2π - α のとき（θ ≤ π なら cos の [0, π] での単射性，θ > π なら 2π - θ に移す）。 -/
theorem cos_eq_cos_iff_Icc {θ α : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hα : α ∈ Icc 0 π) :
    cos θ = cos α ↔ θ = α ∨ θ = 2 * π - α := by
  constructor
  · intro h
    rcases le_or_gt θ π with hθπ | hθπ
    · exact Or.inl (injOn_cos ⟨hθ.1, hθπ⟩ hα h)
    · right
      have : 2 * π - θ = α :=
        injOn_cos ⟨by linarith [hθ.2], by linarith⟩ hα (by rw [cos_two_pi_sub, h])
      linarith
  · rintro (rfl | rfl)
    · rfl
    · exact cos_two_pi_sub α

/-- 三角方程式 cos θ = c の解：0 ≤ θ ≤ 2π，-1 ≤ c ≤ 1 のとき，cos θ = c となるのは
θ = arccos c または θ = 2π - arccos c のとき（`cos_eq_cos_iff_Icc` で α = arccos c の場合）。 -/
theorem cos_eq_iff_arccos_Icc {θ c : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hc : c ∈ Icc (-1) 1) :
    cos θ = c ↔ θ = arccos c ∨ θ = 2 * π - arccos c := by
  conv_lhs => rw [← cos_arccos hc.1 hc.2]
  exact cos_eq_cos_iff_Icc hθ ⟨arccos_nonneg c, arccos_le_pi c⟩

/-- 三角方程式 sin θ = sin α の解：-π/2 ≤ θ ≤ 3π/2，-π/2 ≤ α ≤ π/2 のとき，sin θ = sin α と
なるのは θ = α または θ = π - α のとき（θ ≤ π/2 なら sin の [-π/2, π/2] での単射性，θ > π/2 なら
π - θ に移す）。 -/
theorem sin_eq_sin_iff_Icc {θ α : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (3 * π / 2))
    (hα : α ∈ Icc (-(π / 2)) (π / 2)) : sin θ = sin α ↔ θ = α ∨ θ = π - α := by
  constructor
  · intro h
    rcases le_or_gt θ (π / 2) with hθπ | hθπ
    · exact Or.inl (injOn_sin ⟨hθ.1, hθπ⟩ hα h)
    · right
      have : π - θ = α :=
        injOn_sin ⟨by linarith [hθ.2], by linarith⟩ hα (by rw [sin_pi_sub, h])
      linarith
  · rintro (rfl | rfl)
    · rfl
    · exact sin_pi_sub α

/-- 三角方程式 sin θ = k の解：-π/2 ≤ θ ≤ 3π/2，-1 ≤ k ≤ 1 のとき，sin θ = k となるのは
θ = arcsin k または θ = π - arcsin k のとき（`sin_eq_sin_iff_Icc` で α = arcsin k の場合）。 -/
theorem sin_eq_iff_arcsin_Icc {θ k : ℝ} (hθ : θ ∈ Icc (-(π / 2)) (3 * π / 2))
    (hk : k ∈ Icc (-1) 1) : sin θ = k ↔ θ = arcsin k ∨ θ = π - arcsin k := by
  conv_lhs => rw [← sin_arcsin hk.1 hk.2]
  exact sin_eq_sin_iff_Icc hθ ⟨neg_pi_div_two_le_arcsin k, arcsin_le_pi_div_two k⟩

/-- 三角方程式 cos θ = cos α の解（n 周分）：0 ≤ θ ≤ 2nπ，0 ≤ α ≤ π のとき，cos θ = cos α となるのは
θ = 2kπ + α または θ = 2(k + 1)π - α（k = 0, 1, …, n - 1）のとき。θ を 2kπ だけずらして1周分の
`cos_eq_cos_iff_Icc`（n = 1 の場合）に帰着する。 -/
theorem cos_eq_cos_iff_Icc_mul {n : ℕ} (hn : 1 ≤ n) {θ α : ℝ}
    (hθ : θ ∈ Icc 0 (2 * n * π)) (hα : α ∈ Icc 0 π) :
    cos θ = cos α ↔ ∃ k < n, θ = 2 * k * π + α ∨ θ = 2 * (k + 1) * π - α := by
  constructor
  · intro h
    obtain ⟨k, hk, h₁, h₂⟩ : ∃ k < n, 2 * k * π ≤ θ ∧ θ ≤ 2 * (k + 1) * π := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨0, one_pos, by simpa using hθ.1, by simpa using hθ.2⟩
      | succ m _ ih =>
        rcases le_total θ (2 * m * π) with h' | h'
        · obtain ⟨k, hk, hk'⟩ := ih ⟨hθ.1, h'⟩
          exact ⟨k, hk.trans m.lt_succ_self, hk'⟩
        · exact ⟨m, m.lt_succ_self, h', by simpa using hθ.2⟩
    have hc : cos (θ - 2 * k * π) = cos α := by
      rw [← h, show θ - 2 * k * π = θ - k * (2 * π) by ring, cos_sub_nat_mul_two_pi]
    refine ⟨k, hk, ?_⟩
    rcases (cos_eq_cos_iff_Icc ⟨by linarith, by linarith⟩ hα).1 hc with h' | h'
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨k, -, rfl | rfl⟩
    · rw [show 2 * k * π + α = α + k * (2 * π) by ring, cos_add_nat_mul_two_pi]
    · rw [show 2 * (k + 1) * π - α = (k + 1 : ℕ) * (2 * π) - α by push_cast; ring,
        cos_nat_mul_two_pi_sub]

/-- 三角方程式 sin θ = sin α の解（n 周分）：-π/2 ≤ θ ≤ -π/2 + 2nπ，-π/2 ≤ α ≤ π/2 のとき，
sin θ = sin α となるのは θ = 2kπ + α または θ = (2k + 1)π - α（k = 0, 1, …, n - 1）のとき。
`cos_eq_cos_iff_Icc_mul` を θ + π/2，α + π/2 に使ったもの。n = 1 の場合が `sin_eq_sin_iff_Icc`。 -/
theorem sin_eq_sin_iff_Icc_mul {n : ℕ} (hn : 1 ≤ n) {θ α : ℝ}
    (hθ : θ ∈ Icc (-(π / 2)) (-(π / 2) + 2 * n * π)) (hα : α ∈ Icc (-(π / 2)) (π / 2)) :
    sin θ = sin α ↔ ∃ k < n, θ = 2 * k * π + α ∨ θ = (2 * k + 1) * π - α := by
  have h := cos_eq_cos_iff_Icc_mul hn (θ := θ + π / 2) (α := α + π / 2)
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith [hα.1], by linarith [hα.2]⟩
  rw [cos_add_pi_div_two, cos_add_pi_div_two, neg_inj] at h
  rw [h]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
    constructor <;> intro h <;> linarith

/-- 三角方程式 tan x = tan y の解：cos x ≠ 0，cos y ≠ 0 のとき，tan x = tan y となるのは
x = y + kπ（k は整数）のとき（tan x = tan y は sin(x - y) = 0 と同値）。 -/
theorem tan_eq_tan_iff {x y : ℝ} (hx : cos x ≠ 0) (hy : cos y ≠ 0) :
    tan x = tan y ↔ ∃ k : ℤ, x = y + k * π := by
  constructor
  · intro h
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_eq_div_iff hx hy] at h
    have : sin (x - y) = 0 := by rw [sin_sub]; linarith
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 this
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact tan_add_int_mul_pi y k

/-- 三角不等式 sin θ ≤ sin α の解：0 ≤ θ ≤ π，0 ≤ α ≤ π/2 のとき，sin θ ≤ sin α となるのは
θ ≤ α または π - α ≤ θ のとき（sin は [0, π/2] で増加し，sin(π - θ) = sin θ）。 -/
theorem sin_le_sin_iff_Icc {θ α : ℝ} (hθ : θ ∈ Icc 0 π) (hα : α ∈ Icc 0 (π / 2)) :
    sin θ ≤ sin α ↔ θ ≤ α ∨ π - α ≤ θ := by
  obtain ⟨hθ₀, hθπ⟩ := hθ
  obtain ⟨hα₀, hα₁⟩ := hα
  constructor
  · intro h
    by_contra! hc
    -- α < θ < π - α なら sin θ > sin α
    rcases le_total θ (π / 2) with h' | h'
    · exact absurd h (not_le.2 (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h' hc.1))
    · rw [← sin_pi_sub θ] at h
      exact absurd h (not_le.2
        (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)))
  · rintro (h | h)
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα₁ h
    · rw [← sin_pi_sub θ]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα₁ (by linarith)

/-- 周期関数の1周期の範囲での個数：条件 P(x) が周期 T（T > 0）で繰り返すとき，幅 T の範囲
a ≤ x < a + T で P(x) を満たす x の個数は，範囲のとり方（a）によらない。a ≤ x < a + T の x を T の
整数倍だけずらして b ≤ x < b + T に移すと，1対1に対応する。 -/
theorem encard_Ico_eq_of_periodic {P : ℝ → Prop} {T : ℝ} (hT : 0 < T)
    (hP : ∀ x, P (x + T) ↔ P x) (a b : ℝ) :
    {x ∈ Ico a (a + T) | P x}.encard = {x ∈ Ico b (b + T) | P x}.encard := by
  have hper : Function.Periodic P T := fun x ↦ propext (hP x)
  have hmod (c x : ℝ) : P (toIcoMod hT c x) ↔ P x := by
    rw [toIcoMod, hper.sub_zsmul_eq]
  refine encard_congr
    ⟨fun x ↦ ⟨toIcoMod hT b x, toIcoMod_mem_Ico hT b x, (hmod b x).2 x.property.2⟩,
    fun x ↦ ⟨toIcoMod hT a x, toIcoMod_mem_Ico hT a x, (hmod a x).2 x.property.2⟩,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · ext
    simp only [toIcoMod_toIcoMod]
    exact (toIcoMod_eq_self hT).2 x.property.1
  · ext
    simp only [toIcoMod_toIcoMod]
    exact (toIcoMod_eq_self hT).2 x.property.1

/-- 三角方程式 sin x = t の解の個数（|t| < 1）：1周期の範囲 a ≤ x < a + 2π に2個。
`encard_Ico_eq_of_periodic` で範囲を -π/2 ≤ x < 3π/2 にとり直すと，解は x = arcsin t，π - arcsin t
（`sin_eq_iff_arcsin_Icc`）。 -/
theorem encard_sin_eq_of_abs_lt_one {t : ℝ} (ht : |t| < 1) (a : ℝ) :
    {x ∈ Ico a (a + 2 * π) | sin x = t}.encard = 2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  have h₃ := neg_pi_div_two_lt_arcsin.2 h₁
  have h₄ := arcsin_lt_pi_div_two.2 h₂
  rw [encard_Ico_eq_of_periodic two_pi_pos (fun x ↦ by rw [sin_add_two_pi]) a (-(π / 2)),
    encard_eq_two]
  refine ⟨arcsin t, π - arcsin t, by linarith, Set.ext fun x ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact (sin_eq_iff_arcsin_Icc ⟨hx.1, by linarith [hx.2]⟩ ⟨h₁.le, h₂.le⟩).1 h
  · intro h
    have hx : x ∈ Ico (-(π / 2)) (-(π / 2) + 2 * π) := by
      rcases h with rfl | rfl <;> constructor <;> linarith
    exact ⟨hx, (sin_eq_iff_arcsin_Icc ⟨hx.1, by linarith [hx.2]⟩ ⟨h₁.le, h₂.le⟩).2 h⟩

/-- 三角方程式 sin x = t の解の個数（|t| = 1）：1周期の範囲 a ≤ x < a + 2π に1個。
`encard_Ico_eq_of_periodic` で範囲を -π/2 ≤ x < 3π/2 にとり直すと，解は t = 1 なら x = π/2，
t = -1 なら x = -π/2。 -/
theorem encard_sin_eq_of_abs_eq_one {t : ℝ} (ht : |t| = 1) (a : ℝ) :
    {x ∈ Ico a (a + 2 * π) | sin x = t}.encard = 1 := by
  have hπ := pi_pos
  rw [encard_Ico_eq_of_periodic two_pi_pos (fun x ↦ by rw [sin_add_two_pi]) a (-(π / 2)),
    encard_eq_one]
  refine ⟨arcsin t, Set.ext fun x ↦ ?_⟩
  simp only [mem_ofPred_eq, mem_singleton_iff]
  have hiff (hx : x ∈ Ico (-(π / 2)) (-(π / 2) + 2 * π)) :=
    sin_eq_iff_arcsin_Icc (k := t) ⟨hx.1, by linarith [hx.2]⟩ (abs_le.1 ht.le)
  rcases (abs_eq zero_le_one).1 ht with rfl | rfl
  · rw [arcsin_one] at hiff ⊢
    refine ⟨fun ⟨hx, h⟩ ↦ ((hiff hx).1 h).elim id fun h ↦ by linarith, ?_⟩
    rintro rfl
    exact ⟨⟨by linarith, by linarith⟩, sin_pi_div_two⟩
  · rw [arcsin_neg_one] at hiff ⊢
    refine ⟨fun ⟨hx, h⟩ ↦ ((hiff hx).1 h).elim id fun h ↦ by linarith [hx.2], ?_⟩
    rintro rfl
    exact ⟨⟨le_rfl, by linarith⟩, by rw [sin_neg, sin_pi_div_two]⟩

/-- cos x = sin(x + π/2) なので，a ≤ x < a + 2π での cos x = t の解の個数は，a + π/2 から始まる
1周期の範囲での sin x = t の解の個数に等しい。 -/
private theorem encard_cos_eq_encard_sin_eq (t a : ℝ) :
    {x ∈ Ico a (a + 2 * π) | cos x = t}.encard =
      {x ∈ Ico (a + π / 2) (a + π / 2 + 2 * π) | sin x = t}.encard := by
  rw [← (add_left_injective (π / 2)).encard_image]
  congr 1
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨y, ⟨⟨h₁, h₂⟩, h⟩, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, by rw [sin_add_pi_div_two, h]⟩
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    exact ⟨x - π / 2, ⟨⟨by linarith, by linarith⟩, by rw [cos_sub_pi_div_two, h]⟩,
      sub_add_cancel _ _⟩

/-- 三角方程式 cos x = t の解の個数（|t| < 1）：1周期の範囲 a ≤ x < a + 2π に2個。
cos x = sin(x + π/2) なので，`encard_sin_eq_of_abs_lt_one` に帰着する。 -/
theorem encard_cos_eq_of_abs_lt_one {t : ℝ} (ht : |t| < 1) (a : ℝ) :
    {x ∈ Ico a (a + 2 * π) | cos x = t}.encard = 2 := by
  rw [encard_cos_eq_encard_sin_eq, encard_sin_eq_of_abs_lt_one ht]

/-- 三角方程式 cos x = t の解の個数（|t| = 1）：1周期の範囲 a ≤ x < a + 2π に1個。
cos x = sin(x + π/2) なので，`encard_sin_eq_of_abs_eq_one` に帰着する。 -/
theorem encard_cos_eq_of_abs_eq_one {t : ℝ} (ht : |t| = 1) (a : ℝ) :
    {x ∈ Ico a (a + 2 * π) | cos x = t}.encard = 1 := by
  rw [encard_cos_eq_encard_sin_eq, encard_sin_eq_of_abs_eq_one ht]

end

end NyushiMath
