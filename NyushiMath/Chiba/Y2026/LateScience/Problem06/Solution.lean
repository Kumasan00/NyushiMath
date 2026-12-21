module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease

/-!
# 千葉大学 2026年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem06

open Real

/-- 曲線 C：(x² + y² + 2y)² - (x² + y²) = 0。 -/
def C : Set (ℝ × ℝ) := {p | (p.1 ^ 2 + p.2 ^ 2 + 2 * p.2) ^ 2 - (p.1 ^ 2 + p.2 ^ 2) = 0}

/-- (1) の対象：点 (r cos θ, r sin θ) が C 上の点であるような正の実数 r の個数。 -/
noncomputable def N (θ : ℝ) : ℕ∞ := {r : ℝ | 0 < r ∧ (r * cos θ, r * sin θ) ∈ C}.encard

/-- r > 0 のとき，点 (r cos θ, r sin θ) が C 上にあるのは r = 1 - 2 sin θ または
r = -1 - 2 sin θ のとき（C の極方程式）。 -/
theorem mem_C_iff {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (r * cos θ, r * sin θ) ∈ C ↔ r = 1 - 2 * sin θ ∨ r = -1 - 2 * sin θ := by
  have hcs : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  change ((r * cos θ) ^ 2 + (r * sin θ) ^ 2 + 2 * (r * sin θ)) ^ 2 -
      ((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = 0 ↔ _
  rw [hcs, show (r ^ 2 + 2 * (r * sin θ)) ^ 2 - r ^ 2 =
    r ^ 2 * ((r - (1 - 2 * sin θ)) * (r - (-1 - 2 * sin θ))) by ring,
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_iff_right (pow_ne_zero 2 hr.ne')

/-- -π/2 ≤ θ ≤ π/2 のとき，sin θ < 1/2 となるのは θ < π/6 のとき。 -/
theorem sin_lt_half_iff {θ : ℝ} (h₁ : -(π / 2) ≤ θ) (h₂ : θ ≤ π / 2) :
    sin θ < 1 / 2 ↔ θ < π / 6 := by
  rw [← sin_pi_div_six]
  exact strictMonoOn_sin.lt_iff_lt ⟨h₁, h₂⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- -π/2 ≤ θ ≤ π/2 のとき，sin θ < -1/2 となるのは θ < -π/6 のとき。 -/
theorem sin_lt_neg_half_iff {θ : ℝ} (h₁ : -(π / 2) ≤ θ) (h₂ : θ ≤ π / 2) :
    sin θ < -(1 / 2) ↔ θ < -(π / 6) := by
  rw [← sin_pi_div_six, ← sin_neg]
  exact strictMonoOn_sin.lt_iff_lt ⟨h₁, h₂⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- (1) -π/2 < θ < π/2 のとき，r の個数は，θ < -π/6 なら 2，-π/6 ≤ θ < π/6 なら 1，
π/6 ≤ θ なら 0。 -/
theorem part1 (θ : ℝ) (hθ₁ : -(π / 2) < θ) (hθ₂ : θ < π / 2) :
    N θ = if θ < -(π / 6) then 2 else if θ < π / 6 then 1 else 0 := by
  have hN : N θ = {r : ℝ | 0 < r ∧ (r = 1 - 2 * sin θ ∨ r = -1 - 2 * sin θ)}.encard := by
    unfold N
    congr 1
    ext r
    exact and_congr_right fun hr ↦ mem_C_iff hr θ
  have hs₁ := sin_lt_half_iff hθ₁.le hθ₂.le
  have hs₂ := sin_lt_neg_half_iff hθ₁.le hθ₂.le
  rw [hN]
  split_ifs with h₁ h₂
  · -- sin θ < -1/2：r = 1 - 2 sin θ，-1 - 2 sin θ はどちらも正で，相異なる
    have hs := hs₂.2 h₁
    have : {r : ℝ | 0 < r ∧ (r = 1 - 2 * sin θ ∨ r = -1 - 2 * sin θ)} =
        {1 - 2 * sin θ, -1 - 2 * sin θ} := by
      ext r
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rcases h with rfl | rfl <;> linarith
    rw [this, Set.encard_pair (by linarith)]
  · -- -1/2 ≤ sin θ < 1/2：正のものは r = 1 - 2 sin θ だけ
    have hs := hs₁.2 h₂
    have hs' := not_lt.1 (mt hs₂.1 h₁)
    have : {r : ℝ | 0 < r ∧ (r = 1 - 2 * sin θ ∨ r = -1 - 2 * sin θ)} = {1 - 2 * sin θ} := by
      ext r
      constructor
      · rintro ⟨hr, rfl | rfl⟩
        · rfl
        · linarith
      · rintro rfl
        exact ⟨by linarith, Or.inl rfl⟩
    rw [this, Set.encard_singleton]
  · -- 1/2 ≤ sin θ：どちらも正でない
    have hs := not_lt.1 (mt hs₁.1 h₂)
    have : {r : ℝ | 0 < r ∧ (r = 1 - 2 * sin θ ∨ r = -1 - 2 * sin θ)} = ∅ := by
      ext r
      refine ⟨?_, fun h ↦ h.elim⟩
      rintro ⟨hr, rfl | rfl⟩ <;> linarith
    rw [this, Set.encard_empty]

/-- 点 P は C 上の点のうち x 座標が最大になる点。 -/
def IsP (P : ℝ × ℝ) : Prop := P ∈ C ∧ ∀ Q ∈ C, Q.1 ≤ P.1

/-- 5 < √33 < 6。 -/
theorem sqrt_bounds : 5 < √33 ∧ √33 < 6 :=
  ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- 証明用：曲線 r = 1 - 2 sin θ 上の点の x 座標 f(θ) = (1 - 2 sin θ) cos θ。 -/
noncomputable def f (θ : ℝ) : ℝ := (1 - 2 * sin θ) * cos θ

/-- 証明用：f が最大になる角 θ₀（sin θ₀ = (1 - √33)/8，-π/2 < θ₀ < π/2）。 -/
noncomputable def θ₀ : ℝ := arcsin ((1 - √33) / 8)

/-- sin θ₀ = (1 - √33)/8。 -/
theorem sin_θ₀ : sin θ₀ = (1 - √33) / 8 :=
  sin_arcsin (by linarith [sqrt_bounds.2]) (by linarith [sqrt_bounds.1])

/-- -π/2 < θ₀ < -π/6。 -/
theorem θ₀_mem : -(π / 2) < θ₀ ∧ θ₀ < -(π / 6) := by
  have h₁ : -(π / 2) < θ₀ := neg_pi_div_two_lt_arcsin.2 (by linarith [sqrt_bounds.2])
  refine ⟨h₁, (sin_lt_neg_half_iff h₁.le (arcsin_le_pi_div_two _)).1 ?_⟩
  rw [sin_θ₀]
  linarith [sqrt_bounds.1]

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- f'(θ) = 4 sin² θ - sin θ - 2。 -/
theorem hasDerivAt_f (θ : ℝ) : HasDerivAt f (4 * sin θ ^ 2 - sin θ - 2) θ := by
  have h : HasDerivAt f ((0 - 2 * cos θ) * cos θ + (1 - 2 * sin θ) * (-sin θ)) θ :=
    ((hasDerivAt_const θ (1 : ℝ)).sub ((hasDerivAt_sin θ).const_mul 2)).mul (hasDerivAt_cos θ)
  exact h.congr_deriv (by linear_combination (-2) * sin_sq_add_cos_sq θ)

/-- -π/2 ≤ θ ≤ θ₀ で f は増加（-π/2 < θ < θ₀ で sin θ < (1 - √33)/8 より f'(θ) > 0）。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Icc (-(π / 2)) θ₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_f.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  rw [(hasDerivAt_f θ).deriv]
  have hs : sin θ < sin θ₀ :=
    strictMonoOn_sin ⟨hθ.1.le, by linarith [hθ.2, θ₀_mem.2, pi_pos]⟩
      ⟨θ₀_mem.1.le, by linarith [θ₀_mem.2, pi_pos]⟩ hθ.2
  rw [sin_θ₀] at hs
  nlinarith [mul_pos (sub_pos.2 hs)
    (show 0 < (1 + √33) / 2 - 4 * sin θ by linarith [sqrt_bounds.1]),
    sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]

/-- θ₀ ≤ θ ≤ π/6 で f は減少（θ₀ < θ < π/6 で (1 - √33)/8 < sin θ < 1/2 より f'(θ) < 0）。 -/
theorem strictAntiOn_f : StrictAntiOn f (Set.Icc θ₀ (π / 6)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have h₁ : -(π / 2) ≤ θ := by linarith [hθ.1, θ₀_mem.1]
  have h₂ : θ ≤ π / 2 := by linarith [hθ.2, pi_pos]
  rw [(hasDerivAt_f θ).deriv]
  have hs : sin θ₀ < sin θ :=
    strictMonoOn_sin ⟨θ₀_mem.1.le, by linarith [θ₀_mem.2, pi_pos]⟩ ⟨h₁, h₂⟩ hθ.1
  have hs' : sin θ < 1 / 2 := (sin_lt_half_iff h₁ h₂).2 hθ.2
  rw [sin_θ₀] at hs
  nlinarith [mul_pos (sub_pos.2 hs)
    (show 0 < (1 + √33) / 2 - 4 * sin θ by linarith [sqrt_bounds.1]),
    sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]

/-- f(θ₀) > 0。 -/
theorem f_θ₀_pos : 0 < f θ₀ := by
  refine mul_pos ?_ (cos_pos_of_mem_Ioo ⟨θ₀_mem.1, by linarith [θ₀_mem.2, pi_pos]⟩)
  rw [sin_θ₀]
  linarith [sqrt_bounds.1]

/-- -π/2 < θ < π/2，θ ≠ θ₀ ならば f(θ) < f(θ₀)（増減表より，f は θ = θ₀ でのみ最大）。 -/
theorem f_lt {θ : ℝ} (h₁ : -(π / 2) < θ) (h₂ : θ < π / 2) (hne : θ ≠ θ₀) : f θ < f θ₀ := by
  rcases le_or_gt θ (π / 6) with h' | h'
  · exact NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc strictMonoOn_f strictAntiOn_f
      ⟨θ₀_mem.1.le, by linarith [θ₀_mem.2, pi_pos]⟩ ⟨h₁.le, h'⟩ hne
  · -- π/6 < θ < π/2 では 1 - 2 sin θ ≤ 0，cos θ ≥ 0 より f(θ) ≤ 0
    have hs : 1 / 2 ≤ sin θ := not_lt.1 (mt (sin_lt_half_iff h₁.le h₂.le).1 (not_lt.2 h'.le))
    have hc : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le h₁.le h₂.le
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc).trans_lt f_θ₀_pos

/-- x > 0 の点は，r > 0，-π/2 < θ < π/2 を用いて (r cos θ, r sin θ) と表せる（極座標）。 -/
theorem exists_polar {Q : ℝ × ℝ} (hQ : 0 < Q.1) :
    ∃ r θ : ℝ, 0 < r ∧ -(π / 2) < θ ∧ θ < π / 2 ∧ Q = (r * cos θ, r * sin θ) := by
  have hz : (⟨Q.1, Q.2⟩ : ℂ) ≠ 0 := fun h ↦ hQ.ne' (congrArg Complex.re h)
  have hre : 0 < (⟨Q.1, Q.2⟩ : ℂ).re := hQ
  have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  exact ⟨‖(⟨Q.1, Q.2⟩ : ℂ)‖, Complex.arg ⟨Q.1, Q.2⟩, norm_pos_iff.2 hz, harg.1, harg.2,
    Prod.ext (Complex.norm_mul_cos_arg ⟨Q.1, Q.2⟩).symm (Complex.norm_mul_sin_arg ⟨Q.1, Q.2⟩).symm⟩

/-- 点 (f(θ₀), (1 - 2 sin θ₀) sin θ₀)（r = 1 - 2 sin θ₀，θ = θ₀ の点）は C 上にある。 -/
theorem mem_C_θ₀ : (f θ₀, (1 - 2 * sin θ₀) * sin θ₀) ∈ C :=
  (mem_C_iff (r := 1 - 2 * sin θ₀) (by rw [sin_θ₀]; linarith [sqrt_bounds.1]) θ₀).2 (Or.inl rfl)

/-- C 上の点の x 座標は f(θ₀) 以下で，等号が成り立つ点は (f(θ₀), (1 - 2 sin θ₀) sin θ₀) に限る。 -/
theorem fst_lt_or_eq {Q : ℝ × ℝ} (hQ : Q ∈ C) :
    Q.1 < f θ₀ ∨ Q = (f θ₀, (1 - 2 * sin θ₀) * sin θ₀) := by
  rcases le_or_gt Q.1 0 with h | h
  · exact Or.inl (h.trans_lt f_θ₀_pos)
  obtain ⟨r, θ, hr, h₁, h₂, rfl⟩ := exists_polar h
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨h₁, h₂⟩
  have hle : f θ ≤ f θ₀ := by
    by_cases hθ : θ = θ₀
    · rw [hθ]
    · exact (f_lt h₁ h₂ hθ).le
  rcases (mem_C_iff hr θ).1 hQ with rfl | rfl
  · -- r = 1 - 2 sin θ：x 座標は f(θ)
    by_cases hθ : θ = θ₀
    · exact Or.inr (by rw [hθ]; rfl)
    · exact Or.inl (f_lt h₁ h₂ hθ)
  · -- r = -1 - 2 sin θ：x 座標は f(θ) より小さい
    refine Or.inl (lt_of_lt_of_le ?_ hle)
    change (-1 - 2 * sin θ) * cos θ < (1 - 2 * sin θ) * cos θ
    nlinarith

/-- (1 - 2 sin θ₀) sin θ₀ = -(15 + √33)/16。 -/
theorem snd_θ₀ : (1 - 2 * sin θ₀) * sin θ₀ = -(15 + √33) / 16 := by
  rw [sin_θ₀]
  linear_combination (-1 / 32) * sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)

/-- C 上の点のうち x 座標が最大になる点が存在する。 -/
theorem exists_isP : ∃ P, IsP P := by
  refine ⟨_, mem_C_θ₀, fun Q hQ ↦ ?_⟩
  rcases fst_lt_or_eq hQ with h | h
  · exact h.le
  · rw [h]

/-- (2) P の y 座標は -(15 + √33)/16。 -/
theorem part2 {P : ℝ × ℝ} (hP : IsP P) : P.2 = -(15 + √33) / 16 := by
  rcases fst_lt_or_eq hP.1 with h | h
  · exact absurd (hP.2 _ mem_C_θ₀) (not_le.2 h)
  · rw [h]
    exact snd_θ₀

/-- y に関する方程式 y⁴ + 4y³ + (3 + 2a)y² + 4ay + a² - a = 0 の実数解全体。 -/
def solutions (a : ℝ) : Set ℝ :=
  {y | y ^ 4 + 4 * y ^ 3 + (3 + 2 * a) * y ^ 2 + 4 * a * y + a ^ 2 - a = 0}

/-- f(θ₀)² = (207 + 33√33)/128。 -/
theorem f_θ₀_sq : f θ₀ ^ 2 = (207 + 33 * √33) / 128 := by
  rw [f, mul_pow, cos_sq', sin_θ₀]
  linear_combination ((-√33 ^ 2 - 4 * √33 + 33) / 1024) * sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)

/-- a = (207 + 33√33)/128 = f(θ₀)² のとき，y が方程式の解であることは，点 (f(θ₀), y) が C 上に
あること（C の式に x = f(θ₀) を代入したものが方程式になる）。 -/
theorem mem_solutions_iff (y : ℝ) :
    y ∈ solutions ((207 + 33 * √33) / 128) ↔ (f θ₀, y) ∈ C := by
  change _ = 0 ↔ (f θ₀ ^ 2 + y ^ 2 + 2 * y) ^ 2 - (f θ₀ ^ 2 + y ^ 2) = 0
  rw [f_θ₀_sq]
  constructor <;> intro h <;> linear_combination h

/-- a = (207 + 33√33)/128 のとき，方程式の実数解は y = -(15 + √33)/16 だけ。 -/
theorem solutions_eq : solutions ((207 + 33 * √33) / 128) = {-(15 + √33) / 16} := by
  ext y
  rw [mem_solutions_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases fst_lt_or_eq h with h' | h'
    · exact absurd h' (lt_irrefl _)
    · rw [← snd_θ₀]
      exact congrArg Prod.snd h'
  · rintro rfl
    rw [← snd_θ₀]
    exact mem_C_θ₀

/-- (3) a = (207 + 33√33)/128 は正の実数で，方程式はちょうど 1 つの実数解を持つ。 -/
theorem part3 :
    0 < (207 + 33 * √33) / 128 ∧ (solutions ((207 + 33 * √33) / 128)).encard = 1 := by
  refine ⟨by positivity, ?_⟩
  rw [solutions_eq, Set.encard_singleton]

namespace Alt.Factorization

/-- a = (207 + 33√33)/128 のとき，方程式の左辺は
(y + (15 + √33)/16)²(y² + (17 - √33)/8・y + (225 + 47√33)/128) と因数分解される。 -/
theorem quartic_eq (y : ℝ) :
    y ^ 4 + 4 * y ^ 3 + (3 + 2 * ((207 + 33 * √33) / 128)) * y ^ 2 +
        4 * ((207 + 33 * √33) / 128) * y + ((207 + 33 * √33) / 128) ^ 2 -
        (207 + 33 * √33) / 128 =
      (y + (15 + √33) / 16) ^ 2 * (y ^ 2 + (17 - √33) / 8 * y + (225 + 47 * √33) / 128) := by
  linear_combination
    (3 * y ^ 2 / 256 + (√33 - 81) * y / 2048 + (543 - 47 * √33) / 32768) *
      sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)

/-- 2次式 y² + (17 - √33)/8・y + (225 + 47√33)/128 = (y + (17 - √33)/16)² + (1 + √33)/2 は
常に正。 -/
theorem quadratic_pos (y : ℝ) : 0 < y ^ 2 + (17 - √33) / 8 * y + (225 + 47 * √33) / 128 := by
  nlinarith [sq_nonneg (y + (17 - √33) / 16), sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num),
    sqrt_bounds.1]

/-- a = (207 + 33√33)/128 のとき，方程式の実数解は y = -(15 + √33)/16 だけ。 -/
theorem solutions_eq : solutions ((207 + 33 * √33) / 128) = {-(15 + √33) / 16} := by
  ext y
  rw [Set.mem_singleton_iff]
  change _ = 0 ↔ _
  rw [quartic_eq, mul_eq_zero, or_iff_left (quadratic_pos y).ne', sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- x² = (207 + 33√33)/128 のとき，点 (x, y) が C 上にあるのは y = -(15 + √33)/16 のとき
（C の式に代入すると (3) の方程式になる）。 -/
theorem mem_C_iff_of_sq_eq {x : ℝ} (hx : x ^ 2 = (207 + 33 * √33) / 128) (y : ℝ) :
    (x, y) ∈ C ↔ y = -(15 + √33) / 16 := by
  rw [← Set.mem_singleton_iff, ← solutions_eq]
  change (x ^ 2 + y ^ 2 + 2 * y) ^ 2 - (x ^ 2 + y ^ 2) = 0 ↔ _ = 0
  rw [hx]
  constructor <;> intro h <;> linear_combination h

/-- C 上の点 (x, y) は x² ≤ (207 + 33√33)/128 を満たす。a = (207 + 33√33)/128，
F(X) = (X + y² + 2y)² - (X + y²) とおくと，F(a) ≥ 0 で，X > a ならば
F(X) - F(a) = (X - a)(X + a + 2(y + 1)² - 3) > 0 となり F(X) = 0 に反する。 -/
theorem fst_sq_le {Q : ℝ × ℝ} (hQ : Q ∈ C) : Q.1 ^ 2 ≤ (207 + 33 * √33) / 128 := by
  by_contra h
  have hQ' : (Q.1 ^ 2 + Q.2 ^ 2 + 2 * Q.2) ^ 2 - (Q.1 ^ 2 + Q.2 ^ 2) = 0 := hQ
  have hq := quartic_eq Q.2
  have hnn := mul_nonneg (sq_nonneg (Q.2 + (15 + √33) / 16)) (quadratic_pos Q.2).le
  have hp := mul_pos (sub_pos.2 (not_le.1 h))
    (show 0 < Q.1 ^ 2 + (207 + 33 * √33) / 128 + 2 * (Q.2 + 1) ^ 2 - 3 by
      nlinarith [sqrt_bounds.1, sq_nonneg (Q.2 + 1), sq_nonneg Q.1])
  linarith

/-- 点 (√((207 + 33√33)/128), -(15 + √33)/16) は C 上にある。 -/
theorem mem_C_sqrt : (√((207 + 33 * √33) / 128), -(15 + √33) / 16) ∈ C :=
  (mem_C_iff_of_sq_eq (sq_sqrt (by positivity)) _).2 rfl

/-- 別解（因数分解）：C 上の点のうち x 座標が最大になる点が存在する。 -/
theorem exists_isP : ∃ P, IsP P :=
  ⟨_, mem_C_sqrt, fun _ hQ ↦ (le_abs_self _).trans (abs_le_sqrt (fst_sq_le hQ))⟩

/-- (2) 別解（因数分解）：P の y 座標は -(15 + √33)/16。 -/
theorem part2 {P : ℝ × ℝ} (hP : IsP P) : P.2 = -(15 + √33) / 16 := by
  have h₁ : √((207 + 33 * √33) / 128) ≤ P.1 := hP.2 _ mem_C_sqrt
  have h₂ : (207 + 33 * √33) / 128 ≤ P.1 ^ 2 := by
    rw [← sq_sqrt (show (0 : ℝ) ≤ (207 + 33 * √33) / 128 by positivity)]
    exact pow_le_pow_left₀ (sqrt_nonneg _) h₁ 2
  exact (mem_C_iff_of_sq_eq (le_antisymm (fst_sq_le hP.1) h₂) P.2).1 hP.1

/-- (3) 別解（因数分解）：a = (207 + 33√33)/128 は正の実数で，方程式はちょうど 1 つの実数解を持つ。 -/
theorem part3 :
    0 < (207 + 33 * √33) / 128 ∧ (solutions ((207 + 33 * √33) / 128)).encard = 1 := by
  refine ⟨by positivity, ?_⟩
  rw [solutions_eq, Set.encard_singleton]

end Alt.Factorization

end NyushiMath.Chiba.Y2026.LateScience.Problem06
