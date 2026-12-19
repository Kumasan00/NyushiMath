module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Humanities/Problem03/README.md)

f(x)，g(x) は `ℝ[X]` の元とし，「a_n ≠ 0 の n 次の式」を `f.natDegree = n` で表す
（n ≥ 1 なので，これは f の x^n の係数が 0 でなく，それより高い次の係数が 0 であることと同値）。
x の関数としては `f.eval` で表し，f'(x) はその導関数 `deriv f.eval x` とする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Humanities.Problem03

open Polynomial

/-- 条件：f(x) は a_n ≠ 0 の n 次の式，g(x) は b_m ≠ 0 の m 次の式で，すべての実数 x に対して
x f'(x) = 3{f(x) + g(x)} - 3，x^(n-m+1) g'(x) = 2{f(x) - g(x)} + 20x + 2 をみたす。 -/
def Cond (m n : ℕ) (f g : ℝ[X]) : Prop :=
  f.natDegree = n ∧ g.natDegree = m ∧
    ∀ x : ℝ, x * deriv f.eval x = 3 * (f.eval x + g.eval x) - 3 ∧
      x ^ (n - m + 1) * deriv g.eval x = 2 * (f.eval x - g.eval x) + 20 * x + 2

/-- 条件の2つの等式は，すべての実数 x で成り立つので，多項式としての等式
x f'(x) = 3{f(x) + g(x)} - 3，x^(n-m+1) g'(x) = 2{f(x) - g(x)} + 20x + 2 と同値。 -/
theorem cond_iff {m n : ℕ} {f g : ℝ[X]} :
    Cond m n f g ↔ f.natDegree = n ∧ g.natDegree = m ∧
      X * derivative f = C 3 * (f + g) - C 3 ∧
      X ^ (n - m + 1) * derivative g = C 2 * (f - g) + C 20 * X + C 2 := by
  unfold Cond
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [Polynomial.deriv]
  constructor
  · intro h
    refine ⟨Polynomial.funext fun x ↦ ?_, Polynomial.funext fun x ↦ ?_⟩
    · simpa using (h x).1
    · simpa using (h x).2
  · rintro ⟨h1, h2⟩ x
    constructor
    · simpa using congrArg (eval x) h1
    · simpa using congrArg (eval x) h2

/-- (1) x f'(x) = 3{f(x) + g(x)} - 3 の両辺の x^n の係数を比べると，n > m より
n a_n = 3 a_n で，a_n ≠ 0 なので n = 3。 -/
theorem eq_three_of_cond {m n : ℕ} {f g : ℝ[X]} (hm : 0 < m) (hmn : m < n)
    (h : Cond m n f g) : n = 3 := by
  obtain ⟨hf, hg, h1, -⟩ := cond_iff.1 h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc := congrArg (·.coeff (k + 1)) h1
  simp only [coeff_X_mul, coeff_derivative, coeff_sub, coeff_C_mul, coeff_add, coeff_C,
    Nat.add_one_ne_zero, ↓reduceIte, sub_zero] at hc
  have hgk : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hfk : f.coeff (k + 1) ≠ 0 := by
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    rw [← hf]
    exact leadingCoeff_ne_zero.2 hf0
  rw [hgk] at hc
  have : ((k : ℝ) + 1) = 3 := mul_left_cancel₀ hfk (by linarith)
  exact_mod_cast this

/-- (2) x f'(x) = 3{f(x) + g(x)} - 3 の係数を比べると，
g(x) = -a₂x²/3 - 2a₁x/3 + (1 - a₀)（g の 2 次以下の係数）。 -/
theorem coeff_g {f g : ℝ[X]} (h1 : X * derivative f = C 3 * (f + g) - C 3) :
    g.coeff 0 = 1 - f.coeff 0 ∧ g.coeff 1 = -2 / 3 * f.coeff 1 ∧
      g.coeff 2 = -1 / 3 * f.coeff 2 := by
  have h0 := congrArg (·.coeff 0) h1
  have h1' := congrArg (·.coeff 1) h1
  have h2 := congrArg (·.coeff 2) h1
  simp [coeff_derivative, coeff_C] at h0 h1' h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- (2) [1] m = 1 のとき，f(x) = 2x³ - 6x，g(x) = 4x + 1。 -/
theorem eq_of_cond_one {f g : ℝ[X]} (h : Cond 1 3 f g) :
    f = C 2 * X ^ 3 - C 6 * X ∧ g = C 4 * X + C 1 := by
  obtain ⟨hf, hg, h1, h2⟩ := cond_iff.1 h
  obtain ⟨hb0, hb1, hb2⟩ := coeff_g h1
  have e0 := congrArg (·.coeff 0) h2
  have e1 := congrArg (·.coeff 1) h2
  have e2 := congrArg (·.coeff 2) h2
  have e3 := congrArg (·.coeff 3) h2
  simp [coeff_X_pow_mul', coeff_derivative, coeff_C, coeff_X] at e0 e1 e2 e3
  -- x^3 g'(x) = 2{f(x) - g(x)} + 20x + 2 の係数を比べて a₀，a₁，a₂，a₃ を求める
  have hg3 : ∀ k, 2 ≤ k → g.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hf4 : ∀ k, 4 ≤ k → f.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hg2 := hg3 2 le_rfl
  have hg3' := hg3 3 (by norm_num)
  have ha0 : f.coeff 0 = 0 := by linarith
  have ha1 : f.coeff 1 = -6 := by linarith
  have ha2 : f.coeff 2 = 0 := by linarith
  have ha3 : f.coeff 3 = 2 := by linarith
  have hb0' : g.coeff 0 = 1 := by linarith
  have hb1' : g.coeff 1 = 4 := by linarith
  constructor
  · ext k
    rcases k with _ | _ | _ | _ | k
    · simp [ha0]
    · simp [ha1]
    · simp [ha2]
    · simp [ha3]
    · rw [hf4 _ (by omega)]
      simp
  · ext k
    rcases k with _ | _ | k
    · simp [hb0']
    · simp [hb1', coeff_one]
    · rw [hg3 _ (by omega)]
      simp [coeff_one]


/-- (2) [2] m = 2 のとき，f(x) = -x³/2 + 3x²/2 - 6x，g(x) = -x²/2 + 4x + 1。 -/
theorem eq_of_cond_two {f g : ℝ[X]} (h : Cond 2 3 f g) :
    f = C (-1 / 2) * X ^ 3 + C (3 / 2) * X ^ 2 - C 6 * X ∧
      g = C (-1 / 2) * X ^ 2 + C 4 * X + C 1 := by
  obtain ⟨hf, hg, h1, h2⟩ := cond_iff.1 h
  obtain ⟨hb0, hb1, hb2⟩ := coeff_g h1
  have e0 := congrArg (·.coeff 0) h2
  have e1 := congrArg (·.coeff 1) h2
  have e2 := congrArg (·.coeff 2) h2
  have e3 := congrArg (·.coeff 3) h2
  simp [coeff_X_pow_mul', coeff_derivative, coeff_C, coeff_X] at e0 e1 e2 e3
  -- x^2 g'(x) = 2{f(x) - g(x)} + 20x + 2 の係数を比べて a₀，a₁，a₂，a₃ を求める
  have hg3 : ∀ k, 3 ≤ k → g.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hf4 : ∀ k, 4 ≤ k → f.coeff k = 0 := fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  have hg3' := hg3 3 le_rfl
  have ha0 : f.coeff 0 = 0 := by linarith
  have ha1 : f.coeff 1 = -6 := by linarith
  have ha2 : f.coeff 2 = 3 / 2 := by linarith
  have ha3 : f.coeff 3 = -1 / 2 := by linarith
  have hb0' : g.coeff 0 = 1 := by linarith
  have hb1' : g.coeff 1 = 4 := by linarith
  have hb2' : g.coeff 2 = -1 / 2 := by linarith
  constructor
  · ext k
    rcases k with _ | _ | _ | _ | k
    · simp [ha0]
    · simp [ha1]
    · simp [ha2]
    · simp [ha3]
    · rw [hf4 _ (by omega)]
      simp
  · ext k
    rcases k with _ | _ | _ | k
    · simp [hb0']
    · simp [hb1', coeff_one]
    · simp [hb2', coeff_one]
    · rw [hg3 _ (by omega)]
      simp [coeff_one]

/-- m = 1 のとき，f(x) = 2x³ - 6x，g(x) = 4x + 1 は条件をみたす。 -/
theorem cond_one : Cond 1 3 (C 2 * X ^ 3 - C 6 * X) (C 4 * X + C 1) := by
  refine cond_iff.2 ⟨by compute_degree!, by compute_degree!, Polynomial.funext fun x ↦ ?_,
    Polynomial.funext fun x ↦ ?_⟩ <;>
  · simp
    ring

/-- m = 2 のとき，f(x) = -x³/2 + 3x²/2 - 6x，g(x) = -x²/2 + 4x + 1 は条件をみたす。 -/
theorem cond_two : Cond 2 3 (C (-1 / 2) * X ^ 3 + C (3 / 2) * X ^ 2 - C 6 * X)
    (C (-1 / 2) * X ^ 2 + C 4 * X + C 1) := by
  refine cond_iff.2 ⟨by compute_degree!, by compute_degree!, Polynomial.funext fun x ↦ ?_,
    Polynomial.funext fun x ↦ ?_⟩ <;>
  · simp
    ring

/-- (1) n > m ≥ 1 で条件をみたす f(x)，g(x) が存在するのは n = 3 のときに限る。 -/
theorem part1 (n : ℕ) : (∃ (m : ℕ) (f g : ℝ[X]), 0 < m ∧ m < n ∧ Cond m n f g) ↔ n = 3 := by
  constructor
  · rintro ⟨m, f, g, hm, hmn, h⟩
    exact eq_three_of_cond hm hmn h
  · rintro rfl
    exact ⟨1, _, _, one_pos, by norm_num, cond_one⟩

/-- (2) 条件をみたす f(x)，g(x) は，n = 3 で，m = 1 のとき f(x) = 2x³ - 6x，g(x) = 4x + 1，
m = 2 のとき f(x) = -x³/2 + 3x²/2 - 6x，g(x) = -x²/2 + 4x + 1 に限る。 -/
theorem part2 (m n : ℕ) (hm : 0 < m) (hmn : m < n) (f g : ℝ[X]) :
    Cond m n f g ↔
      n = 3 ∧
        ((m = 1 ∧ f = C 2 * X ^ 3 - C 6 * X ∧ g = C 4 * X + C 1) ∨
          (m = 2 ∧ f = C (-1 / 2) * X ^ 3 + C (3 / 2) * X ^ 2 - C 6 * X ∧
            g = C (-1 / 2) * X ^ 2 + C 4 * X + C 1)) := by
  constructor
  · intro h
    obtain rfl := eq_three_of_cond hm hmn h
    -- n = 3 > m ≥ 1 より m = 1, 2
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · exact ⟨rfl, Or.inl ⟨rfl, eq_of_cond_one h⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, eq_of_cond_two h⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact cond_one
    · exact cond_two

end NyushiMath.YNU.Y2026.Humanities.Problem03
