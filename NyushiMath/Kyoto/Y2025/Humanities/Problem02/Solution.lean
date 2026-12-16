module

public import Mathlib

/-!
# 京都大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem02/README.md)

実数の組 (a, b) を `ℝ × ℝ` の点 (a, b) と同一視して図示する。
実数係数の2次式 f(x) は次数がちょうど 2 の `ℝ[X]` の元とし，x についての恒等式は
すべての実数 x で成り立つ等式として書く。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem02

open Polynomial

/-- 条件 (∗)：ある実数係数の2次式 f(x) と実数 c に対して，x についての恒等式
x⁴/8 + ax³ + bx² = f(f(x)) + c が成り立つ。 -/
def Cond (a b : ℝ) : Prop :=
  ∃ f : ℝ[X], f.natDegree = 2 ∧ ∃ c : ℝ, ∀ x : ℝ,
    1 / 8 * x ^ 4 + a * x ^ 3 + b * x ^ 2 = f.eval (f.eval x) + c

/-- 2次式 f は f(x) = px² + qx + r（p = f の x² の係数，q = x の係数，r = 定数項）と書ける。 -/
theorem eval_eq_of_natDegree_eq_two {f : ℝ[X]} (hf : f.natDegree = 2) (x : ℝ) :
    f.eval x = f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  rw [eval_eq_sum_range, hf]
  simp [Finset.sum_range_succ]
  ring

/-- f(x) = px² + qx + r のとき，
f(f(x)) = p³x⁴ + 2p²qx³ + (pq² + 2p²r + pq)x² + (2pqr + q²)x + pr² + qr + r。 -/
theorem eval_eval_eq {f : ℝ[X]} {p q r : ℝ} (hf : ∀ x, f.eval x = p * x ^ 2 + q * x + r)
    (x : ℝ) :
    f.eval (f.eval x) = p ^ 3 * x ^ 4 + 2 * p ^ 2 * q * x ^ 3 +
      (p * q ^ 2 + 2 * p ^ 2 * r + p * q) * x ^ 2 + (2 * p * q * r + q ^ 2) * x +
      (p * r ^ 2 + q * r + r) := by
  rw [hf, hf]
  ring

/-- 4次以下の多項式が恒等的に 0 ならば，係数はすべて 0（係数比較）。 -/
theorem coeffs_eq_zero_of_forall {A₄ A₃ A₂ A₁ A₀ : ℝ}
    (h : ∀ x : ℝ, A₄ * x ^ 4 + A₃ * x ^ 3 + A₂ * x ^ 2 + A₁ * x + A₀ = 0) :
    A₄ = 0 ∧ A₃ = 0 ∧ A₂ = 0 ∧ A₁ = 0 ∧ A₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  norm_num at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- x⁴ の係数比較から p³ = 1/8，よって p = 1/2。 -/
theorem eq_half_of_pow_three_eq {p : ℝ} (h : p ^ 3 = 1 / 8) : p = 1 / 2 := by
  have h' : (p - 1 / 2) * ((p + 1 / 4) ^ 2 + 3 / 16) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h' | h'
  · linarith
  · nlinarith [sq_nonneg (p + 1 / 4)]

/-- 恒等式 x⁴/8 + ax³ + bx² = f(f(x)) + c の係数比較から，p = 1/2，q = 2a，
r = 2(b - 2a² - a)，q(q + r) = 0。 -/
theorem coeffs_of_identity {a b p q r c : ℝ}
    (h : ∀ x : ℝ, 1 / 8 * x ^ 4 + a * x ^ 3 + b * x ^ 2 =
      p ^ 3 * x ^ 4 + 2 * p ^ 2 * q * x ^ 3 + (p * q ^ 2 + 2 * p ^ 2 * r + p * q) * x ^ 2 +
        (2 * p * q * r + q ^ 2) * x + (p * r ^ 2 + q * r + r) + c) :
    p = 1 / 2 ∧ q = 2 * a ∧ r = 2 * (b - 2 * a ^ 2 - a) ∧ q * (q + r) = 0 := by
  obtain ⟨h₄, h₃, h₂, h₁, -⟩ := coeffs_eq_zero_of_forall
    (A₄ := p ^ 3 - 1 / 8) (A₃ := 2 * p ^ 2 * q - a)
    (A₂ := p * q ^ 2 + 2 * p ^ 2 * r + p * q - b) (A₁ := 2 * p * q * r + q ^ 2)
    (A₀ := p * r ^ 2 + q * r + r + c) (fun x ↦ by linear_combination -(h x))
  have hp := eq_half_of_pow_three_eq (p := p) (by linarith)
  subst hp
  have hq : q = 2 * a := by linarith
  subst hq
  refine ⟨rfl, rfl, by linarith, by linear_combination h₁⟩

/-- 条件 (∗) を満たせば a = 0 または b = 2a²。 -/
theorem eq_zero_or_eq_of_cond {a b : ℝ} (h : Cond a b) : a = 0 ∨ b = 2 * a ^ 2 := by
  obtain ⟨f, hf, c, hc⟩ := h
  obtain ⟨-, hq, hr, hqr⟩ := coeffs_of_identity (fun x ↦ by
    rw [hc x, eval_eval_eq (eval_eq_of_natDegree_eq_two hf) x])
  rcases mul_eq_zero.1 hqr with h | h
  · left; linarith
  · right; nlinarith

/-- q(q + r) = 0 ならば，f(x) = x²/2 + qx + r，c = -(r²/2 + qr + r) として，
a = q/2，b = q²/2 + r/2 + q/2 は条件 (∗) を満たす。 -/
theorem cond_of_quadratic {q r : ℝ} (hqr : q * (q + r) = 0) :
    Cond (q / 2) (q ^ 2 / 2 + r / 2 + q / 2) := by
  refine ⟨C (1 / 2) * X ^ 2 + C q * X + C r, natDegree_quadratic (by norm_num),
    -(r ^ 2 / 2 + q * r + r), fun x ↦ ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination (-x) * hqr

/-- a = 0 のとき，b は任意（q = 0，r = 2b）。 -/
theorem cond_of_a_eq_zero (b : ℝ) : Cond 0 b := by
  have := cond_of_quadratic (q := 0) (r := 2 * b) (by ring)
  convert this using 2 <;> ring

/-- b = 2a² のとき，a は任意（q = 2a，r = -2a）。 -/
theorem cond_of_b_eq (a : ℝ) : Cond a (2 * a ^ 2) := by
  have := cond_of_quadratic (q := 2 * a) (r := -(2 * a)) (by ring)
  convert this using 2 <;> ring

/-- 条件 (∗) を満たす点 (a, b) 全体は，直線 a = 0 と放物線 b = 2a² の和集合である。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} = {p | p.1 = 0 ∨ p.2 = 2 * p.1 ^ 2} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq]
  refine ⟨eq_zero_or_eq_of_cond, ?_⟩
  rintro (rfl | rfl)
  · exact cond_of_a_eq_zero b
  · exact cond_of_b_eq a

namespace Alt.Symmetry

/-- 恒等式 x⁴/8 + ax³ + bx² = f(f(x)) + c の x⁴，x³ の係数比較から，p = 1/2，q = 2a。 -/
theorem coeffs_of_identity {a b p q r c : ℝ}
    (h : ∀ x : ℝ, 1 / 8 * x ^ 4 + a * x ^ 3 + b * x ^ 2 =
      p ^ 3 * x ^ 4 + 2 * p ^ 2 * q * x ^ 3 + (p * q ^ 2 + 2 * p ^ 2 * r + p * q) * x ^ 2 +
        (2 * p * q * r + q ^ 2) * x + (p * r ^ 2 + q * r + r) + c) :
    p = 1 / 2 ∧ q = 2 * a := by
  obtain ⟨h₄, h₃, -, -, -⟩ := coeffs_eq_zero_of_forall
    (A₄ := p ^ 3 - 1 / 8) (A₃ := 2 * p ^ 2 * q - a)
    (A₂ := p * q ^ 2 + 2 * p ^ 2 * r + p * q - b) (A₁ := 2 * p * q * r + q ^ 2)
    (A₀ := p * r ^ 2 + q * r + r + c) (fun x ↦ by linear_combination -(h x))
  have hp := eq_half_of_pow_three_eq (p := p) (by linarith)
  subst hp
  exact ⟨rfl, by linarith⟩

/-- f(x) = x²/2 + 2ax + r は f(x) = (1/2)(x + 2a)² + s（s = r - 2a²）と平方完成できる。 -/
theorem eval_eq_sq_add {f : ℝ[X]} {a r : ℝ}
    (hf : ∀ x, f.eval x = 1 / 2 * x ^ 2 + 2 * a * x + r) (x : ℝ) :
    f.eval x = 1 / 2 * (x + 2 * a) ^ 2 + (r - 2 * a ^ 2) := by
  rw [hf]
  ring

/-- f(x) = (1/2)(x + 2a)² + s のとき，f(f(x)) + c は u = x + 2a の偶関数：
x = -u - 2a と x = u - 2a での値が等しい。 -/
theorem eval_eval_neg {f : ℝ[X]} {a s : ℝ}
    (hf : ∀ x, f.eval x = 1 / 2 * (x + 2 * a) ^ 2 + s) (c u : ℝ) :
    f.eval (f.eval (-u - 2 * a)) + c = f.eval (f.eval (u - 2 * a)) + c := by
  have : f.eval (-u - 2 * a) = f.eval (u - 2 * a) := by
    rw [hf, hf]
    ring
  rw [this]

/-- 左辺 x⁴/8 + ax³ + bx² に x = u - 2a を代入すると，
u⁴/8 + (b - 3a²)u² + 4a(2a² - b)u + (4a²b - 6a⁴) となり，u の係数は 4a(2a² - b)。 -/
theorem lhs_eq (a b u : ℝ) :
    1 / 8 * (u - 2 * a) ^ 4 + a * (u - 2 * a) ^ 3 + b * (u - 2 * a) ^ 2 =
      1 / 8 * u ^ 4 + (b - 3 * a ^ 2) * u ^ 2 + 4 * a * (2 * a ^ 2 - b) * u +
        (4 * a ^ 2 * b - 6 * a ^ 4) := by
  ring

/-- 左辺も u = x + 2a の偶関数でなければならないので，u の係数 4a(2a² - b) は 0。 -/
theorem linear_coeff_eq_zero {a b : ℝ}
    (h : ∀ u : ℝ, 1 / 8 * (-u - 2 * a) ^ 4 + a * (-u - 2 * a) ^ 3 + b * (-u - 2 * a) ^ 2 =
      1 / 8 * (u - 2 * a) ^ 4 + a * (u - 2 * a) ^ 3 + b * (u - 2 * a) ^ 2) :
    4 * a * (2 * a ^ 2 - b) = 0 := by
  have h₁ := h 1
  rw [lhs_eq a b (-1), lhs_eq a b 1] at h₁
  linear_combination (-1 / 2) * h₁

/-- 条件 (∗) を満たせば a = 0 または b = 2a²。 -/
theorem eq_zero_or_eq_of_cond {a b : ℝ} (h : Cond a b) : a = 0 ∨ b = 2 * a ^ 2 := by
  obtain ⟨f, hf, c, hc⟩ := h
  have hf₂ := eval_eq_of_natDegree_eq_two hf
  obtain ⟨hp, hq⟩ := coeffs_of_identity (fun x ↦ by rw [hc x, eval_eval_eq hf₂ x])
  have hf' := eval_eq_sq_add (f := f) (a := a) (r := f.coeff 0) (fun x ↦ by
    rw [hf₂, hp, hq])
  have h₀ := linear_coeff_eq_zero (a := a) (b := b) (fun u ↦ by
    rw [hc, hc]
    exact eval_eval_neg hf' c u)
  rcases mul_eq_zero.1 h₀ with h₀ | h₀
  · left; linarith
  · right; linarith

/-- 別解（軸に関する対称性）：条件 (∗) を満たす点 (a, b) 全体は，
直線 a = 0 と放物線 b = 2a² の和集合である。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} = {p | p.1 = 0 ∨ p.2 = 2 * p.1 ^ 2} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq]
  refine ⟨eq_zero_or_eq_of_cond, ?_⟩
  rintro (rfl | rfl)
  · exact cond_of_a_eq_zero b
  · exact cond_of_b_eq a

end Alt.Symmetry

end NyushiMath.Kyoto.Y2025.Humanities.Problem02
