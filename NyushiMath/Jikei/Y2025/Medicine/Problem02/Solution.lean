module

public import Mathlib
import NyushiMath.Lib.Antiderivative

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem02/README.md)

(2) の被積分関数は 0 < x < 1，x > 1 で定義されるので，不定積分はこの2つの区間のそれぞれで考える
（積分定数は区間ごとにとる）。
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem02

open Set Real

/-- n ≧ 3，0 ≦ x ≦ 1 のとき 0 < log n ≦ log(x + n) ≦ log(n + 1)。 -/
theorem log_add_bounds {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < log n ∧ log n ≤ log (x + n) ∧ log (x + n) ≤ log (n + 1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨log_pos (by linarith), log_le_log (by linarith) (by linarith [hx.1]),
    log_le_log (by linarith [hx.1]) (by linarith [hx.2])⟩

/-- 定数 c ≠ 0 について ∫_0^1 x/c dx = 1/(2c)。 -/
theorem integral_div_const {c : ℝ} (hc : c ≠ 0) : ∫ x in (0 : ℝ)..1, x / c = 1 / (2 * c) := by
  rw [intervalIntegral.integral_div, integral_id]
  field_simp
  norm_num

/-- (1) 3 以上の自然数 n について 1/(2 log(n + 1)) ≦ ∫_0^1 x/log(x + n) dx ≦ 1/(2 log n)。 -/
theorem part1 (n : ℕ) (hn : 3 ≤ n) :
    1 / (2 * log (n + 1)) ≤ ∫ x in (0 : ℝ)..1, x / log (x + n) ∧
      ∫ x in (0 : ℝ)..1, x / log (x + n) ≤ 1 / (2 * log n) := by
  have hlog : ContinuousOn (fun x : ℝ ↦ x / log (x + n)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_id.div (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_) fun x hx ↦ ?_
    · have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [hx.1]
    · obtain ⟨h₀, h₁, _⟩ := log_add_bounds hn hx
      exact (h₀.trans_le h₁).ne'
  have hint (c : ℝ) : IntervalIntegrable (fun x : ℝ ↦ x / c) MeasureTheory.volume 0 1 :=
    (continuous_id.div_const c).intervalIntegrable 0 1
  have h₀ : 0 < log (n : ℝ) := (log_add_bounds hn (left_mem_Icc.2 zero_le_one)).1
  have h₁ : 0 < log ((n : ℝ) + 1) := h₀.trans_le
    (log_le_log (by exact_mod_cast (by lia : 0 < n)) (by linarith))
  rw [← integral_div_const h₀.ne', ← integral_div_const h₁.ne']
  constructor
  · refine intervalIntegral.integral_mono_on zero_le_one (hint _) hlog.intervalIntegrable
      fun x hx ↦ ?_
    obtain ⟨h₀, h₁, h₂⟩ := log_add_bounds hn hx
    exact div_le_div_of_nonneg_left hx.1 (h₀.trans_le h₁) h₂
  · refine intervalIntegral.integral_mono_on zero_le_one hlog.intervalIntegrable (hint _)
      fun x hx ↦ ?_
    obtain ⟨h₀, h₁, _⟩ := log_add_bounds hn hx
    exact div_le_div_of_nonneg_left hx.1 h₀ h₁

/-- (2) の不定積分を考える区間：0 < x < 1，x > 1。 -/
def domains : Set (Set ℝ) := {Ioo 0 1, Ioi 1}

/-- x > 0，x ≠ 1 で (-1/log x)' = 1/(x(log x)²)（(log x)'/(log x)² の形）。 -/
theorem hasDerivAt_neg_one_div_log {x : ℝ} (hx : 0 < x) (hx₁ : x ≠ 1) :
    HasDerivAt (fun x ↦ -(1 / log x)) (1 / (x * log x ^ 2)) x := by
  have hlog : log x ≠ 0 := log_ne_zero_of_pos_of_ne_one hx hx₁
  have h := ((hasDerivAt_log hx.ne').inv hlog).neg
  simp only [one_div]
  refine h.congr_deriv ?_
  field_simp

/-- (2) ∫ 1/(x(log x)²) dx = -1/log x + C（C は積分定数）：定義域の各区間 s で
F' = 1/(x(log x)²) となる F は -1/log x + C の形の関数に限る。 -/
theorem part2 (s : Set ℝ) (hs : s ∈ domains) (F : ℝ → ℝ) :
    (∀ x ∈ s, HasDerivAt F (1 / (x * log x ^ 2)) x) ↔
      ∃ C, ∀ x ∈ s, F x = -(1 / log x) + C := by
  rcases hs with rfl | rfl
  · exact NyushiMath.hasDerivAt_iff_exists_eq_add isOpen_Ioo isPreconnected_Ioo
      fun x hx ↦ hasDerivAt_neg_one_div_log hx.1 hx.2.ne
  · exact NyushiMath.hasDerivAt_iff_exists_eq_add isOpen_Ioi isPreconnected_Ioi
      fun x hx ↦ hasDerivAt_neg_one_div_log (zero_lt_one.trans hx) (ne_of_gt hx)

/-- (1) の各辺に 2/(k log k) > 0 を掛けると，k ≧ 3 のとき
1/(k log k log(k + 1)) ≦ 2/(k log k) ∫_0^1 x/log(x + k) dx ≦ 1/(k(log k)²)。 -/
theorem term_bounds {k : ℕ} (hk : 3 ≤ k) :
    1 / (k * log k * log (k + 1)) ≤
        2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ∧
      2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ≤ 1 / (k * log k ^ 2) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : 0 < log (k : ℝ) := log_pos (by linarith)
  have h₁ : 0 < log ((k : ℝ) + 1) := log_pos (by linarith)
  have hc : 0 ≤ 2 / (k * log k) := by positivity
  obtain ⟨hl, hu⟩ := part1 k hk
  constructor
  · calc 1 / (k * log k * log (k + 1)) = 2 / (k * log k) * (1 / (2 * log (k + 1))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hc
  · calc _ ≤ 2 / (k * log k) * (1 / (2 * log k)) := mul_le_mul_of_nonneg_left hu hc
      _ = 1 / (k * log k ^ 2) := by field_simp

/-- 1/(x(log x)²) は x ≧ 2 で減少する（x と log x が正で増加するから）。 -/
theorem antitoneOn_one_div_mul_log_sq :
    AntitoneOn (fun x : ℝ ↦ 1 / (x * log x ^ 2)) (Ici 2) := by
  intro x hx y _ hxy
  have hx₀ : 0 < x := two_pos.trans_le hx
  have hy₀ : 0 < y := hx₀.trans_le hxy
  have hlog : 0 < log x := log_pos (one_lt_two.trans_le hx)
  have hle : log x ≤ log y := log_le_log hx₀ hxy
  dsimp only
  gcongr

/-- (2) より，2 ≦ a ≦ b のとき ∫_a^b 1/(x(log x)²) dx = 1/log a - 1/log b。 -/
theorem integral_one_div_mul_log_sq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, 1 / (x * log x ^ 2) = 1 / log a - 1 / log b := by
  have hsub : uIcc a b ⊆ Ici 2 := by
    rw [uIcc_of_le hab]
    exact fun x hx ↦ ha.trans hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ -(1 / log x))
    (fun x hx ↦ ?_) (antitoneOn_one_div_mul_log_sq.mono hsub).intervalIntegrable]
  · ring
  · have hx₂ : 2 ≤ x := hsub hx
    exact hasDerivAt_neg_one_div_log (by linarith) (by linarith)

/-- 和と積分の比較：3 ≦ n ≦ m のとき
∑_{k=n}^m 1/(k(log k)²) ≦ ∫_{n-1}^m 1/(x(log x)²) dx
（k - 1 ≦ x ≦ k で 1/(k(log k)²) ≦ 1/(x(log x)²)）。 -/
theorem sum_le_integral {m n : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m) :
    ∑ k ∈ Finset.Icc n m, 1 / (k * log k ^ 2) ≤
      ∫ x in ((n : ℝ) - 1)..m, 1 / (x * log x ^ 2) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by lia⟩
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (by lia : 2 ≤ p)
  have h := AntitoneOn.sum_le_integral_Ico (by lia : p ≤ m)
    (antitoneOn_one_div_mul_log_sq.mono fun x hx ↦ hp.trans hx.1)
  rw [Finset.sum_Ico_add' (fun k : ℕ ↦ 1 / ((k : ℝ) * log k ^ 2)) p m 1] at h
  rwa [Nat.cast_add_one, add_sub_cancel_right, ← Finset.Ico_add_one_right_eq_Icc]

/-- t ≧ log(1 + t) で t = 1/k とすると，k > 0 のとき log(k + 1) - log k ≦ 1/k。 -/
theorem log_add_one_sub_log_le {k : ℝ} (hk : 0 < k) : log (k + 1) - log k ≤ 1 / k := by
  rw [← log_div (by linarith) hk.ne']
  calc log ((k + 1) / k) ≤ (k + 1) / k - 1 := log_le_sub_one_of_pos (by positivity)
    _ = 1 / k := by field_simp; ring

/-- k > 1 のとき 1/log k - 1/log(k + 1) ≦ 1/(k log k log(k + 1))。 -/
theorem one_div_log_sub_le {k : ℝ} (hk : 1 < k) :
    1 / log k - 1 / log (k + 1) ≤ 1 / (k * log k * log (k + 1)) := by
  have hk₀ : 0 < k := by linarith
  have h₀ : 0 < log k := log_pos hk
  have h₁ : 0 < log (k + 1) := log_pos (by linarith)
  calc 1 / log k - 1 / log (k + 1) = (log (k + 1) - log k) / (log k * log (k + 1)) := by
        field_simp
    _ ≤ 1 / k / (log k * log (k + 1)) := by
        gcongr
        exact log_add_one_sub_log_le hk₀
    _ = 1 / (k * log k * log (k + 1)) := by field_simp

/-- 隣どうしが消える和：3 ≦ n ≦ m のとき ∑_{k=n}^m (1/log k - 1/log(k + 1)) = 1/log n - 1/log(m + 1)。 -/
theorem sum_one_div_log_sub {m n : ℕ} (_hn : 3 ≤ n) (hnm : n ≤ m) :
    ∑ k ∈ Finset.Icc n m, (1 / log k - 1 / log (k + 1)) = 1 / log n - 1 / log (m + 1) := by
  have h := Finset.sum_Ico_sub (fun k : ℕ ↦ -(1 / log (k : ℝ))) (by lia : n ≤ m + 1)
  rw [Finset.Ico_add_one_right_eq_Icc] at h
  simp only [Nat.cast_add_one, neg_sub_neg] at h
  exact h

/-- (3) m ≧ n をみたす 3 以上の自然数 m，n について
1/log n - 1/log(m + 1) ≦ ∑_{k=n}^m 2/(k log k) ∫_0^1 x/log(x + k) dx ≦ 1/log(n - 1) - 1/log m。 -/
theorem part3 (m n : ℕ) (_hm : 3 ≤ m) (hn : 3 ≤ n) (hnm : n ≤ m) :
    1 / log n - 1 / log (m + 1) ≤
        ∑ k ∈ Finset.Icc n m, 2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ∧
      ∑ k ∈ Finset.Icc n m, 2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ≤
        1 / log ((n : ℝ) - 1) - 1 / log m := by
  constructor
  · rw [← sum_one_div_log_sub hn hnm]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk₃ : 3 ≤ k := hn.trans (Finset.mem_Icc.1 hk).1
    exact (one_div_log_sub_le (by exact_mod_cast (by lia : 1 < k))).trans (term_bounds hk₃).1
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    rw [← integral_one_div_mul_log_sq (by linarith) (by linarith)]
    exact (Finset.sum_le_sum fun k hk ↦
      (term_bounds (hn.trans (Finset.mem_Icc.1 hk).1)).2).trans (sum_le_integral hn hnm)

namespace Alt.Telescoping

/-- log x ≦ x - 1 で x = (k - 1)/k とすると，k > 1 のとき 1/k ≦ log k - log(k - 1)。 -/
theorem one_div_le_log_sub_log {k : ℝ} (hk : 1 < k) : 1 / k ≤ log k - log (k - 1) := by
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < k - 1 := by linarith
  have h := log_le_sub_one_of_pos (div_pos hk₁ hk₀)
  rw [log_div hk₁.ne' hk₀.ne', sub_div, div_self hk₀.ne'] at h
  linarith

/-- k > 2 のとき 1/(k(log k)²) ≦ 1/log(k - 1) - 1/log k（1/k ≦ log k - log(k - 1) と
1/log k ≦ 1/log(k - 1) による）。 -/
theorem one_div_mul_log_sq_le {k : ℝ} (hk : 2 < k) :
    1 / (k * log k ^ 2) ≤ 1 / log (k - 1) - 1 / log k := by
  have hk₀ : 0 < k := by linarith
  have h₀ : 0 < log (k - 1) := log_pos (by linarith)
  have h₁ : log (k - 1) ≤ log k := log_le_log (by linarith) (by linarith)
  have h₂ : 0 < log k := h₀.trans_le h₁
  have hd : 1 / k ≤ log k - log (k - 1) := one_div_le_log_sub_log (by linarith)
  calc 1 / (k * log k ^ 2) = 1 / k / (log k * log k) := by field_simp
    _ ≤ (log k - log (k - 1)) / (log (k - 1) * log k) :=
        div_le_div₀ ((by positivity : 0 ≤ 1 / k).trans hd) hd (by positivity) (by gcongr)
    _ = 1 / log (k - 1) - 1 / log k := by field_simp

/-- 隣どうしが消える和：3 ≦ n ≦ m のとき ∑_{k=n}^m (1/log(k - 1) - 1/log k) = 1/log(n - 1) - 1/log m。 -/
theorem sum_one_div_log_pred_sub {m n : ℕ} (_hn : 3 ≤ n) (hnm : n ≤ m) :
    ∑ k ∈ Finset.Icc n m, (1 / log ((k : ℝ) - 1) - 1 / log k) =
      1 / log ((n : ℝ) - 1) - 1 / log m := by
  have h := Finset.sum_Ico_sub (fun k : ℕ ↦ -(1 / log ((k : ℝ) - 1))) (by lia : n ≤ m + 1)
  rw [Finset.Ico_add_one_right_eq_Icc] at h
  simp only [Nat.cast_add_one, add_sub_cancel_right, neg_sub_neg] at h
  exact h

/-- (3) 別解（隣どうしが消える和）：m ≧ n をみたす 3 以上の自然数 m，n について
1/log n - 1/log(m + 1) ≦ ∑_{k=n}^m 2/(k log k) ∫_0^1 x/log(x + k) dx ≦ 1/log(n - 1) - 1/log m。 -/
theorem part3 (m n : ℕ) (_hm : 3 ≤ m) (hn : 3 ≤ n) (hnm : n ≤ m) :
    1 / log n - 1 / log (m + 1) ≤
        ∑ k ∈ Finset.Icc n m, 2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ∧
      ∑ k ∈ Finset.Icc n m, 2 / (k * log k) * ∫ x in (0 : ℝ)..1, x / log (x + k) ≤
        1 / log ((n : ℝ) - 1) - 1 / log m := by
  constructor
  · rw [← sum_one_div_log_sub hn hnm]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk₃ : 3 ≤ k := hn.trans (Finset.mem_Icc.1 hk).1
    exact (one_div_log_sub_le (by exact_mod_cast (by lia : 1 < k))).trans (term_bounds hk₃).1
  · rw [← sum_one_div_log_pred_sub hn hnm]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk₃ : 3 ≤ k := hn.trans (Finset.mem_Icc.1 hk).1
    exact (term_bounds hk₃).2.trans (one_div_mul_log_sq_le (by exact_mod_cast hk₃))

end Alt.Telescoping

end NyushiMath.Jikei.Y2025.Medicine.Problem02
