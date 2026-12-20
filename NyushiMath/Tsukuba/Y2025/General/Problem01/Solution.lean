module

public import Mathlib
import NyushiMath.Lib.Recurrence

/-!
# 筑波大学 2025年度入試 文理共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem01

open Real

/-- 数列 {aₙ} の条件：初項 a，公比 r の等比数列（a₁ = a，a_{n+1} = r aₙ (n = 1, 2, 3, …)）。 -/
def IsGeom (a r : ℝ) (s : ℕ → ℝ) : Prop :=
  s 1 = a ∧ ∀ n : ℕ, 1 ≤ n → s (n + 1) = r * s n

/-- 条件を満たす数列が存在する：aₙ = a rⁿ⁻¹ は条件を満たす。 -/
theorem exists_isGeom (a r : ℝ) : ∃ s, IsGeom a r s := by
  refine ⟨fun n ↦ a * r ^ (n - 1), by simp, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  ring

/-- 条件 (A)：初項 a，公比 r の等比数列 {aₙ} は，すべての正の整数 n について
tan a_{n+1} = tan 3aₙ を満たす。ただし，いずれの正の整数 n に対しても，aₙ および 3aₙ は
π/2 + kπ（k は整数）の形でない。 -/
def CondA (a r : ℝ) : Prop :=
  ∀ s : ℕ → ℝ, IsGeom a r s →
    (∀ n : ℕ, 1 ≤ n → tan (s (n + 1)) = tan (3 * s n)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ k : ℤ, s n ≠ π / 2 + k * π ∧ 3 * s n ≠ π / 2 + k * π

/-- 等比数列の一般項：a_{n+1} = a rⁿ。 -/
theorem IsGeom.eq {a r : ℝ} {s : ℕ → ℝ} (hs : IsGeom a r s) (n : ℕ) : s (n + 1) = a * r ^ n := by
  rw [← hs.1]
  exact NyushiMath.eq_mul_pow_of_succ (a := fun n ↦ s (n + 1)) (fun n ↦ hs.2 (n + 1) (by omega)) n

/-- x が π/2 + kπ の形でなければ cos x ≠ 0。 -/
theorem cos_ne_zero_of_forall_ne {x : ℝ} (h : ∀ k : ℤ, x ≠ π / 2 + k * π) : cos x ≠ 0 := by
  rw [Real.cos_ne_zero_iff]
  intro k hk
  exact h k (by rw [hk]; ring)

/-- 条件 (A) のもとで，すべての 0 以上の整数 n について tan a rⁿ⁺¹ = tan 3a rⁿ
（一般項 aₙ = a rⁿ⁻¹ を条件に代入したもの）。 -/
theorem CondA.tan_eq {a r : ℝ} (h : CondA a r) (n : ℕ) :
    tan (a * r ^ (n + 1)) = tan (3 * (a * r ^ n)) := by
  obtain ⟨s, hs⟩ := exists_isGeom a r
  have := (h s hs).1 (n + 1) (by omega)
  rwa [hs.eq, hs.eq] at this

/-- 条件 (A) のもとで，すべての 0 以上の整数 n について cos a rⁿ ≠ 0，cos 3a rⁿ ≠ 0
（tan a_n，tan 3aₙ が定義される）。 -/
theorem CondA.cos_ne_zero {a r : ℝ} (h : CondA a r) (n : ℕ) :
    cos (a * r ^ n) ≠ 0 ∧ cos (3 * (a * r ^ n)) ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_isGeom a r
  have := (h s hs).2 (n + 1) (by omega)
  rw [hs.eq] at this
  exact ⟨cos_ne_zero_of_forall_ne fun k ↦ (this k).1,
    cos_ne_zero_of_forall_ne fun k ↦ (this k).2⟩

/-- (1) 組 (a, r) が条件 (A) を満たすとき，tan ar = tan 3a かつ tan ar² = tan 3ar。 -/
theorem part1 (a r : ℝ) (h : CondA a r) :
    tan (a * r) = tan (3 * a) ∧ tan (a * r ^ 2) = tan (3 * a * r) := by
  have h₀ := h.tan_eq 0
  have h₁ := h.tan_eq 1
  simp only [zero_add, pow_one, pow_zero, mul_one] at h₀ h₁
  exact ⟨h₀, by rw [h₁, mul_assoc]⟩

/-- cos x ≠ 0，cos y ≠ 0 で tan x = tan y ならば，x = y + lπ となる整数 l がある。 -/
theorem exists_int_of_tan_eq_tan {x y : ℝ} (hx : cos x ≠ 0) (hy : cos y ≠ 0)
    (h : tan x = tan y) : ∃ l : ℤ, x = y + l * π := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hx hy] at h
  have : sin (x - y) = 0 := by rw [Real.sin_sub]; linarith
  obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 this
  exact ⟨l, by linarith⟩

/-- 条件 (A) のもとで，ar = 3a + ℓ₁π，ar² = 3ar + ℓ₂π となる整数 ℓ₁，ℓ₂ がある。 -/
theorem CondA.exists_int {a r : ℝ} (h : CondA a r) :
    ∃ l₁ l₂ : ℤ, a * r = 3 * a + l₁ * π ∧ a * r ^ 2 = 3 * a * r + l₂ * π := by
  obtain ⟨h₁, h₂⟩ := part1 a r h
  have c₀ := h.cos_ne_zero 0
  have c₁ := h.cos_ne_zero 1
  have c₂ := h.cos_ne_zero 2
  simp only [pow_zero, pow_one, mul_one] at c₀ c₁
  obtain ⟨l₁, hl₁⟩ := exists_int_of_tan_eq_tan c₁.1 c₀.2 h₁
  obtain ⟨l₂, hl₂⟩ := exists_int_of_tan_eq_tan c₂.1 (by rw [mul_assoc]; exact c₁.2) h₂
  exact ⟨l₁, l₂, hl₁, hl₂⟩

/-- ar = 3a + ℓ₁π，ar² = 3ar + ℓ₂π ならば ℓ₂ = rℓ₁。 -/
theorem l₂_eq {a r : ℝ} {l₁ l₂ : ℤ} (h₁ : a * r = 3 * a + l₁ * π)
    (h₂ : a * r ^ 2 = 3 * a * r + l₂ * π) : (l₂ : ℝ) = r * l₁ := by
  have : (l₂ : ℝ) * π = r * l₁ * π := by
    linear_combination r * h₁ - h₂
  exact mul_right_cancel₀ Real.pi_ne_zero this

/-- 有理数 q は π/2 + kπ（k は整数）の形でない（π は無理数）。 -/
theorem rat_ne (q : ℚ) (k : ℤ) : (q : ℝ) ≠ π / 2 + k * π := by
  intro h
  apply irrational_pi
  have hk : (2 * k + 1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : (2 * k + 1 : ℤ) ≠ 0)
  refine ⟨2 * q / (2 * k + 1), ?_⟩
  push_cast
  rw [h]
  field_simp
  ring

/-- (2) の仮定を満たす組が存在する：(a, r) = (1, 3)（a/π = 1/π は無理数）。 -/
theorem exists_condA_irrational : ∃ a r : ℝ, CondA a r ∧ Irrational (a / π) := by
  refine ⟨1, 3, fun s hs ↦ ⟨fun n hn ↦ ?_, fun n hn k ↦ ?_⟩, ?_⟩
  · rw [hs.2 n hn]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hs.eq]
    have h₁ := rat_ne (3 ^ m) k
    have h₂ := rat_ne (3 ^ (m + 1)) k
    push_cast at h₁ h₂
    exact ⟨by rwa [one_mul], by rwa [one_mul, ← pow_succ']⟩
  · rw [one_div]
    exact irrational_pi.inv

/-- (2) 組 (a, r) が条件 (A) を満たし，a/π が無理数ならば，r = 3。 -/
theorem part2 (a r : ℝ) (h : CondA a r) (ha : Irrational (a / π)) : r = 3 := by
  obtain ⟨l₁, l₂, h₁, h₂⟩ := h.exists_int
  have hl := l₂_eq h₁ h₂
  -- a/π は無理数なので a ≠ 0
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  by_contra hr
  have hr3 : r - 3 ≠ 0 := sub_ne_zero.2 hr
  -- r ≠ 3 なら ℓ₁ = a(r - 3)/π ≠ 0
  have hl₁ : (l₁ : ℝ) ≠ 0 := by
    intro h0
    have : a * (r - 3) = 0 := by rw [h0] at h₁; linear_combination h₁
    exact hr3 ((mul_eq_zero.1 this).resolve_left ha0)
  -- r = ℓ₂/ℓ₁ は有理数
  have hrq : (l₂ : ℝ) / l₁ = r := by rw [hl]; field_simp
  -- a/π = ℓ₁/(r - 3) は有理数
  have : ((l₁ / (l₂ / l₁ - 3) : ℚ) : ℝ) = a / π := by
    push_cast
    rw [hrq]
    field_simp
    linear_combination -h₁
  exact ha ⟨_, this⟩

/-- a = 2π/5 で ar = 3a + m₁π，ar² = 3ar + m₂π ならば，r = (5m₁ + 6)/2 かつ 2r² - 6r = 5m₂。 -/
theorem eqs_of_two_fifths {r : ℝ} {m₁ m₂ : ℤ} (h₁ : 2 / 5 * π * r = 3 * (2 / 5 * π) + m₁ * π)
    (h₂ : 2 / 5 * π * r ^ 2 = 3 * (2 / 5 * π) * r + m₂ * π) :
    r = (5 * m₁ + 6) / 2 ∧ 2 * r ^ 2 - 6 * r = 5 * m₂ := by
  have e₁ : (2 * r) * π = (5 * m₁ + 6) * π := by linear_combination 5 * h₁
  have e₂ : (2 * r ^ 2 - 6 * r) * π = (5 * m₂) * π := by linear_combination 5 * h₂
  have e₁ := mul_right_cancel₀ Real.pi_ne_zero e₁
  exact ⟨by linarith, mul_right_cancel₀ Real.pi_ne_zero e₂⟩

/-- r = (5m₁ + 6)/2 を 2r² - 6r = 5m₂ に代入すると 5m₁² + 6m₁ = 2m₂。 -/
theorem int_eq_of_two_fifths {r : ℝ} {m₁ m₂ : ℤ} (hr : r = (5 * m₁ + 6) / 2)
    (h : 2 * r ^ 2 - 6 * r = 5 * m₂) : 5 * m₁ ^ 2 + 6 * m₁ = 2 * m₂ := by
  subst hr
  have : ((5 * m₁ ^ 2 + 6 * m₁ : ℤ) : ℝ) = ((2 * m₂ : ℤ) : ℝ) := by
    push_cast
    linear_combination 2 / 5 * h
  exact_mod_cast this

/-- 5m₁² + 6m₁ = 2m₂ ならば m₁ は偶数（5m₁² が偶数だから）。 -/
theorem even_of_int_eq {m₁ m₂ : ℤ} (h : 5 * m₁ ^ 2 + 6 * m₁ = 2 * m₂) : Even m₁ := by
  have : Even (5 * m₁ ^ 2) := ⟨m₂ - 3 * m₁, by linear_combination h⟩
  rcases Int.even_mul.1 this with h5 | h5
  · exact absurd h5 (by decide)
  · exact (Int.even_pow.1 h5).1

/-- (3) 組 (2π/5, r) が条件 (A) を満たすならば，r は整数。 -/
theorem part3 (r : ℝ) (h : CondA (2 / 5 * π) r) : ∃ m : ℤ, r = m := by
  obtain ⟨m₁, m₂, h₁, h₂⟩ := h.exists_int
  obtain ⟨hr, h'⟩ := eqs_of_two_fifths h₁ h₂
  obtain ⟨j, rfl⟩ := even_of_int_eq (int_eq_of_two_fifths hr h')
  -- m₁ = 2j なので r = (5m₁ + 6)/2 = 5j + 3
  exact ⟨5 * j + 3, by rw [hr]; push_cast; ring⟩

/-- 整数 N に対して，(2N/5)π は π/2 + kπ（k は整数）の形でない（4N は偶数，5 + 10k は奇数）。 -/
theorem two_fifths_pi_mul_ne (N k : ℤ) : 2 / 5 * π * N ≠ π / 2 + k * π := by
  intro h
  have e : ((4 * N : ℤ) : ℝ) * π = ((5 + 10 * k : ℤ) : ℝ) * π := by
    push_cast
    linear_combination 10 * h
  have := mul_right_cancel₀ Real.pi_ne_zero e
  have : 4 * N = 5 + 10 * k := by exact_mod_cast this
  omega

/-- r が整数で，すべての 0 以上の整数 n について tan (2π/5)rⁿ⁺¹ = tan 3(2π/5)rⁿ ならば，
組 (2π/5, r) は条件 (A) を満たす。 -/
theorem condA_of_int {r : ℤ}
    (htan : ∀ n : ℕ, tan (2 / 5 * π * r ^ (n + 1)) = tan (3 * (2 / 5 * π * r ^ n))) :
    CondA (2 / 5 * π) r := by
  intro s hs
  refine ⟨fun n hn ↦ ?_, fun n hn k ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hs.eq, hs.eq]
    exact htan m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hs.eq]
    have h₁ := two_fifths_pi_mul_ne (r ^ m) k
    have h₂ := two_fifths_pi_mul_ne (3 * r ^ m) k
    push_cast at h₁ h₂
    exact ⟨h₁, by convert h₂ using 1; ring⟩

/-- 組 (2π/5, 3) は条件 (A) を満たす：a_{n+1} = 3aₙ。 -/
theorem condA_three : CondA (2 / 5 * π) 3 := by
  have := condA_of_int (r := 3) fun n ↦ by
    push_cast
    rw [pow_succ]
    ring_nf
  exact_mod_cast this

/-- 組 (2π/5, 8) は条件 (A) を満たす：a_{n+1} - 3aₙ = 2π・8ⁿ⁻¹ は π の整数倍。 -/
theorem condA_eight : CondA (2 / 5 * π) 8 := by
  have := condA_of_int (r := 8) fun n ↦ by
    have e : 2 / 5 * π * ((8 : ℤ) : ℝ) ^ (n + 1) =
        3 * (2 / 5 * π * ((8 : ℤ) : ℝ) ^ n) + ((2 * 8 ^ n : ℤ) : ℝ) * π := by
      push_cast
      ring
    rw [e, Real.tan_add_int_mul_pi]
  exact_mod_cast this

/-- (4) 1 ≤ r ≤ 10 で組 (2π/5, r) が条件 (A) を満たす r は，r = 3，8。 -/
theorem part4 : {r : ℝ | 1 ≤ r ∧ r ≤ 10 ∧ CondA (2 / 5 * π) r} = {3, 8} := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h10, h⟩
    -- (3) より r は整数で，5m₁ = 2(r - 3) から r - 3 は 5 の倍数
    obtain ⟨m, rfl⟩ := part3 r h
    obtain ⟨m₁, m₂, h₁, h₂⟩ := h.exists_int
    obtain ⟨hr, -⟩ := eqs_of_two_fifths h₁ h₂
    have hm : 2 * m = 5 * m₁ + 6 := by
      have : ((2 * m : ℤ) : ℝ) = ((5 * m₁ + 6 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h1' : 1 ≤ m := by exact_mod_cast h1
    have h10' : m ≤ 10 := by exact_mod_cast h10
    have : m = 3 ∨ m = 8 := by omega
    rcases this with rfl | rfl <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, by norm_num, condA_three⟩
    · exact ⟨by norm_num, by norm_num, condA_eight⟩

end NyushiMath.Tsukuba.Y2025.General.Problem01
