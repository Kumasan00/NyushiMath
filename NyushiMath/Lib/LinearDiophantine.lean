module

public import Mathlib

/-!
# 1次不定方程式の整数解

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- a，b が互いに素な整数のとき，ax = by の整数解は x = bk，y = ak（k は整数）。
- これから，ax + by = c の1つの解 (x₀, y₀) が分かれば，一般解は x = x₀ + bk，y = y₀ - ak。

Mathlib には，互いに素なら割り切れること（`IsCoprime.dvd_of_dvd_mul_left` など）だけがあり，
解を k で表す形はない。
-/

@[expose] public section

namespace NyushiMath

/-- 1次不定方程式 ax = by の整数解：a，b が互いに素な整数のとき，ax = by となるのは，
整数 k を用いて x = bk，y = ak と表されるとき。 -/
theorem eq_mul_and_eq_mul_iff_of_isCoprime {a b x y : ℤ} (h : IsCoprime a b) :
    a * x = b * y ↔ ∃ k : ℤ, x = b * k ∧ y = a * k := by
  obtain ⟨u, v, huv⟩ := h
  constructor
  · -- ua + vb = 1 を使うと k = uy + vx がとれる
    intro hxy
    exact ⟨u * y + v * x, by linear_combination u * hxy - x * huv,
      by linear_combination -v * hxy - y * huv⟩
  · rintro ⟨k, rfl, rfl⟩
    ring

/-- 1次不定方程式 ax + by = c の一般解：a，b が互いに素な整数で，(x₀, y₀) が
ax + by = ax₀ + by₀ の1つの解のとき，整数解は，整数 k を用いて x = x₀ + bk，y = y₀ - ak と
表されるもの。`eq_mul_and_eq_mul_iff_of_isCoprime` を a(x - x₀) = b(y₀ - y) に使う。 -/
theorem add_mul_eq_iff_of_isCoprime {a b x y x₀ y₀ : ℤ} (h : IsCoprime a b) :
    a * x + b * y = a * x₀ + b * y₀ ↔ ∃ k : ℤ, x = x₀ + b * k ∧ y = y₀ - a * k := by
  have := eq_mul_and_eq_mul_iff_of_isCoprime h (x := x - x₀) (y := y₀ - y)
  constructor
  · intro hxy
    obtain ⟨k, hx, hy⟩ := this.1 (by linear_combination hxy)
    exact ⟨k, by linear_combination hx, by linear_combination -hy⟩
  · rintro ⟨k, rfl, rfl⟩
    ring

/-- 1次不定方程式 ax + by = 0 の整数解：a，b が互いに素な整数のとき，ax + by = 0 となるのは，
整数 k を用いて x = bk，y = -ak と表されるとき。`add_mul_eq_iff_of_isCoprime` で
x₀ = y₀ = 0 の場合。 -/
theorem add_mul_eq_zero_iff_of_isCoprime {a b x y : ℤ} (h : IsCoprime a b) :
    a * x + b * y = 0 ↔ ∃ k : ℤ, x = b * k ∧ y = -a * k := by
  simpa [neg_mul] using add_mul_eq_iff_of_isCoprime h (x := x) (y := y) (x₀ := 0) (y₀ := 0)

end NyushiMath
