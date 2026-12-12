module

public import Mathlib

/-!
# $a^2 + 2b^2 = c^2$ を満たす正の整数の組（東北大学 2026年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/WeightedPythagorean/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.WeightedPythagorean

/-- 条件：(a, b, c) は正の整数の組で，a² + 2b² = c² を満たす。 -/
def IsSolution (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + 2 * b ^ 2 = c ^ 2

/-- (1) (a, b, c) = (1, 2, 3) は a² + 2b² = c² を満たす正の整数の組である。 -/
theorem part1 : IsSolution 1 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 解 (a, b, c) を正の整数 k 倍した (ka, kb, kc) も解である。 -/
theorem isSolution_mul {a b c k : ℕ} (h : IsSolution a b c) (hk : 0 < k) :
    IsSolution (k * a) (k * b) (k * c) := by
  obtain ⟨ha, hb, hc, h⟩ := h
  refine ⟨Nat.mul_pos hk ha, Nat.mul_pos hk hb, Nat.mul_pos hk hc, ?_⟩
  calc (k * a) ^ 2 + 2 * (k * b) ^ 2 = k ^ 2 * (a ^ 2 + 2 * b ^ 2) := by ring
    _ = (k * c) ^ 2 := by rw [h]; ring

/-- (2) a² + 2b² = c² を満たす正の整数の組 (a, b, c) は無数に存在する。 -/
theorem part2 : {(a, b, c) : ℕ × ℕ × ℕ | IsSolution a b c}.Infinite := by
  -- (1, 2, 3) を k 倍した (k, 2k, 3k)（k = 1, 2, 3, …）はすべて解で，k ごとに異なる。
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n + 1) * 1, (n + 1) * 2, (n + 1) * 3)) ?_ ?_
  · intro m n hmn
    simp only [Prod.mk.injEq] at hmn
    omega
  · intro n
    exact isSolution_mul part1 n.succ_pos

/-- a² + 2b² = c² ならば a と c の偶奇は一致し，a + c は偶数である。 -/
theorem even_add_of_isSolution {a b c : ℕ} (h : IsSolution a b c) : Even (a + c) := by
  obtain ⟨-, -, -, h⟩ := h
  -- a² + c² = 2(a² + b²) は偶数。
  have h₂ : Even (a ^ 2 + c ^ 2) := ⟨a ^ 2 + b ^ 2, by rw [← h]; ring⟩
  rw [Nat.even_add, Nat.even_pow' two_ne_zero, Nat.even_pow' two_ne_zero] at h₂
  exact Nat.even_add.2 h₂

/-- a² + 2b² = c² ならば 2b² = (c - a)(c + a) は偶数どうしの積で 4 の倍数となり，b は
偶数である。 -/
theorem even_b_of_isSolution {a b c : ℕ} (h : IsSolution a b c) : Even b := by
  have hac := even_add_of_isSolution h
  obtain ⟨-, -, -, h⟩ := h
  -- 2b² = (c - a)(c + a) を整数で考える。
  have hfac : (2 * b ^ 2 : ℤ) = ((c : ℤ) - a) * ((c : ℤ) + a) := by
    have : ((a ^ 2 + 2 * b ^ 2 : ℕ) : ℤ) = ((c ^ 2 : ℕ) : ℤ) := by rw [h]
    push_cast at this
    linear_combination this
  -- c + a と c - a = (c + a) - 2a はともに偶数。
  obtain ⟨x, hx⟩ : Even ((c : ℤ) + a) := by
    have := (Int.even_natCast (a + c)).2 hac
    push_cast at this
    rwa [add_comm]
  obtain ⟨y, hy⟩ : Even ((c : ℤ) - a) := ⟨x - a, by linarith⟩
  -- よって 2b² = 4xy，b² = 2xy は偶数。
  have hb2 : (b ^ 2 : ℤ) = 2 * (x * y) := by
    have : (2 * b ^ 2 : ℤ) = 2 * (2 * (x * y)) := by rw [hfac, hx, hy]; ring
    linarith
  have : Even (b ^ 2) := by
    rw [← Int.even_natCast]
    push_cast
    exact ⟨x * y, by rw [hb2]; ring⟩
  exact (Nat.even_pow' two_ne_zero).1 this

/-- (2a', 2b', 2c') が解ならば，各成分を半分にした (a', b', c') も解である。 -/
theorem isSolution_of_two_mul {a b c : ℕ} (h : IsSolution (2 * a) (2 * b) (2 * c)) :
    IsSolution a b c := by
  obtain ⟨ha, hb, hc, h⟩ := h
  refine ⟨by omega, by omega, by omega, ?_⟩
  have : 4 * (a ^ 2 + 2 * b ^ 2) = 4 * c ^ 2 :=
    calc 4 * (a ^ 2 + 2 * b ^ 2) = (2 * a) ^ 2 + 2 * (2 * b) ^ 2 := by ring
      _ = (2 * c) ^ 2 := h
      _ = 4 * c ^ 2 := by ring
  omega

/-- (3) a² + 2b² = c² を満たす正の整数の組では a + c と b は偶数であり，さらに a と c が偶数
ならば b は 4 の倍数である。 -/
theorem part3 (a b c : ℕ) (h : IsSolution a b c) :
    (Even (a + c) ∧ Even b) ∧ (Even a ∧ Even c → 4 ∣ b) := by
  refine ⟨⟨even_add_of_isSolution h, even_b_of_isSolution h⟩, ?_⟩
  rintro ⟨⟨a', rfl⟩, ⟨c', rfl⟩⟩
  -- b = 2b' とおくと (a', b', c') も解なので，b' も偶数。
  obtain ⟨b', rfl⟩ := even_b_of_isSolution h
  rw [← two_mul, ← two_mul, ← two_mul] at h
  obtain ⟨k, rfl⟩ := even_b_of_isSolution (isSolution_of_two_mul h)
  exact ⟨k, by ring⟩

namespace Alt.Parametric

/-- n を正の整数とし，2n² < m² のとき，(m² - 2n², 2mn, m² + 2n²) は解である。 -/
theorem isSolution_param {m n : ℕ} (hn : 0 < n) (hmn : 2 * n ^ 2 < m ^ 2) :
    IsSolution (m ^ 2 - 2 * n ^ 2) (2 * m * n) (m ^ 2 + 2 * n ^ 2) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hmn
    · exact hm
  refine ⟨Nat.sub_pos_of_lt hmn, by positivity, by positivity, ?_⟩
  -- (m² - 2n²)² + 2(2mn)² = (m² + 2n²)² を整数で確かめる。
  have : ((m ^ 2 - 2 * n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - 2 * (n : ℤ) ^ 2 := by
    push_cast [hmn.le]
    ring
  zify
  rw [this]
  ring

/-- (2) 別解（パラメータ表示）：a² + 2b² = c² を満たす正の整数の組 (a, b, c) は無数に存在する。 -/
theorem part2 : {(a, b, c) : ℕ × ℕ × ℕ | IsSolution a b c}.Infinite := by
  -- n = 1，m = 2, 3, 4, … として (m² - 2, 2m, m² + 2) を作ると，b = 2m が m ごとに異なる。
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ((k + 2) ^ 2 - 2 * 1 ^ 2, 2 * (k + 2) * 1, (k + 2) ^ 2 + 2 * 1 ^ 2)) ?_ ?_
  · intro m n hmn
    simp only [Prod.mk.injEq] at hmn
    omega
  · intro k
    exact isSolution_param one_pos (by ring_nf; omega)

end Alt.Parametric

namespace Alt.Mod4

/-- 偶数の2乗は 4 で割り切れ，奇数の2乗を 4 で割った余りは 1 である。 -/
theorem sq_mod_four (n : ℕ) : (Even n ∧ n ^ 2 % 4 = 0) ∨ (Odd n ∧ n ^ 2 % 4 = 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    exact ⟨⟨m, rfl⟩, by rw [show (m + m) ^ 2 = 4 * m ^ 2 by ring]; omega⟩
  · right
    exact ⟨⟨m, rfl⟩, by rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]; omega⟩

/-- a² + 2b² = c² を 4 で割った余りで比べると，b は偶数で，a と c の偶奇は一致する。 -/
theorem even_of_mod_four {a b c : ℕ} (h : IsSolution a b c) : Even (a + c) ∧ Even b := by
  obtain ⟨-, -, -, h⟩ := h
  rcases sq_mod_four a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases sq_mod_four b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rcases sq_mod_four c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
  all_goals first
    | omega
    | exact ⟨by first | exact ha.add hc | exact ha.add_odd hc, hb⟩

/-- (3) 別解（4 で割った余り）：a² + 2b² = c² を満たす正の整数の組では a + c と b は偶数で
あり，さらに a と c が偶数ならば b は 4 の倍数である。 -/
theorem part3 (a b c : ℕ) (h : IsSolution a b c) :
    (Even (a + c) ∧ Even b) ∧ (Even a ∧ Even c → 4 ∣ b) := by
  refine ⟨even_of_mod_four h, ?_⟩
  rintro ⟨⟨a', rfl⟩, ⟨c', rfl⟩⟩
  obtain ⟨b', rfl⟩ := (even_of_mod_four h).2
  rw [← two_mul, ← two_mul, ← two_mul] at h
  obtain ⟨k, rfl⟩ := (even_of_mod_four (isSolution_of_two_mul h)).2
  exact ⟨k, by ring⟩

end Alt.Mod4

end NyushiMath.Tohoku.Y2026.Common.WeightedPythagorean
