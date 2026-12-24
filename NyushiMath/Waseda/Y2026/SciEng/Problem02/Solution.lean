module

public import Mathlib
import NyushiMath.Lib.Irrational

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem02/README.md)

自然数は正の整数とし，`ℕ` の元で正のものとして表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem02

/-- 自然数解全体：方程式 √(m - √n) + √(m + √n) - (1/k)√(mn) = 0 を満たす自然数の組 (m, n)。
左辺が意味をもつように，根号の中 m - √n が 0 以上であることも条件に入れる（Lean の √ は負の数で
0 になるため。ほかの根号の中は明らかに 0 以上）。 -/
def solutions (k : ℕ) : Set (ℕ × ℕ) :=
  {(m, n) | 0 < m ∧ 0 < n ∧ 0 ≤ (m : ℝ) - √n ∧
    √((m : ℝ) - √n) + √((m : ℝ) + √n) - 1 / (k : ℝ) * √((m : ℝ) * n) = 0}

/-- 方程式の両辺を 2 乗した形：(m, n) が自然数解であるのは，n ≤ m² かつ
2k²(m + √(m² - n)) = mn のとき（√(m - √n) + √(m + √n) と √(mn)/k はともに 0 以上なので，
2 乗しても同値）。 -/
theorem mem_solutions_iff {k m n : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) :
    (m, n) ∈ solutions k ↔
      n ≤ m ^ 2 ∧ 2 * (k : ℝ) ^ 2 * (m + √((m : ℝ) ^ 2 - n)) = m * n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdom : 0 ≤ (m : ℝ) - √n ↔ n ≤ m ^ 2 := by
    rw [sub_nonneg, Real.sqrt_le_left (by positivity)]
    exact_mod_cast Iff.rfl
  have key (h : 0 ≤ (m : ℝ) - √n) :
      √((m : ℝ) - √n) + √((m : ℝ) + √n) - 1 / (k : ℝ) * √((m : ℝ) * n) = 0 ↔
        2 * (k : ℝ) ^ 2 * (m + √((m : ℝ) ^ 2 - n)) = m * n := by
    have hprod : √((m : ℝ) - √n) * √((m : ℝ) + √n) = √((m : ℝ) ^ 2 - n) := by
      rw [← Real.sqrt_mul h]
      congr 1
      linear_combination -Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hS : (√((m : ℝ) - √n) + √((m : ℝ) + √n)) ^ 2 = 2 * (m + √((m : ℝ) ^ 2 - n)) := by
      linear_combination Real.sq_sqrt h +
        Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + √n) + 2 * hprod
    have hT : (1 / (k : ℝ) * √((m : ℝ) * n)) ^ 2 = m * n / k ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [sub_eq_zero, ← sq_eq_sq₀ (by positivity) (by positivity), hS, hT,
      eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨-, -, h, he⟩
    exact ⟨hdom.1 h, (key h).1 he⟩
  · rintro ⟨h, he⟩
    exact ⟨hm, hn, hdom.2 h, (key (hdom.2 h)).2 he⟩

/-- 自然数解 (m, n) は 2k²√(m² - n) = m(n - 2k²) を満たすから，左辺が 0 以上より 2k² ≤ n。 -/
theorem two_mul_sq_le {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    2 * k ^ 2 ≤ n := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.1
  have he := ((mem_solutions_iff hk h.1 h.2.1).1 h).2
  have h0 : 0 ≤ (m : ℝ) * (n - 2 * k ^ 2) := by
    have : (0 : ℝ) ≤ 2 * k ^ 2 * √((m : ℝ) ^ 2 - n) := by positivity
    linarith
  have := nonneg_of_mul_nonneg_right h0 hm
  have h1 : 2 * (k : ℝ) ^ 2 ≤ n := by linarith
  exact_mod_cast h1

/-- 2k²√(m² - n) = m(n - 2k²) をさらに 2 乗して n で割ると，m²(4k² - n) = 4k⁴。 -/
theorem sq_mul_sub_eq {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    (m : ℤ) ^ 2 * (4 * k ^ 2 - n) = 4 * k ^ 4 := by
  obtain ⟨hle, he⟩ := (mem_solutions_iff hk h.1 h.2.1).1 h
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.2.1.ne'
  have hle' : (0 : ℝ) ≤ (m : ℝ) ^ 2 - n := by
    rw [sub_nonneg]
    exact_mod_cast hle
  have h1 : 2 * (k : ℝ) ^ 2 * √((m : ℝ) ^ 2 - n) = m * (n - 2 * k ^ 2) := by linarith
  have h2 : (n : ℝ) * ((m : ℝ) ^ 2 * (4 * k ^ 2 - n)) = n * (4 * k ^ 4) := by
    have h3 := congrArg (· ^ 2) h1
    simp only [mul_pow, Real.sq_sqrt hle'] at h3
    linear_combination h3
  exact_mod_cast mul_left_cancel₀ hn h2

/-- (1) 自然数解 (m, n) が存在するならば，2k² ≤ n < 4k²。 -/
theorem part1 {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    2 * k ^ 2 ≤ n ∧ n < 4 * k ^ 2 := by
  refine ⟨two_mul_sq_le hk h, ?_⟩
  have hpos : (0 : ℤ) < m ^ 2 * (4 * k ^ 2 - n) := by
    rw [sq_mul_sub_eq hk h]
    positivity
  have := pos_of_mul_pos_right hpos (by positivity)
  zify
  linarith

/-- 自然数解 (m, n) に対して 4k² - n = (2k²/m)² が整数だから，l = 2k²/m は自然数で，
n = 4k² - l²，l² ≤ 2k²。 -/
theorem exists_of_mem {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    ∃ l, 0 < l ∧ l * m = 2 * k ^ 2 ∧ n + l ^ 2 = 4 * k ^ 2 ∧ l ^ 2 ≤ 2 * k ^ 2 := by
  have he := sq_mul_sub_eq hk h
  obtain ⟨h1, h2⟩ := part1 hk h
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt h2
  have ha' : (4 : ℤ) * k ^ 2 = n + a + 1 := by exact_mod_cast ha
  have he' : m ^ 2 * (a + 1) = (2 * k ^ 2) ^ 2 := by
    zify
    linear_combination he - (m : ℤ) ^ 2 * ha'
  obtain ⟨l, hl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro _ he')
  have hla : a + 1 = l ^ 2 := by
    rw [hl, mul_pow] at he'
    exact Nat.eq_of_mul_eq_mul_left (pow_pos h.1 2) he'
  refine ⟨l, ?_, by rw [hl, mul_comm], by omega, by omega⟩
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hla

/-- 逆に，l が 2k² の約数で l² ≤ 2k² ならば，m = 2k²/l，n = 4k² - l² は自然数解である
（m² - n = (m - l)² となって根号が外れる）。 -/
theorem mem_of_mul_eq {k l m n : ℕ} (hk : 0 < k) (hlm : l * m = 2 * k ^ 2)
    (hn : n + l ^ 2 = 4 * k ^ 2) (hl : l ^ 2 ≤ 2 * k ^ 2) : (m, n) ∈ solutions k := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hlm
    omega
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hlm
    omega
  have hle : l ≤ m := by
    rw [← hlm, sq] at hl
    exact Nat.le_of_mul_le_mul_left hl hl0
  have hlm' : (l : ℝ) * m = 2 * k ^ 2 := by exact_mod_cast hlm
  have hn' : (n : ℝ) + l ^ 2 = 4 * k ^ 2 := by exact_mod_cast hn
  have hsq : (m : ℝ) ^ 2 - n = (m - l) ^ 2 := by linear_combination 2 * hlm' - hn'
  refine (mem_solutions_iff hk hm0 (by omega)).2 ⟨?_, ?_⟩
  · have : (n : ℝ) ≤ m ^ 2 := by linarith [sq_nonneg ((m : ℝ) - l)]
    exact_mod_cast this
  · rw [hsq, Real.sqrt_sq (sub_nonneg.2 (by exact_mod_cast hle))]
    linear_combination (l : ℝ) * hlm' - (m : ℝ) * hn'

/-- 自然数解は少なくとも 1 つ存在する：(m, n) = (2k, 3k²)。 -/
theorem nonempty_solutions {k : ℕ} (hk : 0 < k) : (solutions k).Nonempty :=
  ⟨(2 * k, 3 * k ^ 2), mem_of_mul_eq (l := k) hk (by ring) (by ring) (by omega)⟩

/-- √2 k は無理数なので，l² ≤ 2k² を満たす自然数 l の個数 ⌊√2 k⌋ は √2 k より小さい。 -/
theorem floor_lt {k : ℕ} (hk : 0 < k) : (⌊√2 * k⌋₊ : ℝ) < √2 * k := by
  refine lt_of_le_of_ne (Nat.floor_le (by positivity)) fun h ↦ ?_
  exact (irrational_sqrt_two.mul_natCast hk.ne').ne_nat _ h.symm

/-- l² ≤ 2k² ならば l ≤ √2 k。 -/
theorem le_floor {k l : ℕ} (h : l ^ 2 ≤ 2 * k ^ 2) : l ≤ ⌊√2 * k⌋₊ := by
  refine Nat.le_floor (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  exact_mod_cast h

/-- 自然数解 (m, n) がどれも 1 ≤ l ≤ √2 k を満たす自然数 l から 1 つに定まる（(m, n) = f(l)）ならば，
自然数解は有限個で，その個数は √2 k より小さい。 -/
theorem ncard_lt {k : ℕ} (hk : 0 < k) (f : ℕ → ℕ × ℕ)
    (hf : ∀ p ∈ solutions k, ∃ l, 0 < l ∧ l ^ 2 ≤ 2 * k ^ 2 ∧ f l = p) :
    (solutions k).Finite ∧ ((solutions k).ncard : ℝ) < √2 * k := by
  have hsub : solutions k ⊆ ((Finset.Icc 1 ⌊√2 * k⌋₊).image f : Finset (ℕ × ℕ)) := by
    intro p hp
    obtain ⟨l, hl0, hl, rfl⟩ := hf p hp
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_Icc.2 ⟨hl0, le_floor hl⟩))
  refine ⟨(Finset.finite_toSet _).subset hsub, lt_of_le_of_lt ?_ (floor_lt hk)⟩
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h.trans (Finset.card_image_le.trans (by simp))

/-- (2) それぞれの k に対して，自然数解は少なくとも 1 つ存在し，その個数は有限で √2 k より小さい。 -/
theorem part2 {k : ℕ} (hk : 0 < k) :
    (solutions k).Nonempty ∧ (solutions k).Finite ∧ ((solutions k).ncard : ℝ) < √2 * k := by
  refine ⟨nonempty_solutions hk, ncard_lt hk (fun l ↦ (2 * k ^ 2 / l, 4 * k ^ 2 - l ^ 2)) ?_⟩
  rintro ⟨m, n⟩ h
  obtain ⟨l, hl0, hlm, hn, hl⟩ := exists_of_mem hk h
  exact ⟨l, hl0, hl, Prod.ext (Nat.div_eq_of_eq_mul_right hl0 hlm.symm) (by simp only; omega)⟩

/-- 答えの 3 組は確かに k = 3 のときの自然数解である（順に l = 3，2，1）。 -/
theorem mem_solutions_three {p : ℕ × ℕ}
    (hp : p ∈ ({(6, 27), (9, 32), (18, 35)} : Set (ℕ × ℕ))) : p ∈ solutions 3 := by
  rcases hp with rfl | rfl | rfl
  · exact mem_of_mul_eq (l := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mem_of_mul_eq (l := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mem_of_mul_eq (l := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- (3) k = 3 のとき，自然数解は (m, n) = (6, 27)，(9, 32)，(18, 35)。 -/
theorem part3 : solutions 3 = {(6, 27), (9, 32), (18, 35)} := by
  refine Set.Subset.antisymm ?_ fun p hp ↦ mem_solutions_three hp
  rintro ⟨m, n⟩ h
  obtain ⟨l, hl0, hlm, hn, hl⟩ := exists_of_mem (by norm_num) h
  have hl4 : l ≤ 4 := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  -- l = 1，2，3，4 を順に調べる（l = 4 のとき 4m = 18 となり不適）
  interval_cases l <;> omega

namespace Alt.PerfectSquare

/-- 自然数解 (m, n) では 0 ≤ m² - n < m² だから，0 ≤ √(m² - n) < m。 -/
theorem sqrt_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : √((m : ℝ) ^ 2 - n) < m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_lt' (by exact_mod_cast hm)]
  linarith

/-- (1) 別解（m² - n が平方数）：0 ≤ √(m² - n) < m より 2m ≤ mn/k² < 4m だから，2k² ≤ n < 4k²。 -/
theorem part1 {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    2 * k ^ 2 ≤ n ∧ n < 4 * k ^ 2 := by
  have he := ((mem_solutions_iff hk h.1 h.2.1).1 h).2
  have hm : (0 : ℝ) < m := by exact_mod_cast h.1
  have hk' : (0 : ℝ) < 2 * k ^ 2 := by positivity
  have h1 : (m : ℝ) * (2 * k ^ 2) ≤ m * n := by
    linarith [mul_nonneg hk'.le (Real.sqrt_nonneg ((m : ℝ) ^ 2 - n))]
  have h2 : (m : ℝ) * n < m * (4 * k ^ 2) := by
    linarith [mul_lt_mul_of_pos_left (sqrt_lt h.1 h.2.1) hk']
  exact ⟨by exact_mod_cast le_of_mul_le_mul_left h1 hm,
    by exact_mod_cast lt_of_mul_lt_mul_left h2 hm.le⟩

/-- 2k²(m + √(m² - n)) = mn の √(m² - n) 以外は有理数なので，m² - n は平方数 i² である。 -/
theorem exists_sq {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    ∃ i, n + i ^ 2 = m ^ 2 := by
  obtain ⟨hle, he⟩ := (mem_solutions_iff hk h.1 h.2.1).1 h
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hle
  have ha' : (m : ℝ) ^ 2 - n = a := by
    rw [sub_eq_iff_eq_add']
    exact_mod_cast ha
  rw [ha'] at he
  by_cases hs : IsSquare a
  · obtain ⟨i, rfl⟩ := hs
    exact ⟨i, by rw [ha, sq]⟩
  · have := (NyushiMath.eq_zero_of_add_mul_sqrt hs (p := 2 * k ^ 2 * m - m * n)
      (q := 2 * k ^ 2) (by push_cast; linear_combination he)).2
    have hk' : (0 : ℚ) < 2 * k ^ 2 := by positivity
    exact absurd this hk'.ne'

/-- m² - n = i² を代入して m + i で割ると 2k² = m(m - i)。d = m - i とおくと，
0 < d ≤ m，dm = 2k²，n = m² - (m - d)² で，d² ≤ dm = 2k²。 -/
theorem exists_of_mem {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    ∃ d, 0 < d ∧ d ≤ m ∧ d * m = 2 * k ^ 2 ∧ n + (m - d) ^ 2 = m ^ 2 ∧ d ^ 2 ≤ 2 * k ^ 2 := by
  obtain ⟨i, hi⟩ := exists_sq hk h
  have he := ((mem_solutions_iff hk h.1 h.2.1).1 h).2
  have hn := h.2.1
  have him : i < m := lt_of_pow_lt_pow_left₀ 2 m.zero_le (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le him.le
  have hi' : (n : ℝ) = ((i + d : ℕ) : ℝ) ^ 2 - i ^ 2 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hi
  rw [hi', sub_sub_cancel, Real.sqrt_sq (Nat.cast_nonneg i)] at he
  have hpos : ((i + d : ℕ) : ℝ) + i ≠ 0 := by
    have : (0 : ℝ) < (i + d : ℕ) := by exact_mod_cast h.1
    positivity
  have hd : (d : ℝ) * (i + d : ℕ) = 2 * k ^ 2 := by
    refine mul_right_cancel₀ hpos ?_
    push_cast at he ⊢
    linear_combination -he
  have hd' : d * (i + d) = 2 * k ^ 2 := by exact_mod_cast hd
  refine ⟨d, by omega, by omega, hd', by rwa [Nat.add_sub_cancel], ?_⟩
  rw [← hd', sq]
  exact Nat.mul_le_mul_left d (by omega)

/-- (2) 別解（m² - n が平方数）：m と d = m - i は積が 2k² の約数の組だから d ≤ √2 k で，d から
(m, n) が 1 つに定まる。 -/
theorem part2 {k : ℕ} (hk : 0 < k) :
    (solutions k).Nonempty ∧ (solutions k).Finite ∧ ((solutions k).ncard : ℝ) < √2 * k := by
  refine ⟨nonempty_solutions hk,
    ncard_lt hk (fun d ↦ (2 * k ^ 2 / d, (2 * k ^ 2 / d) ^ 2 - (2 * k ^ 2 / d - d) ^ 2)) ?_⟩
  rintro ⟨m, n⟩ h
  obtain ⟨d, hd0, -, hdm, hn, hd⟩ := exists_of_mem hk h
  refine ⟨d, hd0, hd, ?_⟩
  simp only [Nat.div_eq_of_eq_mul_right hd0 hdm.symm, Prod.mk.injEq, true_and]
  omega

/-- (3) 別解（m² - n が平方数）：18 = m(m - i) を満たす組 (m, m - i) は (18, 1)，(9, 2)，(6, 3)
だけである。 -/
theorem part3 : solutions 3 = {(6, 27), (9, 32), (18, 35)} := by
  refine Set.Subset.antisymm ?_ fun p hp ↦ mem_solutions_three hp
  rintro ⟨m, n⟩ h
  obtain ⟨d, hd0, -, hdm, hn, hd⟩ := exists_of_mem (by norm_num) h
  have hd4 : d ≤ 4 := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  interval_cases d
  · obtain rfl : m = 18 := by omega
    omega
  · obtain rfl : m = 9 := by omega
    omega
  · obtain rfl : m = 6 := by omega
    omega
  · omega

end Alt.PerfectSquare

end NyushiMath.Waseda.Y2026.SciEng.Problem02
