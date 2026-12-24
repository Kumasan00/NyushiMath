module

public import Mathlib
import NyushiMath.Lib.Quadratic

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem03

/-- 不等式 x² - py² ≧ -1 の表す領域 D。 -/
def D (p : ℕ) : Set (ℝ × ℝ) := {q | q.1 ^ 2 - p * q.2 ^ 2 ≥ -1}

/-- 円 (x - p)² + y² = r。 -/
def circle (p r : ℕ) : Set (ℝ × ℝ) := {q | (q.1 - p) ^ 2 + q.2 ^ 2 = r}

/-- (2) の関係式 (x - p)² + y² = r（(1) の答え r = p - 1 を代入）をみたす互いに異なる素数の組
(x, y, p) の全体。 -/
def primeTriples : Set (ℕ × ℕ × ℕ) :=
  {(x, y, p) | x.Prime ∧ y.Prime ∧ p.Prime ∧ x ≠ y ∧ y ≠ p ∧ x ≠ p ∧
    ((x : ℤ) - p) ^ 2 + (y : ℤ) ^ 2 = p - 1}

/-- (2) の対象：関係式をみたす互いに異なる素数の組 (x, y, p) のうち，p の値が最小となるもの。 -/
def minTriples : Set (ℕ × ℕ × ℕ) :=
  {t | t ∈ primeTriples ∧ ∀ s ∈ primeTriples, t.2.2 ≤ s.2.2}

/-- 双曲線 x² - py² = -1 上の点では y² = (x² + 1)/p だから，点 (p, 0) との距離の2乗は
(x - p)² + (x² + 1)/p で，平方完成すると (1 + 1/p)(x - p²/(p + 1))² + p - 1 + 1/(p + 1) + 1/p。 -/
theorem sq_dist_eq {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    (x - p) ^ 2 + (x ^ 2 + 1) / p =
      (1 + 1 / p) * (x - p ^ 2 / (p + 1)) ^ 2 + (p - 1 + 1 / (p + 1) + 1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- 点 (p, 0) と双曲線 x² - py² = -1 上の点との距離の2乗の最小値は p - 1 + 1/(p + 1) + 1/p
（x = p²/(p + 1) のとき）。 -/
theorem isLeast_sq_dist {p : ℕ} (hp : 2 ≤ p) :
    IsLeast ((fun q : ℝ × ℝ ↦ (q.1 - p) ^ 2 + q.2 ^ 2) '' {q | q.1 ^ 2 - p * q.2 ^ 2 = -1})
      (p - 1 + 1 / (p + 1) + 1 / p) := by
  have hp0 : (0 : ℝ) < p := by positivity
  constructor
  · set x : ℝ := p ^ 2 / (p + 1) with hx
    have hy : √((x ^ 2 + 1) / p) ^ 2 = (x ^ 2 + 1) / p := Real.sq_sqrt (by positivity)
    refine ⟨(x, √((x ^ 2 + 1) / p)), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, hy]
      rw [mul_div_cancel₀ _ hp0.ne']
      ring
    · simp only [hy]
      rw [sq_dist_eq hp, ← hx, sub_self]
      ring
  · rintro _ ⟨⟨x, y⟩, hq, rfl⟩
    simp only [Set.mem_ofPred_eq] at hq ⊢
    have hy : y ^ 2 = (x ^ 2 + 1) / p := by
      rw [eq_div_iff hp0.ne']
      linarith
    rw [hy, sq_dist_eq hp]
    exact le_add_of_nonneg_left (by positivity)

/-- 円 (x - p)² + y² = r が領域 D に含まれるのは，r が点 (p, 0) と双曲線 x² - py² = -1 上の点との
距離の2乗の最小値以下のとき。 -/
theorem circle_subset_iff {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    circle p r ⊆ D p ↔ (r : ℝ) ≤ p - 1 + 1 / (p + 1) + 1 / p := by
  have hp0 : (0 : ℝ) < p := by positivity
  obtain ⟨⟨⟨a, b⟩, hC, hab⟩, hmin⟩ := isLeast_sq_dist hp
  simp only [Set.mem_ofPred_eq] at hC hab
  constructor
  -- r が最小値より大きいと，最小値をとる点と x 座標が同じ円上の点が D に入らない。
  · intro h
    by_contra! hr
    have hy : √(r - (a - p) ^ 2) ^ 2 = r - (a - p) ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg b])
    have hD := h (show (a, √(r - (a - p) ^ 2)) ∈ circle p r by
      simp only [circle, Set.mem_ofPred_eq, hy]
      ring)
    simp only [D, Set.mem_ofPred_eq, hy] at hD
    have := mul_lt_mul_of_pos_left (show b ^ 2 < r - (a - p) ^ 2 by linarith) hp0
    linarith
  -- 円上の点 (x, y) が D に入らなければ，同じ x の双曲線上の点までの距離の2乗は r より小さい。
  · rintro hr ⟨x, y⟩ hq
    simp only [circle, D, Set.mem_ofPred_eq] at hq ⊢
    by_contra! hD
    have hs : √((x ^ 2 + 1) / p) ^ 2 = (x ^ 2 + 1) / p := Real.sq_sqrt (by positivity)
    have hle := hmin ⟨(x, √((x ^ 2 + 1) / p)), by
      simp only [Set.mem_ofPred_eq, hs]
      rw [mul_div_cancel₀ _ hp0.ne']
      ring, rfl⟩
    simp only [hs] at hle
    have : (x ^ 2 + 1) / p < y ^ 2 := by
      rw [div_lt_iff₀ hp0]
      linarith
    linarith

/-- p ≧ 2 のとき 0 < 1/(p + 1) + 1/p ≦ 1/3 + 1/2 < 1。 -/
theorem inv_add_inv_mem {p : ℕ} (hp : 2 ≤ p) :
    (1 / (p + 1) + 1 / p : ℝ) ∈ Set.Ioo 0 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 1 / (p + 1 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₂ : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  exact ⟨by positivity, by linarith⟩

/-- (1) 円 (x - p)² + y² = r が領域 D に含まれるような最大の自然数 r は p - 1 である。 -/
theorem part1 (p : ℕ) (hp : 2 ≤ p) :
    IsGreatest {r : ℕ | 1 ≤ r ∧ circle p r ⊆ D p} (p - 1) := by
  obtain ⟨h₀, h₁⟩ := inv_add_inv_mem hp
  constructor
  · refine ⟨by lia, (circle_subset_iff hp _).2 ?_⟩
    rw [Nat.cast_sub (by lia), Nat.cast_one]
    linarith
  · rintro r ⟨_, hr⟩
    have h : (r : ℝ) < p := by linarith [(circle_subset_iff hp r).1 hr]
    have : r < p := by exact_mod_cast h
    lia

/-- (2) の関係式をみたす組では p ≧ 3：p = 2 とすると (x - 2)² + y² = 1 で，y ≧ 2 に反する。 -/
theorem three_le_of_mem {x y p : ℕ} (h : (x, y, p) ∈ primeTriples) : 3 ≤ p := by
  obtain ⟨-, hy, hp, -, -, -, h⟩ := h
  have hy2 : (2 : ℤ) ≤ y := by exact_mod_cast hy.two_le
  have : (3 : ℤ) ≤ p := by nlinarith [sq_nonneg ((x : ℤ) - p)]
  exact_mod_cast this

/-- p は奇素数で (x - p)² + y² = p - 1 は偶数だから，x - p と y の偶奇は一致し，x と y の偶奇は
異なる。 -/
theorem even_iff_odd_of_mem {x y p : ℕ} (h : (x, y, p) ∈ primeTriples) : Even x ↔ Odd y := by
  have hp3 := three_le_of_mem h
  obtain ⟨-, -, hp, -, -, -, h⟩ := h
  have hodd : Odd (p : ℤ) := by exact_mod_cast hp.odd_of_ne_two (by lia)
  have heven : Even (((x : ℤ) - p) ^ 2 + (y : ℤ) ^ 2) := h ▸ hodd.sub_odd odd_one
  rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero, Int.even_sub,
    Int.even_natCast, Int.even_natCast, Int.even_natCast] at heven
  rw [← Int.not_even_iff_odd, Int.even_natCast] at hodd
  rw [← Nat.not_even_iff_odd]
  tauto

/-- x - p と y がともに奇数になることはない：x = 2 となり，y² = -(p - 5/2)² + 5/4 ≦ 1
（p ≧ 3）が y ≧ 2 に反する。 -/
theorem not_odd_of_mem {x y p : ℕ} (h : (x, y, p) ∈ primeTriples) : ¬ Odd y := by
  intro hodd
  have hp3 : (3 : ℤ) ≤ p := by exact_mod_cast three_le_of_mem h
  have hx := (even_iff_odd_of_mem h).2 hodd
  obtain ⟨hxp, hy, -, -, -, -, h⟩ := h
  obtain rfl := hxp.even_iff.1 hx
  have hy2 : (2 : ℤ) ≤ y := by exact_mod_cast hy.two_le
  push_cast at h
  nlinarith

/-- (2) の関係式をみたす組では，x - p と y がともに偶数だから y = 2 で，(x - p)² = p - 5。 -/
theorem eq_two_and_sq_of_mem {x y p : ℕ} (h : (x, y, p) ∈ primeTriples) :
    y = 2 ∧ ((x : ℤ) - p) ^ 2 = p - 5 := by
  have hy := Nat.not_odd_iff_even.1 (not_odd_of_mem h)
  obtain ⟨-, hyp, -, -, -, -, h⟩ := h
  obtain rfl := hyp.even_iff.1 hy
  push_cast at h
  exact ⟨rfl, by linarith⟩

/-- x ≠ p だから，n = |x - p| は正の整数で p = n² + 5。 -/
theorem exists_eq_sq_add_five {x y p : ℕ} (h : (x, y, p) ∈ primeTriples) :
    ∃ n : ℕ, 1 ≤ n ∧ p = n ^ 2 + 5 := by
  have hsq := (eq_two_and_sq_of_mem h).2
  obtain ⟨-, -, -, -, -, hxp, -⟩ := h
  refine ⟨((x : ℤ) - p).natAbs, by lia, ?_⟩
  zify
  rw [sq_abs]
  linarith

/-- (2) の関係式をみたす組では p ≧ 41：p - 5 = 1，4，9，16，25 のとき p = 6，9，14，21，30 は
素数でない。 -/
theorem forty_one_le_of_mem {x y p : ℕ} (h : (x, y, p) ∈ primeTriples) : 41 ≤ p := by
  obtain ⟨n, hn, rfl⟩ := exists_eq_sq_add_five h
  obtain ⟨-, -, hp, -⟩ := h
  by_contra! hlt
  have hn6 : n < 6 := by nlinarith
  interval_cases n <;> norm_num at hp

/-- (47, 2, 41) は (2) の関係式をみたす互いに異なる素数の組。 -/
theorem mem_primeTriples : (47, 2, 41) ∈ primeTriples := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- p = 41 のとき，(x - 41)² = 36 から x = 35，47 で，x は素数だから x = 47。 -/
theorem eq_of_mem {x y : ℕ} (h : (x, y, 41) ∈ primeTriples) : x = 47 ∧ y = 2 := by
  obtain ⟨hy, hsq⟩ := eq_two_and_sq_of_mem h
  refine ⟨?_, hy⟩
  obtain ⟨hx, -⟩ := h
  push_cast at hsq
  have : ((x : ℤ) - 47) * (x - 35) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · lia
  · obtain rfl : x = 35 := by lia
    norm_num at hx

/-- (2) p の値が最小となる組は (x, y, p) = (47, 2, 41) だけである。 -/
theorem part2 : minTriples = {(47, 2, 41)} := by
  ext ⟨x, y, p⟩
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hmin⟩
    obtain rfl : p = 41 := le_antisymm (hmin _ mem_primeTriples) (forty_one_le_of_mem h)
    obtain ⟨rfl, rfl⟩ := eq_of_mem h
    rfl
  · rintro h
    rw [h]
    exact ⟨mem_primeTriples, fun s hs ↦ forty_one_le_of_mem hs⟩

namespace Alt.Discriminant

/-- 円 (x - p)² + y² = r 上の点では y² = r - (x - p)² だから，x² - py² ≧ -1 は
(p + 1)x² - 2p²x + p³ - pr + 1 ≧ 0 と書ける。円が D に含まれるのは，これがすべての実数 x で
成り立つとき（円上にない x，つまり (x - p)² > r のときは常に成り立つ）。 -/
theorem circle_subset_iff_forall {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    circle p r ⊆ D p ↔
      ∀ x : ℝ, 0 ≤ (p + 1 : ℝ) * x ^ 2 + (-2 * p ^ 2) * x + (p ^ 3 - p * r + 1) := by
  have hp0 : (0 : ℝ) < p := by positivity
  constructor
  · intro h x
    rcases le_or_gt ((x - p) ^ 2) (r : ℝ) with hx | hx
    · have hy : √(r - (x - p) ^ 2) ^ 2 = r - (x - p) ^ 2 := Real.sq_sqrt (by linarith)
      have hD := h (show (x, √(r - (x - p) ^ 2)) ∈ circle p r by
        simp only [circle, Set.mem_ofPred_eq, hy]
        ring)
      simp only [D, Set.mem_ofPred_eq, hy] at hD
      linarith
    · nlinarith [mul_lt_mul_of_pos_left hx hp0, sq_nonneg x]
  · rintro h ⟨x, y⟩ hq
    simp only [circle, D, Set.mem_ofPred_eq] at hq ⊢
    have hy : y ^ 2 = r - (x - p) ^ 2 := by linarith
    rw [hy]
    linarith [h x]

/-- 判別式の条件 p⁴ - (p + 1)(p³ - pr + 1) ≦ 0 を r について解くと，r ≦ p - 1 + 1/(p + 1) + 1/p。 -/
theorem circle_subset_iff {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    circle p r ⊆ D p ↔ (r : ℝ) ≤ p - 1 + 1 / (p + 1) + 1 / p := by
  have hp0 : (0 : ℝ) < p := by positivity
  have hm : (p - 1 + 1 / (p + 1) + 1 / p : ℝ) = (p ^ 3 + p + 1) / (p * (p + 1)) := by
    field_simp
    ring
  rw [circle_subset_iff_forall hp, NyushiMath.forall_quadratic_nonneg_iff (by positivity), hm,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- (1) 別解（判別式）：円の式で y を消去した2次不等式がすべての実数 x で成り立つ条件から，
r の最大値は p - 1。 -/
theorem part1 (p : ℕ) (hp : 2 ≤ p) :
    IsGreatest {r : ℕ | 1 ≤ r ∧ circle p r ⊆ D p} (p - 1) := by
  obtain ⟨h₀, h₁⟩ := inv_add_inv_mem hp
  constructor
  · refine ⟨by lia, (circle_subset_iff hp _).2 ?_⟩
    rw [Nat.cast_sub (by lia), Nat.cast_one]
    linarith
  · rintro r ⟨_, hr⟩
    have h : (r : ℝ) < p := by linarith [(circle_subset_iff hp r).1 hr]
    have : r < p := by exact_mod_cast h
    lia

end Alt.Discriminant

namespace Alt.Modular

/-- p = n² + 5 が素数（n ≧ 1）ならば n は6の倍数：n が奇数なら p は6以上の偶数，n が3の倍数で
なければ n² + 5 ≡ 1 + 5 ≡ 0 (mod 3) で p は6以上の3の倍数となり，素数でない。 -/
theorem six_dvd {n : ℕ} (hn : 1 ≤ n) (hp : (n ^ 2 + 5).Prime) : 6 ∣ n := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2 : 2 ∣ n := by
    by_contra h
    have hmod : n ^ 2 % 2 = 1 := by
      rw [Nat.pow_mod, show n % 2 = 1 by lia]
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by lia)
    lia
  have h3 : 3 ∣ n := by
    by_contra h
    have hmod : n ^ 2 % 3 = 1 := by
      rcases (show n % 3 = 1 ∨ n % 3 = 2 by lia) with h | h <;> rw [Nat.pow_mod, h]
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (by lia)
    lia
  lia

/-- (2) の関係式をみたす組では p = n² + 5（n は正の6の倍数）だから p ≧ 6² + 5 = 41。 -/
theorem forty_one_le_of_mem {x y p : ℕ} (h : (x, y, p) ∈ primeTriples) : 41 ≤ p := by
  obtain ⟨n, hn, rfl⟩ := exists_eq_sq_add_five h
  have hn6 : 6 ≤ n := Nat.le_of_dvd hn (six_dvd hn h.2.2.1)
  nlinarith

/-- (2) 別解（合同式）：p = n² + 5 が素数ならば n は6の倍数であることから，p の値が最小となる組は
(x, y, p) = (47, 2, 41) だけである。 -/
theorem part2 : minTriples = {(47, 2, 41)} := by
  ext ⟨x, y, p⟩
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hmin⟩
    obtain rfl : p = 41 := le_antisymm (hmin _ mem_primeTriples) (forty_one_le_of_mem h)
    obtain ⟨rfl, rfl⟩ := eq_of_mem h
    rfl
  · rintro h
    rw [h]
    exact ⟨mem_primeTriples, fun s hs ↦ forty_one_le_of_mem hs⟩

end Alt.Modular

end NyushiMath.Jikei.Y2025.Medicine.Problem03
