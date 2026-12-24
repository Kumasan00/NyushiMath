module

public import Mathlib
import NyushiMath.Lib.Coordinate

/-!
# 慶應義塾大学 2025年度入試 理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem05/README.md)

L_n(k) は，問題文の条件を満たす関数 `L : ℕ → ℕ → ℝ` の値 `L n k` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem05

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(x, 0)。 -/
noncomputable def A (x : ℝ) : Plane := !₂[x, 0]

/-- 点 B(x, y)。 -/
noncomputable def B (x y : ℝ) : Plane := !₂[x, y]

/-- 点 C(0, y)。 -/
noncomputable def C (y : ℝ) : Plane := !₂[0, y]

/-- 条件：B は単位円周上にあり，x > 0，y > 0。 -/
def Cond (x y : ℝ) : Prop := B x y ∈ Metric.sphere (0 : Plane) 1 ∧ 0 < x ∧ 0 < y

/-- L_n(k) の条件：2 以上の整数 n と k = 1, 2, …, n - 1 に対して，L_n(k) は x = k/n のときの
線分 AB と BC の短い方の長さである。 -/
def IsL (L : ℕ → ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k ∈ Set.Ico 1 n, ∃ x y : ℝ, x = k / n ∧ Cond x y ∧
    L n k = min (dist (A x) (B x y)) (dist (B x y) (C y))

/-- L_n(k)（k = 1, 2, …, n - 1）が最大となる k の値の集合。 -/
def maximizers (L : ℕ → ℕ → ℝ) (n : ℕ) : Set ℕ :=
  {k | k ∈ Set.Ico 1 n ∧ IsMaxOn (L n) (Set.Ico 1 n) k}

/-- L_n(k) が最大となる k の値が 2 個あり，そのうち大きい方の値が m である。 -/
def HasTwoMaximizers (L : ℕ → ℕ → ℝ) (n m : ℕ) : Prop :=
  (maximizers L n).encard = 2 ∧ IsGreatest (maximizers L n) m

/-- B(x, y) が単位円周上にあることは x² + y² = 1 と表せる。 -/
theorem cond_iff {x y : ℝ} : Cond x y ↔ x ^ 2 + y ^ 2 = 1 ∧ 0 < x ∧ 0 < y := by
  have h : B x y ∈ Metric.sphere (0 : Plane) 1 ↔ x ^ 2 + y ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      NyushiMath.norm_sq_eq_fin_two]
    simp [B]
  rw [Cond, h]

/-- y > 0 のとき AB = y。 -/
theorem dist_A_B {x y : ℝ} (hy : 0 < y) : dist (A x) (B x y) = y := by
  rw [A, B, NyushiMath.vec_dist_fin_two, show (x - x) ^ 2 + (0 - y) ^ 2 = y ^ 2 by ring,
    Real.sqrt_sq hy.le]

/-- x > 0 のとき BC = x。 -/
theorem dist_B_C {x y : ℝ} (hx : 0 < x) : dist (B x y) (C y) = x := by
  rw [B, C, NyushiMath.vec_dist_fin_two, show (x - 0) ^ 2 + (y - y) ^ 2 = x ^ 2 by ring,
    Real.sqrt_sq hx.le]

/-- k = 1, 2, …, n - 1 のとき 0 < k/n < 1。 -/
theorem div_mem_Ioo {n k : ℕ} (hk : k ∈ Set.Ico 1 n) : (k / n : ℝ) ∈ Set.Ioo 0 1 := by
  have h₁ : (0 : ℝ) < k := by exact_mod_cast hk.1
  have h₂ : (k : ℝ) < n := by exact_mod_cast hk.2
  exact ⟨div_pos h₁ (h₁.trans h₂), (div_lt_one (h₁.trans h₂)).2 h₂⟩

/-- L_n(k) の条件を満たす L が存在する（x = k/n のとき，B が単位円周上にあり y > 0 となる y が
ある）。 -/
theorem exists_isL : ∃ L, IsL L := by
  refine ⟨fun n k ↦ min (dist (A (k / n)) (B (k / n) √(1 - (k / n : ℝ) ^ 2)))
    (dist (B (k / n) √(1 - (k / n : ℝ) ^ 2)) (C √(1 - (k / n : ℝ) ^ 2))), fun n _ k hk ↦
    ⟨k / n, √(1 - (k / n : ℝ) ^ 2), rfl, ?_, rfl⟩⟩
  obtain ⟨h₀, h₁⟩ := div_mem_Ioo hk
  have h : 0 < 1 - (k / n : ℝ) ^ 2 := by nlinarith
  refine cond_iff.2 ⟨?_, h₀, Real.sqrt_pos.2 h⟩
  rw [Real.sq_sqrt h.le]
  ring

/-- x = k/n のとき AB = √(1 - (k/n)²)，BC = k/n だから，L_n(k) は √(1 - (k/n)²) と k/n の
小さい方である。 -/
theorem L_eq_min {L : ℕ → ℕ → ℝ} (hL : IsL L) {n k : ℕ} (hk : k ∈ Set.Ico 1 n) :
    L n k = min √(1 - (k / n : ℝ) ^ 2) (k / n) := by
  obtain ⟨x, y, hx, hc, h⟩ := hL n (by have := hk.1; have := hk.2; omega) k hk
  obtain ⟨hxy, hx₀, hy₀⟩ := cond_iff.1 hc
  rw [h, dist_A_B hy₀, dist_B_C hx₀, ← hx, show 1 - x ^ 2 = y ^ 2 by linarith,
    Real.sqrt_sq hy₀.le]

/-- k/n ≦ 1/√2（2k² ≦ n²）のとき，短い方は BC で L_n(k) = k/n。 -/
theorem L_eq_div {L : ℕ → ℕ → ℝ} (hL : IsL L) {n k : ℕ} (hk : k ∈ Set.Ico 1 n)
    (h : 2 * k ^ 2 ≤ n ^ 2) : L n k = k / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk.2)
  have h' : 2 * (k : ℝ) ^ 2 ≤ n ^ 2 := by exact_mod_cast h
  have : 2 * (k / n : ℝ) ^ 2 ≤ 1 := by
    rw [div_pow, ← mul_div_assoc]
    exact (div_le_one (by positivity)).2 h'
  rw [L_eq_min hL hk, min_eq_right (Real.le_sqrt_of_sq_le (by linarith))]

/-- k/n ≧ 1/√2（2k² ≧ n²）のとき，短い方は AB で L_n(k) = √(1 - (k/n)²)。 -/
theorem L_eq_sqrt {L : ℕ → ℕ → ℝ} (hL : IsL L) {n k : ℕ} (hk : k ∈ Set.Ico 1 n)
    (h : n ^ 2 ≤ 2 * k ^ 2) : L n k = √(1 - (k / n : ℝ) ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk.2)
  have h' : (n : ℝ) ^ 2 ≤ 2 * k ^ 2 := by exact_mod_cast h
  have : 1 ≤ 2 * (k / n : ℝ) ^ 2 := by
    rw [div_pow, ← mul_div_assoc]
    exact (one_le_div (by positivity)).2 h'
  rw [L_eq_min hL hk, min_eq_left (Real.sqrt_le_iff.2 ⟨(div_mem_Ioo hk).1.le, by linarith⟩)]

/-- k/n ≦ 1/√2 の範囲で L_n(k) は増加する。 -/
theorem L_lt_of_le {L : ℕ → ℕ → ℝ} (hL : IsL L) {n j k : ℕ} (hj : j ∈ Set.Ico 1 n)
    (hk : k ∈ Set.Ico 1 n) (hjk : j < k) (h : 2 * k ^ 2 ≤ n ^ 2) : L n j < L n k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk.2)
  have h' : 2 * j ^ 2 ≤ n ^ 2 := le_trans (by gcongr) h
  rw [L_eq_div hL hj h', L_eq_div hL hk h]
  gcongr

/-- k/n ≧ 1/√2 の範囲で L_n(k) は減少する。 -/
theorem L_lt_of_ge {L : ℕ → ℕ → ℝ} (hL : IsL L) {n j k : ℕ} (hj : j ∈ Set.Ico 1 n)
    (hk : k ∈ Set.Ico 1 n) (hjk : j < k) (h : n ^ 2 ≤ 2 * j ^ 2) : L n k < L n j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk.2)
  have h' : n ^ 2 ≤ 2 * k ^ 2 := h.trans (by gcongr)
  obtain ⟨h₀, h₁⟩ := div_mem_Ioo hk
  rw [L_eq_sqrt hL hj h, L_eq_sqrt hL hk h']
  refine Real.sqrt_lt_sqrt (by nlinarith) ?_
  gcongr

/-- L_n(k) が k = p，m（p < m）でともに最大となるなら，p/n ≦ 1/√2 ≦ m/n であり，p = m - 1
（間に k があると，L_n(k) は L_n(p)，L_n(m) のどちらかより大きい）。 -/
theorem adjacent_of_isMaxOn {L : ℕ → ℕ → ℝ} (hL : IsL L) {n p m : ℕ}
    (hp : p ∈ maximizers L n) (hm : m ∈ maximizers L n) (hpm : p < m) :
    2 * p ^ 2 ≤ n ^ 2 ∧ n ^ 2 ≤ 2 * m ^ 2 ∧ m = p + 1 := by
  obtain ⟨hp, hpmax⟩ := hp
  obtain ⟨hm, hmmax⟩ := hm
  rw [isMaxOn_iff] at hpmax hmmax
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    exact (hmmax p hp).not_gt (L_lt_of_ge hL hp hm hpm h.le)
  · by_contra! h
    exact (hpmax m hm).not_gt (L_lt_of_le hL hp hm hpm h.le)
  · by_contra hne
    have hq : p + 1 ∈ Set.Ico 1 n := ⟨by omega, by have := hm.2; omega⟩
    rcases le_total (2 * (p + 1) ^ 2) (n ^ 2) with h | h
    · exact (hpmax _ hq).not_gt (L_lt_of_le hL hp hq (by omega) h)
    · exact (hmmax _ hq).not_gt (L_lt_of_ge hL hq hm (by omega) h)

/-- p/n ≦ 1/√2 ≦ m/n のとき，L_n(p) = L_n(m) は p/n = √(1 - (m/n)²)，つまり
n² = p² + m² と同値。 -/
theorem L_eq_L_iff {L : ℕ → ℕ → ℝ} (hL : IsL L) {n p m : ℕ} (hp : p ∈ Set.Ico 1 n)
    (hm : m ∈ Set.Ico 1 n) (hpn : 2 * p ^ 2 ≤ n ^ 2) (hmn : n ^ 2 ≤ 2 * m ^ 2) :
    L n p = L n m ↔ n ^ 2 = p ^ 2 + m ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hm.2).ne'
  obtain ⟨h₀, h₁⟩ := div_mem_Ioo hm
  rw [L_eq_div hL hp hpn, L_eq_sqrt hL hm hmn, eq_comm,
    Real.sqrt_eq_iff_eq_sq (by nlinarith) (div_mem_Ioo hp).1.le, div_pow, div_pow,
    sub_eq_iff_eq_add, ← add_div, eq_div_iff (pow_ne_zero 2 hn), one_mul]
  exact_mod_cast Iff.rfl

/-- n² = p² + (p + 1)²（p ≧ 1）のとき，L_n(k) が最大となる k は p と p + 1 の 2 個。 -/
theorem maximizers_eq_pair {L : ℕ → ℕ → ℝ} (hL : IsL L) {n p : ℕ} (hp₁ : 1 ≤ p)
    (h : n ^ 2 = p ^ 2 + (p + 1) ^ 2) : maximizers L n = {p, p + 1} := by
  have hlt : p + 1 < n := lt_of_pow_lt_pow_left₀ 2 (by omega) (by rw [h]; nlinarith)
  have hp : p ∈ Set.Ico 1 n := ⟨hp₁, by omega⟩
  have hm : p + 1 ∈ Set.Ico 1 n := ⟨by omega, hlt⟩
  have hpn : 2 * p ^ 2 ≤ n ^ 2 := by rw [h]; nlinarith
  have hmn : n ^ 2 ≤ 2 * (p + 1) ^ 2 := by rw [h]; nlinarith
  have heq : L n p = L n (p + 1) := (L_eq_L_iff hL hp hm hpn hmn).2 h
  have hmax : ∀ k ∈ Set.Ico 1 n, L n k ≤ L n p := fun k hk ↦ by
    rcases lt_trichotomy k p with hkp | rfl | hkp
    · exact (L_lt_of_le hL hk hp hkp hpn).le
    · exact le_rfl
    · rcases (Nat.succ_le_of_lt hkp).eq_or_lt with rfl | hkm
      · exact heq.ge
      · exact (L_lt_of_ge hL hm hk hkm hmn).le.trans heq.ge
  ext k
  constructor
  · rintro ⟨hk, hkmax⟩
    rw [isMaxOn_iff] at hkmax
    rcases lt_or_ge k p with hkp | hkp
    · exact absurd (L_lt_of_le hL hk hp hkp hpn) (hkmax p hp).not_gt
    · rcases le_or_gt k (p + 1) with hkm | hkm
      · exact (show k = p ∨ k = p + 1 by omega)
      · exact absurd (L_lt_of_ge hL hm hk hkm hmn) (hkmax _ hm).not_gt
  · rintro (rfl | rfl)
    · exact ⟨hp, isMaxOn_iff.2 hmax⟩
    · exact ⟨hm, isMaxOn_iff.2 fun k hk ↦ (hmax k hk).trans heq.le⟩

/-- L_n(k) が最大となる k の値が 2 個あり，大きい方が m であることは，m ≧ 2 かつ
n² = (m - 1)² + m² と同値。 -/
theorem hasTwoMaximizers_iff {L : ℕ → ℕ → ℝ} (hL : IsL L) {n m : ℕ} :
    HasTwoMaximizers L n m ↔ 2 ≤ m ∧ (n : ℤ) ^ 2 = (m - 1) ^ 2 + m ^ 2 := by
  constructor
  · rintro ⟨hcard, hm, hub⟩
    obtain ⟨p, hp, hpm⟩ := Set.exists_ne_of_one_lt_encard (by rw [hcard]; norm_num) m
    have hlt : p < m := lt_of_le_of_ne (hub hp) hpm
    obtain ⟨hpn, hmn, rfl⟩ := adjacent_of_isMaxOn hL hp hm hlt
    have heq : L n p = L n (p + 1) :=
      le_antisymm (isMaxOn_iff.1 hm.2 p hp.1) (isMaxOn_iff.1 hp.2 _ hm.1)
    have h := (L_eq_L_iff hL hp.1 hm.1 hpn hmn).1 heq
    refine ⟨by have := hp.1.1; omega, ?_⟩
    push_cast
    rw [add_sub_cancel_right]
    exact_mod_cast h
  · rintro ⟨hm, h⟩
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    push_cast at h
    rw [add_sub_cancel_right] at h
    rw [HasTwoMaximizers, maximizers_eq_pair hL (p := p) (by omega) (by exact_mod_cast h)]
    refine ⟨Set.encard_pair (Nat.lt_succ_self p).ne, Or.inr rfl, ?_⟩
    rintro k (rfl | rfl) <;> omega

/-- L_a(k) が最大となる k の値が 2 個ある 2 以上の整数 a が存在する（a = 5，m = 4）。 -/
theorem exists_hasTwoMaximizers {L : ℕ → ℕ → ℝ} (hL : IsL L) :
    ∃ a m, 2 ≤ a ∧ HasTwoMaximizers L a m := by
  refine ⟨5, 4, by norm_num, (hasTwoMaximizers_iff hL).2 ?_⟩
  norm_num

/-- (ヌ) AB = BC となる x の値は 1/√2。 -/
theorem part1 (x : ℝ) :
    (∃ y, Cond x y ∧ dist (A x) (B x y) = dist (B x y) (C y)) ↔ x = 1 / √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  constructor
  · rintro ⟨y, hc, h⟩
    obtain ⟨hxy, hx, hy⟩ := cond_iff.1 hc
    rw [dist_A_B hy, dist_B_C hx] at h
    subst h
    rw [eq_div_iff h2.ne', ← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow,
      Real.sq_sqrt zero_le_two]
    linarith
  · rintro rfl
    have hx : 0 < 1 / √2 := by positivity
    refine ⟨1 / √2, cond_iff.2 ⟨?_, hx, hx⟩, by rw [dist_A_B hx, dist_B_C hx]⟩
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num

/-- (ネ) L_4(k)（k = 1, 2, 3）の最大値は √7/4。 -/
theorem part2 {L : ℕ → ℕ → ℝ} (hL : IsL L) : IsGreatest (L 4 '' Set.Ico 1 4) (√7 / 4) := by
  have h₁ : L 4 1 = 1 / 4 := by
    rw [L_eq_div hL (by simp) (by norm_num)]; norm_num
  have h₂ : L 4 2 = 2 / 4 := by
    rw [L_eq_div hL (by simp) (by norm_num)]; norm_num
  have h₃ : L 4 3 = √7 / 4 := by
    rw [L_eq_sqrt hL (by simp) (by norm_num),
      show 1 - ((3 : ℕ) / (4 : ℕ) : ℝ) ^ 2 = 7 / 4 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h7 : 2 ≤ √7 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨⟨3, by simp, h₃⟩, ?_⟩
  rintro _ ⟨k, ⟨hk₁, hk₂⟩, rfl⟩
  interval_cases k
  · rw [h₁]; linarith
  · rw [h₂]; linarith
  · exact h₃.le

/-- (ノ)(ハ) L_5(k) が最大となる k の値は 3 と 4 の 2 個。 -/
theorem part3 {L : ℕ → ℕ → ℝ} (hL : IsL L) : maximizers L 5 = {3, 4} := by
  have h₁ : L 5 1 = 1 / 5 := by
    rw [L_eq_div hL (by simp) (by norm_num)]; norm_num
  have h₂ : L 5 2 = 2 / 5 := by
    rw [L_eq_div hL (by simp) (by norm_num)]; norm_num
  have h₃ : L 5 3 = 3 / 5 := by
    rw [L_eq_div hL (by simp) (by norm_num)]; norm_num
  have h₄ : L 5 4 = 3 / 5 := by
    rw [L_eq_sqrt hL (by simp) (by norm_num),
      show 1 - ((4 : ℕ) / (5 : ℕ) : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : ∀ k ∈ Set.Ico 1 5, L 5 k ≤ 3 / 5 := by
    rintro k ⟨hk₁, hk₂⟩
    interval_cases k <;> simp only [h₁, h₂, h₃, h₄] <;> norm_num
  ext k
  constructor
  · rintro ⟨⟨hk₁, hk₂⟩, hk⟩
    have h := isMaxOn_iff.1 hk 3 (by simp)
    interval_cases k
    · norm_num [h₁, h₃] at h
    · norm_num [h₂, h₃] at h
    · simp
    · simp
  · rintro (rfl | rfl)
    · exact ⟨by simp, isMaxOn_iff.2 fun k hk ↦ (hmax k hk).trans h₃.ge⟩
    · exact ⟨by simp, isMaxOn_iff.2 fun k hk ↦ (hmax k hk).trans h₄.ge⟩

/-- a² = (m - 1)² + m² を m の2次方程式 2m² - 2m + 1 - a² = 0 とみて解くと，
m > 0 より m = (1 + √(2a² - 1))/2。 -/
theorem eq_of_sq_eq {a m : ℕ} (hm : 2 ≤ m) (h : (a : ℤ) ^ 2 = (m - 1) ^ 2 + m ^ 2) :
    (m : ℝ) = (1 + √(2 * a ^ 2 - 1)) / 2 := by
  have h' : (a : ℝ) ^ 2 = (m - 1) ^ 2 + m ^ 2 := by exact_mod_cast h
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [show 2 * (a : ℝ) ^ 2 - 1 = (2 * m - 1) ^ 2 by rw [h']; ring, Real.sqrt_sq (by linarith)]
  ring

/-- (ヒ) L_a(k) が最大となる k の値が 2 個あるとき，大きい方は m = (1 + √(2a² - 1))/2，
(フ) そのとき b = 3a + 4m - 2 とおくと，L_b(k) が最大となる k の値も 2 個あり，大きい方は
2a + 3m - 1（a ≧ 2 なので，自然数の引き算で切り捨ては起きない）。 -/
theorem part4 {L : ℕ → ℕ → ℝ} (hL : IsL L) {a m : ℕ} (ha : 2 ≤ a)
    (h : HasTwoMaximizers L a m) :
    (m : ℝ) = (1 + √(2 * a ^ 2 - 1)) / 2 ∧
      HasTwoMaximizers L (3 * a + 4 * m - 2) (2 * a + 3 * m - 1) := by
  obtain ⟨hm, h⟩ := (hasTwoMaximizers_iff hL).1 h
  refine ⟨eq_of_sq_eq hm h, (hasTwoMaximizers_iff hL).2 ⟨by omega, ?_⟩⟩
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linear_combination h

namespace Alt.Pell

/-- L_n(k) が最大となる k の値が 2 個あり，大きい方が m であることは，m ≧ 2 かつ
(2m - 1) + n√2 のノルム (2m - 1)² - 2n² が -1 であることと同値（ペル方程式）。 -/
theorem hasTwoMaximizers_iff_norm {L : ℕ → ℕ → ℝ} (hL : IsL L) {n m : ℕ} :
    HasTwoMaximizers L n m ↔ 2 ≤ m ∧ (⟨2 * m - 1, n⟩ : ℤ√2).norm = -1 := by
  rw [hasTwoMaximizers_iff hL, Zsqrtd.norm_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination -2 * h
  · linarith

/-- (ヒ)(フ) 別解（ペル方程式）：x = 2m - 1 とおくと条件は x² - 2a² = -1 となり，ノルム 1 の
3 + 2√2 を x + a√2 に掛けると次の解 (2(2a + 3m - 1) - 1) + b√2 が得られる。 -/
theorem part4 {L : ℕ → ℕ → ℝ} (hL : IsL L) {a m : ℕ} (ha : 2 ≤ a)
    (h : HasTwoMaximizers L a m) :
    (m : ℝ) = (1 + √(2 * a ^ 2 - 1)) / 2 ∧
      HasTwoMaximizers L (3 * a + 4 * m - 2) (2 * a + 3 * m - 1) := by
  obtain ⟨hm, h⟩ := (hasTwoMaximizers_iff_norm hL).1 h
  constructor
  · have hx : (2 * m - 1 : ℝ) ^ 2 = 2 * a ^ 2 - 1 := by
      rw [Zsqrtd.norm_def] at h
      have h' : (2 * m - 1 : ℝ) * (2 * m - 1) - 2 * a * a = -1 := by exact_mod_cast h
      linarith
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← hx, Real.sqrt_sq (by linarith)]
    ring
  · refine (hasTwoMaximizers_iff_norm hL).2 ⟨by omega, ?_⟩
    have hmul : (⟨2 * (2 * a + 3 * m - 1 : ℕ) - 1, (3 * a + 4 * m - 2 : ℕ)⟩ : ℤ√2) =
        ⟨3, 2⟩ * ⟨2 * m - 1, a⟩ := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Zsqrtd.ext_iff]
      push_cast
      constructor <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    rw [hmul, Zsqrtd.norm_mul, h, Zsqrtd.norm_def]
    norm_num

end Alt.Pell

end NyushiMath.Keio.Y2025.SciEng.Problem05
