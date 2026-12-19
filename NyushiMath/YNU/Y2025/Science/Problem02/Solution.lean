module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem02/README.md)

さいころ 1 個を 3 回投げた結果は，出た目の組 (n₁, n₂, n₃) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem02

open Real

/-- さいころ 1 個を 3 回投げたときの目の組 (n₁, n₂, n₃) の全体：n₁, n₂, n₃ はそれぞれ 1 以上
6 以下の整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (n₁, n₂, n₃) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- 原点 O。 -/
def O : ℝ × ℝ := (0, 0)

/-- 目 n で定まる点 A(cos (2n/5)π, sin (2n/5)π)。 -/
noncomputable def A (n : ℕ) : ℝ × ℝ := (cos (2 * (n : ℝ) / 5 * π), sin (2 * (n : ℝ) / 5 * π))

/-- ベクトル a→，b→ が平行：a→ ≠ 0→，b→ ≠ 0→ で，a→ = k b→ となる実数 k がある。 -/
def IsParallel (a b : ℝ × ℝ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ∃ k : ℝ, a = k • b

/-- 目の組 (n₁, n₂, n₃) で，OA₁→ + OA₂→ と OA₃→ が平行。 -/
def Parallel (t : ℕ × ℕ × ℕ) : Prop :=
  IsParallel ((A t.1 - O) + (A t.2.1 - O)) (A t.2.2 - O)

/-- (3) の対象：OA₁→ + OA₂→ と OA₃→ が平行になるという条件のもとで，n₁，n₂，n₃ がすべて奇数で
ある条件付き確率。 -/
noncomputable def condProb : ℚ :=
  prob (fun t ↦ Parallel t ∧ (Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)) / prob Parallel

/-- 2 つの角 a，b について，(cos a, sin a) = (cos b, sin b) となるのは cos (a - b) = 1 のとき。 -/
theorem cos_sin_eq_iff (a b : ℝ) : (cos a = cos b ∧ sin a = sin b) ↔ cos (a - b) = 1 := by
  constructor
  · rintro ⟨hc, hs⟩
    rw [cos_sub, hc, hs]
    linear_combination sin_sq_add_cos_sq b
  · intro h
    -- sin² (a - b) = 1 - cos² (a - b) = 0。
    have hs : sin (a - b) = 0 := by
      have h' := sin_sq_add_cos_sq (a - b)
      rw [h] at h'
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linarith)
    have hc' := cos_add (a - b) b
    have hs' := sin_add (a - b) b
    rw [sub_add_cancel, h, hs] at hc' hs'
    constructor
    · rw [hc']
      ring
    · rw [hs']
      ring

/-- 点 A(n) と A(m) が一致するのは n と m を 5 で割った余りが等しいとき：(2n/5)π と (2m/5)π の差が
2π の整数倍になるとき。したがって A₁ が B₁, …, B₅ と一致するのはそれぞれ n₁ = 1, 6，n₁ = 2，…，
n₁ = 5 のとき。 -/
theorem A_eq_A_iff (n m : ℕ) : A n = A m ↔ n % 5 = m % 5 := by
  rw [A, A, Prod.mk.injEq, cos_sin_eq_iff, cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    -- k · 2π = (2(n - m)/5)π より n - m = 5k。
    have h : ((n : ℝ) - m - 5 * k) * (2 * π / 5) = 0 := by linear_combination -hk
    have h' : (n : ℝ) - m = 5 * k := by
      have := (mul_eq_zero.mp h).resolve_right (by positivity)
      linarith
    have : (n : ℤ) - m = 5 * k := by exact_mod_cast h'
    omega
  · intro h
    obtain ⟨k, hk⟩ : (5 : ℤ) ∣ (n : ℤ) - m := by omega
    have hk' : (n : ℝ) - m = 5 * k := by exact_mod_cast hk
    exact ⟨k, by linear_combination (-(2 * π / 5)) * hk'⟩

/-- 和積の公式：OA₁→ + OA₂→ = 2cos((n₁ - n₂)/5)π · (cos((n₁ + n₂)/5)π, sin((n₁ + n₂)/5)π)。 -/
theorem OA_add_OA (n₁ n₂ : ℕ) :
    (A n₁ - O) + (A n₂ - O) = (2 * cos (((n₁ : ℝ) - n₂) / 5 * π)) •
      (cos (((n₁ : ℝ) + n₂) / 5 * π), sin (((n₁ : ℝ) + n₂) / 5 * π)) := by
  simp only [A, O, Prod.mk_sub_mk, sub_zero, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul,
    cos_add_cos, sin_add_sin]
  rw [show (2 * (n₁ : ℝ) / 5 * π + 2 * (n₂ : ℝ) / 5 * π) / 2 = ((n₁ : ℝ) + n₂) / 5 * π by ring,
    show (2 * (n₁ : ℝ) / 5 * π - 2 * (n₂ : ℝ) / 5 * π) / 2 = ((n₁ : ℝ) - n₂) / 5 * π by ring]
  ext <;> ring

/-- cos((n₁ - n₂)/5)π ≠ 0：(n₁ - n₂)/5 π = (2k + 1)π/2 とすると 2(n₁ - n₂) = 5(2k + 1) となり，
左辺は偶数，右辺は奇数で矛盾する。 -/
theorem cos_ne_zero_of_nat (n₁ n₂ : ℕ) : cos (((n₁ : ℝ) - n₂) / 5 * π) ≠ 0 := by
  rw [cos_ne_zero_iff]
  intro k hk
  have h : (2 * ((n₁ : ℝ) - n₂) - 5 * (2 * k + 1)) * (π / 10) = 0 := by linear_combination hk
  have h' : 2 * ((n₁ : ℝ) - n₂) = 5 * (2 * k + 1) := by
    have := (mul_eq_zero.mp h).resolve_right (by positivity)
    linarith
  have : 2 * ((n₁ : ℤ) - n₂) = 5 * (2 * k + 1) := by exact_mod_cast h'
  omega

/-- c ≠ 0 のとき，c (cos φ, sin φ) と (cos ψ, sin ψ) が平行になるのは sin(φ - ψ) = 0 のとき。 -/
theorem isParallel_iff {c φ ψ : ℝ} (hc : c ≠ 0) :
    IsParallel (c • (cos φ, sin φ)) (cos ψ, sin ψ) ↔ sin (φ - ψ) = 0 := by
  -- (cos θ, sin θ) は大きさ 1 なので零ベクトルでない。
  have hu : ∀ θ : ℝ, ((cos θ, sin θ) : ℝ × ℝ) ≠ 0 := fun θ h ↦ by
    rw [Prod.mk_eq_zero] at h
    have h' := sin_sq_add_cos_sq θ
    rw [h.1, h.2] at h'
    norm_num at h'
  constructor
  · rintro ⟨-, -, k, hk⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk
    obtain ⟨h₁, h₂⟩ := hk
    -- c sin(φ - ψ) = c (sin φ cos ψ - cos φ sin ψ) = k (sin ψ cos ψ - cos ψ sin ψ) = 0。
    have : c * sin (φ - ψ) = 0 := by
      rw [sin_sub]
      linear_combination cos ψ * h₂ - sin ψ * h₁
    exact (mul_eq_zero.mp this).resolve_left hc
  · intro h
    -- φ = (φ - ψ) + ψ と加法定理より (cos φ, sin φ) = cos(φ - ψ) (cos ψ, sin ψ)。
    have hc' := cos_add (φ - ψ) ψ
    have hs' := sin_add (φ - ψ) ψ
    rw [sub_add_cancel, h] at hc' hs'
    refine ⟨smul_ne_zero hc (hu φ), hu ψ, c * cos (φ - ψ), ?_⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor
    · rw [hc']
      ring
    · rw [hs']
      ring

/-- OA₁→ + OA₂→ と OA₃→ が平行になるのは n₁ + n₂ と 2n₃ を 5 で割った余りが等しいとき：
OA₁→ + OA₂→ は向き ((n₁ + n₂)/5)π，OA₃→ は向き (2n₃/5)π のベクトルで，その差が π の整数倍になる
ときに平行になる。 -/
theorem parallel_iff (n₁ n₂ n₃ : ℕ) : Parallel (n₁, n₂, n₃) ↔ (n₁ + n₂) % 5 = 2 * n₃ % 5 := by
  have hc : 2 * cos (((n₁ : ℝ) - n₂) / 5 * π) ≠ 0 :=
    mul_ne_zero two_ne_zero (cos_ne_zero_of_nat n₁ n₂)
  have h₃ : A n₃ - O = (cos (2 * (n₃ : ℝ) / 5 * π), sin (2 * (n₃ : ℝ) / 5 * π)) := by
    simp [A, O]
  change IsParallel ((A n₁ - O) + (A n₂ - O)) (A n₃ - O) ↔ _
  rw [OA_add_OA, h₃, isParallel_iff hc, sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    -- kπ = ((n₁ + n₂)/5)π - (2n₃/5)π より n₁ + n₂ - 2n₃ = 5k。
    have h : ((n₁ : ℝ) + n₂ - 2 * n₃ - 5 * k) * (π / 5) = 0 := by linear_combination -hk
    have h' : (n₁ : ℝ) + n₂ - 2 * n₃ = 5 * k := by
      have := (mul_eq_zero.mp h).resolve_right (by positivity)
      linarith
    have : (n₁ : ℤ) + n₂ - 2 * n₃ = 5 * k := by exact_mod_cast h'
    omega
  · intro h
    obtain ⟨k, hk⟩ : (5 : ℤ) ∣ (n₁ : ℤ) + n₂ - 2 * n₃ := by omega
    have hk' : (n₁ : ℝ) + n₂ - 2 * n₃ = 5 * k := by exact_mod_cast hk
    exact ⟨k, by linear_combination (-(π / 5)) * hk'⟩

/-- 1 以上 6 以下の目 n₁，n₂，n₃ で A₁，A₂，A₃ がすべて一致するのは，すべて B₁ に一致する
（n₁，n₂，n₃ ∈ {1, 6}）か，すべて B₂，…，B₅ のどれかに一致する（n₁ = n₂ = n₃ ∈ {2, 3, 4, 5}）とき。 -/
theorem all_eq_iff {n₁ n₂ n₃ : ℕ} (h₁ : n₁ ∈ Finset.Icc 1 6) (h₂ : n₂ ∈ Finset.Icc 1 6)
    (h₃ : n₃ ∈ Finset.Icc 1 6) :
    (A n₁ = A n₂ ∧ A n₂ = A n₃) ↔
      (n₁, n₂, n₃) ∈ ({1, 6} ×ˢ {1, 6} ×ˢ {1, 6} ∪
        {(2, 2, 2), (3, 3, 3), (4, 4, 4), (5, 5, 5)} : Finset (ℕ × ℕ × ℕ)) := by
  rw [Finset.mem_Icc] at h₁ h₂ h₃
  rw [A_eq_A_iff, A_eq_A_iff]
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h₁₂, h₂₃⟩
    by_cases h : n₁ % 5 = 1
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · -- n₁ ∈ {2, 3, 4, 5} で，n₂，n₃ は n₁ と一致する。
      obtain rfl : n₂ = n₁ := by omega
      obtain rfl : n₃ = n₂ := by omega
      right
      omega
  · rintro (⟨h₁ | h₁, h₂ | h₂, h₃ | h₃⟩ | h | h | h | h) <;> omega

/-- (1) 点 A₁，A₂，A₃ がすべて一致する確率は 1/18。 -/
theorem part1 : prob (fun (n₁, n₂, n₃) ↦ A n₁ = A n₂ ∧ A n₂ = A n₃) = 1 / 18 := by
  -- すべて B₁ に一致する（n₁，n₂，n₃ ∈ {1, 6}）2³ 通りと，すべて B₂，…，B₅ に一致する 4 通り。
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      (fun (n₁, n₂, n₃) ↦ A n₁ = A n₂ ∧ A n₂ = A n₃) t} =
      ↑(({1, 6} ×ˢ {1, 6} ×ˢ {1, 6} : Finset (ℕ × ℕ × ℕ)) ∪
        {(2, 2, 2), (3, 3, 3), (4, 4, 4), (5, 5, 5)}) := by
    ext ⟨n₁, n₂, n₃⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨ht, h⟩
      rw [outcomes, Finset.mem_product, Finset.mem_product] at ht
      exact (all_eq_iff ht.1 ht.2.1 ht.2.2).mp h
    · intro h
      have hb : n₁ ∈ Finset.Icc 1 6 ∧ n₂ ∈ Finset.Icc 1 6 ∧ n₃ ∈ Finset.Icc 1 6 := by
        have h' := h
        simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at h'
        simp only [Finset.mem_Icc]
        omega
      refine ⟨?_, (all_eq_iff hb.1 hb.2.1 hb.2.2).mpr h⟩
      rw [outcomes, Finset.mem_product, Finset.mem_product]
      exact hb
  rw [prob, hS, Set.ncard_coe_finset, Finset.card_union_of_disjoint (by decide),
    Finset.card_product, Finset.card_product]
  norm_num

/-- 表の各 (n₁, n₂) について，OA₁→ + OA₂→ と OA₃→ が平行になる n₃ の個数：A₃ が一致すべき点が
B₁（n₁ + n₂ ≡ 2 (mod 5)）なら n₃ = 1, 6 の 2 通り，B₂，…，B₅ なら 1 通り。 -/
theorem card_n₃ (n₁ n₂ : ℕ) :
    ((Finset.Icc 1 6).filter (fun n₃ ↦ (n₁ + n₂) % 5 = 2 * n₃ % 5)).card =
      if (n₁ + n₂) % 5 = 2 then 2 else 1 := by
  have hr : (n₁ + n₂) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize (n₁ + n₂) % 5 = r at hr ⊢
  interval_cases r <;> decide

/-- OA₁→ + OA₂→ と OA₃→ が平行になる目の組は 44 通り：表の 36 個の (n₁, n₂) のうち，A₃ が B₁ に
一致すべきもの 8 個は n₃ が 2 通り，残り 28 個は 1 通りで，8 · 2 + 28 · 1 = 44。 -/
theorem card_parallel :
    (outcomes.filter (fun t ↦ (t.1 + t.2.1) % 5 = 2 * t.2.2 % 5)).card = 44 := by
  rw [outcomes, Finset.card_filter, Finset.sum_product]
  simp_rw [Finset.sum_product, ← Finset.card_filter, card_n₃]
  decide

/-- (2) OA₁→ + OA₂→ と OA₃→ が平行になる確率は 11/54。 -/
theorem part2 : prob Parallel = 11 / 54 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | Parallel t} =
      ↑(outcomes.filter (fun t ↦ (t.1 + t.2.1) % 5 = 2 * t.2.2 % 5)) := by
    ext ⟨n₁, n₂, n₃⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, parallel_iff, Finset.mem_coe]
  rw [prob, hS, Set.ncard_coe_finset, card_parallel]
  norm_num

/-- OA₁→ + OA₂→ と OA₃→ が平行で，n₁，n₂，n₃ がすべて奇数である確率は 5/216：(A₁, A₂, A₃) が
(B₁, B₁, B₁)，(B₁, B₅, B₃)，(B₃, B₃, B₃)，(B₅, B₁, B₃)，(B₅, B₅, B₅) で，奇数の目でそれぞれの点に
一致するのは 1，3，5 の 1 通りずつ。 -/
theorem prob_parallel_odd :
    prob (fun t ↦ Parallel t ∧ (Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)) = 5 / 216 := by
  have hS : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      Parallel t ∧ (Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)} =
      ↑({(1, 1, 1), (1, 5, 3), (3, 3, 3), (5, 1, 3), (5, 5, 5)} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨n₁, n₂, n₃⟩
    simp only [Set.mem_ofPred_eq, parallel_iff, Nat.odd_iff, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, outcomes,
      Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩, h₃, h₃'⟩, h, o₁, o₂, o₃⟩
      -- 奇数の目は 1，3，5。
      obtain rfl | rfl | rfl : n₁ = 1 ∨ n₁ = 3 ∨ n₁ = 5 := by omega
      all_goals obtain rfl | rfl | rfl : n₂ = 1 ∨ n₂ = 3 ∨ n₂ = 5 := by omega
      all_goals omega
    · intro h
      omega
  rw [prob, hS, Set.ncard_coe_finset]
  norm_num

/-- (3) OA₁→ + OA₂→ と OA₃→ が平行になるという条件のもとで，n₁，n₂，n₃ がすべて奇数である
条件付き確率は 5/44。 -/
theorem part3 : condProb = 5 / 44 := by
  -- (5/216) ÷ (11/54) = 5/44。
  rw [condProb, prob_parallel_odd, part2]
  norm_num

end NyushiMath.YNU.Y2025.Science.Problem02
