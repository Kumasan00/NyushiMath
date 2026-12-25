module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem02/README.md)

実数の組 (a, b) を `ℝ × ℝ` の点 (a, b) と同一視して図示する。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem02

/-- 方程式 (*) の左辺 (a² + b² - 4)x² + 2(a + b - 2)x + 1。 -/
def f (a b x : ℝ) : ℝ := (a ^ 2 + b ^ 2 - 4) * x ^ 2 + 2 * (a + b - 2) * x + 1

/-- 方程式 (*) が x = r を重解としてもつ：(*) の左辺が，0 でない定数 c を用いて c(x - r)² と
因数分解される（x についての恒等式）。 -/
def IsDoubleRoot (a b r : ℝ) : Prop := ∃ c ≠ 0, ∀ x, f a b x = c * (x - r) ^ 2

/-- (2) の対象：方程式 (*) がただ1つの実数解をもつ点 (a, b) の存在範囲。異なる実数解の個数を
数えるので，2重解は1つと数える。x² の係数が 0 の場合も含む。 -/
def region : Set (ℝ × ℝ) := {(a, b) : ℝ × ℝ | {x | f a b x = 0}.encard = 1}

/-- 係数比較：(*) の左辺が c(x - 2)² に等しいのは，a² + b² - 4 = c，2(a + b - 2) = -4c，1 = 4c の
とき。 -/
theorem forall_f_eq_iff (a b c : ℝ) :
    (∀ x, f a b x = c * (x - 2) ^ 2) ↔
      a ^ 2 + b ^ 2 - 4 = c ∧ 2 * (a + b - 2) = -4 * c ∧ 1 = 4 * c := by
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h (-1)
    unfold f at h₀ h₁ h₂
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h₁, h₂, h₃⟩ x
    unfold f
    linear_combination x ^ 2 * h₁ + x * h₂ + h₃

/-- (*) が x = 2 を重解としてもつのは，a² + b² = 17/4，a + b = 3/2 のとき（c = 1/4）。 -/
theorem isDoubleRoot_two_iff (a b : ℝ) :
    IsDoubleRoot a b 2 ↔ a ^ 2 + b ^ 2 = 17 / 4 ∧ a + b = 3 / 2 := by
  simp only [IsDoubleRoot, forall_f_eq_iff]
  constructor
  · rintro ⟨c, -, h₁, h₂, h₃⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨1 / 4, by norm_num, ?_, ?_, ?_⟩ <;> linarith

/-- a² + b² = 17/4，a + b = 3/2 のとき ab = -1 で，a は 2t² - 3t - 2 = (2t + 1)(t - 2) = 0 の解。 -/
theorem eq_or_eq_of_sq_add_sq {a b : ℝ} (h₁ : a ^ 2 + b ^ 2 = 17 / 4) (h₂ : a + b = 3 / 2) :
    a = 2 ∨ a = -1 / 2 := by
  have hab : a * b = -1 := by linear_combination ((a + b + 3 / 2) * h₂ - h₁) / 2
  have h : (a - 2) * (2 * a + 1) = 0 := by linear_combination 2 * a * h₂ - 2 * hab
  exact (mul_eq_zero.1 h).imp (fun h ↦ by linarith) fun h ↦ by linarith

/-- (1) 方程式 (*) が x = 2 を重解としてもつ (a, b) の組は (2, -1/2)，(-1/2, 2)。 -/
theorem part1 : {(a, b) : ℝ × ℝ | IsDoubleRoot a b 2} = {(2, -1 / 2), (-1 / 2, 2)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, isDoubleRoot_two_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact (eq_or_eq_of_sq_add_sq h₁ h₂).imp (fun h ↦ ⟨h, by linarith⟩) fun h ↦ ⟨h, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- (*) がただ1つの実数解をもつことを ∃! で書く。 -/
theorem mem_region_iff (a b : ℝ) : (a, b) ∈ region ↔ ∃! x, f a b x = 0 := by
  change {x | f a b x = 0}.encard = 1 ↔ _
  simp only [Set.encard_eq_one, Set.eq_singleton_iff_unique_mem]
  rfl

/-- (i) a² + b² - 4 ≠ 0 のとき，(*) がただ1つの実数解をもつのは，判別式が 0，すなわち
(a - 2)(b - 2) = 0 のとき。 -/
theorem existsUnique_iff_of_ne {a b : ℝ} (h : a ^ 2 + b ^ 2 - 4 ≠ 0) :
    (∃! x, f a b x = 0) ↔ a = 2 ∨ b = 2 := by
  have hD : discrim (a ^ 2 + b ^ 2 - 4) (2 * (a + b - 2)) 1 = 8 * ((a - 2) * (b - 2)) := by
    unfold discrim
    ring
  have hf (x : ℝ) :
      f a b x = (a ^ 2 + b ^ 2 - 4) * (x * x) + 2 * (a + b - 2) * x + 1 := by
    unfold f
    ring
  simp only [hf]
  rw [← discrim_eq_zero_iff h, hD, mul_eq_zero_iff_left (by norm_num), mul_eq_zero, sub_eq_zero,
    sub_eq_zero]

/-- (ii) a² + b² - 4 = 0 のとき，(*) は 2(a + b - 2)x + 1 = 0 となり，ただ1つの実数解をもつのは
a + b - 2 ≠ 0 のとき。 -/
theorem existsUnique_iff_of_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 - 4 = 0) :
    (∃! x, f a b x = 0) ↔ a + b - 2 ≠ 0 := by
  simp only [f, h, zero_mul, zero_add]
  constructor
  · rintro ⟨x, hx, -⟩ h₀
    simp [h₀] at hx
  · intro h₀
    refine ⟨-1 / (2 * (a + b - 2)), by field_simp; ring, fun y hy ↦ ?_⟩
    rw [eq_div_iff (mul_ne_zero two_ne_zero h₀)]
    linarith

/-- 円 a² + b² = 4 と直線 a + b = 2 の共有点は (2, 0)，(0, 2)。 -/
theorem circle_inter_line_iff (a b : ℝ) :
    a ^ 2 + b ^ 2 - 4 = 0 ∧ a + b - 2 = 0 ↔ a = 2 ∧ b = 0 ∨ a = 0 ∧ b = 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have h : a * (a - 2) = 0 := by linear_combination h₁ / 2 - (b - a + 2) / 2 * h₂
    rcases mul_eq_zero.1 h with h | h
    · exact .inr ⟨h, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- (2) 方程式 (*) がただ1つの実数解をもつ点 (a, b) の存在範囲は，円 a² + b² = 4 と
2直線 a = 2，b = 2 の合併から，2点 (2, 0)，(0, 2) を除いた図形。 -/
theorem part2 :
    region = {(a, b) : ℝ × ℝ | a ^ 2 + b ^ 2 = 4 ∨ a = 2 ∨ b = 2} \ {(2, 0), (0, 2)} := by
  ext ⟨a, b⟩
  simp only [mem_region_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, ← circle_inter_line_iff, ← sub_eq_zero (b := (4 : ℝ))]
  by_cases h : a ^ 2 + b ^ 2 - 4 = 0
  · simp [existsUnique_iff_of_eq h, h]
  · simp [existsUnique_iff_of_ne h, h]

namespace Alt.Reciprocal

/-- x = 0 は (*) の解でないので，t = 1/x とおくと，(*) の実数解 x は
(t + a + b - 2)² = 2(a - 2)(b - 2) の 0 でない実数解 t と1対1に対応する。 -/
theorem existsUnique_iff (a b : ℝ) :
    (∃! x, f a b x = 0) ↔
      ∃! t, t ≠ 0 ∧ (t + (a + b - 2)) ^ 2 = 2 * ((a - 2) * (b - 2)) := by
  have key {x : ℝ} (hx : x ≠ 0) :
      f a b x = 0 ↔ (x⁻¹ + (a + b - 2)) ^ 2 = 2 * ((a - 2) * (b - 2)) := by
    have h : f a b x = x ^ 2 * ((x⁻¹ + (a + b - 2)) ^ 2 - 2 * ((a - 2) * (b - 2))) := by
      unfold f
      field_simp
      ring
    rw [h, mul_eq_zero_iff_left (pow_ne_zero 2 hx), sub_eq_zero]
  have hne {x : ℝ} (hx : f a b x = 0) : x ≠ 0 := by
    rintro rfl
    simp [f] at hx
  constructor
  · rintro ⟨x, hx, hu⟩
    refine ⟨x⁻¹, ⟨inv_ne_zero (hne hx), (key (hne hx)).1 hx⟩, fun t ⟨ht, h⟩ ↦ ?_⟩
    rw [← hu t⁻¹ ((key (inv_ne_zero ht)).2 (by rwa [inv_inv])), inv_inv]
  · rintro ⟨t, ⟨ht, h⟩, hu⟩
    refine ⟨t⁻¹, (key (inv_ne_zero ht)).2 (by rwa [inv_inv]), fun x hx ↦ ?_⟩
    rw [← hu x⁻¹ ⟨inv_ne_zero (hne hx), (key (hne hx)).1 hx⟩, inv_inv]

/-- (t + p)² = q が 0 でない実数解をただ1つもつのは，0 でない重解をもつ（q = 0，p ≠ 0）か，
2解の一方だけが 0 である（p² = q，p ≠ 0）とき。 -/
theorem existsUnique_ne_zero_iff (p q : ℝ) :
    (∃! t, t ≠ 0 ∧ (t + p) ^ 2 = q) ↔ (p ^ 2 = q ∨ q = 0) ∧ p ≠ 0 := by
  constructor
  · rintro ⟨t, ⟨ht, h⟩, hu⟩
    -- t が解なら，もう一方の解は -2p - t
    by_cases h₀ : -2 * p - t = 0
    · have hp : p ≠ 0 := fun hp ↦ ht (by rw [hp] at h₀; linarith)
      exact ⟨.inl (by rw [← h, show t = -2 * p by linarith]; ring), hp⟩
    · have ht' : t = -p := by linarith [hu _ ⟨h₀, by rw [← h]; ring⟩]
      exact ⟨.inr (by rw [← h, ht']; ring), fun hp ↦ ht (by rw [ht', hp, neg_zero])⟩
  · rintro ⟨rfl | rfl, hp⟩
    · refine ⟨-2 * p, ⟨mul_ne_zero (by norm_num) hp, by ring⟩, fun t ⟨ht, h⟩ ↦ ?_⟩
      have : t * (t + 2 * p) = 0 := by linear_combination h
      linarith [(mul_eq_zero.1 this).resolve_left ht]
    · refine ⟨-p, ⟨neg_ne_zero.2 hp, by ring⟩, fun t ⟨_, h⟩ ↦ ?_⟩
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h]

/-- (2) 別解（逆数の置き換え）：方程式 (*) がただ1つの実数解をもつ点 (a, b) の存在範囲は，
円 a² + b² = 4 と2直線 a = 2，b = 2 の合併から，2点 (2, 0)，(0, 2) を除いた図形。 -/
theorem part2 :
    region = {(a, b) : ℝ × ℝ | a ^ 2 + b ^ 2 = 4 ∨ a = 2 ∨ b = 2} \ {(2, 0), (0, 2)} := by
  ext ⟨a, b⟩
  have h₁ : (a + b - 2) ^ 2 = 2 * ((a - 2) * (b - 2)) ↔ a ^ 2 + b ^ 2 = 4 := by
    constructor <;> intro h <;> linear_combination h
  have h₂ : 2 * ((a - 2) * (b - 2)) = 0 ↔ a = 2 ∨ b = 2 := by
    rw [mul_eq_zero_iff_left two_ne_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp only [mem_region_iff, existsUnique_iff, existsUnique_ne_zero_iff, h₁, h₂, Set.mem_sdiff,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine and_congr_right fun h ↦ not_congr ⟨fun hp ↦ ?_, ?_⟩
  · -- 直線 a + b = 2 上では，a² + b² = 4，a = 2，b = 2 のどれからも (2, 0)，(0, 2) に限られる
    refine (circle_inter_line_iff a b).1 ⟨?_, hp⟩
    rcases h with h | rfl | rfl
    · linarith
    · rw [show b = 0 by linarith]; norm_num
    · rw [show a = 0 by linarith]; norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Alt.Reciprocal

end NyushiMath.OMPU.Y2026.Medicine.Problem02
