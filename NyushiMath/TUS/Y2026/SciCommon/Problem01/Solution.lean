module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.IntermediateValue
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Trigonometric

/-!
# 東京理科大学 2026年度入試 理学部第一部 学部共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2026/SciCommon/Problem01/README.md)

(3) では，さいころを 3 回投げた結果を `ω : Fin 3 → Fin 6` で表し，`ω 0`，`ω 1`，`ω 2` を順に 1，2，3 回目の
結果とする。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2026.SciCommon.Problem01

open Finset EuclideanGeometry Real

/-- 方程式 ① の左辺 3 sin x - sin 3x - k cos² x + 4。 -/
noncomputable def lhs (k x : ℝ) : ℝ := 3 * sin x - sin (3 * x) - k * cos x ^ 2 + 4

/-- (1) の f(t) = 4t³ + kt² - k + 4（(ア)(イ) の値を代入）。 -/
def f (k t : ℝ) : ℝ := 4 * t ^ 3 + k * t ^ 2 - k + 4

/-- 方程式 ① の解の全体：0 ≦ x < 2π の範囲で ① を満たす x。 -/
def solutions (k : ℝ) : Set ℝ := {x ∈ Set.Ico 0 (2 * π) | lhs k x = 0}

/-- (2) の点 A(2 + 4i)。 -/
noncomputable def A : ℂ := 2 + 4 * Complex.I

/-- △PQR が直角三角形：3つの角のどれかが直角。 -/
def IsRight (P Q R : ℂ) : Prop := ∠ R P Q = π / 2 ∨ ∠ P Q R = π / 2 ∨ ∠ Q R P = π / 2

/-- △PQR が二等辺三角形：3辺のうちどれか2辺の長さが等しい。 -/
def IsIsosceles (P Q R : ℂ) : Prop :=
  dist P Q = dist P R ∨ dist Q R = dist Q P ∨ dist R P = dist R Q

/-- (2) の対象：直線 OA 上になく，△OAB が直角二等辺三角形（直角三角形かつ二等辺三角形）となる
点 B の全体。 -/
def pointsB : Set ℂ := {B | B ∉ line[ℝ, 0, A] ∧ IsRight 0 A B ∧ IsIsosceles 0 A B}

/-- さいころの目：`i : Fin 6` は目 i + 1 を表す。 -/
def face (i : Fin 6) : ℕ := (i : ℕ) + 1

/-- (3) の d = log a - b log c（a，b，c は順に 1，2，3 回目に出た目の数，log は自然対数）。 -/
noncomputable def d (ω : Fin 3 → Fin 6) : ℝ := log (face (ω 0)) - face (ω 1) * log (face (ω 2))

open scoped Classical in
/-- 事象 E の確率：さいころを 3 回投げた結果の 6³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
noncomputable def prob (E : (Fin 3 → Fin 6) → Prop) : ℚ := #{ω | E ω} / 6 ^ 3

/-! ### (1) -/

/-- (ア)(イ) cos²x = 1 - sin²x，sin 3x = 3 sin x - 4 sin³x より，t = sin x とおくと，方程式 ① の左辺は
f(t) と表される。 -/
theorem lhs_eq (k x : ℝ) : lhs k x = f k (sin x) := by
  rw [lhs, f, cos_sq', sin_three_mul]
  ring

/-- f'(t) = 12t² + 2kt = 12t(t + k/6)。 -/
theorem deriv_f (k t : ℝ) : deriv (f k) t = 12 * t * (t + k / 6) := by
  have h := (((hasDerivAt_pow 3 t).const_mul 4).add ((hasDerivAt_pow 2 t).const_mul k)).sub_const k
    |>.add_const 4
  have h : HasDerivAt (f k) (4 * ((3 : ℕ) * t ^ (3 - 1)) + k * ((2 : ℕ) * t ^ (2 - 1))) t := h
  rw [h.deriv]
  norm_num
  ring

/-- f は連続。 -/
theorem continuous_f (k : ℝ) : Continuous (f k) := by
  unfold f
  fun_prop

/-- 増減表：t < -k/6 で f'(t) > 0 だから，f は t ≦ -k/6 で増加。 -/
theorem strictMonoOn_Iic {k : ℝ} (hk₀ : 0 < k) : StrictMonoOn (f k) (Set.Iic (-(k / 6))) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_f k).continuousOn fun t ht ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at ht
  rw [deriv_f]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- 増減表：-k/6 < t < 0 で f'(t) < 0 だから，f は -k/6 ≦ t ≦ 0 で減少。 -/
theorem strictAntiOn_Icc (k : ℝ) : StrictAntiOn (f k) (Set.Icc (-(k / 6)) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_f k).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [deriv_f]
  exact mul_neg_of_neg_of_pos (by linarith [ht.2]) (by linarith [ht.1])

/-- 増減表：t > 0 で f'(t) > 0 だから，f は t ≧ 0 で増加。 -/
theorem strictMonoOn_Ici {k : ℝ} (hk₀ : 0 < k) : StrictMonoOn (f k) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_f k).continuousOn fun t ht ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  rw [deriv_f]
  positivity

/-- (オ) 増減表より，-1 < t < 1 の範囲で f(t) が極大となるのは t = -k/6 のとき。 -/
theorem isLocalMax_set_eq {k : ℝ} (hk₀ : 0 < k) (hk₆ : k < 6) :
    {t ∈ Set.Ioo (-1) 1 | IsLocalMax (f k) t} = {-(k / 6)} := by
  have h₁ := strictMonoOn_Iic hk₀
  have h₂ := strictAntiOn_Icc k
  have h₃ := strictMonoOn_Ici hk₀
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hmax⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn (a := -1) ⟨ht.1.le, h⟩
        (h₁.mono Set.Icc_subset_Iic_self) hmax
    · rcases le_or_gt t 0 with h0 | h0
      · exact NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h, h0⟩ h₂ hmax
      · exact NyushiMath.not_isLocalMax_of_strictMonoOn (b := 1) ⟨h0.le, ht.2⟩
          (h₃.mono Set.Icc_subset_Ici_self) hmax
  · rintro rfl
    refine ⟨⟨by linarith, by linarith⟩, isLocalMax_of_mono_anti (a := -1) (c := 0) (by linarith)
      (by linarith) (h₁.monotoneOn.mono Set.Ioc_subset_Iic_self)
      (h₂.antitoneOn.mono Set.Ico_subset_Icc_self)⟩

/-- (カ) 増減表より，-1 < t < 1 の範囲で f(t) が極小となるのは t = 0 のとき。 -/
theorem isLocalMin_set_eq {k : ℝ} (hk₀ : 0 < k) :
    {t ∈ Set.Ioo (-1) 1 | IsLocalMin (f k) t} = {0} := by
  have h₁ := strictMonoOn_Iic hk₀
  have h₂ := strictAntiOn_Icc k
  have h₃ := strictMonoOn_Ici hk₀
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hmin⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · rcases le_or_gt t (-(k / 6)) with hk | hk
      · exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := -1) ⟨ht.1, hk⟩
          (h₁.mono Set.Icc_subset_Iic_self) hmin
      · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨hk.le, h⟩ h₂ hmin
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn (b := 1) ⟨h, ht.2.le⟩
        (h₃.mono Set.Icc_subset_Ici_self) hmin
  · rintro rfl
    exact ⟨by norm_num, isLocalMin_of_anti_mono (a := -(k / 6)) (c := 1) (by linarith) one_pos
      (h₂.antitoneOn.mono Set.Ioc_subset_Icc_self) (h₃.monotoneOn.mono Set.Ico_subset_Ici_self)⟩

/-- 0 ≦ t ≦ 1 のとき，0 ≦ x < 2π の範囲で sin x = t となるのは x = arcsin t，π - arcsin t のとき。 -/
theorem sin_eq_iff_of_nonneg {x t : ℝ} (hx : x ∈ Set.Ico 0 (2 * π)) (ht : t ∈ Set.Icc 0 1) :
    sin x = t ↔ x = arcsin t ∨ x = π - arcsin t := by
  have hiff := fun h : x ≤ π ↦ NyushiMath.sin_eq_iff_arcsin_Icc (θ := x) (k := t)
    ⟨by linarith [hx.1, pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [ht.1], ht.2⟩
  constructor
  · intro h
    refine (hiff ?_).1 h
    by_contra! hπ
    -- π < x < 2π では sin x = -sin(x - π) < 0
    have := sin_pos_of_pos_of_lt_pi (sub_pos.2 hπ) (by linarith [hx.2])
    rw [sin_sub_pi] at this
    linarith [ht.1]
  · intro h
    refine (hiff ?_).2 h
    have := arcsin_nonneg.2 ht.1
    have := arcsin_le_pi_div_two t
    rcases h with h | h <;> linarith [pi_pos]

/-- 0 < s ≦ 1 のとき，0 ≦ x < 2π の範囲で sin x = -s となるのは x = π + arcsin s，2π - arcsin s の
とき。 -/
theorem sin_eq_neg_iff_of_pos {x s : ℝ} (hx : x ∈ Set.Ico 0 (2 * π)) (hs : s ∈ Set.Ioc 0 1) :
    sin x = -s ↔ x = π + arcsin s ∨ x = 2 * π - arcsin s := by
  -- y = x - π とおくと sin y = s，0 ≦ y < π
  have hiff := fun h : π ≤ x ↦ sin_eq_iff_of_nonneg (x := x - π) (t := s)
    ⟨by linarith, by linarith [hx.2, pi_pos]⟩ ⟨hs.1.le, hs.2⟩
  rw [sin_sub_pi] at hiff
  constructor
  · intro h
    have hπ : π ≤ x := by
      by_contra! hπ
      linarith [sin_nonneg_of_nonneg_of_le_pi hx.1 hπ.le, hs.1]
    rcases (hiff hπ).1 (by linarith) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro h
    have := arcsin_nonneg.2 hs.1.le
    have := arcsin_le_pi_div_two s
    have hπ : π ≤ x := by rcases h with h | h <;> linarith [pi_pos]
    have := (hiff hπ).2 (h.imp (by intro h; linarith) (by intro h; linarith))
    linarith

/-- sin x = -1 となる x（0 ≦ x < 2π）は 1 個。 -/
theorem encard_sin_eq_neg_one : {x ∈ Set.Ico 0 (2 * π) | sin x = -1}.encard = 1 := by
  have h : {x ∈ Set.Ico 0 (2 * π) | sin x = -1} = {3 * π / 2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, h⟩
      have := (sin_eq_neg_iff_of_pos hx ⟨one_pos, le_rfl⟩).1 h
      rw [arcsin_one] at this
      rcases this with h | h <;> linarith
    · rintro rfl
      have hx : 3 * π / 2 ∈ Set.Ico 0 (2 * π) := ⟨by positivity, by linarith [pi_pos]⟩
      refine ⟨hx, (sin_eq_neg_iff_of_pos hx ⟨one_pos, le_rfl⟩).2 (Or.inl ?_)⟩
      rw [arcsin_one]
      ring
  rw [h, Set.encard_singleton]

/-- -1 < t < 1 のとき，sin x = t となる x（0 ≦ x < 2π）は 2 個。 -/
theorem encard_sin_eq_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) :
    {x ∈ Set.Ico 0 (2 * π) | sin x = t}.encard = 2 := by
  rw [Set.encard_eq_two]
  rcases le_or_gt 0 t with h0 | h0
  · have h₁ := arcsin_nonneg.2 h0
    have h₂ := arcsin_lt_pi_div_two.2 ht.2
    refine ⟨arcsin t, π - arcsin t, by linarith, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ (sin_eq_iff_of_nonneg h.1 ⟨h0, ht.2.le⟩).1 h.2, fun h ↦ ?_⟩
    have hx : x ∈ Set.Ico 0 (2 * π) := by
      rcases h with h | h <;> constructor <;> linarith [pi_pos]
    exact ⟨hx, (sin_eq_iff_of_nonneg hx ⟨h0, ht.2.le⟩).2 h⟩
  · have hs : -t ∈ Set.Ioc 0 1 := ⟨by linarith, by linarith [ht.1]⟩
    have h₁ := arcsin_pos.2 hs.1
    have h₂ := arcsin_lt_pi_div_two.2 (by linarith [ht.1] : -t < 1)
    refine ⟨π + arcsin (-t), 2 * π - arcsin (-t), by linarith, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ (sin_eq_neg_iff_of_pos h.1 hs).1 (by linarith [h.2]), fun h ↦ ?_⟩
    have hx : x ∈ Set.Ico 0 (2 * π) := by
      rcases h with h | h <;> constructor <;> linarith [pi_pos]
    exact ⟨hx, by linarith [(sin_eq_neg_iff_of_pos hx hs).2 h]⟩

/-- T が -1 < t < 1 の範囲の n 個の値からなるとき，sin x が T の値のどれかになる x（0 ≦ x < 2π）は
2n 個。 -/
theorem encard_sin_mem (T : Finset ℝ) (hT : ∀ t ∈ T, t ∈ Set.Ioo (-1) 1) :
    {x ∈ Set.Ico 0 (2 * π) | sin x ∈ T}.encard = 2 * #T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T htT ih =>
    have h : {x ∈ Set.Ico 0 (2 * π) | sin x ∈ insert t T} =
        {x ∈ Set.Ico 0 (2 * π) | sin x = t} ∪ {x ∈ Set.Ico 0 (2 * π) | sin x ∈ T} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, mem_insert]
      tauto
    rw [h, Set.encard_union_eq, encard_sin_eq_of_mem_Ioo (hT t (mem_insert_self t T)),
      ih fun s hs ↦ hT s (mem_insert_of_mem hs), card_insert_of_notMem htT]
    · push_cast
      ring
    · exact Set.disjoint_left.2 fun x hx hx' ↦ htT (hx.2 ▸ hx'.2)

/-- f(t) = 0（-1 ≦ t ≦ 1）の解が t = -1 と -1 < t < 1 の範囲の n 個のとき，方程式 ① の異なる解の個数は
1 + 2n 個。 -/
theorem encard_solutions {k : ℝ} {T : Finset ℝ} (hT : ∀ t ∈ T, t ∈ Set.Ioo (-1) 1)
    (h : {t ∈ Set.Icc (-1) 1 | f k t = 0} = insert (-1) ↑T) :
    (solutions k).encard = 1 + 2 * #T := by
  have hset : solutions k = {x ∈ Set.Ico 0 (2 * π) | sin x = -1} ∪
      {x ∈ Set.Ico 0 (2 * π) | sin x ∈ T} := by
    ext x
    have hx : f k (sin x) = 0 ↔ sin x = -1 ∨ sin x ∈ T := by
      have := Set.ext_iff.1 h (sin x)
      simpa [neg_one_le_sin, sin_le_one] using this
    simp only [solutions, lhs_eq, hx, Set.mem_ofPred_eq, Set.mem_union]
    tauto
  rw [hset, Set.encard_union_eq, encard_sin_eq_neg_one, encard_sin_mem T hT]
  exact Set.disjoint_left.2 fun x hx hx' ↦ (hT _ hx'.2).1.ne' hx.2

/-- (ウ) f(-1) = 0。 -/
theorem f_neg_one (k : ℝ) : f k (-1) = 0 := by
  unfold f
  ring

/-- (エ) f(1) = 8。 -/
theorem f_one (k : ℝ) : f k 1 = 8 := by
  unfold f
  ring

/-- (キ) f(0) = -k + 4。 -/
theorem f_zero (k : ℝ) : f k 0 = -k + 4 := by
  unfold f
  ring

/-- 増減表より，-1 < t ≦ -k/6 では f(t) > f(-1) = 0。 -/
theorem f_pos_of_le {k t : ℝ} (hk₀ : 0 < k) (ht : -1 < t) (htk : t ≤ -(k / 6)) : 0 < f k t := by
  rw [← f_neg_one k]
  exact strictMonoOn_Iic hk₀ (ht.le.trans htk) htk ht

/-- 増減表より，t ≧ -k/6，t ≠ 0 では f(t) > f(0)。 -/
theorem f_zero_lt {k t : ℝ} (hk₀ : 0 < k) (htk : -(k / 6) ≤ t) (ht : t ≠ 0) : f k 0 < f k t :=
  NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.Ici (-(k / 6))) (strictAntiOn_Icc k)
    ((strictMonoOn_Ici hk₀).mono Set.inter_subset_right)
      (by simp only [Set.mem_Ici, Left.neg_nonpos_iff]; positivity) htk ht

/-- 0 < k < 4 のとき，f(0) = -k + 4 > 0 だから，f(t) = 0（-1 ≦ t ≦ 1）の解は t = -1 のみ。 -/
theorem roots_eq_of_lt {k : ℝ} (hk₀ : 0 < k) (hk₄ : k < 4) :
    {t ∈ Set.Icc (-1) 1 | f k t = 0} = insert (-1) ↑(∅ : Finset ℝ) := by
  ext t
  simp only [Set.mem_ofPred_eq, coe_empty, insert_empty_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, h⟩
    by_contra hne
    rcases le_or_gt t (-(k / 6)) with htk | htk
    · exact (f_pos_of_le hk₀ (lt_of_le_of_ne ht.1 (Ne.symm hne)) htk).ne' h
    · have h0 := f_zero k
      rcases eq_or_ne t 0 with rfl | ht0
      · linarith
      · linarith [f_zero_lt hk₀ htk.le ht0]
  · rintro rfl
    exact ⟨by norm_num, f_neg_one k⟩

/-- k = 4 のとき，f(0) = 0 だから，f(t) = 0（-1 ≦ t ≦ 1）の解は t = -1，0。 -/
theorem roots_eq_of_eq : {t ∈ Set.Icc (-1) 1 | f 4 t = 0} = insert (-1) ↑({0} : Finset ℝ) := by
  have h0 : f 4 0 = 0 := by rw [f_zero]; norm_num
  ext t
  simp only [Set.mem_ofPred_eq, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, h⟩
    by_contra! hne
    rcases le_or_gt t (-(4 / 6)) with htk | htk
    · exact (f_pos_of_le four_pos (lt_of_le_of_ne ht.1 hne.1.symm) htk).ne' h
    · linarith [f_zero_lt four_pos htk.le hne.2]
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, f_neg_one 4⟩
    · exact ⟨by norm_num, h0⟩

/-- 4 < k < 6 のとき，f(0) = -k + 4 < 0 だから，f(t) = 0（-1 ≦ t ≦ 1）の解は，t = -1 の他に
-1 < t < 1 の範囲に異なる 2 つがある。 -/
theorem exists_roots_eq_of_gt {k : ℝ} (hk₄ : 4 < k) (hk₆ : k < 6) :
    ∃ t₁ t₂, t₁ ≠ t₂ ∧ t₁ ∈ Set.Ioo (-1) 1 ∧ t₂ ∈ Set.Ioo (-1) 1 ∧
      {t ∈ Set.Icc (-1) 1 | f k t = 0} = insert (-1) ↑({t₁, t₂} : Finset ℝ) := by
  have hk₀ : 0 < k := by linarith
  -- f(-k/6) > 0，f(0) < 0，f(1) = 8 > 0
  obtain ⟨t₁, t₂, h₁, h₂, h⟩ := NyushiMath.eq_pair_of_strictAntiOn_of_strictMonoOn
    (D := Set.Icc (-(k / 6)) 1) (b := 0) (k := 0) (u := -(k / 6)) (v := 1) Set.ordConnected_Icc
    ((strictAntiOn_Icc k).mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
    ((strictMonoOn_Ici hk₀).mono Set.inter_subset_right) (continuous_f k).continuousOn
    ⟨by linarith, zero_le_one⟩ (by rw [f_zero]; linarith) ⟨le_rfl, by linarith⟩ (by linarith)
    (f_pos_of_le hk₀ (by linarith) le_rfl) ⟨by linarith, le_rfl⟩ one_pos
    (by rw [f_one]; norm_num)
  have hmem (t : ℝ) : t ∈ Set.Icc (-(k / 6)) 1 ∧ f k t = 0 ↔ t = t₁ ∨ t = t₂ := by
    simpa using Set.ext_iff.1 h t
  obtain ⟨⟨hl₁, -⟩, hf₁⟩ := (hmem t₁).2 (Or.inl rfl)
  obtain ⟨⟨-, hr₂⟩, hf₂⟩ := (hmem t₂).2 (Or.inr rfl)
  have hr₂ : t₂ < 1 := lt_of_le_of_ne hr₂ (by rintro rfl; rw [f_one] at hf₂; norm_num at hf₂)
  refine ⟨t₁, t₂, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, hr₂⟩, ?_⟩
  ext t
  simp only [Set.mem_ofPred_eq, coe_insert, coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, ← hmem t]
  constructor
  · rintro ⟨ht, hf⟩
    by_contra! hne
    rcases le_or_gt t (-(k / 6)) with htk | htk
    · exact (f_pos_of_le hk₀ (lt_of_le_of_ne ht.1 hne.1.symm) htk).ne' hf
    · exact hne.2 ⟨htk.le, ht.2⟩ hf
  · rintro (rfl | ⟨ht, hf⟩)
    · exact ⟨by norm_num, f_neg_one k⟩
    · exact ⟨⟨by linarith [ht.1], ht.2⟩, hf⟩

/-- (1) (ア)(イ) t = sin x とおくと，方程式 ① の左辺は f(t) = 4t³ + kt² - k + 4 と表される。
(ウ)(エ) f(-1) = 0，f(1) = 8。(オ) -1 < t < 1 の範囲で f(t) が極大となるのは t = -k/6 のとき。
(カ)(キ) 同じ範囲で極小となるのは t = 0 のときで，極小値は -k + 4。(ク)～(サ) 方程式 ① の異なる解の
個数は，0 < k < 4 のとき 1 個，k = 4 のとき 3 個，4 < k < 6 のとき 5 個。 -/
theorem part1 {k : ℝ} (hk₀ : 0 < k) (hk₆ : k < 6) :
    (∀ x, lhs k x = 4 * sin x ^ 3 + k * sin x ^ 2 - k + 4) ∧
      f k (-1) = 0 ∧ f k 1 = 8 ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMax (f k) t} = {-(k / 6)} ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMin (f k) t} = {0} ∧ f k 0 = -k + 4 ∧
      (k < 4 → (solutions k).encard = 1) ∧
      (k = 4 → (solutions k).encard = 3) ∧
      (4 < k → (solutions k).encard = 5) := by
  refine ⟨fun x ↦ lhs_eq k x, f_neg_one k, f_one k, isLocalMax_set_eq hk₀ hk₆,
    isLocalMin_set_eq hk₀, f_zero k, fun hk ↦ ?_, ?_, fun hk ↦ ?_⟩
  · simpa using encard_solutions (by simp) (roots_eq_of_lt hk₀ hk)
  · rintro rfl
    rw [encard_solutions (by simp) roots_eq_of_eq, card_singleton]
    norm_num
  · obtain ⟨t₁, t₂, hne, h₁, h₂, h⟩ := exists_roots_eq_of_gt hk hk₆
    rw [encard_solutions (by simp [h₁.1, h₁.2, h₂.1, h₂.2]) h, card_pair hne]
    norm_num


/-! ### (2) -/

/-- 直線 OA は，実部と虚部で表すと y = 2x。 -/
theorem mem_line_iff (B : ℂ) : B ∈ line[ℝ, 0, A] ↔ B.im = 2 * B.re := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    Complex.real_smul]
  constructor
  · rintro ⟨r, rfl⟩
    simp [A]
    ring
  · intro h
    refine ⟨B.re / 2, Complex.ext ?_ ?_⟩
    · simp [A]
    · simp [A, h]
      ring

/-- 直線 OA 上にない点 B は，O とも A とも異なる。 -/
theorem ne_of_notMem_line {B : ℂ} (h : B ∉ line[ℝ, 0, A]) : B ≠ 0 ∧ B ≠ A := by
  constructor <;> rintro rfl
  · exact h (left_mem_affineSpan_pair ℝ 0 A)
  · exact h (right_mem_affineSpan_pair ℝ 0 A)

/-- 直角の頂点が X の直角三角形 XYZ が二等辺三角形になるのは XY = XZ のとき（斜辺 YZ は他の2辺より
長い）。 -/
theorem dist_eq_of_angle_eq_pi_div_two {X Y Z : ℂ} (hY : Y ≠ X) (hZ : Z ≠ X)
    (h : ∠ Y X Z = π / 2)
    (hiso : dist X Y = dist X Z ∨ dist Y Z = dist Y X ∨ dist Z X = dist Z Y) :
    dist X Y = dist X Z := by
  have hpyth := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two Y X Z).2 h
  have hY := dist_pos.2 hY
  have hZ := dist_pos.2 hZ
  rcases hiso with h | h | h
  · exact h
  · rw [h] at hpyth
    nlinarith
  · rw [dist_comm Y Z, ← h] at hpyth
    nlinarith

/-- X を直角の頂点とする直角二等辺三角形 XYZ：Z は，Y を X を中心として ±π/2 だけ回転した点，すなわち
Z - X = ±i(Y - X)。 -/
theorem right_isosceles_iff {X Y Z : ℂ} (hY : Y ≠ X) :
    ∠ Y X Z = π / 2 ∧ dist X Y = dist X Z ↔
      Z - X = Complex.I * (Y - X) ∨ Z - X = -Complex.I * (Y - X) := by
  have hd : Y - X ≠ 0 := sub_ne_zero.2 hY
  have hdiv (w : ℂ) : Z - X = w * (Y - X) ↔ (Z - X) / (Y - X) = w := (div_eq_iff hd).symm
  have hdist : dist X Y = dist X Z ↔ ‖(Z - X) / (Y - X)‖ = 1 := by
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd), dist_comm X Y, dist_comm X Z,
      Complex.dist_eq, Complex.dist_eq, eq_comm]
  rw [hdist, hdiv, hdiv]
  by_cases hZ : Z = X
  · subst hZ
    simp [Complex.ext_iff]
  rw [NyushiMath.angle_eq_pi_div_two_iff_re_div_eq_zero hY hZ]
  -- w = (Z - X)/(Y - X) の実部が 0 で |w| = 1 だから w = ±i
  generalize (Z - X) / (Y - X) = w
  constructor
  · rintro ⟨hre, hnorm⟩
    have h := Complex.sq_norm w
    rw [hnorm, Complex.normSq_apply, hre] at h
    have : (w.im - 1) * (w.im + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left
      exact Complex.ext (by simp [hre]) (by simp; linarith)
    · right
      exact Complex.ext (by simp [hre]) (by simp; linarith)
  · rintro (rfl | rfl) <;> simp

/-- A ≠ O。 -/
theorem A_ne_zero : A ≠ 0 := fun h ↦ by simpa [A] using congrArg Complex.re h

/-- 直線 OA 上にない点 B について，△OAB が直角二等辺三角形になるのは，(a) 頂点 O が直角で OA = OB，
(b) 頂点 A が直角で AO = AB，(c) 頂点 B が直角で BO = BA の 3 つの場合。 -/
theorem mem_pointsB_iff (B : ℂ) :
    B ∈ pointsB ↔ B ∉ line[ℝ, 0, A] ∧ ((∠ A 0 B = π / 2 ∧ dist 0 A = dist 0 B) ∨
      (∠ 0 A B = π / 2 ∧ dist A 0 = dist A B) ∨ (∠ 0 B A = π / 2 ∧ dist B 0 = dist B A)) := by
  simp only [pointsB, Set.mem_ofPred_eq]
  refine and_congr_right fun hline ↦ ?_
  obtain ⟨hB0, hBA⟩ := ne_of_notMem_line hline
  unfold IsRight IsIsosceles
  rw [angle_comm B 0 A, angle_comm A B 0]
  constructor
  · rintro ⟨h | h | h, hiso⟩
    · exact Or.inl ⟨h, dist_eq_of_angle_eq_pi_div_two A_ne_zero hB0 h hiso⟩
    · exact Or.inr (Or.inl ⟨h, dist_eq_of_angle_eq_pi_div_two A_ne_zero.symm hBA h (by tauto)⟩)
    · exact Or.inr (Or.inr
        ⟨h, dist_eq_of_angle_eq_pi_div_two hB0.symm hBA.symm h (by tauto)⟩)
  · tauto

/-- (a) 頂点 O が直角の場合：B は A を O を中心として ±π/2 だけ回転した点で，±i(2 + 4i) = ∓(4 - 2i)。 -/
theorem right_at_O_iff (B : ℂ) :
    ∠ A 0 B = π / 2 ∧ dist 0 A = dist 0 B ↔
      B = -4 + 2 * Complex.I ∨ B = 4 - 2 * Complex.I := by
  rw [right_isosceles_iff A_ne_zero, sub_zero, sub_zero]
  have h₁ : Complex.I * A = -4 + 2 * Complex.I := by
    unfold A
    linear_combination 4 * Complex.I_sq
  have h₂ : -Complex.I * A = 4 - 2 * Complex.I := by
    linear_combination -h₁
  rw [h₁, h₂]

/-- (b) 頂点 A が直角の場合：B は (a) で求めた2点を OA だけ平行移動した点で，-2 + 6i，6 + 2i。 -/
theorem right_at_A_iff (B : ℂ) :
    ∠ 0 A B = π / 2 ∧ dist A 0 = dist A B ↔
      B = -2 + 6 * Complex.I ∨ B = 6 + 2 * Complex.I := by
  rw [right_isosceles_iff A_ne_zero.symm, sub_eq_iff_eq_add, sub_eq_iff_eq_add, or_comm]
  have h₁ : -Complex.I * (0 - A) + A = -2 + 6 * Complex.I := by
    unfold A
    linear_combination 4 * Complex.I_sq
  have h₂ : Complex.I * (0 - A) + A = 6 + 2 * Complex.I := by
    unfold A
    linear_combination -4 * Complex.I_sq
  rw [h₁, h₂]

/-- (c) 頂点 B が直角の場合：O と B を結ぶ線分を2倍に延ばした点 2B は，頂点 A が直角の場合の点になる
（A - B = ±i(O - B) は 2B - A = ∓i(O - A) と同値）。よって B は O と (b) で求めた点を結ぶ線分の中点で，
-1 + 3i，3 + i。 -/
theorem right_at_B_iff {B : ℂ} (hB : B ≠ 0) :
    ∠ 0 B A = π / 2 ∧ dist B 0 = dist B A ↔
      B = -1 + 3 * Complex.I ∨ B = 3 + Complex.I := by
  have h₁ : A - B = Complex.I * (0 - B) ↔ 2 * B - A = -Complex.I * (0 - A) := by
    constructor <;> intro h
    · linear_combination -(1 + Complex.I) * h + B * Complex.I_sq
    · linear_combination (Complex.I - 1) / 2 * h + A / 2 * Complex.I_sq
  have h₂ : A - B = -Complex.I * (0 - B) ↔ 2 * B - A = Complex.I * (0 - A) := by
    constructor <;> intro h
    · linear_combination (Complex.I - 1) * h + B * Complex.I_sq
    · linear_combination (-Complex.I - 1) / 2 * h + A / 2 * Complex.I_sq
  rw [right_isosceles_iff hB.symm, h₁, h₂, or_comm, ← right_isosceles_iff A_ne_zero.symm,
    right_at_A_iff]
  refine or_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination h / 2
  · linear_combination 2 * h
  · linear_combination h / 2
  · linear_combination 2 * h

/-- (a)，(b)，(c) で求める 6 点は，どれも直線 OA 上にない。 -/
theorem notMem_line_of_mem {B : ℂ}
    (h : B ∈ ({-4 + 2 * Complex.I, 4 - 2 * Complex.I, -2 + 6 * Complex.I, 6 + 2 * Complex.I,
      -1 + 3 * Complex.I, 3 + Complex.I} : Set ℂ)) : B ∉ line[ℝ, 0, A] := by
  rw [mem_line_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- (a)，(b)，(c) より，△OAB が直角二等辺三角形となる点 B は 6 点 -4 + 2i，4 - 2i，-2 + 6i，
6 + 2i，-1 + 3i，3 + i。 -/
theorem pointsB_eq :
    pointsB = {-4 + 2 * Complex.I, 4 - 2 * Complex.I, -2 + 6 * Complex.I, 6 + 2 * Complex.I,
      -1 + 3 * Complex.I, 3 + Complex.I} := by
  ext B
  constructor
  · intro h
    obtain ⟨hline, h⟩ := (mem_pointsB_iff B).1 h
    rw [right_at_O_iff, right_at_A_iff, right_at_B_iff (ne_of_notMem_line hline).1] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · intro h
    have hline := notMem_line_of_mem h
    rw [mem_pointsB_iff, right_at_O_iff, right_at_A_iff,
      right_at_B_iff (ne_of_notMem_line hline).1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    tauto

/-- (a)，(b)，(c) で求めた 6 点は互いに異なり，実部と虚部がともに正であるのは 6 + 2i と 3 + i。 -/
theorem encard_and_sep_pos :
    ({-4 + 2 * Complex.I, 4 - 2 * Complex.I, -2 + 6 * Complex.I, 6 + 2 * Complex.I,
      -1 + 3 * Complex.I, 3 + Complex.I} : Set ℂ).encard = 6 ∧
      {B ∈ ({-4 + 2 * Complex.I, 4 - 2 * Complex.I, -2 + 6 * Complex.I, 6 + 2 * Complex.I,
        -1 + 3 * Complex.I, 3 + Complex.I} : Set ℂ) | 0 < B.re ∧ 0 < B.im} =
        {6 + 2 * Complex.I, 3 + Complex.I} := by
  constructor
  · -- 6 点は実部がすべて異なる
    repeat rw [Set.encard_insert_of_notMem]
    · rw [Set.encard_singleton]
      norm_num
    all_goals norm_num [Complex.ext_iff]
  · ext B
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hre, him⟩
      · norm_num at hre
      · norm_num at him
      · norm_num at hre
      · exact Or.inl rfl
      · norm_num at hre
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> norm_num

/-- (2) (シ) △OAB が直角二等辺三角形となる点 B の取り方は 6 通り。(ス)～(タ) その中で点 B を表す
複素数の実部と虚部がともに正であるのは 6 + 2i と 3 + i。 -/
theorem part2 :
    pointsB.encard = 6 ∧
      {B ∈ pointsB | 0 < B.re ∧ 0 < B.im} = {6 + 2 * Complex.I, 3 + Complex.I} := by
  rw [pointsB_eq]
  exact encard_and_sep_pos


/-! ### (3) -/

/-- 目は 1 以上 6 以下。 -/
theorem face_mem_Icc (i : Fin 6) : face i ∈ Icc 1 6 := by
  have := i.isLt
  rw [mem_Icc]
  unfold face
  omega

/-- d = log a - b log c = log a - log c^b。 -/
theorem d_eq (ω : Fin 3 → Fin 6) :
    d ω = log (face (ω 0)) - log ((face (ω 2) ^ face (ω 1) : ℕ) : ℝ) := by
  rw [d, Nat.cast_pow, log_pow]

/-- d = 0 は log a = log c^b，すなわち a = c^b と同値。 -/
theorem d_eq_zero_iff (ω : Fin 3 → Fin 6) :
    d ω = 0 ↔ face (ω 0) = face (ω 2) ^ face (ω 1) := by
  have ha : 0 < face (ω 0) := Nat.succ_pos _
  have hc : 0 < face (ω 2) ^ face (ω 1) := pow_pos (Nat.succ_pos _) _
  rw [d_eq, sub_eq_zero, log_injOn_pos.eq_iff (Set.mem_Ioi.2 (Nat.cast_pos.2 ha))
    (Set.mem_Ioi.2 (Nat.cast_pos.2 hc)), Nat.cast_inj]

/-- 自然対数の底は 1 より大きいので，d > 0 は log a > log c^b，すなわち a > c^b と同値。 -/
theorem d_pos_iff (ω : Fin 3 → Fin 6) :
    0 < d ω ↔ face (ω 2) ^ face (ω 1) < face (ω 0) := by
  have ha : 0 < face (ω 0) := Nat.succ_pos _
  have hc : 0 < face (ω 2) ^ face (ω 1) := pow_pos (Nat.succ_pos _) _
  rw [d_eq, sub_pos, log_lt_log_iff (Nat.cast_pos.2 hc) (Nat.cast_pos.2 ha), Nat.cast_lt]

/-- c^b の値の表（36 通り）より，c^b = v となる (b, c) の組は，v = 1 のとき 6 通り，v = 4 のとき 2 通り，
v = 2，3，5，6 のとき 1 通り。 -/
theorem card_pow_eq : ∀ v ∈ Icc 1 6,
    #{p : Fin 6 × Fin 6 | face p.2 ^ face p.1 = v} =
      if v = 1 then 6 else if v = 4 then 2 else 1 := by
  decide

/-- a と c^b の関係 R（a が 6 以下なので，c^b ≦ 6 のときだけ成り立つとする）を満たす (a, b, c) の組は，
c^b = v（v = 1，2，…，6）ごとに，R を満たす a の個数と c^b = v となる (b, c) の組の個数をかけて足したもの。 -/
theorem card_rel_eq_sum (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hR : ∀ i v, R (face i) v → v ≤ 6) :
    #{ω : Fin 3 → Fin 6 | R (face (ω 0)) (face (ω 2) ^ face (ω 1))} =
      ∑ v ∈ Icc 1 6, #{i | R (face i) v} * #{p : Fin 6 × Fin 6 | face p.2 ^ face p.1 = v} := by
  rw [card_eq_sum_card_fiberwise (f := fun ω ↦ face (ω 2) ^ face (ω 1)) (t := Icc 1 6)]
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [← card_product]
    refine card_bij' (fun ω _ ↦ (ω 0, ω 1, ω 2)) (fun q _ ↦ ![q.1, q.2.1, q.2.2]) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and, mem_product] at hω ⊢
      exact ⟨hω.2 ▸ hω.1, hω.2⟩
    · intro q hq
      simp only [mem_filter, mem_univ, true_and, mem_product] at hq
      simpa [hq.2] using hq.1
    · intro ω _
      ext i
      fin_cases i <;> rfl
    · intro q _
      rfl
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    exact mem_coe.2 (mem_Icc.2 ⟨Nat.one_le_pow _ _ (Nat.succ_pos _), hR _ _ hω⟩)

/-- a = c^b となる (a, b, c) の組は，表の 6 以下の値の個数だけあり，6 + 1 + 1 + 2 + 1 + 1 = 12 通り。 -/
theorem card_eq_pow : #{ω : Fin 3 → Fin 6 | face (ω 0) = face (ω 2) ^ face (ω 1)} = 12 := by
  have ha : ∀ v ∈ Icc 1 6, #{i | face i = v} = 1 := by decide
  rw [card_rel_eq_sum (· = ·) fun i v h ↦ h ▸ (mem_Icc.1 (face_mem_Icc i)).2,
    sum_congr rfl fun v hv ↦ by rw [ha v hv, card_pow_eq v hv]]
  rfl

/-- a > c^b となる (a, b, c) の組は，c^b が 1，2，3，4，5，6 となる場合の a の値がそれぞれ
5，4，3，2，1，0 通りあるので，5 × 6 + 4 + 3 + 2 × 2 + 1 = 42 通り。 -/
theorem card_pow_lt : #{ω : Fin 3 → Fin 6 | face (ω 2) ^ face (ω 1) < face (ω 0)} = 42 := by
  have ha : ∀ v ∈ Icc 1 6, #{i | v < face i} = 6 - v := by decide
  rw [card_rel_eq_sum (fun a v ↦ v < a) fun i v h ↦ h.le.trans (mem_Icc.1 (face_mem_Icc i)).2,
    sum_congr rfl fun v hv ↦ by rw [ha v hv, card_pow_eq v hv]]
  rfl

/-- E の確率は，E を満たす列 ω の個数を 6³ で割ったもの（個数を数えるときに使う，E の真偽の判定の仕方には
よらない）。 -/
theorem prob_eq (E : (Fin 3 → Fin 6) → Prop) [DecidablePred E] : prob E = #{ω | E ω} / 6 ^ 3 := by
  unfold prob
  congr!

/-- d < 0 となるのは，d = 0 でも d > 0 でもない場合だから，その確率は 1 - (P(d = 0) + P(d > 0))。 -/
theorem prob_neg :
    prob (fun ω ↦ d ω < 0) = 1 - (prob (fun ω ↦ d ω = 0) + prob (fun ω ↦ 0 < d ω)) := by
  classical
  have h₁ : #{ω : Fin 3 → Fin 6 | d ω < 0} + #{ω : Fin 3 → Fin 6 | ¬ d ω < 0} = 6 ^ 3 := by
    rw [card_filter_add_card_filter_not]
    simp
  have h₂ : #{ω : Fin 3 → Fin 6 | ¬ d ω < 0} =
      #{ω : Fin 3 → Fin 6 | d ω = 0} + #{ω : Fin 3 → Fin 6 | 0 < d ω} := by
    rw [← card_union_of_disjoint, ← filter_or]
    · refine congrArg card (filter_congr fun ω _ ↦ ?_)
      rw [not_lt, le_iff_eq_or_lt, eq_comm]
    · exact disjoint_filter.2 fun ω _ h h' ↦ h'.ne' h
  rw [h₂] at h₁
  have h₁ : (#{ω : Fin 3 → Fin 6 | d ω < 0} : ℚ) +
      (#{ω : Fin 3 → Fin 6 | d ω = 0} + #{ω : Fin 3 → Fin 6 | 0 < d ω}) = 6 ^ 3 := by
    exact_mod_cast h₁
  unfold prob
  rw [← add_div, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by norm_num)]
  convert h₁

/-- (3) (チ)(ツ)(テ) d = 0 となる確率は 1/18。(ト)(ナ)(ニ) d > 0 となる確率は 7/36。(ヌ)(ネ) d < 0 と
なる確率は 3/4。 -/
theorem part3 :
    prob (fun ω ↦ d ω = 0) = 1 / 18 ∧ prob (fun ω ↦ 0 < d ω) = 7 / 36 ∧
      prob (fun ω ↦ d ω < 0) = 3 / 4 := by
  have h₀ : prob (fun ω ↦ d ω = 0) = 1 / 18 := by
    simp only [d_eq_zero_iff]
    rw [prob_eq, card_eq_pow]
    norm_num
  have h₁ : prob (fun ω ↦ 0 < d ω) = 7 / 36 := by
    simp only [d_pos_iff]
    rw [prob_eq, card_pow_lt]
    norm_num
  refine ⟨h₀, h₁, ?_⟩
  rw [prob_neg, h₀, h₁]
  norm_num


namespace Alt.Factorization

/-- f(-1) = 0 だから f(t) は t + 1 で割り切れ，f(t) = (t + 1)(4t² + (k - 4)t + (4 - k))。 -/
theorem f_eq_mul (k t : ℝ) : f k t = (t + 1) * (4 * t ^ 2 + (k - 4) * t + (4 - k)) := by
  unfold f
  ring

/-- f(t) = 0 となるのは t = -1 または 4t² + (k - 4)t + (4 - k) = 0 のとき。 -/
theorem f_eq_zero_iff (k t : ℝ) : f k t = 0 ↔ t = -1 ∨ 4 * t ^ 2 + (k - 4) * t + (4 - k) = 0 := by
  rw [f_eq_mul, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- 0 < k < 4 のとき，2次方程式 4t² + (k - 4)t + (4 - k) = 0 の判別式は (k - 4)(k + 12) < 0 だから，
f(t) = 0（-1 ≦ t ≦ 1）の解は t = -1 のみ。 -/
theorem roots_eq_of_lt {k : ℝ} (hk₀ : 0 < k) (hk₄ : k < 4) :
    {t ∈ Set.Icc (-1) 1 | f k t = 0} = insert (-1) ↑(∅ : Finset ℝ) := by
  have hpos := (NyushiMath.forall_quadratic_pos_iff (a := 4) (b := k - 4) (c := 4 - k) four_pos).2
    (by nlinarith)
  ext t
  simp only [Set.mem_ofPred_eq, coe_empty, insert_empty_eq, Set.mem_singleton_iff, f_eq_zero_iff,
    (hpos t).ne', or_false]
  constructor
  · exact And.right
  · rintro rfl
    norm_num

/-- k = 4 のとき，2次方程式は 4t² = 0 だから，f(t) = 0（-1 ≦ t ≦ 1）の解は t = -1，0。 -/
theorem roots_eq_of_eq : {t ∈ Set.Icc (-1) 1 | f 4 t = 0} = insert (-1) ↑({0} : Finset ℝ) := by
  have hq (t : ℝ) : 4 * t ^ 2 + ((4 : ℝ) - 4) * t + (4 - 4) = 0 ↔ t = 0 := by
    rw [show 4 * t ^ 2 + ((4 : ℝ) - 4) * t + (4 - 4) = 4 * t ^ 2 by ring]
    simp
  ext t
  simp only [Set.mem_ofPred_eq, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    f_eq_zero_iff, hq]
  constructor
  · exact And.right
  · rintro (rfl | rfl) <;> norm_num

/-- 4 < k < 6 のとき，2次方程式 4t² + (k - 4)t + (4 - k) = 0 の実数解は -1 < t < 1 の範囲にある
（t ≧ 1 では 4t² + (k - 4)(t - 1) > 0，t ≦ -1 では 4t² - (k - 4)(1 - t) > 4t² - 2(1 - t)
= 2(2t - 1)(t + 1) ≧ 0）。 -/
theorem mem_Ioo_of_quadratic_eq_zero {k t : ℝ} (hk₄ : 4 < k) (hk₆ : k < 6)
    (h : 4 * t ^ 2 + (k - 4) * t + (4 - k) = 0) : t ∈ Set.Ioo (-1) 1 := by
  constructor
  · by_contra! ht
    nlinarith [mul_pos (sub_pos.2 hk₆) (by linarith : 0 < 1 - t),
      mul_nonneg (by linarith : 0 ≤ 1 - 2 * t) (by linarith : 0 ≤ -1 - t)]
  · by_contra! ht
    nlinarith [mul_nonneg (sub_pos.2 hk₄).le (sub_nonneg.2 ht)]

/-- 4 < k < 6 のとき，2次方程式 4t² + (k - 4)t + (4 - k) = 0 の判別式は (k - 4)(k + 12) > 0 だから，
f(t) = 0（-1 ≦ t ≦ 1）の解は，t = -1 の他に -1 < t < 1 の範囲に異なる 2 つがある。 -/
theorem exists_roots_eq_of_gt {k : ℝ} (hk₄ : 4 < k) (hk₆ : k < 6) :
    ∃ t₁ t₂, t₁ ≠ t₂ ∧ t₁ ∈ Set.Ioo (-1) 1 ∧ t₂ ∈ Set.Ioo (-1) 1 ∧
      {t ∈ Set.Icc (-1) 1 | f k t = 0} = insert (-1) ↑({t₁, t₂} : Finset ℝ) := by
  obtain ⟨t₁, t₂, hne, h₁, h₂⟩ :=
    (NyushiMath.exists_ne_quadratic_eq_zero_iff (a := 4) (b := k - 4) (c := 4 - k) four_ne_zero).2
      (by nlinarith)
  have hm₁ := mem_Ioo_of_quadratic_eq_zero hk₄ hk₆ h₁
  have hm₂ := mem_Ioo_of_quadratic_eq_zero hk₄ hk₆ h₂
  -- 解と係数の関係より 4t² + (k - 4)t + (4 - k) = 4(t - t₁)(t - t₂)
  have hsum : 4 * (t₁ + t₂) + (k - 4) = 0 := by
    have : (t₁ - t₂) * (4 * (t₁ + t₂) + (k - 4)) = 0 := by linear_combination h₁ - h₂
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hq (t : ℝ) : 4 * t ^ 2 + (k - 4) * t + (4 - k) = 0 ↔ t = t₁ ∨ t = t₂ := by
    have : 4 * t ^ 2 + (k - 4) * t + (4 - k) = 4 * ((t - t₁) * (t - t₂)) := by
      linear_combination h₁ + (t - t₁) * hsum
    rw [this]
    simp [sub_eq_zero]
  refine ⟨t₁, t₂, hne, hm₁, hm₂, ?_⟩
  ext t
  simp only [Set.mem_ofPred_eq, coe_insert, coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, f_eq_zero_iff, hq]
  constructor
  · exact And.right
  · rintro (rfl | rfl | rfl)
    · norm_num
    · exact ⟨Set.Ioo_subset_Icc_self hm₁, by simp⟩
    · exact ⟨Set.Ioo_subset_Icc_self hm₂, by simp⟩

/-- (1) 別解（因数分解）：f(t) = (t + 1)(4t² + (k - 4)t + (4 - k)) と因数分解し，2次方程式
4t² + (k - 4)t + (4 - k) = 0 の判別式と解の範囲から，方程式 ① の異なる解の個数を求める。 -/
theorem part1 {k : ℝ} (hk₀ : 0 < k) (hk₆ : k < 6) :
    (∀ x, lhs k x = 4 * sin x ^ 3 + k * sin x ^ 2 - k + 4) ∧
      f k (-1) = 0 ∧ f k 1 = 8 ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMax (f k) t} = {-(k / 6)} ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMin (f k) t} = {0} ∧ f k 0 = -k + 4 ∧
      (k < 4 → (solutions k).encard = 1) ∧
      (k = 4 → (solutions k).encard = 3) ∧
      (4 < k → (solutions k).encard = 5) := by
  refine ⟨fun x ↦ lhs_eq k x, f_neg_one k, f_one k, isLocalMax_set_eq hk₀ hk₆,
    isLocalMin_set_eq hk₀, f_zero k, fun hk ↦ ?_, ?_, fun hk ↦ ?_⟩
  · simpa using encard_solutions (by simp) (roots_eq_of_lt hk₀ hk)
  · rintro rfl
    rw [encard_solutions (by simp) roots_eq_of_eq, card_singleton]
    norm_num
  · obtain ⟨t₁, t₂, hne, h₁, h₂, h⟩ := exists_roots_eq_of_gt hk hk₆
    rw [encard_solutions (by simp [h₁.1, h₁.2, h₂.1, h₂.2]) h, card_pair hne]
    norm_num

end Alt.Factorization

namespace Alt.Separation

/-- 定数 k を分離した関数 g(t) = 4(1/(1 - t) - t)。 -/
noncomputable def g (t : ℝ) : ℝ := 4 * ((1 - t)⁻¹ - t)

/-- -1 < t < 1 のとき，f(t) = 0 は k = g(t) と同値（f(t) = (t + 1)(4(t² - t + 1) - k(1 - t)) で，
(t² - t + 1)/(1 - t) = 1/(1 - t) - t）。 -/
theorem f_eq_zero_iff {k t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) : f k t = 0 ↔ g t = k := by
  have h₁ : 1 - t ≠ 0 := by linarith [ht.2]
  have h₂ : t + 1 ≠ 0 := by linarith [ht.1]
  have hf : f k t = (t + 1) * (1 - t) * (g t - k) := by
    unfold f g
    field_simp
    ring
  rw [hf, mul_eq_zero, or_iff_right (mul_ne_zero h₂ h₁), sub_eq_zero]

/-- t < 1 のとき，g'(t) = 4(1/(1 - t)² - 1)。 -/
theorem hasDerivAt_g {t : ℝ} (ht : t < 1) : HasDerivAt g (4 * (((1 - t) ^ 2)⁻¹ - 1)) t := by
  have h := ((((hasDerivAt_id' t).const_sub 1).fun_inv (by linarith)).fun_sub
    (hasDerivAt_id' t)).const_mul 4
  rw [neg_neg, one_div] at h
  exact h

/-- g は t < 1 で連続。 -/
theorem continuousOn_g : ContinuousOn g (Set.Iio 1) :=
  fun _ ht ↦ (hasDerivAt_g ht).continuousAt.continuousWithinAt

/-- 増減表：t < 0 で (1 - t)² > 1 より g'(t) < 0 だから，g は -1 ≦ t ≦ 0 で減少。 -/
theorem strictAntiOn_g : StrictAntiOn g (Set.Icc (-1) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuousOn_g.mono fun t ht ↦ ht.2.trans_lt one_pos) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_g (ht.2.trans one_pos)).deriv]
  have : ((1 - t) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [ht.2])
  linarith

/-- 増減表：0 < t < 1 で (1 - t)² < 1 より g'(t) > 0 だから，g は 0 ≦ t < 1 で増加。 -/
theorem strictMonoOn_g : StrictMonoOn g (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (continuousOn_g.mono fun t ht ↦ ht.2)
    fun t ht ↦ ?_
  rw [interior_Ico] at ht
  rw [(hasDerivAt_g ht.2).deriv]
  have : 1 < ((1 - t) ^ 2)⁻¹ :=
    (one_lt_inv₀ (pow_pos (sub_pos.2 ht.2) 2)).2 (by nlinarith [ht.1, ht.2])
  linarith

/-- g(0) = 4。 -/
theorem g_zero : g 0 = 4 := by norm_num [g]

/-- g(-1) = 6。 -/
theorem g_neg_one : g (-1) = 6 := by norm_num [g]

/-- 増減表より，-1 ≦ t < 1，t ≠ 0 で g(t) > g(0) = 4。 -/
theorem four_lt_g {t : ℝ} (ht : t ∈ Set.Ico (-1) 1) (h0 : t ≠ 0) : 4 < g t := by
  rw [← g_zero]
  exact NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.Ico (-1) 1)
    (strictAntiOn_g.mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
    (strictMonoOn_g.mono fun _ hx ↦ ⟨hx.2, hx.1.2⟩) (by norm_num) ht h0

/-- f(-1) = 0，f(1) = 8 だから，f(t) = 0（-1 ≦ t ≦ 1）の解は，t = -1 と，-1 < t < 1 の範囲で
y = g(t) のグラフと直線 y = k の共有点の t 座標。 -/
theorem roots_eq (k : ℝ) :
    {t ∈ Set.Icc (-1) 1 | f k t = 0} = insert (-1) {t ∈ Set.Ioo (-1) 1 | g t = k} := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨ht, h⟩
    refine or_iff_not_imp_left.2 fun hne ↦ ?_
    have h1 : t ≠ 1 := by
      rintro rfl
      rw [f_one] at h
      norm_num at h
    have ht : t ∈ Set.Ioo (-1) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), lt_of_le_of_ne ht.2 h1⟩
    exact ⟨ht, (f_eq_zero_iff ht).1 h⟩
  · rintro (rfl | ⟨ht, h⟩)
    · exact ⟨by norm_num, f_neg_one k⟩
    · exact ⟨Set.Ioo_subset_Icc_self ht, (f_eq_zero_iff ht).2 h⟩

/-- 4 < k < 6 のとき，g(-1) = 6 > k，g(0) = 4 < k，g(3/4) = 13 > k だから，g(t) = k（-1 < t < 1）の
解は異なる 2 つ。 -/
theorem exists_pair {k : ℝ} (hk₄ : 4 < k) (hk₆ : k < 6) :
    ∃ t₁ t₂, t₁ ≠ t₂ ∧ {t ∈ Set.Ioo (-1) 1 | g t = k} = {t₁, t₂} := by
  obtain ⟨t₁, t₂, h₁, h₂, h⟩ := NyushiMath.eq_pair_of_strictAntiOn_of_strictMonoOn
    (D := Set.Ico (-1) 1) (b := 0) (k := k) (u := -1) (v := 3 / 4) Set.ordConnected_Ico
    (strictAntiOn_g.mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩)
    (strictMonoOn_g.mono fun _ hx ↦ ⟨hx.2, hx.1.2⟩) (continuousOn_g.mono fun _ hx ↦ hx.2)
    (by norm_num) (by rwa [g_zero]) (by norm_num) (by norm_num) (by rwa [g_neg_one])
    (by norm_num) (by norm_num) (by norm_num [g]; linarith)
  refine ⟨t₁, t₂, by linarith, ?_⟩
  rw [← h]
  ext t
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ht ↦ ⟨Set.Ioo_subset_Ico_self ht.1, ht.2⟩, fun ht ↦ ⟨⟨?_, ht.1.2⟩, ht.2⟩⟩
  refine lt_of_le_of_ne ht.1.1 ?_
  rintro rfl
  linarith [ht.2, g_neg_one]

/-- (1) 別解（定数分離）：-1 < t < 1 では f(t) = 0 を g(t) = 4(1/(1 - t) - t) = k と変形し，
y = g(t) のグラフと直線 y = k の共有点の個数から，方程式 ① の異なる解の個数を求める。 -/
theorem part1 {k : ℝ} (hk₀ : 0 < k) (hk₆ : k < 6) :
    (∀ x, lhs k x = 4 * sin x ^ 3 + k * sin x ^ 2 - k + 4) ∧
      f k (-1) = 0 ∧ f k 1 = 8 ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMax (f k) t} = {-(k / 6)} ∧
      {t ∈ Set.Ioo (-1) 1 | IsLocalMin (f k) t} = {0} ∧ f k 0 = -k + 4 ∧
      (k < 4 → (solutions k).encard = 1) ∧
      (k = 4 → (solutions k).encard = 3) ∧
      (4 < k → (solutions k).encard = 5) := by
  refine ⟨fun x ↦ lhs_eq k x, f_neg_one k, f_one k, isLocalMax_set_eq hk₀ hk₆,
    isLocalMin_set_eq hk₀, f_zero k, fun hk ↦ ?_, ?_, fun hk ↦ ?_⟩
  · -- 最小値 g(0) = 4 より小さい k の値はとらない
    have h : {t ∈ Set.Ioo (-1) 1 | g t = k} = ↑(∅ : Finset ℝ) := by
      rw [coe_empty, Set.eq_empty_iff_forall_notMem]
      rintro t ⟨ht, h⟩
      rcases eq_or_ne t 0 with rfl | h0
      · linarith [g_zero]
      · linarith [four_lt_g (Set.Ioo_subset_Ico_self ht) h0]
    simpa using encard_solutions (T := ∅) (by simp) (h ▸ roots_eq k)
  · rintro rfl
    have h : {t ∈ Set.Ioo (-1) 1 | g t = 4} = ↑({0} : Finset ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ht, h⟩
        by_contra h0
        exact (four_lt_g (Set.Ioo_subset_Ico_self ht) h0).ne' h
      · rintro rfl
        exact ⟨by norm_num, g_zero⟩
    rw [encard_solutions (T := {0}) (by simp) (h ▸ roots_eq 4), card_singleton]
    norm_num
  · obtain ⟨t₁, t₂, hne, h⟩ := exists_pair hk hk₆
    have hmem (t : ℝ) (ht : t = t₁ ∨ t = t₂) : t ∈ Set.Ioo (-1) 1 :=
      ((Set.ext_iff.1 h t).2 (by simpa using ht)).1
    have h' := roots_eq k
    rw [h, ← coe_pair] at h'
    rw [encard_solutions (T := {t₁, t₂}) (by simpa using hmem) h', card_pair hne]
    norm_num

end Alt.Separation

namespace Alt.Coordinate

/-- 直角の条件を座標で書く：∠YXZ = π/2 は，ベクトル XY，XZ の内積が 0 であることと同値。 -/
theorem angle_eq_pi_div_two_iff (X Y Z : ℂ) :
    ∠ Y X Z = π / 2 ↔ (Y.re - X.re) * (Z.re - X.re) + (Y.im - X.im) * (Z.im - X.im) = 0 := by
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, Complex.inner]
  simp only [vsub_eq_sub, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  constructor <;> intro h <;> linear_combination h

/-- 2辺の長さが等しい条件を座標で書く：XY = XZ は，XY² = XZ² と同値。 -/
theorem dist_eq_iff (X Y Z : ℂ) :
    dist X Y = dist X Z ↔ (X.re - Y.re) ^ 2 + (X.im - Y.im) ^ 2 =
      (X.re - Z.re) ^ 2 + (X.im - Z.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, sqrt_inj (by positivity) (by positivity)]

/-- 点 A の座標は (2, 4)。 -/
theorem A_coord : A.re = 2 ∧ A.im = 4 := by simp [A]

/-- (a) 頂点 O が直角の場合：B(x, y) は 2x + 4y = 0，x² + y² = 20 を満たすので，
(x, y) = (-4, 2)，(4, -2)。 -/
theorem right_at_O_iff (B : ℂ) :
    ∠ A 0 B = π / 2 ∧ dist 0 A = dist 0 B ↔
      B = -4 + 2 * Complex.I ∨ B = 4 - 2 * Complex.I := by
  rw [angle_eq_pi_div_two_iff, dist_eq_iff, A_coord.1, A_coord.2]
  constructor
  · rintro ⟨h₁, h₂⟩
    simp only [Complex.zero_re, Complex.zero_im] at h₁ h₂
    have hx : B.re = -2 * B.im := by linarith
    rw [hx] at h₂
    have : (B.im - 2) * (B.im + 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (Complex.ext (by simp; linarith) (by simp; linarith))
    · exact Or.inr (Complex.ext (by simp; linarith) (by simp; linarith))
  · rintro (rfl | rfl) <;> norm_num

/-- (b) 頂点 A が直角の場合：B(x, y) は (x - 2) + 2(y - 4) = 0，(x - 2)² + (y - 4)² = 20 を満たすので，
(x, y) = (-2, 6)，(6, 2)。 -/
theorem right_at_A_iff (B : ℂ) :
    ∠ 0 A B = π / 2 ∧ dist A 0 = dist A B ↔
      B = -2 + 6 * Complex.I ∨ B = 6 + 2 * Complex.I := by
  rw [angle_eq_pi_div_two_iff, dist_eq_iff, A_coord.1, A_coord.2]
  constructor
  · rintro ⟨h₁, h₂⟩
    simp only [Complex.zero_re, Complex.zero_im] at h₁ h₂
    have hx : B.re = 10 - 2 * B.im := by linarith
    rw [hx] at h₂
    have : (B.im - 6) * (B.im - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (Complex.ext (by simp; linarith) (by simp; linarith))
    · exact Or.inr (Complex.ext (by simp; linarith) (by simp; linarith))
  · rintro (rfl | rfl) <;> norm_num

/-- (c) 頂点 B が直角の場合：B(x, y) は x(x - 2) + y(y - 4) = 0，x² + y² = (x - 2)² + (y - 4)²，
すなわち x + 2y = 5 を満たすので，(x, y) = (-1, 3)，(3, 1)。 -/
theorem right_at_B_iff (B : ℂ) :
    ∠ 0 B A = π / 2 ∧ dist B 0 = dist B A ↔
      B = -1 + 3 * Complex.I ∨ B = 3 + Complex.I := by
  rw [angle_eq_pi_div_two_iff, dist_eq_iff, A_coord.1, A_coord.2]
  constructor
  · rintro ⟨h₁, h₂⟩
    simp only [Complex.zero_re, Complex.zero_im] at h₁ h₂
    have hx : B.re = 5 - 2 * B.im := by linarith
    rw [hx] at h₁
    have : (B.im - 3) * (B.im - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (Complex.ext (by simp; linarith) (by simp; linarith))
    · exact Or.inr (Complex.ext (by simp; linarith) (by simp; linarith))
  · rintro (rfl | rfl) <;> norm_num

/-- (2) 別解（座標計算）：B(x, y) とおき，2辺が垂直で長さが等しいことを内積と長さで表した連立方程式を，
直角の頂点が O，A，B の 3 つの場合に分けて解く。 -/
theorem part2 :
    pointsB.encard = 6 ∧
      {B ∈ pointsB | 0 < B.re ∧ 0 < B.im} = {6 + 2 * Complex.I, 3 + Complex.I} := by
  have h : pointsB = {-4 + 2 * Complex.I, 4 - 2 * Complex.I, -2 + 6 * Complex.I,
      6 + 2 * Complex.I, -1 + 3 * Complex.I, 3 + Complex.I} := by
    ext B
    rw [mem_pointsB_iff, right_at_O_iff, right_at_A_iff, right_at_B_iff]
    have hline := notMem_line_of_mem (B := B)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hline ⊢
    tauto
  rw [h]
  exact encard_and_sep_pos

end Alt.Coordinate

namespace Alt.CaseSplit

/-- 2 以上の目 b，c について，c^b ≦ 6 となるのは b = c = 2 のときだけ（b ≧ 3 なら c^b ≧ 2³ = 8，c ≧ 3 なら
c^b ≧ 3² = 9）。 -/
theorem pow_le_six_iff {b c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) : c ^ b ≤ 6 ↔ b = 2 ∧ c = 2 := by
  constructor
  · intro h
    constructor
    · by_contra hne
      have : 2 ^ 3 ≤ c ^ b := (Nat.pow_le_pow_left hc 3).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    · by_contra hne
      have : 3 ^ 2 ≤ c ^ b := (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) hb)
      omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- a と c^b の関係 R（a が 6 以下なので，c^b ≦ 6 のときだけ成り立つとする）を満たす (a, b, c) の組を，
c = 1 の場合（c^b = 1 で b は任意），c ≧ 2，b = 1 の場合（c^b = c），b，c ≧ 2 の場合（b = c = 2 で
c^b = 4）に分けて数える。 -/
theorem card_rel_eq_add (R : ℕ → ℕ → Prop) [DecidableRel R]
    (hR : ∀ i v, R (face i) v → v ≤ 6) :
    #{ω : Fin 3 → Fin 6 | R (face (ω 0)) (face (ω 2) ^ face (ω 1))} =
      #{i | R (face i) 1} * 6 + #{p : Fin 6 × Fin 6 | 2 ≤ face p.2 ∧ R (face p.1) (face p.2)} +
        #{i | R (face i) 4} := by
  have hset : ({ω : Fin 3 → Fin 6 | R (face (ω 0)) (face (ω 2) ^ face (ω 1))} : Finset _) =
      (({ω | R (face (ω 0)) 1 ∧ ω 2 = 0} : Finset (Fin 3 → Fin 6)) ∪
        ({ω | (2 ≤ face (ω 2) ∧ R (face (ω 0)) (face (ω 2))) ∧ ω 1 = 0} :
          Finset (Fin 3 → Fin 6))) ∪
        ({ω | R (face (ω 0)) 4 ∧ ω 1 = 1 ∧ ω 2 = 1} : Finset (Fin 3 → Fin 6)) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hc : ω 2 = 0
    · simp [hc, face]
    have hc₂ : 2 ≤ face (ω 2) := by
      have := Fin.val_ne_of_ne hc
      simp only [Fin.val_zero] at this
      unfold face
      omega
    by_cases hb : ω 1 = 0
    · simp [hc, hb, hc₂, show face 0 = 1 from rfl]
    have hb₂ : 2 ≤ face (ω 1) := by
      have := Fin.val_ne_of_ne hb
      simp only [Fin.val_zero] at this
      unfold face
      omega
    simp only [hc, hb, and_false, false_or]
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := (pow_le_six_iff hb₂ hc₂).1 (hR _ _ h)
      rw [h₁, h₂] at h
      refine ⟨h, Fin.ext ?_, Fin.ext ?_⟩
      · simpa [face] using h₁
      · simpa [face] using h₂
    · rintro ⟨h, h₁, h₂⟩
      rw [h₁, h₂]
      exact h
  rw [hset, card_union_of_disjoint, card_union_of_disjoint]
  · congr 1
    · congr 1
      · refine (card_bij' (t := ({i | R (face i) 1} : Finset (Fin 6)) ×ˢ (univ : Finset (Fin 6)))
          (fun ω _ ↦ (ω 0, ω 1)) (fun q _ ↦ ![q.1, q.2, 0]) ?_ ?_ ?_ ?_).trans (card_product _ _)
        · intro ω hω
          simpa using (mem_filter.1 hω).2.1
        · intro q hq
          simpa using hq
        · intro ω hω
          ext i
          fin_cases i <;> simp [(mem_filter.1 hω).2.2]
        · intro q _
          rfl
      · refine card_bij' (fun ω _ ↦ (ω 0, ω 2)) (fun q _ ↦ ![q.1, 0, q.2]) ?_ ?_ ?_ ?_
        · intro ω hω
          simpa using (mem_filter.1 hω).2.1
        · intro q hq
          simpa using hq
        · intro ω hω
          ext i
          fin_cases i <;> simp [(mem_filter.1 hω).2.2]
        · intro q _
          rfl
    · refine card_bij' (fun ω _ ↦ ω 0) (fun q _ ↦ ![q, 1, 1]) ?_ ?_ ?_ ?_
      · intro ω hω
        simpa using (mem_filter.1 hω).2.1
      · intro q hq
        simpa using hq
      · intro ω hω
        ext i
        fin_cases i <;> simp [(mem_filter.1 hω).2.2.1, (mem_filter.1 hω).2.2.2]
      · intro q _
        rfl
  · refine disjoint_filter.2 ?_
    rintro ω _ ⟨-, h⟩ ⟨⟨h', -⟩, -⟩
    rw [h] at h'
    norm_num [face] at h'
  · rw [disjoint_left]
    intro ω h h'
    simp only [mem_union, mem_filter, mem_univ, true_and] at h h'
    rcases h with h | h
    · exact absurd (h.2.symm.trans h'.2.2) (by decide)
    · exact absurd (h.2.symm.trans h'.2.1) (by decide)

/-- a = c^b となる (a, b, c) の組は，c = 1 のとき a = 1 で 6 通り，c ≧ 2，b = 1 のとき a = c で 5 通り，
b = c = 2 のとき a = 4 で 1 通りの，合わせて 12 通り。 -/
theorem card_eq_pow : #{ω : Fin 3 → Fin 6 | face (ω 0) = face (ω 2) ^ face (ω 1)} = 12 := by
  rw [card_rel_eq_add (· = ·) fun i v h ↦ h ▸ (mem_Icc.1 (face_mem_Icc i)).2]
  decide

/-- a > c^b となる (a, b, c) の組は，c = 1 のとき a ≧ 2 で 5 × 6 通り，c ≧ 2，b = 1 のとき a > c ≧ 2 で
₅C₂ = 10 通り，b = c = 2 のとき a = 5，6 で 2 通りの，合わせて 42 通り。 -/
theorem card_pow_lt : #{ω : Fin 3 → Fin 6 | face (ω 2) ^ face (ω 1) < face (ω 0)} = 42 := by
  rw [card_rel_eq_add (fun a v ↦ v < a) fun i v h ↦ h.le.trans (mem_Icc.1 (face_mem_Icc i)).2]
  decide

/-- (3) 別解（b，c の場合分け）：c^b の表を作らず，c = 1，b = 1（c ≧ 2），b = c = 2 の場合に分けて数える
（それ以外では c^b ≧ 8 で，a = c^b にも a > c^b にもならない）。 -/
theorem part3 :
    prob (fun ω ↦ d ω = 0) = 1 / 18 ∧ prob (fun ω ↦ 0 < d ω) = 7 / 36 ∧
      prob (fun ω ↦ d ω < 0) = 3 / 4 := by
  have h₀ : prob (fun ω ↦ d ω = 0) = 1 / 18 := by
    simp only [d_eq_zero_iff]
    rw [prob_eq, card_eq_pow]
    norm_num
  have h₁ : prob (fun ω ↦ 0 < d ω) = 7 / 36 := by
    simp only [d_pos_iff]
    rw [prob_eq, card_pow_lt]
    norm_num
  refine ⟨h₀, h₁, ?_⟩
  rw [prob_neg, h₀, h₁]
  norm_num

end Alt.CaseSplit

end NyushiMath.TUS.Y2026.SciCommon.Problem01
