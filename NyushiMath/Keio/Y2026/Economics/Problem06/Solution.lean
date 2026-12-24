module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Vieta

/-!
# 慶應義塾大学 2026年度入試 経済学部 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem06

open MeasureTheory

/-- 関数 f(x) = x³ + ax + b。 -/
def f (a b x : ℝ) : ℝ := x ^ 3 + a * x + b

/-- a，b，s，t，u の条件：方程式 f(x) = 0 が 3 つの実数解 s，t，u をもち（解全体が {s, t, u}），
s < t < u，u - t = 2(t - s) を満たす。 -/
def Setting (a b s t u : ℝ) : Prop :=
  {x | f a b x = 0} = {s, t, u} ∧ s < t ∧ t < u ∧ u - t = 2 * (t - s)

/-- 曲線 C: y = f(x)。 -/
def C (a b : ℝ) : Set (ℝ × ℝ) := {p | p.2 = f a b p.1}

/-- 点 A(s, 0)。 -/
def A (s : ℝ) : ℝ × ℝ := (s, 0)

/-- 点 A における C の接線 ℓ：A を通り，傾きが微分係数 f'(s) の直線。 -/
noncomputable def ℓ (a b s : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv (f a b) s * (p.1 - (A s).1) + (A s).2}

/-- B は，C と ℓ の共有点で，点 A と異なる点。 -/
def IsB (a b s : ℝ) (B : ℝ × ℝ) : Prop := B ∈ C a b ∩ ℓ a b s ∧ B ≠ A s

/-- C と ℓ で囲まれた図形：C 上にも ℓ 上にもない点のうち，C と ℓ を横切らずに行ける範囲
（C と ℓ の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた図形は境界を含む）。 -/
noncomputable def region (a b s : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ C a b ∪ ℓ a b s ∧
    Bornology.IsBounded (connectedComponentIn (C a b ∪ ℓ a b s)ᶜ p)}

/-- 図形の面積 S。 -/
noncomputable def S (a b s : ℝ) : ℝ := (volume (region a b s)).toReal

/-- 条件を満たす a，b，s，t，u が存在する：f(x) = x³ - 21x - 20 = (x + 4)(x + 1)(x - 5)。 -/
theorem exists_setting : ∃ a b s t u, Setting a b s t u := by
  refine ⟨-21, -20, -4, -1, 5, ?_, by norm_num, by norm_num, by norm_num⟩
  ext x
  have h : f (-21) (-20) x = (x + 4) * ((x + 1) * (x - 5)) := by rw [f]; ring
  simp only [Set.mem_ofPred_eq, h, mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
    add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- 解と係数の関係：s + t + u = 0，st + tu + us = a，stu = -b。 -/
theorem vieta {a b s t u : ℝ} (h : Setting a b s t u) :
    s + t + u = 0 ∧ s * t + t * u + u * s = a ∧ s * t * u = -b := by
  obtain ⟨hroots, hst, htu, -⟩ := h
  have hroot (x : ℝ) (hx : x ∈ ({s, t, u} : Set ℝ)) :
      1 * x ^ 3 + 0 * x ^ 2 + a * x + b = 0 := by
    rw [← hroots] at hx
    have : x ^ 3 + a * x + b = 0 := hx
    linear_combination this
  have hv := NyushiMath.vieta_cubic one_ne_zero hst.ne htu.ne (hst.trans htu).ne'
    (hroot s (by simp)) (hroot t (by simp)) (hroot u (by simp))
  simpa only [neg_zero, div_one] using hv

/-- (1) a = -21t²，b = 20t³，s = 4t，u = -5t。 -/
theorem part1 {a b s t u : ℝ} (h : Setting a b s t u) :
    a = -21 * t ^ 2 ∧ b = 20 * t ^ 3 ∧ s = 4 * t ∧ u = -5 * t := by
  obtain ⟨h₁, h₂, h₃⟩ := vieta h
  -- u = 3t - 2s を s + t + u = 0 に代入する
  have hs : s = 4 * t := by linarith [h.2.2.2]
  have hu : u = -5 * t := by linarith
  subst hs hu
  exact ⟨by linear_combination -h₂, by linear_combination h₃, rfl, rfl⟩

/-- s < t と s = 4t から t < 0。 -/
theorem t_neg {a b s t u : ℝ} (h : Setting a b s t u) : t < 0 := by
  linarith [h.2.1, (part1 h).2.2.1]

/-- f'(x) = 3x² + a。 -/
theorem deriv_f (a b x : ℝ) : deriv (f a b) x = 3 * x ^ 2 + a := by
  have h := (((hasDerivAt_id x).pow 3).add ((hasDerivAt_id x).const_mul a)).add_const b
  refine HasDerivAt.deriv (h.congr_deriv ?_)
  simp

/-- 接線 ℓ の方程式は y = 27t²(x - 4t)。 -/
theorem mem_ℓ_iff {a b s t u : ℝ} (h : Setting a b s t u) (p : ℝ × ℝ) :
    p ∈ ℓ a b s ↔ p.2 = 27 * t ^ 2 * (p.1 - 4 * t) := by
  obtain ⟨rfl, -, rfl, -⟩ := part1 h
  have hm : 3 * (4 * t) ^ 2 + -21 * t ^ 2 = 27 * t ^ 2 := by ring
  rw [ℓ, Set.mem_ofPred_eq, deriv_f, hm, A, add_zero]

/-- C と ℓ の式の差は f(x) - 27t²(x - 4t) = x³ - 48t²x + 128t³ = (x - 4t)²(x + 8t)。 -/
theorem f_sub_tangent {a b s t u : ℝ} (h : Setting a b s t u) (x : ℝ) :
    f a b x - 27 * t ^ 2 * (x - 4 * t) = (x - 4 * t) ^ 2 * (x + 8 * t) := by
  obtain ⟨rfl, rfl, -, -⟩ := part1 h
  rw [f]
  ring

/-- 点 B が存在する。 -/
theorem exists_isB {a b s t u : ℝ} (h : Setting a b s t u) : ∃ B, IsB a b s B := by
  -- x = -8t の点をとる
  refine ⟨(-8 * t, f a b (-8 * t)), ⟨rfl, (mem_ℓ_iff h _).2 ?_⟩, fun he ↦ ?_⟩
  · linear_combination f_sub_tangent h (-8 * t)
  · have h₁ : -8 * t = s := congrArg Prod.fst he
    linarith [(part1 h).2.2.1, t_neg h]

/-- B の x 座標は -8t：(x - 4t)²(x + 8t) = 0 の x = 4t 以外の解。 -/
theorem isB_fst {a b s t u : ℝ} (h : Setting a b s t u) {B : ℝ × ℝ} (hB : IsB a b s B) :
    B.1 = -8 * t := by
  obtain ⟨⟨hC, hl⟩, hne⟩ := hB
  have hy := (mem_ℓ_iff h B).1 hl
  have hC : B.2 = f a b B.1 := hC
  have h₀ : (B.1 - 4 * t) ^ 2 * (B.1 + 8 * t) = 0 := by
    rw [← f_sub_tangent h, ← hC, hy, sub_self]
  rcases mul_eq_zero.1 h₀ with h₁ | h₁
  · -- x = 4t = s なら B = A
    have hx : B.1 = 4 * t := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁)
    refine absurd (Prod.ext ?_ ?_) hne
    · rw [hx, A, (part1 h).2.2.1]
    · rw [hy, hx, A, sub_self, mul_zero]
  · linarith

/-- 面積は S = -∫_{4t}^{-8t} (x - 4t)²(x + 8t) dx = (-8t - 4t)⁴/12 = 1728t⁴（1/12公式）。
4t < x < -8t では ℓ が C の上にある。 -/
theorem area_eq {a b s t u : ℝ} (h : Setting a b s t u) : S a b s = 1728 * t ^ 4 := by
  have ht := t_neg h
  have hA := NyushiMath.area_closure_enclosed_sub_pow_mul_sub_pow (S := C a b ∪ ℓ a b s)
    (u := f a b) (v := fun x ↦ 27 * t ^ 2 * (x - 4 * t)) (k := 1) (a := 4 * t) (b := -8 * t)
    (m := 2) (n := 1) (by unfold f; fun_prop) (by fun_prop)
    (fun q ↦ or_congr Iff.rfl (mem_ℓ_iff h q)) two_ne_zero one_ne_zero one_pos (by linarith)
    fun x ↦ by linear_combination -f_sub_tangent h x
  rw [S, region, hA]
  norm_num [Nat.factorial]
  ring

/-- (2) B の x 座標は -8t，面積は S = 1728t⁴。 -/
theorem part2 {a b s t u : ℝ} (h : Setting a b s t u) {B : ℝ × ℝ} (hB : IsB a b s B) :
    B.1 = -8 * t ∧ S a b s = 1728 * t ^ 4 := by
  exact ⟨isB_fst h hB, area_eq h⟩

/-- t < 0 なら，a = -21t²，b = 20t³，s = 4t，u = -5t は条件を満たす
（f(x) = (x - 4t)(x - t)(x + 5t)）。 -/
theorem setting_of_neg {t : ℝ} (ht : t < 0) :
    Setting (-21 * t ^ 2) (20 * t ^ 3) (4 * t) t (-5 * t) := by
  refine ⟨?_, by linarith, by linarith, by ring⟩
  ext x
  have h : f (-21 * t ^ 2) (20 * t ^ 3) x = (x - 4 * t) * ((x - t) * (x - -5 * t)) := by
    rw [f]
    ring
  simp only [Set.mem_ofPred_eq, h, mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
    sub_eq_zero]

/-- t < 0 のとき，7 · 1728t⁴ = -4(-21t²) + 42 · 20t³ となるのは，両辺を 84t² で割った
(8t - 1)(18t + 1) = 0 から t = -1/18 のとき。 -/
theorem area_condition_iff {t : ℝ} (ht : t < 0) :
    7 * (1728 * t ^ 4) = -4 * (-21 * t ^ 2) + 42 * (20 * t ^ 3) ↔ t = -1 / 18 := by
  constructor
  · intro h
    have h₁ : 84 * t ^ 2 * ((8 * t - 1) * (18 * t + 1)) = 0 := by linear_combination h
    have h₂ := (mul_eq_zero.1 h₁).resolve_left (by have := ht.ne; positivity)
    have h₃ := (mul_eq_zero.1 h₂).resolve_left (by linarith)
    linarith
  · rintro rfl
    norm_num

/-- (3) 7S = -4a + 42b が成り立つとき，t の値は t = -1/18。 -/
theorem part3 (t : ℝ) :
    (∃ a b s u, Setting a b s t u ∧ 7 * S a b s = -4 * a + 42 * b) ↔ t = -1 / 18 := by
  constructor
  · rintro ⟨a, b, s, u, h, hS⟩
    rw [area_eq h] at hS
    obtain ⟨rfl, rfl, -, -⟩ := part1 h
    exact (area_condition_iff (t_neg h)).1 hS
  · intro ht
    have ht₀ : t < 0 := by rw [ht]; norm_num
    have h := setting_of_neg ht₀
    exact ⟨_, _, _, _, h, by rw [area_eq h]; exact (area_condition_iff ht₀).2 ht⟩

/-! ### 別解：接線の式を求めず，重解と解と係数の関係を使う -/

namespace Alt.DoubleRoot

/-- x³ + px + q が x = s を重解にもつ（x = s で値も微分係数も 0 になる）なら，残りの解を β とすると
解と係数の関係 s + s + β = 0 から β = -2s で，x³ + px + q = (x - s)²(x - (-2s))。 -/
theorem eq_of_double_root {p q s : ℝ} (h₀ : s ^ 3 + p * s + q = 0) (h₁ : 3 * s ^ 2 + p = 0)
    (x : ℝ) : x ^ 3 + p * x + q = (x - s) ^ 2 * (x - -2 * s) := by
  linear_combination (x - s) * h₁ + h₀

/-- C と ℓ は x = s で接するので，f(x) と ℓ の式 g(x) = f'(s)(x - s) の差は (x - s)²(x - (-2s))。 -/
theorem f_sub_tangent {a b s : ℝ} (hs : f a b s = 0) (x : ℝ) :
    f a b x - deriv (f a b) s * (x - s) = (x - s) ^ 2 * (x - -2 * s) := by
  rw [f] at hs
  rw [deriv_f, f]
  -- 差は x³ + (a - f'(s))x + (b + f'(s)s) で，x = s で値も微分係数も 0
  rw [← eq_of_double_root (p := a - (3 * s ^ 2 + a)) (q := b + (3 * s ^ 2 + a) * s)
    (by linear_combination hs) (by ring)]
  ring

/-- B の x 座標は -2s。 -/
theorem isB_fst {a b s : ℝ} (hs : f a b s = 0) {B : ℝ × ℝ} (hB : IsB a b s B) :
    B.1 = -2 * s := by
  obtain ⟨⟨hC, hl⟩, hne⟩ := hB
  have hC : B.2 = f a b B.1 := hC
  have hl : B.2 = deriv (f a b) s * (B.1 - s) + 0 := hl
  have h₀ : (B.1 - s) ^ 2 * (B.1 - -2 * s) = 0 := by
    rw [← f_sub_tangent hs]
    linear_combination hl - hC
  rcases mul_eq_zero.1 h₀ with h₁ | h₁
  · -- x = s なら B = A
    have hx : B.1 = s := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁)
    refine absurd (Prod.ext hx ?_) hne
    rw [hl, hx, A, sub_self, mul_zero, add_zero]
  · exact sub_eq_zero.1 h₁

/-- s < 0 のとき，面積は S = -∫_s^β (x - s)²(x - β) dx = (β - s)⁴/12（β = -2s，1/12公式）。 -/
theorem area_eq {a b s : ℝ} (hs : f a b s = 0) (hs₀ : s < 0) :
    S a b s = (-2 * s - s) ^ 4 / 12 := by
  have hA := NyushiMath.area_closure_enclosed_sub_pow_mul_sub_pow (S := C a b ∪ ℓ a b s)
    (u := f a b) (v := fun x ↦ deriv (f a b) s * (x - s) + 0) (k := 1) (a := s) (b := -2 * s)
    (m := 2) (n := 1) (by unfold f; fun_prop) (by fun_prop)
    (fun _ ↦ Iff.rfl) two_ne_zero one_ne_zero one_pos (by linarith)
    fun x ↦ by linear_combination -f_sub_tangent hs x
  rw [S, region, hA]
  norm_num [Nat.factorial]
  ring

/-- (2) 別解（重解と解と係数の関係）：B の x 座標は -8t，面積は S = 1728t⁴。 -/
theorem part2 {a b s t u : ℝ} (h : Setting a b s t u) {B : ℝ × ℝ} (hB : IsB a b s B) :
    B.1 = -8 * t ∧ S a b s = 1728 * t ^ 4 := by
  have hs : f a b s = 0 := by
    have : s ∈ {x | f a b x = 0} := by rw [h.1]; simp
    exact this
  have hst := (part1 h).2.2.1
  have hs₀ : s < 0 := by linarith [t_neg h]
  rw [isB_fst hs hB, area_eq hs hs₀, hst]
  constructor <;> ring

end Alt.DoubleRoot

end NyushiMath.Keio.Y2026.Economics.Problem06
