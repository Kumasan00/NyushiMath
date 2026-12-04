module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem03

open EuclideanGeometry

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 平面上に △OAB がある（O, A, B は三角形の3頂点）。 -/
def IsTriangle (O A B : Plane) : Prop := AffineIndependent ℝ ![O, A, B]

/-- ∠AOM = ∠MON = ∠NOB = (1/3)∠AOB。 -/
def Trisect (O A B M N : Plane) : Prop :=
  ∠ A O M = ∠ M O N ∧ ∠ M O N = ∠ N O B ∧ ∠ N O B = 1 / 3 * ∠ A O B

/-- OA→ · OB→ : OM→ · OB→ : ON→ · OB→ = 1 : 2 : 3。 -/
def DotRatio (O A B M N : Plane) : Prop :=
  ∃ s ≠ 0, inner ℝ (A - O) (B - O) = s ∧ inner ℝ (M - O) (B - O) = 2 * s ∧
    inner ℝ (N - O) (B - O) = 3 * s

/-- 設定：△OAB の辺 AB 上の点 M, N が上の2条件を満たす。 -/
def Setting (O A B M N : Plane) : Prop :=
  IsTriangle O A B ∧ M ∈ segment ℝ A B ∧ N ∈ segment ℝ A B ∧ Trisect O A B M N ∧
    DotRatio O A B M N

/-- O, A, B は三角形の3頂点なので，OA→, OB→ は1次独立。 -/
theorem linearIndependent_of_isTriangle {O A B : Plane} (h : IsTriangle O A B) :
    LinearIndependent ℝ ![A - O, B - O] := by
  rw [IsTriangle, affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)] at h
  convert h.comp _ (finSuccAboveEquiv (0 : Fin 3)).injective using 1
  ext i : 1
  fin_cases i <;> rfl

/-- 辺 AB 上の点 P は，実数 s を用いて OP→ = OA→ + s(OB→ - OA→) と表せる。 -/
theorem exists_eq_add_smul {O A B P : Plane} (h : P ∈ segment ℝ A B) :
    ∃ s : ℝ, P - O = (A - O) + s • ((B - O) - (A - O)) := by
  obtain ⟨x, y, -, -, hxy, rfl⟩ := h
  obtain rfl : x = 1 - y := by linarith
  exact ⟨y, by module⟩

/-- OA→·OB→ = k ≠ 0 とし，OM→ = OA→ + s AB→，ON→ = OA→ + t AB→ とおくと，
OM→·OB→ = 2k，ON→·OB→ = 3k から s(|OB→|² - k) = k かつ t = 2s。 -/
theorem eq_of_inner {a b : Plane} {s t k : ℝ} (hk : k ≠ 0) (ha : inner ℝ a b = k)
    (hm : inner ℝ (a + s • (b - a)) b = 2 * k) (hn : inner ℝ (a + t • (b - a)) b = 3 * k) :
    s * (‖b‖ ^ 2 - k) = k ∧ t = 2 * s := by
  simp only [inner_add_left, inner_smul_left, inner_sub_left, ha, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real] at hm hn
  have hs : s * (‖b‖ ^ 2 - k) = k := by linear_combination hm
  have hc : ‖b‖ ^ 2 - k ≠ 0 := by
    rintro hc
    rw [hc, mul_zero] at hs
    exact hk hs.symm
  refine ⟨hs, mul_right_cancel₀ hc ?_⟩
  linear_combination hn - 2 * hm

/-- 設定のもとで，OM→ = OA→ + s AB→，ON→ = OA→ + 2s AB→，s(|OB→|² - OA→·OB→) = OA→·OB→
となる実数 s がある（M は線分 AN の中点）。 -/
theorem exists_midpoint {O A B M N : Plane} (h : Setting O A B M N) :
    ∃ s : ℝ, M - O = (A - O) + s • ((B - O) - (A - O)) ∧
      N - O = (A - O) + (2 * s) • ((B - O) - (A - O)) ∧
      s * (‖B - O‖ ^ 2 - inner ℝ (A - O) (B - O)) = inner ℝ (A - O) (B - O) := by
  obtain ⟨-, hM, hN, -, k, hk, ha, hm, hn⟩ := h
  obtain ⟨s, hs⟩ := exists_eq_add_smul (O := O) hM
  obtain ⟨t, ht⟩ := exists_eq_add_smul (O := O) hN
  rw [hs] at hm
  rw [ht] at hn
  obtain ⟨h₁, rfl⟩ := eq_of_inner hk ha hm hn
  exact ⟨s, hs, ht, ha ▸ h₁⟩

/-- (1) OM→ = (1/2) OA→ + (1/2) ON→。 -/
theorem part1 {O A B M N : Plane} (h : Setting O A B M N) :
    M - O = (1 / 2 : ℝ) • (A - O) + (1 / 2 : ℝ) • (N - O) := by
  obtain ⟨s, hM, hN, -⟩ := exists_midpoint h
  rw [hM, hN]
  module

/-- OA→, OB→ が1次独立で s ≠ 0 ならば，OA→ と ON→ = OA→ + 2s AB→ も1次独立。 -/
theorem linearIndependent_add_smul {a b : Plane} {s : ℝ} (hli : LinearIndependent ℝ ![a, b])
    (hs : s ≠ 0) : LinearIndependent ℝ ![a, a + (2 * s) • (b - a)] := by
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro x y hxy
  have := hli (x + y * (1 - 2 * s)) (y * (2 * s)) (by rw [← hxy]; module)
  have hy : y = 0 := by
    rcases mul_eq_zero.1 this.2 with hy | hy
    · exact hy
    · exact absurd hy (by positivity)
  subst hy
  simpa using this.1

/-- OA→, ON→ が1次独立で，M が線分 AN の中点，∠AOM = ∠MON ならば OA = ON。 -/
theorem norm_eq_of_angle_eq {a m n : Plane} (hli : LinearIndependent ℝ ![a, n])
    (hm : m = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • n)
    (h : InnerProductGeometry.angle a m = InnerProductGeometry.angle m n) : ‖n‖ = ‖a‖ := by
  have ha : a ≠ 0 := by simpa using hli.ne_zero 0
  have hn : n ≠ 0 := by simpa using hli.ne_zero 1
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := LinearIndependent.pair_iff.1 hli (1 / 2) (1 / 2) hm.symm
    norm_num at this
  have hcs : ‖a‖ * ‖n‖ - inner ℝ a n ≠ 0 := by
    intro h'
    have h'' : inner ℝ a n = ‖a‖ * ‖n‖ := by linarith
    rw [inner_eq_norm_mul_iff_real] at h''
    have := LinearIndependent.pair_iff.1 hli ‖n‖ (-‖a‖) (by rw [neg_smul, h'', add_neg_cancel])
    exact ha (norm_eq_zero.1 (neg_eq_zero.1 this.2))
  have e₁ : inner ℝ a m = (‖a‖ ^ 2 + inner ℝ a n) / 2 := by
    rw [hm, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have e₂ : inner ℝ m n = (inner ℝ a n + ‖n‖ ^ 2) / 2 := by
    rw [hm, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    ring
  have hc := congrArg Real.cos h
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, e₁, e₂,
    div_eq_div_iff (mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hm0))
      (mul_ne_zero (norm_ne_zero_iff.2 hm0) (norm_ne_zero_iff.2 hn))] at hc
  have : ‖m‖ * (‖a‖ * ‖n‖ - inner ℝ a n) * (‖a‖ - ‖n‖) = 0 := by linear_combination 2 * hc
  rcases mul_eq_zero.1 this with h₀ | h₀
  · rcases mul_eq_zero.1 h₀ with h₀ | h₀
    · exact absurd (norm_eq_zero.1 h₀) hm0
    · exact absurd h₀ hcs
  · linarith

/-- OA = ON（s ≠ 0）ならば OM→ ⊥ AB→（OM→ = OA→ + s AB→，ON→ = OA→ + 2s AB→）。 -/
theorem inner_eq_zero_of_norm_eq {a u : Plane} {s : ℝ} (hs : s ≠ 0)
    (h : ‖a + (2 * s) • u‖ = ‖a‖) : inner ℝ (a + s • u) u = 0 := by
  have h₂ := congrArg (· ^ 2) h
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real] at h₂
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have : (4 * s) * (inner ℝ a u + s * inner ℝ u u) = 0 := by
    rw [real_inner_comm a u] at h₂
    linear_combination h₂
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

/-- OM→ ⊥ AB→ ならば |OM→|² = OM→·OB→（OB→ = OM→ + (1 - s) AB→）。 -/
theorem norm_sq_eq_inner {m b u : Plane} {s : ℝ} (hb : b = m + (1 - s) • u)
    (h : inner ℝ m u = 0) : ‖m‖ ^ 2 = inner ℝ m b := by
  rw [hb, inner_add_right, inner_smul_right, h, real_inner_self_eq_norm_sq]
  ring

/-- OM→ ⊥ MN→ で ∠MON = ∠NOB ならば |OM→||OB→| = ON→·OB→（ON→ = OM→ + s AB→）。 -/
theorem norm_mul_norm_eq_inner {m n b u : Plane} {s : ℝ} (hn : n = m + s • u)
    (h : inner ℝ m u = 0) (hm0 : m ≠ 0) (hn0 : n ≠ 0) (hb0 : b ≠ 0)
    (hang : InnerProductGeometry.angle m n = InnerProductGeometry.angle n b) :
    ‖m‖ * ‖b‖ = inner ℝ n b := by
  have e : inner ℝ m n = ‖m‖ ^ 2 := by
    rw [hn, inner_add_right, inner_smul_right, h, real_inner_self_eq_norm_sq]
    ring
  have hc := congrArg Real.cos hang
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, e,
    div_eq_div_iff (mul_ne_zero (norm_ne_zero_iff.2 hm0) (norm_ne_zero_iff.2 hn0))
      (mul_ne_zero (norm_ne_zero_iff.2 hn0) (norm_ne_zero_iff.2 hb0))] at hc
  have : (‖m‖ * ‖n‖) * (‖m‖ * ‖b‖ - inner ℝ n b) = 0 := by linear_combination hc
  have := (mul_eq_zero.1 this).resolve_left
    (mul_ne_zero (norm_ne_zero_iff.2 hm0) (norm_ne_zero_iff.2 hn0))
  linarith

/-- |OM→|² = 2k，|OM→||OB→| = 3k，s(|OB→|² - k) = k（k ≠ 0）ならば s = 2/7。 -/
theorem eq_two_sevenths {m b s k : ℝ} (hk : k ≠ 0) (h₁ : m ^ 2 = 2 * k) (h₂ : m * b = 3 * k)
    (h₃ : s * (b ^ 2 - k) = k) : s = 2 / 7 := by
  have hb : b ^ 2 = 9 / 2 * k := by
    have : k * (2 * b ^ 2 - 9 * k) = 0 := by linear_combination (m * b + 3 * k) * h₂ - b ^ 2 * h₁
    linarith [(mul_eq_zero.1 this).resolve_left hk]
  rw [hb] at h₃
  have : k * (7 / 2 * s - 1) = 0 := by linear_combination h₃
  linarith [(mul_eq_zero.1 this).resolve_left hk]

/-- (2) ON→ = (3/7) OA→ + (4/7) OB→。 -/
theorem part2 {O A B M N : Plane} (h : Setting O A B M N) :
    N - O = (3 / 7 : ℝ) • (A - O) + (4 / 7 : ℝ) • (B - O) := by
  have hmid := part1 h
  obtain ⟨s, hM, hN, hs⟩ := exists_midpoint h
  obtain ⟨hT, -, -, ⟨h₁, h₂, -⟩, k, hk, ha, hm, hn⟩ := h
  have hli := linearIndependent_of_isTriangle hT
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at h₁ h₂
  set a := A - O
  set b := B - O
  set u := b - a
  rw [ha] at hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hk (by linarith)
  have hli' : LinearIndependent ℝ ![a, N - O] := hN ▸ linearIndependent_add_smul hli hs0
  have hN0 : N - O ≠ 0 := by simpa using hli'.ne_zero 1
  have hna := norm_eq_of_angle_eq hli' hmid h₁
  rw [hN] at hna
  have hperp := inner_eq_zero_of_norm_eq hs0 hna
  rw [← hM] at hperp
  have hm₁ := norm_sq_eq_inner (s := s) (b := b) (by rw [hM]; module) hperp
  rw [hm] at hm₁
  have hM0 : M - O ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hm₁
    exact hk (by linarith)
  have hm₂ := norm_mul_norm_eq_inner (s := s) (u := u) (by rw [hN, hM]; module) hperp hM0 hN0
    (by simpa using hli.ne_zero 1) h₂
  rw [eq_two_sevenths hk hm₁ (hm₂.trans hn) hs] at hN
  rw [hN]
  module

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem03
