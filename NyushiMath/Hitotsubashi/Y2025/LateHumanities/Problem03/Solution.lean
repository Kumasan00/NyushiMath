module

public import Mathlib
import NyushiMath.Lib.AngleBisector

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

open Real in
/-- 問題の設定をみたす点 O，A，B，M，N が存在する：O(0, 0)，A(1, 0)，B(5/12, 7√5/12)，
M(5/6, √5/6)，N(2/3, √5/3)。c = √30/6 として ∠AOM = ∠MON = ∠NOB = arccos c，
∠AOB = arccos(c/3) = 3 arccos c（cos 3θ = 4cos³θ - 3cos θ）。 -/
theorem exists_setting : ∃ O A B M N : Plane, Setting O A B M N := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h30 : √30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have h30pos : 0 < √30 := by positivity
  set c := √30 / 6 with hc
  set A : Plane := !₂[1, 0]
  set B : Plane := !₂[5 / 12, 7 * √5 / 12]
  set M : Plane := !₂[5 / 6, √5 / 6]
  set N : Plane := !₂[2 / 3, √5 / 3]
  have hnA : ‖A‖ = 1 := by simp [A, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hnB : ‖B‖ = √30 / 4 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    simp [B, Fin.sum_univ_two]
    linear_combination h30 / 16 - 49 * h5 / 144
  have hnM : ‖M‖ = c := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    simp [M, Fin.sum_univ_two]
    linear_combination h30 / 36 - h5 / 36
  have hnN : ‖N‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [N, Fin.sum_univ_two]
    linear_combination h5 / 9
  -- 3つの角の余弦はすべて c，∠AOB の余弦は c/3。
  have angle_eq {X Y : Plane} {x y : ℝ} (hX : ‖X‖ = x) (hY : ‖Y‖ = y) :
      ∠ X 0 Y = arccos (inner ℝ X Y / (x * y)) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle]
    simp only [vsub_eq_sub, sub_zero, hX, hY]
  have hAOM : ∠ A 0 M = arccos c := by
    rw [angle_eq hnA hnM]
    congr 1
    rw [div_eq_iff (by positivity)]
    simp [A, M, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    linear_combination -h30 / 36
  have hMON : ∠ M 0 N = arccos c := by
    rw [angle_eq hnM hnN]
    congr 1
    rw [div_eq_iff (by positivity)]
    simp [M, N, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    linear_combination h5 / 18 - h30 / 36
  have hNOB : ∠ N 0 B = arccos c := by
    rw [angle_eq hnN hnB]
    congr 1
    rw [div_eq_iff (by positivity)]
    simp [N, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    linear_combination 7 * h5 / 36 - h30 / 24
  have hAOB : ∠ A 0 B = arccos (c / 3) := by
    rw [angle_eq hnA hnB]
    congr 1
    rw [div_eq_iff (by positivity)]
    simp [A, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    linear_combination -h30 / 72
  have hc₁ : c ≤ 1 := by rw [hc]; nlinarith
  have hc₂ : 1 / 2 ≤ c := by rw [hc]; nlinarith
  have harc : arccos c ≤ π / 3 := by
    rw [← arccos_cos (by positivity) (by linarith [Real.pi_pos] : π / 3 ≤ π), cos_pi_div_three]
    exact arccos_le_arccos hc₂
  have h3 : arccos (c / 3) = 3 * arccos c := by
    have : cos (3 * arccos c) = c / 3 := by
      rw [cos_three_mul, cos_arccos (by linarith) hc₁, hc]
      linear_combination (4 * (√30 / 6) / 36) * h30
    rw [← this, arccos_cos (by positivity [arccos_nonneg c]) (by linarith)]
  refine ⟨0, A, B, M, N, ?_, ⟨5 / 7, 2 / 7, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨3 / 7, 4 / 7, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by rw [hAOM, hMON], by rw [hMON, hNOB], by rw [hNOB, hAOB, h3]; ring⟩,
    ⟨5 / 12, by norm_num, ?_, ?_, ?_⟩⟩
  · rw [IsTriangle, affineIndependent_iff_not_collinear_set,
      collinear_iff_of_mem (p₀ := 0) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r₁, e₁⟩ := hv A (by simp)
    obtain ⟨r₂, e₂⟩ := hv B (by simp)
    have e₁₀ := congrArg (fun p : Plane ↦ p.ofLp 0) e₁
    have e₁₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₁
    have e₂₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₂
    simp only [A, B, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul] at e₁₀ e₁₁ e₂₁
    have hr₁ : r₁ ≠ 0 := by rintro rfl; norm_num at e₁₀
    have hv₁ : v.ofLp 1 = 0 := (mul_eq_zero.1 e₁₁.symm).resolve_left hr₁
    rw [hv₁, mul_zero] at e₂₁
    have : 0 < √5 := by positivity
    linarith
  · ext i
    fin_cases i <;> simp [A, B, M] <;> ring
  · ext i
    fin_cases i <;> simp [A, B, N] <;> ring
  · simp [A, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  · simp [M, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    linear_combination 7 * h5 / 72
  · simp [N, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    linear_combination 7 * h5 / 36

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

namespace Alt.Trigonometry

/-- 設定のもとで，辺 AB 上の M, N は AM→ = s AB→，AN→ = 2s AB→（0 < s < 1/2）と表せる
（(1) より M は AN の中点。M = A なら OM→·OB→ = OA→·OB→，N = B なら ∠AOB = 3∠NOB = 0 と
なって矛盾）。 -/
theorem exists_param {O A B M N : Plane} (h : Setting O A B M N) :
    ∃ s : ℝ, M = A + s • (B - A) ∧ N = A + (2 * s) • (B - A) ∧ 0 < s ∧ 2 * s < 1 := by
  have hmid := part1 h
  obtain ⟨hT, hM, hN, ⟨-, -, h₃⟩, k, hk, ha, hm, -⟩ := h
  have hli := linearIndependent_of_isTriangle hT
  have hB0 : B ≠ O := by simpa [sub_eq_zero] using hli.ne_zero 1
  have hAB : B - A ≠ 0 := by
    intro h0
    obtain rfl := sub_eq_zero.1 h0
    have := LinearIndependent.pair_iff.1 hli 1 (-1) (by module)
    exact one_ne_zero this.1
  obtain ⟨x, s, -, hs, hxs, rfl⟩ := hM
  obtain rfl : x = 1 - s := by linarith
  obtain ⟨y, t, hy, -, hyt, rfl⟩ := hN
  obtain rfl : y = 1 - t := by linarith
  obtain rfl : t = 2 * s := by
    have : (s - t / 2) • (B - A) = 0 := by linear_combination (norm := module) hmid
    rcases smul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hAB
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hm
    exact hk (by linarith)
  have hs1 : 2 * s ≠ 1 := by
    intro h1
    rw [h1, sub_self, zero_smul, one_smul, zero_add, angle_self_of_ne hB0] at h₃
    have hcol := collinear_of_angle_eq_zero (by linarith : ∠ A O B = 0)
    rw [IsTriangle, affineIndependent_iff_not_collinear_set] at hT
    exact hT (by rwa [Set.insert_comm])
  exact ⟨s, by module, by module, lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne (by linarith) hs1⟩

/-- OM→ ⊥ AB→：(1) より M は AN の中点で ∠AOM = ∠MON なので OA = ON，よって OM→ ⊥ AN→。 -/
theorem inner_eq_zero {O A B M N : Plane} {s : ℝ} (hT : IsTriangle O A B)
    (hM : M = A + s • (B - A)) (hN : N = A + (2 * s) • (B - A)) (hs : s ≠ 0)
    (h₁ : ∠ A O M = ∠ M O N) : inner ℝ (M - O) (B - A) = 0 := by
  have hli := linearIndependent_of_isTriangle hT
  have hN' : N - O = (A - O) + (2 * s) • ((B - O) - (A - O)) := by rw [hN]; module
  have hli' : LinearIndependent ℝ ![A - O, N - O] := by
    rw [hN']
    exact linearIndependent_add_smul hli hs
  have hmid : M - O = (1 / 2 : ℝ) • (A - O) + (1 / 2 : ℝ) • (N - O) := by rw [hM, hN]; module
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at h₁
  have hna := norm_eq_of_angle_eq hli' hmid h₁
  rw [show N - O = (A - O) + (2 * s) • (B - A) by rw [hN]; module] at hna
  have := inner_eq_zero_of_norm_eq hs hna
  rwa [show (A - O) + s • (B - A) = M - O by rw [hM]; module] at this

/-- O, A, B が三角形の3頂点で，M が辺 AB 上の B 以外の点（AM→ = s AB→，s < 1）ならば
O, M, B は一直線上にない。 -/
theorem not_collinear {O A B M : Plane} {s : ℝ} (hT : IsTriangle O A B)
    (hM : M = A + s • (B - A)) (hs : s < 1) : ¬Collinear ℝ {O, M, B} := by
  have hli := linearIndependent_of_isTriangle hT
  rw [collinear_iff_of_mem (p₀ := O) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r₁, e₁⟩ := hv M (by simp)
  obtain ⟨r₂, e₂⟩ := hv B (by simp)
  rw [vadd_eq_add] at e₁ e₂
  have := LinearIndependent.pair_iff.1 hli (r₂ * (1 - s)) (r₂ * s - r₁)
    (by linear_combination (norm := module) r₂ • e₁ - r₂ • hM - r₁ • e₂)
  have hr₂ : r₂ = 0 := (mul_eq_zero.1 this.1).resolve_right (by linarith)
  rw [hr₂, zero_smul, zero_add] at e₂
  exact hli.ne_zero 1 (by simp [e₂])

/-- 直角三角形 OMB，OMN（∠OMB = ∠OMN = 90°）で c = cos∠MOB，d = cos∠MON = cos∠NOB と
おくと |OM| = c|OB| = d|ON|。これと OM→·OB→ = c|OM||OB| = 2k，ON→·OB→ = d|ON||OB| = 3k
（k ≠ 0）から c = 2/3（|OB|²c = 3k，|OB|²c² = 2k）。 -/
theorem cos_eq_two_thirds {m b n c d k : ℝ} (hk : k ≠ 0) (hm : c * b = m) (hn : d * n = m)
    (h₂ : c * (m * b) = 2 * k) (h₃ : d * (n * b) = 3 * k) : c = 2 / 3 := by
  have e₃ : b ^ 2 * c = 3 * k := by linear_combination h₃ - b * hn + b * hm
  have : k * (3 * c - 2) = 0 := by linear_combination (-c) * e₃ + h₂ + c * b * hm
  linarith [(mul_eq_zero.1 this).resolve_left hk]

/-- 三角形 OMB で ON は ∠MOB の二等分線なので MN : NB = OM : OB = 2 : 3。
MN = s|AB→|，NB = (1 - 2s)|AB→| から s = 2/7。 -/
theorem eq_two_sevenths_of_dist {s l b m : ℝ} (hl : l ≠ 0) (hb : b ≠ 0) (hm : 2 / 3 * b = m)
    (h : s * l * b = (1 - 2 * s) * l * m) : s = 2 / 7 := by
  rw [← hm] at h
  have : l * b * (7 * s - 2) = 0 := by linear_combination 3 * h
  linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero hl hb)]

/-- (2) 別解（三角比）：ON→ = (3/7) OA→ + (4/7) OB→。 -/
theorem part2 {O A B M N : Plane} (h : Setting O A B M N) :
    N - O = (3 / 7 : ℝ) • (A - O) + (4 / 7 : ℝ) • (B - O) := by
  obtain ⟨s, hM, hN, hs0, hs1⟩ := exists_param h
  obtain ⟨hT, -, hNs, ⟨h₁, h₂, -⟩, k, hk, -, hm, hn⟩ := h
  have hli := linearIndependent_of_isTriangle hT
  have hB0 : B ≠ O := by simpa [sub_eq_zero] using hli.ne_zero 1
  have hAB : B - A ≠ 0 := by
    intro h0
    obtain rfl := sub_eq_zero.1 h0
    have := LinearIndependent.pair_iff.1 hli 1 (-1) (by module)
    exact one_ne_zero this.1
  -- ∠OMB = ∠OMN = 90°。
  have hperp : inner ℝ (B - A) (M - O) = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero hT hM hN hs0.ne' h₁
  have hBMO : ∠ B M O = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub, show B - M = (1 - s) • (B - A) by rw [hM]; module,
      show O - M = -(M - O) by abel, inner_neg_right, inner_smul_left, hperp]
    simp
  have hNMO : ∠ N M O = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub, show N - M = s • (B - A) by rw [hM, hN]; module,
      show O - M = -(M - O) by abel, inner_neg_right, inner_smul_left, hperp]
    simp
  -- |OM| = |OB| cos∠MOB = |ON| cos∠NOB。
  have hc₁ := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two hBMO
  have hc₂ := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two hNMO
  rw [h₂] at hc₂
  -- OM→·OB→ = |OM||OB| cos∠MOB，ON→·OB→ = |ON||OB| cos∠NOB。
  have e₁ : Real.cos (∠ M O B) * (dist O M * dist B O) = inner ℝ (M - O) (B - O) := by
    rw [dist_comm O M, dist_eq_norm, dist_eq_norm]
    exact InnerProductGeometry.cos_angle_mul_norm_mul_norm _ _
  have e₂ : Real.cos (∠ N O B) * (dist N O * dist B O) = inner ℝ (N - O) (B - O) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact InnerProductGeometry.cos_angle_mul_norm_mul_norm _ _
  have hc := cos_eq_two_thirds hk hc₁ hc₂ (e₁.trans hm) (e₂.trans hn)
  rw [hc] at hc₁
  -- 角の二等分線の定理：MN · OB = NB · OM。
  have hsb : Sbtw ℝ M N B := by
    refine ⟨(mem_segment_iff_wbtw.1 hNs).trans_left_right
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [AffineMap.lineMap_apply_module, hM, hN]; module⟩,
      ?_, ?_⟩
    · intro e
      rw [hM, hN] at e
      have : s • (B - A) = 0 := by linear_combination (norm := module) e
      exact hAB ((smul_eq_zero.1 this).resolve_left hs0.ne')
    · intro e
      rw [hN] at e
      have : (1 - 2 * s) • (B - A) = 0 := by linear_combination (norm := module) -e
      exact hAB ((smul_eq_zero.1 this).resolve_left (by linarith))
  have hbis := NyushiMath.dist_mul_dist_eq_of_angle_eq_angle
    (not_collinear hT hM (by linarith)) hsb h₂
  have hMN : dist M N = s * ‖B - A‖ := by
    rw [dist_eq_norm, show M - N = (-s) • (B - A) by rw [hM, hN]; module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hs0]
  have hNB : dist N B = (1 - 2 * s) * ‖B - A‖ := by
    rw [dist_eq_norm, show N - B = (-(1 - 2 * s)) • (B - A) by rw [hN]; module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  rw [hMN, hNB, dist_comm O B] at hbis
  have hs := eq_two_sevenths_of_dist (norm_ne_zero_iff.2 hAB) (dist_ne_zero.2 hB0) hc₁ hbis
  rw [hN, hs]
  module

end Alt.Trigonometry

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem03
