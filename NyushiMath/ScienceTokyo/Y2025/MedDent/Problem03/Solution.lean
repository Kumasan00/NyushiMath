module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/MedDent/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.MedDent.Problem03

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 曲線 C₁: y = a^x の式。 -/
noncomputable def f₁ (a x : ℝ) : ℝ := a ^ x

/-- 曲線 C₂: y = log_a x の式。 -/
noncomputable def f₂ (a x : ℝ) : ℝ := logb a x

/-- 曲線 C₁: y = a^x。 -/
def C₁ (a : ℝ) : Set Plane := {P | P 1 = f₁ a (P 0)}

/-- 曲線 C₂: y = log_a x（定義域は x > 0）。 -/
def C₂ (a : ℝ) : Set Plane := {Q | 0 < Q 0 ∧ Q 1 = f₂ a (Q 0)}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (f : ℝ → ℝ) (t : ℝ) : Set Plane :=
  {X | X 1 = deriv f t * (X 0 - t) + f t}

/-- 原点 O を通る傾き k の直線 y = kx。 -/
def lineO (k : ℝ) : Set Plane := {X | X 1 = k * X 0}

/-- △ABC が正三角形：3辺の長さが等しく，三角形なので辺の長さは正（このとき3点は相異なり，
同一直線上にない）。 -/
def IsEquilateral (A B C : Plane) : Prop :=
  0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C A

/-- 平面の2点 (x, y), (x', y') が等しいのは x = x' かつ y = y' のとき。 -/
theorem vec_eq_iff (x y x' y' : ℝ) : !₂[x, y] = !₂[x', y'] ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- 直線 y = mx + c が O を通る傾き k の直線 y = kx と一致するのは，k = m かつ c = 0 のとき。 -/
theorem lineO_eq_iff (k m c : ℝ) : lineO k = {X : Plane | X 1 = m * X 0 + c} ↔ k = m ∧ c = 0 := by
  constructor
  · intro h
    have h₀ : !₂[(0 : ℝ), 0] ∈ lineO k := by simp [lineO]
    have h₁ : !₂[(1 : ℝ), k] ∈ lineO k := by simp [lineO]
    rw [h] at h₀ h₁
    simp at h₀ h₁
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    ext X
    simp [lineO]

/-- 曲線 y = f(x) の x = t における接線は y = f'(t) x + (f(t) - f'(t) t)。 -/
theorem tangent_eq (f : ℝ → ℝ) (t : ℝ) :
    tangent f t = {X : Plane | X 1 = deriv f t * X 0 + (f t - deriv f t * t)} := by
  ext X
  simp only [tangent, Set.mem_ofPred_eq]
  ring_nf

/-- O を通る傾き k の直線が x = t における接線であるのは，k = f'(t) かつ f(t) = f'(t) t のとき。 -/
theorem lineO_eq_tangent_iff (f : ℝ → ℝ) (k t : ℝ) :
    lineO k = tangent f t ↔ k = deriv f t ∧ f t = deriv f t * t := by
  rw [tangent_eq, lineO_eq_iff, sub_eq_zero]

/-- C₁: y = a^x の導関数は y' = a^x log a。 -/
theorem deriv_f₁ {a : ℝ} (ha : 1 < a) (t : ℝ) : deriv (f₁ a) t = a ^ t * log a :=
  (hasStrictDerivAt_const_rpow (by linarith) t).hasDerivAt.deriv

/-- O を通る直線が C₁ の x = t における接線であるのは，t = 1/log a のとき。 -/
theorem tangent_f₁_iff {a : ℝ} (ha : 1 < a) (k t : ℝ) :
    lineO k = tangent (f₁ a) t ↔ k = a ^ t * log a ∧ t = 1 / log a := by
  have hL : 0 < log a := log_pos ha
  have hp : 0 < a ^ t := rpow_pos_of_pos (by linarith) t
  rw [lineO_eq_tangent_iff, deriv_f₁ ha, f₁]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    rw [eq_div_iff hL.ne']
    have : a ^ t * (1 - log a * t) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hp.ne'
    linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    rw [h₂]
    field_simp

/-- a^(1/log a) = e。 -/
theorem rpow_inv_log {a : ℝ} (ha : 1 < a) : a ^ (1 / log a) = exp 1 := by
  rw [rpow_def_of_pos (by linarith), mul_one_div_cancel (log_pos ha).ne']

/-- (1) O を通る傾き k の直線が C₁ に接するのは a = e^(k/e) のときであり，
接点の座標は (1/log a, e)。 -/
theorem part1 (a k : ℝ) (ha : 1 < a) :
    ((∃ t, lineO k = tangent (f₁ a) t) ↔ a = exp (k / exp 1)) ∧
      ∀ t, lineO k = tangent (f₁ a) t → !₂[t, f₁ a t] = !₂[1 / log a, exp 1] := by
  have hL : 0 < log a := log_pos ha
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨h₁, rfl⟩ := (tangent_f₁_iff ha k t).1 ht
    rw [rpow_inv_log ha] at h₁
    rw [h₁, mul_div_cancel_left₀ _ (exp_pos 1).ne', exp_log (by linarith)]
  · intro h
    refine ⟨1 / log a, (tangent_f₁_iff ha k _).2 ⟨?_, rfl⟩⟩
    rw [rpow_inv_log ha, h, log_exp]
    field_simp
  · intro t ht
    obtain ⟨-, rfl⟩ := (tangent_f₁_iff ha k t).1 ht
    rw [f₁, rpow_inv_log ha]

/-- C₂: y = log_a x の導関数は y' = 1/(x log a)。 -/
theorem deriv_f₂ (a t : ℝ) : deriv (f₂ a) t = t⁻¹ / log a := by
  have : f₂ a = fun x ↦ log x / log a := rfl
  rw [this, deriv_div_const, Real.deriv_log]

/-- (2) O を通る直線が C₂ に接するのは，接点の座標が (e, 1/log a) のときである。 -/
theorem part2 (a t : ℝ) (ha : 1 < a) (ht : 0 < t) :
    (∃ m, lineO m = tangent (f₂ a) t) ↔
      !₂[t, f₂ a t] = !₂[exp 1, 1 / log a] := by
  have hL : 0 < log a := log_pos ha
  simp only [lineO_eq_tangent_iff, deriv_f₂, exists_eq_left, vec_eq_iff, f₂, logb]
  rw [div_mul_eq_mul_div, inv_mul_cancel₀ ht.ne', div_left_inj₀ hL.ne']
  constructor
  · intro h
    refine ⟨?_, h⟩
    rw [← exp_log ht, h]
  · exact fun h ↦ h.2

/-- 2点間の距離の2乗は座標の差の2乗和。 -/
theorem dist_sq (A B : Plane) : dist A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- △OPQ が正三角形であることを座標で表すと，OP² > 0，OP² = PQ² = QO²。 -/
theorem isEquilateral_O_iff (P Q : Plane) :
    IsEquilateral O P Q ↔ 0 < P 0 ^ 2 + P 1 ^ 2 ∧
      P 0 ^ 2 + P 1 ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 ∧
      (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 = Q 0 ^ 2 + Q 1 ^ 2 := by
  have hO (X : Plane) : dist O X ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by simp [dist_sq, O]
  have hO' (X : Plane) : dist X O ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by simp [dist_sq, O]
  rw [IsEquilateral, ← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    ← hO, ← hO', ← dist_sq]
  have hpos : 0 < dist O P ↔ 0 < dist O P ^ 2 :=
    ⟨fun h ↦ pow_pos h 2, fun h ↦ lt_of_le_of_ne dist_nonneg fun h' ↦ by simp [← h'] at h⟩
  rw [hpos]

/-- Q が C₂ 上にあるのは Q の x 座標が a^(Q の y 座標) のとき（C₂ は C₁ を y = x で折り返したもの）。 -/
theorem mem_C₂_iff {a : ℝ} (ha : 1 < a) (Q : Plane) : Q ∈ C₂ a ↔ Q 0 = a ^ Q 1 := by
  simp only [C₂, f₂, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₀, h₁⟩
    rw [h₁, rpow_logb (by linarith) ha.ne' h₀]
  · intro h
    rw [h]
    exact ⟨rpow_pos_of_pos (by linarith) _, (logb_rpow (by linarith) ha.ne').symm⟩

/-- OP > 0，PQ = QO ならば OP·OQ = OP²/2 > 0，すなわち ∠POQ は鋭角（P = (p, u)，Q = (v, s)）。 -/
theorem inner_pos {p u v s : ℝ} (h₀ : 0 < p ^ 2 + u ^ 2)
    (h : (p - v) ^ 2 + (u - s) ^ 2 = v ^ 2 + s ^ 2) : 0 < p * v + u * s := by
  have : p * v + u * s = (p ^ 2 + u ^ 2) / 2 := by linear_combination -h / 2
  rw [this]
  positivity

/-- [1] P(p, a^p) で p ≥ 0，Q(a^s, s) で s ≥ 0 のとき，OP，OQ はそれぞれ p, s について単調増加
だから，OP = OQ ならば p = s（P と Q は y = x に関して対称）。 -/
theorem eq_of_nonneg {a : ℝ} (ha : 1 < a) {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (h : p ^ 2 + (a ^ p) ^ 2 = (a ^ s) ^ 2 + s ^ 2) : p = s := by
  rcases lt_trichotomy p s with hps | hps | hps
  · have h₁ : a ^ p < a ^ s := rpow_lt_rpow_of_exponent_lt ha hps
    have h₂ : 0 < a ^ p := rpow_pos_of_pos (by linarith) p
    nlinarith
  · exact hps
  · have h₁ : a ^ s < a ^ p := rpow_lt_rpow_of_exponent_lt ha hps
    have h₂ : 0 < a ^ s := rpow_pos_of_pos (by linarith) s
    nlinarith

/-- [2] p ≤ 0，s ≤ 0 のとき，P は第2象限，Q は第4象限にあり OP·OQ ≤ 0（∠POQ ≥ 90°）。 -/
theorem inner_nonpos_of_nonpos {a : ℝ} (ha : 1 < a) {p s : ℝ} (hp : p ≤ 0) (hs : s ≤ 0) :
    p * a ^ s + a ^ p * s ≤ 0 := by
  have h₁ : 0 < a ^ s := rpow_pos_of_pos (by linarith) s
  have h₂ : 0 < a ^ p := rpow_pos_of_pos (by linarith) p
  nlinarith

/-- [3] p ≥ 0，s ≤ 0 で OP = OQ のとき，P の y 座標は 1 以上，Q の x 座標は 1 以下で，
OP·OQ ≤ 0（∠POQ ≥ 90°）。 -/
theorem inner_nonpos_of_nonneg_of_nonpos {a : ℝ} (ha : 1 < a) {p s : ℝ} (hp : 0 ≤ p) (hs : s ≤ 0)
    (h : p ^ 2 + (a ^ p) ^ 2 = (a ^ s) ^ 2 + s ^ 2) : p * a ^ s + a ^ p * s ≤ 0 := by
  have h₁ : 0 < a ^ s := rpow_pos_of_pos (by linarith) s
  have h₂ : 1 ≤ a ^ p := one_le_rpow ha.le hp
  have h₃ : a ^ s ≤ 1 := rpow_le_one_of_one_le_of_nonpos ha.le hs
  have h₄ : p ≤ -s := by nlinarith
  nlinarith

/-- △OPQ（P(p, a^p) ∈ C₁，Q(a^s, s) ∈ C₂）が正三角形ならば p = s，すなわち P と Q は
y = x に関して対称。 -/
theorem eq_of_isEquilateral {a : ℝ} (ha : 1 < a) {p s : ℝ}
    (h : IsEquilateral O !₂[p, a ^ p] !₂[a ^ s, s]) : p = s := by
  rw [isEquilateral_O_iff] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨h₀, h₁, h₂⟩ := h
  have hpos := inner_pos h₀ h₂
  have h' : p ^ 2 + (a ^ p) ^ 2 = (a ^ s) ^ 2 + s ^ 2 := h₁.trans h₂
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 s with hs | hs
  · exact eq_of_nonneg ha hp hs h'
  · linarith [inner_nonpos_of_nonneg_of_nonpos ha hp hs h']
  · linarith [inner_nonpos_of_nonneg_of_nonpos ha hs hp (by linarith)]
  · linarith [inner_nonpos_of_nonpos ha hp hs]

/-- P(p, a^p) と Q(a^p, p) について，△OPQ が正三角形となるのは a^p = (2 ∓ √3)p のとき。 -/
theorem isEquilateral_symm_iff {a : ℝ} (ha : 1 < a) (p : ℝ) :
    IsEquilateral O !₂[p, a ^ p] !₂[a ^ p, p] ↔
      a ^ p = (2 - √3) * p ∨ a ^ p = (2 + √3) * p := by
  have hu : 0 < a ^ p := rpow_pos_of_pos (by linarith) p
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [isEquilateral_O_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have key : p ^ 2 + (a ^ p) ^ 2 = (p - a ^ p) ^ 2 + (a ^ p - p) ^ 2 ↔
      (a ^ p - (2 - √3) * p) * (a ^ p - (2 + √3) * p) = 0 := by
    constructor <;> intro h <;> linear_combination (-1 : ℝ) * h - p ^ 2 * h3
  constructor
  · rintro ⟨-, h, -⟩
    exact (mul_eq_zero.1 (key.1 h)).imp sub_eq_zero.1 sub_eq_zero.1
  · intro h
    have h₁ := key.2 (mul_eq_zero.2 (h.imp sub_eq_zero.2 sub_eq_zero.2))
    exact ⟨by positivity, h₁, by linarith⟩

/-- 条件を満たす (P, Q) は，C₁ と直線 y = (2 ∓ √3)x の共有点 P(p, a^p) と，それを y = x に関して
折り返した Q(a^p, p) の組。 -/
theorem set_eq_image {a : ℝ} (ha : 1 < a) :
    {PQ : Plane × Plane | PQ.1 ∈ C₁ a ∧ PQ.2 ∈ C₂ a ∧ IsEquilateral O PQ.1 PQ.2} =
      (fun p ↦ (!₂[p, a ^ p], !₂[a ^ p, p])) ''
        ({p | a ^ p = (2 - √3) * p} ∪ {p | a ^ p = (2 + √3) * p}) := by
  ext ⟨P, Q⟩
  simp only [C₁, f₁, Set.mem_ofPred_eq, Set.mem_image, Set.mem_union, mem_C₂_iff ha,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hP, hQ, hE⟩
    have hP' : P = !₂[P 0, a ^ P 0] := by
      ext i; fin_cases i <;> simp [hP]
    have hQ' : Q = !₂[a ^ Q 1, Q 1] := by
      ext i; fin_cases i <;> simp [hQ]
    rw [hP', hQ'] at hE
    have hps := eq_of_isEquilateral ha hE
    rw [← hps] at hQ' hE
    exact ⟨P 0, (isEquilateral_symm_iff ha _).1 hE, hP'.symm, hQ'.symm⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    refine ⟨by simp, by simp, (isEquilateral_symm_iff ha p).2 hp⟩

/-- e^x ≥ ex（等号は x = 1 のときに限る）。 -/
theorem exp_one_mul_lt_exp {x : ℝ} (hx : x ≠ 1) : exp 1 * x < exp x := by
  have h := add_one_lt_exp (sub_ne_zero.2 hx)
  have : exp x = exp 1 * exp (x - 1) := by rw [← exp_add]; ring_nf
  rw [this]
  exact mul_lt_mul_of_pos_left (by linarith) (exp_pos 1)

/-- 0 < c < e のとき，e^x = cx の実数解はない。 -/
theorem exp_eq_mul_empty {c : ℝ} (hc₀ : 0 < c) (hc : c < exp 1) : {x | exp x = c * x} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  rcases le_or_gt x 0 with hx | hx
  · nlinarith [exp_pos x]
  · rcases eq_or_ne x 1 with rfl | hx₁
    · linarith
    · have := exp_one_mul_lt_exp hx₁
      nlinarith

/-- e^x = ex の実数解は x = 1 のみ。 -/
theorem exp_eq_mul_exp_one : {x | exp x = exp 1 * x} = {1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    linarith [exp_one_mul_lt_exp hx]
  · rintro rfl
    simp

/-- c > e のとき，e^x = cx の実数解はちょうど2つ（g(x) = e^x - cx は x ≤ log c で減少，
x ≥ log c で増加し，g(log c) < 0）。 -/
theorem exp_eq_mul_pair {c : ℝ} (hc : exp 1 < c) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ {x | exp x = c * x} = {x₁, x₂} := by
  have hc₀ : 0 < c := (exp_pos 1).trans hc
  set m := log c
  have hm : 1 < m := (lt_log_iff_exp_lt hc₀).2 hc
  set g : ℝ → ℝ := fun x ↦ exp x - c * x with hg
  have hd (x : ℝ) : HasDerivAt g (exp x - c) x := by
    have := (hasDerivAt_exp x).sub ((hasDerivAt_id x).const_mul c)
    convert this using 1
    · rfl
    · ring
  have hcont : Continuous g := by fun_prop
  have hgm : g m < 0 := by
    simp only [hg, m, exp_log hc₀]
    nlinarith
  have hanti : StrictAntiOn g (Set.Iic m) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic m) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Iic] at hx
    rw [(hd x).deriv, sub_neg, ← exp_log hc₀]
    exact exp_lt_exp.2 hx
  have hmono : StrictMonoOn g (Set.Ici m) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici m) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv, sub_pos, ← exp_log hc₀]
    exact exp_lt_exp.2 hx
  obtain ⟨x₁, hx₁, hgx₁⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ m)
    hcont.continuousOn ⟨hgm.le, by simp [hg]⟩
  have h2c : m ≤ 2 * c := by linarith [log_le_sub_one_of_pos hc₀]
  have hg2c : 0 ≤ g (2 * c) := by
    simp only [hg]
    nlinarith [quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * c)]
  obtain ⟨x₂, hx₂, hgx₂⟩ := intermediate_value_Icc h2c hcont.continuousOn ⟨hgm.le, hg2c⟩
  have hmem (x : ℝ) : exp x = c * x ↔ g x = 0 := by simp [hg, sub_eq_zero]
  refine ⟨x₁, x₂, ?_, ?_⟩
  · rintro rfl
    have : x₁ = m := le_antisymm hx₁.2 hx₂.1
    rw [this] at hgx₁
    linarith
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hmem]
    constructor
    · intro hx
      rcases le_total x m with hxm | hxm
      · exact Or.inl (hanti.injOn hxm hx₁.2 (hx.trans hgx₁.symm))
      · exact Or.inr (hmono.injOn hxm hx₂.1 (hx.trans hgx₂.symm))
    · rintro (rfl | rfl)
      · exact hgx₁
      · exact hgx₂

/-- e^x = cx（c > 0）の実数解の個数は，c > e のとき 2，c = e のとき 1，c < e のとき 0。 -/
theorem encard_exp_eq_mul {c : ℝ} (hc : 0 < c) :
    {x | exp x = c * x}.encard = if exp 1 < c then 2 else if c = exp 1 then 1 else 0 := by
  split_ifs with h₁ h₂
  · obtain ⟨x₁, x₂, hne, h⟩ := exp_eq_mul_pair h₁
    rw [h, Set.encard_pair hne]
  · rw [h₂, exp_eq_mul_exp_one, Set.encard_singleton]
  · rw [exp_eq_mul_empty hc (lt_of_le_of_ne (not_lt.1 h₁) h₂), Set.encard_empty]

/-- C₁ と直線 y = kx（k > 0）の共有点の個数は，a < e^(k/e) のとき 2，a = e^(k/e) のとき 1
（(1) の接する場合），a > e^(k/e) のとき 0。 -/
theorem encard_rpow_eq_mul {a k : ℝ} (ha : 1 < a) (hk : 0 < k) :
    {p | a ^ p = k * p}.encard =
      if a < exp (k / exp 1) then 2 else if a = exp (k / exp 1) then 1 else 0 := by
  have hL : 0 < log a := log_pos ha
  have he : 0 < exp 1 := exp_pos 1
  have hset : {p | a ^ p = k * p} = (fun p ↦ log a * p) ⁻¹' {x | exp x = k / log a * x} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, rpow_def_of_pos (by linarith : 0 < a)]
    rw [show k / log a * (log a * p) = k * p by field_simp]
  have hinj : Function.Injective fun p ↦ log a * p := mul_right_injective₀ hL.ne'
  have hrange : {x | exp x = k / log a * x} ⊆ Set.range fun p ↦ log a * p :=
    fun x _ ↦ ⟨x / log a, mul_div_cancel₀ x hL.ne'⟩
  rw [hset, Set.encard_preimage_of_injective_subset_range hinj hrange,
    encard_exp_eq_mul (div_pos hk hL)]
  have ha' : a = exp (log a) := (exp_log (by linarith)).symm
  have h₁ : exp 1 < k / log a ↔ a < exp (k / exp 1) := by
    rw [ha', log_exp, exp_lt_exp, lt_div_iff₀ hL, lt_div_iff₀' he]
  have h₂ : k / log a = exp 1 ↔ a = exp (k / exp 1) := by
    rw [ha', log_exp, exp_eq_exp, div_eq_iff hL.ne', eq_div_iff he.ne']
    constructor <;> intro h <;> linarith
  simp only [h₁, h₂]

/-- (3) △OPQ が正三角形となる P, Q の組の個数は，1 < a < e^((2 - √3)/e) のとき 4，
a = e^((2 - √3)/e) のとき 3，e^((2 - √3)/e) < a < e^((2 + √3)/e) のとき 2，
a = e^((2 + √3)/e) のとき 1，a > e^((2 + √3)/e) のとき 0。 -/
theorem part3 (a : ℝ) (ha : 1 < a) :
    {PQ : Plane × Plane | PQ.1 ∈ C₁ a ∧ PQ.2 ∈ C₂ a ∧ IsEquilateral O PQ.1 PQ.2}.encard =
      if a < exp ((2 - √3) / exp 1) then 4
      else if a = exp ((2 - √3) / exp 1) then 3
      else if a < exp ((2 + √3) / exp 1) then 2
      else if a = exp ((2 + √3) / exp 1) then 1
      else 0 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3₀ : 0 < √3 := by positivity
  have h3₂ : √3 < 2 := by nlinarith
  have hinj : Function.Injective fun p : ℝ ↦ (!₂[p, a ^ p], !₂[a ^ p, p]) := by
    intro p q h
    simpa using congrArg (fun PQ : Plane × Plane ↦ PQ.1 0) h
  have hdisj : Disjoint {p : ℝ | a ^ p = (2 - √3) * p} {p | a ^ p = (2 + √3) * p} := by
    refine Set.disjoint_left.2 fun p h₁ h₂ ↦ ?_
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    have hp : p = 0 := by nlinarith
    rw [hp, rpow_zero] at h₁
    norm_num at h₁
  have hlt : exp ((2 - √3) / exp 1) < exp ((2 + √3) / exp 1) :=
    exp_lt_exp.2 (div_lt_div_of_pos_right (by linarith) (exp_pos 1))
  rw [set_eq_image ha, hinj.encard_image, Set.encard_union_eq hdisj,
    encard_rpow_eq_mul ha (by linarith), encard_rpow_eq_mul ha (by linarith)]
  split_ifs <;> first | rfl | (exfalso; linarith)

end NyushiMath.ScienceTokyo.Y2025.MedDent.Problem03
