module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateHumanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateHumanities.Problem02

open Set

/-- 関数 f(x) = x³ - 3x² + a。 -/
def f (a x : ℝ) : ℝ := x ^ 3 - 3 * x ^ 2 + a

/-- 条件：x についての方程式 f(x) = 0 は異なる3つの実数解を持つ。 -/
def HasThreeRoots (a : ℝ) : Prop := {x : ℝ | f a x = 0}.encard = 3

/-- f(x) = 0 の3つの実数解を p，q，r（p < q < r）とする：解全体が {p, q, r} で，p < q < r。 -/
def IsRoots (a p q r : ℝ) : Prop := p < q ∧ q < r ∧ {x : ℝ | f a x = 0} = {p, q, r}

/-- 曲線 C: y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (a t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv (f a) t * (X.1 - t) + f a t}

/-- 直線 ℓ は C 上の点 P(p, 0) を通り，P 以外の点 S(s, f(s)) で C と接する：ℓ は S における C の
接線で，P を通り，S ≠ P。 -/
def IsTangentThrough (a p s : ℝ) (ℓ : Set (ℝ × ℝ)) : Prop :=
  ℓ = tangent a s ∧ (p, 0) ∈ ℓ ∧ (s, f a s) ≠ (p, 0)

/-- 直線 ℓ の傾きが k：ℓ はある実数 c について直線 y = kx + c。 -/
def HasSlope (ℓ : Set (ℝ × ℝ)) (k : ℝ) : Prop := ∃ c, ℓ = {X | X.2 = k * X.1 + c}

/-- f の導関数は f'(x) = 3x² - 6x。 -/
theorem hasDerivAt_f (a x : ℝ) : HasDerivAt (f a) (3 * x ^ 2 - 6 * x) x := by
  have := ((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 3)).add_const a
  convert this using 1
  · funext y
    simp only [f, Pi.sub_apply]
  · norm_num
    ring

/-- f'(x) = 3x² - 6x。 -/
theorem deriv_f (a x : ℝ) : deriv (f a) x = 3 * x ^ 2 - 6 * x := (hasDerivAt_f a x).deriv

/-- f は連続。 -/
theorem continuous_f (a : ℝ) : Continuous (f a) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_f a x).continuousAt

/-- 増減表：x < 0 で f'(x) = 3x(x - 2) > 0 だから，f は x ≤ 0 で増加。 -/
theorem strictMonoOn_Iic (a : ℝ) : StrictMonoOn (f a) (Iic 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) (continuous_f a).continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  have hx : x < 0 := hx
  rw [deriv_f]
  nlinarith [sq_nonneg x]

/-- 増減表：0 < x < 2 で f'(x) = 3x(x - 2) < 0 だから，f は 0 ≤ x ≤ 2 で減少。 -/
theorem strictAntiOn_Icc (a : ℝ) : StrictAntiOn (f a) (Icc 0 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 2) (continuous_f a).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  obtain ⟨hx0, hx2⟩ := hx
  rw [deriv_f]
  nlinarith [mul_pos hx0 (sub_pos.2 hx2)]

/-- 増減表：x > 2 で f'(x) = 3x(x - 2) > 0 だから，f は x ≥ 2 で増加。 -/
theorem strictMonoOn_Ici (a : ℝ) : StrictMonoOn (f a) (Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) (continuous_f a).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx : 2 < x := hx
  rw [deriv_f]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < x) (sub_pos.2 hx)]

/-- 要素が3個の実数の集合は，小さい順に p < q < r と並べて {p, q, r} と書ける。 -/
theorem exists_lt_lt_of_encard_eq_three {S : Set ℝ} (h : S.encard = 3) :
    ∃ p q r, p < q ∧ q < r ∧ S = {p, q, r} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 h
  rcases hxy.lt_or_gt with hxy | hxy <;> rcases hxz.lt_or_gt with hxz | hxz <;>
    rcases hyz.lt_or_gt with hyz | hyz
  all_goals first
    | (exfalso; linarith)
    | exact ⟨x, y, z, hxy, hyz, rfl⟩
    | (refine ⟨x, z, y, by linarith, by linarith, ?_⟩; ext; simp only [mem_insert_iff,
        mem_singleton_iff]; tauto)
    | (refine ⟨y, x, z, by linarith, by linarith, ?_⟩; ext; simp only [mem_insert_iff,
        mem_singleton_iff]; tauto)
    | (refine ⟨y, z, x, by linarith, by linarith, ?_⟩; ext; simp only [mem_insert_iff,
        mem_singleton_iff]; tauto)
    | (refine ⟨z, x, y, by linarith, by linarith, ?_⟩; ext; simp only [mem_insert_iff,
        mem_singleton_iff]; tauto)
    | (refine ⟨z, y, x, by linarith, by linarith, ?_⟩; ext; simp only [mem_insert_iff,
        mem_singleton_iff]; tauto)

/-- p，q，r は f(x) = 0 の解。 -/
theorem f_eq_zero_of_isRoots {a p q r : ℝ} (h : IsRoots a p q r) :
    f a p = 0 ∧ f a q = 0 ∧ f a r = 0 := by
  have hmem : ∀ x, f a x = 0 ↔ x = p ∨ x = q ∨ x = r := fun x ↦ by
    simpa using Set.ext_iff.1 h.2.2 x
  exact ⟨(hmem p).2 (Or.inl rfl), (hmem q).2 (Or.inr (Or.inl rfl)),
    (hmem r).2 (Or.inr (Or.inr rfl))⟩

/-- f は x ≤ 0，0 ≤ x ≤ 2，x ≥ 2 のそれぞれで単調だから，各区間に解は高々1つで，
p < 0 < q < 2 < r。 -/
theorem lt_of_isRoots {a p q r : ℝ} (h : IsRoots a p q r) : p < 0 ∧ 0 < q ∧ q < 2 ∧ 2 < r := by
  obtain ⟨hp, hq, hr⟩ := f_eq_zero_of_isRoots h
  obtain ⟨hpq, hqr, -⟩ := h
  have hq0 : 0 < q := by
    by_contra! hq0
    exact hpq.ne ((strictMonoOn_Iic a).injOn (show p ≤ 0 by linarith) hq0 (hp.trans hq.symm))
  have hq2 : q < 2 := by
    by_contra! hq2
    exact hqr.ne ((strictMonoOn_Ici a).injOn hq2 (show 2 ≤ r by linarith) (hq.trans hr.symm))
  have hp0 : p < 0 := by
    by_contra! hp0
    exact hpq.ne ((strictAntiOn_Icc a).injOn ⟨hp0, by linarith⟩ ⟨hq0.le, hq2.le⟩
      (hp.trans hq.symm))
  have hr2 : 2 < r := by
    by_contra! hr2
    exact hqr.ne ((strictAntiOn_Icc a).injOn ⟨hq0.le, hq2.le⟩ ⟨by linarith, hr2⟩
      (hq.trans hr.symm))
  exact ⟨hp0, hq0, hq2, hr2⟩

/-- 3つの解が p < 0 < q < 2 にあるから，増減より f(0) = a > 0，f(2) = a - 4 < 0。 -/
theorem mem_Ioo_of_isRoots {a p q r : ℝ} (h : IsRoots a p q r) : a ∈ Ioo 0 4 := by
  obtain ⟨hp, hq, -⟩ := f_eq_zero_of_isRoots h
  obtain ⟨hp0, hq0, hq2, -⟩ := lt_of_isRoots h
  have h0 := (strictMonoOn_Iic a) (show p ≤ 0 from hp0.le) (show (0 : ℝ) ≤ 0 from le_rfl) hp0
  have h2 := (strictAntiOn_Icc a) ⟨hq0.le, hq2.le⟩ ⟨zero_le_two, le_rfl⟩ hq2
  rw [hp] at h0
  rw [hq] at h2
  simp only [f] at h0 h2
  constructor <;> linarith

/-- 0 < a < 4 のとき，f(-1) < 0 < f(0)，f(2) < 0 < f(3) だから，中間値の定理より
(-1, 0)，(0, 2)，(2, 3) に解が1つずつあり，増減より解はそれだけ。 -/
theorem exists_isRoots_of_mem_Ioo {a : ℝ} (ha : a ∈ Ioo 0 4) :
    ∃ p q r, IsRoots a p q r := by
  obtain ⟨ha0, ha4⟩ := ha
  obtain ⟨p, ⟨-, hp0⟩, hp⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0)
    (continuous_f a).continuousOn (show (0 : ℝ) ∈ Ioo (f a (-1)) (f a 0)
      by norm_num [f]; constructor <;> linarith)
  obtain ⟨q, ⟨hq0, hq2⟩, hq⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 2)
    (continuous_f a).continuousOn (show (0 : ℝ) ∈ Ioo (f a 2) (f a 0)
      by norm_num [f]; constructor <;> linarith)
  obtain ⟨r, ⟨hr2, -⟩, hr⟩ := intermediate_value_Ioo (by norm_num : (2 : ℝ) ≤ 3)
    (continuous_f a).continuousOn (show (0 : ℝ) ∈ Ioo (f a 2) (f a 3)
      by norm_num [f]; constructor <;> linarith)
  refine ⟨p, q, r, by linarith, by linarith, ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    rcases le_or_gt x 0 with h0 | h0
    · exact Or.inl ((strictMonoOn_Iic a).injOn h0 hp0.le (hx.trans hp.symm))
    rcases le_or_gt x 2 with h2 | h2
    · exact Or.inr (Or.inl ((strictAntiOn_Icc a).injOn ⟨h0.le, h2⟩ ⟨hq0.le, hq2.le⟩
        (hx.trans hq.symm)))
    · exact Or.inr (Or.inr ((strictMonoOn_Ici a).injOn h2.le hr2.le (hx.trans hr.symm)))
  · rintro (rfl | rfl | rfl) <;> assumption

/-- p < q < r が f(x) = 0 の解の全体ならば，解はちょうど3つ。 -/
theorem hasThreeRoots_of_isRoots {a p q r : ℝ} (h : IsRoots a p q r) : HasThreeRoots a := by
  obtain ⟨hpq, hqr, hS⟩ := h
  rw [HasThreeRoots, hS]
  exact Set.encard_eq_three.2 ⟨p, q, r, hpq.ne, (hpq.trans hqr).ne, hqr.ne, rfl⟩

/-- f(x) = 0 が異なる3つの実数解を持つとき，それらを p < q < r と並べられる。 -/
theorem exists_isRoots {a : ℝ} (h : HasThreeRoots a) : ∃ p q r, IsRoots a p q r :=
  exists_lt_lt_of_encard_eq_three h

/-- C と S における接線の差：f(x) - (f'(s)(x - s) + f(s)) = (x - s)²(x + 2s - 3)。 -/
theorem f_sub_tangent (a s x : ℝ) :
    f a x - (deriv (f a) s * (x - s) + f a s) = (x - s) ^ 2 * (x + 2 * s - 3) := by
  rw [deriv_f]
  unfold f
  ring

/-- p が f(x) = 0 の解で p ≠ 1 のとき，s = (3 - p)/2 とすると，S(s, f(s)) における接線は
P(p, 0) を通り，S ≠ P（f(p) - (f'(s)(p - s) + f(s)) = (p - s)²(p + 2s - 3) = 0）。 -/
theorem isTangentThrough_of_root {a p : ℝ} (hp : f a p = 0) (hp1 : p ≠ 1) :
    IsTangentThrough a p ((3 - p) / 2) (tangent a ((3 - p) / 2)) := by
  refine ⟨rfl, ?_, fun h ↦ hp1 ?_⟩
  · have := f_sub_tangent a ((3 - p) / 2) p
    rw [hp] at this
    change (0 : ℝ) = deriv (f a) ((3 - p) / 2) * (p - (3 - p) / 2) + f a ((3 - p) / 2)
    linear_combination this
  · have := congrArg Prod.fst h
    simp only at this
    linarith

/-- S における接線 y = f'(s)(x - s) + f(s) の傾きは f'(s)。 -/
theorem hasSlope_tangent (a s : ℝ) : HasSlope (tangent a s) (deriv (f a) s) := by
  refine ⟨f a s - deriv (f a) s * s, ?_⟩
  ext X
  simp only [tangent, mem_ofPred_eq]
  constructor <;> intro h <;> rw [h] <;> ring

/-- 最小の解 p について，P(p, 0) を通り P 以外の点 S で C と接する直線 ℓ があり，その傾き k が
定まる。 -/
theorem exists_isTangentThrough {a p q r : ℝ} (_ha : HasThreeRoots a) (h : IsRoots a p q r) :
    ∃ s ℓ k, IsTangentThrough a p s ℓ ∧ HasSlope ℓ k :=
  ⟨_, _, _, isTangentThrough_of_root (f_eq_zero_of_isRoots h).1
    (by linarith [(lt_of_isRoots h).1]), hasSlope_tangent _ _⟩

/-- (1) f(x) = 0 が異なる3つの実数解を持つのは 0 < a < 4 のときである。 -/
theorem part1 (a : ℝ) : HasThreeRoots a ↔ a ∈ Ioo 0 4 := by
  constructor
  · intro h
    obtain ⟨p, q, r, hr⟩ := exists_isRoots h
    exact mem_Ioo_of_isRoots hr
  · intro ha
    obtain ⟨p, q, r, hr⟩ := exists_isRoots_of_mem_Ioo ha
    exact hasThreeRoots_of_isRoots hr

/-- 最小の解 p は -1 < p < 0：p < 0 で，a < 4 より f(-1) = a - 4 < 0 = f(p) だから，
x ≤ 0 での増加より -1 < p。 -/
theorem p_mem_Ioo_of_isRoots {a p q r : ℝ} (h : IsRoots a p q r) : p ∈ Ioo (-1) 0 := by
  have hp := (f_eq_zero_of_isRoots h).1
  have hp0 := (lt_of_isRoots h).1
  have ha4 := (mem_Ioo_of_isRoots h).2
  refine ⟨((strictMonoOn_Iic a).lt_iff_lt (show (-1 : ℝ) ≤ 0 by norm_num) hp0.le).1 ?_, hp0⟩
  rw [hp]
  norm_num [f]
  linarith

/-- -1 < p < 0 のとき，a = -p³ + 3p² とおくと，-p³ + 3p² = p²(3 - p) > 0，
4 - (-p³ + 3p²) = (p - 2)²(p + 1) > 0 より 0 < a < 4。 -/
theorem cubic_mem_Ioo_of_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (-1) 0) : -p ^ 3 + 3 * p ^ 2 ∈ Ioo 0 4 := by
  obtain ⟨hp1, hp0⟩ := hp
  constructor
  · nlinarith [mul_pos (mul_pos (neg_pos.2 hp0) (neg_pos.2 hp0)) (by linarith : (0 : ℝ) < 3 - p)]
  · nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < 2 - p) (by linarith : (0 : ℝ) < 2 - p))
      (by linarith : (0 : ℝ) < p + 1)]

/-- -1 < p < 0 のとき，a = -p³ + 3p² とおくと，p は f(x) = 0 の最小の解。 -/
theorem exists_isRoots_of_p_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (-1) 0) :
    ∃ q r, IsRoots (-p ^ 3 + 3 * p ^ 2) p q r := by
  obtain ⟨p', q, r, h⟩ := exists_isRoots_of_mem_Ioo (cubic_mem_Ioo_of_mem_Ioo hp)
  -- p と p' はどちらも x ≤ 0 の解だから一致する
  have hp' : p' = p := (strictMonoOn_Iic _).injOn (lt_of_isRoots h).1.le hp.2.le
    ((f_eq_zero_of_isRoots h).1.trans (by unfold f; ring))
  exact ⟨q, r, hp' ▸ h⟩

/-- (2) a が (1) の範囲を動くとき，最小の解 p のとりうる値の範囲は -1 < p < 0 である。 -/
theorem part2 (p : ℝ) : (∃ a q r, HasThreeRoots a ∧ IsRoots a p q r) ↔ p ∈ Ioo (-1) 0 := by
  constructor
  · rintro ⟨a, q, r, -, h⟩
    exact p_mem_Ioo_of_isRoots h
  · intro hp
    obtain ⟨q, r, h⟩ := exists_isRoots_of_p_mem_Ioo hp
    exact ⟨_, q, r, hasThreeRoots_of_isRoots h, h⟩

/-- ℓ が S における接線で P を通り，S ≠ P ならば，P は C 上にあるから
(p - s)²(p + 2s - 3) = 0 で，p ≠ s より s = (3 - p)/2。 -/
theorem s_eq {a p s : ℝ} {ℓ : Set (ℝ × ℝ)} (hp : f a p = 0) (h : IsTangentThrough a p s ℓ) :
    s = (3 - p) / 2 := by
  obtain ⟨rfl, hP, hne⟩ := h
  have hps : p ≠ s := by
    rintro rfl
    exact hne (by rw [hp])
  have hP : (0 : ℝ) = deriv (f a) s * (p - s) + f a s := hP
  have h0 : (p - s) ^ 2 * (p + 2 * s - 3) = 0 := by
    rw [← f_sub_tangent, hp, ← hP]
    ring
  have := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 (sub_ne_zero.2 hps))
  linarith

/-- S における接線の傾きは k = f'(s)。 -/
theorem slope_eq {a s k : ℝ} (h : HasSlope (tangent a s) k) : k = deriv (f a) s := by
  obtain ⟨c, hc⟩ := h
  have h0 : ((0 : ℝ), deriv (f a) s * (0 - s) + f a s) ∈ tangent a s := rfl
  have h1 : ((1 : ℝ), deriv (f a) s * (1 - s) + f a s) ∈ tangent a s := rfl
  rw [hc] at h0 h1
  simp only [mem_ofPred_eq] at h0 h1
  linear_combination h0 - h1

/-- (3) の前半：s = (3 - p)/2，k = f'(s) = 3s² - 6s = 3p²/4 - 3p/2 - 9/4。 -/
theorem k_eq_and_s_eq {a p q r s : ℝ} {ℓ : Set (ℝ × ℝ)} {k : ℝ} (h : IsRoots a p q r)
    (hT : IsTangentThrough a p s ℓ) (hk : HasSlope ℓ k) :
    k = 3 / 4 * p ^ 2 - 3 / 2 * p - 9 / 4 ∧ s = (3 - p) / 2 := by
  have hs := s_eq (f_eq_zero_of_isRoots h).1 hT
  obtain ⟨rfl, -, -⟩ := hT
  refine ⟨?_, hs⟩
  rw [slope_eq hk, deriv_f, hs]
  ring

/-- h(p) = 3p²/4 - 3p/2 - 9/4 = 3(p - 1)²/4 - 3 は -1 ≤ p ≤ 0 で減少。 -/
theorem strictAntiOn_k : StrictAntiOn (fun p : ℝ ↦ 3 / 4 * p ^ 2 - 3 / 2 * p - 9 / 4)
    (Icc (-1) 0) := by
  intro x hx y hy hxy
  simp only
  nlinarith [hx.2, hy.2]

/-- (3) k = 3p²/4 - 3p/2 - 9/4，s = (3 - p)/2 であり，a が (1) の範囲を動くとき，k のとりうる
値の範囲は -9/4 < k < 0 である。 -/
theorem part3 :
    (∀ a p q r s ℓ k, HasThreeRoots a → IsRoots a p q r → IsTangentThrough a p s ℓ →
      HasSlope ℓ k → k = 3 / 4 * p ^ 2 - 3 / 2 * p - 9 / 4 ∧ s = (3 - p) / 2) ∧
    ∀ k, (∃ a p q r s ℓ, HasThreeRoots a ∧ IsRoots a p q r ∧ IsTangentThrough a p s ℓ ∧
      HasSlope ℓ k) ↔ k ∈ Ioo (-9 / 4) 0 := by
  refine ⟨fun a p q r s ℓ k _ h hT hk ↦ k_eq_and_s_eq h hT hk, fun k ↦ ⟨?_, ?_⟩⟩
  · -- h(-1) = 0，h(0) = -9/4 で，-1 < p < 0 では h は減少
    rintro ⟨a, p, q, r, s, ℓ, -, h, hT, hk⟩
    rw [(k_eq_and_s_eq h hT hk).1]
    obtain ⟨hp1, hp0⟩ := p_mem_Ioo_of_isRoots h
    have h0 := strictAntiOn_k ⟨hp1.le, hp0.le⟩ ⟨by norm_num, le_rfl⟩ hp0
    have h1 := strictAntiOn_k ⟨le_rfl, by norm_num⟩ ⟨hp1.le, hp0.le⟩ hp1
    norm_num at h0 h1
    constructor <;> linarith
  · -- 中間値の定理より h(p) = k となる -1 < p < 0 がある
    intro hk
    obtain ⟨p, hp, hpk⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
      (by fun_prop : Continuous fun p : ℝ ↦ 3 / 4 * p ^ 2 - 3 / 2 * p - 9 / 4).continuousOn
      (show k ∈ Ioo _ _ by norm_num; exact ⟨by linarith [hk.1], hk.2⟩)
    obtain ⟨q, r, h⟩ := exists_isRoots_of_p_mem_Ioo hp
    have hs := hasSlope_tangent (-p ^ 3 + 3 * p ^ 2) ((3 - p) / 2)
    rw [deriv_f, show 3 * ((3 - p) / 2) ^ 2 - 6 * ((3 - p) / 2) = k by rw [← hpk]; ring] at hs
    exact ⟨_, p, q, r, _, _, hasThreeRoots_of_isRoots h, h,
      isTangentThrough_of_root (f_eq_zero_of_isRoots h).1 (by linarith [hp.2]), hs⟩

end NyushiMath.YNU.Y2025.LateHumanities.Problem02
