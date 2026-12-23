module

public import Mathlib
import NyushiMath.Lib.ArcLength
import NyushiMath.Lib.RegionBetween

/-!
# 浜松医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2025.Medicine.Problem03

open MeasureTheory Real

/-- 関数 f(x) = x^{3/2}（x ≧ 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ (3 / 2 : ℝ)

/-- L(a) = ∫₀ᵃ √(1 + (f'(x))²) dx。f の定義域は x ≧ 0 なので，f' は x ≧ 0 の範囲での導関数
（x = 0 では右側微分係数）。 -/
noncomputable def L (a : ℝ) : ℝ := ∫ x in 0..a, √(1 + derivWithin f (Set.Ici 0) x ^ 2)

/-- 関数 g(x) = ||2 - x| - 1| - 1。 -/
def g (x : ℝ) : ℝ := |(|2 - x| - 1)| - 1

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- y = g(x) のグラフ。 -/
def graphG : Set Plane := {p | p 1 = g (p 0)}

/-- 曲線 y = x^{2/3}（x ≧ 0）。 -/
def curve : Set Plane := {p | 0 ≤ p 0 ∧ p 1 = p 0 ^ (2 / 3 : ℝ)}

/-- y = x^{2/3}（x ≧ 0）と y = g(x) で囲まれた領域：2つの曲線のどちらの上にもない点のうち，
2つの曲線の和集合の補集合で属する連結成分が有界なもの全体の閉包（囲まれた領域は境界を含む）。 -/
def region : Set Plane :=
  closure {p | p ∉ curve ∪ graphG ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ graphG)ᶜ p)}

/-- x ≧ 0 で f'(x) = (3/2)x^{1/2}。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (3 / 2 * x ^ (1 / 2 : ℝ)) x := by
  have h := Real.hasDerivAt_rpow_const (x := x) (p := 3 / 2) (Or.inr (by norm_num))
  norm_num at h ⊢
  exact h

/-- x ≧ 0 で 1 + (f'(x))² = 1 + 9x/4。 -/
theorem one_add_deriv_sq {x : ℝ} (hx : 0 ≤ x) :
    1 + (3 / 2 * x ^ (1 / 2 : ℝ)) ^ 2 = 1 + 9 * x / 4 := by
  rw [← sqrt_eq_rpow, mul_pow, sq_sqrt hx]
  ring

/-- L(a) = ∫₀ᵃ √(1 + ((3/2)x^{1/2})²) dx。 -/
theorem L_eq_integral {a : ℝ} (ha : 0 ≤ a) :
    L a = ∫ x in 0..a, √(1 + (3 / 2 * x ^ (1 / 2 : ℝ)) ^ 2) := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le ha] at hx
  rw [(hasDerivAt_f x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx.1)]

/-- (1) L(a) = (8/27){(1 + 9a/4)^{3/2} - 1}。 -/
theorem part1 (a : ℝ) (ha : 0 < a) :
    L a = 8 / 27 * ((1 + 9 * a / 4) ^ (3 / 2 : ℝ) - 1) := by
  -- √(1 + 9x/4) の原始関数は (8/27)(1 + 9x/4)^{3/2}
  have hF : ∀ x ∈ Set.uIcc 0 a, HasDerivAt (fun x ↦ 8 / 27 * (1 + 9 * x / 4) ^ (3 / 2 : ℝ))
      √(1 + (3 / 2 * x ^ (1 / 2 : ℝ)) ^ 2) x := fun x hx ↦ by
    rw [Set.uIcc_of_le ha.le] at hx
    have h₁ : HasDerivAt (fun x : ℝ ↦ 1 + 9 * x / 4) (9 / 4) x := by
      simpa using (((hasDerivAt_id x).const_mul 9).div_const 4).const_add 1
    convert (h₁.rpow_const (p := 3 / 2) (Or.inr (by norm_num))).const_mul (8 / 27) using 1
    rw [one_add_deriv_sq hx.1, sqrt_eq_rpow]
    norm_num
    ring
  have hc : Continuous fun x : ℝ ↦ √(1 + (3 / 2 * x ^ (1 / 2 : ℝ)) ^ 2) := by
    have := Real.continuous_rpow_const (q := 1 / 2) (by norm_num)
    fun_prop
  rw [L_eq_integral ha.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  norm_num
  ring

/-- x ≦ 1 のとき g(x) = -x。 -/
theorem g_of_le_one {x : ℝ} (hx : x ≤ 1) : g x = -x := by
  rw [g, abs_of_nonneg (by linarith : 0 ≤ 2 - x), abs_of_nonneg (by linarith)]
  ring

/-- 1 ≦ x ≦ 2 のとき g(x) = x - 2。 -/
theorem g_of_mem_Icc_one_two {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ 2) : g x = x - 2 := by
  rw [g, abs_of_nonneg (by linarith : 0 ≤ 2 - x), abs_of_nonpos (by linarith)]
  ring

/-- 2 ≦ x ≦ 3 のとき g(x) = -x + 2。 -/
theorem g_of_mem_Icc_two_three {x : ℝ} (h₁ : 2 ≤ x) (h₂ : x ≤ 3) : g x = -x + 2 := by
  rw [g, abs_of_nonpos (by linarith : 2 - x ≤ 0), abs_of_nonpos (by linarith)]
  ring

/-- x ≧ 3 のとき g(x) = x - 4。 -/
theorem g_of_three_le {x : ℝ} (hx : 3 ≤ x) : g x = x - 4 := by
  rw [g, abs_of_nonpos (by linarith : 2 - x ≤ 0), abs_of_nonneg (by linarith)]
  ring

/-- 点 (a, c) と点 (b, d) を結ぶ傾き m の線分は，直線 y - c = m(x - a) の a ≦ x ≦ b の部分。 -/
theorem mem_segment_iff {a b c d m : ℝ} (hab : a < b) (hd : d - c = m * (b - a)) (p : Plane) :
    p ∈ segment ℝ (!₂[a, c] : Plane) !₂[b, d] ↔
      p 0 ∈ Set.Icc a b ∧ p 1 - c = m * (p 0 - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [hd]
    ring
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    refine ⟨(p 0 - a) / (b - a), ⟨div_nonneg (by linarith) hba.le,
      (div_le_one hba).2 (by linarith)⟩, ?_⟩
    ext i
    fin_cases i
    · simp [div_mul_cancel₀ _ hba.ne']
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hd, mul_left_comm, div_mul_cancel₀ _ hba.ne']
      linarith

/-- (2) y = g(x) のグラフは，点 (1, -1)，(2, 0)，(3, -1) をこの順に線分でつなぎ，(1, -1) から
傾き -1 の半直線を左へ，(3, -1) から傾き 1 の半直線を右へ延ばした折れ線。 -/
theorem part2 :
    graphG = {p : Plane | p 0 ≤ 1 ∧ p 1 - (-1) = -1 * (p 0 - 1)} ∪
      segment ℝ !₂[1, -1] !₂[2, 0] ∪ segment ℝ !₂[2, 0] !₂[3, -1] ∪
      {p : Plane | 3 ≤ p 0 ∧ p 1 - (-1) = 1 * (p 0 - 3)} := by
  ext p
  simp only [Set.mem_union, mem_segment_iff (a := 1) (b := 2) (c := -1) (d := 0) (m := 1)
      (by norm_num) (by norm_num),
    mem_segment_iff (a := 2) (b := 3) (c := 0) (d := -1) (m := -1)
      (by norm_num) (by norm_num),
    graphG, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro h
    rcases le_total (p 0) 1 with h₁ | h₁
    · rw [g_of_le_one h₁] at h
      exact Or.inl (Or.inl (Or.inl ⟨h₁, by linarith⟩))
    rcases le_total (p 0) 2 with h₂ | h₂
    · rw [g_of_mem_Icc_one_two h₁ h₂] at h
      exact Or.inl (Or.inl (Or.inr ⟨⟨h₁, h₂⟩, by linarith⟩))
    rcases le_total (p 0) 3 with h₃ | h₃
    · rw [g_of_mem_Icc_two_three h₂ h₃] at h
      exact Or.inl (Or.inr ⟨⟨h₂, h₃⟩, by linarith⟩)
    · rw [g_of_three_le h₃] at h
      exact Or.inr ⟨h₃, by linarith⟩
  · rintro (((⟨h₁, h⟩ | ⟨⟨h₁, h₂⟩, h⟩) | ⟨⟨h₂, h₃⟩, h⟩) | ⟨h₃, h⟩)
    · rw [g_of_le_one h₁]; linarith
    · rw [g_of_mem_Icc_one_two h₁ h₂]; linarith
    · rw [g_of_mem_Icc_two_three h₂ h₃]; linarith
    · rw [g_of_three_le h₃]; linarith

/-- g は連続。 -/
theorem continuous_g : Continuous g := by
  unfold g
  fun_prop

/-- x^{2/3} は連続。 -/
theorem continuous_rpow_two_thirds : Continuous fun x : ℝ ↦ x ^ (2 / 3 : ℝ) :=
  Real.continuous_rpow_const (by norm_num)

/-- x ≧ 0 のとき (x^{2/3})³ = x²。 -/
theorem rpow_two_thirds_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
  rw [← rpow_mul_natCast hx, ← rpow_natCast x 2]
  norm_num

/-- 8^{2/3} = 4。 -/
theorem eight_rpow : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
  have h := rpow_two_thirds_pow (x := 8) (by norm_num)
  exact (pow_left_inj₀ (by positivity) (by norm_num) three_ne_zero).1 (h.trans (by norm_num))

/-- 0 < x < 8 で g(x) < x^{2/3}：0 < x ≦ 4 では g(x) ≦ 0，4 ≦ x < 8 では g(x) = x - 4 で，
(x - 4)³ - x² = (x - 8)(x² - 5x + 8) < 0。 -/
theorem g_lt_rpow {x : ℝ} (h₀ : 0 < x) (h₈ : x < 8) : g x < x ^ (2 / 3 : ℝ) := by
  have hpos : 0 < x ^ (2 / 3 : ℝ) := rpow_pos_of_pos h₀ _
  rcases le_total x 1 with h₁ | h₁
  · rw [g_of_le_one h₁]; linarith
  rcases le_total x 2 with h₂ | h₂
  · rw [g_of_mem_Icc_one_two h₁ h₂]; linarith
  rcases le_total x 3 with h₃ | h₃
  · rw [g_of_mem_Icc_two_three h₂ h₃]; linarith
  rw [g_of_three_le h₃]
  refine lt_of_pow_lt_pow_left₀ 3 hpos.le ?_
  rw [rpow_two_thirds_pow h₀.le]
  have : (x - 8) * (x ^ 2 - 5 * x + 8) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (by nlinarith [sq_nonneg (x - 5 / 2)])
  linarith

/-- x > 8 で x^{2/3} < g(x) = x - 4：(x - 4)³ - x² = (x - 8)(x² - 5x + 8) > 0。 -/
theorem rpow_lt_g {x : ℝ} (h₈ : 8 < x) : x ^ (2 / 3 : ℝ) < g x := by
  rw [g_of_three_le (by linarith)]
  refine lt_of_pow_lt_pow_left₀ 3 (by linarith) ?_
  rw [rpow_two_thirds_pow (by linarith)]
  have : 0 < (x - 8) * (x ^ 2 - 5 * x + 8) :=
    mul_pos (by linarith) (by nlinarith [sq_nonneg (x - 5 / 2)])
  linarith

/-- 2曲線は x = 0，x = 8 で交わる。 -/
theorem g_eq_rpow_zero_eight :
    g 0 = (0 : ℝ) ^ (2 / 3 : ℝ) ∧ g 8 = (8 : ℝ) ^ (2 / 3 : ℝ) := by
  rw [g_of_le_one (by norm_num), g_of_three_le (by norm_num), eight_rpow,
    zero_rpow (by norm_num)]
  norm_num

/-- 囲まれた領域は 0 ≦ x ≦ 8，g(x) ≦ y ≦ x^{2/3} の部分。 -/
theorem preimage_region :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region =
      {p | p.1 ∈ Set.Icc 0 8 ∧ p.2 ∈ Set.Icc (g p.1) (p.1 ^ (2 / 3 : ℝ))} := by
  rw [region, NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  set S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' (curve ∪ graphG)
  have hS (q : ℝ × ℝ) : q ∈ S ↔ (0 ≤ q.1 ∧ q.2 = q.1 ^ (2 / 3 : ℝ)) ∨ q.2 = g q.1 := by
    simp [S, curve, graphG]
  refine NyushiMath.closure_enclosed_eq_between_of_graphs (u := g)
    (v := fun x ↦ x ^ (2 / 3 : ℝ)) continuous_g.continuousOn
    continuous_rpow_two_thirds.continuousOn (by norm_num) (fun x hx ↦ g_lt_rpow hx.1 hx.2)
    g_eq_rpow_zero_eight.1 g_eq_rpow_zero_eight.2
    (fun q hq ↦ ((hS q).1 hq).symm.imp_right And.right)
    (fun x _ ↦ (hS _).2 (Or.inr rfl)) (fun x hx ↦ (hS _).2 (Or.inl ⟨hx.1, rfl⟩)) ?_
  rintro ⟨x, y⟩ hp hx
  rw [hS, not_or] at hp
  dsimp only at hp hx
  rcases lt_or_ge x 0 with h₀ | h₀
  · -- x < 0 では縦線上に y = g(x) の点しかないので，真上か真下へ遠くへ行ける
    have hq : ∀ q ∈ S, q.1 = x → q.2 = g x := fun q hq h ↦ by
      rcases (hS q).1 hq with h' | h'
      · linarith [h'.1]
      · rw [h', h]
    rcases lt_or_gt_of_ne hp.2 with h | h
    · exact NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq' h' ↦
        (hq q hq' h') ▸ h
    · exact NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq' h' ↦
        (hq q hq' h') ▸ h
  · -- x > 8 では2曲線が交わらないので，右へ遠くへ行ける
    have h₈ : 8 < x := not_le.1 fun h ↦ hx ⟨h₀, h⟩
    exact NyushiMath.not_isBounded_connectedComponentIn_of_graphs (d := 1) continuous_g
      continuous_rpow_two_thirds (fun q hq ↦ ((hS q).1 hq).symm.imp_right And.right) one_ne_zero
      (fun t ht ↦ (rpow_lt_g (by linarith)).ne') hp.2 fun h ↦ hp.1 ⟨h₀, h⟩

/-- 2曲線で挟まれた部分の境界：u，v が a ≦ x ≦ b で連続，a < x < b で u(x) < v(x)，x = a，b で
u(x) = v(x) のとき，a ≦ x ≦ b，u(x) ≦ y ≦ v(x) の部分の境界は，a ≦ x ≦ b の範囲の2曲線。 -/
theorem frontier_between {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (ha : u a = v a) (hb : u b = v b) :
    frontier {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} =
      {p | p.1 ∈ Set.Icc a b ∧ (p.2 = u p.1 ∨ p.2 = v p.1)} := by
  set K := {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} with hK
  have hle : ∀ x ∈ Set.Icc a b, u x ≤ v x := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | h₁
    · exact ha.le
    rcases hx.2.eq_or_lt with rfl | h₂
    · exact hb.le
    exact (huv x ⟨h₁, h₂⟩).le
  rw [(NyushiMath.isClosed_between hu hv).frontier_eq]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨hx, hy⟩, hi⟩
    refine ⟨hx, ?_⟩
    by_contra! h
    dsimp only at hx hy h
    have hy₁ := lt_of_le_of_ne hy.1 (Ne.symm h.1)
    have hy₂ := lt_of_le_of_ne hy.2 h.2
    -- 2曲線の内側の点は，開集合である内側の部分に含まれる
    refine hi (interior_maximal (s := K) (t := regionBetween u v (Set.Ioo a b))
      (fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩)
      (NyushiMath.isOpen_regionBetween (hu.mono Set.Ioo_subset_Icc_self)
        (hv.mono Set.Ioo_subset_Icc_self)) ⟨⟨?_, ?_⟩, hy₁, hy₂⟩)
    · exact lt_of_le_of_ne hx.1 fun h' ↦ by subst h'; linarith
    · exact lt_of_le_of_ne hx.2 fun h' ↦ by subst h'; linarith
  · rintro ⟨hx, hy⟩
    dsimp only at hx hy
    have hxK := hle x hx
    refine ⟨⟨hx, by dsimp only; rcases hy with rfl | rfl <;> simp [hxK]⟩, fun hi ↦ ?_⟩
    -- 曲線上の点は，縦にいくらでも近くに K の外の点がある
    have hn : (fun t : ℝ ↦ (x, y + t)) ⁻¹' K ∈ nhds 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (x, y + t)).continuousAt.preimage_mem_nhds
        (by rw [add_zero]; exact mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
    have h₁ := @hball (ε / 2) (by simp [abs_of_pos hε, hε])
    have h₂ := @hball (-(ε / 2)) (by simp [abs_of_pos hε, hε])
    have h₁' : y + ε / 2 ≤ v x := h₁.2.2
    have h₂' : u x ≤ y + -(ε / 2) := h₂.2.1
    rcases hy with rfl | rfl <;> linarith

/-- 囲まれた領域の境界線は，y = x^{2/3} と y = g(x) の 0 ≦ x ≦ 8 の部分。 -/
theorem frontier_region :
    frontier region = (fun x ↦ (!₂[x, x ^ (2 / 3 : ℝ)] : Plane)) '' Set.Icc 0 8 ∪
      (fun x ↦ (!₂[x, g x] : Plane)) '' Set.Icc 0 8 := by
  let e : ℝ × ℝ ≃ₜ Plane := ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm).toHomeomorph
  have he : ⇑e = fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane) := rfl
  have h : e ⁻¹' frontier region =
      {p | p.1 ∈ Set.Icc 0 8 ∧ (p.2 = g p.1 ∨ p.2 = p.1 ^ (2 / 3 : ℝ))} := by
    rw [e.preimage_frontier, he, preimage_region]
    exact frontier_between continuous_g.continuousOn continuous_rpow_two_thirds.continuousOn
      (fun x hx ↦ g_lt_rpow hx.1 hx.2) g_eq_rpow_zero_eight.1 g_eq_rpow_zero_eight.2
  refine e.surjective.preimage_injective ?_
  rw [h, he]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, h | h⟩ <;> dsimp only at hx h <;> subst h
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · obtain rfl : t = x := by simpa using congrArg (· 0) h
      exact ⟨ht, Or.inr (by simpa using (congrArg (· 1) h).symm)⟩
    · obtain rfl : t = x := by simpa using congrArg (· 0) h
      exact ⟨ht, Or.inl (by simpa using (congrArg (· 1) h).symm)⟩

/-- y = g(x) の a ≦ x ≦ b の部分が傾き m = ±1 の線分のとき，その長さは √2(b - a)。 -/
theorem arcLength_g {a b m n : ℝ} (hab : a ≤ b) (hm : m ^ 2 = 1)
    (hg : ∀ x ∈ Set.Icc a b, g x = m * x + n) :
    arcLength (fun x ↦ (!₂[x, g x] : Plane)) a b = ENNReal.ofReal (√2 * (b - a)) := by
  have h : arcLength (fun x ↦ (!₂[x, g x] : Plane)) a b =
      arcLength (fun x ↦ (!₂[x, m * x + n] : Plane)) a b :=
    eVariationOn.congr fun x hx ↦ by rw [hg x hx]
  rw [h, NyushiMath.arcLength_graph_eq_integral_sqrt (f' := fun _ ↦ m) hab
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul m).add_const n) continuousOn_const]
  simp only [hm, intervalIntegral.integral_const, smul_eq_mul]
  norm_num [mul_comm]

/-- y = g(x) の 0 ≦ x ≦ 8 の部分の長さは 8√2（傾き ±1 の線分をつないだもの）。 -/
theorem hausdorffMeasure_g :
    μH[1] ((fun x ↦ (!₂[x, g x] : Plane)) '' Set.Icc 0 8) = ENNReal.ofReal (8 * √2) := by
  have hc := continuous_g
  rw [NyushiMath.hausdorffMeasure_image_eq_arcLength (by fun_prop)
      fun x _ y _ h ↦ by simpa using congrArg (· 0) h,
    ← arcLength_add_arcLength _ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 8),
    ← arcLength_add_arcLength _ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 3),
    ← arcLength_add_arcLength _ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2),
    arcLength_g (m := -1) (n := 0) (by norm_num) (by norm_num)
      fun x hx ↦ by rw [g_of_le_one hx.2]; ring,
    arcLength_g (m := 1) (n := -2) (by norm_num) (by norm_num)
      fun x hx ↦ by rw [g_of_mem_Icc_one_two hx.1 hx.2]; ring,
    arcLength_g (m := -1) (n := 2) (by norm_num) (by norm_num)
      fun x hx ↦ by rw [g_of_mem_Icc_two_three hx.1 hx.2]; ring,
    arcLength_g (m := 1) (n := -4) (by norm_num) (by norm_num)
      fun x hx ↦ by rw [g_of_three_le hx.1]; ring,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- 境界線の長さは，y = x^{2/3} の 0 ≦ x ≦ 8 の部分の長さと 8√2 の和（2曲線の共有点は2点だけ）。 -/
theorem hausdorffMeasure_frontier_region :
    μH[1] (frontier region) =
      μH[1] ((fun x ↦ (!₂[x, x ^ (2 / 3 : ℝ)] : Plane)) '' Set.Icc 0 8) +
        ENNReal.ofReal (8 * √2) := by
  have : NullSingletonClass (μH[1] : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane one_pos
  have hc := continuous_g
  rw [frontier_region, measure_union₀, hausdorffMeasure_g]
  · exact (isCompact_Icc.image (by fun_prop)).measurableSet.nullMeasurableSet
  · refine measure_mono_null (t := {!₂[0, g 0], !₂[8, g 8]}) ?_
      (Set.Finite.measure_zero (by simp) _)
    rintro _ ⟨⟨x, hx, rfl⟩, t, ht, h⟩
    obtain rfl : t = x := by simpa using congrArg (· 0) h
    have h' : g t = t ^ (2 / 3 : ℝ) := by simpa using congrArg (· 1) h
    rcases hx.1.eq_or_lt with rfl | h₀
    · exact Or.inl h.symm
    rcases hx.2.eq_or_lt with rfl | h₈
    · exact Or.inr h.symm
    exact absurd h' (g_lt_rpow h₀ h₈).ne

/-- x ≧ 0 のとき f(x^{2/3}) = x。 -/
theorem f_rpow {x : ℝ} (hx : 0 ≤ x) : f (x ^ (2 / 3 : ℝ)) = x := by
  rw [f, ← rpow_mul hx]
  norm_num

/-- y ≧ 0 のとき (f(y))^{2/3} = y。 -/
theorem rpow_f {y : ℝ} (hy : 0 ≤ y) : f y ^ (2 / 3 : ℝ) = y := by
  rw [f, ← rpow_mul hy]
  norm_num

/-- y = x^{2/3}（0 ≦ x ≦ 8）は x = y^{3/2} = f(y)（0 ≦ y ≦ 4）。 -/
theorem curve_eq_graph_f :
    (fun x ↦ (!₂[x, x ^ (2 / 3 : ℝ)] : Plane)) '' Set.Icc 0 8 =
      (fun y ↦ (!₂[f y, y] : Plane)) '' Set.Icc 0 4 := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ^ (2 / 3 : ℝ), ⟨rpow_nonneg hx.1 _, ?_⟩, by dsimp only; rw [f_rpow hx.1]⟩
    exact (rpow_le_rpow hx.1 hx.2 (by norm_num)).trans_eq eight_rpow
  · rintro ⟨y, hy, rfl⟩
    refine ⟨f y, ⟨rpow_nonneg hy.1 _, ?_⟩, by dsimp only; rw [rpow_f hy.1]⟩
    refine (rpow_le_rpow hy.1 hy.2 (by norm_num)).trans_eq ?_
    rw [← eight_rpow]
    exact f_rpow (by norm_num)

/-- y = x^{2/3} の 0 ≦ x ≦ 8 の部分の長さは L(4)（x = f(y) の 0 ≦ y ≦ 4 の部分とみる）。 -/
theorem hausdorffMeasure_curve :
    μH[1] ((fun x ↦ (!₂[x, x ^ (2 / 3 : ℝ)] : Plane)) '' Set.Icc 0 8) =
      ENNReal.ofReal (L 4) := by
  have := Real.continuous_rpow_const (q := 1 / 2) (by norm_num)
  rw [curve_eq_graph_f, NyushiMath.hausdorffMeasure_graph_swap_eq_integral_sqrt (by norm_num)
    (fun y _ ↦ hasDerivAt_f y) (by fun_prop), L_eq_integral (by norm_num)]

/-- (3) y = x^{2/3}（x ≧ 0）と y = g(x) で囲まれた領域の境界線の長さ（境界の1次元ハウスドルフ測度）は
(8/27)(10√10 - 1) + 8√2。 -/
theorem part3 :
    μH[1] (frontier region) = ENNReal.ofReal (8 / 27 * (10 * √10 - 1) + 8 * √2) := by
  have h₁₀ : (10 : ℝ) ^ (3 / 2 : ℝ) = 10 * √10 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one, sqrt_eq_rpow]
  have hL : L 4 = 8 / 27 * (10 * √10 - 1) := by
    rw [part1 4 (by norm_num), ← h₁₀]
    norm_num
  have h : 0 ≤ 8 / 27 * (10 * √10 - 1) := by
    have : 1 ≤ √10 := one_le_sqrt.2 (by norm_num)
    linarith
  rw [hausdorffMeasure_frontier_region, hausdorffMeasure_curve, hL,
    ← ENNReal.ofReal_add h (by positivity)]

namespace Alt.Substitution

/-- x > 0 で，(1/27)(9x^{2/3} + 4)^{3/2} は √(1 + ((2/3)x^{-1/3})²) = (1/3)x^{-1/3}√(9x^{2/3} + 4) の
原始関数（t = 9x^{2/3} + 4 とおく置換積分）。 -/
theorem hasDerivAt_primitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ ↦ 1 / 27 * (9 * x ^ (2 / 3 : ℝ) + 4) ^ (3 / 2 : ℝ))
      √(1 + (2 / 3 * x ^ (-1 / 3 : ℝ)) ^ 2) x := by
  have hh : HasDerivAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) (2 / 3 * x ^ (-1 / 3 : ℝ)) x := by
    convert Real.hasDerivAt_rpow_const (x := x) (p := 2 / 3) (Or.inl hx.ne') using 3
    norm_num
  have hn : 0 < x ^ (-1 / 3 : ℝ) := rpow_pos_of_pos hx _
  have hmul : (x ^ (-1 / 3 : ℝ)) ^ 2 * x ^ (2 / 3 : ℝ) = 1 := by
    rw [← rpow_mul_natCast hx.le, ← rpow_add hx]
    norm_num
  have hsq : 1 + (2 / 3 * x ^ (-1 / 3 : ℝ)) ^ 2 =
      (1 / 3 * x ^ (-1 / 3 : ℝ)) ^ 2 * (9 * x ^ (2 / 3 : ℝ) + 4) := by
    linear_combination -hmul
  convert (((hh.const_mul 9).add_const 4).rpow_const (p := 3 / 2)
    (Or.inr (by norm_num))).const_mul (1 / 27) using 1
  rw [hsq, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), sqrt_eq_rpow]
  norm_num
  ring

/-- 0 < ε ≦ 8 のとき，y = x^{2/3} の ε ≦ x ≦ 8 の部分の長さは
(1/27){40^{3/2} - (9ε^{2/3} + 4)^{3/2}}。 -/
theorem hausdorffMeasure_curve_Icc {ε : ℝ} (hε : 0 < ε) (hε₈ : ε ≤ 8) :
    μH[1] ((fun x ↦ (!₂[x, x ^ (2 / 3 : ℝ)] : Plane)) '' Set.Icc ε 8) =
      ENNReal.ofReal (1 / 27 * (40 : ℝ) ^ (3 / 2 : ℝ) -
        1 / 27 * (9 * ε ^ (2 / 3 : ℝ) + 4) ^ (3 / 2 : ℝ)) := by
  have hd : ∀ x ∈ Set.Icc ε 8,
      HasDerivAt (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) (2 / 3 * x ^ (-1 / 3 : ℝ)) x := fun x hx ↦ by
    convert Real.hasDerivAt_rpow_const (x := x) (p := 2 / 3)
      (Or.inl (hε.trans_le hx.1).ne') using 3
    norm_num
  have hc : ContinuousOn (fun x : ℝ ↦ 2 / 3 * x ^ (-1 / 3 : ℝ)) (Set.Icc ε 8) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦
      Or.inl (hε.trans_le hx.1).ne')
  rw [NyushiMath.hausdorffMeasure_graph_eq_integral_sqrt hε₈ hd hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_primitive
      (hε.trans_le (Set.uIcc_of_le hε₈ ▸ hx).1))
      ((continuousOn_const.add (hc.pow 2)).sqrt.intervalIntegrable_of_Icc hε₈), eight_rpow]
  norm_num

/-- y = x^{2/3} の 0 ≦ x ≦ 8 の部分の長さは (8/27)(10√10 - 1)（x = 0 で微分できないので，
ε ≦ x ≦ 8 の部分の長さの ε → +0 での極限として求める）。 -/
theorem hausdorffMeasure_curve :
    μH[1] ((fun x ↦ (!₂[x, x ^ (2 / 3 : ℝ)] : Plane)) '' Set.Icc 0 8) =
      ENNReal.ofReal (8 / 27 * (10 * √10 - 1)) := by
  set c : ℝ → Plane := fun x ↦ !₂[x, x ^ (2 / 3 : ℝ)] with hc
  have : NullSingletonClass (μH[1] : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane one_pos
  -- ε = 8/(n + 1) とする
  have hpos (n : ℕ) : (0 : ℝ) < 8 / (n + 1) := by positivity
  have hU : ⋃ n : ℕ, c '' Set.Icc (8 / (n + 1)) 8 = c '' Set.Ioc 0 8 := by
    rw [← Set.image_iUnion]
    congr 1
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨n, h₁, h₂⟩
      exact ⟨(hpos n).trans_le h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (8 / x)
      refine ⟨n, ?_, h₂⟩
      rw [div_lt_iff₀ h₁] at hn
      rw [div_le_iff₀ (by positivity)]
      linarith
  have hmono : Monotone fun n : ℕ ↦ c '' Set.Icc (8 / ((n : ℝ) + 1)) 8 := fun m n hmn ↦
    Set.image_mono (Set.Icc_subset_Icc_left (by gcongr))
  have h₁ := tendsto_measure_iUnion_atTop (μ := μH[1]) hmono
  have hε : Filter.Tendsto (fun n : ℕ ↦ 8 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8
  have hF : Continuous fun ε : ℝ ↦ 1 / 27 * (40 : ℝ) ^ (3 / 2 : ℝ) -
      1 / 27 * (9 * ε ^ (2 / 3 : ℝ) + 4) ^ (3 / 2 : ℝ) := by
    have := continuous_rpow_two_thirds
    have h32 := Real.continuous_rpow_const (q := 3 / 2) (by norm_num)
    exact continuous_const.sub (continuous_const.mul (h32.comp (by fun_prop)))
  have h₂ := ENNReal.tendsto_ofReal ((hF.tendsto 0).comp hε)
  have h₃ := tendsto_nhds_unique (h₁.congr fun n ↦ hausdorffMeasure_curve_Icc (hpos n)
    (div_le_self (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))) h₂
  rw [← Set.insert_left_Ioc (by norm_num : (0 : ℝ) ≤ 8), Set.image_insert_eq,
    measure_congr (insert_ae_eq_self _ _), ← hU, h₃]
  -- 40^{3/2} = 80√10，4^{3/2} = 8
  have h32 {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one, sqrt_eq_rpow]
  have h40 : √(40 : ℝ) = 2 * √10 := by
    rw [show (40 : ℝ) = 2 ^ 2 * 10 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  congr 1
  rw [zero_rpow (by norm_num), mul_zero, zero_add, h32 (by norm_num), h32 (by norm_num), h40, h4]
  ring

/-- (3) 別解（y = x^{2/3} の長さの積分を t = 9x^{2/3} + 4 とおいて直接計算）：
y = x^{2/3}（x ≧ 0）と y = g(x) で囲まれた領域の境界線の長さは (8/27)(10√10 - 1) + 8√2。 -/
theorem part3 :
    μH[1] (frontier region) = ENNReal.ofReal (8 / 27 * (10 * √10 - 1) + 8 * √2) := by
  have h : 0 ≤ 8 / 27 * (10 * √10 - 1) := by
    have : 1 ≤ √10 := one_le_sqrt.2 (by norm_num)
    linarith
  rw [hausdorffMeasure_frontier_region, hausdorffMeasure_curve,
    ← ENNReal.ofReal_add h (by positivity)]

end Alt.Substitution

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem03
