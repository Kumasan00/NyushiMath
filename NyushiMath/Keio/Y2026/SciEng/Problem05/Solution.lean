module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 慶應義塾大学 2026年度入試 理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem05

open Complex MeasureTheory Set

/-! ### (1) -/

/-- (1) の f(θ) = cos θ + i sin θ。 -/
noncomputable def f (θ : ℝ) : ℂ := Real.cos θ + I * Real.sin θ

/-- ド・モアブルの定理：{f(θ)}ⁿ = f(nθ)。 -/
theorem f_pow (θ : ℝ) (n : ℕ) : f θ ^ n = f (n * θ) := by
  simp only [f, ofReal_cos, ofReal_sin, ofReal_mul, ofReal_natCast]
  rw [mul_comm I, mul_comm I, cos_add_sin_mul_I_pow]

/-- 反対の角を足すと虚部が消える：(f(θ) + f(-θ))/2 = cos θ。 -/
theorem f_add_f_neg (θ : ℝ) : (f θ + f (-θ)) / 2 = Real.cos θ := by
  simp only [f, Real.cos_neg, Real.sin_neg, ofReal_neg]
  ring

/-- (1) (ナ) θ₁ = 3a は f(θ₁) = {f(a)}³ を満たし，(ニ) θ₂ = 2a は
(f(θ₂) + f(-θ₂))/2 = cos²a - sin²a を満たす。 -/
theorem part1 (a : ℝ) :
    f (3 * a) = f a ^ 3 ∧
      (f (2 * a) + f (-(2 * a))) / 2 = (Real.cos a ^ 2 - Real.sin a ^ 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [f_pow]
    norm_num
  · rw [f_add_f_neg, Real.cos_two_mul']

/-! ### (2) -/

/-- 2倍角の公式を2回使って次数を下げる：
cos⁴θ = ((1 + cos 2θ)/2)² = 3/8 + (1/2) cos 2θ + (1/8) cos 4θ。 -/
theorem cos_pow_four (θ : ℝ) :
    Real.cos θ ^ 4 = 3 / 8 + 1 / 2 * Real.cos (2 * θ) + 1 / 8 * Real.cos (4 * θ) := by
  have h₁ : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
    rw [Real.cos_two_mul]
    ring
  have h₂ : Real.cos (2 * θ) ^ 2 = (1 + Real.cos (4 * θ)) / 2 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ)]
    ring
  calc Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 := by ring
    _ = (1 + 2 * Real.cos (2 * θ) + Real.cos (2 * θ) ^ 2) / 4 := by
      rw [h₁]
      ring
    _ = _ := by
      rw [h₂]
      ring

/-- 表し方はただ1つ：θ = 0，π/4，π/2 を代入すると，係数 b，c，d が決まる。 -/
theorem coeff_of_forall {b c d : ℚ}
    (h : ∀ θ : ℝ, Real.cos θ ^ 4 = b + c * Real.cos (2 * θ) + d * Real.cos (4 * θ)) :
    b = 3 / 8 ∧ c = 1 / 2 ∧ d = 1 / 8 := by
  have h₀ := h 0
  have h₁ := h (Real.pi / 4)
  have h₂ := h (Real.pi / 2)
  rw [cos_pow_four, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show 4 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi_div_two, Real.cos_pi] at h₁
  rw [Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring,
    show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi] at h₂
  simp only [mul_zero, Real.cos_zero] at h₀
  refine ⟨?_, ?_, ?_⟩
  · refine Rat.cast_injective (α := ℝ) ?_
    push_cast
    linarith
  · refine Rat.cast_injective (α := ℝ) ?_
    push_cast
    linarith
  · refine Rat.cast_injective (α := ℝ) ?_
    push_cast
    linarith

/-- (2) (ヌ) θ の関数 cos⁴θ を有理数 b，c，d を用いて b + c cos 2θ + d cos 4θ の形で表すと，
cos⁴θ = 3/8 + (1/2) cos 2θ + (1/8) cos 4θ となる（表し方はこれだけ）。 -/
theorem part2 (b c d : ℚ) :
    (∀ θ : ℝ, Real.cos θ ^ 4 = b + c * Real.cos (2 * θ) + d * Real.cos (4 * θ)) ↔
      b = 3 / 8 ∧ c = 1 / 2 ∧ d = 1 / 8 := by
  refine ⟨coeff_of_forall, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ θ
  rw [cos_pow_four]
  norm_num

/-! ### (3) -/

/-- (3) の曲線 C：不等式 0 ≤ y ≤ x の表す領域において方程式 (x² + y²)³ = (x² - y²)² が定める曲線。 -/
def C : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.2 ∧ p.2 ≤ p.1) ∧ (p.1 ^ 2 + p.2 ^ 2) ^ 3 = (p.1 ^ 2 - p.2 ^ 2) ^ 2}

/-- 原点を極，x 軸の正の部分を始線とする極座標が (r, θ) である点。 -/
noncomputable def polar (r θ : ℝ) : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)

/-- 曲線 C と x 軸の和集合。 -/
def boundary : Set (ℝ × ℝ) := C ∪ {p | p.2 = 0}

/-- (3) 曲線 C と x 軸で囲まれた部分：C 上にも x 軸上にもない点のうち，C と x 軸の和集合の補集合で
属する連結成分が有界なもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

/-- 0 ≤ θ ≤ π/4 で cos 2θ ≥ 0。 -/
theorem cos_two_mul_nonneg {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 4)) : 0 ≤ Real.cos (2 * θ) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

/-- 0 ≤ θ ≤ π/4 で cos θ > 0。 -/
theorem cos_pos_of_mem {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 4)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

/-- 0 ≤ θ ≤ π/4 で 0 ≤ sin θ ≤ cos θ。 -/
theorem sin_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 4)) :
    Real.sin θ ∈ Icc 0 (Real.cos θ) := by
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]), ?_⟩
  have h := cos_two_mul_nonneg hθ
  rw [Real.cos_two_mul'] at h
  exact abs_le_of_sq_le_sq' (by linarith) (cos_pos_of_mem hθ).le |>.2

/-- 領域 0 ≤ y ≤ x の点は，r ≥ 0，0 ≤ θ ≤ π/4 の極座標 (r, θ) で表せる。 -/
theorem exists_polar {p : ℝ × ℝ} (hp : 0 ≤ p.2 ∧ p.2 ≤ p.1) :
    ∃ θ ∈ Icc 0 (Real.pi / 4), ∃ r, 0 ≤ r ∧ p = polar r θ := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hy, hyx⟩ : 0 ≤ y ∧ y ≤ x := hp
  rcases (hy.trans hyx).eq_or_lt with hx | hx
  · -- x = 0 なら原点（r = 0）
    subst hx
    refine ⟨0, ⟨le_rfl, by positivity⟩, 0, le_rfl, ?_⟩
    simp [polar, le_antisymm hyx hy]
  · -- x > 0 なら tan θ = y/x，r = x/cos θ
    have hθ : Real.arctan (y / x) ∈ Icc 0 (Real.pi / 4) := by
      refine ⟨Real.arctan_nonneg.2 (by positivity), ?_⟩
      rw [← Real.arctan_one]
      exact Real.arctan_mono ((div_le_one hx).2 hyx)
    have hc := cos_pos_of_mem hθ
    refine ⟨_, hθ, x / Real.cos (Real.arctan (y / x)), by positivity, Prod.ext ?_ ?_⟩
    · exact (div_mul_cancel₀ x hc.ne').symm
    · change y = x / Real.cos _ * Real.sin _
      rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.tan_eq_sin_div_cos, Real.tan_arctan,
        mul_div_cancel₀ _ hx.ne']

/-- 極座標では x² + y² = r²。 -/
theorem polar_sq_add_sq (r θ : ℝ) : (polar r θ).1 ^ 2 + (polar r θ).2 ^ 2 = r ^ 2 := by
  simp only [polar]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

/-- 極座標では x² - y² = r² cos 2θ。 -/
theorem polar_sq_sub_sq (r θ : ℝ) :
    (polar r θ).1 ^ 2 - (polar r θ).2 ^ 2 = r ^ 2 * Real.cos (2 * θ) := by
  simp only [polar, Real.cos_two_mul']
  ring

/-- r ≥ 0，0 ≤ θ ≤ π/4 のとき，極座標 (r, θ) の点は領域 0 ≤ y ≤ x にある。 -/
theorem polar_mem_domain {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 (Real.pi / 4)) :
    0 ≤ (polar r θ).2 ∧ (polar r θ).2 ≤ (polar r θ).1 :=
  ⟨mul_nonneg hr (sin_mem_Icc hθ).1, mul_le_mul_of_nonneg_left (sin_mem_Icc hθ).2 hr⟩

/-- 曲線 C の極方程式は r = cos 2θ（0 ≤ θ ≤ π/4）：方程式は r⁶ = r⁴ cos²2θ となり，r = 0 または
r = cos 2θ。r = 0（原点）は θ = π/4 のときの点として含まれる。 -/
theorem C_eq : C = {p | ∃ r θ : ℝ, p = polar r θ ∧ r = Real.cos (2 * θ) ∧
    0 ≤ θ ∧ θ ≤ Real.pi / 4} := by
  ext p
  constructor
  · rintro ⟨hp, he⟩
    obtain ⟨θ, hθ, r, hr, rfl⟩ := exists_polar hp
    rw [polar_sq_add_sq, polar_sq_sub_sq] at he
    rcases hr.eq_or_lt with rfl | hr
    · refine ⟨0, Real.pi / 4, by simp [polar], ?_, by positivity, le_rfl⟩
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · have h : r ^ 2 = Real.cos (2 * θ) ^ 2 :=
        mul_left_cancel₀ (pow_ne_zero 4 hr.ne') (by linear_combination he)
      exact ⟨r, θ, rfl, (pow_left_inj₀ hr.le (cos_two_mul_nonneg hθ) two_ne_zero).1 h, hθ⟩
  · rintro ⟨r, θ, rfl, rfl, hθ⟩
    refine ⟨polar_mem_domain (cos_two_mul_nonneg hθ) hθ, ?_⟩
    rw [polar_sq_add_sq, polar_sq_sub_sq]
    ring

/-- 0 ≤ y ≤ x，(x² + y²)³ ≤ (x² - y²)² の表す図形は閉集合（境界を含む）。 -/
theorem isClosed_domain : IsClosed {p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ p.1) ∧
    (p.1 ^ 2 + p.2 ^ 2) ^ 3 ≤ (p.1 ^ 2 - p.2 ^ 2) ^ 2} := by
  refine (IsClosed.and ?_ ?_).and ?_ <;> exact isClosed_le (by fun_prop) (by fun_prop)

/-- 囲まれた部分の内部 0 < y < x，(x² + y²)³ < (x² - y²)² は，C と x 軸を横切らずに外へ出られず，
その外の点からは C と x 軸を横切らずにいくらでも遠くへ行ける。 -/
theorem enclosed_eq :
    {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)} =
      {p : ℝ × ℝ | (0 < p.2 ∧ p.2 < p.1) ∧
        (p.1 ^ 2 + p.2 ^ 2) ^ 3 < (p.1 ^ 2 - p.2 ^ 2) ^ 2} := by
  set U := {p : ℝ × ℝ | (0 < p.2 ∧ p.2 < p.1) ∧
    (p.1 ^ 2 + p.2 ^ 2) ^ 3 < (p.1 ^ 2 - p.2 ^ 2) ^ 2} with hUdef
  set K := {p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ p.1) ∧
    (p.1 ^ 2 + p.2 ^ 2) ^ 3 ≤ (p.1 ^ 2 - p.2 ^ 2) ^ 2} with hKdef
  have hU : IsOpen U := by
    refine (IsOpen.and ?_ ?_).and ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  have hK : IsClosed K := isClosed_domain
  have hUK : U ⊆ K := fun p hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.le⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hpB, hb⟩
    by_contra hpU
    have hy : y ≠ 0 := fun h ↦ hpB (Or.inr h)
    refine absurd hb ?_
    rcases lt_or_gt_of_ne hy with hy | hy
    · -- x 軸より下の点からは，下へ進む
      refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq _ ↦ ?_
      rcases hq with hq | hq
      · exact hy.trans_le hq.1.1
      · exact hy.trans_eq hq.symm
    · -- x 軸より上の点からは，原点から遠ざかる向きに進む
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (x, y))
        (fun h ↦ hy.ne' (congrArg Prod.snd h)) fun t ht hq ↦ ?_
      have hs : 0 < 1 + t := by linarith
      rcases hq with ⟨⟨_, h₁⟩, h₂⟩ | hq
      · dsimp only at h₁ h₂
        have hyx : y ≤ x := le_of_mul_le_mul_left (by linarith) hs
        have h₃ : (1 + t) ^ 2 * (x ^ 2 + y ^ 2) ^ 3 = (x ^ 2 - y ^ 2) ^ 2 :=
          mul_left_cancel₀ (pow_ne_zero 4 hs.ne') (by linear_combination h₂)
        have hR : 0 < (x ^ 2 + y ^ 2) ^ 3 := by positivity
        have h₄ : (x ^ 2 + y ^ 2) ^ 3 ≤ (x ^ 2 - y ^ 2) ^ 2 := by
          rw [← h₃]
          exact le_mul_of_one_le_left hR.le (one_le_pow₀ (by linarith))
        have hyx' : y < x := by
          refine lt_of_le_of_ne hyx fun h ↦ ?_
          rw [h, sub_self, zero_pow two_ne_zero] at h₄
          rw [h] at hR
          linarith
        exact hpU ⟨⟨hy, hyx'⟩, lt_of_le_of_ne h₄ fun h ↦ hpB (Or.inl ⟨⟨hy.le, hyx⟩, h⟩)⟩
      · have hq : y + t * y = 0 := hq
        have : (1 + t) * y = 0 := by linear_combination hq
        exact (mul_pos hs hy).ne' this
  · intro hp
    refine ⟨fun h ↦ h.elim (fun h ↦ hp.2.ne h.2) fun h ↦ hp.1.1.ne' h, ?_⟩
    have hUb : Bornology.IsBounded U := by
      -- (x² + y²)³ < (x² - y²)² ≤ (x² + y²)² より x² + y² < 1
      refine (Metric.isBounded_Icc ((0 : ℝ), (0 : ℝ)) (1, 1)).subset ?_
      rintro ⟨a, b⟩ ⟨⟨hb, hab⟩, h⟩
      dsimp only at hb hab h
      have ha := hb.trans hab
      have h₁ : (a ^ 2 + b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) < (a ^ 2 + b ^ 2) ^ 2 * 1 := by
        have : 0 < a ^ 2 * b ^ 2 := by positivity
        linarith
      have h₂ : a ^ 2 + b ^ 2 < 1 := lt_of_mul_lt_mul_left h₁ (by positivity)
      exact ⟨⟨ha.le, hb.le⟩, by dsimp only; nlinarith, by dsimp only; nlinarith⟩
    refine hUb.subset (NyushiMath.connectedComponentIn_subset_of_isOpen hU hK hUK ?_ hp)
    rintro q ⟨hqB, ⟨h₀, h₁⟩, h₂⟩
    have hq₀ : 0 < q.2 := lt_of_le_of_ne h₀ fun h ↦ hqB (Or.inr h.symm)
    refine ⟨⟨hq₀, lt_of_le_of_ne h₁ fun h ↦ ?_⟩,
      lt_of_le_of_ne h₂ fun h ↦ hqB (Or.inl ⟨⟨h₀, h₁⟩, h⟩)⟩
    rw [← h, sub_self, zero_pow two_ne_zero] at h₂
    have : 0 < (q.2 ^ 2 + q.2 ^ 2) ^ 3 := by positivity
    linarith

/-- r > 0，0 < θ < π/4，r < cos 2θ の点は，囲まれた部分の内部にある。 -/
theorem polar_mem_enclosed {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 (Real.pi / 4))
    (h : r < Real.cos (2 * θ)) :
    (0 < (polar r θ).2 ∧ (polar r θ).2 < (polar r θ).1) ∧
      ((polar r θ).1 ^ 2 + (polar r θ).2 ^ 2) ^ 3 <
        ((polar r θ).1 ^ 2 - (polar r θ).2 ^ 2) ^ 2 := by
  have hs : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc := cos_pos_of_mem (Ioo_subset_Icc_self hθ)
  have hsc : Real.sin θ < Real.cos θ := by
    have h' := hr.trans h
    rw [Real.cos_two_mul'] at h'
    exact lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith)
  refine ⟨⟨mul_pos hr hs, mul_lt_mul_of_pos_left hsc hr⟩, ?_⟩
  rw [polar_sq_add_sq, polar_sq_sub_sq]
  calc (r ^ 2) ^ 3 = r ^ 4 * r ^ 2 := by ring
    _ < r ^ 4 * Real.cos (2 * θ) ^ 2 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hr.le two_ne_zero) (by positivity)
    _ = _ := by ring

/-- 囲まれた部分は 0 ≤ y ≤ x，(x² + y²)³ ≤ (x² - y²)² の表す図形で，極座標では
0 ≤ θ ≤ π/4，0 ≤ r ≤ cos 2θ と表せる。 -/
theorem region_eq :
    region = {p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ p.1) ∧
        (p.1 ^ 2 + p.2 ^ 2) ^ 3 ≤ (p.1 ^ 2 - p.2 ^ 2) ^ 2} ∧
      region = {p : ℝ × ℝ | ∃ θ ∈ Icc 0 (Real.pi / 4), ∃ r ∈ Icc 0 (Real.cos (2 * θ)),
        p = (r * Real.cos θ, r * Real.sin θ)} := by
  set K := {p : ℝ × ℝ | (0 ≤ p.2 ∧ p.2 ≤ p.1) ∧
    (p.1 ^ 2 + p.2 ^ 2) ^ 3 ≤ (p.1 ^ 2 - p.2 ^ 2) ^ 2}
  set P := {p : ℝ × ℝ | ∃ θ ∈ Icc 0 (Real.pi / 4), ∃ r ∈ Icc 0 (Real.cos (2 * θ)),
    p = (r * Real.cos θ, r * Real.sin θ)}
  have h₁ : region ⊆ K := by
    rw [region, enclosed_eq]
    exact closure_minimal (fun p hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.le⟩)
      isClosed_domain
  have h₂ : K ⊆ P := by
    rintro p ⟨hp, he⟩
    obtain ⟨θ, hθ, r, hr, rfl⟩ := exists_polar hp
    rw [polar_sq_add_sq, polar_sq_sub_sq] at he
    refine ⟨θ, hθ, r, ⟨hr, ?_⟩, rfl⟩
    rcases hr.eq_or_lt with rfl | hr
    · exact cos_two_mul_nonneg hθ
    · have h : r ^ 2 ≤ Real.cos (2 * θ) ^ 2 :=
        le_of_mul_le_mul_left (by linarith) (pow_pos hr 4)
      exact (pow_le_pow_iff_left₀ hr.le (cos_two_mul_nonneg hθ) two_ne_zero).1 h
  have h₃ : P ⊆ region := by
    -- θr 平面の縦線集合 0 < θ < π/4，0 < r < cos 2θ の閉包が 0 ≤ θ ≤ π/4，0 ≤ r ≤ cos 2θ
    have hcl := NyushiMath.closure_regionBetween (u := fun _ ↦ (0 : ℝ))
      (v := fun θ ↦ Real.cos (2 * θ)) (a := 0) (b := Real.pi / 4) continuousOn_const
      (by fun_prop) (by positivity) fun θ hθ ↦ Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    rintro _ ⟨θ, hθ, r, hr, rfl⟩
    have hmem : (θ, r) ∈ closure (regionBetween (fun _ ↦ (0 : ℝ))
        (fun θ ↦ Real.cos (2 * θ)) (Ioo 0 (Real.pi / 4))) := by
      rw [hcl]
      exact ⟨hθ, hr⟩
    rw [region, enclosed_eq]
    have hcont : Continuous fun q : ℝ × ℝ ↦ polar q.2 q.1 := by
      unfold polar
      fun_prop
    have hmaps : MapsTo (fun q : ℝ × ℝ ↦ polar q.2 q.1)
        (regionBetween (fun _ ↦ (0 : ℝ)) (fun θ ↦ Real.cos (2 * θ)) (Ioo 0 (Real.pi / 4)))
        {p : ℝ × ℝ | (0 < p.2 ∧ p.2 < p.1) ∧
          (p.1 ^ 2 + p.2 ^ 2) ^ 3 < (p.1 ^ 2 - p.2 ^ 2) ^ 2} :=
      fun q hq ↦ polar_mem_enclosed hq.2.1 hq.1 hq.2.2
    have h := hmaps.closure hcont hmem
    exact h
  exact ⟨h₁.antisymm (h₂.trans h₃), (h₁.trans h₂).antisymm h₃⟩

/-- ∫₀^{π/4} (1/2)cos²2θ dθ = [θ/4 + (sin 4θ)/16]₀^{π/4} = π/16。 -/
theorem integral_half_mul_cos_sq :
    ∫ θ in (0 : ℝ)..Real.pi / 4, 1 / 2 * Real.cos (2 * θ) ^ 2 = Real.pi / 16 := by
  have hF (θ : ℝ) : HasDerivAt (fun θ ↦ θ / 4 + Real.sin (4 * θ) / 16)
      (1 / 2 * Real.cos (2 * θ) ^ 2) θ := by
    refine (((hasDerivAt_id θ).div_const 4).add
      ((((hasDerivAt_id θ).const_mul 4).sin).div_const 16)).congr_deriv ?_
    simp only [id]
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul (2 * θ)]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show 4 * (Real.pi / 4) = Real.pi by ring, Real.sin_pi, mul_zero, Real.sin_zero]
  ring

/-- (3) C の極方程式は (ネ) r = cos 2θ で，θ の動く範囲は (ノ) 0 ≤ θ ≤ π/4。曲線 C と x 軸で
囲まれた部分の面積は (ハ) π/16。 -/
theorem part3 :
    C = {p | ∃ r θ : ℝ, p = polar r θ ∧ r = Real.cos (2 * θ) ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 4} ∧
      (volume region).toReal = Real.pi / 16 := by
  refine ⟨C_eq, ?_⟩
  rw [region_eq.2, NyushiMath.area_polar (ρ := fun θ ↦ Real.cos (2 * θ)) (by positivity)
    (by linarith [Real.pi_pos]) (by fun_prop) fun θ hθ ↦ cos_two_mul_nonneg hθ]
  exact integral_half_mul_cos_sq

/-! ### 別解 -/

namespace Alt.DeMoivre

/-- f(θ)f(-θ) = 1。 -/
theorem f_mul_f_neg (θ : ℝ) : f θ * f (-θ) = 1 := by
  have h : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  simp only [f, Real.cos_neg, Real.sin_neg, ofReal_neg]
  linear_combination h - (Real.sin θ : ℂ) ^ 2 * I_sq

/-- z = f(θ)，w = f(-θ) とおくと zw = 1 で，cos⁴θ = ((z + w)/2)⁴ を展開し，zⁿ + wⁿ = 2cos nθ を
使うと cos⁴θ = 3/8 + (1/2) cos 2θ + (1/8) cos 4θ となる。 -/
theorem cos_pow_four (θ : ℝ) :
    Real.cos θ ^ 4 = 3 / 8 + 1 / 2 * Real.cos (2 * θ) + 1 / 8 * Real.cos (4 * θ) := by
  have h (n : ℕ) : (Real.cos (n * θ) : ℂ) = (f θ ^ n + f (-θ) ^ n) / 2 := by
    rw [← f_add_f_neg, f_pow, f_pow, mul_neg]
  have h₂ := h 2
  have h₄ := h 4
  have hm := f_mul_f_neg θ
  push_cast at h₂ h₄
  apply ofReal_injective
  push_cast
  rw [h₂, h₄, ← ofReal_cos, ← f_add_f_neg]
  linear_combination (1 / 4 * (f θ ^ 2 + f (-θ) ^ 2) + 3 / 8 * (f θ * f (-θ) + 1)) * hm

/-- (2) 別解（ド・モアブルの定理）：(1) の f を用いて cos θ = (f(θ) + f(-θ))/2 と書き，4乗を
二項定理で展開すると，cos⁴θ = 3/8 + (1/2) cos 2θ + (1/8) cos 4θ となる（表し方はこれだけ）。 -/
theorem part2 (b c d : ℚ) :
    (∀ θ : ℝ, Real.cos θ ^ 4 = b + c * Real.cos (2 * θ) + d * Real.cos (4 * θ)) ↔
      b = 3 / 8 ∧ c = 1 / 2 ∧ d = 1 / 8 := by
  refine ⟨coeff_of_forall, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ θ
  rw [cos_pow_four]
  norm_num

end Alt.DeMoivre

namespace Alt.Parametric

/-- C 上の点は (x, y) = (cos 2θ cos θ, cos 2θ sin θ) で，θ が 0 から π/4 まで増えると x は減る。
x が増える向きにするため θ = -t（-π/4 ≤ t ≤ 0）とおいたときの dx/dt。 -/
theorem hasDerivAt_x (t : ℝ) : HasDerivAt (fun t ↦ Real.cos (2 * t) * Real.cos t)
    (-(2 * Real.sin (2 * t) * Real.cos t) - Real.cos (2 * t) * Real.sin t) t := by
  refine ((((hasDerivAt_id t).const_mul 2).cos).mul (Real.hasDerivAt_cos t)).congr_deriv ?_
  simp only [id]
  ring

/-- θ = -t とおくと，-π/4 < t < 0 で dx/dt > 0。 -/
theorem deriv_x_pos {t : ℝ} (ht : t ∈ Ioo (-(Real.pi / 4)) 0) :
    0 < -(2 * Real.sin (2 * t) * Real.cos t) - Real.cos (2 * t) * Real.sin t := by
  have h₁ : Real.sin (2 * t) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1, Real.pi_pos])
  have h₂ : Real.sin t < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt ht.2 (by linarith [ht.1, Real.pi_pos])
  have h₃ : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have h₄ : 0 < Real.cos (2 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩
  linarith [mul_neg_of_neg_of_pos h₁ h₃, mul_neg_of_pos_of_neg h₄ h₂]

/-- 0 ≤ v ≤ x，0 ≤ y ≤ x で (x, y) が C 上にあるとき，(x, v) が囲まれた部分にあることは v ≤ y と
同値（v が増えると x² + v² は増え，x² - v² は減る）。 -/
theorem le_iff_of_mem_C {x y v : ℝ} (hC : (x, y) ∈ C) (hv : 0 ≤ v) (hvx : v ≤ x) :
    (x ^ 2 + v ^ 2) ^ 3 ≤ (x ^ 2 - v ^ 2) ^ 2 ↔ v ≤ y := by
  obtain ⟨⟨hy, hyx⟩, he⟩ := hC
  dsimp only at hy hyx he
  constructor
  · intro h
    by_contra! hlt
    have h₁ : y ^ 2 < v ^ 2 := pow_lt_pow_left₀ hlt hy two_ne_zero
    have h₂ : v ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hv hvx 2
    have h₃ : (x ^ 2 + y ^ 2) ^ 3 < (x ^ 2 + v ^ 2) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) three_ne_zero
    have h₄ : (x ^ 2 - v ^ 2) ^ 2 ≤ (x ^ 2 - y ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · intro hle
    have h₁ : v ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hv hle 2
    have h₂ : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy hyx 2
    calc (x ^ 2 + v ^ 2) ^ 3 ≤ (x ^ 2 + y ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = (x ^ 2 - y ^ 2) ^ 2 := he
      _ ≤ (x ^ 2 - v ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- θ = -t とおいたときの C 上の点 (cos 2t cos t, -cos 2t sin t)（-π/4 ≤ t ≤ 0）。 -/
theorem mem_C_param {t : ℝ} (ht : t ∈ Icc (-(Real.pi / 4)) 0) :
    (Real.cos (2 * t) * Real.cos t, -(Real.cos (2 * t) * Real.sin t)) ∈ C := by
  rw [C_eq]
  refine ⟨Real.cos (2 * -t), -t, ?_, rfl, by linarith [ht.2], by linarith [ht.1]⟩
  simp [polar]

/-- 囲まれた部分は，C と x 軸で挟まれた図形（各 t について，C 上の点 (x(t), y(t)) から x 軸に
下ろした垂線の全体）である。 -/
theorem region_eq_param :
    region = {p : ℝ × ℝ | ∃ t ∈ Icc (-(Real.pi / 4)) 0,
      p.1 = Real.cos (2 * t) * Real.cos t ∧ 0 ≤ p.2 ∧
        p.2 ≤ -(Real.cos (2 * t) * Real.sin t)} := by
  rw [region_eq.1]
  ext ⟨x, v⟩
  constructor
  · rintro ⟨⟨hv, hvx⟩, h⟩
    dsimp only at hv hvx h
    -- 0 ≤ x ≤ 1 なので，中間値の定理より x = x(t) となる t がある
    have hx : 0 ≤ x := hv.trans hvx
    have hx₁ : x ≤ 1 := by
      by_contra! hlt
      have h₁ : 1 < x ^ 2 + v ^ 2 := by nlinarith
      have h₂ : (x ^ 2 + v ^ 2) ^ 2 < (x ^ 2 + v ^ 2) ^ 3 :=
        pow_lt_pow_right₀ h₁ (by norm_num)
      have h₃ : 0 ≤ x ^ 2 * v ^ 2 := by positivity
      linarith
    obtain ⟨t, ht, htx⟩ : x ∈ (fun t ↦ Real.cos (2 * t) * Real.cos t) ''
        Icc (-(Real.pi / 4)) 0 := by
      refine intermediate_value_Icc (by linarith [Real.pi_pos]) (by fun_prop) ?_
      rw [show 2 * -(Real.pi / 4) = -(Real.pi / 2) by ring, Real.cos_neg (Real.pi / 2),
        Real.cos_pi_div_two, zero_mul, mul_zero, Real.cos_zero, mul_one]
      exact ⟨hx, hx₁⟩
    dsimp only at htx
    subst htx
    exact ⟨t, ht, rfl, hv, (le_iff_of_mem_C (mem_C_param ht) hv hvx).1 h⟩
  · rintro ⟨t, ht, hx, hv, hvy⟩
    dsimp only at hx hv hvy
    subst hx
    have hC := mem_C_param ht
    have hvx := hvy.trans hC.1.2
    exact ⟨⟨hv, hvx⟩, (le_iff_of_mem_C hC hv hvx).2 hvy⟩

/-- 面積の積分 ∫ y dx の原始関数：
(1/6)sin³2t + t/4 - (3/16)sin 2t + (1/16)sin 4t - (1/48)sin 6t。 -/
theorem hasDerivAt_antideriv (t : ℝ) :
    HasDerivAt (fun t ↦ 1 / 6 * Real.sin (2 * t) ^ 3 + 1 / 4 * t - 3 / 16 * Real.sin (2 * t) +
        1 / 16 * Real.sin (4 * t) - 1 / 48 * Real.sin (6 * t))
      (-(Real.cos (2 * t) * Real.sin t) *
        (-(2 * Real.sin (2 * t) * Real.cos t) - Real.cos (2 * t) * Real.sin t)) t := by
  have hs (k : ℝ) : HasDerivAt (fun t ↦ Real.sin (k * t)) (Real.cos (k * t) * k) t := by
    simpa using ((hasDerivAt_id t).const_mul k).sin
  refine (((((((hs 2).pow 3).const_mul (1 / 6)).add ((hasDerivAt_id t).const_mul (1 / 4))).sub
    ((hs 2).const_mul (3 / 16))).add ((hs 4).const_mul (1 / 16))).sub
      ((hs 6).const_mul (1 / 48))).congr_deriv ?_
  -- c = cos 2t とおくと，cos 4t = 2c² - 1，cos 6t = 4c³ - 3c，2 sin t cos t = sin 2t，
  -- sin²t = (1 - c)/2
  have h₄ : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  have h₆ : Real.cos (6 * t) = 4 * Real.cos (2 * t) ^ 3 - 3 * Real.cos (2 * t) := by
    rw [← Real.cos_three_mul]
    ring_nf
  have h₂ := Real.sin_two_mul t
  have h₁ : Real.sin t ^ 2 = (1 - Real.cos (2 * t)) / 2 := by
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  rw [h₄, h₆]
  push_cast
  linear_combination Real.sin (2 * t) * Real.cos (2 * t) * h₂ -
    Real.cos (2 * t) ^ 2 * h₁

/-- (3) 別解（媒介変数）：C の極方程式は (ネ) r = cos 2θ で，θ の動く範囲は (ノ) 0 ≤ θ ≤ π/4。
曲線 C と x 軸で囲まれた部分の面積は，C を (cos 2θ cos θ, cos 2θ sin θ) と表して ∫ y dx を計算
すると (ハ) π/16。 -/
theorem part3 :
    C = {p | ∃ r θ : ℝ, p = polar r θ ∧ r = Real.cos (2 * θ) ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 4} ∧
      (volume region).toReal = Real.pi / 16 := by
  refine ⟨C_eq, ?_⟩
  rw [region_eq_param, NyushiMath.area_param (by linarith [Real.pi_pos]) (by fun_prop)
      (fun t _ ↦ hasDerivAt_x t) (fun t ht ↦ deriv_x_pos ht) (by fun_prop)
      (fun t ht ↦ (mem_C_param ht).1.1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_antideriv t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h₂ : Real.sin (2 * -(Real.pi / 4)) = -1 := by
    rw [show 2 * -(Real.pi / 4) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  have h₄ : Real.sin (4 * -(Real.pi / 4)) = 0 := by
    rw [show 4 * -(Real.pi / 4) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  have h₆ : Real.sin (6 * -(Real.pi / 4)) = 1 := by
    rw [show 6 * -(Real.pi / 4) = Real.pi / 2 - 2 * Real.pi by ring, Real.sin_sub_two_pi,
      Real.sin_pi_div_two]
  rw [h₂, h₄, h₆]
  simp only [mul_zero, Real.sin_zero]
  ring

end Alt.Parametric

end NyushiMath.Keio.Y2026.SciEng.Problem05
