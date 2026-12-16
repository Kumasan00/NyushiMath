module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Vieta

/-!
# 東北大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Humanities.Problem04

open MeasureTheory

/-- 曲線 y = x(x - 2)²。 -/
def curve : Set (ℝ × ℝ) := {p | p.2 = p.1 * (p.1 - 2) ^ 2}

/-- 放物線 y = kx²。 -/
def parabola (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = k * p.1 ^ 2}

/-- 曲線と放物線で囲まれた部分：平面から2曲線を除いた集合の連結成分のうち，有界なものの閉包
（囲まれた部分は境界を含む）の全体。 -/
def parts (k : ℝ) : Set (Set (ℝ × ℝ)) :=
  {U | ∃ p ∈ (curve ∪ parabola k)ᶜ,
    Bornology.IsBounded (connectedComponentIn (curve ∪ parabola k)ᶜ p) ∧
      U = closure (connectedComponentIn (curve ∪ parabola k)ᶜ p)}

/-- 問いの対象：囲まれた部分の面積がすべて等しい（2つの部分の面積が等しい）という k の条件。 -/
def EqualAreas (k : ℝ) : Prop := ∀ U ∈ parts k, ∀ V ∈ parts k, volume U = volume V

/-- x(x - 2)² = kx² の x ≠ 0 の解を与える2次方程式 x² - (4 + k)x + 4 = 0 は，判別式
(4 + k)² - 16 = k² + 8k > 0 より相異なる2つの実数解をもつ。 -/
theorem exists_ne_roots {k : ℝ} (hk : 0 < k) :
    ∃ α β : ℝ, α ≠ β ∧ α ^ 2 - (4 + k) * α + 4 = 0 ∧ β ^ 2 - (4 + k) * β + 4 = 0 := by
  have hD : 0 < discrim 1 (-(4 + k)) (4 : ℝ) := by
    rw [discrim]
    nlinarith
  have hs : discrim 1 (-(4 + k)) (4 : ℝ) = Real.sqrt (discrim 1 (-(4 + k)) 4) *
      Real.sqrt (discrim 1 (-(4 + k)) 4) := (Real.mul_self_sqrt hD.le).symm
  have hspos := Real.sqrt_pos.2 hD
  have hroot := quadratic_eq_zero_iff one_ne_zero hs
  refine ⟨(-(-(4 + k)) + Real.sqrt (discrim 1 (-(4 + k)) 4)) / (2 * 1),
    (-(-(4 + k)) - Real.sqrt (discrim 1 (-(4 + k)) 4)) / (2 * 1), ?_, ?_, ?_⟩
  · intro h
    linarith
  · linear_combination (hroot _).2 (Or.inl rfl)
  · linear_combination (hroot _).2 (Or.inr rfl)

/-- 解と係数の関係：x² - (4 + k)x + 4 = 0 の相異なる2解 α，β について α + β = 4 + k，αβ = 4。 -/
theorem sum_prod_of_roots {k α β : ℝ} (hαβ : α ≠ β) (hα : α ^ 2 - (4 + k) * α + 4 = 0)
    (hβ : β ^ 2 - (4 + k) * β + 4 = 0) : α + β = 4 + k ∧ α * β = 4 := by
  obtain ⟨hsum, hprod⟩ := NyushiMath.vieta_quadratic (a := (1 : ℝ)) (b := -(4 + k)) (c := 4)
    one_ne_zero hαβ (by linear_combination hα) (by linear_combination hβ)
  rw [neg_neg, div_one] at hsum
  rw [div_one] at hprod
  exact ⟨hsum, hprod⟩

/-- 交点の x 座標：x(x - 2)² = kx² の x ≠ 0 の解は x² - (4 + k)x + 4 = 0 の2解 α，β で，
0 < α < β，α + β = 4 + k，αβ = 4。 -/
theorem exists_roots {k : ℝ} (hk : 0 < k) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ α + β = 4 + k ∧ α * β = 4 := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ne_roots hk
  obtain ⟨hsum, hprod⟩ := sum_prod_of_roots hab ha hb
  -- 和 4 + k と積 4 がともに正なので，2解はともに正
  have ha₀ : 0 < a := lt_of_not_ge fun h ↦ by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ b + a)]
  have hb₀ : 0 < b := by nlinarith
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, ha₀, h, hsum, hprod⟩
  · exact ⟨b, a, hb₀, h, by linarith, by linarith⟩

/-- 2曲線の差：x(x - 2)² - kx² = x(x - α)(x - β)（α + β = 4 + k，αβ = 4）。 -/
theorem sub_eq {k α β : ℝ} (hsum : α + β = 4 + k) (hprod : α * β = 4) (x : ℝ) :
    x * (x - 2) ^ 2 - k * x ^ 2 = x * (x - α) * (x - β) := by
  have hk : k = α + β - 4 := by linarith
  subst hk
  linear_combination (-x) * hprod

/-- 曲線上にも放物線上にもない点は，y ≠ x(x - 2)² かつ y ≠ kx² を満たす点。 -/
theorem mem_compl_iff {k : ℝ} {p : ℝ × ℝ} :
    p ∈ (curve ∪ parabola k)ᶜ ↔ p.2 ≠ p.1 * (p.1 - 2) ^ 2 ∧ p.2 ≠ k * p.1 ^ 2 := by
  simp [curve, parabola]

/-- 0 < x < α で kx² < y < x(x - 2)² の部分の点 p について，p を含む連結成分はこの部分自身。 -/
theorem connectedComponentIn_eq_left {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) {p : ℝ × ℝ}
    (hp : p ∈ regionBetween (fun x ↦ k * x ^ 2) (fun x ↦ x * (x - 2) ^ 2) (Set.Ioo 0 α)) :
    connectedComponentIn (curve ∪ parabola k)ᶜ p =
      regionBetween (fun x ↦ k * x ^ 2) (fun x ↦ x * (x - 2) ^ 2) (Set.Ioo 0 α) := by
  have hf := sub_eq hsum hprod
  apply NyushiMath.connectedComponentIn_eq_regionBetween (by fun_prop) (by fun_prop)
  · intro x hx
    have := hf x
    have : 0 < x * (x - α) * (x - β) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx.1 (by linarith [hx.2]))
        (by linarith [hx.2])
    linarith
  · rintro ⟨x, y⟩ ⟨-, h₁, h₂⟩
    rw [mem_compl_iff]
    exact ⟨h₂.ne, h₁.ne'⟩
  · rintro ⟨x, y⟩ ⟨hx₀, hxα⟩ ⟨h₁, h₂⟩ hq
    rw [mem_compl_iff] at hq
    obtain ⟨hg, hh⟩ := hq
    simp only at hx₀ hxα h₁ h₂ hg hh
    refine ⟨⟨?_, ?_⟩, lt_of_le_of_ne h₁ (Ne.symm hh), lt_of_le_of_ne h₂ hg⟩
    · rcases eq_or_lt_of_le hx₀ with rfl | hx₀
      · exact absurd (by linarith : y = 0 * (0 - 2) ^ 2) hg
      · exact hx₀
    · rcases eq_or_lt_of_le hxα with rfl | hxα
      · have := hf x
        simp only [sub_self, mul_zero, zero_mul] at this
        exact absurd (by linarith : y = x * (x - 2) ^ 2) hg
      · exact hxα
  · exact hp

/-- α < x < β で x(x - 2)² < y < kx² の部分の点 p について，p を含む連結成分はこの部分自身。 -/
theorem connectedComponentIn_eq_right {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) {p : ℝ × ℝ}
    (hp : p ∈ regionBetween (fun x ↦ x * (x - 2) ^ 2) (fun x ↦ k * x ^ 2) (Set.Ioo α β)) :
    connectedComponentIn (curve ∪ parabola k)ᶜ p =
      regionBetween (fun x ↦ x * (x - 2) ^ 2) (fun x ↦ k * x ^ 2) (Set.Ioo α β) := by
  have hf := sub_eq hsum hprod
  apply NyushiMath.connectedComponentIn_eq_regionBetween (by fun_prop) (by fun_prop)
  · intro x hx
    have := hf x
    have : x * (x - α) * (x - β) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by linarith [hx.1]) (by linarith [hx.1]))
        (by linarith [hx.2])
    linarith
  · rintro ⟨x, y⟩ ⟨-, h₁, h₂⟩
    rw [mem_compl_iff]
    exact ⟨h₁.ne', h₂.ne⟩
  · rintro ⟨x, y⟩ ⟨hxα, hxβ⟩ ⟨h₁, h₂⟩ hq
    rw [mem_compl_iff] at hq
    obtain ⟨hg, hh⟩ := hq
    simp only at hxα hxβ h₁ h₂ hg hh
    refine ⟨⟨?_, ?_⟩, lt_of_le_of_ne h₁ (Ne.symm hg), lt_of_le_of_ne h₂ hh⟩
    · rcases eq_or_lt_of_le hxα with rfl | hxα
      · have := hf α
        simp only [sub_self, mul_zero, zero_mul] at this
        exact absurd (by linarith : y = α * (α - 2) ^ 2) hg
      · exact hxα
    · rcases eq_or_lt_of_le hxβ with rfl | hxβ
      · have := hf x
        simp only [sub_self, mul_zero] at this
        exact absurd (by linarith : y = x * (x - 2) ^ 2) hg
      · exact hxβ
  · exact hp

/-- 上の2つの部分のどちらにも入らない点 p（曲線上にも放物線上にもない）について，p を含む連結成分は
有界でない：2曲線より上なら上向き，下なら下向きの半直線，x < 0 で2曲線の間なら左へ，x > β で
2曲線の間なら右へ，2曲線の間を通る道がとれる。 -/
theorem not_isBounded {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) {p : ℝ × ℝ} (hp : p ∈ (curve ∪ parabola k)ᶜ)
    (h₁ : p ∉ regionBetween (fun x ↦ k * x ^ 2) (fun x ↦ x * (x - 2) ^ 2) (Set.Ioo 0 α))
    (h₂ : p ∉ regionBetween (fun x ↦ x * (x - 2) ^ 2) (fun x ↦ k * x ^ 2) (Set.Ioo α β)) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve ∪ parabola k)ᶜ p) := by
  obtain ⟨x, y⟩ := p
  rw [mem_compl_iff] at hp
  obtain ⟨hg, hh⟩ := hp
  simp only at hg hh
  have hf := sub_eq hsum hprod
  rcases lt_or_gt_of_ne hg with hg | hg <;> rcases lt_or_gt_of_ne hh with hh | hh
  · -- 2曲線より下：下向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_path (fun t ↦ (x, y - t))
      (by fun_prop) (by simp) (fun t ht ↦ ?_)
      (fun C ↦ ⟨|C| + |y| + 1, by positivity, Or.inr ?_⟩)
    · rw [mem_compl_iff]
      exact ⟨(by linarith : y - t < _).ne, (by linarith : y - t < _).ne⟩
    · change C < |y - (|C| + |y| + 1)|
      rw [lt_abs]
      right
      linarith [le_abs_self C, le_abs_self y]
  · -- kx² < y < x(x - 2)²：x > β なら右へ
    have hpos : 0 < x * (x - α) * (x - β) := by rw [← hf]; linarith
    rcases le_or_gt x 0 with hx0 | hx0
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hx0 (by linarith : x - α ≤ 0)]
    rcases lt_or_ge x α with hxα | hxα
    · exact absurd ⟨⟨hx0, hxα⟩, hh, hg⟩ h₁
    rcases le_or_gt x β with hxβ | hxβ
    · nlinarith [mul_nonneg hx0.le (by linarith : 0 ≤ x - α)]
    set s := (y - k * x ^ 2) / (x * (x - 2) ^ 2 - k * x ^ 2) with hs
    have hd : 0 < x * (x - 2) ^ 2 - k * x ^ 2 := by linarith
    have hs₀ : 0 < s := div_pos (by linarith) hd
    have hs₁ : s < 1 := by rw [hs, div_lt_one hd]; linarith
    refine NyushiMath.not_isBounded_connectedComponentIn_of_path
      (fun t ↦ (x + t, k * (x + t) ^ 2 +
        s * ((x + t) * (x + t - 2) ^ 2 - k * (x + t) ^ 2))) (by fun_prop) ?_ (fun t ht ↦ ?_)
      (fun C ↦ ⟨|C| + |x| + 1, by positivity, Or.inl ?_⟩)
    · simp only [add_zero, Prod.mk.injEq, true_and]
      rw [hs, div_mul_cancel₀ _ hd.ne']
      ring
    · have hD : 0 < (x + t) * (x + t - 2) ^ 2 - k * (x + t) ^ 2 := by
        rw [hf]
        exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      rw [mem_compl_iff]
      simp only
      constructor
      · nlinarith [mul_pos (sub_pos.2 hs₁) hD]
      · nlinarith [mul_pos hs₀ hD]
    · rw [lt_abs]
      left
      linarith [le_abs_self C, neg_abs_le x]
  · -- x(x - 2)² < y < kx²：x < 0 なら左へ
    have hneg : x * (x - α) * (x - β) < 0 := by rw [← hf]; linarith
    rcases lt_or_ge x 0 with hx0 | hx0
    · set s := (y - x * (x - 2) ^ 2) / (k * x ^ 2 - x * (x - 2) ^ 2) with hs
      have hd : 0 < k * x ^ 2 - x * (x - 2) ^ 2 := by linarith
      have hs₀ : 0 < s := div_pos (by linarith) hd
      have hs₁ : s < 1 := by rw [hs, div_lt_one hd]; linarith
      refine NyushiMath.not_isBounded_connectedComponentIn_of_path
        (fun t ↦ (x - t, (x - t) * (x - t - 2) ^ 2 +
          s * (k * (x - t) ^ 2 - (x - t) * (x - t - 2) ^ 2))) (by fun_prop) ?_ (fun t ht ↦ ?_)
        (fun C ↦ ⟨|C| + |x| + 1, by positivity, Or.inl ?_⟩)
      · simp only [sub_zero, Prod.mk.injEq, true_and]
        rw [hs, div_mul_cancel₀ _ hd.ne']
        ring
      · have hD : 0 < k * (x - t) ^ 2 - (x - t) * (x - t - 2) ^ 2 := by
          have := hf (x - t)
          have : (x - t) * (x - t - α) * (x - t - β) < 0 :=
            mul_neg_of_pos_of_neg
              (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
          linarith
        rw [mem_compl_iff]
        simp only
        constructor
        · nlinarith [mul_pos hs₀ hD]
        · nlinarith [mul_pos (sub_pos.2 hs₁) hD]
      · rw [lt_abs]
        right
        linarith [le_abs_self C, le_abs_self x]
    rcases le_or_gt x α with hxα | hxα
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : x - α ≤ 0) (by linarith : x - β ≤ 0),
        mul_nonneg hx0 (mul_nonneg_of_nonpos_of_nonpos (by linarith : x - α ≤ 0)
          (by linarith : x - β ≤ 0))]
    rcases lt_or_ge x β with hxβ | hxβ
    · exact absurd ⟨⟨hxα, hxβ⟩, hg, hh⟩ h₂
    · nlinarith [mul_nonneg (mul_nonneg hx0 (by linarith : 0 ≤ x - α)) (by linarith : 0 ≤ x - β)]
  · -- 2曲線より上：上向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_path (fun t ↦ (x, y + t))
      (by fun_prop) (by simp) (fun t ht ↦ ?_)
      (fun C ↦ ⟨|C| + |y| + 1, by positivity, Or.inr ?_⟩)
    · rw [mem_compl_iff]
      exact ⟨(by linarith : _ < y + t).ne', (by linarith : _ < y + t).ne'⟩
    · rw [lt_abs]
      left
      linarith [le_abs_self C, neg_abs_le y]

/-- 0 < x < α の部分の点 (α/2, (g + h)/2)（g，h は x = α/2 での2曲線の y 座標）。 -/
theorem mem_left {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) :
    (α / 2, (α / 2 * (α / 2 - 2) ^ 2 + k * (α / 2) ^ 2) / 2) ∈
      regionBetween (fun x ↦ k * x ^ 2) (fun x ↦ x * (x - 2) ^ 2) (Set.Ioo 0 α) := by
  have := sub_eq hsum hprod (α / 2)
  have : 0 < α / 2 * (α / 2 - α) * (α / 2 - β) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  exact ⟨⟨by linarith, by linarith⟩, by simp only; linarith, by simp only; linarith⟩

/-- α < x < β の部分の点 ((α + β)/2, (g + h)/2)（g，h は x = (α + β)/2 での2曲線の y 座標）。 -/
theorem mem_right {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) :
    ((α + β) / 2, ((α + β) / 2 * ((α + β) / 2 - 2) ^ 2 + k * ((α + β) / 2) ^ 2) / 2) ∈
      regionBetween (fun x ↦ x * (x - 2) ^ 2) (fun x ↦ k * x ^ 2) (Set.Ioo α β) := by
  have := sub_eq hsum hprod ((α + β) / 2)
  have : (α + β) / 2 * ((α + β) / 2 - α) * ((α + β) / 2 - β) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  exact ⟨⟨by linarith, by linarith⟩, by simp only; linarith, by simp only; linarith⟩

/-- 0 < x < α では放物線が曲線より下：x(x - 2)² - kx² = x(x - α)(x - β) > 0。 -/
theorem parabola_lt_curve {k α β x : ℝ} (hαβ : α < β) (hsum : α + β = 4 + k) (hprod : α * β = 4)
    (hx : x ∈ Set.Ioo 0 α) : k * x ^ 2 < x * (x - 2) ^ 2 := by
  have := sub_eq hsum hprod x
  have : 0 < x * (x - α) * (x - β) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx.1 (by linarith [hx.2])) (by linarith [hx.2])
  linarith

/-- α < x < β では曲線が放物線より下：x(x - 2)² - kx² = x(x - α)(x - β) < 0。 -/
theorem curve_lt_parabola {k α β x : ℝ} (hα : 0 < α) (hsum : α + β = 4 + k) (hprod : α * β = 4)
    (hx : x ∈ Set.Ioo α β) : x * (x - 2) ^ 2 < k * x ^ 2 := by
  have := sub_eq hsum hprod x
  have : x * (x - α) * (x - β) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by linarith [hx.1]) (by linarith [hx.1])) (by linarith [hx.2])
  linarith

/-- 曲線と放物線で囲まれた部分は，0 ≤ x ≤ α で kx² ≤ y ≤ x(x - 2)² の部分と，
α ≤ x ≤ β で x(x - 2)² ≤ y ≤ kx² の部分の2つ。 -/
theorem parts_eq {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) :
    parts k = {{p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc (k * p.1 ^ 2) (p.1 * (p.1 - 2) ^ 2)},
      {p | p.1 ∈ Set.Icc α β ∧ p.2 ∈ Set.Icc (p.1 * (p.1 - 2) ^ 2) (k * p.1 ^ 2)}} := by
  have hRS₁ : regionBetween (fun x ↦ k * x ^ 2) (fun x ↦ x * (x - 2) ^ 2) (Set.Ioo 0 α) ⊆
      (curve ∪ parabola k)ᶜ := by
    rintro ⟨x, y⟩ ⟨-, h₁, h₂⟩
    rw [mem_compl_iff]
    exact ⟨h₂.ne, h₁.ne'⟩
  have hRS₂ : regionBetween (fun x ↦ x * (x - 2) ^ 2) (fun x ↦ k * x ^ 2) (Set.Ioo α β) ⊆
      (curve ∪ parabola k)ᶜ := by
    rintro ⟨x, y⟩ ⟨-, h₁, h₂⟩
    rw [mem_compl_iff]
    exact ⟨h₁.ne', h₂.ne⟩
  rw [← NyushiMath.closure_regionBetween (by fun_prop) (by fun_prop) hα
      fun x hx ↦ parabola_lt_curve hαβ hsum hprod hx,
    ← NyushiMath.closure_regionBetween (by fun_prop) (by fun_prop) hαβ
      fun x hx ↦ curve_lt_parabola hα hsum hprod hx]
  ext U
  constructor
  · rintro ⟨p, hp, hb, rfl⟩
    by_cases hp₁ : p ∈
        regionBetween (fun x ↦ k * x ^ 2) (fun x ↦ x * (x - 2) ^ 2) (Set.Ioo 0 α)
    · exact Or.inl (congrArg closure (connectedComponentIn_eq_left hα hαβ hsum hprod hp₁))
    by_cases hp₂ : p ∈
        regionBetween (fun x ↦ x * (x - 2) ^ 2) (fun x ↦ k * x ^ 2) (Set.Ioo α β)
    · exact Or.inr (congrArg closure (connectedComponentIn_eq_right hα hαβ hsum hprod hp₂))
    exact absurd hb (not_isBounded hα hαβ hsum hprod hp hp₁ hp₂)
  · rintro (rfl | rfl)
    · have hp := mem_left hα hαβ hsum hprod
      refine ⟨_, hRS₁ hp, ?_⟩
      rw [connectedComponentIn_eq_left hα hαβ hsum hprod hp]
      exact ⟨NyushiMath.isBounded_regionBetween (by fun_prop) (by fun_prop) _ _, rfl⟩
    · have hp := mem_right hα hαβ hsum hprod
      refine ⟨_, hRS₂ hp, ?_⟩
      rw [connectedComponentIn_eq_right hα hαβ hsum hprod hp]
      exact ⟨NyushiMath.isBounded_regionBetween (by fun_prop) (by fun_prop) _ _, rfl⟩

/-- 2つの部分は異なる。 -/
theorem left_ne_right {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc (k * p.1 ^ 2) (p.1 * (p.1 - 2) ^ 2)} ≠
      {p | p.1 ∈ Set.Icc α β ∧ p.2 ∈ Set.Icc (p.1 * (p.1 - 2) ^ 2) (k * p.1 ^ 2)} := by
  intro h
  have hp := mem_left hα hαβ hsum hprod
  have hp' := h.subset ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
  linarith [hp'.1.1]

/-- k > 0 のとき，曲線と放物線で囲まれた部分はちょうど2つある。 -/
theorem parts_encard {k : ℝ} (hk : 0 < k) : (parts k).encard = 2 := by
  obtain ⟨α, β, hα, hαβ, hsum, hprod⟩ := exists_roots hk
  rw [parts_eq hα hαβ hsum hprod, Set.encard_pair (left_ne_right hα hαβ hsum hprod)]

/-- 0 ≤ x ≤ α の部分の面積は ∫_0^α x(x - α)(x - β) dx。 -/
theorem volume_left {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc (k * p.1 ^ 2) (p.1 * (p.1 - 2) ^ 2)} =
      ENNReal.ofReal (∫ x in (0 : ℝ)..α, x * (x - α) * (x - β)) := by
  have hc₁ : Continuous fun x : ℝ ↦ k * x ^ 2 := by fun_prop
  have hc₂ : Continuous fun x : ℝ ↦ x * (x - 2) ^ 2 := by fun_prop
  rw [← ENNReal.ofReal_toReal (NyushiMath.isBounded_between hc₁ hc₂ 0 α).measure_lt_top.ne,
    NyushiMath.area_between hc₁.measurable hc₂.measurable hα.le hc₁.integrableOn_Icc
      hc₂.integrableOn_Icc fun x hx ↦ ?_]
  · simp only [sub_eq hsum hprod]
  · have := sub_eq hsum hprod x
    have : 0 ≤ x * (x - α) * (x - β) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.1 (by linarith [hx.2]))
        (by linarith [hx.2])
    linarith

/-- α ≤ x ≤ β の部分の面積は ∫_α^β {-x(x - α)(x - β)} dx。 -/
theorem volume_right {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc α β ∧ p.2 ∈ Set.Icc (p.1 * (p.1 - 2) ^ 2) (k * p.1 ^ 2)} =
      ENNReal.ofReal (∫ x in α..β, -(x * (x - α) * (x - β))) := by
  have hc₁ : Continuous fun x : ℝ ↦ k * x ^ 2 := by fun_prop
  have hc₂ : Continuous fun x : ℝ ↦ x * (x - 2) ^ 2 := by fun_prop
  rw [← ENNReal.ofReal_toReal (NyushiMath.isBounded_between hc₂ hc₁ α β).measure_lt_top.ne,
    NyushiMath.area_between hc₂.measurable hc₁.measurable hαβ.le hc₂.integrableOn_Icc
      hc₁.integrableOn_Icc fun x hx ↦ ?_]
  · congr 2
    funext x
    linarith [sub_eq hsum hprod x]
  · have := sub_eq hsum hprod x
    have : x * (x - α) * (x - β) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hx.1]) (by linarith [hx.1]))
        (by linarith [hx.2])
    linarith

/-- ∫_0^β x(x - α)(x - β) dx = β³(2α - β)/12。 -/
theorem integral_eq (α β : ℝ) :
    ∫ x in (0 : ℝ)..β, x * (x - α) * (x - β) = β ^ 3 * (2 * α - β) / 12 := by
  have : (fun x : ℝ ↦ x * (x - α) * (x - β)) =
      fun x ↦ x ^ 3 - (α + β) * x ^ 2 + α * β * x := by
    funext x
    ring
  rw [this, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_id]
  ring

/-- 2つの部分の面積 S₁，S₂ が等しいのは，S₁ - S₂ = ∫_0^β x(x - α)(x - β) dx = 0 のとき。 -/
theorem equalAreas_iff {k α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hsum : α + β = 4 + k) (hprod : α * β = 4) :
    EqualAreas k ↔ ∫ x in (0 : ℝ)..β, x * (x - α) * (x - β) = 0 := by
  have hint (a b : ℝ) : IntervalIntegrable (fun x : ℝ ↦ x * (x - α) * (x - β)) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * (x - α) * (x - β)).intervalIntegrable a b
  -- 2つの部分の面積
  have h₁ : 0 ≤ ∫ x in (0 : ℝ)..α, x * (x - α) * (x - β) :=
    intervalIntegral.integral_nonneg hα.le fun x hx ↦
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.1 (by linarith [hx.2]))
        (by linarith [hx.2])
  have h₂ : 0 ≤ ∫ x in α..β, -(x * (x - α) * (x - β)) :=
    intervalIntegral.integral_nonneg hαβ.le fun x hx ↦
      neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith [hx.1]) (by linarith [hx.1])) (by linarith [hx.2]))
  have heq : EqualAreas k ↔
      volume {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc (k * p.1 ^ 2) (p.1 * (p.1 - 2) ^ 2)} =
        volume {p : ℝ × ℝ | p.1 ∈ Set.Icc α β ∧
          p.2 ∈ Set.Icc (p.1 * (p.1 - 2) ^ 2) (k * p.1 ^ 2)} := by
    rw [EqualAreas, parts_eq hα hαβ hsum hprod]
    constructor
    · intro h
      exact h _ (Or.inl rfl) _ (Or.inr rfl)
    · rintro h U (rfl | rfl) V (rfl | rfl)
      · rfl
      · exact h
      · exact h.symm
      · rfl
  rw [heq, volume_left hα hαβ hsum hprod, volume_right hα hαβ hsum hprod,
    ENNReal.ofReal_eq_ofReal_iff h₁ h₂, intervalIntegral.integral_neg, eq_neg_iff_add_eq_zero,
    intervalIntegral.integral_add_adjacent_intervals (hint 0 α) (hint α β)]

/-- 2つの部分の面積が等しくなるのは k = 3√2 - 4 のときに限る。 -/
theorem main {k : ℝ} (hk : 0 < k) : EqualAreas k ↔ k = 3 * Real.sqrt 2 - 4 := by
  obtain ⟨α, β, hα, hαβ, hsum, hprod⟩ := exists_roots hk
  -- 面積が等しい ⟺ ∫_0^β x(x - α)(x - β) dx = β³(2α - β)/12 = 0 ⟺ β = 2α
  rw [equalAreas_iff hα hαβ hsum hprod, integral_eq]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro h
    have hβ : β = 2 * α := by
      have : β ^ 3 * (2 * α - β) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (pow_pos (by linarith) 3).ne'
      · linarith
    -- αβ = 4 より α² = 2
    have hα2 : Real.sqrt 2 = α := (Real.sqrt_eq_iff_mul_self_eq_of_pos hα).2 (by nlinarith)
    linarith
  · intro hk'
    have hsum' : α + β = 3 * Real.sqrt 2 := by linarith
    -- α，β は x² - 3√2x + 4 = (x - √2)(x - 2√2) = 0 の2解
    have : (α - Real.sqrt 2) * (α - 2 * Real.sqrt 2) = 0 := by
      linear_combination α * hsum' - hprod + 2 * hs
    rcases mul_eq_zero.1 this with h | h
    · have hβ : β = 2 * α := by linarith
      rw [hβ]
      ring
    · linarith


namespace Alt.Elimination

/-- g(x) = x² - (4 + k)x + 4 は g(0) = 4 > 0，g(2) = -2k < 0，g(4 + k) = 4 > 0 を満たすので，
中間値の定理より g(x) = 0 は 0 < x < 2 と 2 < x の範囲に解を1つずつもつ。 -/
theorem exists_roots_around_two {k : ℝ} (hk : 0 < k) :
    ∃ α β : ℝ, 0 < α ∧ α < 2 ∧ 2 < β ∧
      α ^ 2 - (4 + k) * α + 4 = 0 ∧ β ^ 2 - (4 + k) * β + 4 = 0 := by
  have hc : Continuous fun x : ℝ ↦ x ^ 2 - (4 + k) * x + 4 := by fun_prop
  obtain ⟨α, ⟨hα₀, hα₂⟩, hα⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 2)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by norm_num; linarith, by norm_num⟩)
  obtain ⟨β, ⟨hβ₂, -⟩, hβ⟩ := intermediate_value_Ioo (by linarith : (2 : ℝ) ≤ 4 + k)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by norm_num; linarith, by ring_nf; norm_num⟩)
  exact ⟨α, β, hα₀, hα₂, hβ₂, hα, hβ⟩

/-- ∫_0^β {x(x - 2)² - kx²} dx = β⁴/4 - (k + 4)β³/3 + 2β²。 -/
theorem integral_sub_eq (k β : ℝ) :
    ∫ x in (0 : ℝ)..β, (x * (x - 2) ^ 2 - k * x ^ 2) =
      β ^ 4 / 4 - (k + 4) * β ^ 3 / 3 + 2 * β ^ 2 := by
  have : (fun x : ℝ ↦ x * (x - 2) ^ 2 - k * x ^ 2) =
      fun x ↦ x ^ 3 - (k + 4) * x ^ 2 + 4 * x := by
    funext x
    ring
  rw [this, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_id]
  ring

/-- 面積の条件 β⁴/4 - (k + 4)β³/3 + 2β² = 0 と g(β) = β² - (4 + k)β + 4 = 0 から k を消去すると
β² = 8。 -/
theorem sq_eq_eight {k β : ℝ} (hβ : β ≠ 0)
    (h : β ^ 4 / 4 - (k + 4) * β ^ 3 / 3 + 2 * β ^ 2 = 0) (hg : β ^ 2 - (4 + k) * β + 4 = 0) :
    β ^ 2 = 8 := by
  -- β² ≠ 0 で割って β²/4 - (k + 4)β/3 + 2 = 0
  have h₁ : β ^ 2 / 4 - (k + 4) * β / 3 + 2 = 0 := by
    have : β ^ 2 * (β ^ 2 / 4 - (k + 4) * β / 3 + 2) = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hβ)
  linear_combination 4 * hg - 12 * h₁

/-- β > 0，β² = 8 のとき β = 2√2 で，g(β) = 0 に代入して k = 3√2 - 4。 -/
theorem k_eq {k β : ℝ} (hβ : 0 < β) (h8 : β ^ 2 = 8) (hg : β ^ 2 - (4 + k) * β + 4 = 0) :
    k = 3 * Real.sqrt 2 - 4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hβ' : β = 2 * Real.sqrt 2 := by
    have : (β - 2 * Real.sqrt 2) * (β + 2 * Real.sqrt 2) = 0 := by
      linear_combination h8 - 4 * hs
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by positivity))
  subst hβ'
  linear_combination (-Real.sqrt 2 / 4) * hg + (Real.sqrt 2 - (k + 4) / 2) * hs

/-- k = 3√2 - 4 のとき，g(β) = (β - √2)(β - 2√2) = 0 と β > 2 より β = 2√2 で，
β⁴/4 - (k + 4)β³/3 + 2β² = 0。 -/
theorem eq_zero_of_k_eq {k β : ℝ} (hβ : 2 < β) (hg : β ^ 2 - (4 + k) * β + 4 = 0)
    (hk : k = 3 * Real.sqrt 2 - 4) : β ^ 4 / 4 - (k + 4) * β ^ 3 / 3 + 2 * β ^ 2 = 0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  subst hk
  have hβ' : β = 2 * Real.sqrt 2 := by
    have : (β - Real.sqrt 2) * (β - 2 * Real.sqrt 2) = 0 := by linear_combination hg + 2 * hs
    have : β - Real.sqrt 2 ≠ 0 := by nlinarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 ‹_›).resolve_left this)
  subst hβ'
  linear_combination (-4 * Real.sqrt 2 ^ 2) * hs

/-- 別解（中間値の定理と文字の消去）：2つの部分の面積が等しくなるのは k = 3√2 - 4 のときに限る。 -/
theorem main {k : ℝ} (hk : 0 < k) : EqualAreas k ↔ k = 3 * Real.sqrt 2 - 4 := by
  obtain ⟨α, β, hα, hα₂, hβ₂, hgα, hgβ⟩ := exists_roots_around_two hk
  -- 因数定理（解と係数の関係）より x(x - 2)² - kx² = x(x - α)(x - β)
  obtain ⟨hsum, hprod⟩ := sum_prod_of_roots (by linarith : α ≠ β) hgα hgβ
  -- 面積が等しい ⟺ ∫_0^β {x(x - 2)² - kx²} dx = 0
  rw [equalAreas_iff hα (by linarith) hsum hprod]
  simp only [← sub_eq hsum hprod]
  rw [integral_sub_eq]
  constructor
  · intro h
    exact k_eq (by linarith) (sq_eq_eight (by linarith) h hgβ) hgβ
  · exact eq_zero_of_k_eq hβ₂ hgβ

end Alt.Elimination

end NyushiMath.Tohoku.Y2025.Humanities.Problem04
