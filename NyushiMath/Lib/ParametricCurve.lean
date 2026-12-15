module

public import Mathlib

/-!
# 媒介変数表示の曲線のグラフ表示

受験数学で（媒介変数表示の曲線で囲まれた面積を ∫ x dy の置換積分で求めるときに）暗黙に
前提されるが Mathlib に（その形では）ないもの。

- 媒介変数表示の曲線 (x(θ), y(θ))（a ≤ θ ≤ b，x，y は連続）で y が狭義単調なら，曲線は連続関数 X
  のグラフ x = X(y) になる。

Mathlib には ℝ 全体で狭義単調かつ全射な関数の順序同型 `StrictMono.orderIsoOfSurjective` があり，
その逆関数の連続性（`OrderIso.continuous`）から X を作る。
-/

@[expose] public section

namespace NyushiMath

open Set Filter

/-- 媒介変数表示の曲線のグラフ表示：a ≤ θ ≤ b で x(θ)，y(θ) が連続で y が狭義単調増加なら，
連続関数 X があって x(θ) = X(y(θ))（曲線は x = X(y) のグラフ）。
（y を [a, b] の外へ傾き 1 の直線で延ばして ℝ から ℝ への順序同型を作り，その逆関数で θ を y の
関数とみる。） -/
theorem exists_continuous_comp_eq_of_strictMonoOn {x y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hmono : StrictMonoOn y (Icc a b)) :
    ∃ X : ℝ → ℝ, Continuous X ∧ ∀ θ ∈ Icc a b, X (y θ) = x θ := by
  -- θ を [a, b] に切り詰める c
  set c : ℝ → ℝ := fun θ ↦ max a (min θ b) with hc_def
  have hc_cont : Continuous c := by simp only [hc_def]; fun_prop
  have hc : ∀ θ, c θ ∈ Icc a b := fun θ ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hc_id : ∀ θ ∈ Icc a b, c θ = θ := fun θ hθ ↦ by
    simp only [hc_def, min_eq_left hθ.2, max_eq_right hθ.1]
  have hc_le : ∀ θ θ', θ ≤ θ' → c θ ≤ c θ' ∧ c θ' - c θ ≤ θ' - θ := by
    intro θ θ' h
    simp only [hc_def, max_def, min_def]
    constructor <;> split_ifs <;> linarith
  -- y を [a, b] の外へ傾き 1 の直線でのばした連続な狭義単調増加関数 g
  set g : ℝ → ℝ := fun θ ↦ y (c θ) + (θ - c θ) with hg_def
  have hg_cont : Continuous g :=
    (hy.comp_continuous hc_cont hc).add (continuous_id.sub hc_cont)
  have hg_mono : StrictMono g := by
    intro θ θ' h
    obtain ⟨h₁, h₂⟩ := hc_le θ θ' h.le
    rcases h₁.lt_or_eq with h' | h'
    · have := hmono (hc θ) (hc θ') h'
      simp only [hg_def]
      linarith
    · simp only [hg_def, h']
      linarith
  have hbound : ∀ θ, y a + (θ - b) ≤ g θ ∧ g θ ≤ y b + (θ - a) := fun θ ↦ by
    have h₁ := hmono.monotoneOn ⟨le_rfl, hab⟩ (hc θ) (hc θ).1
    have h₂ := hmono.monotoneOn (hc θ) ⟨hab, le_rfl⟩ (hc θ).2
    obtain ⟨h₃, h₄⟩ := hc θ
    simp only [hg_def]
    constructor <;> linarith
  have hsurj : Function.Surjective g := hg_cont.surjective
    (tendsto_atTop_mono (fun θ ↦ (hbound θ).1)
      (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)))
    (tendsto_atBot_mono (fun θ ↦ (hbound θ).2)
      (tendsto_atBot_add_const_left _ _ (tendsto_atBot_add_const_right _ _ tendsto_id)))
  set G := StrictMono.orderIsoOfSurjective g hg_mono hsurj
  refine ⟨fun t ↦ x (c (G.symm t)),
    (hx.comp_continuous hc_cont hc).comp G.symm.continuous, fun θ hθ ↦ ?_⟩
  have : G θ = y θ := by
    rw [StrictMono.coe_orderIsoOfSurjective]
    simp only [hg_def, hc_id θ hθ, sub_self, add_zero]
  simp only [← this, OrderIso.symm_apply_apply, hc_id θ hθ]

/-- 媒介変数表示の曲線のグラフ表示（y が減少する場合）：a ≤ θ ≤ b で x(θ)，y(θ) が連続で y が
狭義単調減少なら，連続関数 X があって x(θ) = X(y(θ))。
`exists_continuous_comp_eq_of_strictMonoOn` を -y に使う。 -/
theorem exists_continuous_comp_eq_of_strictAntiOn {x y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hanti : StrictAntiOn y (Icc a b)) :
    ∃ X : ℝ → ℝ, Continuous X ∧ ∀ θ ∈ Icc a b, X (y θ) = x θ := by
  obtain ⟨X, hX, hXy⟩ := exists_continuous_comp_eq_of_strictMonoOn hab hx hy.neg
    (fun s hs t ht hst ↦ neg_lt_neg (hanti hs ht hst))
  exact ⟨fun t ↦ X (-t), hX.comp continuous_neg, hXy⟩

end NyushiMath
