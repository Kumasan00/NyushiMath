module

public import Mathlib

/-!
# グラフと直線

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 2直線の一致：直線 y = m₁x + c₁ と y = m₂x + c₂ が一致する ⟺ m₁ = m₂ かつ c₁ = c₂。
  点傾き形 y = m(x - t) + d（同じ t の接線どうしの比較）と，`EuclideanSpace ℝ (Fin 2)` の形。
- グラフの共有点：2曲線 y = f(x)，y = g(x) の共有点は，方程式 f(x) = g(x) の解 x に対する
  点 (x, f(x)) で，共有点の個数は方程式 f(x) = g(x) の実数解の個数に等しい。
  曲線 y = f(x) の x の範囲を s に限った形。

直線・曲線は点集合 `{X : ℝ × ℝ | X.2 = m * X.1 + c}` で書く。
-/

@[expose] public section

namespace NyushiMath

/-! ### 2直線の一致 -/

/-- 2直線の一致：直線 y = m₁x + c₁ と y = m₂x + c₂ が一致する ⟺ m₁ = m₂ かつ c₁ = c₂
（直線上の2点 (0, c₁)，(1, m₁ + c₁) がもう一方の直線上にある）。 -/
theorem line_eq_line_iff {m₁ c₁ m₂ c₂ : ℝ} :
    {X : ℝ × ℝ | X.2 = m₁ * X.1 + c₁} = {X | X.2 = m₂ * X.1 + c₂} ↔ m₁ = m₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have h₀ : ((0 : ℝ), c₁) ∈ {X : ℝ × ℝ | X.2 = m₂ * X.1 + c₂} := h ▸ by simp
    have h₁ : ((1 : ℝ), m₁ + c₁) ∈ {X : ℝ × ℝ | X.2 = m₂ * X.1 + c₂} := h ▸ by simp
    simp only [Set.mem_ofPred_eq] at h₀ h₁
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- 2直線の一致（点傾き形）：直線 y = m₁(x - t) + d₁ と y = m₂(x - t) + d₂ が一致する ⟺
m₁ = m₂ かつ d₁ = d₂。x = t における2曲線の接線の一致に使う（直線上の2点 (t, d₁)，
(t + 1, m₁ + d₁) がもう一方の直線上にある）。 -/
theorem line_eq_line_iff_point_slope {m₁ d₁ m₂ d₂ t : ℝ} :
    {X : ℝ × ℝ | X.2 = m₁ * (X.1 - t) + d₁} = {X | X.2 = m₂ * (X.1 - t) + d₂} ↔
      m₁ = m₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    have h₀ : (t, d₁) ∈ {X : ℝ × ℝ | X.2 = m₂ * (X.1 - t) + d₂} := h ▸ by simp
    have h₁ : (t + 1, m₁ + d₁) ∈ {X : ℝ × ℝ | X.2 = m₂ * (X.1 - t) + d₂} := h ▸ by simp
    simp only [Set.mem_ofPred_eq, sub_self, mul_zero, zero_add, add_sub_cancel_left,
      mul_one] at h₀ h₁
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- 2直線の一致（`EuclideanSpace ℝ (Fin 2)`）：直線 y = m₁x + c₁ と y = m₂x + c₂ が一致する ⟺
m₁ = m₂ かつ c₁ = c₂。`line_eq_line_iff` を `EuclideanSpace ℝ (Fin 2)` の点で書いたもの。 -/
theorem line_eq_line_iff_fin_two {m₁ c₁ m₂ c₂ : ℝ} :
    {X : EuclideanSpace ℝ (Fin 2) | X 1 = m₁ * X 0 + c₁} = {X | X 1 = m₂ * X 0 + c₂} ↔
      m₁ = m₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    have h₀ : !₂[(0 : ℝ), c₁] ∈ {X : EuclideanSpace ℝ (Fin 2) | X 1 = m₂ * X 0 + c₂} :=
      h ▸ by simp
    have h₁ : !₂[(1 : ℝ), m₁ + c₁] ∈ {X : EuclideanSpace ℝ (Fin 2) | X 1 = m₂ * X 0 + c₂} :=
      h ▸ by simp
    simp at h₀ h₁
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### グラフの共有点 -/

/-- グラフの共有点（x の範囲つき）：曲線 y = f(x)（x ∈ s）と曲線 y = g(x) の共有点は，
x ∈ s で f(x) = g(x) を満たす x に対する点 (x, f(x))。 -/
theorem graph_on_inter_graph (f g : ℝ → ℝ) (s : Set ℝ) :
    {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 = f p.1} ∩ {p | p.2 = g p.1} =
      (fun x ↦ (x, f x)) '' {x | x ∈ s ∧ f x = g x} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hs, rfl⟩, h⟩
    exact ⟨x, ⟨hs, h⟩, rfl, rfl⟩
  · rintro ⟨x, ⟨hs, h⟩, rfl, rfl⟩
    exact ⟨⟨hs, rfl⟩, h⟩

/-- 共有点の個数（x の範囲つき）：曲線 y = f(x)（x ∈ s）と曲線 y = g(x) の共有点の個数は，
x ∈ s での方程式 f(x) = g(x) の実数解の個数に等しい。 -/
theorem encard_graph_on_inter_graph (f g : ℝ → ℝ) (s : Set ℝ) :
    ({p : ℝ × ℝ | p.1 ∈ s ∧ p.2 = f p.1} ∩ {p | p.2 = g p.1}).encard =
      {x | x ∈ s ∧ f x = g x}.encard := by
  have hinj : Function.Injective fun x ↦ (x, f x) := fun a b h ↦ congrArg Prod.fst h
  rw [graph_on_inter_graph, hinj.encard_image]

/-- グラフの共有点：2曲線 y = f(x)，y = g(x) の共有点は，方程式 f(x) = g(x) の解 x に対する
点 (x, f(x))。`graph_on_inter_graph` で s が実数全体の場合。 -/
theorem graph_inter_graph (f g : ℝ → ℝ) :
    {p : ℝ × ℝ | p.2 = f p.1} ∩ {p | p.2 = g p.1} = (fun x ↦ (x, f x)) '' {x | f x = g x} := by
  simpa using graph_on_inter_graph f g Set.univ

/-- 共有点の個数：2曲線 y = f(x)，y = g(x) の共有点の個数は，方程式 f(x) = g(x) の実数解の
個数に等しい。`encard_graph_on_inter_graph` で s が実数全体の場合。 -/
theorem encard_graph_inter_graph (f g : ℝ → ℝ) :
    ({p : ℝ × ℝ | p.2 = f p.1} ∩ {p | p.2 = g p.1}).encard = {x | f x = g x}.encard := by
  simpa using encard_graph_on_inter_graph f g Set.univ

end NyushiMath
