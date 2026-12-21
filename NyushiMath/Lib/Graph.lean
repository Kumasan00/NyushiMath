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
- 直線上の2点を結ぶ線分：直線 y = mx + k 上の2点 P, Q を結ぶ線分は，x 座標が P と Q の間（両端を
  含む）にある直線 y = mx + k 上の点全体。直線 x = my + k 上の2点の形，グラフ y = mx + k 上の2点
  (s, ms + k)，(t, mt + k) の形，横の線分 y = c，縦の線分 x = c の形。`ℝ × ℝ` の形と
  `EuclideanSpace ℝ (Fin 2)` の形。

直線・曲線は点集合 `{X : ℝ × ℝ | X.2 = m * X.1 + c}` で書く。

Mathlib には線分の媒介変数表示（`segment_eq_image`），数直線の線分（`segment_eq_uIcc`），横・縦の線分が
数直線の線分の像であること（`Prod.image_mk_segment_left`・`Prod.image_mk_segment_right`）はあるが，
直線の式で書いた形はない。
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

/-! ### 直線上の2点を結ぶ線分 -/

open Set in
/-- 直線上の2点を結ぶ線分：直線 y = mx + k 上の2点 P, Q を結ぶ線分は，x 座標が P.x と Q.x の間
（両端を含む）にある直線 y = mx + k 上の点全体。P = Q でもよい。 -/
theorem segment_eq_of_snd_eq {m k : ℝ} {P Q : ℝ × ℝ} (hP : P.2 = m * P.1 + k)
    (hQ : Q.2 = m * Q.1 + k) :
    segment ℝ P Q = {X : ℝ × ℝ | X.1 ∈ uIcc P.1 Q.1 ∧ X.2 = m * X.1 + k} := by
  ext X
  rw [mem_ofPred_eq, ← segment_eq_uIcc, segment_eq_image, segment_eq_image]
  constructor
  -- 線分上の点 X = (1 - θ)P + θQ は，x 座標が (1 - θ)P.x + θQ.x で，直線上にある。
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨⟨θ, hθ, rfl⟩, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hP, hQ]
    ring
  -- 逆に X.x = (1 - θ)P.x + θQ.x で X が直線上にあれば，X = (1 - θ)P + θQ。
  · rintro ⟨⟨θ, hθ, h⟩, hX⟩
    refine ⟨θ, hθ, Prod.ext h ?_⟩
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hX, hP, hQ, ← h]
    ring

open Set in
/-- 直線上の2点を結ぶ線分（直線 x = my + k）：直線 x = my + k 上の2点 P, Q を結ぶ線分は，
y 座標が P.y と Q.y の間（両端を含む）にある直線 x = my + k 上の点全体。
`segment_eq_of_snd_eq` で x 座標と y 座標を入れ替えたもの。 -/
theorem segment_eq_of_fst_eq {m k : ℝ} {P Q : ℝ × ℝ} (hP : P.1 = m * P.2 + k)
    (hQ : Q.1 = m * Q.2 + k) :
    segment ℝ P Q = {X : ℝ × ℝ | X.2 ∈ uIcc P.2 Q.2 ∧ X.1 = m * X.2 + k} := by
  -- 座標を入れ替える線形写像で，線分 P'Q'（P' = (P.y, P.x)，Q' = (Q.y, Q.x)）は線分 PQ に移る。
  have h := image_segment ℝ (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap P.swap Q.swap
  simp only [LinearMap.coe_toAffineMap, LinearEquiv.coe_toLinearMap, LinearEquiv.prodComm_apply,
    Prod.swap_swap] at h
  rw [← h, image_swap_eq_preimage_swap, segment_eq_of_snd_eq (m := m) (k := k) hP hQ]
  rfl

open Set in
/-- 直線上の2点を結ぶ線分（グラフ上の2点）：直線 y = mx + k 上の2点 (s, ms + k)，(t, mt + k) を
結ぶ線分は，s と t の間（両端を含む）の x について点 (x, mx + k) 全体。
`segment_eq_of_snd_eq` で P = (s, ms + k)，Q = (t, mt + k) の場合。 -/
theorem segment_graph_line (m k s t : ℝ) :
    segment ℝ (s, m * s + k) (t, m * t + k) =
      {X : ℝ × ℝ | X.1 ∈ uIcc s t ∧ X.2 = m * X.1 + k} :=
  segment_eq_of_snd_eq rfl rfl

open Set in
/-- 直線上の2点を結ぶ線分（グラフ上の2点，s ≤ t）：s ≤ t のとき，直線 y = mx + k 上の2点
(s, ms + k)，(t, mt + k) を結ぶ線分は，s ≤ x ≤ t の x について点 (x, mx + k) 全体。
`segment_graph_line` で s ≤ t の場合。 -/
theorem segment_graph_line_of_le (m k : ℝ) {s t : ℝ} (hst : s ≤ t) :
    segment ℝ (s, m * s + k) (t, m * t + k) =
      {X : ℝ × ℝ | X.1 ∈ Icc s t ∧ X.2 = m * X.1 + k} := by
  rw [segment_graph_line, uIcc_of_le hst]

open Set in
/-- 横の線分：2点 (s, c)，(t, c) を結ぶ線分は，s と t の間（両端を含む）の x について点 (x, c) 全体。
`segment_eq_of_snd_eq` で m = 0，k = c の場合。 -/
theorem segment_horizontal (c s t : ℝ) :
    segment ℝ (s, c) (t, c) = {X : ℝ × ℝ | X.1 ∈ uIcc s t ∧ X.2 = c} := by
  simpa using segment_eq_of_snd_eq (m := 0) (k := c) (P := (s, c)) (Q := (t, c)) (by simp) (by simp)

open Set in
/-- 縦の線分：2点 (c, s)，(c, t) を結ぶ線分は，s と t の間（両端を含む）の y について点 (c, y) 全体。
`segment_eq_of_fst_eq` で m = 0，k = c の場合。 -/
theorem segment_vertical (c s t : ℝ) :
    segment ℝ (c, s) (c, t) = {X : ℝ × ℝ | X.1 = c ∧ X.2 ∈ uIcc s t} := by
  rw [segment_eq_of_fst_eq (m := 0) (k := c) (by simp) (by simp)]
  ext X
  simp [and_comm]

/-! ### 直線上の2点を結ぶ線分（`EuclideanSpace ℝ (Fin 2)`） -/

open Set in
/-- 直線上の2点を結ぶ線分（`EuclideanSpace ℝ (Fin 2)`）：直線 y = mx + k 上の2点 P, Q を結ぶ線分は，
x 座標が P と Q の x 座標の間（両端を含む）にある直線 y = mx + k 上の点全体。P = Q でもよい。
`segment_eq_of_snd_eq` を `EuclideanSpace ℝ (Fin 2)` の点で書いたもの。 -/
theorem segment_eq_of_snd_eq_fin_two {m k : ℝ} {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : P 1 = m * P 0 + k) (hQ : Q 1 = m * Q 0 + k) :
    segment ℝ P Q =
      {X : EuclideanSpace ℝ (Fin 2) | X 0 ∈ uIcc (P 0) (Q 0) ∧ X 1 = m * X 0 + k} := by
  ext X
  rw [mem_ofPred_eq, ← segment_eq_uIcc, segment_eq_image, segment_eq_image]
  constructor
  -- 線分上の点 X = (1 - θ)P + θQ は，x 座標が (1 - θ)P.x + θQ.x で，直線上にある。
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨⟨θ, hθ, by simp⟩, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hP, hQ]
    ring
  -- 逆に X.x = (1 - θ)P.x + θQ.x で X が直線上にあれば，X = (1 - θ)P + θQ。
  · rintro ⟨⟨θ, hθ, h⟩, hX⟩
    refine ⟨θ, hθ, ?_⟩
    ext i
    fin_cases i
    · simpa using h
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hX, hP, hQ, ← h]
      ring

open Set in
/-- 直線上の2点を結ぶ線分（`EuclideanSpace ℝ (Fin 2)`，直線 x = my + k）：直線 x = my + k 上の
2点 P, Q を結ぶ線分は，y 座標が P と Q の y 座標の間（両端を含む）にある直線 x = my + k 上の
点全体。`segment_eq_of_fst_eq` を `EuclideanSpace ℝ (Fin 2)` の点で書いたもの。 -/
theorem segment_eq_of_fst_eq_fin_two {m k : ℝ} {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : P 0 = m * P 1 + k) (hQ : Q 0 = m * Q 1 + k) :
    segment ℝ P Q =
      {X : EuclideanSpace ℝ (Fin 2) | X 1 ∈ uIcc (P 1) (Q 1) ∧ X 0 = m * X 1 + k} := by
  ext X
  rw [mem_ofPred_eq, ← segment_eq_uIcc, segment_eq_image, segment_eq_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨⟨θ, hθ, by simp⟩, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hP, hQ]
    ring
  · rintro ⟨⟨θ, hθ, h⟩, hX⟩
    refine ⟨θ, hθ, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hX, hP, hQ, ← h]
      ring
    · simpa using h

open Set in
/-- 横の線分（`EuclideanSpace ℝ (Fin 2)`）：2点 (s, c)，(t, c) を結ぶ線分は，s と t の間
（両端を含む）の x について点 (x, c) 全体。`segment_eq_of_snd_eq_fin_two` で m = 0，k = c の場合。 -/
theorem segment_horizontal_fin_two (c s t : ℝ) :
    segment ℝ !₂[s, c] !₂[t, c] = {X : EuclideanSpace ℝ (Fin 2) | X 0 ∈ uIcc s t ∧ X 1 = c} := by
  simpa using segment_eq_of_snd_eq_fin_two (m := 0) (k := c) (P := !₂[s, c]) (Q := !₂[t, c])
    (by simp) (by simp)

open Set in
/-- 縦の線分（`EuclideanSpace ℝ (Fin 2)`）：2点 (c, s)，(c, t) を結ぶ線分は，s と t の間
（両端を含む）の y について点 (c, y) 全体。`segment_eq_of_fst_eq_fin_two` で m = 0，k = c の場合。 -/
theorem segment_vertical_fin_two (c s t : ℝ) :
    segment ℝ !₂[c, s] !₂[c, t] = {X : EuclideanSpace ℝ (Fin 2) | X 0 = c ∧ X 1 ∈ uIcc s t} := by
  rw [segment_eq_of_fst_eq_fin_two (m := 0) (k := c) (by simp) (by simp)]
  ext X
  simp [and_comm]

end NyushiMath
