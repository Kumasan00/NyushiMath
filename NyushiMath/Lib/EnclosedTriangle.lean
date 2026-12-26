module

public import Mathlib
import NyushiMath.Lib.RegionBetween

/-!
# 3直線で囲まれた三角形

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。「3本の直線で囲まれた三角形」を，
3直線の和集合 S の補集合の連結成分のうち有界なものに属する点全体（の閉包）として書いたとき，
それが3交点を頂点とする三角形であること（答案では暗黙に前提される）を示すための定理。

- どの2本も交わる3直線で囲まれた部分は，3交点を頂点とする三角形の内部（3本が1点で交わるときは空）。
- その面積は，3交点の凸包の面積。

図形は `ℝ × ℝ` の点集合，直線は ax + by = c の形で書く。有界でない連結成分の判定には
`NyushiMath/Lib/RegionBetween.lean` の `not_isBounded_connectedComponentIn_of_ray` を使う。
-/

@[expose] public section

namespace NyushiMath

/-- 平行でない2直線 a₁x + b₁y = c₁，a₂x + b₂y = c₂ の交点はただ1つ：2点 X, Y で a₁x + b₁y の値も
a₂x + b₂y の値も等しければ X = Y。 -/
private theorem eq_of_lines_eq {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ * b₂ ≠ a₂ * b₁) {X Y : ℝ × ℝ}
    (h₁ : a₁ * X.1 + b₁ * X.2 = a₁ * Y.1 + b₁ * Y.2)
    (h₂ : a₂ * X.1 + b₂ * X.2 = a₂ * Y.1 + b₂ * Y.2) : X = Y := by
  have hd : a₁ * b₂ - a₂ * b₁ ≠ 0 := sub_ne_zero.2 h
  have e₁ : (a₁ * b₂ - a₂ * b₁) * (X.1 - Y.1) = 0 := by linear_combination b₂ * h₁ - b₁ * h₂
  have e₂ : (a₁ * b₂ - a₂ * b₁) * (X.2 - Y.2) = 0 := by linear_combination a₁ * h₂ - a₂ * h₁
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 e₁).resolve_left hd))
    (sub_eq_zero.1 ((mul_eq_zero.1 e₂).resolve_left hd))

/-- 直線 ax + by = c 上にない点 p と，直線に関して p と同じ側にない点 V（直線上の点を含む）について，
p から V と反対の向きに伸ばした半直線 {p + t(p - V) | t ≥ 0} は直線と交わらない。 -/
private theorem ray_not_mem_line {a b c : ℝ} {p V : ℝ × ℝ} (hp : a * p.1 + b * p.2 ≠ c)
    (hV : (a * V.1 + b * V.2 - c) * (a * p.1 + b * p.2 - c) ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    a * (p.1 + t * (p.1 - V.1)) + b * (p.2 + t * (p.2 - V.2)) ≠ c := by
  intro h
  have hu := pow_pos (abs_pos.2 (sub_ne_zero.2 hp)) 2
  rw [sq_abs] at hu
  have e : (a * p.1 + b * p.2 - c) ^ 2 + t * (a * p.1 + b * p.2 - c) ^ 2 -
      t * ((a * V.1 + b * V.2 - c) * (a * p.1 + b * p.2 - c)) = 0 := by
    linear_combination (a * p.1 + b * p.2 - c) * h
  nlinarith [mul_nonneg ht (sq_nonneg (a * p.1 + b * p.2 - c)),
    mul_nonpos_of_nonneg_of_nonpos ht hV]

/-- 3直線の和集合 S 上にない点 p と，p と異なる点 V が，どの直線に関しても p と同じ側にない
（直線上を含む）ならば，S 上の点を除いた集合で p を含む連結成分は有界でない（p から V と反対の向きに
伸ばした半直線が S と交わらない）。 -/
private theorem not_isBounded_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ} {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {p V : ℝ × ℝ} (hp : p ∉ S) (hpV : p ≠ V)
    (h₁ : (a₁ * V.1 + b₁ * V.2 - c₁) * (a₁ * p.1 + b₁ * p.2 - c₁) ≤ 0)
    (h₂ : (a₂ * V.1 + b₂ * V.2 - c₂) * (a₂ * p.1 + b₂ * p.2 - c₂) ≤ 0)
    (h₃ : (a₃ * V.1 + b₃ * V.2 - c₃) * (a₃ * p.1 + b₃ * p.2 - c₃) ≤ 0) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  subst hS
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hp
  obtain ⟨⟨hp₁, hp₂⟩, hp₃⟩ := hp
  refine not_isBounded_connectedComponentIn_of_ray (v := p - V) (sub_ne_zero.2 hpV) fun t ht ↦ ?_
  simp only [Prod.fst_sub, Prod.snd_sub, Set.mem_union, Set.mem_ofPred_eq, not_or]
  exact ⟨⟨ray_not_mem_line hp₁ h₁ ht, ray_not_mem_line hp₂ h₂ ht⟩, ray_not_mem_line hp₃ h₃ ht⟩

/-- 3直線の和集合 S について，各直線に関して符号 d₁, d₂, d₃ の側にある点は S 上にない。 -/
private theorem notMem_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ} {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {d₁ d₂ d₃ : ℝ} {p : ℝ × ℝ}
    (hp : 0 < (a₁ * p.1 + b₁ * p.2 - c₁) * d₁ ∧ 0 < (a₂ * p.1 + b₂ * p.2 - c₂) * d₂ ∧
      0 < (a₃ * p.1 + b₃ * p.2 - c₃) * d₃) :
    p ∉ S := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  subst hS
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [h, sub_self, zero_mul] at hp₁; exact lt_irrefl _ hp₁
  · rw [h, sub_self, zero_mul] at hp₂; exact lt_irrefl _ hp₂
  · rw [h, sub_self, zero_mul] at hp₃; exact lt_irrefl _ hp₃

/-- 3直線の和集合 S について，各直線に関して p が符号 d₁, d₂, d₃ の側にあるならば，S 上の点を除いた
集合で p を含む連結成分の点もすべて同じ側にある（直線を横切らなければ側は変わらない）。 -/
private theorem connectedComponentIn_subset_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {d₁ d₂ d₃ : ℝ} {p : ℝ × ℝ}
    (hp : 0 < (a₁ * p.1 + b₁ * p.2 - c₁) * d₁ ∧ 0 < (a₂ * p.1 + b₂ * p.2 - c₂) * d₂ ∧
      0 < (a₃ * p.1 + b₃ * p.2 - c₃) * d₃) :
    connectedComponentIn Sᶜ p ⊆ {X | 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * d₁ ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * d₂ ∧ 0 < (a₃ * X.1 + b₃ * X.2 - c₃) * d₃} := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  have hd₁ : d₁ ≠ 0 := by rintro rfl; simp at hp₁
  have hd₂ : d₂ ≠ 0 := by rintro rfl; simp at hp₂
  have hd₃ : d₃ ≠ 0 := by rintro rfl; simp at hp₃
  have hpS : p ∈ Sᶜ := notMem_of_three_lines hS ⟨hp₁, hp₂, hp₃⟩
  have hU : IsOpen {X : ℝ × ℝ | 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * d₁ ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * d₂ ∧ 0 < (a₃ * X.1 + b₃ * X.2 - c₃) * d₃} :=
    (isOpen_lt continuous_const (by fun_prop)).and
      ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop)))
  have hV : IsOpen ({X : ℝ × ℝ | (a₁ * X.1 + b₁ * X.2 - c₁) * d₁ < 0} ∪
      {X | (a₂ * X.1 + b₂ * X.2 - c₂) * d₂ < 0} ∪ {X | (a₃ * X.1 + b₃ * X.2 - c₃) * d₃ < 0}) :=
    ((isOpen_lt (by fun_prop) continuous_const).union
      (isOpen_lt (by fun_prop) continuous_const)).union (isOpen_lt (by fun_prop) continuous_const)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV ?_ ?_
    ⟨p, mem_connectedComponentIn hpS, hp₁, hp₂, hp₃⟩
  · refine Set.disjoint_left.2 fun X ⟨h₁, h₂, h₃⟩ h ↦ ?_
    rcases h with (h | h) | h
    · exact lt_asymm h₁ h
    · exact lt_asymm h₂ h
    · exact lt_asymm h₃ h
  · intro X hX
    replace hX := connectedComponentIn_subset _ _ hX
    subst hS
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hX ⊢
    obtain ⟨⟨hX₁, hX₂⟩, hX₃⟩ := hX
    have e₁ := mul_ne_zero (sub_ne_zero.2 hX₁) hd₁
    have e₂ := mul_ne_zero (sub_ne_zero.2 hX₂) hd₂
    have e₃ := mul_ne_zero (sub_ne_zero.2 hX₃) hd₃
    rcases e₁.lt_or_gt with h₁ | h₁
    · exact Or.inr (Or.inl (Or.inl h₁))
    rcases e₂.lt_or_gt with h₂ | h₂
    · exact Or.inr (Or.inl (Or.inr h₂))
    rcases e₃.lt_or_gt with h₃ | h₃
    · exact Or.inr (Or.inr h₃)
    exact Or.inl ⟨h₁, h₂, h₃⟩

/-- 直線 ax + by = c の片側（境界を含む）{(ax + by - c)d ≥ 0} は凸。 -/
private theorem convex_halfPlane (a b c d : ℝ) :
    Convex ℝ {X : ℝ × ℝ | 0 ≤ (a * X.1 + b * X.2 - c) * d} := by
  have h : IsLinearMap ℝ fun X : ℝ × ℝ ↦ (a * X.1 + b * X.2) * d :=
    ⟨fun X Y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun s X ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  simpa [sub_mul] using convex_halfSpace_ge h (c * d)

/-- 直線 ax + by = c（(a, b) ≠ (0, 0)）の片側 {(ax + by - c)d ≥ 0}（d ≠ 0）の内部の点は，
直線上にない。 -/
private theorem pos_of_mem_interior_halfPlane {a b c d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hd : d ≠ 0)
    {X : ℝ × ℝ} (hX : X ∈ interior {Y : ℝ × ℝ | 0 ≤ (a * Y.1 + b * Y.2 - c) * d}) :
    0 < (a * X.1 + b * X.2 - c) * d := by
  have h₀ : 0 ≤ (a * X.1 + b * X.2 - c) * d := interior_subset hX
  refine h₀.lt_of_ne fun h ↦ ?_
  -- 直線の法線の向き (ad, bd) と逆に少しずらした点も内部にあるが，反対側に出る
  have hpre : (fun ε : ℝ ↦ X - ε • (a * d, b * d)) ⁻¹'
      interior {Y : ℝ × ℝ | 0 ≤ (a * Y.1 + b * Y.2 - c) * d} ∈ nhds 0 :=
    (by fun_prop : Continuous fun ε : ℝ ↦ X - ε • (a * d, b * d)).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_interior.mem_nhds hX)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hmem := interior_subset (hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith))
  simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk,
    smul_eq_mul] at hmem
  have hab' : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with hab | hab
    · have := pow_pos (abs_pos.2 hab) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 hab) 2; rw [sq_abs] at this; positivity
  have hd' : 0 < d ^ 2 := by have := pow_pos (abs_pos.2 hd) 2; rwa [sq_abs] at this
  have e : (a * (X.1 - r / 2 * (a * d)) + b * (X.2 - r / 2 * (b * d)) - c) * d =
      -(r / 2 * ((a ^ 2 + b ^ 2) * d ^ 2)) := by linear_combination h.symm
  rw [e] at hmem
  have : 0 < r / 2 * ((a ^ 2 + b ^ 2) * d ^ 2) := by positivity
  linarith

/-- 三角形 ABC の頂点 A が直線 a₂x + b₂y = c₂，a₃x + b₃y = c₃（平行でない）の交点，B, C がそれぞれ
a₃x + b₃y = c₃，a₂x + b₂y = c₂ 上の点で，直線 a₁x + b₁y = c₁ が B, C を通るとする。点 X が
3直線のそれぞれに関して，その直線上にない頂点と同じ側にあれば，X は三角形 ABC に含まれる
（X = (1 - s - t)A + sB + tC，s, t, 1 - s - t > 0）。 -/
private theorem mem_convexHull_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    (h₂₃ : a₂ * b₃ ≠ a₃ * b₂) {A B C : ℝ × ℝ}
    (hA₂ : a₂ * A.1 + b₂ * A.2 = c₂) (hA₃ : a₃ * A.1 + b₃ * A.2 = c₃)
    (hB₁ : a₁ * B.1 + b₁ * B.2 = c₁) (hB₃ : a₃ * B.1 + b₃ * B.2 = c₃)
    (hC₁ : a₁ * C.1 + b₁ * C.2 = c₁) (hC₂ : a₂ * C.1 + b₂ * C.2 = c₂) {X : ℝ × ℝ}
    (hX : 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * (a₁ * A.1 + b₁ * A.2 - c₁) ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * (a₂ * B.1 + b₂ * B.2 - c₂) ∧
      0 < (a₃ * X.1 + b₃ * X.2 - c₃) * (a₃ * C.1 + b₃ * C.2 - c₃)) :
    X ∈ convexHull ℝ {A, B, C} := by
  obtain ⟨hX₁, hX₂, hX₃⟩ := hX
  have hD₂ : a₂ * B.1 + b₂ * B.2 - c₂ ≠ 0 := by rintro h; rw [h, mul_zero] at hX₂; exact hX₂.false
  have hD₃ : a₃ * C.1 + b₃ * C.2 - c₃ ≠ 0 := by rintro h; rw [h, mul_zero] at hX₃; exact hX₃.false
  obtain ⟨s, hs⟩ : ∃ s, s * (a₂ * B.1 + b₂ * B.2 - c₂) = a₂ * X.1 + b₂ * X.2 - c₂ :=
    ⟨_, div_mul_cancel₀ _ hD₂⟩
  obtain ⟨t, ht⟩ : ∃ t, t * (a₃ * C.1 + b₃ * C.2 - c₃) = a₃ * X.1 + b₃ * X.2 - c₃ :=
    ⟨_, div_mul_cancel₀ _ hD₃⟩
  have hs0 : 0 < s := by
    rw [← hs, mul_assoc] at hX₂
    exact pos_of_mul_pos_left hX₂ (mul_self_nonneg _)
  have ht0 : 0 < t := by
    rw [← ht, mul_assoc] at hX₃
    exact pos_of_mul_pos_left hX₃ (mul_self_nonneg _)
  -- X = (1 - s - t)A + sB + tC（2本目と3本目の式の値が一致するので）
  have hXe : X = (1 - s - t) • A + s • B + t • C := by
    refine eq_of_lines_eq h₂₃ ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination -((1 - s - t) * hA₂ + t * hC₂ + hs)
    · linear_combination -((1 - s - t) * hA₃ + s * hB₃ + ht)
  -- 1本目の式の値から 1 - s - t > 0
  have hr : a₁ * X.1 + b₁ * X.2 - c₁ = (1 - s - t) * (a₁ * A.1 + b₁ * A.2 - c₁) := by
    rw [hXe]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination s * hB₁ + t * hC₁
  have hr0 : 0 < 1 - s - t := by
    rw [hr, mul_assoc] at hX₁
    exact pos_of_mul_pos_left hX₁ (mul_self_nonneg _)
  have hst : 0 < s + t := by positivity
  have hA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hB : B ∈ convexHull ℝ {A, B, C} :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hC : C ∈ convexHull ℝ {A, B, C} :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hBC : (s / (s + t)) • B + (t / (s + t)) • C ∈ convexHull ℝ {A, B, C} :=
    convex_convexHull ℝ _ hB hC (by positivity) (by positivity) (by field_simp)
  have hmem := convex_convexHull ℝ _ hA hBC hr0.le hst.le
    (by ring)
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst.ne', mul_div_cancel₀ _ hst.ne',
    ← add_assoc, ← hXe] at hmem

/-- 3直線で囲まれた三角形：どの2本も交わる（平行でない）3直線 aᵢx + bᵢy = cᵢ（i = 1, 2, 3）の
和集合 S について，S 上にない点のうち，S 上の点を除いた集合で属する連結成分が有界なもの全体は，
3交点を頂点とする三角形の内部（3本が1点で交わるときは空）。A は2本目と3本目，B は1本目と3本目，
C は1本目と2本目の交点。 -/
theorem enclosed_three_lines_eq_interior_convexHull {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    (h₁₂ : a₁ * b₂ ≠ a₂ * b₁) (h₁₃ : a₁ * b₃ ≠ a₃ * b₁) (h₂₃ : a₂ * b₃ ≠ a₃ * b₂)
    {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {A B C : ℝ × ℝ}
    (hA₂ : a₂ * A.1 + b₂ * A.2 = c₂) (hA₃ : a₃ * A.1 + b₃ * A.2 = c₃)
    (hB₁ : a₁ * B.1 + b₁ * B.2 = c₁) (hB₃ : a₃ * B.1 + b₃ * B.2 = c₃)
    (hC₁ : a₁ * C.1 + b₁ * C.2 = c₁) (hC₂ : a₂ * C.1 + b₂ * C.2 = c₂) :
    {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      interior (convexHull ℝ {A, B, C}) := by
  have hAS : A ∈ S := by rw [hS]; exact Or.inl (Or.inr hA₂)
  by_cases hA₁ : a₁ * A.1 + b₁ * A.2 = c₁
  · -- 3本が1点 A で交わるとき：B = C = A で，どの点からも S と交わらない半直線が出る
    have hB : B = A := eq_of_lines_eq h₁₃ (hB₁.trans hA₁.symm) (hB₃.trans hA₃.symm)
    have hC : C = A := eq_of_lines_eq h₁₂ (hC₁.trans hA₁.symm) (hC₂.trans hA₂.symm)
    subst hB hC
    rw [Set.insert_eq_of_mem (Set.mem_insert _ _), Set.pair_eq_singleton, convexHull_singleton,
      interior_singleton]
    refine Set.eq_empty_of_forall_notMem fun p ⟨hp, hb⟩ ↦
      not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ hAS)) ?_ ?_ ?_ hb
    · rw [hA₁, sub_self, zero_mul]
    · rw [hA₂, sub_self, zero_mul]
    · rw [hA₃, sub_self, zero_mul]
  -- 3本が1点で交わらないとき：各頂点はその対辺の直線上にない
  have hD₁ : a₁ * A.1 + b₁ * A.2 - c₁ ≠ 0 := sub_ne_zero.2 hA₁
  have hD₂ : a₂ * B.1 + b₂ * B.2 - c₂ ≠ 0 := fun h ↦ hA₁ (by
    rw [← eq_of_lines_eq h₂₃ ((sub_eq_zero.1 h).trans hA₂.symm) (hB₃.trans hA₃.symm)]
    exact hB₁)
  have hD₃ : a₃ * C.1 + b₃ * C.2 - c₃ ≠ 0 := fun h ↦ hA₁ (by
    rw [← eq_of_lines_eq h₂₃ (hC₂.trans hA₂.symm) ((sub_eq_zero.1 h).trans hA₃.symm)]
    exact hC₁)
  -- 三角形の内部：各直線に関して，その直線上にない頂点と同じ側にある点全体
  set T := {X : ℝ × ℝ | 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * (a₁ * A.1 + b₁ * A.2 - c₁) ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * (a₂ * B.1 + b₂ * B.2 - c₂) ∧
      0 < (a₃ * X.1 + b₃ * X.2 - c₃) * (a₃ * C.1 + b₃ * C.2 - c₃)} with hT
  have hThull : T ⊆ convexHull ℝ {A, B, C} := fun X hX ↦
    mem_convexHull_of_three_lines h₂₃ hA₂ hA₃ hB₁ hB₃ hC₁ hC₂ hX
  have hinterior : interior (convexHull ℝ {A, B, C}) = T := by
    refine Set.Subset.antisymm (fun X hX ↦ ?_) (interior_maximal hThull ?_)
    · have hsub {a b c d : ℝ} (hA : 0 ≤ (a * A.1 + b * A.2 - c) * d)
          (hB : 0 ≤ (a * B.1 + b * B.2 - c) * d) (hC : 0 ≤ (a * C.1 + b * C.2 - c) * d) :
          X ∈ interior {Y : ℝ × ℝ | 0 ≤ (a * Y.1 + b * Y.2 - c) * d} :=
        interior_mono (convexHull_min (by simp [Set.insert_subset_iff, hA, hB, hC])
          (convex_halfPlane a b c d)) hX
      have hab {a b a' b' : ℝ} (h : a * b' ≠ a' * b) : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! h'
        simp [h'.1, h'.2] at h
      refine ⟨pos_of_mem_interior_halfPlane (hab h₁₂) hD₁ (hsub ?_ ?_ ?_),
        pos_of_mem_interior_halfPlane (hab h₂₃) hD₂ (hsub ?_ ?_ ?_),
        pos_of_mem_interior_halfPlane (hab h₁₃.symm) hD₃ (hsub ?_ ?_ ?_)⟩ <;>
        simp only [hA₂, hA₃, hB₁, hB₃, hC₁, hC₂, sub_self, zero_mul, le_refl, mul_self_nonneg]
    · exact ((isOpen_lt continuous_const (by fun_prop)).and
        ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop))))
  rw [hinterior]
  ext p
  constructor
  · -- 三角形の外の点からは，ある頂点と反対の向きの半直線が S と交わらない
    rintro ⟨hp, hb⟩
    by_contra hpT
    by_cases h₁ : 0 < (a₁ * p.1 + b₁ * p.2 - c₁) * (a₁ * A.1 + b₁ * A.2 - c₁)
    · by_cases h₂ : 0 < (a₂ * p.1 + b₂ * p.2 - c₂) * (a₂ * B.1 + b₂ * B.2 - c₂)
      · by_cases h₃ : 0 < (a₃ * p.1 + b₃ * p.2 - c₃) * (a₃ * C.1 + b₃ * C.2 - c₃)
        · exact hpT ⟨h₁, h₂, h₃⟩
        · refine not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ ?_)) ?_ ?_ ?_ hb (V := C)
          · rw [hS]; exact Or.inl (Or.inl hC₁)
          · rw [hC₁, sub_self, zero_mul]
          · rw [hC₂, sub_self, zero_mul]
          · rw [mul_comm]; exact not_lt.1 h₃
      · refine not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ ?_)) ?_ ?_ ?_ hb (V := B)
        · rw [hS]; exact Or.inl (Or.inl hB₁)
        · rw [hB₁, sub_self, zero_mul]
        · rw [mul_comm]; exact not_lt.1 h₂
        · rw [hB₃, sub_self, zero_mul]
    · refine not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ hAS)) ?_ ?_ ?_ hb (V := A)
      · rw [mul_comm]; exact not_lt.1 h₁
      · rw [hA₂, sub_self, zero_mul]
      · rw [hA₃, sub_self, zero_mul]
  · -- 三角形の内部の点を含む連結成分は三角形の内部に含まれ，有界
    intro hpT
    refine ⟨notMem_of_three_lines hS hpT, ((Set.toFinite _).isCompact_convexHull ℝ).isBounded.subset
      ((connectedComponentIn_subset_of_three_lines hS hpT).trans hThull)⟩

/-- 3直線で囲まれた三角形の面積：どの2本も交わる3直線 aᵢx + bᵢy = cᵢ（i = 1, 2, 3）で囲まれた
部分（境界を含む）の面積は，3交点を頂点とする三角形の面積に等しい（3本が1点で交わるときは
どちらも 0）。
`enclosed_three_lines_eq_interior_convexHull` と，三角形の周の面積が 0 であることによる。 -/
theorem volume_closure_enclosed_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    (h₁₂ : a₁ * b₂ ≠ a₂ * b₁) (h₁₃ : a₁ * b₃ ≠ a₃ * b₁) (h₂₃ : a₂ * b₃ ≠ a₃ * b₂)
    {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {A B C : ℝ × ℝ}
    (hA₂ : a₂ * A.1 + b₂ * A.2 = c₂) (hA₃ : a₃ * A.1 + b₃ * A.2 = c₃)
    (hB₁ : a₁ * B.1 + b₁ * B.2 = c₁) (hB₃ : a₃ * B.1 + b₃ * B.2 = c₃)
    (hC₁ : a₁ * C.1 + b₁ * C.2 = c₁) (hC₂ : a₂ * C.1 + b₂ * C.2 = c₂) :
    MeasureTheory.volume
        (closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)}) =
      MeasureTheory.volume (convexHull ℝ {A, B, C}) := by
  rw [enclosed_three_lines_eq_interior_convexHull h₁₂ h₁₃ h₂₃ hS hA₂ hA₃ hB₁ hB₃ hC₁ hC₂]
  refine le_antisymm (MeasureTheory.measure_mono (closure_minimal interior_subset
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed)) ?_
  rw [← measure_interior_of_null_frontier ((convex_convexHull ℝ _).addHaar_frontier _)]
  exact MeasureTheory.measure_mono subset_closure

end NyushiMath
