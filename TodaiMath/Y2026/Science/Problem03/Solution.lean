module

public import Mathlib

/-!
# 2026年度入試 理科 第3問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Science/Problem03/README.md)

xy 平面上の点 (x, y, 0) を `ℝ × ℝ` の (x, y) と同一視して図示する。

方針：重心の条件から R = (6 - p₁ - q₁, -p₂ - q₂, 3) となるので，問題は xy 平面上の
円 x² + y² = 25 の弦 PQ の問題に帰着する（`cond_iff`）。中点 M は
(x - 3)² + y² = 4 上を動き，弦 PQ は M を通り OM に垂直な直線 `Y · M = |M|²` の円内部分である。
-/

@[expose] public section

namespace TodaiMath.Y2026.Science.Problem03

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- xy 平面上の点 (x, y, 0)。 -/
def onXY (X : ℝ × ℝ) : Space := !₂[X.1, X.2, 0]

/-- P, Q, R は球面 S（原点中心，半径 5）上の相異なる3点で，P, Q は xy 平面上にあり，
三角形 PQR の重心は G(2, 0, 1)。 -/
def Cond (P Q R : Space) : Prop :=
  ‖P‖ = 5 ∧ ‖Q‖ = 5 ∧ ‖R‖ = 5 ∧ P ≠ Q ∧ Q ≠ R ∧ R ≠ P ∧ P 2 = 0 ∧ Q 2 = 0 ∧
    (1 / 3 : ℝ) • (P + Q + R) = !₂[2, 0, 1]

/-! ### 空間から xy 平面への帰着 -/

/-- ‖P‖ = 5 を座標で書く。 -/
theorem norm_eq_five_iff (P : Space) : ‖P‖ = 5 ↔ P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 = 25 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  constructor <;> intro h <;> linarith

/-- z 座標が 0 の点は xy 平面上の点。 -/
theorem eq_onXY {P : Space} (h : P 2 = 0) : P = onXY (P 0, P 1) := by
  ext i
  fin_cases i <;> simp [onXY, h]

theorem onXY_injective : Function.Injective onXY := by
  intro p q h
  have h0 : p.1 = q.1 := by simpa [onXY] using congrArg (fun v : Space ↦ v 0) h
  have h1 : p.2 = q.2 := by simpa [onXY] using congrArg (fun v : Space ↦ v 1) h
  exact Prod.ext h0 h1

/-- onXY は線形。 -/
theorem smul_onXY_add (a b : ℝ) (p q : ℝ × ℝ) :
    a • onXY p + b • onXY q = onXY (a • p + b • q) := by
  ext i
  fin_cases i <;> simp [onXY]

/-- xy 平面上で考えた条件：p, q は円 x² + y² = 25 上の相異なる2点で，
R(6 - p₁ - q₁, -(p₂ + q₂), 3) も S 上にある，すなわち (6 - p₁ - q₁)² + (p₂ + q₂)² = 16。 -/
def Cond2 (p q : ℝ × ℝ) : Prop :=
  p.1 ^ 2 + p.2 ^ 2 = 25 ∧ q.1 ^ 2 + q.2 ^ 2 = 25 ∧ p ≠ q ∧
    (6 - p.1 - q.1) ^ 2 + (p.2 + q.2) ^ 2 = 16

/-- 重心が G(2, 0, 1) で P, Q が xy 平面上なら R = (6 - P₁ - Q₁, -(P₂ + Q₂), 3)。 -/
theorem eq_of_centroid {P Q R : Space} (hP2 : P 2 = 0) (hQ2 : Q 2 = 0)
    (hG : (1 / 3 : ℝ) • (P + Q + R) = !₂[2, 0, 1]) :
    R = !₂[6 - P 0 - Q 0, -(P 1 + Q 1), 3] := by
  have hG' (i : Fin 3) := congrArg (fun v : Space ↦ v i) hG
  have h0 := hG' 0
  have h1 := hG' 1
  have h2 := hG' 2
  simp at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- 条件 ⟹ xy 平面上の条件 `Cond2`。 -/
theorem cond_imp {P Q R : Space} (h : Cond P Q R) :
    ∃ p q, P = onXY p ∧ Q = onXY q ∧ R = !₂[6 - p.1 - q.1, -(p.2 + q.2), 3] ∧ Cond2 p q := by
  obtain ⟨hP, hQ, hR, hPQ, -, -, hP2, hQ2, hG⟩ := h
  have hR' := eq_of_centroid hP2 hQ2 hG
  rw [norm_eq_five_iff] at hP hQ hR
  refine ⟨(P 0, P 1), (Q 0, Q 1), eq_onXY hP2, eq_onXY hQ2, hR', ?_, ?_, ?_, ?_⟩
  · rw [hP2] at hP
    linarith
  · rw [hQ2] at hQ
    linarith
  · intro h
    exact hPQ (by rw [eq_onXY hP2, eq_onXY hQ2, h])
  · rw [hR'] at hR
    simp at hR
    linarith

/-- xy 平面上の条件 `Cond2` ⟹ 条件。R は z 座標が 3 なので P, Q と異なる。 -/
theorem cond_of {p q : ℝ × ℝ} (h : Cond2 p q) :
    Cond (onXY p) (onXY q) !₂[6 - p.1 - q.1, -(p.2 + q.2), 3] := by
  obtain ⟨hp, hq, hpq, hr⟩ := h
  have hz (X : ℝ × ℝ) : onXY X ≠ !₂[6 - p.1 - q.1, -(p.2 + q.2), 3] := fun h ↦ by
    simpa [onXY] using congrArg (fun v : Space ↦ v 2) h
  refine ⟨?_, ?_, ?_, fun h ↦ hpq (onXY_injective h), hz q, (hz p).symm, by simp [onXY],
    by simp [onXY], ?_⟩
  · rw [norm_eq_five_iff]
    simpa [onXY] using hp
  · rw [norm_eq_five_iff]
    simpa [onXY] using hq
  · rw [norm_eq_five_iff]
    simp
    linarith
  · ext i
    fin_cases i <;> simp [onXY] <;> ring

/-- 条件は xy 平面上の条件 `Cond2` に帰着する。 -/
theorem cond_iff (P Q R : Space) :
    Cond P Q R ↔ ∃ p q, P = onXY p ∧ Q = onXY q ∧
      R = !₂[6 - p.1 - q.1, -(p.2 + q.2), 3] ∧ Cond2 p q := by
  constructor
  · exact cond_imp
  · rintro ⟨p, q, rfl, rfl, rfl, h⟩
    exact cond_of h

/-- 中点の条件は xy 平面での条件に帰着する。 -/
theorem midpoint_onXY (p q : ℝ × ℝ) : midpoint ℝ (onXY p) (onXY q) = onXY (midpoint ℝ p q) := by
  ext i
  fin_cases i <;> simp [onXY, midpoint_eq_smul_add]

/-- 線分の条件は xy 平面での条件に帰着する。 -/
theorem mem_segment_onXY (X p q : ℝ × ℝ) :
    onXY X ∈ segment ℝ (onXY p) (onXY q) ↔ X ∈ segment ℝ p q := by
  simp only [segment, Set.mem_ofPred_eq, smul_onXY_add, onXY_injective.eq_iff]

/-! ### xy 平面上の議論 -/

/-- 中点 M は円 (x - 3)² + y² = 4 上にあり，(5, 0) ではない。 -/
theorem midpoint_mem (p q : ℝ × ℝ) (h : Cond2 p q) :
    ((midpoint ℝ p q).1 - 3) ^ 2 + (midpoint ℝ p q).2 ^ 2 = 4 ∧ midpoint ℝ p q ≠ (5, 0) := by
  obtain ⟨hp, hq, hpq, hr⟩ := h
  simp only [midpoint_eq_smul_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, ne_eq, Prod.ext_iff, not_and]
  refine ⟨by norm_num; linarith, fun h1 h2 ↦ hpq ?_⟩
  -- p + q = (10, 0) なら |p - q|² = 2|p|² + 2|q|² - |p + q|² = 0
  norm_num at h1 h2
  have h : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by nlinarith
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h₂ : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact Prod.ext (by nlinarith [pow_eq_zero_iff (n := 2) (a := p.1 - q.1) two_ne_zero])
    (by nlinarith [pow_eq_zero_iff (n := 2) (a := p.2 - q.2) two_ne_zero])

/-- 線分 PQ 上の点 Y は円板 |Y| ≤ 5 内にあり，中点 M を通り OM に垂直な直線 Y·M = |M|² 上にある。 -/
theorem mem_segment_imp (p q Y : ℝ × ℝ) (h : Cond2 p q) (hY : Y ∈ segment ℝ p q) :
    Y.1 ^ 2 + Y.2 ^ 2 ≤ 25 ∧
      Y.1 * (midpoint ℝ p q).1 + Y.2 * (midpoint ℝ p q).2 =
        (midpoint ℝ p q).1 ^ 2 + (midpoint ℝ p q).2 ^ 2 := by
  obtain ⟨hp, hq, -, -⟩ := h
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hY
  simp only [midpoint_eq_smul_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  constructor
  · nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (p.1 - q.1))
      (sq_nonneg (p.2 - q.2)))]
  · norm_num
    linear_combination (a / 2 - 1 / 4) * hp + ((1 - a) / 2 - 1 / 4) * hq

/-- M が円 (x - 3)² + y² = 4 上にあり Y·M = |M|² ならば，Y は双曲線の2つの枝の間にある。 -/
theorem hyperbola_of (M Y : ℝ × ℝ) (hM : (M.1 - 3) ^ 2 + M.2 ^ 2 = 4)
    (hY : Y.1 * M.1 + Y.2 * M.2 = M.1 ^ 2 + M.2 ^ 2) :
    5 * (Y.1 - 3) ^ 2 - 4 * Y.2 ^ 2 ≤ 20 := by
  -- u = M₁ - 3 とおくと u(Y₁ - 6) + M₂ Y₂ = 13 - 3Y₁，これに Cauchy–Schwarz を使う
  have hlin : (M.1 - 3) * (Y.1 - 6) + M.2 * Y.2 = 13 - 3 * Y.1 := by linear_combination hY + hM
  have key : ((M.1 - 3) * (Y.1 - 6) + M.2 * Y.2) ^ 2 + ((M.1 - 3) * Y.2 - M.2 * (Y.1 - 6)) ^ 2 =
      ((M.1 - 3) ^ 2 + M.2 ^ 2) * ((Y.1 - 6) ^ 2 + Y.2 ^ 2) := by ring
  rw [hlin, hM] at key
  nlinarith [sq_nonneg ((M.1 - 3) * Y.2 - M.2 * (Y.1 - 6))]

/-- d² ≤ 4(a² + b²)，a² + b² > 0 なら u² + v² = 4，ua + vb = d を満たす (u, v) がある。
N = a² + b²，e = √(4N - d²) として u = (ad - be)/N，v = (bd + ae)/N。 -/
theorem exists_on_circle {a b d : ℝ} (hN : 0 < a ^ 2 + b ^ 2)
    (hdisc : d ^ 2 ≤ 4 * (a ^ 2 + b ^ 2)) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 = 4 ∧ u * a + v * b = d := by
  set N := a ^ 2 + b ^ 2
  set e := √(4 * N - d ^ 2)
  have he : e ^ 2 = 4 * N - d ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨(a * d - b * e) / N, (b * d + a * e) / N, ?_, ?_⟩
  · field_simp
    linear_combination (a ^ 2 + b ^ 2) * he
  · field_simp
    ring

/-- 逆に，領域内の点 Y（(5, 0) を除く）に対し，円 (x - 3)² + y² = 4 上の点 M ≠ (5, 0) で
Y·M = |M|² となるものがある。M = (3 + u, v) とおくと u(Y₁ - 6) + vY₂ = 13 - 3Y₁，u² + v² = 4。 -/
theorem exists_midpoint (Y : ℝ × ℝ) (hd : Y.1 ^ 2 + Y.2 ^ 2 ≤ 25)
    (hh : 5 * (Y.1 - 3) ^ 2 - 4 * Y.2 ^ 2 ≤ 20) (hne : Y ≠ (5, 0)) :
    ∃ M : ℝ × ℝ, (M.1 - 3) ^ 2 + M.2 ^ 2 = 4 ∧ M ≠ (5, 0) ∧
      Y.1 * M.1 + Y.2 * M.2 = M.1 ^ 2 + M.2 ^ 2 := by
  have hN : 0 < (Y.1 - 6) ^ 2 + Y.2 ^ 2 := by nlinarith [sq_nonneg Y.2]
  obtain ⟨u, v, huv, hlin⟩ := exists_on_circle hN (d := 13 - 3 * Y.1) (by nlinarith)
  refine ⟨(3 + u, v), by simpa using huv, ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hu, hv⟩ := h
    rw [show u = 2 by linarith, hv] at hlin
    have h5 : Y.1 = 5 := by linarith
    have h0 : Y.2 = 0 := by nlinarith [sq_nonneg Y.2]
    exact hne (Prod.ext h5 h0)
  · simp only
    linear_combination hlin - huv

/-- r = m₁² + m₂² > 0，r t² = 25 - r（t > 0）とし，P, Q = M ∓ t(-m₂, m₁) とおく。
直線 Y·M = r 上で円板内にある点 Y は Y = M + λ(-m₂, m₁)（|λ| ≤ t）と書けるので線分 PQ 上にある。 -/
theorem mem_segment_chord {m₁ m₂ t : ℝ} (hr₀ : 0 < m₁ ^ 2 + m₂ ^ 2) (ht : 0 < t)
    (ht2 : (m₁ ^ 2 + m₂ ^ 2) * t ^ 2 = 25 - (m₁ ^ 2 + m₂ ^ 2)) (Y : ℝ × ℝ)
    (hY : Y.1 * m₁ + Y.2 * m₂ = m₁ ^ 2 + m₂ ^ 2) (hd : Y.1 ^ 2 + Y.2 ^ 2 ≤ 25) :
    Y ∈ segment ℝ (m₁ - t * m₂, m₂ + t * m₁) (m₁ + t * m₂, m₂ - t * m₁) := by
  set r := m₁ ^ 2 + m₂ ^ 2
  set l := (Y.2 * m₁ - Y.1 * m₂) / r
  have hY₁ : Y.1 = m₁ - l * m₂ := by
    apply mul_left_cancel₀ hr₀.ne'
    dsimp [l]
    field_simp
    linear_combination m₁ * hY
  have hY₂ : Y.2 = m₂ + l * m₁ := by
    apply mul_left_cancel₀ hr₀.ne'
    dsimp [l]
    field_simp
    linear_combination m₂ * hY
  have hl : l ^ 2 ≤ t ^ 2 := by
    have : r * l ^ 2 ≤ r * t ^ 2 := by rw [hY₁, hY₂] at hd; nlinarith
    exact le_of_mul_le_mul_left this hr₀
  -- μ = λ/t ∈ [-1, 1] として Y = ((1 + μ)/2) P + ((1 - μ)/2) Q
  set μ := l / t
  have hμ : |μ| ≤ 1 := by
    rw [abs_div, abs_of_pos ht, div_le_one ht]
    exact abs_le_of_sq_le_sq' hl ht.le |>.elim (fun h1 h2 ↦ abs_le.2 ⟨h1, h2⟩)
  have hlμ : l = μ * t := by dsimp [μ]; field_simp
  obtain ⟨hμ₁, hμ₂⟩ := abs_le.1 hμ
  refine ⟨(1 + μ) / 2, (1 - μ) / 2, by linarith, by linarith, by ring, ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hY₁, hlμ]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hY₂, hlμ]
    ring

/-- 円 (x - 3)² + y² = 4 上の点 M ≠ (5, 0) に対し，M を中点とする弦 PQ が存在し，
直線 Y·M = |M|² 上で円板内にある点 Y はすべて線分 PQ 上にある。 -/
theorem exists_chord (M : ℝ × ℝ) (hM : (M.1 - 3) ^ 2 + M.2 ^ 2 = 4) (hne : M ≠ (5, 0)) :
    ∃ p q, Cond2 p q ∧ midpoint ℝ p q = M ∧
      ∀ Y : ℝ × ℝ, Y.1 * M.1 + Y.2 * M.2 = M.1 ^ 2 + M.2 ^ 2 → Y.1 ^ 2 + Y.2 ^ 2 ≤ 25 →
        Y ∈ segment ℝ p q := by
  obtain ⟨m₁, m₂⟩ := M
  simp only at hM ⊢
  set r := m₁ ^ 2 + m₂ ^ 2 with hr
  have hm₁ : 1 ≤ m₁ := by nlinarith [sq_nonneg m₂]
  have hr₀ : 0 < r := by positivity
  have hr₂₅ : r < 25 := by
    have hm₅ : m₁ ≤ 5 := by nlinarith [sq_nonneg m₂]
    rcases hm₅.lt_or_eq with h | rfl
    · nlinarith
    · exact (hne (by simp; nlinarith)).elim
  -- 半弦の長さの比 t = √((25 - r)/r)
  set t := √((25 - r) / r)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos (by linarith) hr₀)
  have ht2 : r * t ^ 2 = 25 - r := by
    rw [Real.sq_sqrt (div_pos (by linarith) hr₀).le]
    field_simp
  refine ⟨(m₁ - t * m₂, m₂ + t * m₁), (m₁ + t * m₂, m₂ - t * m₁), ⟨?_, ?_, ?_, ?_⟩, ?_,
    fun Y hY hd ↦ mem_segment_chord hr₀ ht ht2 Y hY hd⟩
  · linear_combination ht2
  · linear_combination ht2
  · intro h
    simp only [Prod.mk.injEq] at h
    nlinarith [h.2]
  · linear_combination 4 * hM
  · ext
    · simp only [midpoint_eq_smul_add, invOf_eq_inv, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      ring
    · simp only [midpoint_eq_smul_add, invOf_eq_inv, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      ring

/-- (1) 中点 M の軌跡は円 (x - 3)² + y² = 4 から点 (5, 0) を除いたもの。 -/
theorem part1 :
    {X : ℝ × ℝ | ∃ P Q R, Cond P Q R ∧ midpoint ℝ P Q = onXY X} =
      {X | (X.1 - 3) ^ 2 + X.2 ^ 2 = 4} \ {(5, 0)} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, Q, R, hc, hm⟩
    obtain ⟨p, q, rfl, rfl, -, h⟩ := (cond_iff P Q R).1 hc
    rw [midpoint_onXY, onXY_injective.eq_iff] at hm
    exact hm ▸ midpoint_mem p q h
  · rintro ⟨hX, hne⟩
    obtain ⟨p, q, h, hm, -⟩ := exists_chord X hX hne
    exact ⟨_, _, _, (cond_iff _ _ _).2 ⟨p, q, rfl, rfl, rfl, h⟩, by rw [midpoint_onXY, hm]⟩

/-- (2) 線分 PQ の通過範囲は，円板 x² + y² ≤ 25 と双曲線 (x - 3)²/4 - y²/5 = 1 の
2つの枝の間（境界を含む）の共通部分から，点 (5, 0) を除いたもの。 -/
theorem part2 :
    {X : ℝ × ℝ | ∃ P Q R, Cond P Q R ∧ onXY X ∈ segment ℝ P Q} =
      {X | X.1 ^ 2 + X.2 ^ 2 ≤ 25 ∧ 5 * (X.1 - 3) ^ 2 - 4 * X.2 ^ 2 ≤ 20} \ {(5, 0)} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, Q, R, hc, hX⟩
    obtain ⟨p, q, rfl, rfl, -, h⟩ := (cond_iff P Q R).1 hc
    rw [mem_segment_onXY] at hX
    obtain ⟨hd, hl⟩ := mem_segment_imp p q X h hX
    obtain ⟨hM, hne⟩ := midpoint_mem p q h
    refine ⟨⟨hd, hyperbola_of _ X hM hl⟩, ?_⟩
    -- X = (5, 0) なら M = (5, 0) となって矛盾
    rintro rfl
    refine hne (Prod.ext ?_ ?_)
    · simp only at hl
      nlinarith [sq_nonneg ((midpoint ℝ p q).1 - 5), sq_nonneg (midpoint ℝ p q).2]
    · simp only at hl
      nlinarith [sq_nonneg ((midpoint ℝ p q).1 - 5), sq_nonneg (midpoint ℝ p q).2]
  · rintro ⟨⟨hd, hh⟩, hne⟩
    obtain ⟨M, hM, hMne, hl⟩ := exists_midpoint X hd hh hne
    obtain ⟨p, q, h, -, hseg⟩ := exists_chord M hM hMne
    exact ⟨_, _, _, (cond_iff _ _ _).2 ⟨p, q, rfl, rfl, rfl, h⟩,
      (mem_segment_onXY X p q).2 (hseg X hl hd)⟩

end TodaiMath.Y2026.Science.Problem03
