module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem06

open Finset

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open scoped Classical in
/-- xy 平面の点で x 座標と y 座標がともに 1 以上 n 以下の整数であるもの全体の集合 A。 -/
noncomputable def A (n : ℕ) : Finset Plane :=
  (Icc (1 : ℤ) n ×ˢ Icc (1 : ℤ) n).image fun p ↦ !₂[(p.1 : ℝ), (p.2 : ℝ)]

open scoped Classical in
/-- 事象 E の確率：A から異なる 2 点 P，Q を選ぶ選び方（P，Q の順序を区別した組 (P, Q)。どれも
同様に確からしい）のうち E を満たすものの割合。 -/
noncomputable def prob (n : ℕ) (E : Plane → Plane → Prop) : ℚ :=
  #{ω ∈ (A n).offDiag | E ω.1 ω.2} / #(A n).offDiag

/-- PR = QR = 1 となる A の点 R が存在する。 -/
def HasR (n : ℕ) (P Q : Plane) : Prop :=
  ∃ R ∈ A n, dist P R = 1 ∧ dist Q R = 1

/-- (2) の対象：P = (3, 3) のとき，PR = QR = 1 となる A の点 R が存在する条件付き確率。 -/
noncomputable def condProb (n : ℕ) : ℚ :=
  prob n (fun P Q ↦ P = !₂[3, 3] ∧ HasR n P Q) / prob n (fun P _ ↦ P = !₂[3, 3])

/-- 証明用：整数の組 (x, y) を座標とする点。 -/
noncomputable def pt (p : ℤ × ℤ) : Plane := !₂[(p.1 : ℝ), (p.2 : ℝ)]

/-- 証明用：1 以上 n 以下の整数の組 (x, y) 全体（A の点の座標全体）。 -/
def grid (n : ℕ) : Finset (ℤ × ℤ) := Icc (1 : ℤ) n ×ˢ Icc (1 : ℤ) n

/-- 座標が異なる点は異なる。 -/
theorem pt_injective : Function.Injective pt := by
  intro p q h
  have h₀ := congrArg (fun v : Plane ↦ v 0) h
  have h₁ := congrArg (fun v : Plane ↦ v 1) h
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_inj] at h₀ h₁
  exact Prod.ext h₀ h₁

open scoped Classical in
/-- A は 1 以上 n 以下の整数の組 (x, y) を座標とする点全体。 -/
theorem A_eq (n : ℕ) : A n = (grid n).image pt := rfl

/-- 1 以上 n 以下の整数の組 (x, y) は n² 個。 -/
theorem card_grid (n : ℕ) : #(grid n) = n ^ 2 := by
  simp [grid, sq]

/-- A から異なる 2 点 P，Q を選ぶ選び方（順序を区別する）は n²(n² - 1) 通り。 -/
theorem card_offDiag (n : ℕ) : (#(A n).offDiag : ℚ) = n ^ 2 * (n ^ 2 - 1) := by
  classical
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), A_eq,
    card_image_of_injective _ pt_injective, card_grid]
  push_cast
  ring

/-- 事象 E の確率は，E を満たす 2 点の座標の組 (P, Q)（P ≠ Q）全体 S の個数を n²(n² - 1) で
割ったもの。 -/
theorem prob_eq (n : ℕ) (E : Plane → Plane → Prop) (S : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hS : ∀ ω, ω ∈ S ↔ ω ∈ grid n ×ˢ grid n ∧ ω.1 ≠ ω.2 ∧ E (pt ω.1) (pt ω.2)) :
    prob n E = #S / (n ^ 2 * (n ^ 2 - 1)) := by
  classical
  rw [prob, card_offDiag, ← card_image_of_injective S (pt_injective.prodMap pt_injective)]
  congr 3
  ext ⟨P, Q⟩
  simp only [mem_filter, mem_offDiag, A_eq, mem_image, hS, mem_product, Prod.map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hne⟩, hE⟩
    exact ⟨(p, q), ⟨⟨hp, hq⟩, fun h ↦ hne (congrArg pt h), hE⟩, rfl, rfl⟩
  · rintro ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hne, hE⟩, rfl, rfl⟩
    exact ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, fun h ↦ hne (pt_injective h)⟩, hE⟩

/-- 2 点間の距離の 2 乗は，x 座標の差の 2 乗と y 座標の差の 2 乗の和。 -/
theorem dist_pt_sq (p q : ℤ × ℤ) :
    dist (pt p) (pt q) ^ 2 = (((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [pt, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  push_cast
  ring

/-- PQ = 1 となるのは，x 座標が同じで y 座標の差が 1 であるときと，x 座標の差が 1 で y 座標が
同じであるとき。 -/
theorem dist_pt_eq_one_iff (p q : ℤ × ℤ) :
    dist (pt p) (pt q) = 1 ↔ q - p ∈ ({(0, 1), (0, -1), (1, 0), (-1, 0)} : Finset (ℤ × ℤ)) := by
  rw [← pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero, dist_pt_sq]
  obtain ⟨x₁, y₁⟩ := p
  obtain ⟨x₂, y₂⟩ := q
  simp only [Prod.mk_sub_mk, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have h : (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 = 1 := by exact_mod_cast h
    have ha : |x₂ - x₁| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (y₂ - y₁)])
    have hb : |y₂ - y₁| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (x₂ - x₁)])
    rw [abs_le] at ha hb
    generalize x₂ - x₁ = a at *
    generalize y₂ - y₁ = b at *
    obtain ⟨ha₁, ha₂⟩ := ha
    obtain ⟨hb₁, hb₂⟩ := hb
    interval_cases a <;> interval_cases b <;> simp_all
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> rw [h₁, h₂] <;> norm_num

/-- 1 以上 n 以下の整数 x で，x + a も 1 以上 n 以下であるものは n - |a| 個（|a| ≤ n）。 -/
theorem card_shift_one (n : ℕ) (a : ℤ) (ha : |a| ≤ n) :
    (#{x ∈ Icc (1 : ℤ) n | x + a ∈ Icc (1 : ℤ) n} : ℤ) = n - |a| := by
  rcases le_total 0 a with h | h
  · have hs : {x ∈ Icc (1 : ℤ) n | x + a ∈ Icc (1 : ℤ) n} = Icc (1 : ℤ) (n - a) := by
      ext x
      simp only [mem_filter, mem_Icc]
      omega
    rw [abs_of_nonneg h] at ha ⊢
    rw [hs, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  · have hs : {x ∈ Icc (1 : ℤ) n | x + a ∈ Icc (1 : ℤ) n} = Icc (1 - a) (n : ℤ) := by
      ext x
      simp only [mem_filter, mem_Icc]
      omega
    rw [abs_of_nonpos h] at ha ⊢
    rw [hs, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring

/-- Q の座標が P の座標に (a, b) を加えたものであるような A の 2 点の組 (P, Q) は，
x 座標の選び方が n - |a| 通り，y 座標の選び方が n - |b| 通りで，(n - |a|)(n - |b|) 通り
（|a| ≤ n，|b| ≤ n）。 -/
theorem card_shift (n : ℕ) (d : ℤ × ℤ) (h₁ : |d.1| ≤ n) (h₂ : |d.2| ≤ n) :
    (#{ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + d} : ℤ) = (n - |d.1|) * (n - |d.2|) := by
  have h : {ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + d} =
      ({x ∈ Icc (1 : ℤ) n | x + d.1 ∈ Icc (1 : ℤ) n} ×ˢ
        {y ∈ Icc (1 : ℤ) n | y + d.2 ∈ Icc (1 : ℤ) n}).image fun p ↦ (p, p + d) := by
    ext ⟨p, q⟩
    simp only [grid, mem_filter, mem_product, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨hp, hq⟩, rfl⟩
      exact ⟨p.1, p.2, ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hx'⟩, hy, hy'⟩, rfl, rfl⟩
      exact ⟨⟨⟨hx, hy⟩, hx', hy'⟩, rfl⟩
  rw [h, card_image_of_injective _ (fun p q h ↦ (Prod.mk.inj h).1), card_product, Nat.cast_mul,
    card_shift_one n d.1 h₁, card_shift_one n d.2 h₂]

/-- Q の座標から P の座標を引いた差が D に属するような A の 2 点の組 (P, Q) の個数は，
D の各 d についての，差が d である組の個数の和。 -/
theorem card_sub_mem_eq_sum (n : ℕ) (D : Finset (ℤ × ℤ)) :
    #{ω ∈ grid n ×ˢ grid n | ω.2 - ω.1 ∈ D} =
      ∑ d ∈ D, #{ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + d} := by
  rw [card_eq_sum_card_fiberwise (f := fun ω : (ℤ × ℤ) × (ℤ × ℤ) ↦ ω.2 - ω.1)
    (s := {ω ∈ grid n ×ˢ grid n | ω.2 - ω.1 ∈ D}) (t := D)
    (fun ω hω ↦ (mem_filter.1 (mem_coe.1 hω)).2)]
  refine sum_congr rfl fun d hd ↦ congrArg card ?_
  rw [filter_filter]
  refine filter_congr fun ω _ ↦ ?_
  constructor
  · rintro ⟨_, rfl⟩
    abel
  · intro h
    rw [h, add_sub_cancel_left]
    exact ⟨hd, rfl⟩

/-- Q の座標から P の座標を引いた差が D に属するような A の 2 点の組 (P, Q) の個数は，
D の各 (a, b) についての (n - |a|)(n - |b|) の和（|a| ≤ n，|b| ≤ n）。 -/
theorem card_sub_mem (n : ℕ) (D : Finset (ℤ × ℤ)) (hD : ∀ d ∈ D, |d.1| ≤ n ∧ |d.2| ≤ n) :
    (#{ω ∈ grid n ×ˢ grid n | ω.2 - ω.1 ∈ D} : ℤ) = ∑ d ∈ D, (n - |d.1|) * (n - |d.2|) := by
  rw [card_sub_mem_eq_sum, Nat.cast_sum]
  exact sum_congr rfl fun d hd ↦ card_shift n d (hD d hd).1 (hD d hd).2

/-- A の 2 点 P，Q について，P ≠ Q で PR = QR = 1 となる A の点 R が存在するのは，PQ が座標軸に
平行で PQ = 2 であるときと，P，Q が 1 辺の長さが 1 の正方形の対角線の両端であるとき。 -/
theorem hasR_pt_iff (n : ℕ) {p q : ℤ × ℤ} (hp : p ∈ grid n) (hq : q ∈ grid n) :
    p ≠ q ∧ HasR n (pt p) (pt q) ↔ q - p ∈ ({(0, 2), (0, -2), (2, 0), (-2, 0),
      (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by
  classical
  obtain ⟨x₁, y₁⟩ := p
  obtain ⟨x₂, y₂⟩ := q
  simp only [grid, mem_product, mem_Icc] at hp hq
  simp only [ne_eq, Prod.mk_sub_mk, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, R, hR, h₁, h₂⟩
    rw [A_eq, mem_image] at hR
    obtain ⟨⟨x, y⟩, -, rfl⟩ := hR
    rw [dist_pt_eq_one_iff] at h₁ h₂
    simp only [Prod.mk_sub_mk, mem_insert, mem_singleton, Prod.mk.injEq] at h₁ h₂
    -- R は P の上下左右の 4 通り，Q は R の上下左右の 4 通り
    rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> omega
  · -- R として，PQ = 2 のときは PQ の中点，対角線の両端のときは正方形の残りの頂点をとる
    have key : ∀ x y : ℤ, (1 ≤ x ∧ x ≤ n) ∧ 1 ≤ y ∧ y ≤ n →
        (x, y) - (x₁, y₁) ∈ ({(0, 1), (0, -1), (1, 0), (-1, 0)} : Finset (ℤ × ℤ)) →
        (x, y) - (x₂, y₂) ∈ ({(0, 1), (0, -1), (1, 0), (-1, 0)} : Finset (ℤ × ℤ)) →
        HasR n (pt (x₁, y₁)) (pt (x₂, y₂)) := fun x y hxy h₁ h₂ ↦
      ⟨pt (x, y), by rw [A_eq]; exact mem_image_of_mem _ (by simpa [grid] using hxy),
        (dist_pt_eq_one_iff _ _).2 h₁, (dist_pt_eq_one_iff _ _).2 h₂⟩
    simp only [Prod.mk_sub_mk, mem_insert, mem_singleton, Prod.mk.injEq] at key
    rintro (h | h | h | h | h | h | h | h)
    · exact ⟨by omega, key x₁ (y₁ + 1) (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, key x₁ (y₁ - 1) (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, key (x₁ + 1) y₁ (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, key (x₁ - 1) y₁ (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, key (x₁ + 1) y₁ (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, key (x₁ + 1) y₁ (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, key (x₁ - 1) y₁ (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, key (x₁ - 1) y₁ (by omega) (by omega) (by omega)⟩

/-- PQ = 1 となる 2 点 P，Q の選び方は，x 座標が同じで y 座標の差が 1 であるものが 2n(n - 1) 通り，
x 座標の差が 1 で y 座標が同じであるものが 2n(n - 1) 通りで，全部で 4n(n - 1) 通り。 -/
theorem card_dist_eq_one (n : ℕ) (hn : 1 ≤ n) :
    (#{ω ∈ grid n ×ˢ grid n |
      ω.2 - ω.1 ∈ ({(0, 1), (0, -1), (1, 0), (-1, 0)} : Finset (ℤ × ℤ))} : ℚ) =
      4 * n * (n - 1) := by
  have h := card_sub_mem n {(0, 1), (0, -1), (1, 0), (-1, 0)} (by simp; omega)
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  simp only [abs_zero, abs_one, abs_neg] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  rw [h']
  ring

/-- (1) PQ = 1 となる確率は 4/(n(n + 1))。 -/
theorem part1 (n : ℕ) (hn : 5 ≤ n) :
    prob n (fun P Q ↦ dist P Q = 1) = 4 / (n * (n + 1)) := by
  have hS : ∀ ω, ω ∈ {ω ∈ grid n ×ˢ grid n |
      ω.2 - ω.1 ∈ ({(0, 1), (0, -1), (1, 0), (-1, 0)} : Finset (ℤ × ℤ))} ↔
      ω ∈ grid n ×ˢ grid n ∧ ω.1 ≠ ω.2 ∧ dist (pt ω.1) (pt ω.2) = 1 := by
    intro ω
    rw [mem_filter, dist_pt_eq_one_iff]
    refine and_congr_right fun _ ↦ (and_iff_right_of_imp fun h hne ↦ ?_).symm
    rw [hne, sub_self] at h
    exact absurd h (by decide)
  have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have h₀ : (0 : ℚ) < n := by linarith
  have h₁ : (0 : ℚ) < n ^ 2 - 1 := by nlinarith
  rw [prob_eq n _ _ hS, card_dist_eq_one n (by omega),
    div_eq_div_iff (mul_pos (pow_pos h₀ 2) h₁).ne' (mul_pos h₀ (by linarith)).ne']
  ring

/-- 点 P が (3, 3) であるのは，P の座標の組が (3, 3) のとき。 -/
theorem pt_eq_iff (p : ℤ × ℤ) : pt p = !₂[3, 3] ↔ p = (3, 3) := by
  have h : pt (3, 3) = !₂[3, 3] := by simp [pt]
  rw [← h, pt_injective.eq_iff]

/-- P = (3, 3) のとき，PR = QR = 1 となる A の点 R が存在するような A の点 Q（Q ≠ P）は
(3, 5)，(3, 1)，(5, 3)，(1, 3)，(4, 4)，(4, 2)，(2, 4)，(2, 2) の 8 点（n ≥ 5）。 -/
theorem hasR_three_iff (n : ℕ) (hn : 5 ≤ n) (q : ℤ × ℤ) :
    q ∈ grid n ∧ (3, 3) ≠ q ∧ HasR n (pt (3, 3)) (pt q) ↔
      q ∈ ({(3, 5), (3, 1), (5, 3), (1, 3), (4, 4), (4, 2), (2, 4), (2, 2)} : Finset (ℤ × ℤ)) := by
  obtain ⟨x, y⟩ := q
  have hp : ((3, 3) : ℤ × ℤ) ∈ grid n := by
    simp only [grid, mem_product, mem_Icc]
    omega
  -- Q - P が (0, ±2)，(±2, 0)，(±1, ±1) のいずれかであるのは，Q が 8 点のいずれかのとき
  have hD : (x, y) - (3, 3) ∈ ({(0, 2), (0, -2), (2, 0), (-2, 0),
      (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ)) ↔
      (x, y) ∈ ({(3, 5), (3, 1), (5, 3), (1, 3),
        (4, 4), (4, 2), (2, 4), (2, 2)} : Finset (ℤ × ℤ)) := by
    simp only [Prod.mk_sub_mk, mem_insert, mem_singleton, Prod.mk.injEq, sub_eq_iff_eq_add]
    norm_num
  constructor
  · rintro ⟨hq, h⟩
    exact hD.1 ((hasR_pt_iff n hp hq).1 h)
  · intro h
    -- n ≥ 5 より，8 点はすべて A の点
    have hq : (x, y) ∈ grid n := by
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
      simp only [grid, mem_product, mem_Icc]
      rcases h with h | h | h | h | h | h | h | h <;> omega
    exact ⟨hq, (hasR_pt_iff n hp hq).2 (hD.2 h)⟩

/-- (2) P = (3, 3) のとき，PR = QR = 1 となる A の点 R が存在する条件付き確率は 8/(n² - 1)。 -/
theorem part2 (n : ℕ) (hn : 5 ≤ n) : condProb n = 8 / (n ^ 2 - 1) := by
  have hp : ((3, 3) : ℤ × ℤ) ∈ grid n := by
    simp only [grid, mem_product, mem_Icc]
    omega
  -- P = (3, 3) で R が存在するのは，Q が 8 点のいずれかのとき
  have hS₁ : ∀ ω, ω ∈ ({(3, 3)} : Finset (ℤ × ℤ)) ×ˢ ({(3, 5), (3, 1), (5, 3), (1, 3),
      (4, 4), (4, 2), (2, 4), (2, 2)} : Finset (ℤ × ℤ)) ↔
      ω ∈ grid n ×ˢ grid n ∧ ω.1 ≠ ω.2 ∧ pt ω.1 = !₂[3, 3] ∧ HasR n (pt ω.1) (pt ω.2) := by
    rintro ⟨p, q⟩
    rw [mem_product, mem_singleton, ← hasR_three_iff n hn q, pt_eq_iff, mem_product]
    constructor
    · rintro ⟨rfl, hq, hne, h⟩
      exact ⟨⟨hp, hq⟩, hne, rfl, h⟩
    · rintro ⟨⟨_, hq⟩, hne, rfl, h⟩
      exact ⟨rfl, hq, hne, h⟩
  -- P = (3, 3) となるのは，Q が (3, 3) 以外の A の点のとき
  have hS₂ : ∀ ω, ω ∈ ({(3, 3)} : Finset (ℤ × ℤ)) ×ˢ (grid n).erase (3, 3) ↔
      ω ∈ grid n ×ˢ grid n ∧ ω.1 ≠ ω.2 ∧ pt ω.1 = !₂[3, 3] := by
    rintro ⟨p, q⟩
    rw [mem_product, mem_singleton, mem_erase, pt_eq_iff, mem_product]
    constructor
    · rintro ⟨rfl, hne, hq⟩
      exact ⟨⟨hp, hq⟩, hne.symm, rfl⟩
    · rintro ⟨⟨_, hq⟩, hne, rfl⟩
      exact ⟨rfl, hne.symm, hq⟩
  have h₈ : #({(3, 5), (3, 1), (5, 3), (1, 3), (4, 4), (4, 2), (2, 4), (2, 2)} :
      Finset (ℤ × ℤ)) = 8 := by decide
  -- Q の選び方は n² - 1 通り
  have hc : (#((grid n).erase (3, 3)) : ℚ) = n ^ 2 - 1 := by
    have h := card_erase_add_one hp
    rw [card_grid] at h
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h
  have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have h₁ : (0 : ℚ) < n ^ 2 - 1 := by nlinarith
  have h₀ : (n : ℚ) ^ 2 * (n ^ 2 - 1) ≠ 0 := (mul_pos (by nlinarith) h₁).ne'
  rw [condProb, prob_eq n _ _ hS₁, prob_eq n _ _ hS₂, card_product, card_product, card_singleton,
    one_mul, one_mul, hc, div_div_div_cancel_right₀ h₀, h₈, Nat.cast_ofNat]

/-- PR = QR = 1 となる A の点 R が存在する確率は，PQ が座標軸に平行で PQ = 2 であるか，P，Q が
1 辺の長さが 1 の正方形の対角線の両端であるような 2 点 P，Q の選び方の個数を n²(n² - 1) で
割ったもの。 -/
theorem prob_hasR_eq (n : ℕ) :
    prob n (HasR n) = #{ω ∈ grid n ×ˢ grid n | ω.2 - ω.1 ∈ ({(0, 2), (0, -2), (2, 0), (-2, 0),
      (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ))} / (n ^ 2 * (n ^ 2 - 1)) := by
  refine prob_eq n _ _ fun ω ↦ ?_
  rw [mem_filter]
  exact and_congr_right fun hω ↦ (hasR_pt_iff n (mem_product.1 hω).1 (mem_product.1 hω).2).symm

/-- PR = QR = 1 となる A の点 R が存在する 2 点 P，Q の選び方は，PQ が座標軸に平行で PQ = 2
であるものが 4n(n - 2) 通り，P，Q が 1 辺の長さが 1 の正方形の対角線の両端であるものが
4(n - 1)² 通り（n ≥ 2）。 -/
theorem card_hasR (n : ℕ) (hn : 2 ≤ n) :
    (#{ω ∈ grid n ×ˢ grid n | ω.2 - ω.1 ∈ ({(0, 2), (0, -2), (2, 0), (-2, 0),
      (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ))} : ℚ) =
      4 * n * (n - 2) + 4 * (n - 1) ^ 2 := by
  have h := card_sub_mem n {(0, 2), (0, -2), (2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)}
    (by simp; omega)
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton] at h
  simp only [abs_zero, abs_one, abs_neg, abs_two] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  rw [h']
  ring

/-- (3) PR = QR = 1 となる A の点 R が存在する確率は 4(2n² - 4n + 1)/(n²(n² - 1))。 -/
theorem part3 (n : ℕ) (hn : 5 ≤ n) :
    prob n (HasR n) = 4 * (2 * n ^ 2 - 4 * n + 1) / (n ^ 2 * (n ^ 2 - 1)) := by
  rw [prob_hasR_eq, card_hasR n (by omega)]
  congr 1
  ring

namespace Alt.Diagonal

/-- 直線 y = x + k 上の A の 2 点 P，Q で，Q が P の右上にあり PQ = √2 であるものの選び方は
m - |k| 通り（n = m + 1，|k| ≤ m）。 -/
theorem card_line (m : ℕ) (k : ℤ) (hk : |k| ≤ m) :
    (#{ω ∈ grid (m + 1) ×ˢ grid (m + 1) | ω.2 = ω.1 + (1, 1) ∧ ω.1.2 - ω.1.1 = k} : ℤ) =
      m - |k| := by
  have h : {ω ∈ grid (m + 1) ×ˢ grid (m + 1) | ω.2 = ω.1 + (1, 1) ∧ ω.1.2 - ω.1.1 = k} =
      {x ∈ Icc (1 : ℤ) m | x + k ∈ Icc (1 : ℤ) m}.image
        fun x ↦ ((x, x + k), (x + 1, x + k + 1)) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    simp only [grid, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq, Prod.mk_add_mk,
      Nat.cast_add, Nat.cast_one]
    constructor
    · rintro ⟨h, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨x₁, by omega, ⟨rfl, by ring⟩, rfl, by ring⟩
    · rintro ⟨x, hx, ⟨rfl, rfl⟩, rfl, rfl⟩
      omega
  rw [h, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj (Prod.mk.inj h).1).1),
    card_shift_one m k hk]

/-- 0 + 1 + ⋯ + (m - 1) + m + (m - 1) + ⋯ + 1 + 0 = m²。 -/
theorem sum_sub_abs (m : ℕ) : ∑ k ∈ Icc (-(m : ℤ)) m, ((m : ℤ) - |k|) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m : ℤ) + 1)) (insert ((m : ℤ) + 1) (Icc (-(m : ℤ)) m)) := by
      ext k
      simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have h₂ : ∀ k ∈ Icc (-(m : ℤ)) m, ((m + 1 : ℕ) : ℤ) - |k| = ((m : ℤ) - |k|) + 1 :=
      fun k _ ↦ by push_cast; ring
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), sum_congr rfl h₂, sum_add_distrib, ih,
      sum_const, Int.card_Icc, abs_neg, abs_of_nonneg (by positivity)]
    have h₃ : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [h₃]
    push_cast
    ring

/-- Q が P の右上にあり PQ = √2 であるような A の 2 点 P，Q の選び方（直線 PQ の傾きは 1）は，
直線 y = x + k（k = -m, …, m）ごとに数えて m² 通り（n = m + 1）。 -/
theorem card_shift_one_one (m : ℕ) :
    (#{ω ∈ grid (m + 1) ×ˢ grid (m + 1) | ω.2 = ω.1 + (1, 1)} : ℤ) = m ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun ω : (ℤ × ℤ) × (ℤ × ℤ) ↦ ω.1.2 - ω.1.1)
    (s := {ω ∈ grid (m + 1) ×ˢ grid (m + 1) | ω.2 = ω.1 + (1, 1)}) (t := Icc (-(m : ℤ)) m) ?_,
    Nat.cast_sum, ← sum_sub_abs]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [filter_filter, card_line m k (abs_le.2 (mem_Icc.1 hk))]
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h
    simp only [grid, coe_filter, mem_product, mem_Icc, Prod.mk_add_mk, Prod.mk.injEq,
      Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] at h
    simp only [coe_Icc, Set.mem_Icc]
    omega

/-- P と Q を入れ替えると，Q の座標から P の座標を引いた差が -d の組と d の組が対応する。 -/
theorem card_shift_neg (n : ℕ) (d : ℤ × ℤ) :
    #{ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + -d} = #{ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + d} := by
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨p, q⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Prod.swap_prod_mk] at h ⊢
    exact ⟨h.1.symm, by rw [h.2]; abel⟩
  · rintro ⟨p, q⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Prod.swap_prod_mk] at h ⊢
    exact ⟨h.1.symm, by rw [h.2]; abel⟩

/-- 直線 y = (n + 1)/2 に関する対称移動で，Q の座標から P の座標を引いた差が (a, -b) の組と
(a, b) の組が対応する。 -/
theorem card_shift_reflect (n : ℕ) (a b : ℤ) :
    #{ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + (a, -b)} =
      #{ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + (a, b)} := by
  have key : ∀ c : ℤ, ∀ ω ∈ {ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + (a, -c)},
      Prod.map (fun p : ℤ × ℤ ↦ (p.1, n + 1 - p.2)) (fun p : ℤ × ℤ ↦ (p.1, n + 1 - p.2)) ω ∈
        {ω ∈ grid n ×ˢ grid n | ω.2 = ω.1 + (a, c)} := by
    rintro c ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ h
    simp only [grid, mem_filter, mem_product, mem_Icc, Prod.mk_add_mk, Prod.mk.injEq,
      Prod.map_apply] at h ⊢
    omega
  have key' := key (-b)
  rw [neg_neg] at key'
  refine card_nbij' _ _ (fun ω hω ↦ key b ω hω) (fun ω hω ↦ key' ω hω) ?_ ?_ <;>
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ _
    simp

/-- PR = QR = 1 となる A の点 R が存在する 2 点 P，Q の選び方は，PQ が座標軸に平行で PQ = 2
であるものが 4n(n - 2) 通り，PQ = √2 であるものが，直線 PQ の傾きが 1 のもの 2(n - 1)² 通りと
-1 のもの 2(n - 1)² 通り（n ≥ 2）。 -/
theorem card_hasR (n : ℕ) (hn : 2 ≤ n) :
    (#{ω ∈ grid n ×ˢ grid n | ω.2 - ω.1 ∈ ({(0, 2), (0, -2), (2, 0), (-2, 0),
      (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ))} : ℚ) =
      4 * n * (n - 2) + 4 * (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- PQ が座標軸に平行で PQ = 2
  have e₁ := card_shift (m + 1) (0, 2) (by simp; omega) (by simp; omega)
  have e₂ := card_shift (m + 1) (0, -2) (by simp; omega) (by simp; omega)
  have e₃ := card_shift (m + 1) (2, 0) (by simp; omega) (by simp; omega)
  have e₄ := card_shift (m + 1) (-2, 0) (by simp; omega) (by simp; omega)
  simp only [abs_zero, abs_neg, abs_two] at e₁ e₂ e₃ e₄
  -- 直線 PQ の傾きが 1
  have d₁ := card_shift_one_one m
  have d₂ : (#{ω ∈ grid (m + 1) ×ˢ grid (m + 1) | ω.2 = ω.1 + (-1, -1)} : ℤ) = m ^ 2 := by
    rw [← d₁, ← card_shift_neg (m + 1) (1, 1)]
    rfl
  -- 直線 PQ の傾きが -1
  have d₃ : (#{ω ∈ grid (m + 1) ×ˢ grid (m + 1) | ω.2 = ω.1 + (1, -1)} : ℤ) = m ^ 2 := by
    rw [← d₁, card_shift_reflect]
  have d₄ : (#{ω ∈ grid (m + 1) ×ˢ grid (m + 1) | ω.2 = ω.1 + (-1, 1)} : ℤ) = m ^ 2 := by
    rw [← d₃, ← card_shift_neg (m + 1) (1, -1)]
    rfl
  have h := congrArg (Nat.cast : ℕ → ℤ) (card_sub_mem_eq_sum (m + 1)
    {(0, 2), (0, -2), (2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)})
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton] at h
  push_cast at h
  rw [e₁, e₂, e₃, e₄, d₁, d₂, d₃, d₄] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  rw [h']
  push_cast
  ring

/-- (3) 別解（傾き ±1 の直線ごとの数え上げ）：PR = QR = 1 となる A の点 R が存在する確率は
4(2n² - 4n + 1)/(n²(n² - 1))。 -/
theorem part3 (n : ℕ) (hn : 5 ≤ n) :
    prob n (HasR n) = 4 * (2 * n ^ 2 - 4 * n + 1) / (n ^ 2 * (n ^ 2 - 1)) := by
  rw [prob_hasR_eq, Alt.Diagonal.card_hasR n (by omega)]
  congr 1
  ring

end Alt.Diagonal

end NyushiMath.Chiba.Y2026.General.Problem06
