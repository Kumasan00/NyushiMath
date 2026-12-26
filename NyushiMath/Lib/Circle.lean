module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Sphere
import NyushiMath.Lib.Vector

/-!
# 円と直線・2円の位置関係

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 円と直線の位置関係：中心と直線の距離 d と半径 r について，d < r なら2点で交わり，
  d = r なら接し（共有点1個），d > r なら共有点をもたない。
- 2円の位置関係：半径 r₁, r₂ の2円の中心間の距離 d について，|r₁ - r₂| < d < r₁ + r₂ なら
  2点で交わり，d = r₁ + r₂（外接）または d = |r₁ - r₂|（内接）なら共有点1個，それ以外は0個。
  共有点をもつのは |r₁ - r₂| ≤ d ≤ r₁ + r₂ のとき（2球面も同じ）。
- 2円（2球面）が外接する条件：半径 a, b の2円が外接する（共有点がただ1つで，内部が共有点をもたない）
  のは，中心間の距離が a + b のとき。接点は中心を結ぶ線分を a : b に内分する点。
- 接線と半径：円と直線の共有点が Q だけであることと，Q が円上にあり，直線が Q を通って
  Q における半径に垂直であること（`EuclideanGeometry.Sphere.IsTangentAt`）は同値（球と平面も同じ）。
  円と直線が接することは，直線が円上のある点での接線（`EuclideanGeometry.Sphere.orthRadius`）で
  あることとも同値で，円上の点 (x₁, y₁) での接線は (x₁ - a)(x - a) + (y₁ - b)(y - b) = r²。
  直線が2点 X，Y を通るときは，垂直であることを内積 XY→・(Q - 中心) = 0 で書ける。円が辺 XY に
  辺上の点で接すること（内接円の条件）も，接点を X + t(Y - X)（0 ≤ t ≤ 1）とおいて同じ形で書ける。
- 楕円の接線の方程式：楕円 A(x - x₀)² + B(y - y₀)² = k（A，B > 0，k ≠ 0。A = B なら円）と直線の
  共有点が P(p, q) だけであることは，P が楕円上にあり，直線が
  A(p - x₀)(x - x₀) + B(q - y₀)(y - y₀) = k であることと同値。
- 2円の共有点を通る直線（根軸）：2円の共有点は，一方の円と，2円の方程式の差をとった直線の共有点。
- 円と直線が共有点をもつ条件：中心と直線の距離が半径以下のとき（球と直線・平面も同じ）。
- 球面と平面の交わり：中心から平面までの距離が d ≤ r のとき，半径 r の球面と平面の交わりは，
  中心から平面に下ろした垂線の足を中心とする半径 √(r² - d²) の円（三平方の定理）。
- 円周（球面）上の点と定点の距離の最大値・最小値：中心 O，半径 r の円周上の点 X と，円の平面上の
  定点 M（M ≠ O）の距離 XM の最大値は r + OM，最小値は |r - OM|。それぞれをとる点は，直線 OM と
  円の2つの交点のうち，O から見て M と反対側の点と，M と同じ側の点で，ただ1つ。
- 円が直線に接する条件：円と直線が接すること（共有点がただ1つ）と，中心と直線の距離が
  半径に等しいことは同値（球と平面も同じ）。
- 円と直線を方程式で与えた座標平面 `ℝ × ℝ` の形：直線 ax + by + c = 0（または y = mx + k）と
  円 (x - x₀)² + (y - y₀)² = r² の共有点の個数，接する条件（中心と直線の距離 = 半径），
  接点（中心から直線に下ろした垂線の足）。

円は `Metric.sphere`（中心・半径を変数にとるときは `EuclideanGeometry.Sphere`），共有点の個数は
`Set.encard` で書く。円と直線が接することは共有点がただ1つであること（接点 Q を名指すなら
`ℓ ∩ s = {Q}`，名指さないなら `(ℓ ∩ s).encard = 1`）で書く。`ℝ × ℝ` の距離は max 距離なので，
距離・半径を使う座標平面は `EuclideanSpace ℝ (Fin 2)` で書く。円も直線も方程式で与えられ，距離・角を
使わない問題のための `ℝ × ℝ` の形は，`EuclideanSpace ℝ (Fin 2)` の形を (x, y) ↦ !₂[x, y] で
移して示す。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

/-- 円と直線の共有点：a ≠ 0 または b ≠ 0 のとき，k = ax₀ + by₀ + c，N = a² + b² とおくと，
中心 P(x₀, y₀)，半径 r の円と直線 ax + by + c = 0 の共有点は，直線上の点
(x₀ - ka/N - bs, y₀ - kb/N + as) のうち N s² = r² - k²/N（r ≥ 0）となるものである
（垂線の足から直線に沿って s だけ進んだ点。中心からの距離の2乗は k²/N + N s²）。 -/
private theorem sphere_inter_line_eq_image (P : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) (c r : ℝ) :
    Metric.sphere P r ∩ {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} =
      (fun s : ℝ ↦ !₂[P 0 - (a * P 0 + b * P 1 + c) * a / (a ^ 2 + b ^ 2) - b * s,
        P 1 - (a * P 0 + b * P 1 + c) * b / (a ^ 2 + b ^ 2) + a * s]) ''
        {s | 0 ≤ r ∧ (a ^ 2 + b ^ 2) * s ^ 2 =
          r ^ 2 - (a * P 0 + b * P 1 + c) ^ 2 / (a ^ 2 + b ^ 2)} := by
  have hN : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  have hN0 : a ^ 2 + b ^ 2 ≠ 0 := hN.ne'
  set k := a * P 0 + b * P 1 + c
  -- 中心からの距離の2乗。
  have hdist (X : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
      dist X P = r ↔ 0 ≤ r ∧ (X 0 - P 0) ^ 2 + (X 1 - P 1) ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    constructor
    · rintro rfl
      exact ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).symm⟩
    · rintro ⟨hr, h⟩
      rw [h, Real.sqrt_sq hr]
  ext X
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq, Set.mem_image, hdist]
  constructor
  · rintro ⟨⟨hr, hX⟩, hl⟩
    have hk : k ^ 2 = (a * (X 0 - P 0) + b * (X 1 - P 1)) ^ 2 := by
      rw [show a * (X 0 - P 0) + b * (X 1 - P 1) = -k by linear_combination hl]
      ring
    -- s = (a(X₁ - y₀) - b(X₀ - x₀))/N。
    refine ⟨(a * (X 1 - P 1) - b * (X 0 - P 0)) / (a ^ 2 + b ^ 2), ⟨hr, ?_⟩, ?_⟩
    · rw [hk, ← hX]
      field_simp
      ring
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        field_simp
        linear_combination (-a) * hl
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
        linear_combination (-b) * hl
  · rintro ⟨s, ⟨hr, hs⟩, rfl⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨⟨hr, ?_⟩, ?_⟩
    · have : r ^ 2 = (a ^ 2 + b ^ 2) * s ^ 2 + k ^ 2 / (a ^ 2 + b ^ 2) := by linarith
      rw [this]
      field_simp
      ring
    · field_simp
      ring

/-- `sphere_inter_line_eq_image` の媒介変数表示は単射。 -/
private theorem injective_line_param (x₀ y₀ : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Function.Injective (fun s : ℝ ↦ (!₂[x₀ - b * s, y₀ + a * s] : EuclideanSpace ℝ (Fin 2))) := by
  intro s t h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  rcases hab with ha | hb
  · exact mul_left_cancel₀ ha (by linarith)
  · exact mul_left_cancel₀ hb (by linarith)

/-- 円と直線の位置関係：a ≠ 0 または b ≠ 0 のとき，中心 P(x₀, y₀)，半径 r の円と
直線 ax + by + c = 0 の共有点の個数は，中心と直線の距離 d = |ax₀ + by₀ + c|/√(a² + b²) について
d < r なら2個，d = r なら1個（接する），d > r なら0個。 -/
theorem encard_sphere_inter_line (P : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (c r : ℝ) :
    (Metric.sphere P r ∩ {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0}).encard =
      if |a * P 0 + b * P 1 + c| / √(a ^ 2 + b ^ 2) < r then 2
      else if |a * P 0 + b * P 1 + c| / √(a ^ 2 + b ^ 2) = r then 1 else 0 := by
  have hN : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  set k := a * P 0 + b * P 1 + c
  set d := |k| / √(a ^ 2 + b ^ 2)
  have hd0 : 0 ≤ d := by positivity
  have hd2 : d ^ 2 = k ^ 2 / (a ^ 2 + b ^ 2) := by
    rw [div_pow, sq_abs, Real.sq_sqrt hN.le]
  rw [sphere_inter_line_eq_image P hab c r]
  have hinj := injective_line_param
    (P 0 - k * a / (a ^ 2 + b ^ 2)) (P 1 - k * b / (a ^ 2 + b ^ 2)) hab
  rw [hinj.encard_image]
  split_ifs with h1 h2
  · -- d < r：r > 0 かつ r² - d² > 0。
    have hr : 0 ≤ r := hd0.trans h1.le
    have hpos : 0 < r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2) := by rw [← hd2]; nlinarith
    rw [show {s : ℝ | 0 ≤ r ∧ (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} =
      {s | (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} by simp [hr],
      encard_mul_sq_eq hN]
    simp [hpos]
  · -- d = r：r² - d² = 0。
    have hr : 0 ≤ r := h2 ▸ hd0
    have hz : r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2) = 0 := by rw [← hd2, h2]; ring
    rw [show {s : ℝ | 0 ≤ r ∧ (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} =
      {s | (a ^ 2 + b ^ 2) * s ^ 2 = r ^ 2 - k ^ 2 / (a ^ 2 + b ^ 2)} by simp [hr],
      encard_mul_sq_eq hN]
    simp [hz]
  · -- d > r：r < 0 なら円は空，r ≥ 0 なら r² - d² < 0。
    have hlt : r < d := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro s ⟨hr, hs⟩
    rw [← hd2] at hs
    nlinarith [sq_nonneg s]

/-- 座標平面 ℝ × ℝ の点 (x, y) を `EuclideanSpace ℝ (Fin 2)` の点に移す写像は単射。 -/
private theorem injective_toEuclidean_fin_two :
    Function.Injective (fun Z : ℝ × ℝ ↦ (!₂[Z.1, Z.2] : EuclideanSpace ℝ (Fin 2))) := by
  intro Z W h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact Prod.ext h0 h1

/-- 座標平面 ℝ × ℝ の直線 ax + by + c = 0 と円 (x - x₀)² + (y - y₀)² = r²（r ≥ 0）の共有点を
`EuclideanSpace ℝ (Fin 2)` に移すと，中心 (x₀, y₀)，半径 r の円と直線の共有点になる。 -/
private theorem image_inter_circle (a b c x₀ y₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (fun Z : ℝ × ℝ ↦ (!₂[Z.1, Z.2] : EuclideanSpace ℝ (Fin 2))) ''
        ({Z : ℝ × ℝ | a * Z.1 + b * Z.2 + c = 0} ∩
          {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - y₀) ^ 2 = r ^ 2}) =
      Metric.sphere !₂[x₀, y₀] r ∩ {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} := by
  ext X
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sphere_iff_fin_two hr]
  constructor
  · rintro ⟨Z, ⟨hl, hc⟩, rfl⟩
    simpa using ⟨hc, hl⟩
  · rintro ⟨hc, hl⟩
    refine ⟨(X 0, X 1), ⟨hl, by simpa using hc⟩, ?_⟩
    ext i
    fin_cases i <;> simp

/-- 円と直線の位置関係（座標平面 ℝ × ℝ の方程式の形）：a ≠ 0 または b ≠ 0，r ≥ 0 のとき，
直線 ax + by + c = 0 と円 (x - x₀)² + (y - y₀)² = r² の共有点の個数は，中心 (x₀, y₀) と直線の距離
d = |ax₀ + by₀ + c|/√(a² + b²) について d < r なら2個，d = r なら1個（接する），d > r なら0個。
`encard_sphere_inter_line` を `image_inter_circle` で ℝ × ℝ に移したもの。 -/
theorem encard_inter_circle {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c x₀ y₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ({Z : ℝ × ℝ | a * Z.1 + b * Z.2 + c = 0} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - y₀) ^ 2 = r ^ 2}).encard =
      if |a * x₀ + b * y₀ + c| / √(a ^ 2 + b ^ 2) < r then 2
      else if |a * x₀ + b * y₀ + c| / √(a ^ 2 + b ^ 2) = r then 1 else 0 := by
  rw [← injective_toEuclidean_fin_two.encard_image, image_inter_circle a b c x₀ y₀ hr,
    encard_sphere_inter_line _ hab c r]
  simp

/-- 円と直線が接する条件（座標平面 ℝ × ℝ の方程式の形）：a ≠ 0 または b ≠ 0，r ≥ 0 のとき，
直線 ax + by + c = 0 と円 (x - x₀)² + (y - y₀)² = r² の共有点がただ1つであることと，中心 (x₀, y₀) と
直線の距離 |ax₀ + by₀ + c|/√(a² + b²) が半径 r に等しいことは同値。`encard_inter_circle` で
共有点が1個の場合。 -/
theorem encard_inter_circle_eq_one_iff {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c x₀ y₀ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    ({Z : ℝ × ℝ | a * Z.1 + b * Z.2 + c = 0} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - y₀) ^ 2 = r ^ 2}).encard = 1 ↔
      |a * x₀ + b * y₀ + c| / √(a ^ 2 + b ^ 2) = r := by
  rw [encard_inter_circle hab c x₀ y₀ hr]
  split_ifs with h₁ h₂
  · simp only [OfNat.ofNat_ne_one, false_iff]
    exact h₁.ne
  · simp [h₂]
  · simp [h₂]

/-- 円と直線の接点は中心から下ろした垂線の足（座標平面 ℝ × ℝ の方程式の形）：a ≠ 0 または b ≠ 0，
r ≥ 0 のとき，直線 ax + by + c = 0 と円 (x - x₀)² + (y - y₀)² = r² の共有点が Q だけであることと，
中心 (x₀, y₀) と直線の距離 |k|/√(a² + b²)（k = ax₀ + by₀ + c）が半径 r に等しく，
Q が中心から直線に下ろした垂線の足 (x₀ - ak/(a² + b²), y₀ - bk/(a² + b²)) であることは同値。 -/
theorem inter_circle_eq_singleton_iff {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c x₀ y₀ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (Q : ℝ × ℝ) :
    {Z : ℝ × ℝ | a * Z.1 + b * Z.2 + c = 0} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - y₀) ^ 2 = r ^ 2} = {Q} ↔
      |a * x₀ + b * y₀ + c| / √(a ^ 2 + b ^ 2) = r ∧
        Q = (x₀ - a * (a * x₀ + b * y₀ + c) / (a ^ 2 + b ^ 2),
          y₀ - b * (a * x₀ + b * y₀ + c) / (a ^ 2 + b ^ 2)) := by
  have hN : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  -- d = r なら，共有点は垂線の足だけ。
  have key (hd : |a * x₀ + b * y₀ + c| / √(a ^ 2 + b ^ 2) = r) :
      {Z : ℝ × ℝ | a * Z.1 + b * Z.2 + c = 0} ∩
          {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - y₀) ^ 2 = r ^ 2} =
        {(x₀ - a * (a * x₀ + b * y₀ + c) / (a ^ 2 + b ^ 2),
          y₀ - b * (a * x₀ + b * y₀ + c) / (a ^ 2 + b ^ 2))} := by
    have hr2 : r ^ 2 = (a * x₀ + b * y₀ + c) ^ 2 / (a ^ 2 + b ^ 2) := by
      rw [← hd, div_pow, sq_abs, Real.sq_sqrt hN.le]
    ext Z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · rintro ⟨hl, hc⟩
      -- (a² + b²){(x - x₀)² + (y - y₀)²} = {a(x - x₀) + b(y - y₀)}² + {b(x - x₀) - a(y - y₀)}² で，
      -- a(x - x₀) + b(y - y₀) = -(ax₀ + by₀ + c) だから b(x - x₀) - a(y - y₀) = 0。
      have hw : b * (Z.1 - x₀) - a * (Z.2 - y₀) = 0 := by
        have h₁ : (a ^ 2 + b ^ 2) * ((Z.1 - x₀) ^ 2 + (Z.2 - y₀) ^ 2) =
            (a * (Z.1 - x₀) + b * (Z.2 - y₀)) ^ 2 + (b * (Z.1 - x₀) - a * (Z.2 - y₀)) ^ 2 := by
          ring
        rw [hc, hr2, mul_div_cancel₀ _ hN.ne',
          show a * (Z.1 - x₀) + b * (Z.2 - y₀) = -(a * x₀ + b * y₀ + c) by linarith] at h₁
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      constructor
      · field_simp
        linear_combination a * hl + b * hw
      · field_simp
        linear_combination b * hl - a * hw
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂, hr2]
      constructor
      · field_simp
        ring
      · field_simp
        ring
  constructor
  · intro h
    have hd := (encard_inter_circle_eq_one_iff hab c x₀ y₀ hr).1 (by rw [h, Set.encard_singleton])
    rw [key hd, Set.singleton_eq_singleton_iff] at h
    exact ⟨hd, h.symm⟩
  · rintro ⟨hd, rfl⟩
    exact key hd

/-- 円と直線の接点（直線を y = mx + k で与えた形）：r ≥ 0 のとき，直線 y = mx + k と
円 (x - x₀)² + (y - y₀)² = r² の共有点が Q だけであることと，中心 (x₀, y₀) と直線の距離
|l|/√(m² + 1)（l = mx₀ - y₀ + k）が半径 r に等しく，Q が中心から直線に下ろした垂線の足
(x₀ - ml/(m² + 1), y₀ + l/(m² + 1)) であることは同値。`inter_circle_eq_singleton_iff` で直線が
mx - y + k = 0 の場合。 -/
theorem inter_circle_eq_singleton_iff_slope (m k x₀ y₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) (Q : ℝ × ℝ) :
    {Z : ℝ × ℝ | Z.2 = m * Z.1 + k} ∩
        {Z : ℝ × ℝ | (Z.1 - x₀) ^ 2 + (Z.2 - y₀) ^ 2 = r ^ 2} = {Q} ↔
      |m * x₀ - y₀ + k| / √(m ^ 2 + 1) = r ∧
        Q = (x₀ - m * (m * x₀ - y₀ + k) / (m ^ 2 + 1), y₀ + (m * x₀ - y₀ + k) / (m ^ 2 + 1)) := by
  have hs : {Z : ℝ × ℝ | Z.2 = m * Z.1 + k} = {Z : ℝ × ℝ | m * Z.1 + -1 * Z.2 + k = 0} := by
    ext Z
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hs, inter_circle_eq_singleton_iff (Or.inr (by norm_num)) k x₀ y₀ hr Q]
  ring_nf

/-- `encard_sphere_inter_sphere` で使う同値：中心間の距離 D > 0，半径 r₁, r₂ > 0 のとき，
|D² + r₁² - r₂²|/(2D) < r₁ ⇔ |r₁ - r₂| < D < r₁ + r₂。 -/
private theorem radicalAxis_dist_lt_iff {D r₁ r₂ : ℝ} (hD : 0 < D) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    |D ^ 2 + r₁ ^ 2 - r₂ ^ 2| / (2 * D) < r₁ ↔ |r₁ - r₂| < D ∧ D < r₁ + r₂ := by
  rw [div_lt_iff₀ (by positivity), abs_lt, abs_sub_lt_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  · rintro ⟨⟨hA, hB⟩, hC⟩
    constructor
    · nlinarith [mul_pos (by linarith : 0 < D + r₁ - r₂) (by linarith : 0 < D + r₁ + r₂)]
    · nlinarith [mul_pos (by linarith : 0 < r₁ + r₂ - D) (by linarith : 0 < D - r₁ + r₂)]

/-- `encard_sphere_inter_sphere` で使う同値：中心間の距離 D > 0，半径 r₁, r₂ > 0 のとき，
|D² + r₁² - r₂²|/(2D) = r₁ ⇔ D = r₁ + r₂ または D = |r₁ - r₂|。 -/
private theorem radicalAxis_dist_eq_iff {D r₁ r₂ : ℝ} (hD : 0 < D) (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    |D ^ 2 + r₁ ^ 2 - r₂ ^ 2| / (2 * D) = r₁ ↔ D = r₁ + r₂ ∨ D = |r₁ - r₂| := by
  rw [div_eq_iff (by positivity), abs_eq (by positivity), eq_comm (a := D) (b := |r₁ - r₂|),
    abs_eq hD.le]
  constructor
  · rintro (h | h)
    · -- (D - r₁)² = r₂²
      have : (D - r₁ - r₂) * (D - r₁ + r₂) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · left; linarith
      · right; left; linarith
    · -- (D + r₁)² = r₂²
      have : (D + r₁ - r₂) * (D + r₁ + r₂) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · right; right; linarith
      · nlinarith
  · rintro (h | h | h)
    · left; rw [h]; ring
    · left; rw [← h]; ring
    · right; rw [show D = r₂ - r₁ by linarith]; ring

/-- 2円の共有点を通る直線（根軸）：内積空間の中心 c₁, c₂，半径 r₁, r₂（r₂ ≥ 0）の2つの
球面（円）の共有点は，1つ目の球面と，2つの方程式 |x - c₁|² = r₁²，|x - c₂|² = r₂² の差をとった
2 x・(c₂ - c₁) = |c₂|² - |c₁|² + r₁² - r₂² の共有点。 -/
theorem sphere_inter_sphere_eq_inter_radicalAxis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c₁ c₂ : E} {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ =
      Metric.sphere c₁ r₁ ∩ {X | 2 * ⟪X, c₂ - c₁⟫ = ‖c₂‖ ^ 2 - ‖c₁‖ ^ 2 + r₁ ^ 2 - r₂ ^ 2} := by
  ext X
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_ofPred_eq]
  refine and_congr_right fun h₁ ↦ ?_
  -- |X - c|² = |X|² - 2 X・c + |c|²。
  have e (c : E) : dist X c ^ 2 = ‖X‖ ^ 2 - 2 * ⟪X, c⟫ + ‖c‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
  have e₁ := e c₁
  rw [h₁] at e₁
  rw [← sq_eq_sq₀ dist_nonneg hr₂, e, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- 2円の共有点を通る直線（座標平面）：中心 (a₁, b₁), (a₂, b₂)，半径 r₁, r₂（r₂ ≥ 0）の2円の共有点は，
1つ目の円と，2円の方程式の差をとった直線
2(a₂ - a₁)x + 2(b₂ - b₁)y = (a₂² + b₂²) - (a₁² + b₁²) + r₁² - r₂² の共有点。
`sphere_inter_sphere_eq_inter_radicalAxis` で平面の場合を座標で書いたもの。 -/
theorem sphere_inter_sphere_eq_inter_radicalAxis_fin_two {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ = Metric.sphere c₁ r₁ ∩
      {X | 2 * (c₂ 0 - c₁ 0) * X 0 + 2 * (c₂ 1 - c₁ 1) * X 1 =
        (c₂ 0 ^ 2 + c₂ 1 ^ 2) - (c₁ 0 ^ 2 + c₁ 1 ^ 2) + r₁ ^ 2 - r₂ ^ 2} := by
  rw [sphere_inter_sphere_eq_inter_radicalAxis hr₂]
  congr 1
  ext X
  simp only [Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
    PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  constructor <;> intro h <;> linarith

/-- 2円の位置関係：中心が異なる半径 r₁, r₂ > 0 の2円の共有点の個数は，中心間の距離 d について
|r₁ - r₂| < d < r₁ + r₂ なら2個，d = r₁ + r₂（外接）または d = |r₁ - r₂|（内接）なら1個，
それ以外は0個。 -/
theorem encard_sphere_inter_sphere {O₁ O₂ : EuclideanSpace ℝ (Fin 2)} (hO : O₁ ≠ O₂)
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    (Metric.sphere O₁ r₁ ∩ Metric.sphere O₂ r₂).encard =
      if |r₁ - r₂| < dist O₁ O₂ ∧ dist O₁ O₂ < r₁ + r₂ then 2
      else if dist O₁ O₂ = r₁ + r₂ ∨ dist O₁ O₂ = |r₁ - r₂| then 1 else 0 := by
  set D := dist O₁ O₂
  have hD : 0 < D := dist_pos.mpr hO
  have hdist (X O : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
      dist X O = r ↔ 0 ≤ r ∧ (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    constructor
    · rintro rfl
      exact ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).symm⟩
    · rintro ⟨hr, h⟩
      rw [h, Real.sqrt_sq hr]
  have hD2 : D ^ 2 = (O₁ 0 - O₂ 0) ^ 2 + (O₁ 1 - O₂ 1) ^ 2 := ((hdist O₁ O₂ D).mp rfl).2.symm
  -- 2円の共有点は，円 O₁ と根軸（2円の方程式の差）の共有点。
  set a := 2 * (O₂ 0 - O₁ 0)
  set b := 2 * (O₂ 1 - O₁ 1)
  set c := O₁ 0 ^ 2 + O₁ 1 ^ 2 - O₂ 0 ^ 2 - O₂ 1 ^ 2 - r₁ ^ 2 + r₂ ^ 2
  have hset : Metric.sphere O₁ r₁ ∩ Metric.sphere O₂ r₂ =
      Metric.sphere O₁ r₁ ∩ {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} := by
    rw [sphere_inter_sphere_eq_inter_radicalAxis_fin_two h₂.le]
    congr 1
    ext X
    simp only [Set.mem_ofPred_eq, a, b, c]
    constructor <;> intro h <;> linarith
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    apply hO
    ext i
    fin_cases i
    · simp only [a] at h; simp; linarith [h.1]
    · simp only [b] at h; simp; linarith [h.2]
  rw [hset, encard_sphere_inter_line O₁ hab c r₁]
  -- 中心 O₁ と根軸の距離は |D² + r₁² - r₂²|/(2D)。
  have hk : a * O₁ 0 + b * O₁ 1 + c = -(D ^ 2 + r₁ ^ 2 - r₂ ^ 2) := by
    rw [hD2]; simp only [a, b, c]; ring
  have hs : √(a ^ 2 + b ^ 2) = 2 * D := by
    rw [show a ^ 2 + b ^ 2 = (2 * D) ^ 2 by simp only [a, b]; rw [mul_pow 2 D, hD2]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hk, hs, abs_neg]
  exact if_congr (radicalAxis_dist_lt_iff hD h₁ h₂) rfl
    (if_congr (radicalAxis_dist_eq_iff hD h₁ h₂) rfl rfl)

section TwoSpheres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 2円（2球面）が共有点をもつ条件：2次元以上の内積空間で，中心 c₁, c₂，半径 r₁, r₂ ≥ 0 の
2つの球面が共有点をもつのは，中心間の距離 d が |r₁ - r₂| ≤ d ≤ r₁ + r₂ を満たすとき。
共有点は c₁ から c₁c₂ 方向に t = (r₁² - r₂² + d²)/(2d) 進み，垂直な方向に √(r₁² - t²) 進んだ点
（同心なら r₁ = r₂ で，c₁ から r₁ 進んだ点）。 -/
theorem nonempty_sphere_inter_sphere_iff (hE : 2 ≤ Module.finrank ℝ E) {c₁ c₂ : E}
    {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂).Nonempty ↔
      |r₁ - r₂| ≤ dist c₁ c₂ ∧ dist c₁ c₂ ≤ r₁ + r₂ := by
  constructor
  -- 三角不等式。
  · rintro ⟨Z, hZ₁, hZ₂⟩
    rw [Metric.mem_sphere] at hZ₁ hZ₂
    refine ⟨?_, ?_⟩
    · have := abs_dist_sub_le c₁ c₂ Z
      rwa [dist_comm c₁ Z, dist_comm c₂ Z, hZ₁, hZ₂] at this
    · calc dist c₁ c₂ ≤ dist c₁ Z + dist Z c₂ := dist_triangle _ _ _
        _ = r₁ + r₂ := by rw [dist_comm c₁ Z, hZ₁, hZ₂]
  · rintro ⟨hl, hu⟩
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
    set d := dist c₁ c₂ with hd_def
    set e := c₂ - c₁
    have hde : ‖e‖ = d := (dist_eq_norm' c₁ c₂).symm
    -- e = c₁c₂→ に垂直な単位ベクトル w がある（2次元以上なので (ℝ e)ᗮ ≠ 0）。
    obtain ⟨w, hw, hew⟩ : ∃ w : E, ‖w‖ = 1 ∧ ⟪e, w⟫ = 0 := by
      have hK : (ℝ ∙ e)ᗮ ≠ ⊥ := by
        intro hK
        have h := (ℝ ∙ e).finrank_add_finrank_orthogonal
        rw [hK, finrank_bot, add_zero] at h
        have : Module.finrank ℝ (ℝ ∙ e) ≤ 1 :=
          (finrank_span_le_card ({e} : Set E)).trans (by simp)
        omega
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
      · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv,
          mul_zero]
    -- |a e + b w|² = a²d² + b²。
    have hnorm (a b : ℝ) : ‖a • e + b • w‖ ^ 2 = a ^ 2 * d ^ 2 + b ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hew, norm_smul,
        norm_smul, hw, hde, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    rcases (dist_nonneg : 0 ≤ dist c₁ c₂).lt_or_eq with hd | hd <;> rw [← hd_def] at hd
    · set t := (r₁ ^ 2 - r₂ ^ 2 + d ^ 2) / (2 * d)
      have htd : t * (2 * d) = r₁ ^ 2 - r₂ ^ 2 + d ^ 2 := div_mul_cancel₀ _ (by positivity)
      -- r₁² - t² ≥ 0：(2d)²(r₁² - t²) = (r₂² - (r₁ - d)²)((r₁ + d)² - r₂²) ≥ 0。
      have ht : 0 ≤ r₁ ^ 2 - t ^ 2 := by
        obtain ⟨hl₁, hl₂⟩ := abs_le.1 hl
        have hX : 0 ≤ (2 * d * r₁ - (r₁ ^ 2 - r₂ ^ 2 + d ^ 2)) *
            (2 * d * r₁ + (r₁ ^ 2 - r₂ ^ 2 + d ^ 2)) := by
          apply mul_nonneg
          · nlinarith [mul_nonneg (by linarith : 0 ≤ r₂ - r₁ + d) (by linarith : 0 ≤ r₂ + r₁ - d)]
          · nlinarith [mul_nonneg (by linarith : 0 ≤ r₁ - r₂ + d) (by linarith : 0 ≤ r₁ + d + r₂)]
        have : 0 ≤ (2 * d) ^ 2 * (r₁ ^ 2 - t ^ 2) := by
          rw [show (2 * d) ^ 2 * (r₁ ^ 2 - t ^ 2) = (2 * d * r₁) ^ 2 - (t * (2 * d)) ^ 2 by ring,
            htd]
          nlinarith [hX]
        exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
      have hh : √(r₁ ^ 2 - t ^ 2) ^ 2 = r₁ ^ 2 - t ^ 2 := Real.sq_sqrt ht
      refine ⟨c₁ + ((t / d) • e + √(r₁ ^ 2 - t ^ 2) • w), ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, ← sq_eq_sq₀ (norm_nonneg _) h₁,
          hnorm, hh, div_pow, div_mul_cancel₀ _ (by positivity)]
        ring
      · have hZ : c₁ + ((t / d) • e + √(r₁ ^ 2 - t ^ 2) • w) - c₂ =
            (t / d - 1) • e + √(r₁ ^ 2 - t ^ 2) • w := by
          simp only [e]
          module
        rw [Metric.mem_sphere, dist_eq_norm, hZ, ← sq_eq_sq₀ (norm_nonneg _) h₂, hnorm, hh,
          show (t / d - 1) ^ 2 * d ^ 2 = (t - d) ^ 2 by field_simp]
        linear_combination (-1 : ℝ) * htd
    -- 同心のときは r₁ = r₂。
    · have hc : c₂ = c₁ := (dist_eq_zero.1 (hd_def ▸ hd.symm)).symm
      have hr : r₁ = r₂ := by
        rw [← hd] at hl
        have := abs_nonpos_iff.1 hl
        linarith
      refine ⟨c₁ + r₁ • w, ?_, ?_⟩ <;>
        simp [hc, ← hr, norm_smul, hw, abs_of_nonneg h₁]

/-- 2円が共有点をもつ条件：座標平面の中心 (a₁, b₁), (a₂, b₂)，半径 r₁, r₂ ≥ 0 の2円
(x - a₁)² + (y - b₁)² = r₁²，(x - a₂)² + (y - b₂)² = r₂² が共有点をもつのは，中心間の距離
d = √((a₂ - a₁)² + (b₂ - b₁)²) が |r₁ - r₂| ≤ d ≤ r₁ + r₂ を満たすとき。
`nonempty_sphere_inter_sphere_iff` で平面の場合を座標で書いたもの。 -/
theorem exists_mem_circles (c₁ c₂ : ℝ × ℝ) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    (∃ Z : ℝ × ℝ, (Z.1 - c₁.1) ^ 2 + (Z.2 - c₁.2) ^ 2 = r₁ ^ 2 ∧
        (Z.1 - c₂.1) ^ 2 + (Z.2 - c₂.2) ^ 2 = r₂ ^ 2) ↔
      |r₁ - r₂| ≤ √((c₂.1 - c₁.1) ^ 2 + (c₂.2 - c₁.2) ^ 2) ∧
        √((c₂.1 - c₁.1) ^ 2 + (c₂.2 - c₁.2) ^ 2) ≤ r₁ + r₂ := by
  have key := nonempty_sphere_inter_sphere_iff (E := EuclideanSpace ℝ (Fin 2)) (by simp)
    (c₁ := !₂[c₁.1, c₁.2]) (c₂ := !₂[c₂.1, c₂.2]) h₁ h₂
  have hd : dist (!₂[c₁.1, c₁.2] : EuclideanSpace ℝ (Fin 2)) !₂[c₂.1, c₂.2] =
      √((c₂.1 - c₁.1) ^ 2 + (c₂.2 - c₁.2) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  rw [hd] at key
  rw [← key]
  constructor
  · rintro ⟨Z, hZ₁, hZ₂⟩
    exact ⟨!₂[Z.1, Z.2], (mem_sphere_iff_fin_two h₁).2 (by simpa using hZ₁),
      (mem_sphere_iff_fin_two h₂).2 (by simpa using hZ₂)⟩
  · rintro ⟨Z, hZ₁, hZ₂⟩
    rw [mem_sphere_iff_fin_two h₁] at hZ₁
    rw [mem_sphere_iff_fin_two h₂] at hZ₂
    exact ⟨(Z 0, Z 1), by simpa using hZ₁, by simpa using hZ₂⟩

/-- 外接する2円（2球面）の接点：半径 a, b > 0 の2つの球面の中心 A, B の距離が a + b のとき，
共有点は，線分 AB を a : b に内分する点だけ。 -/
theorem sphere_inter_sphere_eq_singleton_of_dist_eq_add {A B : E} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h : dist A B = a + b) :
    Metric.sphere A a ∩ Metric.sphere B b = {A + (a / (a + b)) • (B - A)} := by
  have hab : a + b ≠ 0 := by positivity
  rw [show A + (a / (a + b)) • (B - A) = AffineMap.lineMap A B (a / (a + b)) by
    rw [AffineMap.lineMap_apply_module', add_comm]]
  ext X
  simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_singleton_iff]
  constructor
  -- AX + XB = AB なので，X は線分 AB 上にある（三角不等式の等号成立）。
  · rintro ⟨h₁, h₂⟩
    refine eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ?_ ?_
    · rw [dist_comm, h₁, h]
      field_simp
    · rw [h₂, h]
      field_simp
      ring
  · rintro rfl
    rw [dist_lineMap_left, dist_lineMap_right, h, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)]
    constructor
    · field_simp
    · field_simp
      ring

/-- 2円（2球面）が外接する条件：半径 a, b > 0 の2つの球面が外接する（共有点がただ1つで，
内部が共有点をもたない）のは，中心間の距離が a + b のとき。 -/
theorem encard_sphere_inter_sphere_eq_one_and_disjoint_ball_iff {A B : E} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    (Metric.sphere A a ∩ Metric.sphere B b).encard = 1 ∧
      Disjoint (Metric.ball A a) (Metric.ball B b) ↔ dist A B = a + b := by
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨X, hX⟩ := Set.encard_eq_one.1 h₁
    have hXm : X ∈ Metric.sphere A a ∩ Metric.sphere B b := hX ▸ rfl
    refine le_antisymm ?_ ((disjoint_ball_ball_iff ha hb).1 h₂)
    calc dist A B ≤ dist A X + dist X B := dist_triangle _ _ _
      _ = a + b := by rw [dist_comm A X, Metric.mem_sphere.1 hXm.1, Metric.mem_sphere.1 hXm.2]
  · intro h
    exact ⟨by rw [sphere_inter_sphere_eq_singleton_of_dist_eq_add ha hb h, Set.encard_singleton],
      Metric.ball_disjoint_ball h.ge⟩

end TwoSpheres

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 接線と半径：球面 s と部分空間 ℓ（直線・平面など）の共有点が q だけであることと，
s が q で ℓ に接する（q は s 上にあり，ℓ は q を通って q における半径に垂直）ことは同値。 -/
theorem inter_sphere_eq_singleton_iff (s : EuclideanGeometry.Sphere E) (ℓ : AffineSubspace ℝ E)
    (q : E) : (ℓ : Set E) ∩ s = {q} ↔ s.IsTangentAt q ℓ := by
  constructor
  · intro h
    have hq : q ∈ (ℓ : Set E) ∩ s := h ▸ rfl
    refine ⟨hq.2, hq.1, fun x hx ↦ ?_⟩
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub]
    by_contra hne
    have hv : x - q ≠ 0 := by
      rintro hv
      simp [hv] at hne
    have hnv : 0 < ‖x - q‖ ^ 2 := by positivity
    set t := -2 * ⟪x - q, q - s.center⟫ / ‖x - q‖ ^ 2 with ht
    have hyℓ : t • (x - q) + q ∈ ℓ :=
      AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hx hq.1)) hq.1
    have hys : t • (x - q) + q ∈ (s : Set E) := by
      have hqs : ‖q - s.center‖ = s.radius := by
        simpa [dist_eq_norm] using EuclideanGeometry.mem_sphere.mp hq.2
      rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, dist_eq_norm,
        show t • (x - q) + q - s.center = t • (x - q) + (q - s.center) by abel, ← hqs,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, RCLike.conj_to_real, real_inner_comm (q - s.center)]
      rw [ht, real_inner_comm (x - q)]
      field_simp
      ring
    have hy : t • (x - q) + q = q := by
      have : t • (x - q) + q ∈ ({q} : Set E) := h ▸ ⟨hyℓ, hys⟩
      exact this
    have ht0 : t = 0 := by
      have : t • (x - q) = 0 := by simpa using hy
      exact (smul_eq_zero.mp this).resolve_right hv
    rw [ht, div_eq_zero_iff] at ht0
    rcases ht0 with h0 | h0
    · exact hne (by linarith)
    · exact hnv.ne' h0
  · intro h
    ext x
    rw [Set.mem_inter_iff, Set.mem_singleton_iff, and_comm]
    exact h.mem_and_mem_iff_eq

/-- 球面 s と部分空間 ℓ の共有点がただ1つであることと，s が ℓ に接する（ある点で
`IsTangentAt`）ことは同値。`inter_sphere_eq_singleton_iff` から。 -/
theorem encard_inter_sphere_eq_one_iff (s : EuclideanGeometry.Sphere E) (ℓ : AffineSubspace ℝ E) :
    ((ℓ : Set E) ∩ s).encard = 1 ↔ s.IsTangent ℓ := by
  rw [Set.encard_eq_one]
  exact exists_congr fun q ↦ inter_sphere_eq_singleton_iff s ℓ q

/-- 接線は接点での接線：半径が 0 でない球面 s と超平面 ℓ（直線・平面など，次元が空間より1小さい
部分空間）の共有点がただ1つであることと，ℓ が s 上のある点 q における接平面（q を通り，q での半径に
垂直な超平面 `s.orthRadius q`）であることは同値。 -/
theorem encard_inter_sphere_eq_one_iff_exists_orthRadius (s : EuclideanGeometry.Sphere E)
    (hs : s.radius ≠ 0) (ℓ : AffineSubspace ℝ E)
    (hℓ : Module.finrank ℝ ℓ.direction + 1 = Module.finrank ℝ E) :
    ((ℓ : Set E) ∩ s).encard = 1 ↔ ∃ q ∈ s, ℓ = s.orthRadius q := by
  rw [encard_inter_sphere_eq_one_iff]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, hq.mem_sphere, hq.eq_orthRadius_of_finrank_add_one_eq hs hℓ⟩
  · rintro ⟨q, hq, rfl⟩
    exact (EuclideanGeometry.Sphere.isTangentAt_orthRadius_iff_mem.2 hq).isTangent

/-- 円の接線は接点での接線：座標平面の半径が正の円 s と直線 ℓ の共有点がただ1つであることと，
ℓ が s 上のある点 q における接線（q を通り，q での半径に垂直な直線 `s.orthRadius q`）であることは
同値。`encard_inter_sphere_eq_one_iff_exists_orthRadius` で平面の円と直線の場合。 -/
theorem encard_inter_sphere_eq_one_iff_exists_orthRadius_fin_two
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) (hs : 0 < s.radius)
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    ((ℓ : Set (EuclideanSpace ℝ (Fin 2))) ∩ s).encard = 1 ↔ ∃ q ∈ s, ℓ = s.orthRadius q :=
  encard_inter_sphere_eq_one_iff_exists_orthRadius s hs.ne' ℓ (by simp [hℓ])

/-- 円の接線の方程式：座標平面の中心 (a, b)，半径 r の円 s 上の点 Q(x₁, y₁) における接線
（`s.orthRadius Q`）は (x₁ - a)(x - a) + (y₁ - b)(y - b) = r²。 -/
theorem mem_orthRadius_iff_fin_two {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {Q X : EuclideanSpace ℝ (Fin 2)} (hQ : Q ∈ s) :
    X ∈ s.orthRadius Q ↔
      (Q 0 - s.center 0) * (X 0 - s.center 0) + (Q 1 - s.center 1) * (X 1 - s.center 1) =
        s.radius ^ 2 := by
  have hQ' : (Q 0 - s.center 0) ^ 2 + (Q 1 - s.center 1) ^ 2 = s.radius ^ 2 := by
    rw [← EuclideanGeometry.mem_sphere.1 hQ, dist_sq_eq_fin_two]
  rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    PiLp.sub_apply, star_trivial]
  constructor
  · intro h
    linear_combination h + hQ'
  · intro h
    linear_combination h - hQ'

/-- 接線は接点を通る半径に垂直（2点を通る直線の形）：2点 X，Y を通る直線と球面 s の共有点が Q だけで
あることと，Q が s 上と直線 XY 上にあり，Q における半径が XY に垂直（XY→・(Q - 中心) = 0）である
ことは同値。`inter_sphere_eq_singleton_iff` で ℓ が直線 XY の場合。 -/
theorem inter_affineSpan_pair_eq_singleton_iff {X Y Q : E} (s : EuclideanGeometry.Sphere E) :
    (line[ℝ, X, Y] : Set E) ∩ s = {Q} ↔
      Q ∈ s ∧ Q ∈ line[ℝ, X, Y] ∧ ⟪Y - X, Q - s.center⟫ = 0 := by
  rw [inter_sphere_eq_singleton_iff]
  constructor
  · intro h
    refine ⟨h.mem_sphere, h.mem_space, ?_⟩
    -- X，Y はどちらも直線上にあるので，XY→ = (Y - Q) - (X - Q) は半径に垂直
    have hX := h.inner_left_eq_zero_of_mem (left_mem_affineSpan_pair ℝ X Y)
    have hY := h.inner_left_eq_zero_of_mem (right_mem_affineSpan_pair ℝ X Y)
    rw [vsub_eq_sub, vsub_eq_sub] at hX hY
    rw [show Y - X = (Y - Q) - (X - Q) by abel, inner_sub_left, hX, hY, sub_zero]
  · rintro ⟨hQs, hQ, h⟩
    refine ⟨hQs, hQ, fun x hx ↦ ?_⟩
    -- 直線上の点 x について x - Q は XY→ の実数倍
    obtain ⟨r, hr⟩ := mem_vectorSpan_pair_rev.1
      (direction_affineSpan (k := ℝ) ({X, Y} : Set E) ▸ AffineSubspace.vsub_mem_direction hx hQ)
    rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, ← hr, inner_smul_left]
    simp only [vsub_eq_sub, h, mul_zero]

/-- 円が辺に辺上の点で接する条件：円（球面）s と2点 X，Y を通る直線の共有点がただ1つで，それが
線分 XY 上にあることと，ある 0 ≤ t ≤ 1 について点 X + t(Y - X) が s 上にあり，そこでの半径が XY に
垂直であることは同値。三角形の内接円（3辺のそれぞれに，その辺上の点で接する円）を扱うときに使う。
`inter_affineSpan_pair_eq_singleton_iff` を線分のパラメータ表示で書いたもの。 -/
theorem exists_mem_segment_inter_eq_singleton_iff {X Y : E} (s : EuclideanGeometry.Sphere E) :
    (∃ Q ∈ segment ℝ X Y, (line[ℝ, X, Y] : Set E) ∩ s = {Q}) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (AffineMap.lineMap X Y t) s.center = s.radius ∧
        ⟪Y - X, AffineMap.lineMap X Y t - s.center⟫ = 0 := by
  simp only [segment_eq_image_lineMap, Set.exists_mem_image, inter_affineSpan_pair_eq_singleton_iff,
    EuclideanGeometry.mem_sphere, AffineMap.lineMap_mem_affineSpan_pair, true_and]

/-- 球面と超平面が接する条件：a ≠ 0 のとき，球面 s と超平面 ℓ: ⟪a, x⟫ + c = 0 が接すること
（共有点がただ1つ）と，中心と ℓ の距離 |⟪a, 中心⟫ + c|/‖a‖ が半径に等しいことは同値。
接点は中心から ℓ へ下ろした垂線の足。 -/
theorem encard_inter_hyperplane_eq_one_iff (s : EuclideanGeometry.Sphere E) {a : E} (ha : a ≠ 0)
    (c : ℝ) (ℓ : AffineSubspace ℝ E) (hℓ : (ℓ : Set E) = {x | ⟪a, x⟫ + c = 0}) :
    ((ℓ : Set E) ∩ s).encard = 1 ↔ |⟪a, s.center⟫ + c| / ‖a‖ = s.radius := by
  rw [encard_inter_sphere_eq_one_iff]
  constructor
  · intro h
    rw [← infDist_hyperplane ha, ← hℓ]
    exact h.infDist_eq_radius
  · intro h
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    set t := (⟪a, s.center⟫ + c) / ‖a‖ ^ 2 with ht
    -- 接点は垂線の足 q = 中心 - t a。
    set q := s.center - t • a
    have hq : ⟪a, q⟫ + c = 0 := by
      simp only [q, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ht]
      field_simp
      ring
    have hqℓ : q ∈ ℓ := by
      rw [← SetLike.mem_coe, hℓ]
      exact hq
    refine ⟨q, ?_, hqℓ, fun x hx ↦ ?_⟩
    · rw [EuclideanGeometry.mem_sphere, dist_eq_norm, show q - s.center = -(t • a) by simp [q],
        norm_neg, norm_smul, Real.norm_eq_abs, ht, abs_div, abs_of_pos (pow_pos hna 2), ← h]
      field_simp
    · have hx' : ⟪a, x⟫ + c = 0 := by
        rw [← SetLike.mem_coe, hℓ] at hx
        exact hx
      rw [EuclideanGeometry.Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub,
        show q - s.center = -(t • a) by simp [q], inner_neg_right, inner_smul_right,
        real_inner_comm, inner_sub_right]
      linear_combination (-t) * (hx' - hq)

/-- 円と直線が接する条件：a ≠ 0 または b ≠ 0 のとき，座標平面の円 s と直線 ℓ: ax + by + c = 0 が
接することと，中心 (x₀, y₀) と ℓ の距離 |ax₀ + by₀ + c|/√(a² + b²) が半径に等しいことは同値。
球面と超平面が接する条件（`encard_inter_hyperplane_eq_one_iff`）で座標平面の場合。 -/
theorem encard_inter_line_eq_one_iff (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hℓ : (ℓ : Set (EuclideanSpace ℝ (Fin 2))) = {X | a * X 0 + b * X 1 + c = 0}) :
    ((ℓ : Set (EuclideanSpace ℝ (Fin 2))) ∩ s).encard = 1 ↔
      |a * s.center 0 + b * s.center 1 + c| / √(a ^ 2 + b ^ 2) = s.radius := by
  have hv : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp at h0 h1
    tauto
  have hs : {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} =
      {X | ⟪!₂[a, b], X⟫ + c = 0} := by
    ext X
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, mul_comm]
  rw [encard_inter_hyperplane_eq_one_iff s hv c ℓ (hℓ.trans hs), EuclideanSpace.norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, mul_comm]

/-- 球と平面が接する条件：a, b, c のいずれかが 0 でないとき，座標空間の球面 s と
平面 ℓ: ax + by + cz + d = 0 が接することと，中心 (x₀, y₀, z₀) と ℓ の距離
|ax₀ + by₀ + cz₀ + d|/√(a² + b² + c²) が半径に等しいことは同値。
球面と超平面が接する条件（`encard_inter_hyperplane_eq_one_iff`）で座標空間の場合。 -/
theorem encard_inter_plane_eq_one_iff (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3)))
    {a b c : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (d : ℝ)
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hℓ : (ℓ : Set (EuclideanSpace ℝ (Fin 3))) = {X | a * X 0 + b * X 1 + c * X 2 + d = 0}) :
    ((ℓ : Set (EuclideanSpace ℝ (Fin 3))) ∩ s).encard = 1 ↔
      |a * s.center 0 + b * s.center 1 + c * s.center 2 + d| / √(a ^ 2 + b ^ 2 + c ^ 2) =
        s.radius := by
  have hv : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp at h0 h1 h2
    tauto
  have hs : {X : EuclideanSpace ℝ (Fin 3) | a * X 0 + b * X 1 + c * X 2 + d = 0} =
      {X | ⟪!₂[a, b, c], X⟫ + d = 0} := by
    ext X
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct, mul_comm]
  rw [encard_inter_hyperplane_eq_one_iff s hv d ℓ (hℓ.trans hs), EuclideanSpace.norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct, mul_comm,
    add_assoc]

/-- 円と2点を通る直線が接する条件：A ≠ B のとき，座標平面の円 s と2点 A(x₁, y₁)，B(x₂, y₂) を
通る直線が接することと，中心 (x₀, y₀) と直線 AB の距離
|(y₂ - y₁)(x₀ - x₁) - (x₂ - x₁)(y₀ - y₁)|/√((x₂ - x₁)² + (y₂ - y₁)²) が半径に等しいことは同値。
円と直線が接する条件（`encard_inter_line_eq_one_iff`）で，直線を2点で与えた場合。 -/
theorem encard_inter_affineSpan_pair_eq_one_iff
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) {A B : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) :
    ((line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 2))) ∩ s).encard = 1 ↔
      |(B 1 - A 1) * (s.center 0 - A 0) - (B 0 - A 0) * (s.center 1 - A 1)| /
        √((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) = s.radius := by
  have hAB' : B 1 - A 1 ≠ 0 ∨ -(B 0 - A 0) ≠ 0 := by
    by_contra! h
    refine hAB ?_
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp (neg_eq_zero.mp h.2)).symm
    · exact (sub_eq_zero.mp h.1).symm
  have hℓ : (line[ℝ, A, B] : Set (EuclideanSpace ℝ (Fin 2))) =
      {X | (B 1 - A 1) * X 0 + -(B 0 - A 0) * X 1 +
        ((B 0 - A 0) * A 1 - (B 1 - A 1) * A 0) = 0} := by
    rw [coe_affineSpan_pair_eq_fin_two hAB]
    ext X
    simp only [Set.mem_ofPred_eq]
    ring_nf
  rw [encard_inter_line_eq_one_iff s hAB' _ _ hℓ, neg_sq, add_comm ((B 1 - A 1) ^ 2)]
  ring_nf

end Tangent

section Secant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 球面と平面の交わり：内積空間の部分空間 s（平面・直線など）上の点 h で，中心 c からの CH が
s に垂直なもの（c から s に下ろした垂線の足）について，CH ≤ r なら，s と中心 c，半径 r の球面の
交わりは，s 上の中心 h，半径 √(r² - CH²) の円（球面）。s 上の点 X について XC² = XH² + CH²
（三平方の定理）による。 -/
theorem inter_sphere_eq_inter_sphere_foot (s : AffineSubspace ℝ E) {c h : E} (hh : h ∈ s)
    (hc : c - h ∈ s.directionᗮ) {r : ℝ} (hr : dist c h ≤ r) :
    (s : Set E) ∩ Metric.sphere c r = (s : Set E) ∩ Metric.sphere h √(r ^ 2 - dist c h ^ 2) := by
  ext X
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere]
  refine and_congr_right fun hX ↦ ?_
  -- XC² = XH² + CH²。
  have hi : ⟪X - h, c - h⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (AffineSubspace.vsub_mem_direction hX hh) hc
  have hpy : dist X c ^ 2 = dist X h ^ 2 + dist c h ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show X - c = (X - h) - (c - h) by abel,
      norm_sub_sq_real, hi]
    ring
  rw [← sq_eq_sq₀ dist_nonneg (dist_nonneg.trans hr), hpy,
    ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by nlinarith [dist_nonneg (x := c) (y := h)])]
  constructor <;> intro h <;> linarith

/-- 球面と直線（平面）が共有点をもつ条件：内積空間の部分空間 ℓ（直線・平面など，点でないもの）と
中心 c，半径 r の球面が共有点をもつのは，中心と ℓ の距離が r 以下のとき。共有点は c から ℓ に
下ろした垂線の足 H から，ℓ に沿って √(r² - CH²) 進んだ点（三平方の定理）。 -/
theorem nonempty_inter_sphere_iff_infDist_le (ℓ : AffineSubspace ℝ E) [Nonempty ℓ]
    [ℓ.direction.HasOrthogonalProjection] (hℓ : ℓ.direction ≠ ⊥) (c : E) (r : ℝ) :
    ((ℓ : Set E) ∩ Metric.sphere c r).Nonempty ↔ Metric.infDist c ℓ ≤ r := by
  constructor
  -- 中心と ℓ 上の共有点の距離は r なので，中心と ℓ の距離は r 以下。
  · rintro ⟨x, hxℓ, hxs⟩
    rw [Metric.mem_sphere, dist_comm] at hxs
    exact hxs ▸ Metric.infDist_le_dist_of_mem hxℓ
  · intro hd
    set h : E := (EuclideanGeometry.orthogonalProjection ℓ c : E)
    have hhd : dist c h = Metric.infDist c ℓ :=
      EuclideanGeometry.dist_orthogonalProjection_eq_infDist ℓ c
    -- ℓ と球面の交わりは，ℓ 上の中心 H，半径 √(r² - CH²) の円。
    rw [inter_sphere_eq_inter_sphere_foot ℓ (EuclideanGeometry.orthogonalProjection_mem c)
      (EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal ℓ c) (hhd ▸ hd)]
    -- ℓ の方向の単位ベクトル u をとると，H + √(r² - CH²) u がその上にある。
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hℓ
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    refine ⟨√(r ^ 2 - dist c h ^ 2) • ‖v‖⁻¹ • v + h, AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hv))
      (EuclideanGeometry.orthogonalProjection_mem c), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- 球面と直線が共有点をもつ条件：相異なる2点 A，B を通る直線と中心 c，半径 r の球面（円）が
共有点をもつのは，中心と直線 AB の距離が r 以下のとき。
`nonempty_inter_sphere_iff_infDist_le` で ℓ が直線 AB の場合。 -/
theorem nonempty_affineSpan_pair_inter_sphere_iff {A B : E} (hAB : A ≠ B) (c : E) (r : ℝ) :
    ((line[ℝ, A, B] : Set E) ∩ Metric.sphere c r).Nonempty ↔
      Metric.infDist c (line[ℝ, A, B] : Set E) ≤ r := by
  refine nonempty_inter_sphere_iff_infDist_le _ ?_ c r
  rw [direction_affineSpan]
  intro h
  have : B -ᵥ A ∈ vectorSpan ℝ {A, B} := vsub_rev_mem_vectorSpan_pair ℝ A B
  rw [h, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this
  exact hAB this.symm

end Secant

section Distance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 円周（球面）上の点と定点の距離の最大値：内積空間で，中心 O，半径 r ≥ 0 の球面と，O と
定点 M（M ≠ O）を含む部分空間 s（平面など）の交わり（円）の上の点 X について，XM の最大値は
r + OM。最大値をとるのは，直線 MO と円の交点のうち O から見て M と反対側の点
O + (r/OM)(O - M)。 -/
theorem isGreatest_dist_sphere_inter {O M : E} {r : ℝ} {s : AffineSubspace ℝ E} (hr : 0 ≤ r)
    (hOM : O ≠ M) (hO : O ∈ s) (hM : M ∈ s) :
    IsGreatest ((fun X ↦ dist X M) '' (Metric.sphere O r ∩ s)) (r + dist O M) := by
  have hd : 0 < dist O M := dist_pos.2 hOM
  refine ⟨⟨O + (r / dist O M) • (O - M), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  · rw [SetLike.mem_coe, add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hO hM)) hO
  · dsimp only
    rw [dist_eq_norm, show O + (r / dist O M) • (O - M) - M = (1 + r / dist O M) • (O - M) by
      module, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hd.ne', add_comm]
  -- 三角不等式 XM ≤ XO + OM。
  · rintro _ ⟨X, ⟨hX, -⟩, rfl⟩
    exact (dist_triangle X O M).trans_eq (by rw [Metric.mem_sphere.1 hX])

/-- 円周（球面）上の点と定点の距離の最小値：内積空間で，中心 O，半径 r ≥ 0 の球面と，O と
定点 M（M ≠ O）を含む部分空間 s（平面など）の交わり（円）の上の点 X について，XM の最小値は
|r - OM|。最小値をとるのは，直線 OM と円の交点のうち O から見て M と同じ側の点
O + (r/OM)(M - O)。 -/
theorem isLeast_dist_sphere_inter {O M : E} {r : ℝ} {s : AffineSubspace ℝ E} (hr : 0 ≤ r)
    (hOM : O ≠ M) (hO : O ∈ s) (hM : M ∈ s) :
    IsLeast ((fun X ↦ dist X M) '' (Metric.sphere O r ∩ s)) |r - dist O M| := by
  have hd : 0 < dist O M := dist_pos.2 hOM
  refine ⟨⟨O + (r / dist O M) • (M - O), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm',
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  · rw [SetLike.mem_coe, add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hM hO)) hO
  · dsimp only
    rw [dist_eq_norm, show O + (r / dist O M) • (M - O) - M = (1 - r / dist O M) • (O - M) by
      module, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← abs_of_pos hd, ← abs_mul,
      abs_of_pos hd, sub_mul, one_mul, div_mul_cancel₀ _ hd.ne', abs_sub_comm]
  -- 三角不等式 |XO - OM| ≤ XM。
  · rintro _ ⟨X, ⟨hX, -⟩, rfl⟩
    have := abs_dist_sub_le X M O
    rwa [Metric.mem_sphere.1 hX, dist_comm M O] at this

/-- 最大値をとる点はただ1つ：M ≠ O のとき，中心 O，半径 r の球面上の点 X で XM = r + OM となる
ものは，O から見て M と反対側の点 O + (r/OM)(O - M) だけ（M，O，X がこの順に一直線上に並ぶ）。 -/
theorem eq_of_dist_eq_add {O M X : E} {r : ℝ} (hOM : O ≠ M) (hX : X ∈ Metric.sphere O r)
    (h : dist X M = r + dist O M) : X = O + (r / dist O M) • (O - M) := by
  set d := dist O M with hd_def
  have hd : 0 < d := dist_pos.2 hOM
  have hr : 0 ≤ r := (Metric.mem_sphere.1 hX) ▸ dist_nonneg
  rw [Metric.mem_sphere, dist_comm] at hX
  rw [dist_comm] at h
  -- O は線分 MX を OM : r に内分する点。
  have hO := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x := M) (y := O) (z := X)
    (r := d / (r + d)) (by rw [h, div_mul_cancel₀ _ (by positivity), dist_comm])
    (by rw [h, hX]; field_simp; ring)
  rw [AffineMap.lineMap_apply_module'] at hO
  have ht : d / (r + d) * (1 + r / d) = 1 := by field_simp; ring
  rw [hO]
  linear_combination (norm := module) (-ht) • (X - M)

/-- 最小値をとる点はただ1つ：M ≠ O のとき，中心 O，半径 r の球面上の点 X で XM = |r - OM| となる
ものは，O から見て M と同じ側の点 O + (r/OM)(M - O) だけ。 -/
theorem eq_of_dist_eq_abs_sub {O M X : E} {r : ℝ} (hOM : O ≠ M) (hX : X ∈ Metric.sphere O r)
    (h : dist X M = |r - dist O M|) : X = O + (r / dist O M) • (M - O) := by
  set d := dist O M with hd_def
  have hd : 0 < d := dist_pos.2 hOM
  rw [Metric.mem_sphere, dist_comm] at hX
  rcases le_total r d with hr | hr
  -- r ≤ OM のとき，X は線分 OM を r : (OM - r) に内分する点。
  · rw [abs_of_nonpos (by linarith)] at h
    have hX' := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x := O) (y := X) (z := M)
      (r := r / d) (by rw [hX, div_mul_cancel₀ _ hd.ne'])
      (by rw [h, sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']; ring)
    rw [hX', AffineMap.lineMap_apply_module', add_comm]
  -- r ≥ OM のとき，M は線分 OX を OM : (r - OM) に内分する点。
  · rw [abs_of_nonneg (by linarith)] at h
    have hr0 : 0 < r := hd.trans_le hr
    have hM := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x := O) (y := M) (z := X)
      (r := d / r) (by rw [hX, div_mul_cancel₀ _ hr0.ne'])
      (by rw [dist_comm, h, hX, sub_mul, one_mul, div_mul_cancel₀ _ hr0.ne'])
    rw [AffineMap.lineMap_apply_module'] at hM
    have ht : r / d * (d / r) = 1 := by field_simp
    rw [hM]
    linear_combination (norm := module) (-ht) • (X - O)

/-- 円周上の点と定点の距離の最大値：中心 O，半径 r ≥ 0 の球面（円周）上の点 X と定点 M（M ≠ O）の
距離 XM の最大値は r + OM。`isGreatest_dist_sphere_inter` で s が空間全体の場合。 -/
theorem isGreatest_dist_sphere {O M : E} {r : ℝ} (hr : 0 ≤ r) (hOM : O ≠ M) :
    IsGreatest ((fun X ↦ dist X M) '' Metric.sphere O r) (r + dist O M) := by
  simpa using isGreatest_dist_sphere_inter (s := ⊤) hr hOM trivial trivial

/-- 円周上の点と定点の距離の最小値：中心 O，半径 r ≥ 0 の球面（円周）上の点 X と定点 M（M ≠ O）の
距離 XM の最小値は |r - OM|。`isLeast_dist_sphere_inter` で s が空間全体の場合。 -/
theorem isLeast_dist_sphere {O M : E} {r : ℝ} (hr : 0 ≤ r) (hOM : O ≠ M) :
    IsLeast ((fun X ↦ dist X M) '' Metric.sphere O r) |r - dist O M| := by
  simpa using isLeast_dist_sphere_inter (s := ⊤) hr hOM trivial trivial

end Distance

/-! ### 楕円の接線 -/

/-- 楕円の接線の方程式：A，B > 0，k ≠ 0 のとき，直線 l と楕円 A(x - x₀)² + B(y - y₀)² = k の共有点が
P(p, q) だけであることは，P が楕円上にあり，l が直線 A(p - x₀)(x - x₀) + B(q - y₀)(y - y₀) = k である
ことと同値（A = B なら円の接線）。直線上の点 P + tv が楕円上にある条件は t(Dt + 2K) = 0（D > 0）で，
共有点が P だけなら K = 0，つまり v は接線の方向。 -/
theorem inter_ellipse_eq_singleton_iff {A B k : ℝ} (hA : 0 < A) (hB : 0 < B) (hk : k ≠ 0)
    (x₀ y₀ : ℝ) {l : AffineSubspace ℝ (ℝ × ℝ)} (hl : Module.finrank ℝ l.direction = 1)
    (P : ℝ × ℝ) :
    (l : Set (ℝ × ℝ)) ∩ {X | A * (X.1 - x₀) ^ 2 + B * (X.2 - y₀) ^ 2 = k} = {P} ↔
      A * (P.1 - x₀) ^ 2 + B * (P.2 - y₀) ^ 2 = k ∧
      (l : Set (ℝ × ℝ)) =
        {X | A * (P.1 - x₀) * (X.1 - x₀) + B * (P.2 - y₀) * (X.2 - y₀) = k} := by
  constructor
  · intro h
    obtain ⟨hPl, hP⟩ := h.symm.subset (Set.mem_singleton P)
    simp only [Set.mem_ofPred_eq] at hP
    refine ⟨hP, ?_⟩
    obtain ⟨⟨p, q⟩, hv, hmem⟩ := exists_forall_mem_iff_eq_add_smul hl hPl
    have hD : 0 < A * p ^ 2 + B * q ^ 2 := by
      by_cases hp : p = 0
      · have hq : q ≠ 0 := fun hq ↦ hv (by rw [hp, hq]; rfl)
        positivity
      · positivity
    -- t = -2K/D のときも P + tv は共有点なので，K = 0
    set K := A * (P.1 - x₀) * p + B * (P.2 - y₀) * q with hK
    set t := -(2 * K) / (A * p ^ 2 + B * q ^ 2)
    have htD : t * (A * p ^ 2 + B * q ^ 2) = -(2 * K) := div_mul_cancel₀ _ hD.ne'
    have hQ : P + t • (p, q) ∈ (l : Set (ℝ × ℝ)) ∩
        {X | A * (X.1 - x₀) ^ 2 + B * (X.2 - y₀) ^ 2 = k} := by
      refine ⟨(hmem _).2 ⟨t, rfl⟩, ?_⟩
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
      linear_combination hP + t * htD + 2 * t * hK
    rw [h, Set.mem_singleton_iff, add_eq_left, smul_eq_zero, or_iff_left hv] at hQ
    have hK₀ : K = 0 := by
      rw [hQ, zero_mul] at htD
      linarith
    ext X
    rw [SetLike.mem_coe, hmem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
      linear_combination hP + s * hK₀ - s * hK
    · intro hX
      -- PX→ も v も，(A(p - x₀), B(q - y₀)) に垂直なので平行
      have hw : A * (P.1 - x₀) * (X.1 - P.1) + B * (P.2 - y₀) * (X.2 - P.2) = 0 := by
        linear_combination hX - hP
      have hc : (X.1 - P.1) * q - (X.2 - P.2) * p = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_left hk
        linear_combination ((P.1 - x₀) * q - (P.2 - y₀) * p) * hw +
          ((P.2 - y₀) * (X.1 - P.1) - (P.1 - x₀) * (X.2 - P.2)) * (hK₀ - hK) -
          ((X.1 - P.1) * q - (X.2 - P.2) * p) * hP
      refine ⟨(A * (X.1 - P.1) * p + B * (X.2 - P.2) * q) / (A * p ^ 2 + B * q ^ 2),
        Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add, Prod.smul_mk, smul_eq_mul]
        field_simp
        linear_combination B * q * hc
      · simp only [Prod.snd_add, Prod.smul_mk, smul_eq_mul]
        field_simp
        linear_combination -A * p * hc
  · rintro ⟨hP, h⟩
    rw [h]
    ext X
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      -- 2式から A(x - p)² + B(y - q)² = 0
      have h₃ : A * (X.1 - P.1) ^ 2 + B * (X.2 - P.2) ^ 2 = 0 := by
        linear_combination h₂ + hP - 2 * h₁
      have h₄ := (add_eq_zero_iff_of_nonneg (mul_nonneg hA.le (sq_nonneg _))
        (mul_nonneg hB.le (sq_nonneg _))).1 h₃
      simp only [mul_eq_zero, hA.ne', hB.ne', false_or, sq_eq_zero_iff, sub_eq_zero] at h₄
      exact Prod.ext h₄.1 h₄.2
    · rintro rfl
      exact ⟨by linear_combination hP, hP⟩

/-- 楕円の接線の方程式（中心が原点の場合）：直線 l と楕円 Ax² + By² = k の共有点が P(p, q) だけである
ことは，P が楕円上にあり，l が直線 Apx + Bqy = k であることと同値（A = B = 1 なら円 x² + y² = k の
接線 px + qy = k）。`inter_ellipse_eq_singleton_iff` で x₀ = y₀ = 0 の場合。 -/
theorem inter_ellipse_origin_eq_singleton_iff {A B k : ℝ} (hA : 0 < A) (hB : 0 < B) (hk : k ≠ 0)
    {l : AffineSubspace ℝ (ℝ × ℝ)} (hl : Module.finrank ℝ l.direction = 1) (P : ℝ × ℝ) :
    (l : Set (ℝ × ℝ)) ∩ {X | A * X.1 ^ 2 + B * X.2 ^ 2 = k} = {P} ↔
      A * P.1 ^ 2 + B * P.2 ^ 2 = k ∧
      (l : Set (ℝ × ℝ)) = {X | A * P.1 * X.1 + B * P.2 * X.2 = k} := by
  simpa using inter_ellipse_eq_singleton_iff hA hB hk 0 0 hl P

end NyushiMath
